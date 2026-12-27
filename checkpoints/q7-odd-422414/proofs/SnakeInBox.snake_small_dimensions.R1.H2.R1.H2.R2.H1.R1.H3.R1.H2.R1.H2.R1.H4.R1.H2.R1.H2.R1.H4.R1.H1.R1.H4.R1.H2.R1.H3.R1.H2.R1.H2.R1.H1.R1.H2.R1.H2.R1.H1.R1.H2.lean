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
private def s2208577 : Store4 := (node (node (node (node (node (lf 155655) (lf 63225878454323) (lf 68725987057749) (lf 3490135)) (node (lf 1187857) (lf 1450145) (lf 132506789159081) (lf 9664151568)) (node (lf 85837127663781805736280084) (lf 120410416439435) (lf 133605831098546) (lf 442414)) (node (lf 7046897705) (lf 1089990970819895442) (lf 3408159) (lf 133055537627226))) (node (node (lf 13355786375) (lf 7852236853) (lf 53332555800657) (lf 3424615)) (node (lf 10403094675) (lf 56630687899719) (lf 129207784521898) (lf 548888)) (node (lf 2214830105) (lf 1695823) (lf 16443580633) (lf 14362001462)) (node (lf 58827831894059) (lf 48934106488855) (lf 3506479) (lf 138553901154406))) (node (node (lf 2885902347) (lf 31339772715033) (lf 133606435250403) (lf 3375473)) (node (lf 3691192343) (lf 1035945575865450695) (lf 130307900154029) (lf 119857237147676)) (node (lf 811043) (lf 53331750412305) (lf 14020102025498287898684) (lf 15704342586)) (node (lf 15906218155) (lf 53332287348809) (lf 3473723) (lf 15906218155))) (node (node (lf 112710479126669) (lf 68723570860061) (lf 127558852821158) (lf 3187075)) (node (lf 1269787) (lf 1663051) (lf 132507057856689) (lf 13825761358)) (node (lf 30239724199943) (lf 63227757748243) (lf 3227907) (lf 131955220676686)) (node (lf 62125695688749) (lf 12765570287955625001034) (lf 3342663) (lf 62125695688749)))) (node (node (node (lf 1335431) (lf 63225610002451) (lf 105181121517887267174711324) (lf 3490139)) (node (lf 792713258540826760) (lf 614467) (lf 59930565173323) (lf 123154966773776)) (node (lf 846764701413179532) (lf 1053955576194228362) (lf 13724904574675183108148) (lf 14362001454)) (node (lf 15637749927) (lf 7852433491) (lf 3522847) (lf 128657893703776))) (node (node (lf 11208417415) (lf 12685090997) (lf 106390194929471084095537184) (lf 3178857)) (node (lf 12013723795) (lf 56630687883271) (lf 68726792478797) (lf 15033171992)) (node (lf 6509830169) (lf 12322848423588720590862) (lf 16376463576) (lf 15435874358)) (node (lf 94569476931722) (lf 12617996333166656798742) (lf 3162419) (lf 133057014022256))) (node (node (lf 13624254603) (lf 33539064487979) (lf 827491) (lf 3506545)) (node (lf 5838659603) (lf 1646665) (lf 139104127393965) (lf 128653330300956)) (node (lf 1859747) (lf 62127843418129) (lf 139104597409980) (lf 13825065027)) (node (lf 15906349229) (lf 123709622509781) (lf 3277117) (lf 15906349229))) (node (node (lf 5301739535) (lf 16980091061) (lf 1908841) (lf 3416479)) (node (lf 32437539397651) (lf 50033081278475) (lf 16175136944) (lf 15033172003)) (node (lf 88858040197222780681601030) (lf 102158438020455122562727954) (lf 3350935) (lf 123159664394326)) (node (lf 11216124826914660876304) (lf 120410684874907) (lf 3359055) (lf 11216124826914660876304)))) (node (node (node (lf 89070240874630) (lf 98968060313746) (lf 794719) (lf 3375457)) (node (lf 1204243) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 1812127759) (lf 6241755211) (lf 16443662517) (lf 15435874350)) (node (lf 12416524425) (lf 14564368595) (lf 3309861) (lf 15435874405))) (node (node (lf 13745036271623) (lf 31339772796967) (lf 15101264032) (lf 3441003)) (node (lf 14161436819) (lf 118211393167559) (lf 110016382146554406048989228) (lf 16107044888)) (node (lf 53328528744465) (lf 113813011087502) (lf 15571026104) (lf 16912449590)) (node (lf 4094009387) (lf 118211661586583) (lf 3473719) (lf 4094009387))) (node (node (lf 11476885643) (lf 1414163272303001642) (lf 1892455) (lf 3424627)) (node (lf 5838921751) (lf 5973352521) (lf 1974385) (lf 376867)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 1056863) (lf 15704342595)) (node (lf 26941189316623) (lf 14564384969) (lf 3178821) (lf 26941189316623))) (node (node (lf 3154239495) (lf 139100905971869) (lf 13282160193960214593576) (lf 3441023)) (node (lf 3959644171) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 15704342563)) (node (lf 92370185240710) (lf 120410819158163) (lf 3547567) (lf 131955757547606)) (node (lf 11879653521) (lf 14698496154) (lf 3539279) (lf 11879653521)))) (node (node (node (lf 4764852231) (lf 4094074931) (lf 6376054863) (lf 3162467)) (node (lf 3422773267) (lf 14228750536) (lf 130307900137643) (lf 1335320)) (node (lf 1288081172622163982) (lf 15906480331) (lf 16980549845) (lf 16912449582)) (node (lf 32438747504683) (lf 16443416725) (lf 3326251) (lf 16912449637))) (node (node (lf 109962438246537) (lf 1396146674501730326) (lf 63229100089443) (lf 3244397)) (node (lf 1237015) (lf 127008023109831) (lf 132507057873101) (lf 10469425180)) (node (lf 15100813457) (lf 53331750412365) (lf 68727329366109) (lf 14630469690)) (node (lf 7315365933) (lf 118761685827734) (lf 3277113) (lf 7315365933))) (node (node (lf 42333143965709) (lf 1548349) (lf 1612345848116068390) (lf 3309941)) (node (lf 14362534022) (lf 15638012103) (lf 13577380161132188991568) (lf 475171)) (node (lf 98967590600866) (lf 63228026200147) (lf 8657969249) (lf 123159127523406)) (node (lf 1360113478899384334) (lf 1794139) (lf 3342661) (lf 1360113478899384334))) (node (node (lf 113809185431687) (lf 1548465) (lf 15638257865) (lf 9663873040)) (node (lf 120407060603019) (lf 129207314784459) (lf 134706483716275) (lf 16241279011)) (node (lf 3825541159) (lf 133605092909203) (lf 3211543) (lf 14630559834)) (node (lf 1080961228892078224) (lf 53332555817037) (lf 3359063) (lf 1080961228892078224))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225475784723) (lf 53332555767837) (lf 3539287)) (node (lf 26940249612303) (lf 12416589985) (lf 15638012073) (lf 113259361976336)) (node (lf 846764701413228692) (lf 129206509461643) (lf 2007157) (lf 475182)) (node (lf 11879653543) (lf 1744981) (lf 3440927) (lf 138553095848026))) (node (node (lf 10134610055) (lf 12416622771) (lf 53332555735073) (lf 3457383)) (node (lf 12013707411) (lf 56630687948871) (lf 1941613) (lf 13825064984)) (node (lf 2214830097) (lf 44535523139655) (lf 16443580601) (lf 14630469686)) (node (lf 58827026554891) (lf 47834326425623) (lf 3522863) (lf 131957099724906))) (node (node (lf 5033385995) (lf 1405154423310975000) (lf 128658297348258) (lf 3408241)) (node (lf 5838675991) (lf 963883583378350214) (lf 139104396091597) (lf 123155772080156)) (node (lf 1368227) (lf 62127843434513) (lf 14020088509751603462204) (lf 16107044922)) (node (lf 12685025453) (lf 53332287348761) (lf 3506491) (lf 12685025453))) (node (node (lf 918828892453707914) (lf 11658900734477227950124) (lf 1044962122311188646) (lf 3219847)) (node (lf 1946378259) (lf 50033081294923) (lf 16175169768) (lf 14362001443)) (node (lf 56628540203047) (lf 63228026183699) (lf 3260675) (lf 133054732320846)) (node (lf 26941189333009) (lf 12765570287955625000986) (lf 3162443) (lf 26941189333009)))) (node (node (node (lf 1204363) (lf 92487031301390908245950482) (lf 6510338139) (lf 3244381)) (node (lf 792721505079378060) (lf 680003) (lf 59930565173291) (lf 126453501706256)) (node (lf 2214813719) (lf 1053962173263995018) (lf 13724936101521842143284) (lf 14630469678)) (node (lf 12416589993) (lf 6241853525) (lf 3178789) (lf 131956428636256))) (node (node (lf 13355901063) (lf 16443187381) (lf 106390194929471084095471648) (lf 3309929)) (node (lf 14161207443) (lf 98530627489893313900199942) (lf 68726792478765) (lf 827416)) (node (lf 6509830161) (lf 12322848423038629232654) (lf 16376463544) (lf 15704342582)) (node (lf 1053936882281627786) (lf 12617996332616565440534) (lf 3309875) (lf 138554572243056))) (node (node (lf 10403045515) (lf 33539064487963) (lf 860261) (lf 3539313)) (node (lf 47832446984211) (lf 5436416071) (lf 1080994218401956012) (lf 131951865233436)) (node (lf 368681) (lf 62128917192777) (lf 16980541628) (lf 14362001475)) (node (lf 15906218125) (lf 14564384981) (lf 3309885) (lf 15906218125))) (node (node (lf 43433863553039) (lf 12684992669) (lf 62129454243913) (lf 3359103)) (node (lf 50031738724379) (lf 58829174300683) (lf 132506990739632) (lf 15033720928)) (node (lf 88859811084653856798556166) (lf 120410953392339) (lf 3449251) (lf 14362124374)) (node (lf 11879686289) (lf 14698561738) (lf 3440975) (lf 11879686289)))) (node (node (node (lf 1105927) (lf 133052988022946) (lf 6376087639) (lf 3408225)) (node (lf 1812127763) (lf 1679561) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 1288047087359016974) (lf 7315497035) (lf 139104664576213) (lf 15704342574)) (node (lf 15637881001) (lf 16443416787) (lf 3326245) (lf 15704342629))) (node (node (lf 40133852274697) (lf 30239992635415) (lf 1843360) (lf 3457387)) (node (lf 15944596496403) (lf 127007486189767) (lf 110016824868412175078228012) (lf 16241279000)) (node (lf 10805813393) (lf 13893189774) (lf 134155989614776) (lf 548922)) (node (lf 7315234859) (lf 118761685926086) (lf 3506487) (lf 7315234859))) (node (node (lf 13624369291) (lf 1414163272303001626) (lf 57731273482311) (lf 3506547)) (node (lf 84023517546404981246148614) (lf 7047094345) (lf 70926084186217) (lf 1335342)) (node (lf 1417385) (lf 1728595) (lf 25636634718) (lf 16241279043)) (node (lf 25841409253391) (lf 15101272277) (lf 3227973) (lf 25841409253391))) (node (node (lf 5301723143) (lf 139100905906333) (lf 16175145191) (lf 3473791)) (node (lf 6107127819) (lf 120410416455883) (lf 1666395641519685682) (lf 15704809578)) (node (lf 126455112851618) (lf 133604958691475) (lf 3383707) (lf 133055269191766)) (node (lf 16174686377) (lf 120410617757850) (lf 3162451) (lf 16174686377)))) (node (node (node (lf 2617434119) (lf 7852171315) (lf 778327) (lf 3309923)) (node (lf 5570256915) (lf 1630279) (lf 129758144512202) (lf 376856)) (node (lf 1288081172622131214) (lf 13758980237) (lf 16980549813) (lf 475190)) (node (lf 58827026571307) (lf 1761367) (lf 3408175) (lf 128658296356966))) (node (node (lf 1812062219) (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 1677910035) (lf 118211393151111) (lf 132507057873069) (lf 10469457948)) (node (lf 319523) (lf 62127843434573) (lf 14020102025498824900700) (lf 15033172026)) (node (lf 11879686315) (lf 118211594469526) (lf 3309881) (lf 11879686315))) (node (node (lf 86321394720907) (lf 68723570860085) (lf 1612345298024710182) (lf 3342709)) (node (lf 31338296188951) (lf 13490512009) (lf 13577380161132188991536) (lf 1335354)) (node (lf 1368103) (lf 63227623530515) (lf 3162371) (lf 13825253454)) (node (lf 1360112928808026126) (lf 51133398278219) (lf 3162439) (lf 1360112928808026126))) (node (node (lf 113259362508938) (lf 1548449) (lf 15638257833) (lf 85771570872336)) (node (lf 85772310036618) (lf 120410282221707) (lf 134156727894226) (lf 16241680498)) (node (lf 7046766631) (lf 133605361344659) (lf 3424537) (lf 126458467762266)) (node (lf 1466419) (lf 68725987057755) (lf 3408215) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 68725987057741) (lf 3359067)) (node (lf 82209907429036952849072136) (lf 103366442483872) (lf 1080992019110232232) (lf 117657408552976)) (node (lf 846764701413228684) (lf 129207314768011) (lf 68727329415253) (lf 548910)) (node (lf 12416524455) (lf 5973385299) (lf 3473695) (lf 15033213024))) (node (node (lf 11208351879) (lf 12685058227) (lf 53332287299617) (lf 3506535)) (node (lf 14161191059) (lf 47834057990151) (lf 68727060930667) (lf 14362001432)) (node (lf 6509830173) (lf 12322848423588720623686) (lf 16443449529) (lf 15033172022)) (node (lf 58827831861259) (lf 12617996333166656897094) (lf 3178801) (lf 133056611369066))) (node (node (lf 5033517067) (lf 1515701) (lf 133056343859362) (lf 3457393)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 139104396091565) (lf 10469810204)) (node (lf 1400995) (lf 62128917192781) (lf 139104664527037) (lf 16241279034)) (node (lf 11879686285) (lf 53332287332377) (lf 3522875) (lf 11879686285))) (node (node (lf 1171471) (lf 11658900734476825231388) (lf 127558852591782) (lf 3375485)) (node (lf 3959660571) (lf 58829174317131) (lf 132506990739632) (lf 14362632278)) (node (lf 56628003266567) (lf 102157552558725185994768402) (lf 3293443) (lf 138552290541646)) (node (lf 62125695688745) (lf 12765570287955624935450) (lf 3244363) (lf 62125695688745)))) (node (node (node (lf 1335435) (lf 92487031319405306755432466) (lf 6510338135) (lf 3342685)) (node (lf 792721505079378056) (lf 811075) (lf 59930564976683) (lf 128652524994576)) (node (lf 2214813711) (lf 1679437) (lf 16980549875) (lf 15033172014)) (node (lf 11879653513) (lf 7852466261) (lf 3195173) (lf 133055940280416))) (node (node (lf 13356032135) (lf 16443154581) (lf 106390194929471083827036192) (lf 3342697)) (node (lf 12013756563) (lf 98531217785703672605851654) (lf 68727060930637) (lf 15435874328)) (node (lf 18143888220177) (lf 113813078204559) (lf 16376332472) (lf 16107044918)) (node (lf 1417261) (lf 119311441748167) (lf 3408183) (lf 138554706460786))) (node (node (lf 11476787339) (lf 33539064422427) (lf 893029) (lf 3359091)) (node (lf 3691175943) (lf 5973286983) (lf 1135037413930401964) (lf 133051376877596)) (node (lf 827433) (lf 53331750363153) (lf 16980476092) (lf 14630469699)) (node (lf 26941189349415) (lf 123709622509769) (lf 3350935) (lf 26941189349415))) (node (node (lf 3154239499) (lf 16980091053) (lf 62129454243881) (lf 3383707)) (node (lf 3959644179) (lf 99739700883462732043010058) (lf 1990771) (lf 1335397)) (node (lf 88859811120682653817520134) (lf 133605092925651) (lf 3482023) (lf 126458199326806)) (node (lf 16174686381) (lf 120410617757850) (lf 3457359) (lf 16174686381)))) (node (node (node (lf 1543626759) (lf 1482805) (lf 6376087631) (lf 3490145)) (node (lf 3422740499) (lf 1745097) (lf 1630361895557480490) (lf 10469212184)) (node (lf 10551960966120767406094) (lf 6241787981) (lf 139104664576181) (lf 16107044910)) (node (lf 15637749897) (lf 16443449557) (lf 3211559) (lf 16107044965))) (node (node (lf 110510650499207) (lf 1396146674501828646) (lf 15101264032) (lf 3539307)) (node (lf 46731190542357) (lf 113812943986823) (lf 110016824881924623227781164) (lf 16912449560)) (node (lf 123705863938193) (lf 13893157006) (lf 2072701) (lf 13825065018)) (node (lf 4094042157) (lf 118761685926038) (lf 3522871) (lf 4094042157))) (node (node (lf 13624500363) (lf 1414163272302936090) (lf 1612345848116297798) (lf 3539315)) (node (lf 10134634630) (lf 7047159881) (lf 62129722695761) (lf 442403)) (node (lf 1482921) (lf 50033618231379) (lf 8658067569) (lf 117661569302606)) (node (lf 1360113478899417126) (lf 15101272265) (lf 3260741) (lf 1360113478899417126))) (node (node (lf 5301985295) (lf 1135011022027194524) (lf 132506789404873) (lf 3506559)) (node (lf 6107389979) (lf 129206509478091) (lf 1666395090623021106) (lf 16107044899)) (node (lf 1384489) (lf 133605361377491) (lf 3457297) (lf 138552827412566)) (node (lf 132503030800529) (lf 120410617757850) (lf 3277139) (lf 132503030800529)))) (node (node (node (lf 4764917767) (lf 4094107701) (lf 778319) (lf 3342691)) (node (lf 5570453523) (lf 47834058006599) (lf 129758144512170) (lf 442392)) (node (lf 1288081172219478030) (lf 15906480269) (lf 16443416757) (lf 548918)) (node (lf 58827831877675) (lf 48934106587207) (lf 3440943) (lf 131956831289446))) (node (node (lf 2885804043) (lf 1515577) (lf 106994141352965631956762658) (lf 3342701)) (node (lf 30238247673875) (lf 127007486173319) (lf 139104127639757) (lf 113260167282716)) (node (lf 352291) (lf 53331750412361) (lf 14020102025498824900668) (lf 827450)) (node (lf 12684992683) (lf 1777753) (lf 3391803) (lf 12684992683))) (node (node (lf 112709673787531) (lf 33539064438813) (lf 128108608643271) (lf 3252619)) (node (lf 84628054252200188107210772) (lf 15638143177) (lf 13577380161132188794928) (lf 1335363)) (node (lf 30239724216359) (lf 63228026216531) (lf 3187075) (lf 126457662455886)) (node (lf 1450033) (lf 51133398278171) (lf 3211591) (lf 1450033))) (node (node (lf 113259362508934) (lf 1515697) (lf 16175145161) (lf 9664053264)) (node (lf 1286173) (lf 129206375243915) (lf 134156727894194) (lf 16912449571)) (node (lf 3825606697) (lf 981902380739747986) (lf 3391773) (lf 128657491050586)) (node (lf 32439284441139) (lf 53332555816989) (lf 3424599) (lf 32439284441139))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 68725987057693) (lf 3391835)) (node (lf 720655664502898824) (lf 581699) (lf 1925227) (lf 119856431841296)) (node (lf 846763051944411276) (lf 981897982156300426) (lf 68727329415221) (lf 13825065006)) (node (lf 11342766217) (lf 6241820755) (lf 3490079) (lf 126458870415456))) (node (node (lf 13355835527) (lf 16443154611) (lf 106390194929471084095537232) (lf 3539303)) (node (lf 10403111059) (lf 56630151012359) (lf 62129722712109) (lf 14630469656)) (node (lf 2214797329) (lf 12322848423588720623630) (lf 15638143161) (lf 827446)) (node (lf 90067113590792198824411146) (lf 12617996333166656897046) (lf 3211569) (lf 138554169589866))) (node (node (lf 11476770955) (lf 1515689) (lf 133056612294818) (lf 3482023)) (node (lf 3691175955) (lf 1035945575462789254) (lf 132507057627309) (lf 126454307012636)) (node (lf 1466531) (lf 53331750395921) (lf 16980541676) (lf 16912449594)) (node (lf 15906250925) (lf 53332287234073) (lf 3178813) (lf 15906250925))) (node (node (lf 3154255887) (lf 12685058205) (lf 127008761233574) (lf 3391869)) (node (lf 6107144219) (lf 58829979639883) (lf 16175169712) (lf 14630469667)) (node (lf 56628540137479) (lf 102158438002440724053245970) (lf 3326211) (lf 119861129461846)) (node (lf 62125695688721) (lf 12765570287405265141786) (lf 3342667) (lf 62125695688721)))) (node (node (node (lf 1335443) (lf 133602810945683) (lf 6510338127) (lf 3318163)) (node (lf 792721505079361672) (lf 630857) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 2214780943) (lf 5436448843) (lf 16443662549) (lf 827438)) (node (lf 15637815465) (lf 7852499029) (lf 3260709) (lf 138553498501216))) (node (node (lf 7305658333200028598407) (lf 9002857885867424759956) (lf 1843416) (lf 3391851)) (node (lf 14161240211) (lf 98531217821732469624815622) (lf 68727060930605) (lf 15704342552)) (node (lf 53328528777241) (lf 13893189830) (lf 134155989614776) (lf 16241279030)) (node (lf 3288703019) (lf 119311441748119) (lf 3424567) (lf 3288703019))) (node (node (lf 13624270987) (lf 32439015923739) (lf 958565) (lf 3391859)) (node (lf 5838659591) (lf 7047028807) (lf 1135039063399170220) (lf 138548935098396)) (node (lf 434221) (lf 62127843385361) (lf 139104597409980) (lf 15435874371)) (node (lf 26941189349391) (lf 15101272279) (lf 3547567) (lf 26941189349391))) (node (node (lf 5301723147) (lf 16980091037) (lf 13282128667113555558440) (lf 3408255)) (node (lf 6107127827) (lf 99740291179273090748661770) (lf 1666395641519816786) (lf 15436374118)) (node (lf 127004935774343) (lf 133605361361107) (lf 3514795) (lf 128657222615126)) (node (lf 132503030833297) (lf 14698561690) (lf 3490127) (lf 132503030833297)))) (node (node (node (lf 2617368583) (lf 3825639475) (lf 778331) (lf 3514795)) (node (lf 5570224147) (lf 1745101) (lf 130307900334283) (lf 286744)) (node (lf 1288081172622163990) (lf 7315628109) (lf 134706483601589) (lf 16241279022)) (node (lf 1400875) (lf 14564368533) (lf 3309863) (lf 16241279077))) (node (node (lf 109962438189190) (lf 1396146674501828630) (lf 1859683) (lf 3178861)) (node (lf 116560313360530) (lf 127008023060679) (lf 139104396091627) (lf 10469359644)) (node (lf 15100813469) (lf 113813011087502) (lf 70926889558077) (lf 14362001466)) (node (lf 7315267629) (lf 972895731106496662) (lf 3178809) (lf 7315267629))) (node (node (lf 7453250302387237781643) (lf 1414162721943142426) (lf 1612345848116297766) (lf 3277173)) (node (lf 14362534034) (lf 14564270279) (lf 62129722695729) (lf 1335350)) (node (lf 1482925) (lf 63227757764691) (lf 8658067553) (lf 119860592590926)) (node (lf 1360113478899417102) (lf 1008925627905638600) (lf 3293509) (lf 1360113478899417102))) (node (node (lf 113809185431691) (lf 1548473) (lf 132506789404841) (lf 3539327)) (node (lf 120407060603027) (lf 113813212455051) (lf 134706483716307) (lf 16107462768)) (node (lf 3288670247) (lf 120410953375891) (lf 3424531) (lf 123159932829786)) (node (lf 16174686353) (lf 53332555817045) (lf 3342675) (lf 16174686353)))) (node (node (node (lf 4765048839) (lf 7852204085) (lf 1843297) (lf 3408231)) (node (lf 82814444134824463330082835) (lf 56630151028807) (lf 129758144315562) (lf 475160)) (node (lf 1318945) (lf 129756131049612) (lf 1135041812513849524) (lf 13825065014)) (node (lf 32438747488267) (lf 48934106587159) (lf 3457327) (lf 133056342933606))) (node (node (lf 5033287691) (lf 31339772813337) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 1677910023) (lf 127008023044231) (lf 139104127639725) (lf 117658213859356)) (node (lf 417827) (lf 62128917192783) (lf 14020102025498824769596) (lf 15435874362)) (node (lf 11611234445) (lf 53332287348821) (lf 3440955) (lf 11611234445))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 127558852821190) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 15638012041) (lf 13577380161131920359472) (lf 13825064995)) (node (lf 56628003282983) (lf 50033618214931) (lf 3195139) (lf 128656685744206)) (node (lf 26941189365777) (lf 51133398212635) (lf 3293511) (lf 26941189365777))) (node (node (lf 113259295359110) (lf 1515681) (lf 16175145129) (lf 9664118800)) (node (lf 85835946946058649289785356) (lf 129207314800843) (lf 134156727763122) (lf 16912769148)) (node (lf 7046832169) (lf 1089988771796639890) (lf 3359007) (lf 131956025983066)) (node (lf 63225610018867) (lf 68725718605853) (lf 3473751) (lf 63225610018867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c323d7c3750765 0x12ca3d8c68903ce 0x6dc25947b3889a 0xc923dac4d909be) (w 0x1ed23dbc33f081e 0x19c0eb47b5889a 0x15fe336857e8f73 0x18843ddc65f0b39)) (q (w 0x1efe07a81168f7b 0x117a3e0c0f50e75 0x3d439f47c38882 0x15fc30847c58ef6) (w 0x15cc33585528f8f 0x1844336866a8f93 0x1f3621687cb8aa6 0x116c3e7c56d0c45))) (q (q (w 0x1f4e17f83ea8fa3 0x16223eac0230669 0x1f6608c87d78ae2 0x12cc2e9865d0c71) (w 0x58c0ea44b38522 0x1f7633a85528fb7 0x16242a985710ced 0x167c32385848b13)) (q (w 0x1f8614d83348fbf 0xfc23f1c0f50231 0x105c3bb47e58096 0x6840eb47e78822) (w 0x162c33085a88fd3 0x4622d4c1510416 0x30408d47eb8fbe 0x88c10847ed8252)))) (q (q (q (w 0x6f40e085488fdf 0x1fce25b84e28fe3 0x13fa3fac26f0209 0x15cc33247f78a1a) (w 0x1fee30b86148ff3 0x19cc3fec6470bd9 0x17be30b85ee8fff 0x18122b5c56b0b5d)) (q (w 0x19a42de48018cda 0x1992402c5811007 0x1bac00848019002 0x1b6e36d8010900f) (w 0x154a404c2b9065d 0xbcc1f8480b8ce2 0x203e2b6859e901b 0x204620e841b0ea9))) (q (q (w 0x17f2409c1fb04a5 0x205e2c188158cbe 0x15ac2c148198752 0x1b5e36b80109037) (w 0x154c2cf86470ce5 0x168a40ec1d90b3f 0x19a433345a38ae2 0x15be2b78586903f)) (q (w 0x56208ac8190229 0x174414845878dca 0x1bfe37f81588dcb 0x15a60a885690b25) (w 0x16b22c9c50d0a59 0x8ec12988219006 0x209628684fc9047 0x1272413c0510021))))) (q (q (q (q (w 0x19b42f448298882 0x19a430345e98c22 0x20b615c83349057 0x1612417c2b10669) (w 0x11cc3b648318ffa 0x1eec2d748338ee2 0x1ad42aa86b08b5f 0x20d620d87088f77)) (q (w 0x1c2440cc8190235 0x20e620e8706906f 0x20ee20d84170ecd 0x4241ec30107d5) (w 0x1b84008483f8da6 0x106c20887688dc3 0x210e20887869083 0x10443c684390f11))) (q (q (w 0x1bae20886ea908b 0x211e0ec87df0235 0x21260c1818909d1 0x212e39f80e50d8d) (w 0x46a33ac6170ce9 0xb74274484d8b12 0x19162b68644909f 0x21460de81c9093d)) (q (w 0x1942429c2bd0669 0x215e2df88558cbe 0xcd242cc4a309c9 0x58c3bd485b8576) (w 0x19a42d6485d8e46 0x1fe4326485f8c9e 0x1fe62d781da8c9b 0x162c430c6610ab5)))) (q (q (q (w 0x68c431c1510006 0x19a432748658336 0x13c442f823690cf 0x21a60d081da90bf) (w 0x156e2ae855b0005 0x166a2aec81f0c85 0x16f62de86438cd2 0x6a20b9c14302e5)) (q (w 0x81c12b486b809a 0x15c62b885c490db 0x116a2e2c4370935 0x524222486f82c6) (w 0x15b62b685b0888b 0x1282438c2ff066d 0x1272439c04d009e 0x10743ac4875896e))) (q (q (w 0x140c2a348778822 0x140c12c854a90f3 0x21f625b854690f7 0x13d243fc4110e49) (w 0x1bac0084881840e 0x17cc330858a8dd7 0x190c327488382a2 0x13bc25188788c87)) (q (w 0x21e6208870c8c9f 0x18ca442c4110f11 0x12542e086338c8e 0x1e3439d81a110da) (w 0x15b62b68622910f 0x18ba444c20704a5 0x222e2d6862f8cd2 0x18c2446c4a30a99)))))) (q (q (q (q (q (w 0x942318c6510cbe 0x128c27146518ae2 0x17ce33085f2911f 0x19842f148918ba2) (w 0xa4417685d10bc7 0x225617f83f49127 0xcd244bc5190a95 0xe4421748998566)) (q (w 0x188244ec2991137 0x12c199489f8cbe 0x228616b83b48097 0xf261e483cd0531) (w 0xa621e6c2bb0775 0xb5c14c48a387aa 0x14c4115851e914b 0x208411b422b8a52))) (q (q (w 0x193e327848e9043 0x15b622c856d0471 0x11a4453c5030a51 0x14b40c984849153) (w 0x1a6400848ab8a52 0x21b410388208d33 0x15cc33285409043 0x16be2d782388ae7)) (q (w 0xa4400188610ba1 0x2cc019803110c3 0x4b406e80df016a 0x7f410288628063) (w 0x376234852a816b 0x151a06fc5bd10d9 0x1064384412d872a 0x104c385486d8e0e)))) (q (q (q (w 0xb5c16148ad8e12 0x22c630b8648915f 0xfba459c3750769 0xbfc19748b586de) (w 0x14b245cc707116f 0xeea45dc5290326 0x19c33f48a19142 0x125c26548bd8e02)) (q (w 0x151c27d83190392 0x30c08b48bf8a96 0x19a42c048c18836 0x231609c84329187) (w 0x19ba463c7cb0851 0x154c1f088c99056 0x102c2ab83fb1197 0xb8c1748860919b))) (q (q (w 0x23464028254919f 0xfbc1f580530611 0x8dc40d811a8613 0x8a40e4815891a7) (w 0x235629688bb0a8e 0x235e24a824f09e9 0x15ce1f085730c09 0x123a46cc1f309c9)) (q (w 0xb6c01b48db894a 0x6460c880218042 0x181a16dc47309d1 0xd5443048c39186) (w 0xea41d280c911bb 0x23761af88dc91bf 0x13a2470c6730aa5 0xf4c45148e388d2))))) (q (q (q (q (w 0x4643e3842c9147 0x45a3e3c0690682 0xdac18348e581ca 0x48c34a48e78532) (w 0xae41dd48e98cf2 0x23b61fd83e491d7 0x1a6a025c0530095 0x17342f348ef9182)) (q (w 0xbbe00182ef0ace 0x1852478c4bd0935 0xd2c26c46159162 0x4a434d446b88d6) (w 0x206e40d82369163 0x88c479c4bb02b1 0x23d629688bb1156 0x136247bc0c50d35))) (q (q (w 0x11dc23048f9867e 0x10b419f871491f7 0x41e08386b691fb 0x19d62a986750c01) (w 0x16243df48ff8752 0x240e33785529203 0x231a482c407118d 0x30c34d490787f6)) (q (w 0x199c334866e9213 0x243629d85531217 0xea22ecc5d90521 0x24241d448f791ee) (w 0x244628784fa921f 0x162408b49138882 0x22ec47988aa922b 0x245e3f7852c91e7)))) (q (q (q (w 0x13fc48cc3b50152 0x1c3248dc50f0796 0x2a406a491d885e 0x246e369891a923f) (w 0x246e48d82c7065d 0xecc1ca891f09fd 0xef445549218776 0x14a41de88f69247)) (q (w 0x17f4310845508d2 0x1c042a986710cbe 0x1c44151841511ef 0xf0c34d49258a1e) (w 0x1c341e988f4924f 0x13ec21b89249253 0x185c30049258a1e 0x23fe06888fe8c03))) (q (q (w 0xa8c20a892b8e02 0x154c4858540925b 0x1c4449687069217 0x24844928708925b) (w 0x1c2c48d8707058a 0x84400581a89237 0x24962b886769243 0x246a497c55304ae)) (q (w 0x125c488491b87d6 0x173c2da491b9236 0x154c11b86770b6b 0xecc01583b48b9f) (w 0xcba498c3cb0057 0xe5421749338536 0xccc013832e926b 0x24e63e58426926f))))))) (q (q (q (q (q (q (w 0x24c438489371259 0x1c22496c91b0e16 0x245c27f4931924e 0x246c00386d30a1e) (w 0xcda48bc92d077a 0x24b61e682bb0046 0x140428b86d30421 0x245c28bc49709f6)) (q (w 0x145c1f5891b000e 0x109a28bc91b000e 0x10ca30ac4d90c2a 0x16d411d4917823e) (w 0x145e48985169237 0x22ac2ac88a30e19 0x155c494493b8e2a 0x110449d84b70e32))) (q (q (w 0x145c28784fb09fe 0xeca28bc6d3052e 0x19f2494c02b058a 0x20c08f81dd0116) (w 0x140c486408380ca 0x1c642aa84fb121b 0x28c0928106927b 0x19f403b8011015a)) (q (w 0x109c2a0835104b2 0x19ac33686110cca 0x15543698553118e 0x24b419987151246) (w 0x18444918426820f 0x15542a9866b0cda 0x1c1c19f89238e2a 0x41e38a8107125b)))) (q (q (q (w 0x24fe1978937058d 0x13e438a8107125a 0x13fa083c3fb0816 0x128c49e8107121a) (w 0x1c542aa831d0632 0x1c641fd840b0972 0x41e28b8299097a 0x10ba496c3cf085d)) (q (w 0x24b449f493d877a 0xef4151892a9283 0x24b421787091257 0x105438c85551287) (w 0x250438387110e2a 0x12f425c81070e1a 0x41e28b82990632 0x6a24a0c4151285))) (q (q (w 0xfac385494380a2 0x145c14c8319020e 0x12841138920820f 0x41c22084fb0a02) (w 0x145c14c83190982 0x4ac21541078da6 0x19b433e861106a2 0x154c008866b00ee)) (q (w 0xccc49b893f06f2 0x145e38a85590da6 0xcfc49185591219 0x41c25185170e0e) (w 0x12f438c83fb0e2a 0xe4c45545178816 0x145c14c8391121b 0x23ca28bc70d020e))))) (q (q (q (q (w 0xe4c369852d048a 0x145c25c82990722 0x23d427e4517820e 0xc6414c83910726) (w 0x41c3698517092e 0x137404183288a2f 0x184432085eb085a 0x17e42fe866d0cbe)) (q (w 0x249c19f840d074a 0x17ae06881168107 0x1c1c15183530105 0x155c18c831d127e) (w 0x1c5438684bd0e32 0x1c241b782990972 0x41c28b870b06ea 0x2432041c4a30e22))) (q (q (w 0xe9228bc2991146 0x21b415185f98cea 0x15541de893f0e0e 0xc6425e8719085e) (w 0x1c241a987150a2e 0x1c440838083125a 0x19d6451842e8a2f 0x20e04185170972)) (q (w 0xa4430c86610ba1 0x174630786588a2f 0x14c2297c7ef0a5d 0x23ce23d8461030a) (w 0x144414c84c102b1 0x23cc29688f58726 0x6a4250490d8882 0xc64260800b1243)))) (q (q (q (w 0x152a491c29906fa 0x143414c839111aa 0x23c33e48d5897a 0x109c2148351023e) (w 0x14ec33386690c26 0xfc2309c40b07f6 0x184c385837b104e 0x12840b781870306)) (q (w 0x11ec18c831d08c2 0x143447a82990e32 0x128c36985030726 0x5be0418441020e) (w 0x11a422f83ad0a5d 0x2024383833f0c2a 0x1b4c14c837d0632 0x5bc27e80b10946))) (q (q (w 0x5be08380830882 0xab428485d10bbd 0xcfc1a58221003a 0x109c29d83a5074e) (w 0x19a430886650bf6 0x15cc30286070cda 0x70425082e107c2 0xe0c1b684cf0e12)) (q (w 0x102c1fd816f052e 0x13b4387870507b2 0x114408383530946 0x14d438a80830882) (w 0x12844a183f082df 0xdbc14c83190982 0x5bc3858441030f 0x41c46a87190106)))))) (q (q (q (q (q (w 0xe4c491416f8da6 0xf6404184410da6 0x243218ec107125a 0xdf41c8843104fe) (w 0xf6418e84fd0162 0x24b404186d30882 0x5be083816f0e1a 0x1b4c0b781870e15)) (q (w 0x5be0418441020e 0x1fba0c3c5d30521 0x243447a84fd0162 0x41c041844111e6) (w 0x5be0b783bd0da6 0xb0a18ec33f1271 0x130622f8461005a 0xcca297c4730a51))) (q (q (w 0x4418184a110d6 0x9419a45738882 0x15cc15e84670ba3 0xc1c49045738882) (w 0xb0c0b884668ba7 0x130423b85d3000a 0x1b4c2b945d38882 0xdbc1b685d30976)) (q (w 0x12ec25c829906e6 0x20c08386d302de 0xa641c9852882df 0x1c3425c84731146) (w 0x1c642aa85570e2a 0x1b4c041816f11aa 0x3d412b4083820e 0x5be2868546820f)))) (q (q (q (w 0xcca1b9c3fb1271 0x174e24f8573809a 0x22c446345df85ea 0x181620583fb0bf7) (w 0x1c6428687f10351 0x127c36985df0c0a 0x19442645df85ea 0x10aa212c4250666)) (q (w 0x184421286059162 0xfec2a9866b0cda 0x109605c82f50816 0x109438c850d1155) (w 0x20c2ef83bd076a 0xcfc2058372884b 0x24a41de87150e0e 0x177e0b7871886e7))) (q (q (w 0xa64041842506e6 0x109617c83ea86e7 0xa641b986138e16 0xdcc496870c86e7) (w 0x19b4308860486e7 0xfec333c5530cd6 0x209e2aa85de8fe3 0x237446780cb0755)) (q (w 0x186c21f845b02ce 0xba414885d70c1e 0x109c3db83c1077e 0x18442fe86210bda) (w 0x19cc336865f0c8e 0xa8c206866b0ce2 0xbd449f45ed867e 0x154c2f687070ce7))))) (q (q (q (q (w 0x1c3c368870507f6 0x1c5414c830d090e 0x1c2420687010e22 0x235649384268bdb) (w 0x1034335866d0c22 0x184a206c33f0aa6 0xa622f6c2990bda 0x250438848f58ce6)) (q (w 0x1c1c0418715104e 0x13b42f6870d11ea 0x20c38a882706e6 0x20c2ef82990c26) (w 0x233c07983e486e7 0xd7c1aa80cf11be 0x19a430383a50752 0x19c432f85fd0cde))) (q (q (w 0x10cc09a867c8bdb 0x10dc22a45fd8686 0x184e1de890e8c0f 0xa42337c0f507c9) (w 0x10dc27d48cf8bae 0x12ce0db84b291bf 0xccc27381bb10d5 0x231a486c2f5093e)) (q (w 0xef42fd490f8252 0x155c38384151252 0xcf42f645fb87f6 0x1c3c3688705084e) (w 0x18441fd8557082a 0x11c22f6c66b0cda 0x19ae22a845b02f6 0x183c30d862b087e)))) (q (q (q (w 0xf041df82910bae 0x19c432f86210bda 0x17ec38482a30aa6 0x1c3c36887050aae) (w 0x1344186848709da 0x243438384150e22 0x1b4c041829906e6 0x17b61e789288baf)) (q (w 0x127417e81bb0351 0x184c21a45fb8936 0x188c32385ff0502 0xa8c2fd843708aa) (w 0x139c23485ed0e12 0x10542eb870d09c6 0x20c369890d0e0e 0x177c1b982990e22))) (q (q (w 0x3d438145d78106 0x17b60dd84e68bbf 0x1b4c1f780510352 0xa422fdc2f9093e) (w 0x17ec38546139122 0x20c14c83730bae 0x175e1e5891886e7 0xfec48745fb8da6)) (q (w 0xef40b7869b0e32 0x143c14b893b1156 0x188e0fb867c8c43 0x9f4296466d8256) (w 0x139c3368907077a 0xf6445686210a1e 0x41c38146218106 0x1822336c1fb032e)))))))) (q (q (q (q (q (q (q (w 0x155c31046718c2e 0x1c34041816f0e32 0x14b413e84e68c43 0x17ec31088a31156) (w 0x143c27f82970106 0x9fc21845fb86e6 0x1c3445186218a5a 0xa8c43688f70aae)) (q (w 0x1c241f582ff0e0e 0xa5c38886d30bae 0x224649285528baf 0x1c2c0b785d70e31) (w 0x10dc27f80830bf6 0xdce1b9850f09f6 0x1c2a2ebc0d1046d 0x224412945fb882e))) (q (q (w 0x126c02a83069123 0x151c38c4307893a 0x23241f148f787f6 0xa8c19248c98aa6) (w 0x243e15187b6921b 0x13ea48cc1bd0351 0x14842604921926a 0xbd4491c92d085e)) (q (w 0x126c27d89210532 0x248604183730882 0x185c30480f511d9 0x102c33687030b86) (w 0x185e15c83b28c13 0x1c62336c91306e5 0xbe4385854d0c12 0x2484386866d0532)))) (q (q (q (w 0x126c02a891905c2 0xdcc41484410a02 0x138a1b9c6d30106 0x1ffc2a9460988e6) (w 0x1b4e03481188cdb 0x110a3ffc89d06e5 0x50c0b844438292 0x111e0a4844682e3)) (q (w 0x6aa0d4c1450351 0x51c10941ab828a 0x8460a382108427 0xaba3f7c1470fdd) (w 0xa2417842af850e 0xbb614482ec85e3 0x11c2237c44b08dd 0x113c28544718896))) (q (q (w 0x142622785088a17 0x82a106c13f0419 0x4ec0b4420b827e 0x12d622684b482d3) (w 0xda2258c44d0961 0xa2c1b243698516 0xd9e145836686cb 0x5b20d3c13d034d)) (q (w 0x4ec0b5416d8276 0xab614382ac82d7 0x10f2155c2870555 0x50421d443d8282) (w 0x10fe0a0843e8877 0x1efa3f6c4110fd9 0x102c47647bf882e 0x16a609f85a891db))))) (q (q (q (q (w 0xbba435c14510d5 0x4f443242ef8512 0x1f1e20e87c690cb 0x2372483c40b120d) (w 0x156430a48dd8516 0x20de41a88368c2b 0xa2b2c5650005 0x157c00145678ace)) (q (w 0x15862b080028abf 0x27a001c5630005 0x162c0a8409f8aee 0x15de2c681508ac7) (w 0x5422c5c58f02a1 0x175414841518b22 0x154e33b85528523 0x15ea2bec6690af9))) (q (q (w 0x197c04f457b8cbe 0x15d63238574813f 0x176a2c6c6610c31 0x198c2af458f8cc2) (w 0x15de33185768abf 0x61a2b0c65d0ac1 0x18fc00141878cba 0x162e31f858a8007)) (q (w 0x1592148c63f0521 0x183c46745658c1e 0x16662e685988b23 0x422b3c5cd0acd) (w 0x52400841438286 0x5160a280108293 0x420a3c1470021 0x1bb400845cd8dba)))) (q (q (q (w 0x176e37780108bab 0x42307c6fb0021 0x1bcc00846198dee 0x2600481588023) (w 0x562006c00d02b1 0xa3421e400f801e 0x10ee146843a82b3 0x56221ec28d087d)) (q (w 0x112421d41598892 0x10f6224843c8877 0x1f1a21fc41b0bd5 0x155c48345eb8256) (w 0x191e20d88fe8c7f 0xd4c21783bd0bf1 0x8bc007465d86e6 0x1c5413c827d03da))) (q (q (w 0x1484217465f904e 0x138c273818f0cbe 0xa8c32e88270e2a 0x23d405280b10e0e) (w 0x20c456870906fa 0x1ffc14b871106e6 0xccc026883e814b 0x19761408434809b)) (q (w 0xc7a052c92d0149 0xfc402881a9037e 0x20c05282f9093e 0x1fbc29640a58ffe) (w 0x6a40ab82108cbf 0xa0427346618162 0x198449184fc8cc7 0x20a444e82f500aa)))))) (q (q (q (q (q (w 0x20c220849b06e6 0xb9c48640a5814a 0x29422184fa8cc3 0x19de14c89350cd3) (w 0x1ada36ec27b0a95 0x226c33b46ed826e 0x240a346778532 0x3d446046ef801a)) (q (w 0x1ada379c11f0d36 0x1bcc21946f781d6 0x13f2379c7dd0ade 0xf3c1bec37d0162) (w 0xa5c2218669085e 0x151a334c0a50cee 0x1bcc38146fb8986 0x10bc1e78709115a))) (q (q (w 0x30c1d346f38e16 0x1ffe3ee86010f8f 0x9541f2848d0a85 0x1604401882b103e) (w 0x3d446083ff04c2 0x47c09b869b0d6e 0x1c0c49684330e12 0x294389850d0e32)) (q (w 0x16aa246c5510a06 0x123437945438aca 0x20fa246c70b0cd2 0x15bc460466985ee) (w 0x1c24436869b0fba 0xbcc219811f125a 0x1bce1f783eb01c2 0x21b444dc2f3127d)))) (q (q (q (w 0x10bc1de869b0ffe 0x1bcc1a983750e12 0x22379c677091a 0x1c5427581ed03e6) (w 0xbec18c8147104e 0xfac05685110a42 0x209e1f784fb0a02 0x1a41f882f30e0d)) (q (w 0x19f4460811b01c2 0x1c0408f80c5118a 0x180c3eb84330aa2 0x1a6c41383530f8e) (w 0x10bc49683bd0e12 0x29422186f30aa2 0x1402246c677091a 0x46233bc4fd0726))) (q (q (w 0x209e19586f39062 0xcd4197804f0615 0xed401580d490db 0x13a40e384cc913b) (w 0x9ec21948ad89c6 0x23fe31988e0919f 0x236e389871511b6 0x132a483c2250421)) (q (w 0x151c486c54b0392 0x33c06485669227 0xf92490c11b1233 0xffc07585411002) (w 0x4d4219480184c2 0x15762ae853c826b 0xb9c400c8010e05 0x19b403483269247))))) (q (q (q (q (w 0x1adc2fe81350cfa 0x1c5425282e71246 0x1c022fec0a50e26 0x4dc219466d8c8e) (w 0x1c2414d866c9247 0x1bb2336c809065e 0x19b417084331002 0xef424685fd0e0e)) (q (w 0x1c4c38a84a5085e 0xa0421940a5814a 0x11cc336c4e90bfb 0x188c27446ed891a) (w 0x29637680a48c47 0x340078009107d 0x20061a984fe8ddb 0x1c6428688cf0a95))) (q (q (w 0x1bcc19340a5814a 0x2302379c0690686 0x1a6c35b88c181ce 0x242a492c11f026e) (w 0x242e3898715094a 0x1c52379c1270de5 0x24241d34935894a 0x24ee27187149273)) (q (w 0xcca4a0c04505d9 0x1a4383894385e6 0xa04274494580ca 0x30c4a2884c928f) (w 0x19f4219811f0d36 0xd4c1f74945918a 0x24b44a287089293 0x29633a80a50e16)))) (q (q (q (w 0xdd41f582f31071 0x19d405285fb106a 0x1c6428686dc814b 0x29605284330aaa) (w 0x29438a8473128d 0x14ea052c48d0866 0x91c376448d8946 0x2e41dc45fb848a)) (q (w 0x151c25184d88dbb 0x20e628184ee906b 0x16443154945886e 0x252e2c8863a928f) (w 0x4524a6c04f107d 0x1f8208ac2a300d2 0x20fa3f0c3a900ca 0x253e1da802b014e))) (q (q (w 0x25461f583ef00a6 0x24dc41f495386d6 0x1b4a4aac3e90096 0x4dc33e86b701ca) (w 0x1362369c11f0272 0xf4c2174957894a 0x8a437649598532 0x151c2a584bf12b7)) (q (w 0x257628c88bb0a5a 0x257e2b385e10559 0x1c0a489c5191225 0x1b4e2a987d70da6) (w 0xd4c4b0c2e107d5 0x17bc1d5832512c7 0x259640587dd102a 0x2da4b3c3530769))))))) (q (q (q (q (q (q (w 0x28608481050142 0xaba05bc0270775 0x9bc35b49698bba 0x25b61a983b292d7) (w 0x25be3db83e10536 0x138a4b5c96b0a99 0x9bc2a649718986 0xff435b84c312e7)) (q (w 0x25de0fb84ea92eb 0xa64289826f0a95 0x25ee13486ec92f3 0x138c27384770386) (w 0xd9a4bec4c30a92 0xb9c46543678c26 0xf8419184269197 0x205441587fb074a))) (q (q (w 0x25fe40589030fba 0xc9c3db8019055d 0x128c4b942af867e 0x260e03988609303) (w 0x25fa4c2c1f709cd 0x159c2f0497f86ba 0xabc1b1803b0032 0xf841f287b7064e)) (q (w 0x4944b542af867e 0x126c17083e08bc3 0xdcc2208353130f 0x262e2b4863c9313) (w 0x240c31788df091d 0x4a421448df85ce 0x263e0f786ec931b 0xe0246bc8d707cd)))) (q (q (q (w 0x26461dc83b30156 0x14ec29f81b90961 0xa5415b89908963 0x265615b845e9327) (w 0x2624183c293060d 0x13a24c4c3d90882 0x130c38c499783ee 0xe0c1c482990a76)) (q (w 0x5419549998946 0x126a4cdc2a50752 0xdb427d499d8882 0x22c4216499f8a26) (w 0xc5418883249343 0xfc00a85669347 0x152a4d2c329064a 0x25c1b449a784d2))) (q (q (w 0x26824d4c3a50752 0x17da4d5c7dd0ff6 0xea404b8369134a 0x11d43e149ad874a) (w 0x123c38949af8106 0x26a414d8323135e 0x1b9430d85f302b2 0x1c14387833d0b22)) (q (w 0x26be38b84a30e22 0x26c619e829d1359 0xa42309c6131351 0xd4c2fa83730592) (w 0x1c1438783a51352 0xdbc1b949b38e2e 0x9c437649b58532 0x61c3058408936f))))) (q (q (q (q (w 0x26e61a984fa8c17 0x13c4277809d06c9 0x12e417c849a9377 0xddc07c883e937b) (w 0xbc24dfc3eb07e2 0x27061948325007e 0x1bc2b380bb0d35 0x108c2ec8119022e)) (q (w 0x1b44382870f067a 0x26840098401080a 0x38402980f7107e 0x1adc1ba83eb07de) (w 0xddc41f4423880e 0x137c18b84b29387 0xdd44a844b389b2 0x27160fb828492a3))) (q (q (w 0x5c24e3c2f91369 0x6f40d449c98052 0xa6423489949397 0x126c25184bd09b2) (w 0xa6c4b087b6939b 0xa4c26749618766 0x267425080830382 0xb6423049cf8882)) (q (w 0x1bc43049d188ce 0x275615f83b893a7 0xdfa4ebc2dd0fe5 0x10944ecc3f1015e) (w 0xe92212c29705f2 0xd4c1d249db8546 0x277e061884c93bb 0x13624f0c7c30e21)))) (q (q (q (w 0x22b219dc33b095a 0x259a4f1c29308ea 0x1b4c21a49e58172 0x279e17083f08da7) (w 0xf8a4f4c5df07c5 0x249c46349eb93ca 0x103438a49ed9162 0x27be1e88298881b)) (q (w 0x10aa4f8c5030a55 0x11f446c49f38f96 0xbe40de82990dda 0x126c24e85190a36) (w 0x27d625b887d0a9a 0x27de4e085e30dc9 0x243c1e082a30622 0x10aa487c38b067e))) (q (q (w 0x251c23749f9824a 0xb54200840513f7 0x1374215842d02fe 0x1f7432287fb09b2) (w 0x14e424749fd91c2 0x2806016817093ff 0xfc41a982e10c9d 0x280422f464f87de)) (q (w 0x1fec4fc4a0188c2 0x14b24fcc33f0fba 0x22bc1154a03877a 0xb441f837706e2) (w 0x8aa1b8c45f08c2 0x2816239852f0726 0xdc4503c49709c5 0x11cc1f783f1060a)))))) (q (q (q (q (q (w 0x28264798a0086e3 0xf2c1f582f90531 0x282445782d7075a 0xb622f8461005a) (w 0xb45028a0707d5 0x125c4bb48af88e6 0x281e25c84e2940b 0x2bc1c889ef06fd)) (q (w 0x19f45038a0507d6 0xb407083bd0bd6 0xc842398371115e 0x82438043718e1a) (w 0x10ec1bfc36109ea 0xa74372858d0ab6 0x1bc1c189530e12 0x1edc19382990032))) (q (q (w 0x128c24d82e105f2 0x11a423c84d90676 0x1b44382870f1412 0x17ae19f8451090e) (w 0xe0c372837f0ab5 0xa6414e801900de 0xbe438487b7064e 0x1c3c1f583b305c2)) (q (w 0xdfe19f86d10e0a 0xd4c27785390c09 0x117426c833b06fe 0x202c42a846908f2) (w 0x1fec47086450ffa 0xe0e21b833f0fba 0xe741bf84050639 0xfac17087b70536)))) (q (q (q (w 0x140c1c9870909de 0x8ac294829512a6 0x1c5c2f584370706 0x1ff440588550e32) (w 0x26821bfc8e10c8a 0xcfc1bf8383877a 0x1fec38683710e2a 0x3241d543718fba)) (q (w 0x1414258437f86c2 0x156c31d86e50802 0x1bc039837f0aca 0xc94195833d0672) (w 0xc144a787090546 0x1c3c1f583ef05c2 0x12c624386d10e0a 0xa8c2f5c9270749))) (q (q (w 0x22be1a987110e12 0xa624f7c4b90935 0x282e1158a0588fa 0x1c5c25888af12a6) (w 0x26f426887110e32 0xce44e944b1888a 0xc941958357067a 0xa8c4cd837f074a)) (q (w 0xf441e58298915f 0x22bc4b183a49337 0xef44cd87090546 0x1c1438789bd0962) (w 0x111438887170da2 0x10b4487842a8963 0xa8c4b28329021e 0x1fec47087fd090e))))) (q (q (q (q (w 0x156a4b1c33f0fba 0x1c0437284f30412 0x10b421583c50a72 0xecc34d83531162) (w 0xa6c153829f00de 0x126c17087b7064e 0x11a426c833b0946 0x1c1438789530456)) (q (w 0xcfc38c87170da2 0xcfc4b187090706 0x1c4422284b10e2a 0x1ff432287fb06e2) (w 0x1f7440a8855103e 0x1c3c405890311c2 0xdc6385870d0e0a 0x117a258c0510351))) (q (q (w 0x11e44ca496588f2 0xadc1bb83b2932b 0xbe41828299107e 0x10041df842693a7) (w 0x117c16b84c0941b 0x283e19f89aa8983 0xcac1df806f1305 0xcf4151837f115e)) (q (w 0x17ec29548af8672 0xa5423e822a9307 0x284e07282549423 0x70c50ac18b0dd9) (w 0x1534272851b0a62 0x285e25b887d08e6 0x11e401689450a51 0xbe41928299073a)))) (q (q (q (w 0xfaa016c32105c2 0xb44d0494593b2 0xb638b8709128a 0xafc23c802908c9) (w 0xbe44e9829913aa 0x22ec428895a9343 0x13bc281854b0a5a 0xd4c4d089cd086e)) (q (w 0x257438b802d12c2 0xb650b8715067e 0x256e25f88510a99 0x1ff432287fb0059) (w 0x202c47087dd10aa 0x26861de8a0e805b 0x146c0e188d90dd9 0x21f4239854d09ca))) (q (q (w 0x268438a48d9896e 0xb601688d9139b 0x11a422988390a51 0x10b421583c50966) (w 0xecc34d83531162 0xb84192829b053e 0xcfc24387050e1e 0x256c25884a088a7)) (q (w 0xb543da846a8963 0x17942f181870c6e 0xee414d89a31382 0x45c21580b90716) (w 0x384458833f085a 0x258c384845307e2 0x14d424387050e1e 0x19143fe880b10aa))))))))) (q (q (q (q (q (q (q (q (w 0x1f743fd856f11c2 0x268438589f50e2a 0x1c4422289f50e2a 0x1c2c3868717005a) (w 0x7b4376402d86e2 0x28221b8c4e70316 0x22c44fe445388e6 0x12ce22887050e1e)) (q (w 0x27ea3dac9c30765 0xcfc259483982fe 0x236638c84530e2a 0xddc4adc0f707dd) (w 0x258e4df82fb107e 0x114c38a84a511b1 0x258c35b48d98e32 0xafc38c88c7080e))) (q (q (w 0x4a4223847308be 0x11cc260899b0d36 0x111c46c83bd0642 0x1c3c4fe48d98e26) (w 0xcfc22887190e0a 0x236438a84a51162 0xc2246cc7190e26 0x8ac29482970726)) (q (w 0x264037855a92c7 0x1b94458884d122a 0x13bc27a830d0a0a 0xee41a982990172) (w 0xa7c38483b312a6 0x115414d82a3054e 0x1c3c508896308d2 0x1c6419086d10e0a)))) (q (q (q (w 0x202c42a889f0872 0x1c5c38688d90e22 0x80427849538e26 0x16642b481a70a0e) (w 0x14ea0d3c6d10e1e 0x69c2ec84010a0a 0x136426e81af08da 0xbac172846b0922)) (q (w 0x1c5446d833f094a 0x190421c87050e1e 0x202c42a87c90cca 0x69e38989030c5e) (w 0xa8c19189ff1375 0x18ac2f981af8cd6 0xce420085910dca 0x10e421688c7067a))) (q (q (w 0x215444f87c90c22 0x22c4481862f1016 0x69c2688953077a 0x1c3c38c88d90e22) (w 0x1c3438587170e0a 0xc920d3c02d0e26 0xa8c30085ef115e 0xfcc07088ee85cb)) (q (w 0x13bc1a982e505c2 0x115423485290a06 0x1b44382870f0546 0x22a422a43f38ade) (w 0xee41a9829b09de 0x38448a80b9076a 0x1f741f987090c9e 0x18bc4058855113e))))) (q (q (q (q (w 0x1c4445884391206 0x1c32282c45307e7 0x1c5419f842d1262 0x1c2c22381a70a0a) (w 0x1c4c3e486110e2e 0x1c0a283c70d005a 0x122c13986b71426 0x146c12c84ef0dda)) (q (w 0x128c2a3854d0a06 0x2824234847b09b2 0x1904283896106a6 0x21543ee85ef0f92) (w 0xcfc48188031016 0x111c0d385050e2a 0x1c5c385802d0e26 0xfcc38688b10e1a))) (q (q (w 0xb4389870d0e2e 0x253a1f9c70b034e 0xbee1f583ef05f6 0x11cc26089711335) (w 0x11a429088348917 0xc8424589cc8a0b 0x5a42b285968917 0xea4175817b0036)) (q (w 0x115422d837f0c8e 0x1c1438782a305ca 0x6e30084390da2 0xcf42b383870bb1) (w 0x2fc05d806f09de 0x464281842d118e 0x1c3c2a385e1122a 0x1f2430886d10e0a)))) (q (q (q (w 0x202c42a87dd0ade 0x4a426188fc817f 0xc3434d80e1017e 0x6c384899b0c9e) (w 0x184444f88550c5e 0x1f243ee880b1206 0xef424587110872 0x1c2c38b81a707e6)) (q (w 0xb438984470e1a 0xb617c88f08037 0x1c5205fc4b107e1 0x5a6234847d09b2) (w 0x13ba0bdc42f0035 0x25220d3c80b10aa 0x30c08b83a701c2 0x1a6c1de8433023e))) (q (q (w 0x1c2c3ee86010ade 0x6c0bd83cf0e12 0x1c5c493897e8037 0x1c3400d871907f6) (w 0xb9624684e282f7 0x11cc297837f8a06 0xcfc30243f38e32 0x199430883f30e2a)) (q (w 0x1c3438c83fb0f92 0xd4c4f443f38036 0xfec1908a111252 0x6c3ee86710e32) (w 0x1c5419f87f08917 0x5ec38483f30916 0x5ee00d870d0e32 0x11621f9c9eb022d)))))) (q (q (q (q (q (w 0x23cc376448b88d2 0x12c6139854c891b 0x22ec4db4507897e 0x17ec29845998a96) (w 0x146c376847b0bc3 0xff435b85070b32 0x1c5419f801b0cce 0x17ce386817b142e)) (q (w 0x11fc272818b0a61 0x91c2984667896e 0x128c26c84690fe3 0xcfc4b986670e2a) (w 0x146c37686670e2a 0xff435b85070b32 0x1f24320817b0e1a 0x146c37645998036))) (q (q (w 0x1274273887d0376 0x1782333c4b70cce 0x128c25f84d908d2 0xf141e3894a906b) (w 0x6dc34d830d0f66 0x120c26f84d90532 0x14d4382870f08d2 0x1f2419f831d0c82)) (q (w 0x146c28c86ed0bc2 0x111418384848bc3 0x141e28386b6860f 0x1c5424385e113f2) (w 0x17cc2cc84450cce 0xc1a2ccc70d02f6 0x20d42cc85291176 0x19043338715067e)))) (q (q (q (w 0x5ec2f984450f92 0x6c1ec83210e1a 0x24b43844307885e 0x9c413986ec8b33) (w 0xff435b854d0bc3 0xd7416682ae8be7 0x128c2f988cb063a 0x1c5419f87b709b2)) (q (w 0x1c14228847308f6 0x5ec38682e70da2 0x17bc3e4864108d2 0xc1c38987dd0ce2) (w 0x159a157c7170036 0x1c0c46b81a506c6 0x1c3c1fc83f70bb2 0x199e24a86d10e0a))) (q (q (w 0x1c24333896d1195 0xa6c15182a7053e 0xabc388843908aa 0x19c444f88550c5e) (w 0x1c5c3ee880b1206 0x6c183871305ce 0x1232157c4690e1a 0xb3c41c448d898a)) (q (w 0xcfc3db84dd09b2 0x1c3c251848d0e2a 0x118a246c4510e0a 0x1edc14d85f3030a) (w 0x146c24684e30e2a 0xfdc1fc85290a62 0x13c4103870088c7 0x10e438185290a06))))) (q (q (q (q (w 0x17bc42a84630e22 0x1f243ee880b0c82 0x1c4c17384470e2e 0x5ec386801b060e) (w 0x13242a64463855e 0x12344b7893a8993 0x1c244c98299061a 0x17bc338835d06b2)) (q (w 0x1f243ee88cb0c82 0xb9c223871707b2 0x1c3400d83070e26 0x14a428d851908c6) (w 0x1c0a0bdc17b055e 0x14a428184f1049e 0x215431783e5092a 0x1f7440589030ce2))) (q (q (w 0x118c0bd87110872 0x1c4c1738717055e 0x10c20bdc01b060e 0x16640bd801b124a) (w 0x5ee0bd87dd0ade 0x1a6c31f81310c45 0xef418e871508e6 0xabe00d83fb02f6)) (q (w 0xff435b85e10a95 0xd661fe8506860f 0x128c35b85e10a9d 0xcfc18e84d907fa) (w 0x11ec3e487150c82 0x6c234852108e6 0xabc38c817b077a 0xcfc3f9871488c7)))) (q (q (q (w 0x5ec1de89aa891b 0xabc38c8507891a 0x13a438a454f88c6 0x280414d81830f6e) (w 0x1f742f7845f08c2 0x153e231854f088e 0x153c17385070e25 0x118c15787190036)) (q (w 0x12e44c242af8e1a 0x1c241a0899b0cfa 0xc744bf84270e2a 0x1c340bd83bd07f6) (w 0x1c5c00d87c90c22 0x1a6c47b898c884f 0x1c341de899b097a 0x148400d87c90c22))) (q (q (w 0x118e0bd84270e32 0x2632283c35d13b5 0x1154153829f0cce 0x118c38982e70872) (w 0x1f24308870d08d2 0x202c42a889f0ce2 0x1c2434d89030c5e 0x1c443ee86010a0e)) (q (w 0x1c5c00d83bd055e 0x4bc4b5446382f6 0x1c6425e848d085a 0x1f24308870d084e) (w 0x141c384869b1336 0xabc38887dd0c02 0x5ec38b801b077a 0x25dc33e442788c6))))))) (q (q (q (q (q (q (w 0x263438641318262 0x118e34d87c90c22 0x153e0bd848d877a 0xb9c153829f0ccd) (w 0x5c333429f8872 0xc94195845b067a 0xb9c21c854f053e 0x215431784270e26)) (q (w 0x240c2f78671113e 0xabc38887dd1016 0xa7e38b801b0e1a 0xd7434d83bd0ffd) (w 0x5ec14f83cf0e12 0x1ffa00dc01b0e2e 0xf3c384869b06ba 0x13041d6837282f7))) (q (q (w 0xa7e3e1844105ae 0xa9e1b982d9076d 0xd0427381ef0cf9 0x11e44e389ce855f) (w 0x109e2208a08876f 0x18522a7c08302dd 0x15222ccc33f094a 0x9b437645f38946)) (q (w 0x11cc22146158452 0x14842cc84fb0e2a 0x16661de871308d2 0xfaa311c0c1022d) (w 0xdd44cd87b78632 0x4943fd842c8fe7 0xcfc28286b70c92 0x11cc23d87150bc2)))) (q (q (q (w 0x4a431f4505877a 0x19261de870d0d36 0x231c2cc81310e29 0x18442b78423063a) (w 0xdcc34d87c90fba 0x1c341ba83d10fe6 0x6c324870b077a 0x1f3c2e284548263)) (q (w 0x1c4415183a50bfe 0x26d41a982f9133a 0x108e38583730106 0x13ea2ccc33f12ad) (w 0x1c4422182a313ba 0x166438a84730b8b 0x1f243ee86410c02 0xb7429084230e26))) (q (q (w 0x19241de870d08d2 0x108e09887090036 0x17bc30084011359 0xcfc15187dd063a) (w 0xa7c49587108fff 0x4c4384801b0642 0x26c441c429f8846 0xc7450684dd080a)) (q (w 0xcfc25285990ffe 0x17bc3e486410c22 0xe9241ac7dd0c02 0x123c20083231332) (w 0xce427184a3135e 0x278c26084370706 0xef427683210e22 0xc8e38987190e12))))) (q (q (q (q (w 0xb921c1ca0d1359 0x20e63e482e58cca 0xce441c84010c25 0x13ec2818383067a) (w 0xa8c22183a506a6 0x20d438a832308a2 0x19942f786010c5e 0x1f243ee89030c22)) (q (w 0x1c24211829f0e26 0x1c3c38c86490262 0x6c27686d10e0a 0x17ea098c3bd0e1a) (w 0xb74295816f097e 0x6c098850d0a9e 0x1c54183831c853f 0xef4386847308f6))) (q (q (w 0xc8e00d81310a1a 0x1c3418e897d0e29 0x6c098850d077a 0x153e12383068847) (w 0x1c34191852b0846 0x108e00d81310a1a 0x232c18381550421 0x13ec27e835306f2)) (q (w 0x1c344cd84230886 0x1c4c00d81310a1a 0x223c46f4423853e 0x232c18e83530e2a) (w 0x4c428683bd0e1a 0xc8c14f87130036 0x1c34191852b0a9e 0x171400d81310a1a)))) (q (q (q (w 0x1f7430084230e12 0x6c098850d077a 0x1fcc0b74323853e 0x72428289828847) (w 0x1434386816f0a96 0x17e2282c01b0262 0x110c15184fb06a6 0x108c38485050e22)) (q (w 0x143414f83230e16 0x4c600d83bd0262 0x140c3e483fb05c9 0xc7438a84730a5e) (w 0xa7e38683fb0262 0x136438984a31311 0x1904338833f0b32 0x11cc3e487dd0e2a))) (q (q (w 0xfec00d832108d2 0xb3419242e58e1a 0xe1404d8367067a 0xb9c46584a911da) (w 0x14ec25189890e26 0x17bc33885290a06 0x1c3c3e487dd0cca 0x6c27683210e0a)) (q (w 0xa7c38683fb0262 0x26e4465429f85ca 0x1c02191c7130886 0xa9c0fd80b90b9e) (w 0x6c11e813109fe 0x1c0c08286f6854f 0x38424f8851037e 0xf8c1f082e10bf6)))))) (q (q (q (q (q (w 0x47c1538353037f 0x5a421587130946 0x1c54242833f0b32 0x1844384870d07f6) (w 0x1f7433887c90c82 0x14b42348719053e 0x17ea0b4c1311176 0xf84170849f0bda)) (q (w 0xc8c1b9808306a6 0x6c296816908fa 0x19c438683fb0262 0x5a638c829f0fba) (w 0x10ac0ee811f0509 0xa9e12c833f09be 0xc8e1a984f7130d 0xd4c49444a986e6))) (q (q (w 0x11f425487131196 0x14fc25182a70e2a 0x5a428185230a76 0xfec098801b0642) (w 0x190430887090e1a 0x1f7433887c90cca 0x5a638c8469053e 0x128c3ee86710645)) (q (w 0x140c29d84a50e26 0x1c341fd87c90cca 0x25c2e7429f8036 0x6fc1c28367013a) (w 0x1c0414f83730592 0x12b42158713023e 0x1c3c19f831d094a 0x1f7433884ed0e0a)))) (q (q (q (w 0x14ec2518531047a 0x4c40b485290a06 0x1c341fd86110036 0x6fe38c87c90cca) (w 0xa7e00d851106e1 0x13ac33e818b131d 0xa7c38a43238682 0x140c29d84a3037e)) (q (w 0x19940b485290a62 0x1c641fd81310f92 0xb8c2c841698e1a 0xe941f083c1077e) (w 0x10f427d861b06a6 0x6fe21b84ed090e 0xce401d801710c1 0xcac1aa835f067a))) (q (q (w 0xb9c465866111da 0x1f7433885ef07f6 0x11f425443558546 0xd7c153871486bf) (w 0x148c29d853f0946 0xd5438981bf0a06 0x227c151845508b2 0x190433286010ce2)) (q (w 0x1f7440587110c22 0x1c3c23482e50f92 0xfec00d86d10e0a 0x4c429441bf8e1a) (w 0x14c414f840c854f 0x140c29d84a30262 0x1f2433281bf054e 0x1c640b4870d07f6))))) (q (q (q (q (w 0x1c2c098895082d3 0x26f20dfc01b02d2 0x1c444da82a30c0e 0xa7e234847308fa) (w 0x270415183b70e21 0x28341e081870bca 0x1c5419f831d0676 0x1c143878487053e)) (q (w 0x5a438587190e1a 0x1f2432086110036 0x202c44f87dd0bde 0xa7e23481bf0e12) (w 0x1c3427d83530bd5 0xc92153c2a30036 0x1bb42518489055e 0xa9c28185110a76))) (q (q (w 0x1c4422182a308aa 0x166438a847308fe 0x6c234829f0e26 0x199432087190e1a) (w 0x1f7430085ef0f92 0x6fc384880b113e 0xa6c15189e0853f 0x14ec25689f6854f)) (q (w 0x28341e085290a06 0x1c14387833f063a 0x5a438c81310e1a 0x17bc3e486650c22) (w 0xa7c15384870fba 0xabe00d81bf0e12 0xabc38a837f0a51 0x1f2433287190262)))) (q (q (q (w 0x229c29d42af853e 0x199438c8131094a 0xabc389829f0f92 0x128c19188d4855f) (w 0x14c428185110a76 0xa7c15787150a52 0x184433281bf0e12 0x4c4386801b0f92)) (q (w 0x243c3ff41bf8e32 0x166438983b70e22 0x1b44382870f09a2 0x190438c870d09da) (w 0x1c243ee85ef0f92 0x5a438581bf12a2 0xa7e23481310036 0x1b4438289271359))) (q (q (w 0x1c3438c840109da 0x1c2423987110546 0x17bc30081bf12a2 0x4c40b4870b0fba) (w 0xabe14f87150036 0xabc19e84210c25 0x1c5423987110546 0x13b4382870f053e)) (q (w 0x101420087dd0c02 0x2544384870d0e32 0x6c0b4870b037e 0xf040c3429f8262) (w 0xa9c4e089b30bca 0x13b4382870f090e 0x1c4c4938834855f 0x1c14387833f055e)))))))) (q (q (q (q (q (q (q (w 0x18042f784ed0da2 0x1c6420284010fba 0x6fc4a887090e1a 0x4c400d81690e16) (w 0x10844d942e5853e 0xa9e27682a7055e 0x13dc18487b709c5 0x17ec38881531402)) (q (w 0x1b4438283830546 0x249c38584ed0642 0x14c429487c90c22 0xa7c15382e50e2a) (w 0x100420289510e12 0x1f742f786010e32 0x5a4098870b037e 0x138a153c01b0e1a))) (q (q (w 0x17d44d482a3135e 0xa9c19e84210522 0x1c2414f82e50e2a 0x18bc200840512a2) (w 0x1f7448181bf0c02 0x1c3427687050e1e 0x4c40b4870b0e32 0x12ec50a41698036)) (q (w 0x17ca0dfc4e309d2 0xa7e32084d90c2a 0x22ec386833f0f92 0x143429484690a5a) (w 0xa9e0b4801b0262 0x1854157c4c50a91 0xa9c38a82e58bf6 0x5a4286852d1176)))) (q (q (q (w 0x13ea098c01b0262 0xf54369416986fa 0x6e00d8131014a 0x1882098c1390869) (w 0xb8449942a78a1a 0xc763f187028613 0x224a191c2b908bd 0xb5c49f4045808a)) (q (w 0xe443e94325865e 0xe9418483e08677 0x1c1c3ee86010ce2 0x462184c35d0036) (w 0xbcc4a2435580ca 0xa3e14782ac86bf 0xd4c1fa80e10231 0xccc14d8065074a))) (q (q (w 0x7040d44371865e 0x1c4421c845486fb 0xdfe19788090536 0x15bc45885df07e5) (w 0x14b21c1c7dd0ce2 0x1f541dc43b78a3a 0x146445543f38576 0x12f425b829907eb)) (q (w 0x202415884450936 0xa541fa440d865e 0x59e0b3870087eb 0xe0a254c3930531) (w 0x20fa1c1c70d091a 0x142a256c07900ee 0x13ae27784f50436 0xc22282c5190531))))) (q (q (q (q (w 0x1522184c717124e 0xc24384454f897e 0x22e2184c70d0706 0xbcc1bf43838036) (w 0x202c14c8469113e 0x1c4c22389950646 0x185c15c836b0706 0x6c38387170e12)) (q (w 0x166648982988707 0x11cc2cc829706bd 0xd7e2238a0908f2 0x123438689ed0705) (w 0xcca1c1c3090e16 0x126c25081c110d6 0x22b449a45c585fe 0x8ac28182970a76))) (q (q (w 0x17ae38c87130a52 0x1154180829b0f69 0xdfe1f9843906fe 0xecc15882fb0531) (w 0x140c28c84ef06a6 0xdfc23485290bd6 0x215438b87130872 0x1f244058665113e)) (q (w 0x6c38387090b8a 0x1c4422289ed0e16 0x123438683090706 0xfcc4a6833485f7) (w 0xd52184c2b91012 0x74156437f81c2 0xee200ec3a7074a 0x185c15c83090156)))) (q (q (q (w 0x19405c811a8613 0xa5415889908707 0xc0c2b984a0891b 0x17ce17a89ee8bd7) (w 0xfc42fcc0af12a9 0x5c2303c2ff0fa6 0x62415c8335004a 0x1856136897a8c27)) (q (w 0x152a324c0d10235 0xb8419946618c2a 0x1bde15883728da7 0x1ed62c886590a11) (w 0xab23f9c3830669 0x24340b742ad8032 0x24c23ffc50d05e6 0xef400d87070612))) (q (q (w 0x8841c687b4906b 0x20e618183328f6b 0x19f4428c4ad107e 0x2442435c35107e6) (w 0x1ed429d488f86da 0x1bdc1d945418a82 0xde443586048def 0x6c38387090dee)) (q (w 0xef438a82fb0e1a 0x2334385460588c6 0x1f2c49386048f6b 0x162a302c70d08c6) (w 0x137432b846d036a 0x8841a2850909b2 0x11ac29d8541071a 0x1f2448586410cca)))))) (q (q (q (q (q (w 0x1c443028713094a 0x1c143878719106a 0xbec276870d0da2 0xc721c6c4630e2a) (w 0x136603287dd0ade 0xef400d83090e0d 0x118c386893108c6 0x1ffc1f0870a8613)) (q (w 0x19f4256833105c2 0x1f7414f867106a2 0x1c5400d87070f92 0x13f405883530a1a) (w 0x22ac22182d909f6 0x22ec23486050612 0xe34286852d0a52 0x118c1de82fb0e1a))) (q (q (w 0xc2617a8332853f 0xc8a1c6c3ad065d 0x11cc297861709ee 0xa6423e88ac8a13) (w 0x127c1f9804c8a5f 0x13637b83790106 0x19ca041c473084d 0x14440df44278526)) (q (w 0x1320dfc5290a62 0x6fc41f847d0606 0x13637b837907e6 0x12241a983750f69) (w 0xa6c1c18455076a 0xd9a0dfc32f0666 0x20fc1f08091070a 0xb8417982f70e16)))) (q (q (q (w 0x128c2718469037e 0x1c3c21582d10a82 0xfcc1cd84ed0e0a 0x15bc3e486650c22) (w 0x202c44f87dd0ce2 0x13438985090e22 0xc3400d8707077a 0x223c29740919162)) (q (w 0x13422187190122 0x6c38383bd0a12 0x24604c855a809b 0x1c34231804d1261) (w 0x266a026c29f05f6 0x110c0b441bf8df6 0xa5c4be84271136 0x4b414c43678526))) (q (q (w 0x14aa1c1c4b713ae 0xf8623e884f04fa 0x11cc295818b09d1 0x131411284430dda) (w 0x4b42a584ff09f6 0xd9c1c182990722 0x14341f0850d037e 0xb92096c01b0e0e)) (q (w 0x4b4286852d1176 0x13614f82fb009a 0x4b614982b110d9 0x62e48487e10235) (w 0xbfc08c85df0e15 0x6fe19a832f00ca 0x119a14fc5910cb1 0xae4172c3230c26))))) (q (q (q (q (w 0x1244235804485f7 0x238446d862f0c8a 0x1c1438784391206 0x1c4c38a84a50036) (w 0xea4156884c808b 0x462156c80b102a 0x6940788493007e 0x163c48c82ac8647)) (q (w 0x10841a585d90dca 0x22b2156c4050802 0xa6c179845508d2 0x22b21b3c3350666) (w 0xe6c41b80651286 0xf8622f829b1212 0x1341fd86070e15 0x109e00d87070e1a))) (q (q (w 0x111c02282fb0e21 0x100400d8707084e 0x1c3402683fb080a 0x1c0a231c7190e2e) (w 0x1c3c21682ad0646 0x1c3402686d10e0a 0x1f2430884a50036 0x240c31787dd0ade)) (q (w 0xab421084b2855b 0x1c4c02284a50e22 0x1c5423187090c0e 0x1014200801b0e0e) (w 0x1c3402683fb0e16 0x1c1a022c7190e2e 0x14ba156c01b0c0e 0xfc41f782f306d6)))) (q (q (q (w 0xd9c032811901c2 0x1f74405856f113e 0x1c2c17d87110872 0x1c64386804d07f6) (w 0x6c38387090e26 0x111c23983e08647 0x1c3402683fb0e16 0x111c191801b0e0e)) (q (w 0x1c5c0228719084e 0x156c16986e486cf 0x33c1d1803d08aa 0xfbc07089150232) (w 0x13c4277809d06a6 0xb8424a848f0a72 0x219c44f842d06e2 0x18442b786010c5e))) (q (q (w 0x1f243ee89031016 0x1c3c1b387110872 0x101420086d10e0a 0x1c3402683fb0e16) (w 0xc8c389801b0e0e 0x11438c8427088e 0xec048409d8e2e 0xaa427a884d122a)) (q (w 0x227c335839d0742 0x10e4481880b10ce 0x164431584530e22 0x2741de83c10dca) (w 0x109c38984470646 0x1c14387804509a2 0x13420284010da2 0x11638c87170e1a))))))) (q (q (q (q (w 0x20fc15d87d50799 0xdd441e83ef01ee 0x6c38384070d6e 0x1c641fd870b008a) (w 0x236a048c70d009a 0x11440ac837105c2 0x18042b7801b0e0e 0xdec4ad409d8fba)) (q (w 0xd2c28b809c8553 0x1c543e48611085a 0x119204ec7050e1e 0xa6415e84750ba2) (w 0xc04179836f107e 0x1192191c3f107de 0xaf419a802508e6 0x27419180f9107e))) (q (q (w 0x13b40488709055a 0x1141548401080a 0xfec38584070d6e 0x1c1c026870d0e32) (w 0xf449740258036 0x17d433b800303f6 0xad404b89a90532 0xcd408b81190536)) (q (w 0xfbc07083550e06 0x20fc009893906a6 0x18041b8830105e6 0xab422187dd0ade) (w 0x10043688705004a 0xaa4048870909da 0x1adc00d8707008a 0x1c641fd870b080e)))) (w 0x1c24493804d0e1a 0x12c70d0122 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(13,70375053058094),(14,6937391252185562137352696987500616),(16,13356040329),(18,9298167889841197793312),(21,118761685926023),(22,1139539913509396685),(24,3122240455364105195389349438561857214248787978),(37,13892804747),(38,1008876691584155694),(65,1094507216374653144),(79,127242468005662085500534803),(80,7822266262949580742796),(82,133605763907630),(90,16616688732438838669006218255830958086),(91,968389378673074311),(95,1139539913509396682),(110,16376070249),(111,11179244855064420237338),(131,1414180314733232170),(138,2089320948503085825950879716655121),(150,1053962174002225353),(152,15101264017),(154,15100780689),(161,91819019944070),(162,94018043199622),(163,98416089710726),(164,124804368777350),(168,14905419600110310195234),(172,194621209362531),(179,56627936157703),(180,9003105606939157643476),(181,10847144907794660253702),(182,10847144912192706764806),(183,16980533484),(184,11275657350),(185,15436415143),(189,557138606627019665847280664622),(195,14647165200672710262850),(197,846837432704677987282070126624),(200,13356179593),(211,4722888963654916227154),(212,11544125578),(213,128654404575370),(215,1247046469598402444111371639101618338767916586560023041253658323443784),(223,86446867004514610306203680),(261,11289920813158069854226),(262,11289920815357093109778),(264,12081062034),(265,16241819827),(277,1135040162575352020),(327,12027736546106740891654),(328,14794739153262386675778),(335,13761721485134651785282),(339,139104530211032),(340,133605360902291),(341,12027664488512367419398),(342,1058466317546012718),(343,1139544862318100653),(365,16175128752),(370,1040455773166624966),(374,12175256455500821782538),(375,262466865186225991416331452422),(376,12175328519691929477130),(381,127008761372879),(387,76473560858391335515414574),(388,129206509478030),(398,10551960998557702684686),(402,1035947225669820618),(413,1058466323519676623),(426,1288108114817843226),(428,76473228839516006880337966),(431,626470808524605782585039831247),(434,12470404365078758055954),(436,12470512453668838203410),(441,1094503916161794094),(446,15906201738),(447,1288114715176452128),(449,1139543212648243404),(454,977399330801049802),(475,118761551495349),(484,123709622509772),(505,118761685901447),(506,1139542662556877013),(518,76473487373221644841115850),(529,1139544311086129367),(530,1090000317138518221),(541,194620672491619),(542,194621209395299),(543,1288077325875019802),(545,15705358563),(546,16242229475),(547,16242262243),(553,132506655146200),(567,1621353597059530792),(568,1621357445551554600),(581,1612416766616059942),(582,8929206035155875651785),(596,134704336044232),(598,932325396946477102),(600,139104060022941),(602,13429788193594314162220),(608,8560329705974532849870),(612,139101979771053),(620,5276345317516388974624),(629,112443752373284640605765714),(642,139104664256712),(643,846785747288966696202599587919),(645,1675407238955171892),(663,1135039612953723084),(673,11326598117525976858630),(679,1139544861915447469),(681,28992077918),(685,14351864145614343323654),(686,13614273655877214765116),(687,14499438098204019736582),(688,14647012050793696149510),(689,14315123789751604543522),(690,14942159955973048975366),(691,15089733908562725388294),(692,15089887040847405711394),(693,3449143),(694,31435871654542306642804758),(695,3514655),(696,3547451),(697,113813010866315),(698,3481873),(699,14499591230488700059682),(701,3449113),(702,3416349),(703,3383583),(707,963869287847886934),(708,19261292638),(709,14794739135668052885538),(710,3187043),(711,3187015),(712,14942313105852063088706),(713,139104530137272),(716,1139542662825214152),(719,20335034462),(721,3547439),(724,282280554095039643588122443794),(727,1364621477110136854),(730,3547447),(734,2580783),(738,129207784661199),(742,80273610948675),(743,4722789852024635015190),(745,1062978718568890507),(746,80273610948709),(747,1396163716999209010),(748,15052993570294320398402),(749,1035908187906162790),(752,1139514620849135662),(753,3187019),(756,2892111),(757,129207784562827),(758,132506990256299),(759,3514703),(761,1085496717980852429),(764,986404330763673646),(765,12416548910),(766,1843377),(768,3514711),(772,16175169767),(773,2515266406971510306941989988876316),(775,1089951383434608754),(778,139100905865262),(779,1040450275608510671),(780,1080944184179867760),(784,16376406232),(785,10551960978765553811481),(791,3416427),(792,3039595),(793,3481963),(799,563003285842886688),(801,3039535),(802,3481969),(803,576509136654090295),(804,10551960996359283408910),(806,3121523),(807,916185046192895401651203825762),(808,1950091627960090666),(814,15101264049),(815,134154915569810),(816,139104596852782),(817,16175169697),(819,276899940508696327518024208211173748053474071068131334),(820,7637875396049594531886),(822,16175136993),(823,12765570287955624935483),(824,3514715),(826,1843404),(827,133605831123122),(844,80273610948632),(873,13892698187),(875,80273610948662),(877,80273610948666),(878,118761685827607),(880,927821796849270862),(882,14315123807345938333762),(885,1008886590141939807),(886,98967590600750),(887,810746350761476242),(889,34155622747824185818685457),(895,1135006073687965820),(983,1094495120471548102),(984,1008885488952279089),(985,13429788191944845393964),(987,130306826453197),(988,1360113478899417105),(989,138554572283928),(990,2941231),(991,1288079525166710806),(992,123151745507355),(993,1094503917638443206),(994,126458467762203),(995,12617996333166656897049),(996,27717009502),(998,4722803383716452892704),(999,3481959),(1000,1914086473058533414),(1001,129207314825423),(1003,3547423),(1004,1950110317845626894),(1005,11142297321521979711530),(1006,28723642462),(1007,2482463),(1009,10551960998558575099918),(1010,120410080403595),(1011,15034171487),(1012,11142315338119512449038),(1013,1364642366287462414),(1014,1288082823433101326),(1015,12416606354),(1016,15571026089),(1017,10552469964146514575392),(1018,1139498677192310924),(1019,139104530088114),(1020,1400645325454360590),(1021,3514721),(1022,3481935),(1024,134156727500883),(1025,3416379),(1026,2580767),(1027,1008886590141939808),(1028,127008023109834),(1029,28186771550),(1030,120410416455834),(1031,3481903),(1032,14362984543),(1033,1414228693312036890),(1034,3449175),(1035,2810143),(1036,28413003779752411122548750),(1037,1292563883072307222),(1038,4722789847626051534862),(1039,3416445),(1040,34758794281953105021190166),(1041,18136064257745605194104854),(1042,139104530219186),(1043,28412671679812289194835982),(1044,1094504467595583658),(1045,3416411),(1046,127008023109774),(1047,118211393167502),(1048,2744607),(1049,1049456368438526038),(1051,64680778291616898558902286),(1052,129206508961931),(1053,14631485535),(1054,120410617798795),(1056,15034138719),(1057,126458870415455),(1058,8929278097140443013215),(1059,28411527860064937077555214),(1060,16174620839),(1061,126454307012635),(1062,576512431497592846),(1064,8670902040040435662894),(1065,127007485706375),(1066,3449203),(1067,3039547),(1068,132506721845357),(1069,118211392684167),(1070,1035947767102824487),(1071,35063091961344752762634262),(1072,2028448957264014187361744988487686),(1073,2028404384168011861222355525255174),(1074,2170465435547780508135207559380998),(1075,3416435),(1076,11142315338119445266446),(1078,1053962173465329862),(1079,13208332681418425950255),(1080,1058466322848465038),(1081,129207784038539),(1082,1139543212648317098),(1083,15034073183),(1084,15033163822),(1085,16979501117),(1086,139104597450987),(1087,15033163830),(1088,13651108582383788974135),(1089,12507342870528068485154),(1090,128657893703775),(1091,4908897753563685761874416963543066),(1092,11585073225236054728730),(1093,2974007),(1094,16980082797),(1096,4722789854223926706202),(1098,1058466323049865370),(1099,16980287676),(1100,127007486189710),(1101,8486488679886425268424),(1102,118761685926034),(1103,3449191),(1104,118211594494102),(1105,15101272268),(1106,119311240364231),(1109,1099010265910542536),(1112,6509936673),(1113,1094495120471548054),(1114,133605361361050),(1115,129207314800838),(1117,16376332457),(1118,9664118799),(1119,9335151513212882141387),(1120,10551947485558857768985),(1121,2842911),(1122,1843345),(1123,4722803383716721393696),(1124,4722789871818260496410),(1127,1843389),(1128,1292566082363932698),(1129,28411823044005510519111694),(1131,503678057627796674783938580335646133010491),(1134,2028466291749516060052333485178886),(1136,28455207006),(1137,16174678121),(1138,10551960980964577091606),(1139,64987548258139110620332170),(1140,85771570913304),(1141,1040449725517127830),(1142,12765709902292852490266),(1145,127008761381033),(1146,8671005660219757420744),(1148,111225898279994892219064399),(1149,1085494518957285542),(1151,24361566302),(1152,4722789871266356789270),(1153,27918336094),(1154,38690238350587407785787421),(1155,12685041810),(1162,576512431497625622),(1163,1843233),(1165,1950088878576943126),(1166,14496301102),(1167,12013723782),(1168,8296213658008971232580548394336266),(1169,1843357),(1170,10552551008594815541294),(1171,53332287348782),(1174,1843415),(1175,4722789853673566847002),(1176,117654254460974),(1179,13893189767),(1181,129757942251566),(1182,1843289),(1183,1035945575932575944),(1184,12175256455500821782571),(1186,1089991520709935306),(1187,13318999627365622546498),(1188,14698102867),(1191,7969961829221534875694),(1192,1094495120471547950),(1196,15101165768),(1197,120410617389203),(1198,1139539912838258734),(1199,2068998919981883390543564107759622),(1202,127008761258182),(1203,118761685434451),(1204,14462706768234112671750),(1206,118761685827667),(1209,16980476061),(1210,76473450344560079470813230),(1212,1139544310079357085),(1216,16979828845),(1218,16175169681),(1221,13466573562360965169186),(1224,8929206035155875692742),(1227,16175136913),(1229,14564384972),(1230,1094504467595583690),(1231,1139544311555875029),(1233,12322848430735546228806),(1234,67963555842068352477073370509482319890),(1235,16980541621),(1246,1085496717980950733),(1250,1085470876638642321),(1252,11275657367),(1253,12684976266),(1256,127008761258150),(1258,1040450275608019079),(1263,4722789869065521537038),(1265,1135039612953878729),(1266,118761684885527),(1267,14698102859),(1272,15570763893),(1273,4722803383716721328160),(1280,127558852821160),(1281,16376070233),(1282,132506789249228),(1283,132506923630797),(1284,127558852821208),(1285,9298249016765086073036),(1288,1135040163179331785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2208577,get4 s2208577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2208577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd4022c0650639 0xee405586168123 0x136419a409d8572 0x6c38387090572) (w 0x29c47542b58e16 0x12b442d431d815e 0xf2c4ae432390a2 0xbd4158829906cf)) (q (w 0x940228333066a 0x1f742b7801b0e0e 0x115c00f845486e3 0xf6c247866709aa) (w 0x1c4429a843909d6 0x219c31787dd0ce2 0x1964405889f1206 0x1c3c38a834b0b22))) (q (q (w 0x1c341fc83f70e0a 0xdc4389439d809a 0x1f24308842d073a 0xdc6384870d004a) (w 0x126c24e83030351 0xd6625b8359073b 0x18f41b1801f0acd 0x235c0d2845708aa)) (q (w 0x6cc3818469096a 0x130c247849509c6 0x1c14197886d05c2 0x1c2c1fc85350da2) (w 0x7e389843909a2 0xb841ef83550665 0x11a427184a3091e 0x227c00f829b08aa)))) (q (q (q (w 0x15bc338862f10ce 0x10e43ee89031016 0x11141b883590e26 0x1c2c38b82b50e22) (w 0x1c1c02680250e1a 0xbd4206401f8036 0x1c1c1b3848d0532 0x272215ac3bd0036)) (q (w 0x119c22f83b90312 0x199a1aac3bd0572 0x140c27783db02ce 0x116c23482d50a52) (w 0xef4026870d08aa 0x18bc3ee86710872 0x202c44f890310ce 0x25b427541678e22))) (q (q (w 0xa6c16685910cb2 0x14d4382870f02ce 0x1341fb83f9004a 0x10e41de87090e1a) (w 0xd54388890310ce 0x7c15a8713088e 0x9400d87070e12 0x194a00fc70b0e2e)) (q (w 0xa6c04841678c02 0x1f742b78601074a 0x7c1ae801b0e0e 0x7c493870b0e2e) (w 0x111c172401f8e1a 0x1c1c00f82b9055a 0xab400f40918036 0xad61598964855b))))) (q (q (q (q (w 0x1f742b786010315 0x1c1c0488709059b 0xef41af42d58036 0x9404882ad05aa) (w 0x24600d8707003e 0x115423484d51275 0x123c19a84a30536 0x18bc44f842d06fe)) (q (w 0x240c40586110ade 0x1c4c21c87c90fba 0xfac1f787d305c2 0x7c00d87070e1a) (w 0xb5638b80910e22 0x193a05fc2ff017d 0x240c31788670bf2 0x9405f87130872))) (q (q (w 0x111400d8707003e 0xb5438b80910e22 0xa7e14f84ea817f 0x17e4025894f1261) (w 0x193c05f870d077a 0x219c01284390c5e 0x1c4415687131206 0x1c1c00f87170122)) (q (w 0x1fcc450401f8036 0x21f2048c3730562 0xd4438a835909ee 0x2441bc83230cfa) (w 0xccc28688be8123 0x7c00d8707008a 0x12042f040bf804a 0x2fc25b854d09c6)))) (q (q (q (w 0x1adc012801f06e6 0xab6386804d07fa 0xd4c1d2829b037d 0x10b40488709055a) (w 0x1f74308856f0c02 0x13400d87070f92 0x1c2c012801f0e1a 0xb844c0848e8123)) (q (w 0x1142c6833302b2 0x18bc216834b0dca 0x1f74481856f0ff6 0x1c1c382870f0e2a) (w 0x9400f84ed0036 0xff435b83f707f2 0x6fe389870d009a 0x1c1c43682b312f1))) (q (q (w 0x25d41fe86b70036 0x7c0488451037e 0x1c3402680250e16 0xaec3348298837f) (w 0x1c244cf83790562 0xcd4199829b074a 0x7c05f8353008a 0x11600d8707004a)) (q (w 0x4b414c84c302dd 0x1c2205fc443133e 0x180402280bf0316 0x6fc22187dd0ade) (w 0x9400f801b0e0e 0xc1a022c70b0122 0x7c012850d1176 0xef4386804d0e16)))))) (q (q (q (q (q (w 0x108c4a84045808a 0x7e0228025003e 0xbcc40685f907d5 0x6c1668706804b) (w 0x7c498801f0e12 0x7e38688b10e1a 0xe92022c35d074d 0xa6c41b404d86ba)) (q (w 0xbcc384832f0186 0x1a6c1de88a3079e 0xccc0328433023e 0x13b4508409185e6) (w 0xef40bd801e817f 0x7c21787170e16 0x4b41ea80a4825b 0x10bc00f412d803e))) (q (q (w 0x47c4ef412d825a 0x19434d83c90e12 0x944ac82d7066a 0x1c1c0968433085e) (w 0x14b200dc01f0036 0x1484330401f8a36 0x146c2a5402588fe 0x7cc3768615025b)) (q (w 0x9427184e9098a 0x1c642ac8715004b 0x14120c5c55702f7 0x18542a6854b0986) (w 0x14ca0dfc47d08fe 0x7cc2fd86ed0a36 0x6fc27184e9098a 0x156438a818b037f)))) (q (q (q (w 0x14aa156c5570e32 0x9fc29842cd872a 0xb96290854685ab 0x152a183c0c111a5) (w 0x15c412a43238a2a 0xd662da823886ab 0x6a1afc4c50bf5 0x20543e342ad855a)) (q (w 0x138a1b1c9250b06 0xd8a172c4c305ca 0x1a6c38b843306ba 0xf541e780a50e12) (w 0xef4156870d0e16 0xab6156870d085e 0x117a0c5c18b0035 0xa6c151871108e6))) (q (q (w 0x47c03480c3106e 0x1a6c21984470cfa 0x2944628709084a 0x1c541ea88a3079e) (w 0x1bca1b1c3bd0aaa 0x19f438a870301ca 0x4dc09c80250d6e 0x2944a282e10d36)) (q (w 0x10cc1ea83cf07a6 0xab438383630e32 0x960c5870d0036 0x24638680911145) (w 0x5ec048418b8aae 0x94156801b0316 0x1c540df8718804b 0x6c48e85590aae))))) (q (q (q (q (w 0xe5428f401b804a 0xf8a048c52b004b 0x2ac0a140eb81d6 0x110425041438052) (w 0x3b4078856682f7 0x6440ca85308317 0x3436b41bf8042 0x1a72156c009001e)) (q (w 0xe4427d43638252 0x30c34e4367872a 0xdce220836686e3 0xfaa177c03f05dd) (w 0x20621bfc3f1015e 0x281c45143a38186 0x22c0c68020879b 0x71c2a6418d810e))) (q (q (w 0xb7414c43df8386 0xace159829887c3 0x1f9c43b82f306fd 0x21144438878881b) (w 0xdfc44284ff05c2 0x103414c833b072a 0x210c1da80ad01c2 0x29c1dd82b1063a)) (q (w 0x210443b87e706ee 0x50c1dc42b190fe 0xbcc4cd41438766 0x10361798808863b) (w 0x21dc18e832f10ed 0x21041d9831d8fce 0x1f9c15883ee8843 0x108415d86eb0822)))) (q (q (q (w 0x21dc41e88771082 0xeb418e42b18fce 0x1baa18ec2b11082 0x21dc1f983330fca) (w 0x21043f382b106ee 0xfcc3754411863a 0x21dc18e84110602 0x21043f382b106ee)) (q (w 0xc7605481468563 0x140427d82270421 0x10861ba85008823 0xdd427d82270a01) (w 0x6c60d88862884f 0xdd421382110a01 0x119c0c48170884f 0x16f412a418988be))) (q (q (w 0x1cec0d0878888c7 0x1226010833488d7 0x75c246c5bd04a1 0x37e06f81d6895b) (w 0xdf6250837d0935 0x116a259c2b908cd 0xadc14c44d58536 0x5940af886289b3)) (q (w 0x14160f3868089ef 0x136a284c20709e5 0x14b423485030aba 0x219c27945158a62) (w 0x14ce2d181d48a2f 0xcd229cc2070469 0x1124431453b875a 0xb641dc4541851a))))))) (q (q (q (q (q (q (w 0x58c21d455d85ba 0x1746317861e8b7b 0x76a2efc2f907e1 0x11a426d448d891a) (w 0xade15b83b88bc3 0xb322fcc1630f0d 0x11845008a09030a 0x7f412d8250859b)) (q (w 0x181621982b08bf7 0x14aa163c2d7058d 0x197c1f0c7ef07c2 0x143427e84fb0162) (w 0x12f448385488c0f 0x197c1b386068c27 0x13f427d80b10c26 0x2c41f046078a1a))) (q (q (w 0xd9e1b384fd09f6 0xf8624e83190941 0x17ac0c483ad0585 0x12e424281a9000a) (w 0x8440ab81550526 0x6a2161c0b107c2 0x14ac161849b05fa 0xf8410887ef02ae)) (q (w 0x13f427d80b106ce 0x1d403386828587 0x184e03a884c86cf 0xe9a2fcc5f90e49) (w 0x39435e461581a2 0x39436546178e6a 0x101c214461f8e86 0x2c4161865e8c7b)))) (q (q (q (w 0xc9a161c4fd09f6 0x156447c464f867e 0x194632885528ca7 0x197e00680090c1d) (w 0x198600680090db5 0x1982333c4e70e59 0x11042334661801e 0x19a6220846088cf)) (q (w 0xc9a335c61d02b1 0x91c00442e785ce 0x14342a44673848a 0x1a0e151871e8cfb) (w 0x237235bc4390e51 0x2002171c2e905c6 0xcfc21542e98a06 0x1b4642484608d7b))) (q (q (w 0x11cc27244818902 0x1bce42a84f48dd7 0x14b237bc47f0fe1 0x91c29546fb848a) (w 0x1c1e0d084908e07 0x1c2e16e82d70f85 0x842386c0550351 0x60c500470f8016)) (q (w 0x1c4622086068307 0xcca389c0050311 0x1f44470471585fe 0xf0c3aa47178872) (w 0x193429e47198d46 0x1e241e186ae8c9b 0x1acc1e1878c8f6b 0x1140b384f48f8f))))) (q (q (q (q (w 0x11fc274416786ba 0x188e09086228f97 0x19cc006800f0021 0xab23e8c247048a) (w 0xcca3eac1f303da 0x22f4043871f0636 0x1f86380806500ea 0x1cc43f2c4bd0a99)) (q (w 0x10a40d084070e56 0x15fc407861103ae 0x3941de81190b0a 0x23b43984407824a) (w 0x10cc17287230e4a 0x12e424f82e105f2 0x75c0cb81a10e56 0x16042c2882b101e))) (q (q (w 0x7740fb88bd0232 0x1c6c07287010502 0x12223f3c69d0242 0x22f43f0871f03e2) (w 0x1c04140806500ea 0x101e2ac84068913 0x1cb420384330e49 0x9e414081dd0fce)) (q (w 0x101e244871b0e02 0x1f86396833f0e3d 0x3e40a484b9126e 0xbe41f8837f093e) (w 0xfec39147e787c2 0x155c21684290fce 0x68439587e50e62 0x203c30881d7032e)))) (q (q (q (w 0x1f9e1de85850afe 0x1c8c1f8831b0209 0x1f9c08c87e301c2 0x1ae421987250252) (w 0xa040ee8489080e 0x1a7438d870104f2 0x155c0708914880f 0x225c1cb87310206)) (q (w 0x1c9413c82810532 0xfe41f247e79146 0x1c8c17080f511ba 0xd4c38f87d3064a) (w 0x5941d183a70546 0xb7416b84650e52 0x68439587e70592 0x205440781d7033e))) (q (q (w 0x160c2c2815b1056 0x1b5408d88470b02 0x1c6c38081dd0e4e 0x266c39080c3077a) (w 0x101c45187250252 0x214c0a347e78d3a 0x40c1178485015a 0xa641ca83970a56)) (q (w 0xab416b818d0092 0x7ac0f883350666 0x1d445e871f03ee 0x9f414087e700ca) (w 0x8be203870104f2 0x1c8c17083fd07c9 0xd4c38f87d3064a 0x1ca41d183a70546)))))) (q (q (q (q (q (w 0x160441580e5077a 0x1c6c4728583102a 0xe5e39080c30252 0x1cb439885590c79) (w 0xef429084730a96 0x11941ca88a48c7b 0x1cac1cb863d0a56 0x211c0eb815b0342)) (q (w 0x18442c2880f0e02 0x4a438d88e50afe 0x1c8406188a30e4a 0x12403143979336) (w 0x7ac19a8333031a 0x19403a88bd0e3e 0x101c11786b9072e 0x9e413e828103ba))) (q (q (w 0x1c82117c69d0e02 0x8bc158841b079e 0x3943ec864a845f 0x4ac1a886b909be) (w 0x71445e867f0212 0x14741cc82ad03d6 0x1ae2084c55903ba 0x46407080e5020a)) (q (w 0x71426f864b0fae 0x19fc0fc812b06a2 0x1cb42ac81dd117a 0x1c7c1ce872a838b) (w 0x137c26d833f094a 0x133c22287c90c82 0xab428d85110e62 0x7120fcc72d0ab2)))) (q (q (q (w 0x11e40fc81c583d6 0x77439681090532 0x11a4296871b04f2 0xac413e8531031e) (w 0xa0411784350e4a 0x11f428e82988213 0x14c429681090faa 0x13da084c27d045e)) (q (w 0x4640cf819901da 0x203c2b781d703b2 0x1cc42ab88e10fba 0x85428d87290256) (w 0x1f5423988bd0cfe 0x1c9c36a871d03ee 0x1ae20fcc70103ba 0x46407080e50206))) (q (q (w 0x8b408482790912 0x14b414084350562 0x42638d827d045e 0x422116c5590b11) (w 0x7e4396822d06c6 0xa0421a82b10e4a 0x9f4117852d0a62 0x71415641098e36)) (q (w 0xac439281f90212 0x14c4234818f086a 0x9f4140822f0a5a 0x1c7a084c71b04f2) (w 0xdc4390418f80ea 0x7e620b866e838b 0x1852116c00f0ddd 0x104c022422f8836))))) (q (q (q (q (w 0xd8e20b87e2808b 0x23021b8c4150a0d 0x106c32443978242 0xe760a085408733) (w 0x226a203c5590d79 0x4ec27b44158526 0xe8e20d83a2882f 0x452244c41b1241)) (q (w 0x155428a41158832 0x1ec002807c89ef 0x35c00380d880f7 0x136209804c80fb) (w 0x101a06bc40f0c9d 0x49436740d9881e 0x8c05b44078f1e 0x103e060869e816f))) (q (q (w 0x10e422b45078e36 0x1540e081aa8a2b 0xa8c22c41ab8932 0x1274386849a8933) (w 0x1540dd81a88a3b 0x133a2a0c829133a 0x1da2267c49d07c2 0x16263c68777008a)) (q (w 0x13ba01bc2df006d 0x3c0a442df86ba 0x147a30ac009001a 0xd0c3b143938726) (w 0xdd4015451f8d22 0xf8c174853e8c7b 0x192617f893e85d3 0x11ec29580250a61)))) (q (q (q (w 0x81c11b4025848e 0x193632684f08c97 0x14ac38182450c29 0x282416688a48c9f) (w 0x64419a42cd88e6 0x3400786988323 0x24008466f8012 0x512008c00f001a)) (q (w 0x1b8235ec00f0012 0x1b86007800d0012 0x1bbe3ae81630e3d 0x1516295854509c9) (w 0x139a381c1f30f95 0x152c28c82990986 0x14aa386c4e908fa 0x1b023eac54909c2))) (q (q (w 0x4641b187e381ca 0x1f563ea870c8fcf 0x10e4383863109e1 0x11cc5004631840e) (w 0x13c432181d48fe7 0x176c21c81630c87 0x77408482070fe6 0x7b437681a10c2a)) (q (w 0x51443a80110db6 0x3c00680090cbe 0x140c286851b0c2a 0x1c340f687030faa) (w 0x13c423489f08213 0x58c3e7885508ae 0x176c2e085bf0872 0x81c0d087f304a2)))))))) (q (q (q (q (q (q (q (w 0x96443a80110dda 0x209432f81450cc2 0x340048615045a 0x424134826d001e) (w 0x424134826d055a 0x1b6e286852a8b7f 0x1512381c0f50fc5 0x4242df81f308fe)) (q (w 0x10c629384308213 0x13922a2c5230a95 0x222c11a45bf84fa 0x422386c1630e0e) (w 0x151408447d584ee 0xd7c08445458faa 0x81c21c870c86bf 0x28042ed86610e1b))) (q (q (w 0x2094307854506be 0x8b400780090022 0x13141568615001a 0x91411e84a3096e) (w 0x251a008c109048e 0x5fc23883130712 0x125427a84f1059e 0x1c340ea845708b6)) (q (w 0x1f3c40784390342 0x16b443385b10c66 0xd7e0b18207046a 0x19841af88750fa1) (w 0x17342ed88250cbe 0x13440a381450baa 0x91c30a82ad047a 0x9140048109048a)))) (q (q (q (w 0x91c0068109048e 0x9140078109048a 0x18543f98109048e 0x1bb40848245048e) (w 0x51e0848247048a 0x4242728523055d 0x440a3826d03da 0x34406086a48023)) (q (w 0x51e0b1856c8213 0xabe38d81a10e55 0x340078009100d 0x151607386ba89cb) (w 0x1ab2084c1090389 0xb9c38f41c58182 0x4a434442e78e56 0x58c423456d824e))) (q (q (w 0x1a0439f80c100ce 0xb8424945cd8d3e 0x14cc2a945d58946 0x176e1ba83ee8a67) (w 0x2382307c41d104d 0x34411c465f8aaa 0x75401e81b08cc3 0x8f4142403d83b2)) (q (w 0x15ac08f82350363 0x964126880b0232 0x188e07286228ddb 0x24c386c2050475) (w 0x5e410f81508127 0x11ec3f847d1889e 0x1f8e03a87588fab 0x14223f8c6010b11))))) (q (q (q (q (w 0x140c501450986ba 0x1cac0b1879a8fff 0x1c1a400c1d90fd2 0xa8c1944807894a) (w 0x13a416b865c9033 0x1976197829905b2 0x1762413c4010b21 0x209a414c4050802)) (q (w 0x6cc3d94827880a 0x1ece26f84db068a 0x214a41ac0650669 0x194369483780f2) (w 0x20fe3198490907b 0x23ea420c88306c9 0x56c0b1876d0882 0x2116078855a9087))) (q (q (w 0x197a424c4730a55 0x154a32fc4a5107e 0x3d4476435586aa 0x213e17082ff0ece) (w 0x197649f82950cb9 0x127a428c46910b1 0x216625c885385ea 0x216e40882ff1075)) (q (w 0x1d9c41d80f51121 0x21ae084823890c7 0xba640f882b05d1 0x207e07289230d7d) (w 0x21de12a88050239 0x156a37dc5110df5 0x92c2e74879819a 0x21fe3f2829890fb)))) (q (q (q (w 0x152a285c3890a15 0x9b42c348838a1a 0x1dc441984e8910b 0x1f0c2f982cc910f) (w 0xb3c23842cd8882 0x2242238c45708b6 0x154c2da82050126 0x17ce0fb88e28127)) (q (w 0x11042a084e11401 0x15063f686a489c3 0xfc43b3488b8ade 0x223e12a80e101ea) (w 0x224e3aa80750a81 0x1dc433b89e30531 0x124c24a84a5086e 0x7ec44782e105e6))) (q (q (w 0x3d43b3877504a2 0x223e3b781a104aa 0x24ba445c88b0fb9 0x8ea44dc0ed040a) (w 0x1dba450c1db0222 0x213c19948a78342 0x213e03280750eaa 0x22a63ba85418a82)) (q (w 0x76c456c2330239 0x15bc4548708915f 0x1c842ab87dd0ce2 0x7a2454c7370eea) (w 0x169c0be84a50956 0x140c2af82390a7a 0x13f403880670222 0x58c22181d503b6)))))) (q (q (q (q (q (w 0x223c44945a788a2 0x3c40fd85a70eda 0x1b8c3a5825504a2 0x169e3b787750aae) (w 0x156c2b1817d10d5 0x7540ed806d00e2 0x1c84371876b0e96 0x1b4456892e90d7)) (q (w 0x5742b1855b01e2 0x169c12f886b02c2 0x199431785fb1152 0x15bc2d185b50ae2) (w 0x154c3e489031136 0x1b8c3b5874b0fba 0x155c39b87090e42 0x3b442245a78eea))) (q (q (w 0x155c158888a908b 0x1dbc390884f0ed2 0xac43ee86710342 0x169c3ba87690aae) (w 0x1c2439b82b10ed2 0x57442285628b4f 0x17ec450825f02c2 0x16d42d1892f04a2)) (q (w 0x1502427c5530ae2 0x1dbc3ee86710ade 0x155c103884f0342 0x1dcc3a5876b0dc6) (w 0x1c8415887690b4e 0x150639b87750e12 0x1a122d3c3cd0a61 0x222e033886b918a)))) (q (q (q (w 0x221a43cc0c710f1 0x75c0ed81dd02c6 0x240c2aa888b111f 0x224e2e08803101e) (w 0x154c2b785a3115d 0x42408e489b8fba 0x1684456c56f1153 0x226c2aa888f115f)) (q (w 0x4d4342489b8e42 0x98435f889b00ce 0x1c84449825704aa 0x4e43024893903e) (w 0x75c0f3888e9137 0x22e609b86049163 0x1afc458826108c5 0x226c34288b900ce))) (q (q (w 0x118e40f87211126 0x11c2449c8ad0fb9 0x15a430e862d087a 0x7640ee81e3110e) (w 0x22c627686e30ed6 0x67c0b0815d0169 0x21e408e48bf8332 0x78c31385630fae)) (q (w 0x1b8c3b5874b1162 0x228c09848b183b2 0x22c434284e70972 0x1dc445f81d903ba) (w 0x1d2c0fe88930aaa 0x207c39086e30ed6 0x6843b78199033e 0x94c45685c28263))))) (q (q (q (q (w 0x22bc0984893903e 0x1382098c81f1126 0x1dc43b688871086 0x1f7411d855502c6) (w 0x4742c1856f0ad6 0x1c8409882490212 0x118c0d0876f103e 0x1c2439b87750a82)) (q (w 0xc2445184348263 0x19c3aa86850272 0x16ba124c06500ea 0x13dc0ec823d0212) (w 0x228c32e877103ce 0x1054251826102c6 0x127c34286bf0eda 0x216c44d88b902f6))) (q (q (w 0x92409888111076 0x118c0cb81a10ede 0x15043ba87090e42 0x203c44741318e6e) (w 0x95c44587210b82 0x5ee3908207103e 0x98403381e70959 0x22e444d86bf0d0a)) (q (w 0x1d2c0bd8555109e 0x81c3ba86e30ed6 0x22420bdc7210ee6 0x9344544435903e) (w 0x81c3ee856f086a 0x1db221ac7210ee6 0x42411d816308a6 0x114e39082070e12)))) (q (q (q (w 0x10dc22983e11145 0x15ac129853709e2 0x16042c1880310ce 0x15543b8881f1152) (w 0x1dcc1038775086a 0x1dbc39081970492 0x10d6384817b0342 0x11a441981e709b5)) (q (w 0x140c2e085290c8a 0x98432684511112 0x1a142518437088a 0x228c40f84a10d7e) (w 0x109445c889b093e 0x10d42a8883b10b6 0x5ec0cb81a10ede 0x15040988773040e))) (q (q (w 0x1dd438487210e6e 0x5ee0d086508263 0x181c412876f03f6 0x14ac2348457086e) (w 0x202c44f81630a1a 0x142c27a44358e42 0x196c21d845389e2 0x158c2b4858d08c7)) (q (w 0x10c4468492895b 0x13de134888489c3 0x110a285c4b709cd 0x7ec33e8825097e) (w 0x91c11a84f70b0e 0x114421a823d048a 0x1c842a985b502c6 0xbfc06b8754886b))))))) (q (q (q (q (q (q (w 0x218c250854185c2 0x8ec088876f032e 0x81c444817b04a2 0x16d421a8773088a) (w 0x240c2a985ef1006 0x1c8422881630fba 0x10d600887710ab2 0x13dc2c3c47b0c9d)) (q (w 0x128c33e45af84da 0x143421b85af0e0e 0x2c44d382108c8b 0x1704319864509f6) (w 0x68428681fb04a2 0x1cdc09887110ede 0x23fc32245c18e12 0x1c443b785c1104a))) (q (q (w 0x1db400887710ab2 0x4c41588769086a 0x21022e0c7370e12 0x13c427a821f0712) (w 0xf642a084a1086e 0x4440ec81e510c6 0x1dac29c80930476 0x1f742f788910dc6)) (q (w 0x154c2da85a310ce 0x6640cb817b0ede 0x1564481880304a2 0x11a43274093840e) (w 0x152431d84bf0f66 0x140c04d85af0aca 0x1d2c21b84f109ea 0x1dc42ac85350dc6)))) (q (q (q (w 0x17822a0c76f0022 0x150424e84610946 0x24c0ad8161039a 0x1dbc1288197033e) (w 0x224440188670c82 0x81c48187c902f6 0x10d43b685c10ee6 0x1c2415887210e6e)) (q (w 0x4c400887710ab2 0x1b42b240938ed2 0x6640ea443580e2 0x4440ed4541836a) (w 0x220c09845af925e 0x16ba2e0c09304b2 0xaaa2d7c5530b46 0xcfc1a586370b1e))) (q (q (w 0x156422c84df0f66 0x16e405e82428557 0xaac236858b007a 0x8740b181d9002a) (w 0x7740e786ec817b 0x8ec2d781a1017a 0x227c32085410a72 0x1f242b785a30b6a)) (q (w 0x15643ee85531016 0x1dcc10380110ee2 0x1dac3a581630b82 0x1c2439087370dc6) (w 0x1da415881310a6a 0x10d430d40bd8126 0x144c2a541cf82b2 0x172407482648557))))) (q (q (q (q (w 0x2094322876e81d3 0x7ec10387730e22 0x187423144df8e42 0x1ecc43c863688c7) (w 0x118c2b4817d0302 0x8742d781a1033e 0x1d2c2a082350476 0x240c43386e30ed6)) (q (w 0x19042a985b50b46 0x62a2a0c5590f92 0x11ba2d7c6e30e96 0x6e426e84db05a6) (w 0x3a41ce446f836a 0x114c270846f0b16 0x16bc316865b08c6 0x24bc084887d043a))) (q (q (w 0x14d439086e30ed6 0x219c008877104b2 0x18bc26f87c90c82 0x192a074c76d1206) (w 0x18742b3821d012e 0x88427884f30876 0x6840cf8199095a 0x15040b0815d01d2)) (q (w 0x16d426f85c10ee6 0x240c2a9862f10ce 0x1cdc371876b0e96 0x24c15885350e42) (w 0x156438480bd0eda 0x1da409880110ee2 0x2f603381128127 0x3a612384f71105)))) (q (q (q (w 0x5a427d837b0421 0x13dc23d8443104a 0x151c44184bd04d2 0x164c36d88a307a6) (w 0x24c098850d01d2 0x44c124876e81d3 0x20842b7811f0342 0x192c2e785b30c0a)) (q (w 0x207c39082070212 0x42405e8684873b 0x170c462811f0ade 0x81c44888890c0a) (w 0x12b205ec81f0e42 0x6840cc823b02c6 0x160c06f88670ad6 0x49c0f381130b02))) (q (q (w 0x904435820700ce 0x2f410e86a50212 0x14d4371876b073a 0x207c39080110ee2) (w 0x45c093886a817b 0x170c2b786a50212 0x154440f87211112 0x92445340df817a)) (q (w 0x15bc401811d04ae 0x12b2089c5b30b5a 0x974433880f0fd2 0x16042c2806703ce) (w 0x4dc08b86850d7e 0x1b8c3b5811f0272 0x87412081630866 0x424089864b0476)))))) (q (q (q (q (q (w 0x2f42a880df0d4a 0x443b88535103e 0x3a43b98721040e 0x24c09887090e6e) (w 0x2f63ef81d68127 0x204c1fd80f505d1 0x71c24f40df81ea 0x131c50240e98376)) (q (w 0x942089c4e709d2 0x17c04541318342 0x6ee4c584b48117 0x12520e3c2e10661) (w 0x92621c89030c5e 0x212174c07506c5 0x20f424940338066 0xcc615a8598810b))) (q (q (w 0x13a2106c5430419 0x1f7c0ed439d88ee 0xa2c1d544538236 0x2641064463850e) (w 0x206c21f4099827e 0x70c375420d81a2 0x1ffc27941c38392 0x137e033867a88ef)) (q (w 0x13a2270c5550f15 0x46a27bc47f03ea 0x150e061854180ea 0x1af2166c4730599) (w 0x12f44294551801a 0x19c41cf83e28b33 0x16be0b1881c873f 0x231c3ee839f1229)))) (q (q (q (w 0x18041ee83a6873f 0xf763ee88c7122a 0x120e14c84830dc1 0x75a1cfc0f5073d) (w 0x11cc29845b9849a 0x1d9c06887228b83 0x22e0f7808a8bc3 0x27cc415830f07c9)) (q (w 0x412187c3f91206 0x3d438d410580be 0x18ee28c852c8c0b 0x34a082c2730209) (w 0x1fe411d40d38af2 0x15e6103889084e7 0x1d8224cc1630931 0x1862322c75f094a))) (q (q (w 0x260068009001e 0x363d383fb0ef9 0x14aa007c3e10531 0xd5c43046198a22) (w 0x13d442b82568c9b 0x41e0d081068ca3 0x1e8a32dc1630a29 0x185232ec7a70022)) (q (w 0x155c3d5467d83da 0x6843d146bd8ab2 0x1d439a46bf8e86 0x12360d0848c8db7) (w 0xf72282c5050e85 0x1a521eec3c30186 0x2452371c129024a 0x19c34046ed8c2e))))) (q (q (q (q (w 0x4ac09486788e13 0x1ac409786ca8eab 0x4cc0f582848ed3 0x1dd611688248edb) (w 0x1f32376c6130dd9 0xf4424247b3867e 0x1db6135876c8fbf 0x1fe63a380f50f05)) (q (w 0x19c34380f50d01 0xfb23ffc11b022e 0x6843d3481381f2 0xae41dc47a78e8e) (w 0x1b6c07a87569037 0x207608d811700ea 0x40a2a7c26d0a9d 0x7cc1ce41038266))) (q (q (w 0x1aec0738738873b 0x23943df86c0903f 0x1fae3f581d69043 0x1dc635883c30ee1) (w 0x1cda3dac7b50edd 0xda39bc69f0786 0x4ec3e84037832a 0x1f4620c8818832b)) (q (w 0x22fa012c1550049 0x10642a14819827e 0x6ee22681ba8833 0x2d20a5c14b08dd) (w 0x107430940b5827e 0x37e20580de883b 0x44a0b3c41302cd 0x155c06f41ef83de)))) (q (q (q (w 0x7060e0855081bf 0x1a32205c0c311c9 0x104e0d086bf03ce 0x1392237c1270cf5) (w 0x484472454384ce 0x23a4090846e8aa3 0xd0e1a187d088df 0x1642231c4630e95)) (q (w 0x1ec43c5434f869e 0x19ee09086c28c27 0xd3a36ec29b0db9 0xdd41f543498692) (w 0x9840728252869f 0x20ae1de89668fa3 0x16a42ca800102d9 0x1c1a000c13f0aee))) (q (q (w 0x5dc0008449089a 0x9540ed81b50432 0x203c0d087e9020e 0x16042c288030c5e) (w 0x3e41f8400181ea 0x15de03b883882db 0x19c4463882b07c5 0xf8e48a80b90fba)) (q (w 0x165609f814109e9 0x140202ac0550ae5 0x1932057c0ad015e 0xc34018436186c2) (w 0xdf415e84448063 0xaf600282ff10e2 0x15ce14b83191289 0xfc2162c2d90589))))))))) (q (q (q (q (q (q (q (q (w 0x12ca16cc3010096 0xae404e81430292 0x50e49682b0813b 0xbcc1e444b39022) (w 0xe341f543c98562 0xac421784b30792 0xac420d80928563 0xac40a1883a8563)) (q (w 0xac618c86628287 0xc2a06ac3f301a9 0x13643d74005800a 0xe3623984c08617) (w 0xf263f984730da1 0x8e01380230771 0x9e3aa856d0d51 0x1a9a20dc1290d45))) (q (q (w 0x50c46344b38252 0x58c2cf81da8983 0x50c1f1459f8286 0x2a43f743e381ea) (w 0x37e40180de8b53 0x1936294845d09f5 0x198e3ab833f0efd 0x1402368c1430f91)) (q (w 0x1d561da84110152 0x110a3d7c80504ad 0x58c33f47c98b0e 0x155c3b247f38d16) (w 0x191424848118eb2 0x19e2322c7650ebe 0x10dc1be482b8182 0x1e740b1872c9073)))) (q (q (q (w 0x1af4270878e9077 0x1af6094869e89c3 0x232241ec7d70c69 0x18543ba48418286) (w 0x45e0a181168eeb 0xe9208dc1430235 0x50c21643a58286 0x10a60a18428885b)) (q (w 0x47208cc1430231 0x50c1f2411d8286 0x10ae0a1842a87cb 0xeaa1d4c1430751) (w 0x50c1d343ab8286 0xf9e0a183e6874f 0xca2193c143064d 0x50c19543298286))) (q (q (w 0x210e0a1884c8657 0x2392423c143108d 0x50c2e7484d8286 0x154e0a185528b9f) (w 0x240a405c1431015 0x50c3ee48538286 0x215e0a188e08fbb 0x24ba42dc1431349)) (q (w 0x50c48a48638286 0x21f60a189a290d7 0x7200dc1430035 0x50c3e6401d8286) (w 0x3ae0a180ea8f9b 0x69a38bc1430e2d 0x50c4f941a78286 0xb9e0a182e6910b))))) (q (q (q (q (w 0x17323f3c1430fcd 0x50c31145cd8286 0x197e0a1865e8c47 0x213a0bdc14302f5) (w 0x50c43b484f8286 0x9260a1824890ef 0xe7a299c1430a65 0x50c2d7439f8286)) (q (w 0xc3e0a1830e8b5f 0x1f621aac14306a9 0x50c1ee47d98286 0xc1e0a1830687bb) (w 0x1faa2bcc1430af1 0x50c22947eb8286 0x20860a1882088a7 0x15423ffc1430ffd))) (q (q (w 0x50c20545518286 0x1bb60a186ec8817 0x241240ec1431039 0x50c23148878286) (w 0x1ece0a187b288c7 0x1502445c1431201 0x443d641438286 0x15062ac85570f52)) (q (w 0xf92446c163108d 0x24fc1cb82e11186 0xe8a073c0e70ee6 0xcbc199829b00ca) (w 0x39a1cbc11f0632 0x4dc3d686cd07fe 0x182420a87810022 0xef43b986b3072e)))) (q (q (q (w 0x24b421788a30866 0xe5e1ea842e81cf 0xa0c2d340e781ce 0x11cc22f84e9088e) (w 0xe8c08a829b0f3e 0x1d8c09c869100d2 0x24f435980c301ce 0x1dca061c74501ca)) (q (w 0x47c06140e7925a 0x1b32061c43301ce 0x30e06180e79246 0x1bda08ac245076d) (w 0x55423f82470122 0x11cc32740918022 0xa0e26384b90886 0x127a1d1c6010751))) (q (q (w 0x52417e831f008e 0x5cc03d807d005e 0x7b401c822d041e 0x11fc47a82c103ee) (w 0x139c30484e30886 0x13fc27d88a30506 0x1062017c3d5079e 0xa8c356868b024e)) (q (w 0x1bbc24f82e10656 0x1ff40eb81d9032e 0x180c2ff85a30fae 0x223201cc367074e) (w 0x1c8441986a5024e 0xd9c08480390d0a 0xef426881f7014a 0x139c0ee83d5079e)))))) (q (q (q (q (q (w 0x110c1e688f50972 0xe645183d5079e 0x182423984c70c9d 0xbc1a988a30072) (w 0x228c15884328073 0x180c3eb8116808f 0x24c084807b874e 0x47c02383f101c2)) (q (w 0xbc1a983bd0866 0xbe1e7803902d2 0x9ca01cc5cd0e35 0x1484336404782c6) (w 0x7b4089402f805e 0xbe017842e814b 0x3a625d80e909cd 0xbc1e9850f0c41))) (q (q (w 0x205c1d5402f8186 0x44e25d84e68187 0x17f427385730531 0x10bc1e983cf07aa) (w 0x1c8a0b4c02f09da 0x9842c088031112 0x1b043c186a70816 0x4dc01787030022)) (q (w 0x15120b9c169023e 0x112116c1170f7e 0x8b42c18815127a 0xa0e08f8137005e) (w 0x5a60b481730e71 0xe6c0b481090505 0x46a0b4c92d0126 0x1b74194417380d2)))) (q (q (q (w 0xf141e385d88507 0xdac18c82988563 0x3843c083ef07e2 0x1372160c11906c6) (w 0x1844320842b062e 0x11f42544317868a 0xca21a2c5310a5a 0xfe4215439b80ea)) (q (w 0x20c419443b78672 0xf1e2ae8484878b 0x159a1e6c0e50231 0x2f408d40bb8176) (w 0x21821eac067017b 0x75204dc3870136 0xdc04641d582f2 0xffe09486b287cb))) (q (q (w 0x474205c7d70aa5 0xffc48b878c882b 0x106640c81d887ff 0xca2215c1a110c5) (w 0x11f619f842d0bd2 0xf72254c2d7116d 0x79c3dc44c78ab2 0x151606086b289bb)) (q (w 0x8322aec35d1081 0xf9a106c20701ca 0xf140b945a786ba 0x148c2a443c580d2) (w 0xb1c00283248a47 0x190a002c86d1336 0x952163c163040e 0x1ea0d9c1b90366))))) (q (q (q (q (w 0x1edc1f8835301c2 0xb8c193407b8632 0xa7440a87fd074e 0xf142c18585054a) (w 0x8ea0dcc0690236 0xb84195429d840e 0xb8e26284b0854b 0x1c6a1e2c0670231)) (q (w 0x12c6400873f0b5e 0x8b6410822d0e71 0x1d92150c2a108a9 0x18041d544558aaa) (w 0x145e28b8852898b 0x152609e81410929 0x23a2e6c0750239 0x91430c408f80c2))) (q (q (w 0x186631988568bfb 0xccc19a82f30565 0x18862f787dc8567 0x215a01bc0370111) (w 0x104c2824089901e 0x2182321c1d903b6 0x7e404b8385007e 0x54338830f01d6)) (q (w 0x21ac3ee856f0232 0x221426082d101ca 0xefc1e085d8812f 0x7e61d187dc81d7) (w 0xd3437242d18546 0x186424a4347868e 0x1dfc07a87428747 0x186648d8552877f)))) (q (q (q (w 0x1f42327c20710c5 0x19b61038623100a 0x1f4407288050239 0xde01b84e88d0b) (w 0xaec199804903ee 0x4cc1f24049866a 0xdc18c81cb00c6 0xccc0fb84e909ce)) (q (w 0xde02483350576 0x1e342ac83fd07c5 0xffc09981390d9a 0x6fc13e808c8093) (w 0x18e4cd853105aa 0xc6c3c080490319 0x1164234806305e6 0x1d1414d880b113e))) (q (q (w 0xdc3d4872f02c6 0xae43cf801b0666 0x24b43c64049866a 0xdc3d480490ab2) (w 0xeac1c28368806f 0x10bc3e340498752 0x6f424e4063877a 0x102c1b1418d8a9a)) (q (w 0x6fe2058118837b 0x9643d682c10a99 0x8cc4e88131109e 0x1e7c3b981db02b6) (w 0x3442d187d70ae2 0x1d4c20e85530b3e 0x1d41ff86f90f2e 0x9f624384470342))))))) (q (q (q (q (q (q (w 0x2d425182eb0925 0x9740ae81610a9a 0x95412b81db04b2 0x1614401862f101e) (w 0x1b3407281190b02 0xffc3cb87531246 0x15043c681a100ea 0x956397801b04fa)) (q (w 0xaee2aa802f0f51 0x1e3415d82550f59 0x6c397827d0a82 0x147c0dc878084ab) (w 0x42446284250d22 0xef41e788a30ee6 0x1be43cb87a9085e 0x1e94008832107fe))) (q (q (w 0x151420e41b984aa 0x6e43c6854104ab 0x6e600d872f07fe 0x1cbc1ff855704a9) (w 0x9f60dc87ad0036 0x9f43c682bb04a9 0x1cbc1ff81b90f5a 0x188c35941b98036)) (q (w 0x154c3eb872f0e8a 0x166433a40e781ce 0x13743f481970f4a 0x4e4348806703ce) (w 0x1614407801b0866 0x1b3439786b30c46 0x1eb400887a91246 0x6e43b180e70576)))) (q (q (q (w 0x18c32340e78e8a 0xdc19a87730536 0x1cbc03280670d22 0x1d140dc87630036) (w 0xde073878d0a82 0xdc1ff85451085 0x1cbc073878d0a82 0x18e060888a806f)) (q (w 0x1faa073c07501ad 0x229429841b980ce 0xcaa12ac52b0a32 0x19c423427d80ea) (w 0xd601a80868577 0x21e06880c30731 0x30e3c381290d59 0x202c40a8949074d))) (q (q (w 0xbae3b8878a8583 0x1b3a18dc3d30c75 0xaea1b4c747079a 0xaee34487b1004e) (w 0xe7a1e9c0111021 0x408c439f87f6 0x11543b0400181ea 0x6e607281b887c7)) (q (w 0x13fa043c353010d 0x13ea1f2c51306de 0x156418b43ff8a1a 0xf7609483dc862f) (w 0x26a205c557110d 0xa2c1b0409b8516 0x11562ac847c86c3 0x131a23ec5590f65))))) (q (q (q (q (w 0x2e408d44c78252 0xc8e13483228a27 0x1a1c3bf83430ef5 0x155436543438ece) (w 0x16a427f451f8d9e 0x1516287864c8a83 0x16a6371867b0d51 0x1c8a31dc0c10d45)) (q (w 0x1cd2326c6a70182 0x6a233dc75701ea 0x207c08c46918e1e 0x30443546a58fce) (w 0x25a359c7250d52 0x7240b7409787fa 0x188406b46cd9106 0x1d5c1fd87648c43))) (q (q (w 0x1be615183a48dbb 0x70624d81c10941 0x11620b6c30102d9 0x314356449b8536) (w 0x12f44cd44a18e52 0xe440288945093e 0x14618283eb07e2 0x12f42a689cb093d)) (q (w 0xe9a028c05105f2 0x70224fc6f90942 0xb0a0e0c44111e6 0x524280470f8a22) (w 0xed41f7831d014e 0xd3c1ba802b060a 0x8bc34184a08057 0x20a218ec3a7074a)))) (q (q (q (w 0xe96214842d067a 0x22ea250c703103d 0x6841aa46838a1a 0x222443d85088e43) (w 0x1c8a284c8671006 0x5a428f46058c0a 0xcd4027809c8e5f 0x1c32027c3f31012)) (q (w 0x5e422b409d8196 0x12fc0c640cb8302 0x1a0c11487748303 0x2ba0c6c8830b26) (w 0xe7433e42298882 0x164e35b872a87e7 0xa6233ec1a10fb5 0xcaa19dc33b0952))) (q (q (w 0xdd405b44a98bde 0x636366818c8d07 0xdce1b9870b0531 0xd741f3c0f507cd) (w 0x1e5c16f876a8d6f 0xb7e22784490ef2 0x1fc2366c0670d1d 0xdf2385c7dd0f9a)) (q (w 0xc0c2e9470d85ea 0x174e2ab865c8607 0xbdc02e805500ad 0x73a025c0770096) (w 0x1560d087e90fb6 0x163421a859f02b1 0x7840f2856302a2 0x1560d0880700aa)))))) (q (q (q (q (q (w 0x56c0cb89d1001d 0x1760c18460801f 0x143c1da85410a59 0x3a40d4407786da) (w 0xeca074c85905ea 0x60e4cd82990a8a 0x6a61d9845d0ea9 0x13fc22e80a90775)) (q (w 0x14840d440a989f6 0x79c1ea40a98152 0x203c20c81b88353 0x2120e7c3cd0b0a) (w 0x21642b88430c66 0x176217bc0c10285 0x13043e683f7067a 0x1f743fd83b70562))) (q (q (w 0x10664f380d6876f 0xac222ec2e111d9 0xd6c27a40bb8176 0x18e42ad81870406) (w 0x135c25a81bb0c6e 0xfc00c81b702fe 0x14540ed8533059e 0x215c3e785530b46)) (q (w 0xe8c189885310ce 0xae402741878872 0x6ee32c84ea809f 0x5ca101c3811139) (w 0xda034c0690506 0xfe4372417388ce 0x684427428387ee 0x15c0cb884e8563)))) (q (q (q (w 0x1aac15886af060a 0x202a02bc6970d42 0x15c43984370de6 0x1ad42ab82b10d5e) (w 0xdc1a982070fea 0x16c07c85db07de 0x1a7435586a10d2e 0x266a02bc69f0d36)) (q (w 0x2252011c0230bbe 0x8c34c807f06ee 0x16e1bb83ee8047 0xdf42ef803511cd) (w 0xfbc1a984f5086e 0x8c38a805b0d32 0xdc34e869f040e 0x19cc1a284ce8047))) (q (q (w 0x13d414c843707a2 0x1a74103835306d6 0x1a6201ac3ef0d3e 0x17c030803500b6) (w 0x202c42a80570046 0xdc103884f032e 0x1a8434f869b0d56 0x1a7435a85570d2e)) (q (w 0xa6c15283ea8047 0x1d420a80b90776 0x1a6c05b82bd0d46 0xfa441c84f4806b) (w 0x3dc34c803506a6 0x17bc42a802301c2 0xdc10387dd1016 0x155c02b869f0d3a))))) (q (q (q (q (w 0x93c2cf40238d6a 0x2e403a823b082a 0xa6c43883bb0d46 0x1104356816308b6) (w 0x1c3418427086e 0x16d41ba869f0d3a 0xd642b87cf0aa6 0xd434c80f70bb5)) (q (w 0x1a6c01186b50aae 0xb841a7402380ae 0xdc2108437092a 0xac431981fb040e) (w 0x15201ac1a110ae 0x18cc10381fd040a 0x154c42b82b10b46 0x125c4b9802280ab))) (q (q (w 0x16e15484270886 0x8c2ab82b10d5d 0x1aac35086970d6a 0x1fe34f869b0d3a) (w 0x1ac403a85590c41 0x1abc17f88750d46 0x128c0d585030c62 0x1fc137854d0a96)) (q (w 0x16c01b8445040e 0x1ab434f869d05c2 0x10e4328405b8d36 0x81c1be86af0342) (w 0xd4c0708037088a 0x1a6c1f583f1069e 0x1a7402d86ad0d3e 0xd4357405b80ae)))) (q (q (q (w 0x1a5c35a80230aae 0x1a6c34e86ab0d42 0x193c01b40238d3e 0xb841f8834f01c2) (w 0xd642b86330926 0x1fe2ac80110d61 0xaa01ac1a10069 0x39c351402b86e6)) (q (w 0x10dc1be85c505c2 0x202c2f7885509e2 0xdc103869b0fba 0x1f9425b86b10056) (w 0x140c03f80350d5e 0x9bc2a6854b0946 0x9c02b805b0046 0x1aa434d869f0b52))) (q (q (w 0x1ad2011c11f0d3a 0x158a015c55700fe 0x37c01b4035843a 0x15642fc82ba80af) (w 0x20ec139405b8036 0x6c02d86cd0e5a 0x1cb42ac872480b7 0xae01586a880ff)) (q (w 0x2de3bf81a90d0d 0x37e3bf85590eed 0x39e35480c50b11 0x1cac38d81a10371) (w 0x3de00d86b90cfe 0x21ac42180e50e11 0x11aa07cc84309be 0x6c00886bf0ab2)))))))) (q (q (q (q (q (q (q (w 0x19c462868c8353 0x6e644180368357 0x219c0b187a7095a 0x1604401825304b2) (w 0x158c42281d3023a 0x58409e819902ba 0x6843a887931032 0xba152c01b055e)) (q (w 0x14dc3c486bf09e2 0x94c15285570aaa 0x4742c0880310ce 0x158c30e88450876) (w 0x74c0cc813d0ad2 0x20640b1816102ba 0xabc0d087510f26 0x15642e9411d8036))) (q (q (w 0xaee0b48432854b 0xaf63d182a50f12 0x211c183823f0239 0x104c0d580c1039e) (w 0x4e435786c90d1a 0x1e4c395811f026e 0xaf426887410ea2 0x1e2421982a50f12)) (q (w 0x155c3d3411d854a 0x4740d081a90e76 0x1a3a15ec4330353 0x2192167c6930aaa) (w 0x5740b0820903fe 0x1cb2182c239046e 0x1bfa1adc7310aaa 0x1e621bbc4e50aae)))) (q (q (q (w 0x22321c0c7950aaa 0x19c3d587a103ce 0xd24019859087d3 0x3fc0808059070e) (w 0x2cc071809f04c6 0x5442c588650b92 0x68409e8307047e 0x5742c185550336)) (q (w 0x16042be884702c2 0x30408d85850aea 0xc4451403380ce 0xc1401b82a7077a) (w 0x15ec2b580330462 0x19c08d88470b06 0x1a0428287a70182 0x4e42aa869f0d76))) (q (q (w 0x1ccc0d486bf026e 0x68409e82af0e7a 0xaf408f811d0346 0xaf40b481a88063) (w 0x155c3d040318062 0x155c34440338f0e 0xa943c440598d26 0x1f6c3de865a813f)) (q (w 0x1c942ab87308167 0x37606e80b281c7 0x8ec07fc0c10055 0x1f6c0b1859d0ad6) (w 0x89c424803301c6 0x7740fd8377048a 0xc400881ed03e6 0x19419a83668203))))) (q (q (q (q (w 0x40615d8100823b 0x404140843309c1 0x89c44182128203 0x406080819b8a96) (w 0x68e25087af0d49 0x51c249829b038d 0xb6c23484a30066 0x16c44cb84e70c66)) (q (w 0x19c11b881100b2 0xc1c060806500ea 0x16a20a3c0e309c2 0xac0a3856d0206) (w 0x8f43f780ad0146 0x66c04f81fb0062 0x13e422340a38202 0x11a081c3c91092))) (q (q (w 0x28c081803301fe 0x38c27081fb0062 0x174424940478336 0xa6c170816308b2) (w 0xccc25184690066 0x139c4cb82db066a 0x1d4033881100b2 0x27c071804700ca)) (q (w 0x66c080803109c2 0x5a42188284808f 0x64414240a389d2 0xf8c1678139011a) (w 0x28c032807500ce 0x13b41118212811b 0xbe0b4802f050a 0x79c28286850f55)))) (q (q (q (w 0x24b408440a3817a 0x1cbc16780a301ff 0x40e08f81370272 0x11c046802f0866) (w 0x7ec01881010336 0xb3c09180a2805f 0x236467802e808f 0x28e3d085550f39)) (q (w 0x13dc27381c906ed 0x44033805903ee 0x406046802f044a 0x9d40b181c30065) (w 0x51e0718259091a 0x64639d85570e8d 0x9ac019839d06ed 0x644246814702c6))) (q (q (w 0x7ec080801101c6 0x27c017822504b2 0x161c30a4101811a 0x2c428683ff0886) (w 0x138413689070426 0xbc0468101044a 0xf242fe8446805f 0x228412b408d88e6)) (q (w 0x2c62d185b50ae2 0x18d428a88510921 0x64410380b10c4e 0x27c01880370872) (w 0xdda058c0e302c6 0x1f2c28880a5814a 0x110c01784fd0cee 0x1b0a058c0b108a2)))))) (q (q (q (q (q (w 0x211a080c6cf0aae 0x19c01580270182 0x2c40ee81f700b2 0x13a202cc0e302c6) (w 0x11cc1e4808d07e6 0x2c402c80328163 0x23441e640598576 0x2c603380e50246)) (q (w 0x1620a3c501006d 0x81c0d140598022 0xc425087eb0a0a 0x156439d419b80b2) (w 0x156436141a38e86 0x15543a141a98d96 0x4dc28f8369079a 0x15bc0e1c4e1023e))) (q (q (w 0x16401881db0b42 0x72605a8250838f 0x26004855909c9 0x4b20f9c067059d) (w 0x1564366421384d2 0x372111c0670d12 0xd7c163823d0a06 0x1254248828909a6)) (q (w 0x2cc2cd844b0c5e 0x1e72059c7db0872 0x1d8206ec7870ab2 0x22112c7590ab2) (w 0x274423d82990992 0x16c229815b08c2 0xc444b81330446 0x16e08f80590426)))) (q (q (q (w 0x6a431180e50f5d 0x111c01880c100b6 0x1640d18037040e 0xf7c004405b8056) (w 0x2cc06e805d08f6 0x111c109803103ba 0x17602c81a3006e 0x3843fa81cb0a99)) (q (w 0x200c31182570352 0x192c2d985ad0ade 0x91c004802b0182 0x16c02e8285047a) (w 0x84c0188037040e 0x16e44180590346 0x8b405b85090b01 0x1ec02c80310942))) (q (q (w 0x228c462892308de 0x220c01b83bd0a9a 0x16c1e781090126 0x1a0428283d480bb) (w 0x174462892308de 0x16401883cf0212 0x16e02d842f00b6 0x15cc491846f0335)) (q (w 0x10bc14c83cf118a 0x15342a583970a32 0x27c0d58883006e 0x48c07b405b80b6) (w 0x1cb433f81e701fa 0x248c35c405d80b2 0x16403f88c500ba 0x1dd202dc05b00bb))))) (q (q (q (q (w 0x1ee412850d0f92 0xaa04fc8cf00b5 0x9442e1856f0c46 0x6a403d8037040e) (w 0x16401780310346 0x9bc134826d04b2 0xbe04f805d00b6 0x14143d582610161)) (q (w 0x8cc40783d509ba 0xc40e181030b0a 0x147c167811f06b6 0x4e40f981c7026e) (w 0x10cc017805909c2 0xbe017805909c2 0xc63a185550e8d 0x1660ae82410471))) (q (q (w 0x94c01b821d0959 0x73c0cc8711046e 0x200c433856b01ca 0x16042c1869f0d5a) (w 0xe642aa815d02c6 0x19c0f380bd108e 0x1ac43dd80930212 0x24b434b86790d2a)) (q (w 0x121c34e86a10d56 0x4dc09c811f005e 0x21fa02dc43302d2 0x1ee017805d872e) (w 0x1ea04fc3970531 0x10cc13f831b04f6 0x8fc12e84ac80f7 0x19b410688890dfa)))) (q (q (q (w 0x8ea058c0e5040e 0x3e0178047001e 0x6240cf80130169 0xeac130829b10ee) (w 0x79c0ef83530f56 0x3c0fd81cf0a02 0xdc22082c30a1e 0x24c23180e50162)) (q (w 0x205402c892d0062 0x160c40188670ad6 0x147c060811b0b02 0x1ec1c082cf03e6) (w 0x47c017848708a2 0x10cc0b481370272 0x81c018400f80b6 0x18743168471087a))) (q (q (w 0x8ec11c82170ad2 0x78c0ef856b113e 0x155442385830dea 0x3041f481630236) (w 0xe0416781f30146 0xe2009c02f090e 0x1c3433a40318a0a 0x9ec44184450bd6)) (q (w 0x5a402d8013005e 0x3c219811f0272 0x195423b831c8073 0x24c1ae87d90c06) (w 0x11e1b38031040e 0x80c16a80070589 0x1d5a003c3cf1322 0x1f6402385f10686))))))) (q (q (q (q (w 0xc409b8703000e 0x220c01b827f0636 0x16c007801304f6 0xe41b3811f02d2) (w 0x27a003c4330272 0x220c2228007005a 0x4c13f827b0636 0x4e408f802f001e)) (q (w 0x1e02d843302d2 0x9fc13d831b00b9 0x5a4017800706b6 0x77447140078866) (w 0x168c3e781d90932 0x3e0b186030bfe 0x44a009c4bf0a99 0x111428e403183da))) (q (q (w 0xea201cc1570df6 0x282a007c2a3001e 0x11e00886fb022a 0xbc023803106ed) (w 0xc600380110dee 0x1bdc22880390149 0x12e414b80070022 0x8aa01cc02f0062)) (q (w 0xe4019808308e6 0xbc0088031052e 0x10dc42f4031800e 0x14c45008503047a) (w 0x148a01cc7d50a52 0x9b43f2404784ee 0x12f4023801f0012 0x68c10380390faa)))) (q (w 0x13840178711006e 0xc403f802b0182 0x153c004401f800e 0x11e414c8519022a) (w 0xdc1038039003e 0x138401787110faa 0xc403f80c10346 0xfc0070056))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135779342),(1,14794586003383372562438),(2,8634112174271697117388),(3,15100551215),(4,8855446060664706367617),(6,9298212975316300472413),(7,4888315756727723481313194371366926),(8,2072817),(9,139103993036973),(13,46),(14,846849518089030855946956030024),(15,127008089579567),(16,13356040329),(17,1008926727482908696),(18,138554707337385),(19,15033565217),(21,15033442328),(22,1139539913509396685),(23,15704530991),(24,132505647718447),(25,1135033564968001638),(26,117269494126184688160931874),(27,1982578),(30,3367548648892260790728930442054176270729756678),(34,12618090910408166268950),(36,846853145309220564801958363154),(37,113813211979915),(38,12618090910408166268998),(39,127008090284239),(40,9335142501614171660493),(42,21270183513565901759080624585122897954),(43,126035128894307208792604731),(49,4722776342875020197913),(52,827030392408698227366784401425),(59,133605160050901),(62,1753239),(63,131956428775478),(66,62566634017987515883192342),(67,7784917850759610236942),(68,2482304),(69,8892109854235006476430),(70,132506856513717),(71,7563957791726800871560),(72,16242319529),(73,1753174),(75,2596396046595079620666413895909405),(76,282270278373146871828672757766),(77,2028471242300489109506482273075206),(78,11437373171306787553299),(80,7822266262949580742796),(84,8966167085544042545299),(87,133605830647955),(90,2028404386284037923462673126735878),(93,16617317561419301641822431885672923142),(95,1135039611745673331),(97,126458870415393),(101,1612345298024603689),(105,118477903405421912725274630),(106,972895730904785042),(107,12322934001327489499150),(108,12987016787981905813536),(110,1080990369439555686),(111,1080987070502019162),(113,138553498542134),(115,6937183315135775051701484985704503),(116,1085496716705767562),(117,123314123386405015691821122),(124,5756032739715620012054),(127,1843223),(128,1135030261869715484),(130,9334831712004035788945),(131,11585037213481465954351),(132,1753111),(137,132506923172013),(138,14497259701),(139,157232310468630),(140,157232310468622),(141,157232310435854),(142,108861315211279),(150,16980082869),(152,11585037196439035723823),(154,15100780689),(161,1288072927291637782),(162,94018043199622),(163,124258908258418),(164,124804368777350),(165,111234457636801836506128429),(168,14905419600110310195234),(172,194621209362531),(179,34760233285634986286137366),(181,10847144907794660253702),(182,120410416062603),(183,16980533484),(184,11275657350),(185,1058472919313989746),(189,4722848401019082522671),(192,139103993348269),(193,8966158069548359188680),(195,11693395901397533929811390012770551132068507861026),(196,127008761233542),(197,15089733922307694616582),(198,16980533464),(199,113253321924623),(200,138553498542138),(202,1819518574713471015),(209,131956428775482),(211,576524531696156754),(212,1080987066341269532),(215,1247046469598402444111371639101618338767916586560023041253658323443784),(216,103365905481785),(217,1414190210337841178),(220,16980082802),(221,122115158930201674003415122),(222,576510784042172430),(223,70370891874318),(224,8966176092743364329652),(226,126450682748951),(228,427411269541433626037819477481425268195334),(234,11142090152090762821673),(247,132505379643537),(252,576509136654090262),(261,11289920813158069854226),(264,12081062034),(265,2072757),(274,1080987069696712782),(276,1094503917570711699),(278,1288149350664634390),(279,1540279456911474743),(292,4722884455657577725994),(298,1139538262765396152),(313,16624574905800796888285198),(318,1504245711217672239),(321,117269494288334069109948482),(327,12027736546106740891654),(328,14794739153262386675778),(334,11437499272096353927190),(335,61479310108599647726001660854140469314),(336,13208337187768711700553),(340,133605360902291),(341,139104530112700),(342,98967590600758),(343,128646484713515),(344,21270183498708504413061611276277768226),(345,1040451924674601102),(346,127008761307337),(347,1040450275608436886),(352,8080367529002049134614),(353,134156727967970),(358,1094507216374653135),(360,4722830402015615115286),(364,14698537099),(365,16175128752),(367,1666464917665529957),(369,139104395567261),(370,139104395927757),(371,100953939941839588544659470),(372,10551947481162623344672),(373,1080987070233444441),(374,12175256455500821782538),(375,262466865186225991416331493382),(376,12175328519691929477130),(379,10551893424772149936153),(381,127008761372879),(385,129758144356491),(388,129206509478030),(389,73450766923757856256327884),(391,4722803382066446860314),(395,15200626076826045120544),(401,16980533429),(402,1035947225669820618),(403,1504246261309063182),(404,1504246261309030414),(405,1504245711217672206),(408,76473413581749997450944716),(413,1058466323519627468),(418,1085486271613731000),(419,117269494288329120636485649),(423,133605361377482),(426,576493741612023834),(428,1950089428668301334),(432,2332724718724998253256490438705158),(433,1288079525166710798),(434,12470404365078758055954),(435,113259361722383),(440,103367400792108542938767439),(441,1094503917571219660),(443,9298167918433735606401),(446,129207784521866),(447,14698496147),(449,1139543212648243404),(454,8892371099301304778958),(457,1135041812513841332),(460,1288077325875019790),(461,1504246261309030447),(462,16175128745),(463,38690238350585758451458080),(465,576519582752784426),(466,67797767510161627584789409332214644768),(467,1540279456911474710),(468,1540279456911376406),(475,8275540061166663158907882950623257),(479,131956025983003),(482,1288055334098911249),(483,8855486620552029077654),(484,16175128802),(486,1288061931168702478),(489,1085490669324083278),(494,576514084724989977),(496,129207784546474),(498,1139544311086096562),(499,1558295504352788539),(505,1085494519024484529),(506,1139542662556877013),(511,139104530219218),(515,1135030261869674529),(517,563003285641101341),(518,1040451924875927757),(519,3892764695),(520,133605831098514),(522,70370489188366),(523,2089335797133173826439968242941962),(524,100953386305342292403806222),(525,113256207859745),(526,576504186167099414),(529,1139544311086129367),(530,1090000317138518221),(531,1094498968963571858),(532,12987084341976316444704),(533,4722848400468722704410),(534,12987084341976047943712),(538,14942159963120948363279),(541,194620672491619),(542,194621209395299),(543,1288077325875019802),(545,15705358563),(546,16242229475),(547,16242262243),(554,34155733468823776454246414),(558,12766061198457352970266),(561,188030850195478),(567,10470162465),(568,108816532138533191453835302),(574,508960090113040416),(576,1085494518957547689),(577,70427751339893087781879886),(580,1012721393541574235948188811274),(581,1612416766616059942),(588,108202698242195238399959087),(589,1612398074985766950),(591,12618608822715979284559),(592,14631010331),(596,1932087675817869326),(600,91282533493029285021474830),(601,119853277724705),(608,576514084792107040),(610,1932092074401251350),(611,508960090314432537),(618,1612398074918617126),(620,1040449725651321031),(622,1360149213027319825),(624,138554573062273),(626,1008905284121591904),(629,112443752373284640605765714),(635,16174620817),(643,475159),(645,139104396075184),(649,157240296472590),(650,13208386729564038815782),(651,576524531696025650),(654,129758144512172),(663,1135039612953723084),(665,576487143736950822),(668,11437499272096421175334),(669,977399330801049742),(673,8264992619920727711840),(676,199018785882147),(679,139104597401773),(680,1288061930967343126),(681,3539072),(685,14351864145614343323654),(686,4722884447410435317786),(687,14499438098204019736582),(688,14647012050793696149510),(689,14315123789751604543522),(690,14942159955973048975366),(691,15089733908562725388294),(693,3449143),(695,3514655),(696,3547451),(699,129206508986507),(700,4722884429816101527578),(703,3383583),(711,3187015),(712,14942313105852063088706),(713,1053968764360220726),(714,203417369329699),(716,1139539912234213546),(719,4722830383870988599310),(721,3547439),(723,12765664862997775466522),(724,15033663521),(727,4722830383871055749134),(730,3547447),(732,91276150149420264703877134),(734,13060772240176380764199),(735,132506990739641),(736,132506655064248),(738,129207784661199),(742,1288072927291588630),(743,576491542320398358),(746,1630433370859986986),(747,1396163716999209010),(749,133605361377434),(752,119861129461783),(753,3187019),(756,2892111),(758,132506990256299),(759,3514703),(761,16174424169),(764,1035951066040360999),(765,11585118260682304167978),(766,16309354677),(768,3514711),(770,14630174747),(771,139104530292962),(772,16175169767),(773,2515266406971510306941989988876316),(775,2914918868503589240846),(777,1080987065535692849),(779,113260167282715),(780,576490992228941846),(783,131951865233435),(785,1288061932712206361),(791,3416427),(797,113254932602903),(798,1094495120471548039),(799,563003285842886688),(801,91282754871981364071415822),(802,896344759624742151614636867626),(803,576509136654090295),(804,8671005662968670707912),(805,11437499272096421175318),(806,14630469655),(807,4722884429266077171738),(809,13577312604388730871887),(813,108203104088588605979025455),(815,563012083009732650),(816,1396163716999208998),(817,8855419053355559501905),(819,129754184155190),(820,1094503917638443174),(821,224308023312483),(823,98967590600728),(824,3514715),(827,133605831123122),(829,119860592492571),(830,91277847448039477437923375),(840,98968060395691),(857,1008876691717881882),(859,12765664862997775466555),(862,6510034977),(872,3383424),(873,13892698187),(875,80273610948662),(877,113253590360079),(878,9298140911124588765262),(880,927840490828922958),(881,10469777441),(882,14315123807345938333762),(885,132506990731440),(886,7600761190282103619606),(887,1035941169227751463),(892,12618036865563303231567),(893,16309223605),(899,13355929156955920621615),(901,4908897787115657044928363512463382),(902,1058470171139219594),(903,133606435209397),(905,127008761233547),(906,129207314800782),(907,4722884455657577693222),(908,963883576465236046),(912,4722848401019082498074),(923,117654254460986),(948,1080949679992872993),(950,101166680875153),(986,1053965472469172313),(987,130306826453197),(992,123151745507355),(993,1094503917638443206),(994,126458467762203),(997,16174678185),(998,576514084523606048),(999,3481959),(1001,129207314825423),(1003,3547423),(1005,11142297321521979711530),(1006,3506304),(1007,8855486620552163680424),(1008,1080977166776803382),(1009,1008919572671488015),(1012,11142315338119512449038),(1014,1288082823433101326),(1015,12416606354),(1017,1035907082286850064),(1019,139104530088114),(1020,138553095847963),(1022,3481935),(1023,10552519474048621871126),(1027,109412398870107956040917039),(1028,127008023109834),(1029,3440768),(1030,120410416455834),(1032,1135030265225158734),(1033,986403780672331915),(1034,3449175),(1037,1040450275608486038),(1038,10552519508133482332182),(1041,18136064257745605194104854),(1042,139104530219186),(1043,122408351372412926619615298),(1045,79168528375824),(1046,127008023109774),(1047,118211393167502),(1050,13893156879),(1051,127007485730951),(1053,1080990361922691111),(1054,2973983),(1055,1914089222441812010),(1056,576511335945879578),(1057,70370891841550),(1058,14351864159359312551942),(1059,1771099121151471960078),(1060,134156593717432),(1061,126454307012635),(1062,1288061931168702486),(1063,21270183481367067735327128900281384994),(1065,3408000),(1066,3449203),(1067,3473536),(1069,8296332496021207130562548075782162),(1070,1035947767102824487),(1074,2170465435547780508135207559380998),(1075,3416435),(1076,11142315338119445266446),(1077,70370891874326),(1079,13208332681418425950255),(1080,1058466322848465038),(1084,14351864157160289263626),(1086,1504253408134668358),(1088,13651108582383788974135),(1090,576514084792041504),(1093,576510784042172438),(1099,16980287676),(1100,127007486189710),(1103,3449191),(1104,767614100285683728870908674075),(1109,1099010265910542536),(1113,1094495120471548054),(1114,133605361361050),(1117,16376332457),(1118,9664118799),(1122,1843345),(1141,1040449725517127830),(1142,12765709902292852490266),(1163,1843233),(1165,1950088878576943126),(1167,12013723782),(1169,1843357),(1174,1843415),(1179,13893189767),(1184,12175256455500821782571),(1186,1089991520709935306),(1197,120410617389203),(1199,2068998919981883390543564107759622),(1204,14462706768234112671750),(1209,16980476061),(1218,16175169681),(1227,16175136913),(1229,14564384972),(1246,1085496717980950733),(1250,1085470876638642321),(1256,127008761258150),(1258,1040450275608019079),(1266,118761684885527),(1267,14698102859),(1280,127558852821160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2208577 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b445d82450011 0x1c270802f0a9e 0x1f4c0c084828073 0xd7424c80df084a) (w 0x13cc1a983b30126 0x10dc14d8607006e 0x1f3c433845708b2 0xbc11d85b10b5a)) (q (w 0x58c1fa802b0182 0x140c03f801f01ba 0xc427080390a36 0x22023c469000e) (w 0x11c29882470302 0x143401b8445040e 0x68c00f80390a36 0xbc018807f09c2))) (q (q (w 0x9b4009401f800e 0x1c270802f0012 0x19543eb85508013 0x10dc13784f10352) (w 0x1384017851d0a9a 0x1fc0d182070182 0x251406f4013800e 0xbc21b849702ce)) (q (w 0xc60498037000e 0xa8c1a987d30449 0x1141d4822f01be 0x58c11d85b30c02) (w 0x24c018845f01ba 0x4c25e899b04aa 0x14842868037040e 0x68c1de8503072a)))) (q (q (q (w 0x54c015807f0182 0x13841098009048e 0x4e017801f000e 0x7ec10387f7006d) (w 0x58c07283911046 0x12f406e81a90532 0xb7423d825904de 0x4c295854b0a8e)) (q (w 0x3041098009048e 0xbc03f84e10346 0x2600f80070056 0x19243c1855701cd) (w 0x180424c804507a6 0x8ec2d885b30f9e 0xcc23482dd02c6 0xddc12288490a56))) (q (q (w 0xef401b8091040e 0x4407180c10322 0x24c25d80070056 0x2400f84b91336) (w 0x1d40074013805e 0xcc24b83251022 0x24c00983730586 0x7c1de84b91336)) (q (w 0x4407180c1005e 0x3e003802b0012 0x4e08f89c5004d 0x150a018c9850ffd) (w 0x9c094801303de 0xe441eb83750062 0x8ec08081fb09fe 0x189c3eb85b50c46))))) (q (q (q (q (w 0x149c16e847f08ae 0x3040c8801f08d2 0x58c21b800f0056 0xbc16184410066) (w 0x1c004801101c6 0xe62df852a8063 0x111424e85ed0a39 0x3c01c84730062)) (q (w 0xca007c009005e 0x211c0ad816308ca 0x7dc16b8013023a 0x13a414c81dd04f2) (w 0xe5429084e30972 0x38c060800f0a4a 0xac00f80090022 0x1472003c007005e))) (q (q (w 0x2625b850b03da 0x6fa003c0070035 0x9ca007c00700ea 0x7e09e813f0276) (w 0x1862015c3011025 0x1c327820703a6 0xc6220870e805f 0x18b42b1814b04a1)) (q (w 0x21140bc816303a6 0xbc325823b0316 0x1d6c36f87610c76 0x85403a80710e92) (w 0x1b44320818f040e 0x15c4405856b0db6 0xdc0fb80070aa6 0xe624585308067)))) (q (q (q (w 0xda019c03306cd 0x83c01b404786ea 0x16e27e803680b3 0xda02ec4ff006d) (w 0x13b4223407b8882 0x20e003842c80ff 0xda04fc0070851 0xdbc01b40a386da)) (q (w 0x2c61bd8036814b 0x136a059c379006d 0x1c29e40b7800e 0x376003853e817b) (w 0x210a06fc50f006d 0x13b422240e3800e 0x3de00384c081cf 0x173a080c8b5006d))) (q (q (w 0x5bc01b4103800e 0x48e0038646823b 0x1b4209bc7c3006d 0x1c2a9414b800e) (w 0x5a6003880a82cf 0x1f720b7c00710a5 0x1c42b4181800e 0x66e33b80368323)) (q (w 0xda0d1c00710d5 0xaa401b41a98846 0x6fe21380368357 0x1f320e1c2c3006d) (w 0x1c38b41c7800e 0x69e00381a68397 0xda0e7c825006d 0x1c44241e38c7a)))))) (q (q (q (q (q (w 0x96276802483cf 0xda0f6c411006d 0x1c0bd41ef8bb6 0x7ce166803682f7) (w 0x922101c007109d 0x1c299420d800e 0x84e00385ae841f 0xc3a111c0070839)) (q (w 0x1c1aa4225800e 0x8ae00383dc844f 0x1bb2117c0070af1 0x1c4454231800e) (w 0x2be0578036846f 0xda11fc0070b3d 0xc2c01b4249869e 0x976003884084af))) (q (q (w 0x1572048c4ed0121 0x1c2584261800e 0x9a61ff803684c7 0xe4a136c6fb006d) (w 0x1c044427389da 0x9d6003864e8113 0xda031c00700c5 0x1c16842798cd2)) (q (w 0x9fe2fe803684f7 0x25a140c0070745 0x1c1604097800e 0xa9e0038414854b) (w 0xe7a0fcc00703f1 0x1c28b42a9800e 0xaf61f280368577 0xda0e0c1c1006d)))) (q (q (q (w 0x1c21542c18e1e 0x6f600381bc8587 0x1aca162c0070749 0x13b402842c7800e) (w 0xaae155803680a3 0xda166c0070e41 0xdcc01b42298452 0x60e0c18036859f)) (q (w 0xeda168c4ed05bd 0x63401b42d5800e 0x1de03b8036831b 0x1c2a16ec8b3006d) (w 0xda16fc00709da 0x1c04240a98152 0x61e0038186810b 0x152158c0070561))) (q (q (w 0x1c07c4055800e 0x3e61918036800f 0xca018c031006d 0x10e441f403389da) (w 0x72c39f40378322 0x196c38d41cb8e82 0x40a180c7410e7e 0x4943644305840e)) (q (w 0xc2e10382c2860f 0x1c7a187c12f0815 0xd4c275431b88fa 0x20241f580510b26) (w 0x1c7c14882f30cae 0x1c8c396847d0696 0x1cc41fe84030022 0xc3c07b81c710aa))))) (q (q (q (q (w 0xef438e872702d2 0x1ae44968725025e 0x14634e899b061a 0x422097c1090345) (w 0x154438d405180a2 0x1ae434e81810ade 0xc3e491805180a2 0x11418ec81502d1)) (q (w 0xfe01f85a6808b 0xc3c392847d0ccd 0x4a43924323877a 0x4221a1c69d122e) (w 0x59a1a4c0b91036 0x9bc0dc434f8fae 0xd6e0de872286ab 0xd7e22b87cf0321))) (q (q (w 0xa9a1adc35b0e35 0x16d40b3402f805e 0x1b04092877686d3 0x5740f281d886db) (w 0x43e08788790ac6 0x87413281b503ad 0x65427841d9849a 0x5ec0cc81958876)) (q (w 0x186c2e581d904a2 0x3b40b181610aca 0x40c11d80f1021a 0x16d42d18207005e) (w 0x5a442a81670ae2 0x14e42de84f083b3 0x43c30d821d0442 0x9d40cc819f0aca)))) (q (q (q (w 0x31c08582c3045e 0x16d442a81d9019a 0x81c0b381690b46 0x6fc05781ee8217) (w 0x110c17c899a815f 0x2bc02383bb057e 0x68a0dfc1e30492 0x3840df80b90686)) (q (w 0x1c020dfc04707de 0xbcc38f860f031e 0xa6c16b83950532 0x2b41dd82dd00ba) (w 0x14c0df86d7014e 0x9241f782e101c2 0x19fa029c0470686 0x14c08440a7932e))) (q (q (w 0x5b41bf86d6815b 0x5b61798051126e 0xc9417082af0419 0xcec39587291336) (w 0xf2439641bf82da 0xcec0df81d980fe 0x256c36b41bf82da 0x71c1a8867f106e)) (q (w 0x14414c83910056 0xd0c1de830f0e4a 0x123c0d282ec8057 0xac3948593006e) (w 0x1cac25283d90e36 0x178c0b7862f0676 0xc54200834b0dca 0xef41a181c701ee))))))) (q (q (q (q (q (q (w 0x1c9c18787250642 0x2504247402b8e3a 0x1cac3948593006e 0x1b9439685e3094a) (w 0xa5416482b50a5e 0x1c7c29a871d0e4e 0x1c020d2c07f0e56 0xcec0d2802b037e)) (q (w 0x18bc0e383150e3e 0x1c8c07b840102de 0xef418787250c7e 0x42413d402b8686) (w 0x6961de80930e52 0x266c0d281f705b5 0xd0433f833f0e5a 0xef41a181c70056))) (q (q (w 0x182a015c30f0e4a 0x1ca424f837106ae 0x1fc1c6871d0e4e 0xcfc19e872d0706) (w 0x14407e83bd0642 0x24c18a830f0e4a 0x1cc20d2c7311336 0xcc20f1c02b0022)) (q (w 0x8ac391420d80fe 0x78c10682218676 0x1cc434e899b0126 0x205401581a50e3e) (w 0x1c9407b81c702d2 0x78e1a183bd061e 0x1a744cd82210125 0x205401581a50e3e)))) (q (q (q (w 0x1c9407b81c702d2 0x8361a183bd061e 0x69a002c3d90009 0x6ea0d3c357071e) (w 0x69c305859106ba 0x1c9c1a5820d0b26 0xc5402880fd0e3a 0xef41a181c701ee)) (q (w 0x5a442a830f0e4a 0x78c015899b0126 0x182c16982a08377 0xe0c0028593034e) (w 0x78c39481bb0e5a 0xac39881a50e3e 0x1c74393899b0126 0x3dc18a805101fa))) (q (q (w 0x1c941de8343038e 0x5a444f8815061e 0x761ae801c800b 0x1c7c00e82fb0125) (w 0x130c304402b88a2 0x163c015833f0e5a 0x1c9c1fd82830e62 0x5a440a807f0e3a)) (q (w 0xc3c39280f7038e 0x762015c343077a 0xc3c392834308fa 0xc3c1eb41a5877a) (w 0x69e00282970526 0x164c0d282fb0e3d 0x13bc21b802d086e 0x1c9c305838f070e))))) (q (q (q (q (w 0x14418680fd0e3a 0x1cc40d383d9000a 0xef4187872501ee 0xb60b488550686) (w 0xb41a582e50e59 0x1c941a183bd038e 0xb60028731061e 0xfdc42a83db053d)) (q (w 0x3dc0b48281069a 0x1c743938593038e 0xb9a0d2c72b0686 0xd0403580830bd2) (w 0xabc0d282fb0e3e 0x1ae380834300fe 0xc3403584bd12e5 0x7d4191406b8e62))) (q (q (w 0x130c2a68271055a 0xd0c19f872d05c6 0x14028830f0e4a 0x13dc13882ac834b) (w 0x6ee17184c30a9a 0xabc01585930501 0x1417082f50e56 0xabc01b402b8e02)) (q (w 0x1ca425184bd0e56 0xd2c0158809063e 0x69438f81bb0e5a 0xef4035867f00c2) (w 0x1440d3802d0e46 0x1c9400287010e62 0xd0c1de81c7061e 0xc6a015c30f0e4a)))) (q (q (q (w 0x18fc391800502da 0x1c941de83430056 0x7642c9402d861e 0x1c8c0028437137a) (w 0xac18787250c7e 0xb43968343077a 0x7640d7872880d7 0x5a442a889f0e56)) (q (w 0x18ac035816f0c5e 0xcf414885f5104e 0x1c0401681bf0e3e 0x1c9c0e3863f0e46) (w 0xd0c1de80f70802 0xc34015830f0e4a 0xc7a035c71d000a 0x18403582f90972))) (q (q (w 0x6fc38f83410cfe 0x71c391802d0e5a 0x1441a183bd0c7e 0x1c04002830f0e4a) (w 0x21540b440058056 0xb638c87588057 0x642028c4a5006d 0x20d407140618ffa)) (q (w 0x5b6262818080d7 0x1f41d780ab01a9 0x4cc0fb808e80fb 0x186030827c811f) (w 0xf24375808d07e5 0x1d2c0688462811b 0x6c0d082808157 0x356399828d0512)))))) (q (q (q (q (q (w 0x22020d2c99b009d 0xf9a0d3c28b051a 0x69a0d7c28b0512 0xa1c030402b8056) (w 0xac39940618512 0xa34143886e8057 0x1860308704834f 0xbea0ddc07b0b89)) (q (w 0x11c3e941bf80f6 0x189433881af0e9a 0x2ac0df874f034e 0x354015831d0ea2) (w 0x1c1439980610e92 0x1ec0f6402b8e3a 0x1bc079811880c3 0x1aa406081a28157))) (q (q (w 0x3ce1b583ee81ab 0x3ee1f8837f01f5 0x24a0d3c09b074d 0x6be14d82b90246) (w 0x6fe14c82cf056d 0xafc09b85210385 0xed20e1c07b13aa 0x28e16781bf0146)) (q (w 0x7b41d682c10381 0x70c00582fd0312 0x1a420dfc07b0146 0x9e402c817102a6) (w 0x51405980a9028e 0x28c1f081c3037e 0x644af405980f6 0x5b41e0803b01de)))) (q (q (q (w 0xd7402280e30346 0xf0c04140a38056 0x157c19e89688107 0x17bc06683270656) (w 0x2a6015818101c6 0x1ec09b83b1028d 0xafc0b940b380b2 0x1fa2014c1c30052)) (q (w 0x96412840898112 0x5160158864826f 0xa0a3c02b0ac1 0xac2b240038056) (w 0x6fe015856682e3 0x156a0e0c02b0911 0xac2af41c38056 0x78e015885a83b3))) (q (q (w 0x105a0c5c02b0315 0xac01e41f58056 0x80e0158202807b 0x21e2106c02b0869) (w 0xac05a42218056 0x8ae0158844816b 0x3aa04cc02b0131 0xac1a340eb8056)) (q (w 0x25e01580968493 0xb52138c02b0589 0xac02a427d8056 0x61e015818680ab) (w 0xa0a0e4c02b0391 0xac05d42838056 0xa1e01582b08177 0x42a087c02b021d))))) (q (q (q (q (w 0xd640b3402b8056 0x1cb400d883b0217 0x25e09280968513 0x22f4346830b0d01) (w 0x6042b78119078a 0xc0c074428b8036 0xc5404d40e98972 0x3dc01d80190596)) (q (w 0x4a43f6843f0106 0xe9c2b7814b0c22 0x20e0c08601018a 0x106128804104a5) (w 0x60204dc187006d 0x79a062c2a30952 0x17bc19c83270622 0x76406941878302))) (q (q (w 0x1de1e5807681a7 0x81c29c80db0475 0x1dc05040db8b6a 0x96c0cf810e80ef) (w 0x59c11782750b46 0x2861a1802b005e 0x1abc05081130d61 0x6c34f80f50616)) (q (w 0x1aac1a181ad03d6 0x43e07e86a70d2e 0x19bc12282670025 0x97c11740918122) (w 0x2861a1802b0142 0x44e0f882470509 0x6c34f80f50141 0x1aac08780910d62)))) (q (q (q (w 0x3f401386a70d2e 0xc402a86ae8123 0xf4435a86b1090a 0x9b434f81b90026) (w 0x554122826704fe 0x24434b86ab0686 0x107c09480230dc6 0x15c0b740138036)) (q (w 0x964137869f0d6a 0x47c009866f0226 0x1b8c04880270d4e 0x4e20f81290046) (w 0x55c135805f00ed 0x8c08f80910026 0x4a4371841f004e 0x8e49686a88027))) (q (q (w 0x89c0cc819f0169 0x15e0b3857104a6 0x246142876d0a85 0x139402f830500ed) (w 0x24411e824504ee 0x8c060811f0e76 0x1e2a02fc3430026 0x1ba41a187cb00aa)) (q (w 0x9bc3c787890f0a 0x47c12382850e76 0x1de02f801b0026 0x12bc109820d02a1) (w 0x1e2c28180bd09ae 0x1ba423484e90a56 0x2f2048c78f0f0a 0x147402d84a30a06)))))))) (q (q (q (q (q (q (q (w 0x17e4048845680b7 0x16c21b807b0f0e 0x52c0b48665113e 0x11ec059405b8f1e) (w 0x8140fe805a8123 0x5d40a981fb040e 0x17e448d816680b7 0x16448f80908167)) (q (w 0x16c05980250052 0x4c01180c10036 0xa1413782590686 0x17c009873b023e) (w 0x17e4085402580ee 0x61439d830504f2 0x1dc012823d0326 0x8c1a180c100be))) (q (q (w 0x9609a801b0026 0x4b4014c0550f1d 0x1e2c3c286e90f12 0x8ac0cc856280b7) (w 0xac10380a10406 0xc43ef402b8686 0x36a018c26d04fe 0xc4015816702c2)) (q (w 0x8c1a1824100b6 0x6c3c587850dd2 0xae009873b042a 0xc40dc80290f11) (w 0x6c3c587850dd2 0xac182873b04ce 0x139406082670e76 0x7dc0f881eb026a)))) (q (q (q (w 0x8c1a180fd004a 0x1ec50040138026 0x4c46285a8804b 0x4c21980268027) (w 0xc1c3c44013823e 0xae3b4878a8053 0xc63c480890e75 0x16e1dc853b0775)) (q (w 0x97202fc1290d5d 0x62a03bc1a313ca 0x20c091408980e6 0x3418c811c8107) (w 0x184404f840d1012 0x1fc060811b0afe 0xef419a82fb00ca 0x17c02782b9034a))) (q (q (w 0x1d02006c6af0e56 0x1cac357805f00c6 0xa6c01c40638efa 0x1f411c83b3047a) (w 0x30411d40398172 0x16d43a080af040e 0x1e6c0b1806302ce 0x1abc395800d0886)) (q (w 0x1bc4041400d8036 0x1dbc357872b0f26 0x3620f800d0f6a 0x17c0c0856f05ed) (w 0x343af86af0e56 0x3bc0d1400d8036 0x1f60be81d480c7 0x1fe06483a103c5))))) (q (q (q (q (w 0x6401d8315034d 0x38c07b86010596 0x1ddc0c081f90346 0x114373877905be) (w 0x742c782828033 0x71c300804d0596 0x1e2200ec18101ee 0x10c062400d801a)) (q (w 0x1be41b0806f0232 0x20543fe887d067a 0x3dc0e380cf0fae 0x9ec0b381690322) (w 0x5c42cb40438546 0x1f043bb404582d6 0x1be068829c809b 0x3ac06480cf037d))) (q (q (w 0x7600e80a3044a 0x20e3ae847d0f39 0x24609e813b03b5 0x181400e803f0379) (w 0x60433887250e36 0xd740b788670b2a 0x10fc051804c803b 0xb442ca801d01a2)) (q (w 0x6040b7856f10ce 0x1ae200ec09306ba 0x1b54392871b012e 0x68c06885e10e4e) (w 0x2b201fc4a10126 0x87c05e409f81a2 0x17bc03f80ea8143 0x10f40df861c80ff)))) (q (q (q (w 0x31602a877c8147 0x1c6c35c80970e45 0x36e39287270daa 0x24a034c3bd00d1) (w 0x3be05c80d100b2 0x42e105820d0b55 0x122087c219012a 0x12c386411d8536)) (q (w 0x1f5c2f780688097 0x1a60b38181038e 0x404052822900c1 0x1a61a080688247) (w 0x4b6225844d0ca5 0xfb414d8065010d 0x21e179832f0666 0x2e40d180e103dd))) (q (q (w 0x46a0a9c04711d6 0x7bc0494155819a 0x68c07082a482af 0x38c04481a282d7) (w 0x33406381be8113 0x93c11d40898112 0x8c409a8366830b 0x46e0c0856f0236)) (q (w 0x1adc064831105dd 0x124200ac01504c2 0x1242064c19d0956 0x55a0c8c19d036e) (w 0x20bc14c415781a2 0x6760e287288327 0xfec31f83bd00ed 0x113c22680bc80ef)))))) (q (q (q (q (q (w 0x18340c38408817b 0x4b40a58640833f 0x1ce0398154825b 0x55607880ed03e9) (w 0x17c41da87d70a25 0xcfc22a8329077a 0x6360d4818c834b 0xa4c14a83d104ad)) (q (w 0x266c05f8298834f 0x2fe07389bd01e6 0x67a021c0eb0085 0x197c37e40f38716) (w 0x67e09e81410de2 0x6042b7881d0035 0x5e409d80448353 0x3fc08d801a808b))) (q (q (w 0x6b6111801a8237 0x15bc00d82e90c99 0x3d403b41b78302 0x6e632686a90d6a) (w 0x6a406081b70d45 0x6fc13e869e8353 0x2ac36c873d00c6 0x1cc20781810ade)) (q (w 0x6a439d87390e6a 0x18e0c0856f0236 0x181438f800f0035 0xd0423980a68157) (w 0x2aa053c71f0fc2 0xe2c204406380c6 0x4b402a847d01b2 0x1fa40ae81b503d2)))) (q (q (q (w 0x2a4178817b10d2 0x3c42f3860d0b4a 0x61c1e6818b0456 0x6c03a8091001e) (w 0xee41b584d88153 0x81c05440ab876a 0x52c30883d908a2 0x15bc03981670b46)) (q (w 0x1a7c04980690302 0x34406380c10d52 0x8ea039c0630236 0x81c32580ed008a) (w 0x1ce03981ac808b 0xa1408980330dc1 0x1db4099825104b2 0x5c022836703a6))) (q (q (w 0x8ec01d8617047a 0x18ec07181a30c96 0x15c40398735040e 0x11440b481670ad6) (w 0x1aa40d286b08067 0xeec3db829b011a 0x24c02381a70306 0x2e407780d10182)) (q (w 0x18c00d80750236 0x6c03a80e30066 0x45c41e864480e7 0x34070808d0342) (w 0x10dc03d83ef0f6e 0x2bc0c681a70306 0x23639a801b008e 0x234049802d02d5))))) (q (q (q (q (w 0x46c01980730c76 0x84047403380c6 0xf343f086b9073a 0xa6c00d818f0736) (w 0x1a405583b90cfe 0x17bc2b780050e3e 0x18c08480b90302 0xcc08d87250e36)) (q (w 0x86019871f035a 0x71c111818700fd 0x29c00d818f0302 0x1b5401080530126) (w 0xcc392871f0e4e 0x1aa010c11b00c6 0xd8c34f4033835e 0x24c41680650c9a))) (q (q (w 0x3aa031c0d10182 0x62c3bf81d1062e 0x8f400b85c1008a 0x1b9c1de864b00de) (w 0x7400c804d0e72 0x20b404982d11246 0x68c11680650076 0xc84228806301c6)) (q (w 0x6042b7814b0042 0x5e0b488550ad6 0x24c027840d1335 0x6600b802101a2) (w 0x1e3c12c88970565 0x6c103828702f6 0x3439d86e90f0a 0x1c00d401d80ca)))) (q (q (q (w 0x11600c8923118a 0x8740e185b70485 0x1bc0bd813b02f2 0x1cdc103864b01da) (w 0xcc1e1801b00e2 0x24c022800d003a 0x19401d8715105a 0x5c00c80e30346)) (q (w 0x5e01081690ad6 0x5c01080050691 0x7e414d806a8033 0x248c392869d0786) (w 0x15bc00c884d0d72 0x1402780930302 0x5e01080170e36 0x1cac03280010035))) (q (q (w 0x14c02c882d0e46 0x8422880b90212 0x1c8a000c71b002e 0x1941594019846e) (w 0x740708100803b 0x8407181a3003b 0x1c6c00c8001002e 0x7421f40018002)) (q (w 0x5c00080210732 0x54a00cc34f0126 0x5e00c8021002e 0x19aa00cc0c10045) (w 0x6842a48281037e 0x1cda00ec16f0c5e 0xcc1e186a701ea 0x68c2508923009a))))))) (q (q (q (q (q (q (w 0x4010809301a2 0x15bc0314023802e 0xcd4032818101c6 0x8c00080170572) (w 0x120401240018042 0x17c018401788ea 0x1af439d40218fd2 0x73409b82848047)) (q (w 0x18740ca402583ba 0x3b40c5819902e2 0x8bc098804104a2 0x15c40b48855040e) (w 0xc60b0813b02ce 0xc4017810d0b71 0x1bc00d802f804a 0x15ac2d18571047a))) (q (q (w 0x47c0b481670206 0x81c009809301a2 0xc600084510686 0xce07a84b30099) (w 0x8a013c0270001 0xba01dc0010062 0x59c2b885a3023e 0x81c0688103047a)) (q (w 0x24c0b4856b00de 0x1aea017c3430026 0x49c0908681026a 0x4018803b0d3e) (w 0x1e40a481888063 0x2940b682b30536 0xb640d583ef06a6 0x1fbc06f805c8077)))) (q (q (q (w 0x11602f87888083 0x1041428259059a 0x19415980a50246 0x6ac01d80e1054e) (w 0x24c1a180d1023e 0xc400d80010026 0x7b441b81488077 0x19415980a50356)) (q (w 0xec2d181dd0042 0x6c16c800102ce 0x175a01dc0310376 0x2d40e4822b006a) (w 0x1b140bb81e102c2 0x3c400f81d710d2 0x15ac068810d01ca 0x59c2b885a302d2))) (q (q (w 0xd60d080130126 0xaf421b8807080d 0x1940fd82b30336 0xa401a82a70586) (w 0x6c068803b0056 0xc40dd816f0c5e 0x41a180130126 0xae4f3801c8053)) (q (w 0x190c309816100be 0x43407880ed0042 0x59c2d1801b01c2 0xccc170801c806b) (w 0x1a34161803b840a 0x194038806d00ce 0x6ec0148035054e 0xd0c06884510036))))) (q (q (q (q (w 0xc400080130126 0x7c3bc80c48053 0x43407a83bf0ff2 0xd6009809301a2) (w 0xa1405a823d0bad 0x7740f281e102c2 0x84434877904de 0x3d407883bf006a)) (q (w 0x5a42b5811f021a 0x4c04981670b46 0xea01ac0450686 0xee032807100da) (w 0xd4020c2a70586 0x24c1a180d108a2 0xc400d80290026 0xa9a027c001008a))) (q (q (w 0xdb425081070076 0x3442288045009e 0x15c4018801b0052 0xd0c009809302ce) (w 0xcb40c440298002 0xa641be889900f2 0xbaa01dc04b0aee 0x1db428e84a3016e)) (q (w 0x11a40d785a900f6 0x56c012827902e6 0x7ec2eb823b047a 0xa403d803b0336) (w 0x59c320856b0ae2 0x34408f814b02d2 0x400980930686 0x9601380310036)))) (q (q (q (w 0x3b443481610055 0x9e070810d01e2 0x1f8a014c1670b46 0xae15385cd0836) (w 0xc406884510052 0x15bc022801b004a 0xd0c00980930302 0xd4250403b8002)) (q (w 0x15bc01d802b006b 0x24c1a180d10302 0x6c01280010026 0x8ec12781da8077) (w 0xbe414c89d102b6 0x344070810d07e2 0x59c2d181690ad6 0x34401580130126))) (q (q (w 0x6042b7807b0036 0x48c1a180130126 0xc401d80250002 0xa6c389837c8097) (w 0x198c06b839b05c2 0x3d41df867b009a 0x182027c01b021a 0xb841a9837d0016)) (q (w 0x1d9436e88ed04ba 0x1d5c0c0867100f6 0x17bc027802a8017 0xd0c06881810ade) (w 0x9400080130126 0xc401d807b0036 0x114401340258096 0x9e0b385a3008a)))))) (q (q (q (q (q (w 0xb842fa811d066d 0x4fc102801d0006 0xb0c032807100da 0x60430080d1054e) (w 0x6c22883d9004e 0x4c04980450062 0x10201dc0010686 0xec01980d108a2)) (q (w 0xc41a180130126 0xee00080450036 0x6c06880270055 0x24c0c0856f0062) (w 0xec00083430026 0x7a40ac8190804f 0x8ac0c585a50c3a 0x21a4095817702c2))) (q (q (w 0x434026801f0042 0x59c2d1804501a2 0x4c049816f0c5e 0x15bc01d80270056) (w 0xd0c06884510302 0xc400080130126 0x8600d802509a2 0xa6200bc07b002d)) (q (w 0x9e03d8123137a 0x84012803103e5 0x173400587e28057 0x15bc0158033054e) (w 0x2400b80270302 0x34400d802100f6 0x400980930686 0x401180250062)))) (q (q (q (w 0x2c48b80008017 0xabc32f87308003 0x2e2c9872b0e5a 0x58c3c882870f41) (w 0x81c18588a10276 0x5a42b581a10016 0x3ea005c1670b46 0x125425182e112e6)) (q (w 0x6843948593006e 0x4005816f0c5e 0x414265401785b2 0x1b1c26e89730d16) (w 0x39441d8163101a 0x81c18588a101c2 0x5a42b581a1002e 0x400581670b46))) (q (q (w 0x5e00b800c8043 0x1b1c26e81330d15 0x2284072883b02c6 0x8400b82070616) (w 0x5a42b5800d0342 0x5e00081670b46 0xf3425189730d71 0x684394818f006e)) (q (w 0x36403a80f28043 0x58c37780890106 0x3c409d85f91076 0x81c18588a101ca) (w 0x18440d080170042 0x15ac0c0856f0296 0x14d40b385a302d2 0xf64000800d0016))))) (q (q (q (q (w 0xbc0b1806e802f 0x8600980930686 0x80413281710b95 0x6cc038806d012a) (w 0x3f411b8107059a 0x1c8c302835b006e 0x68439486d501b6 0x15ac01081670ae2)) (q (w 0x2282011c00102d2 0x81c185810710ba 0x14d401080170046 0x15ac2d185710016) (w 0x684000816902ce 0x384097400b801a 0x129424982e107e2 0x18bc00580af0e62))) (q (q (w 0x340d0872d02de 0x5e00084430036 0x9a40e780b10421 0x6c005801701f2) (w 0x1e8200bc0010886 0x1e62011c79100aa 0x8ec12580b5017a 0x19f40b181e503c2)) (q (w 0x96078819f0046 0x16ec013c3c30485 0x834152807d0bf6 0x1bd43c582890f56) (w 0x199400681a1004a 0x168c0b4856b0296 0x38406881670ae2 0xe64038843f01da)))) (q (q (q (w 0x9600d81810ade 0xae4b985d507e1 0xbe0f281e10169 0x19f40b1823b0c3e) (w 0x9401586c70d8a 0x213407080f100e2 0x5c068843f0732 0x2bc049800d0342)) (q (w 0x6042b7801b0016 0x59c2d181690ad6 0x4221816f0c5e 0x96011879c802f) (w 0xc60d0823f003e 0x58c0ee81b10471 0x96401280338cfa 0x43416182cd027e))) (q (q (w 0x168c0b4856b0062 0x961a1811f02ce 0x684086823f0051 0x12414782ec8053) (w 0x17d42f285dd003a 0xc0a381d90066 0x1b409f820504b2 0xa9c16182cd00e2)) (q (w 0xd0c06880290b9a 0x15ac2d18017023e 0x5a40b3856f0c02 0xf6405780930302) (w 0x2c00680010886 0x43c16640038036 0x1b541ad82370586 0x2c00686050e46))))))))) (q (q (q (q (q (q (q (w 0x15200bc0030036 0xefc3fc86e70ef2 0x112422b402981ea 0x227c011802f0896) (w 0x684107813f02d2 0x1eac03b877e8047 0x8cc03680230f16 0xb0c08c8093019a)) (q (w 0x15bc014843f0346 0x1c401740238302 0x58c11f87791142 0x3d407883bf0cfa) (w 0x5a42b581a10f8a 0x73a014c1670b46 0x8c01482c303f6 0x340008443002e))) (q (q (w 0x5e001801b0016 0x49438384a704c9 0x172c3c3879d02b2 0x14d410680330c36) (w 0x9642b585a30c5e 0xa9c09f81fd040a 0x5a40b3816f004a 0xd406882c3059a)) (q (w 0x47c00980930686 0x6c0058003002e 0xd92001c00d0002 0x2e27a84f10712) (w 0x1d6200bc0c10371 0x1e82011c0650e2a 0x1ac2012c77b00ee 0x62c2f382f101ae)))) (q (q (q (w 0x30431d8091030e 0x6042f78111019a 0xa607881670b46 0xc611186ef0475) (w 0xc41ec84870051 0x81c00180e70b8a 0x400d81690ad6 0xd600786a28053)) (q (w 0x171401880c10052 0x5a42b5801b0006 0xa6103800101ce 0x3d442e864d0475) (w 0x40b4856b0036 0x95402d403b840e 0x18ec0ba8599078e 0x40018243002e))) (q (q (w 0x87411e80c10172 0x74c0e185390b6e 0x1b4049813d032e 0x9d406380cd00ca) (w 0x68c08c843f045e 0x6c014803b001e 0x5a42b581810ade 0x93c01787da8053)) (q (w 0x1d743ad87610077 0x19403887150062 0x3c40ab80e30446 0x168c0b4856b01c2) (w 0x1f4c351404182ce 0x10fc0608093008e 0x15bc020800f0346 0x3d432640458302))))) (q (q (q (q (w 0x8ec038803a808f 0x21743bc804701c6 0x3d407887c5077e 0x59c2d181690ad6) (w 0x504051403b8002 0x16c0b184d4808f 0x11c01a819d0093 0x304032806d0126)) (q (w 0x10fc05c80c7019a 0x11401d81a30232 0x6c00184870052 0x5a444f81810ade) (w 0x6405940298002 0x17e40378093040e 0x40b4856b0036 0x10401d40198052))) (q (q (w 0xa400c82c70002 0x106200cc01b0006 0x18142e2871f031e 0x22aa014c01b01c2) (w 0x4541da83f504e6 0x24c0c98035852a 0xc242e28723002a 0x46438f80b900ca)) (q (w 0x19c4014800f0346 0x140c0856f0bde 0x400d848701ce 0xfc2002c72d0daa) (w 0x27c111401585fe 0x14c04980150e3e 0x64a00ac0e10c0a 0x1cc4184826f0556)))) (q (q (q (w 0x6f403b871f00ca 0x1c9400d800f01b6 0x5405680298e46 0xc39280050036) (w 0xd54398403b8032 0xec049803f0552 0x1c9400280ad0e46 0x540d180030032)) (q (w 0xc00c8725000a 0xda401040058036 0x406140158036 0x58c0c2823e8033) (w 0x34408680190043 0x15ac00d83430126 0x1400cc01302d2 0x16ec06582428077))) (q (q (w 0x2740fe820d008e 0x1b7c377823b0472 0x5a444f856b0eba 0x1c40c0856f0b9a) (w 0x1c5406882a700da 0x6c01d82a700ca 0xc2438129002a 0x4c04980d10002)) (q (w 0x8201dc0050686 0x4c04980d1021a 0x11c26a88708043 0x194038806d0fc6) (w 0x17e41028021054e 0x227c00a801b0166 0xec3c381690ad6 0x3440008003090e)))))) (q (q (q (q (q (w 0x141a180130126 0xfe00a80048077 0x1401d80f50965 0x2d40da803c8083) (w 0xd7c065844b00ae 0x27409f81fd008e 0x30c0b1823b0472 0x6c01ec07100da)) (q (w 0x168c01f8041054e 0x5a40b3856b113e 0x3440008003090e 0x141a180130126) (w 0x66406580b48083 0x81411c820f008e 0x17e4038806d005e 0x15ac44f801b0166))) (q (q (w 0x1340b4803f054e 0x1043c287870f16 0x400184870076 0xd0c009809301a2) (w 0x1a433d4003800a 0x3440ab80930d0e 0xac3d0400581c2 0x58c3c8884b050e)) (q (w 0x3d4450813b10ba 0x684185820701c2 0x59c2d181690ad6 0xbe000816f0c5e) (w 0x161b3800501c5 0x4440ab823f0ef5 0x8f41a2403b81c2 0xbcc11c83bd07de)))) (q (q (q (w 0xccc3f9809302d6 0x1ffc0328067015e 0x3d4002803b01c6 0x15bc0d0844301c2) (w 0x40b4856b0302 0x68a002c01b005e 0x15bc00283c51056 0x9a002c01b0302)) (q (w 0x5f4049816b0b6e 0x2bc0fe82390456 0xc437786df0cfa 0x5a42b5875d0cf6) (w 0x15bc0a181670b46 0xec07180710302 0x40d0802f01ea 0x139c2518084804f))) (q (q (w 0x68407a803b004e 0x9e0fb802f0002 0xfe04b807704c9 0x1d5c22c829b00b5) (w 0x5340bf803f0ef6 0x16942e381b503d2 0x1b4110820f015e 0x8cc05c809300ca)) (q (w 0x10fc08c813f03fa 0xb0c00782cd0346 0xbc0028081004e 0x6040b4856f113e) (w 0x684000844309a2 0x17cc45e40058036 0x9e00d88690a2a 0x9c402180bb01a5))))) (q (q (q (q (w 0xac17687310446 0x18140c586b90bce 0x39407a80f101da 0x184436a872701c2) (w 0x1ca401b83130296 0x40b7862f0342 0xfc4c2828a807f 0x227c2d1802702ca)) (q (w 0x5a40b382810946 0x6c0d08593006e 0x9e00080050e52 0x101412480eb038d) (w 0x5ec10d80dd0802 0x33c0aa822b04b6 0x38c43481c103be 0x6c33f88bd04c6))) (q (q (w 0x3c436a87270e52 0x6042b7814b0cca 0x5ea01bc1670b46 0x7a40a7825f0416) (w 0x5c40af85a50b56 0x33c13188690456 0x3c436a87290222 0x168c029809301da)) (q (w 0x18bc015873102ce 0x39435c800102de 0xfe30281a101c2 0xef4045826d0559) (w 0x38c0b5806509ee 0xdc0408133007e 0x5bc317802b0e62 0x181435c80530126)))) (q (q (q (w 0x426880e101ca 0x9c002801b0342 0x8640858118806f 0xb340d1856f012a) (w 0x9c01b81810586 0x3400d80050daa 0xe1c07b40058006 0x87c15d8365070a)) (q (w 0x14e40cc817d02a2 0x10ec0b1823f0426 0x18742fb800b0892 0x444048818b02e2) (w 0x3c407a8207019a 0x5a442a856b01da 0x2172005c1670b46 0x6c018823b0b8a))) (q (q (w 0x9c068800a804f 0x121c07a81690ad6 0x2e10380e70036 0x3c00b85c50c75) (w 0x2400580d10126 0xc002801b01ce 0x1400581a30002 0x32c238400b8002)) (q (w 0x5a42b5889f046a 0x884023824f0c52 0x2174373877b0076 0x38407a80f102ae) (w 0x1a8a00bc0cd018e 0x227c00780250092 0x15bc08c806502d2 0x3a44cd40258302))))))) (q (q (q (q (q (q (w 0x4401282dd0c76 0x34404980c10172 0x4640368047001e 0x6c00081810ade) (w 0x5c24380c7019a 0x6c24384d10002 0x1a1c2f984568023 0x7bc00bc7c510ba)) (q (w 0x227c0388067008e 0x121c000816901c6 0xb4152402581c2 0x19404982230e2a) (w 0x11c00b802781c6 0x38c44f807100ce 0x384243800102d2 0x3d407880ed004a))) (q (q (w 0x1400580110036 0x2c00881a30006 0x10a005c0050006 0x61c05f80930382) (w 0x18142e2871f031e 0x1b5439380e101e2 0x6042b780e70012 0xcca008c01b0e52)) (q (w 0x1942e2872308ba 0x4400781190e3e 0x604398856f0ce2 0x3e00d80e70012) (w 0x14c049809f004d 0x3c00d80e10c0a 0x1400080030016 0x3c02980288023)))) (q (q (q (w 0x1400080030016 0x16008812f0022 0x1c94006802f0035 0x158c25180a08017) (w 0x66429c817d093a 0x15ac1098197049a 0x1f8c11082030cca 0x17e43c7814b02d2)) (q (w 0x6c00485c50166 0x1ba43c280f1009a 0x81c00080e70f0e 0xc002800b0e4a) (w 0x26002872501aa 0x21c273876d0999 0xac344823d03ba 0x6842fc86610cfa))) (q (q (w 0x168c31787e300ce 0x38c00d80930ad6 0x2bc0b4816702de 0x1e1c0018443001a) (w 0x55c07286c30002 0x1c940708009009a 0x8c071400b800a 0x55c005801b0446)) (q (w 0x1439280e1009a 0x1439280d50012 0x322004c015000b 0x169430e81e902b2) (w 0xac115818b0f42 0x212c3e2815d02c2 0x8400f81d710d2 0x24c06880e1021a))))) (q (q (q (q (w 0x5a42b581a10686 0x5bc31781670b46 0x1d72005c0010026 0x1b4019801d0da6) (w 0x81412c806500e2 0xb0c16682a70b9a 0x15bc2b585a30016 0x6c0c0816902ce)) (q (w 0x47c00184d1001a 0x4c04980d10002 0x24002812b0686 0x2e00c80048007) (w 0x15ac44f85a30079 0x3440b48167054e 0x3e1a180130126 0xc243801b0016))) (q (q (w 0xe00280010012 0x840198259044d 0x6c2b585a30342 0x47c006816902ce) (w 0xd0c009809301a2 0x81c00740098f0e 0x121c005801b0166 0xd0c06880030012)) (q (w 0x400280130126 0x26a002c5070007 0x7fc0a2400980a2 0x38c11d80710412) (w 0x2420781690ad6 0x1cf418081cb08da 0x5a444f87410db2 0x439f871b02c6)))) (q (q (q (w 0x1b410b80988013 0x38c11d823900e2 0x24005c0050346 0x1c6c39f801b02c6) (w 0x1d0c00081690ad6 0xc39d86bd0006 0x1cfc0b1800a8013 0xc0b4856b0e36)) (q (w 0x1a02005c01b0002 0xc040338469132e 0x14071801b0002 0xc0b4889f0016) (w 0xc39d86bd0012 0x1cec35e800a8013 0xe401a400b8006 0x131c04981931336))) (q (q (w 0x6c0b183090d3e 0x1c6c39f87150e72 0x1d0c00580090e76 0x1940b4889f0ad6) (w 0x4001800501c6 0x2436d801a8013 0x1af4001800501c6 0xcd2004c0030e76)) (q (w 0x1a044cb84690936 0x6c0b186db00ce 0x227c00280e300ca 0x1c6c000873f02d2) (w 0x1cec35e80090006 0xe07f80018006 0x1a002c9230001 0xc0028001118a)))))) (w 0x10cc09c846f0036 0x11246 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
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
  have good : Claims4 f s2208577 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1242,Z2341,Z3722⟩,⟨Z353,(R u96 (R u95 Z1640 95) 96),Z2692,(R Z3902 u93 93)⟩,⟨Z694,Z1893,(R (R Z2964 u123 123) u125 125),(R (R Z4017 u87 87) u91 91)⟩,⟨(R u18 Z985 18),(R Z2115 u97 97),Z3462,Z4130⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1306 18),Z2446,Z3787⟩,⟨(R u65 Z437 65),Z1754,(R (R Z2752 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨(R u15 Z778 15),Z1958,(R u124 Z3111 124),(R Z4039 u91 91)⟩,⟨Z1038,Z2179,Z3542,Z4157⟩⟩,⟨⟨(R u1 Z211 1),Z1402,Z2525,Z3826⟩,⟨(R u15 Z518 15),(R Z1793 u97 97),Z2789,Z3951⟩,⟨(R u18 (R u1 Z840 1) 18),Z2020,(R Z3201 u61 61),(R Z4060 u93 93)⟩,⟨(R u82 Z1109 82),Z2228,Z3594,(R u82 Z1109 82)⟩⟩,⟨⟨Z288,Z1510,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨Z618,Z1852,Z2898,Z3994⟩,⟨Z934,Z2080,Z3321,Z4110⟩,⟨Z1186,(R Z2297 u61 61),Z3651,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1251,Z2354,Z3739⟩,⟨(R Z402 u104 104),(R u34 (R u1 Z1666 1) 34),Z2706,Z3909⟩,⟨(R Z723 u110 110),(R Z1901 u97 97),(R Z2989 u60 60),(R Z4023 u87 87)⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3467,Z4136⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),Z2458,Z3793⟩,⟨(R u65 Z446 65),Z1766,Z2761,(R Z3931 u76 76)⟩,⟨(R u15 Z784 15),(R Z1983 u55 55),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z4044 u91 91)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z2195 u59 59),Z3553,Z4162⟩⟩,⟨⟨(R u65 Z227 65),Z1452,(R u34 (R u18 Z2551 18) 34),Z3831⟩,⟨(R u15 Z525 15),Z1799,Z2799,Z3956⟩,⟨(R u82 (R u65 Z866 65) 82),Z2027,(R (R Z3225 u125 125) u128 128),Z4079⟩,⟨(R u82 Z1120 82),Z2250,Z3602,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z309 15),(R u96 Z1539 96),Z2647,Z3875⟩,⟨Z624,Z1867,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3999⟩,⟨Z938,Z2089,Z3328,Z4115⟩,⟨(R Z1208 u32 32),Z2320,Z3680,(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1282 u91 91) u93 93),(R u63 (R u15 Z2392 15) 63),Z3758⟩,⟨Z406,(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u15 Z735 15),(R u34 Z1910 34),(R u124 Z2995 124),(R Z4028 u87 87)⟩,⟨(R u82 Z1010 82),(R u98 Z2145 98),Z3495,Z4141⟩⟩,⟨⟨Z146,Z1343,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3805⟩,⟨(R u65 Z452 65),Z1777,Z2776,(R Z3936 u76 76)⟩,⟨Z795,(R (R Z2006 u104 104) u111 111),(R (R u124 (R Z3122 u123 123) 124) u128 128),(R Z4049 u91 91)⟩,⟨(R u18 Z1081 18),Z2211,Z3577,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1469 u31 31) u61 61),Z2594,Z3837⟩,⟨(R u15 Z531 15),(R u34 Z1810 34),Z2859,(R Z3981 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,(R u63 Z3235 63),Z4093⟩,⟨Z1135,(R u124 Z2257 124),Z3632,Z1135⟩⟩,⟨⟨(R u15 Z317 15),Z1545,(R Z2673 u60 60),Z3883⟩,⟨(R u15 Z632 15),Z1877,(R (R Z2934 u59 59) u61 61),Z4007⟩,⟨(R (R Z964 u87 87) u91 91),Z2097,Z3339,Z4120⟩,⟨(R u96 Z1225 96),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3688,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1293 18),(R u63 Z2399 63),Z3765⟩,⟨(R u1 Z423 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2736,(R Z3921 u76 76)⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1937 98),(R u124 Z3003 124),(R Z4033 u87 87)⟩,⟨Z1025,(R u98 Z2163 98),Z3525,Z4151⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z1366 u31 31) u59 59),Z2499,Z3813⟩,⟨Z512,Z1789,Z2782,(R Z3944 u91 91)⟩,⟨(R u96 Z823 96),Z2013,Z3194,(R Z4055 u93 93)⟩,⟨(R u18 Z1094 18),(R (R Z2221 u111 111) u123 123),Z3585,(R u18 Z1094 18)⟩⟩,⟨⟨Z262,Z1500,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u98 Z1828 98),(R Z2880 u55 55),(R Z3985 u93 93)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2070,(R u63 Z3272 63),Z4105⟩,⟨(R (R Z1154 u31 31) u55 55),Z2276,Z3641,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z333,(R u96 (R u95 Z1634 95) 96),(R u124 Z2681 124),(R Z3895 u76 76)⟩,⟨Z653,Z1886,Z2947,Z4011⟩,⟨(R u18 Z972 18),Z2106,Z3424,Z4125⟩,⟨(R Z1231 u87 87),Z2331,Z3716,(R Z1231 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1245,Z2342,Z3724⟩,⟨Z361,(R u96 Z1649 96),(R u124 Z2693 124),Z3906⟩,⟨(R Z720 u110 110),Z1894,Z2965,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z997 82),Z2117,Z3463,Z4132⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1316 82),Z2450,Z3789⟩,⟨(R u65 Z440 65),Z1763,Z2753,(R Z3928 u76 76)⟩,⟨(R u15 Z779 15),Z1959,(R u124 Z3112 124),(R Z4040 u91 91)⟩,⟨Z1039,Z2185,Z3543,Z4158⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1420 u32 32) u60 60),(R (R Z2537 u97 97) u114 114),Z3827⟩,⟨(R u15 Z519 15),(R Z1794 u97 97),Z2793,Z3952⟩,⟨(R u82 (R u65 Z859 65) 82),Z2021,(R Z3202 u61 61),(R Z4061 u93 93)⟩,⟨(R u82 Z1113 82),Z2230,Z3595,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1522 u32 32),(R Z2644 u123 123),Z3868⟩,⟨(R u15 Z619 15),Z1854,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3995⟩,⟨Z935,Z2083,Z3323,Z4111⟩,⟨Z1188,(R Z2299 u61 61),Z3661,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1259,(R u63 Z2385 63),Z3745⟩,⟨(R Z403 u104 104),(R u34 (R u1 Z1668 1) 34),Z2707,Z3912⟩,⟨(R u15 Z725 15),(R Z1903 u97 97),(R Z2991 u60 60),(R Z4024 u87 87)⟩,⟨(R u82 Z1007 82),(R u34 Z2128 34),Z3488,Z4137⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),Z2459,Z3799⟩,⟨(R u65 Z447 65),Z1768,Z2762,(R Z3932 u76 76)⟩,⟨(R u15 Z786 15),(R Z1984 u55 55),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z4045 u91 91)⟩,⟨(R Z1074 u93 93),(R Z2196 u59 59),Z3560,Z4164⟩⟩,⟨⟨(R u65 Z231 65),Z1453,(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨Z528,(R u34 Z1800 34),(R Z2802 u114 114),Z3957⟩,⟨(R u18 Z890 18),Z2028,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4081⟩,⟨(R u82 Z1121 82),(R u124 Z2252 124),Z3603,(R u82 Z1121 82)⟩⟩,⟨⟨Z310,(R u96 Z1540 96),Z2653,Z3880⟩,⟨Z628,Z1868,(R (R Z2911 u104 104) u128 128),Z4000⟩,⟨Z940,Z2091,Z3333,Z4116⟩,⟨(R u96 Z1222 96),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3683,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1283 u91 91) u93 93),(R u63 Z2394 63),Z3759⟩,⟨(R u1 Z417 1),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1911 34),Z2997,(R Z4029 u87 87)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3496,Z4143⟩⟩,⟨⟨Z159,Z1355,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3806⟩,⟨Z460,Z1778,Z2778,(R Z3937 u76 76)⟩,⟨(R u96 Z817 96),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R u124 Z3123 124) u128 128),(R Z4051 u93 93)⟩,⟨(R u18 Z1083 18),(R (R Z2217 u111 111) u123 123),Z3578,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1470 u31 31) u61 61),Z2597,Z3840⟩,⟨Z536,(R u34 Z1811 34),Z2870,(R Z3982 u87 87)⟩,⟨(R u82 Z906 82),Z2064,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4097⟩,⟨Z1141,(R u124 Z2261 124),Z3635,Z1141⟩⟩,⟨⟨(R u15 Z318 15),Z1546,(R u124 Z2678 124),Z3884⟩,⟨(R u15 Z633 15),Z1880,(R (R Z2935 u59 59) u61 61),Z4008⟩,⟨(R (R Z965 u87 87) u91 91),Z2100,Z3341,Z4121⟩,⟨(R u96 Z1226 96),(R (R Z2327 u110 110) u125 125),Z3697,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1297 18),(R u63 (R u15 Z2401 15) 63),Z3773⟩,⟨(R u1 Z424 1),Z1746,(R (R Z2747 u119 119) u125 125),(R (R Z3922 u76 76) u87 87)⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1938 98),(R u124 Z3004 124),(R (R Z4034 u91 91) u93 93)⟩,⟨Z1027,Z2170,Z3538,Z4153⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1367 u31 31) u59 59),Z2511,Z3816⟩,⟨(R u15 Z513 15),Z1790,Z2783,(R Z3945 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2014,(R Z3198 u61 61),(R Z4056 u93 93)⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3586,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,Z1507,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨Z571,(R u98 Z1829 98),(R Z2881 u55 55),(R Z3986 u93 93)⟩,⟨Z917,Z2074,Z3317,Z4106⟩,⟨(R (R Z1155 u31 31) u55 55),Z2281,Z3642,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u96 (R u95 Z1635 95) 96),(R u124 Z2682 124),Z3896⟩,⟨(R (R Z665 u79 79) u93 93),Z1887,(R (R Z2959 u123 123) u125 125),Z4012⟩,⟨(R u18 Z974 18),Z2109,Z3434,Z4127⟩,⟨Z1235,Z2332,Z3718,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,Z2343,Z3733⟩,⟨Z378,(R (R u96 Z1658 96) u128 128),(R Z2696 u114 114),Z3907⟩,⟨(R Z721 u110 110),Z1898,Z2971,(R Z4020 u87 87)⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3464,Z4133⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1319 82),Z2453,Z3791⟩,⟨(R u65 Z441 65),Z1764,Z2755,(R Z3929 u76 76)⟩,⟨(R u15 Z781 15),(R Z1979 u55 55),(R u124 Z3113 124),(R Z4041 u91 91)⟩,⟨Z1043,(R Z2191 u59 59),Z3545,Z4159⟩⟩,⟨⟨(R u1 Z213 1),(R u124 (R u96 Z1433 96) 124),(R (R Z2538 u97 97) u114 114),Z3829⟩,⟨Z522,(R Z1795 u97 97),Z2794,Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),Z2025,Z3221,(R Z4062 u93 93)⟩,⟨(R u82 Z1114 82),Z2236,Z3596,(R u82 Z1114 82)⟩⟩,⟨⟨Z300,(R Z1526 u32 32),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨(R u15 Z621 15),Z1855,(R (R Z2907 u119 119) u128 128),Z3996⟩,⟨Z936,Z2086,Z3325,Z4113⟩,⟨Z1189,(R Z2300 u61 61),Z3665,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1260,(R u63 Z2388 63),Z3749⟩,⟨(R Z404 u104 104),(R u34 (R u1 Z1669 1) 34),Z2710,Z3913⟩,⟨(R u15 Z726 15),Z1905,(R u124 Z2992 124),(R Z4025 u87 87)⟩,⟨(R u82 Z1008 82),(R u34 Z2131 34),Z3489,Z4138⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1334 82),Z2460,Z3800⟩,⟨(R u65 Z449 65),Z1769,Z2767,(R Z3934 u76 76)⟩,⟨Z788,Z1997,(R (R u124 (R Z3120 u123 123) 124) u128 128),(R Z4046 u91 91)⟩,⟨Z1076,Z2198,Z3574,Z4166⟩⟩,⟨⟨(R u65 Z232 65),Z1455,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R u15 Z529 15),(R u34 Z1801 34),(R Z2804 u114 114),Z3958⟩,⟨(R u18 Z893 18),Z2029,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4083⟩,⟨Z1130,Z2254,Z3613,Z1130⟩⟩,⟨⟨(R u15 Z314 15),(R u96 Z1541 96),Z2654,Z3881⟩,⟨(R u15 Z630 15),Z1874,Z2912,Z4003⟩,⟨Z941,Z2093,Z3335,Z4118⟩,⟨(R u96 Z1223 96),(R (R Z2324 u110 110) u111 111),Z3684,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1288,(R u63 Z2396 63),Z3762⟩,⟨(R u1 Z420 1),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u15 Z746 15),(R u34 Z1916 34),Z2998,(R Z4030 u87 87)⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3500,Z4145⟩⟩,⟨⟨Z174,(R (R Z1363 u31 31) u59 59),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3809⟩,⟨Z472,Z1779,Z2779,(R Z3939 u76 76)⟩,⟨Z818,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3177,(R Z4053 u93 93)⟩,⟨(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3579,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u34 Z1813 34),Z2871,(R Z3983 u91 91)⟩,⟨(R u82 Z907 82),Z2065,(R u63 Z3266 63),Z4103⟩,⟨(R (R Z1151 u31 31) u55 55),(R u124 Z2266 124),Z3637,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z320 15),(R Z1551 u93 93),Z2679,Z3885⟩,⟨(R u15 Z634 15),Z1881,(R (R Z2938 u59 59) u61 61),Z4009⟩,⟨Z970,Z2102,Z3395,Z4123⟩,⟨Z1227,(R (R Z2328 u111 111) u125 125),Z3703,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1299 18),(R u63 (R u15 Z2402 15) 63),Z3774⟩,⟨(R u1 Z426 1),Z1751,(R (R Z2748 u119 119) u125 125),(R (R Z3923 u76 76) u91 91)⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1950 98),(R u124 Z3007 124),(R Z4036 u91 91)⟩,⟨Z1032,Z2172,Z3539,Z4154⟩⟩,⟨⟨(R u1 Z206 1),Z1394,Z2512,Z3817⟩,⟨Z515,Z1791,Z2787,Z3949⟩,⟨(R u18 (R u1 Z836 1) 18),Z2016,(R Z3199 u61 61),(R Z4057 u93 93)⟩,⟨(R u82 Z1107 82),Z2223,Z3591,(R u82 Z1107 82)⟩⟩,⟨⟨Z277,Z1508,Z2623,Z3854⟩,⟨Z588,(R u98 Z1839 98),(R Z2883 u55 55),Z3991⟩,⟨Z922,Z2076,Z3318,Z4108⟩,⟨Z1182,Z2283,Z3644,Z1182⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R u96 (R u95 Z1637 95) 96),(R u124 Z2690 124),(R Z3900 u87 87)⟩,⟨Z671,Z1888,(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨(R u18 Z981 18),(R Z2112 u97 97),Z3452,Z4128⟩,⟨Z1236,Z2333,Z3719,Z1236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,Z2345,Z3735⟩,⟨(R Z401 u104 104),(R u34 (R u1 Z1663 1) 34),Z2700,Z3908⟩,⟨(R Z722 u110 110),(R Z1900 u97 97),Z2972,(R Z4022 u87 87)⟩,⟨(R u82 Z999 82),(R u34 Z2122 34),Z3465,Z4135⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1323 82),Z2456,Z3792⟩,⟨(R u65 Z443 65),Z1765,Z2757,(R Z3930 u76 76)⟩,⟨(R u15 Z782 15),(R Z1982 u55 55),(R u124 Z3117 124),(R Z4042 u91 91)⟩,⟨Z1044,(R Z2193 u59 59),Z3546,Z4161⟩⟩,⟨⟨(R u65 Z226 65),(R u124 (R u96 Z1438 96) 124),(R (R Z2539 u97 97) u114 114),Z3830⟩,⟨(R u15 Z524 15),(R Z1796 u97 97),Z2795,Z3955⟩,⟨(R u82 (R u65 Z864 65) 82),Z2026,(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4064 u93 93)⟩,⟨(R u82 Z1115 82),Z2241,Z3598,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u96 Z1538 96),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R u15 Z622 15),Z1866,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3997⟩,⟨Z937,Z2088,Z3327,Z4114⟩,⟨Z1192,(R Z2302 u61 61),Z3670,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1271,(R u63 Z2390 63),Z3756⟩,⟨(R Z405 u104 104),(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u15 Z729 15),(R u34 Z1906 34),(R u124 Z2994 124),(R Z4026 u87 87)⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),Z3493,Z4140⟩⟩,⟨⟨Z139,Z1337,(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3803⟩,⟨(R u65 Z450 65),Z1770,Z2768,(R Z3935 u76 76)⟩,⟨Z790,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u124 (R Z3121 u123 123) 124),(R Z4047 u91 91)⟩,⟨(R u18 Z1077 18),Z2200,Z3575,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1464,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u15 Z530 15),(R u34 Z1802 34),(R Z2805 u114 114),Z3960⟩,⟨(R u18 Z894 18),Z2030,(R (R Z3229 u110 110) u128 128),Z4091⟩,⟨Z1132,(R u124 Z2255 124),Z3620,Z1132⟩⟩,⟨⟨(R u15 Z315 15),(R u96 Z1542 96),(R Z2671 u60 60),Z3882⟩,⟨(R u15 Z631 15),Z1875,(R (R Z2933 u59 59) u61 61),Z4006⟩,⟨Z953,Z2096,Z3337,Z4119⟩,⟨Z1224,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3686,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1290 18),(R u63 (R u15 Z2398 15) 63),Z3763⟩,⟨(R u1 Z421 1),(R u98 Z1739 98),Z2732,(R Z3920 u76 76)⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1922 34),Z3001,(R Z4031 u87 87)⟩,⟨Z1023,(R u98 Z2158 98),Z3505,Z4147⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1364 u31 31) u59 59),Z2488,Z3810⟩,⟨(R (R Z509 u66 66) u76 76),Z1780,Z2781,(R Z3943 u87 87)⟩,⟨(R u96 Z819 96),(R (R Z2010 u111 111) u119 119),Z3190,(R Z4054 u93 93)⟩,⟨(R u18 Z1089 18),(R Z2220 u123 123),Z3581,(R u18 Z1089 18)⟩⟩,⟨⟨Z244,(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u98 Z1827 98),Z2872,(R Z3984 u91 91)⟩,⟨(R u82 Z910 82),Z2067,(R u63 Z3267 63),Z4104⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2271 u76 76),Z3639,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R u96 (R u95 Z1633 95) 96),Z2680,Z3886⟩,⟨Z651,Z1882,Z2946,Z4010⟩,⟨(R u18 Z971 18),Z2103,Z3405,Z4124⟩,⟨(R u96 Z1228 96),Z2330,Z3706,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1303 18),Z2435,Z3786⟩,⟨Z429,Z1752,(R (R Z2750 u119 119) u125 125),(R (R Z3924 u76 76) u93 93)⟩,⟨Z777,(R (R Z1955 u104 104) u110 110),(R Z3016 u114 114),(R Z4038 u91 91)⟩,⟨Z1037,Z2174,Z3540,Z4155⟩⟩,⟨⟨(R u1 Z207 1),Z1397,Z2513,Z3823⟩,⟨(R u15 Z517 15),Z1792,Z2788,Z3950⟩,⟨(R u18 (R u1 Z838 1) 18),Z2019,(R Z3200 u61 61),(R Z4059 u93 93)⟩,⟨(R u82 Z1108 82),Z2224,Z3593,(R u82 Z1108 82)⟩⟩,⟨⟨Z287,Z1509,(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z590,(R u98 Z1841 98),(R Z2884 u55 55),Z3993⟩,⟨Z924,Z2077,Z3319,Z4109⟩,⟨Z1185,Z2285,Z3649,Z1185⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R u96 (R u95 Z1638 95) 96),(R u124 Z2691 124),(R Z3901 u91 91)⟩,⟨Z692,Z1892,(R (R Z2961 u123 123) u125 125),Z4016⟩,⟨(R u18 Z983 18),(R Z2114 u97 97),Z3460,Z4129⟩,⟨Z1239,Z2339,Z3721,Z1239⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

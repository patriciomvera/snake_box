import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2577098 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981347) (lf 90119) (lf 90119)) (lf 129204361715851) (lf 62128917192777) (lf 66528305946681)) (node (node (lf 5570207763) (lf 15435874371) (lf 5570207763) (lf 5570207763)) (lf 8929061901273753084066) (lf 53332287348761) (lf 3211569)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 9298154428528259072156) (lf 3309923)) (node (lf 12953297041) (lf 1745101) (lf 110016382146554406048989228) (lf 10201464856))) (node (node (node (lf 188423) (lf 133052584837166) (lf 188423) (lf 188423)) (lf 15906250925) (lf 102157552558725185994768402) (lf 139104060407996)) (node (node (lf 1220629) (lf 14362214486) (lf 1220629) (lf 1220629)) (lf 16443154611) (lf 136904298930377) (lf 3506491)) (node (lf 102815008792731) (lf 68723570860061) (lf 8929260084949279064226) (lf 3309941)) (node (lf 1859747) (lf 5436416071) (lf 7584161873) (lf 10469810204))) (node (node (node (lf 5033271307) (lf 136351656640566) (lf 5033271307) (lf 5033271307)) (lf 35737416622125) (lf 7852433491) (lf 3244303)) (node (node (lf 47830836387863) (lf 15033303136) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136309) (lf 990912328639266970) (lf 3162439)) (node (lf 8043618172539944263826) (lf 106115557073053) (lf 6913024039) (lf 3383707)) (node (lf 100617059377319) (lf 14698520779) (lf 16309182643) (lf 119857371365406))) (node (node (node (lf 918828892453707914) (lf 117660629778496) (lf 918828892453707914) (lf 918828892453707914)) (lf 797232803100295312) (lf 1540279456911474758) (lf 3490079)) (node (node (lf 100615985488019) (lf 15435956326) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719513) (lf 123709890977997) (lf 3293529)) (node (lf 157232243359766) (lf 106115490054320) (lf 7315742795) (lf 136349106503696)) (node (lf 12416524455) (lf 14832738507) (lf 9298276040563618513076) (lf 12886237248)))) (node (node (node (node (lf 1335431) (lf 102266258800686) (lf 1335431) (lf 1335431)) (lf 8633913990596238000266) (lf 15101206733) (lf 1693419987324829752)) (node (node (lf 5570256915) (lf 917571) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 66526963769429) (lf 3326259)) (node (lf 50029725442067) (lf 103366643826842) (lf 1585320401323098192) (lf 3342701)) (node (lf 15100747921) (lf 1630279) (lf 1067481769849749676) (lf 86871887822876))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 118211795902611) (lf 3195139)) (node (node (lf 10182981059645553156114) (lf 123159932829786) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154581) (lf 1794139) (lf 3408193)) (node (lf 102814874558603) (lf 68723839311901) (lf 893029) (lf 3408249)) (node (lf 1482915) (lf 7047094345) (lf 1990771) (lf 10469900316))) (node (node (node (lf 2885902347) (lf 13087752250) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 7852433429) (lf 3293461)) (node (node (lf 47832446984211) (lf 15435874405) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 53332555817037) (lf 3342667)) (node (lf 1286173) (lf 139100905906333) (lf 127008828350631) (lf 95667175669776)) (node (lf 127005875364007) (lf 14698504331) (lf 66528306159701) (lf 128653464518686))) (node (node (node (lf 3154370571) (lf 126456722931776) (lf 3154370571) (lf 3154370571)) (lf 63225878454323) (lf 14564384979) (lf 3227941)) (node (node (lf 118209782210711) (lf 15704391786) (lf 118209782210711) (lf 118209782210711)) (lf 106115288604825) (lf 121510733455517) (lf 3490139)) (node (lf 10671595665) (lf 680003) (lf 7181262891) (lf 10939990040)) (node (lf 15637815465) (lf 15906513101) (lf 2040039) (lf 14362632278)))) (node (node (node (node (lf 1597579) (lf 117659421818926) (lf 1597579) (lf 1597579)) (lf 7315234859) (lf 15101206673) (lf 1711436585663037532)) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 123709622509781) (lf 3506487)) (node (lf 50029859659795) (lf 35738222026805) (lf 15101305041) (lf 3482023)) (node (lf 1008911880117485712) (lf 14430052551) (lf 925743) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 119858981978166) (lf 13355901063) (lf 13355901063)) (lf 385067) (lf 120410953375891) (lf 3293443)) (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828646) (lf 1558295504352788506) (lf 3522881)) (node (lf 120407194820755) (lf 139101174472891) (lf 1941733) (lf 3539321)) (node (lf 1482925) (lf 14027399367) (lf 1666395641519685682) (lf 10940039198))) (node (node (node (lf 11476885643) (lf 15369453626) (lf 11476885643) (lf 11476885643)) (lf 62126769446953) (lf 14295916693) (lf 3522841)) (node (node (lf 47832446984199) (lf 917605) (lf 47832446984199) (lf 47832446984199)) (lf 66524279119897) (lf 51133398229021) (lf 3277139)) (node (lf 10478164998020038606868) (lf 35738222010417) (lf 66528037642343) (lf 117657408552976)) (node (lf 3288670247) (lf 5436448843) (lf 112434676543674628493180980) (lf 138549069316126))) (node (node (node (lf 44533509398537) (lf 136352327729216) (lf 44533509398537) (lf 44533509398537)) (lf 92484965266054652776169490) (lf 14430134423) (lf 3162407)) (node (node (lf 7896026202252887867526) (lf 16241279088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9150418326558640242840) (lf 139103322218709) (lf 3375457)) (node (lf 12953313433) (lf 1728707) (lf 129758144512202) (lf 105563317338136)) (node (lf 58827831894059) (lf 13960298694) (lf 1990871) (lf 15435874339)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 63227757764691) (lf 139104664395965)) (node (node (lf 12013756563) (lf 14362124374) (lf 12013756563) (lf 12013756563)) (lf 7852236853) (lf 123709622509721) (lf 3326265)) (node (lf 50031738707979) (lf 33539064504349) (lf 63229100089443) (lf 3506547)) (node (lf 811043) (lf 14430036103) (lf 1648379043383132206) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 11812593834) (lf 8929206034056095482002) (lf 3482023)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 120410684874907) (lf 3227973)) (node (lf 120409073868947) (lf 139100906021037) (lf 7047274567) (lf 3391869)) (node (lf 1368103) (lf 15638012041) (lf 16443662515) (lf 105563719991326))) (node (node (node (lf 15944059559947) (lf 133053390143546) (lf 15944059559947) (lf 15944059559947)) (lf 106114751783081) (lf 16443482325) (lf 3522845)) (node (node (lf 87421443301511) (lf 16643981413) (lf 87421443301511) (lf 87421443301511)) (lf 94300641436780481642561560) (lf 68725987057693) (lf 3424599)) (node (lf 12684861589) (lf 175926222979120) (lf 108807456308923179341512744) (lf 126453501706256)) (node (lf 3288670217) (lf 7315529805) (lf 139104664576181) (lf 12215148598))) (node (node (node (lf 936845489248239752) (lf 14630469699) (lf 936845489248239752) (lf 936845489248239752)) (lf 133603213615283) (lf 53332287348821) (lf 3424553)) (node (node (lf 48932092846103) (lf 138554706460786) (lf 48932092846103) (lf 48932092846103)) (lf 1414163272303001626) (lf 139103322218653) (lf 3490145)) (node (lf 15101075615) (lf 11953940565911115726914) (lf 129207784521898) (lf 123155503644696)) (node (lf 129204361732267) (lf 1654982) (lf 1761463) (lf 917539))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 53331750363153) (lf 1693419988130267224)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 8929043885775664726162) (lf 66526426882121) (lf 3162419)) (node (lf 1269787) (lf 102816351084699) (lf 9298167940976408625308) (lf 3342691)) (node (lf 15100780689) (lf 1876173) (lf 139104127639757) (lf 133051108442136))) (node (node (node (lf 319495) (lf 136351119769646) (lf 319495) (lf 319495)) (lf 15906349229) (lf 102158438002440724053245970) (lf 1139544861982818492)) (node (node (lf 15944596496403) (lf 133055269191766) (lf 15944596496403) (lf 15944596496403)) (lf 12685090997) (lf 123709622395033) (lf 3522875)) (node (lf 120407194837147) (lf 68723839311925) (lf 8929278099347788546210) (lf 3342709)) (node (lf 368681) (lf 5973286983) (lf 7584161841) (lf 15369207836))) (node (node (node (lf 221195) (lf 138550679928886) (lf 221195) (lf 221195)) (lf 35737416622121) (lf 6241853525) (lf 3522833)) (node (node (lf 47832447000599) (lf 133055940280416) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558569) (lf 120410617757850) (lf 3211591)) (node (lf 8043618172539944263818) (lf 139101174472877) (lf 6912794663) (lf 83572547584016)) (node (lf 96218610196615) (lf 15772262603) (lf 1099011914909499570) (lf 123155906297886))) (node (node (node (lf 2080514059) (lf 119859653066816) (lf 2080514059) (lf 2080514059)) (lf 864788446778294416) (lf 1540279456911474710) (lf 3522847)) (node (node (lf 118208171532435) (lf 133056342933606) (lf 118208171532435) (lf 118208171532435)) (lf 101717107875993) (lf 139103322218715) (lf 3359067)) (node (lf 10671579287) (lf 1597507) (lf 7315742763) (lf 85772107743256)) (node (lf 15637749927) (lf 15906480331) (lf 9150688575524852891828) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 105564793733166) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 14027432081) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 1597552) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 66526963769417) (lf 3359031)) (node (lf 50029725442059) (lf 103366643761306) (lf 193520556802136) (lf 3211631)) (node (lf 15101075609) (lf 56630687899719) (lf 1135037413527748780) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 133605361361107) (lf 3227907)) (node (node (lf 86321931657363) (lf 14630559834) (lf 86321931657363) (lf 86321931657363)) (lf 9002857885867424759956) (lf 1558296054712647754) (lf 3440961)) (node (lf 120407060603019) (lf 106115557187765) (lf 958565) (lf 3424633)) (node (lf 1417385) (lf 5436416009) (lf 64329148424243) (lf 133051376877596))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 14564368595) (lf 3375385)) (node (node (lf 30238650327047) (lf 15436914790) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136281) (lf 68725987057755) (lf 3457357)) (node (lf 51129237069845) (lf 7084401006900703232156) (lf 15503777959) (lf 100065222246416)) (node (lf 127005338427527) (lf 15772246155) (lf 68727329415253) (lf 10604118046))) (node (node (node (lf 3154370567) (lf 128655746220096) (lf 3154370567) (lf 3154370567)) (lf 32439284424723) (lf 14564384967) (lf 3260709)) (node (node (lf 118209782145159) (lf 133056611369066) (lf 118209782145159) (lf 118209782145159)) (lf 136902151184553) (lf 139103053766861) (lf 3539291)) (node (lf 12953313437) (lf 811075) (lf 130307900334251) (lf 95667712540696)) (node (lf 15637881001) (lf 15906611405) (lf 2040023) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 119858445107246) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 1008921229187940496) (lf 1711436585663037500)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 3825639445) (lf 119311441764505) (lf 3522871)) (node (lf 32437673615371) (lf 35738222026797) (lf 15101272273) (lf 3359091)) (node (lf 319523) (lf 15503794375) (lf 876647) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 385063) (lf 133605361344659) (lf 3326211)) (node (node (lf 117110136316053) (lf 14630649946) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501828630) (lf 121510733439179) (lf 3547567)) (node (lf 102815008776331) (lf 103916399665309) (lf 2007269) (lf 3187075)) (node (lf 1876141) (lf 14564270279) (lf 1666395090623021106) (lf 95668115193886))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 14832836821) (lf 3244315)) (node (node (lf 87421443301523) (lf 1876080) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023593) (lf 68725718605853) (lf 3293523)) (node (lf 10478164998020038606860) (lf 1441187618913452080) (lf 66527500754985) (lf 119856431841296)) (node (lf 3825541159) (lf 6241755211) (lf 112434676557187076642734132) (lf 11677319203))) (node (node (node (lf 10035389090457605734408) (lf 138551351017536) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 92487031319405306755432466) (lf 14430036119) (lf 3211559)) (node (node (lf 7896026205551489900678) (lf 16643981424) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1531963) (lf 123709890928797) (lf 3408225)) (node (lf 15100797081) (lf 1859779) (lf 129758144512170) (lf 13087473688)) (node (lf 90068884478223274941366282) (lf 13960298694) (lf 1990839) (lf 15436374118)))) (node (node (node (node (lf 73735) (lf 126455514972206) (lf 73735) (lf 73735)) (lf 12684992683) (lf 63228026200147) (lf 139104597410012)) (node (node (lf 14161240211) (lf 15369683030) (lf 14161240211) (lf 14161240211)) (lf 7852171285) (lf 119311441666201) (lf 3359035)) (node (lf 85231410240267290920763402) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3539315)) (node (lf 1368227) (lf 15503777927) (lf 7584194665) (lf 117658213859356))) (node (node (node (lf 900812294115631238) (lf 128655075131446) (lf 900812294115631238) (lf 900812294115631238)) (lf 11812593830) (lf 1744981) (lf 3514795)) (node (node (lf 17044108140563) (lf 15369764960) (lf 17044108140563) (lf 17044108140563)) (lf 828762948696850582) (lf 120960977617098) (lf 3260741)) (node (lf 120409073868939) (lf 139100906021021) (lf 7047274535) (lf 3416479)) (node (lf 56628540153895) (lf 1663051) (lf 134706483716275) (lf 10603749406))) (node (node (node (lf 24740957921293) (lf 136351925076026) (lf 24740957921293) (lf 24740957921293)) (lf 97318524493969) (lf 14832803989) (lf 3359007)) (node (node (lf 100615985504407) (lf 16644874360) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719541) (lf 105180088500219139439820828) (lf 3490135)) (node (lf 14832607389) (lf 1441187618913452080) (lf 1049465172316979368) (lf 128652524994576)) (node (lf 7046766601) (lf 7315628109) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 1204243) (lf 14631329882) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 48934106603545) (lf 3244331)) (node (node (lf 48932092846101) (lf 138555109113976) (lf 48932092846101) (lf 48932092846101)) (lf 1414163272302936090) (lf 139103053717661) (lf 3514795)) (node (lf 10537345169) (lf 1679561) (lf 1941613) (lf 15369175064)) (node (lf 129205167038635) (lf 1712209) (lf 1117025763931635894) (lf 1335408))))) (node (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 62128917192721) (lf 1693419988130267192)) (node (node (lf 3422740499) (lf 15704342595) (lf 3422740499) (lf 3422740499)) (lf 8929061900174174208146) (lf 48934106505241) (lf 3277107)) (node (lf 32437673631771) (lf 846779546229620890) (lf 1843297) (lf 3178857)) (node (lf 15101075613) (lf 1876181) (lf 139104127639725) (lf 136349643374616))) (node (node (node (lf 581639) (lf 138550143057966) (lf 581639) (lf 581639)) (lf 15906218125) (lf 102158438020455122562727954) (lf 3162371)) (node (node (lf 46731190542357) (lf 136353804124246) (lf 46731190542357) (lf 46731190542357)) (lf 16443187381) (lf 136904298930329) (lf 3350935)) (node (lf 102814874558611) (lf 35738221912093) (lf 827491) (lf 3252619)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 7583965233) (lf 126454307012636))) (node (node (node (lf 352267) (lf 105565599039546) (lf 352267) (lf 352267)) (lf 35737416622097) (lf 5973385237) (lf 3178773)) (node (node (lf 30238650327059) (lf 136354475212896) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558553) (lf 1810525) (lf 3342663)) (node (lf 8043618171440365453450) (lf 139101174472861) (lf 15504007367) (lf 85771570872336)) (node (lf 127005338443943) (lf 129207314784459) (lf 2007157) (lf 15369224222))) (node (node (node (lf 2080514055) (lf 123158187999296) (lf 2080514055) (lf 2080514055)) (lf 1466419) (lf 1540279456911376406) (lf 3178789)) (node (node (lf 100615985488007) (lf 136354877866086) (lf 100615985488007) (lf 100615985488007)) (lf 106115288703129) (lf 123709890977949) (lf 3391835)) (node (lf 10671571094) (lf 581699) (lf 7181459531) (lf 86871619387416)) (node (lf 12416589993) (lf 13758980237) (lf 9298262528114529304756) (lf 1597603)))) (node (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 15101206729) (lf 2072701)) (node (node (lf 10134659219) (lf 16241279043) (lf 10134659219) (lf 10134659219)) (lf 4094074931) (lf 66526963769369) (lf 3408183)) (node (lf 50031738724379) (lf 102816283967642) (lf 193520556802128) (lf 3285391)) (node (lf 15101075601) (lf 56630687883271) (lf 925803) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (lf 401455) (lf 120410819158163) (lf 3260675)) (node (node (lf 117108257235091) (lf 15369715802) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 1558296054712647706) (lf 3473729)) (node (lf 120409073885339) (lf 106115557187757) (lf 1876195) (lf 3449251)) (node (lf 1482921) (lf 7047159881) (lf 1666395641519816786) (lf 136349911810076))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 14832804051) (lf 3424537)) (node (node (lf 47830836371463) (lf 15704342629) (lf 47830836371463) (lf 47830836371463)) (lf 35737953542169) (lf 53332555816989) (lf 3211601)) (node (lf 51131384569877) (lf 9298023808193998979228) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 8486322021408760414342) (lf 129207314768011) (lf 68727597867093) (lf 133051511095326))) (node (node (node (lf 1215997189231296518) (lf 12885819456) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 63225878470707) (lf 14430134471) (lf 3309861)) (node (node (lf 7895918115861830975622) (lf 136355146301546) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184537) (lf 121510733389981) (lf 3244381)) (node (lf 15100797085) (lf 1630403) (lf 130307900137643) (lf 100065759117336)) (node (lf 15637749897) (lf 15906480269) (lf 2039991) (lf 14631067738)))) (node (node (node (node (lf 1597587) (lf 123156980039726) (lf 1597587) (lf 1597587)) (lf 3288702989) (lf 1728595) (lf 1711436585662906428)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 123709622509769) (lf 3211577)) (node (lf 50029859659787) (lf 35738222026781) (lf 123709823844560) (lf 3391859)) (node (lf 352291) (lf 13490512007) (lf 876591) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 12214640694) (lf 1122313) (lf 1122313)) (lf 97318524510375) (lf 8043744303020015894674) (lf 3350935)) (node (node (lf 954848893111279762) (lf 133055537627226) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501730326) (lf 121510733439131) (lf 3178821)) (node (lf 120407194820747) (lf 139100906021045) (lf 1892455) (lf 3219847)) (node (lf 1876149) (lf 14564335817) (lf 16443662563) (lf 100066161770526))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 91882494582086001678942224) (lf 16443449557) (lf 3391773)) (node (node (lf 100615582834835) (lf 16241279077) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 68725987057749) (lf 3359063)) (node (lf 12684861595) (lf 175926223011896) (lf 66528037642313) (lf 123154966773776)) (node (lf 7046766631) (lf 5167996941) (lf 139104933028083) (lf 11678277678))) (node (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (lf 102816619602099) (lf 972895731106496662) (lf 3309863)) (node (node (lf 7896026205551422750854) (lf 16912449648) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064487963) (lf 139103322218701) (lf 3440993)) (node (lf 12953313425) (lf 630857) (lf 129758144315562) (lf 117657945423896)) (node (lf 102816082665643) (lf 1704138) (lf 1892567) (lf 15704342563)))) (node (node (node (node (lf 2617319431) (lf 128654538260526) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 63228026216531) (lf 139104597409980)) (node (node (lf 14161436819) (lf 126458199326806) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 136904298930389) (lf 3391803)) (node (lf 87421711769747) (lf 33539064438813) (lf 133606435250403) (lf 3178869)) (node (lf 1400995) (lf 8486466154191170060422) (lf 7584194641) (lf 119857237147676))) (node (node (node (lf 106507) (lf 12214730806) (lf 106507) (lf 106507)) (lf 11745444006) (lf 5973385299) (lf 3547567)) (node (node (lf 30238247673875) (lf 126458870415456) (lf 30238247673875) (lf 30238247673875)) (lf 1515577) (lf 120960977617050) (lf 3293509)) (node (lf 6862900449933387776138) (lf 106115557138589) (lf 57731273252903) (lf 3506557)) (node (lf 56628540137479) (lf 58829979623499) (lf 134706483585203) (lf 13087522846))) (node (node (node (lf 42333143965709) (lf 138550948364346) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783057) (lf 9003002018649834406036) (lf 3408159)) (node (node (lf 118208171548823) (lf 16913309820) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974297) (lf 105181121531399715324264476) (lf 3539287)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 1117020815994978472) (lf 9664593936)) (node (lf 89464347826477860678582280) (lf 100344827939109294114947084) (lf 139104933028021) (lf 12483584058))) (node (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (lf 133603213631667) (lf 53332287348809) (lf 3309867)) (node (lf 10330573028832560988180) (lf 1414162721943142426) (lf 139103053652125) (lf 3539297)) (node (lf 12953297049) (lf 1745097) (lf 68727060930637) (lf 126454038577176)) (node (lf 102816082649227) (lf 62128917192781) (lf 2039929) (lf 16241279011))))) (node (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 12396716465226405969936) (lf 1693419988130136120)) (node (node (lf 3422773267) (lf 15705071722) (lf 3422773267) (lf 3422773267)) (lf 8929061901273685835922) (lf 66526426882073) (lf 3309875)) (node (lf 50029859676187) (lf 103366643826858) (lf 53332555800657) (lf 3309933)) (node (lf 12953264273) (lf 1026937276964864194) (lf 1135037413930598604) (lf 138548666662936))) (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 133605092925651) (lf 3187075)) (node (node (lf 10182981059645284720658) (lf 138552827412566) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443220149) (lf 9150593986187843240136) (lf 3375425)) (node (lf 120407060603027) (lf 68723839311917) (lf 860261) (lf 3375481)) (node (lf 1417379) (lf 5973352521) (lf 13577312604388730732592) (lf 128653330300956))) (node (node (node (lf 614411) (lf 12482797626) (lf 614411) (lf 614411)) (lf 62126769446959) (lf 6241820693) (lf 3277077)) (node (node (lf 47830836371475) (lf 138553498501216) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023607) (lf 53332555817045) (lf 3162443)) (node (lf 8043618172539877081226) (lf 139100905971869) (lf 15504007335) (lf 86871082516496)) (node (lf 100617059360903) (lf 15772377291) (lf 68727597867123) (lf 126454441230366))) (node (node (node (lf 3154370577) (lf 15369502784) (lf 3154370577) (lf 3154370577)) (lf 32439284441139) (lf 1540278906820018198) (lf 3195173)) (node (node (lf 118208171532423) (lf 138553901154406) (lf 118208171532423) (lf 118208171532423)) (lf 136902151184565) (lf 139103053766869) (lf 3440987)) (node (lf 10671595673) (lf 614467) (lf 7181459499) (lf 10200834072)) (node (lf 11879653513) (lf 14832771277) (lf 2040051) (lf 14362001443)))) (node (node (node (node (lf 1335435) (lf 13087653934) (lf 1335435) (lf 1335435)) (lf 3020251149) (lf 14027399313) (lf 68726792364093)) (node (node (lf 10403094675) (lf 16241942642) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 103972048106303450790821912) (lf 3424567)) (node (lf 32437673615379) (lf 1548349) (lf 193520556769360) (lf 3457393)) (node (lf 1008893188419813520) (lf 12027736542807803314182) (lf 925799) (lf 95667980976156))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 3154468903) (lf 133605361377491) (lf 3285391)) (node (node (lf 99516339626131) (lf 126458467762266) (lf 99516339626131) (lf 99516339626131)) (lf 11437233557518980268054) (lf 1558296054712582170) (lf 3506497)) (node (lf 102815008776339) (lf 106115557187741) (lf 1908965) (lf 3506553)) (node (lf 1876137) (lf 7047028745) (lf 1666395641519816754) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 123157785346106) (lf 13624254603) (lf 13624254603)) (lf 35737416572945) (lf 16443416787) (lf 3490073)) (node (node (lf 47832447049751) (lf 15705350250) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023605) (lf 68725718605901) (lf 3162451)) (node (lf 10478164980977407000588) (lf 1581121) (lf 1908841) (lf 105562780467216)) (node (lf 1384489) (lf 8634058123378647646346) (lf 68727597867061) (lf 136350046027806))) (node (node (node (lf 3288473613) (lf 133053792796736) (lf 3288473613) (lf 3288473613)) (lf 63225610002451) (lf 118211661586583) (lf 3326245)) (node (node (lf 7896026205551489900690) (lf 138554169589866) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 9150449853405433594024) (lf 139103053766813) (lf 3318163)) (node (lf 10671562897) (lf 1663171) (lf 129207851638955) (lf 102264782405656)) (node (lf 1400875) (lf 14027415751) (lf 1990887) (lf 15033720928)))) (node (node (node (node (lf 873787397950750854) (lf 11677769774) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315365933) (lf 50033618231379) (lf 1711436585126035516)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 4094074901) (lf 136904298930391) (lf 3277113)) (node (lf 50031738740763) (lf 68723839311931) (lf 1859683) (lf 3424627)) (node (lf 417827) (lf 15503909063) (lf 843823) (lf 10469531676))) (node (node (node (lf 22541129293831) (lf 15369420854) (lf 22541129293831) (lf 22541129293831)) (lf 96768768688294) (lf 8929188018558074372242) (lf 3449251)) (node (node (lf 954862087519273109) (lf 136354072559706) (lf 954862087519273109) (lf 954862087519273109)) (lf 1396146124410372118) (lf 121510733373595) (lf 3195205)) (node (lf 120409073901723) (lf 103916399599773) (lf 57731273482311) (lf 3375485)) (node (lf 1026919682631073954) (lf 15638077641) (lf 16443662547) (lf 102265185058846))) (node (node (node (lf 909820593553113227) (lf 12483166266) (lf 909820593553113227) (lf 909820593553113227)) (lf 106114751783085) (lf 14564368533) (lf 3490077)) (node (node (lf 118207768879251) (lf 16242221170) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 68725987057741) (lf 3408215)) (node (lf 14832345243) (lf 175926223011888) (lf 66528037642281) (lf 15369109520)) (node (lf 3825606697) (lf 6241787981) (lf 139104664576213) (lf 12214255651))) (node (node (node (lf 14027202705) (lf 14362894422) (lf 14027202705) (lf 14027202705)) (lf 102816485367955) (lf 1777753) (lf 3326247)) (node (node (lf 1253401) (lf 136355683172466) (lf 1253401) (lf 1253401)) (lf 1414163272303001642) (lf 123709890863261) (lf 3473761)) (node (lf 15100797073) (lf 696393) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 96218878664843) (lf 1704134) (lf 1892535) (lf 15704809578)))) (node (node (node (node (lf 4764803079) (lf 11677859886) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 50033618214931) (lf 139104597278908)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 123709622493337) (lf 3440955)) (node (lf 87421711769739) (lf 68723570860077) (lf 8634112179769926238370) (lf 3277173)) (node (lf 1466531) (lf 1646665) (lf 7584194609) (lf 123155772080156))) (node (node (node (lf 2885787659) (lf 133053121708086) (lf 2885787659) (lf 2885787659)) (lf 1450033) (lf 6241820755) (lf 3383707)) (node (node (lf 30238650343447) (lf 128657893703776) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 120960977551514) (lf 3342661)) (node (lf 8043492070650799079562) (lf 139101174472885) (lf 6913024071) (lf 3539325)) (node (lf 88859811084653856798556166) (lf 12175328511995280900106) (lf 16309313715) (lf 117658348077086))) (node (node (node (lf 918828891648401546) (lf 13087801408) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751733905) (lf 1761367) (lf 3440927)) (node (node (lf 100615582834823) (lf 128658296356966) (lf 100615582834823) (lf 100615582834823)) (lf 106115288719529) (lf 123709890978005) (lf 3211609)) (node (lf 1302559) (lf 12953526449) (lf 1925227) (lf 133050571571216)) (node (lf 11879653543) (lf 14027432139) (lf 139104664330421) (lf 12885426211))) (node (node (node (lf 3422724115) (lf 1876163) (lf 3422724115) (lf 3422724115)) (lf 133603213598867) (lf 66526963769431) (lf 3326251)) (node (lf 10330573028832560988168) (lf 103916399648939) (lf 8265136760400524181660) (lf 3162467)) (node (lf 15100780697) (lf 1876169) (lf 68726792233005) (lf 128653061865496)) (node (lf 129205167055019) (lf 53331750395921) (lf 66528306077785) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x92612482531015 0x9243a482470e9d 0x23f61da83868493 0x23fe1fc83b107e9) (w 0x240647085911035 0x24042c78597103d 0x196e3a0865a9203 0x24160b089038d4e)) (q (w 0x1a9a483c48d0ef9 0x12343c049098e82 0x582485c8f31182 0x102c1fa490d822e) (w 0x1ac631e86b0921f 0x241e47289071179 0x1aac488c72d0e55 0x181c31e87309227))) (q (q (w 0x126c1c349158cc6 0x245e39686f48937 0x2466287872b8e56 0x1544301491b8c0e) (w 0x22bc08b8852923b 0x248632d86f0923f 0x1a6a491c7410de1 0x2496378869b8e82)) (q (w 0x10143ac492785f6 0x10143a3492991c2 0x1bbc33647478f96 0x24ae1bc81a50d7a) (w 0xfe2496c3c70975 0xe641fc492f8712 0xfdc1ef88fc9263 0x24ce1ef83f691fb)))) (q (q (q (w 0x102e205840f070d 0x8f2331c63d0cc5 0xfec1fb493583fe 0x22cc26687a8926f) (w 0xd642d2850e9273 0x24f6067890c9277 0xfda49fc3150f51 0x143a4a0c4610712)) (q (w 0x164c4704943880a 0xfe24a3c58d128b 0xf241fc48fd91fa 0x13340b3879a9293) (w 0x11fc24688950eea 0x5a4a5c50f0a1a 0xfda4a6c19f04fe 0x1ccc341494f8822))) (q (q (w 0x254616382b08d07 0x18721a9c31706a5 0x1a9a4a9c21b043a 0xd5417b89558d36) (w 0xf1c3d34957862e 0x1c9435c49598f3a 0x1bca4adc3790dda 0xc224aec7390e76)) (q (w 0x1fa400b495f8676 0x18fc39b496190ee 0x259637d86f892c7 0x25a628689678d5e) (w 0x143231bc6370d1d 0x1cec354468f9242 0x25b61ab896b8e72 0x1bc4371c7410dc5))))) (q (q (q (q (w 0x25c631d86a092df 0x197434ec73b0d39 0x25c64b886e892e7 0x1fb643d87ed002d) (w 0x231a43dc6e30e6d 0x25a41ab497589de 0x2014449801692ef 0x217c3f080169127)) (q (w 0x1fbc43e80168fc3 0x21243ee80168fdf 0x191c386866a8fbb 0xe1a43ec0a7034a) (w 0xe1a4bcc4e1081a 0x126a4bdc4f509e2 0x259c1ab44938926 0x50c00681408937))) (q (q (w 0x50e20483868283 0x25f600880150279 0x25fe1b783710975 0x181a4c0c7410d15) (w 0x1ac41ab49839226 0x261e4c086a6930b 0x18ec3484989856a 0x263633082b51317)) (q (w 0x263e29885330c35 0x197c4c8c72d0db1 0x1b524cac4651327 0x266639389978e82) (w 0x5a4cdc6370cbd 0x8e23ecc82d0fb2 0xb1c45241f783ee 0xe1a4cec861105e)))) (q (q (q (w 0x11fc420499f89d6 0x1bc24d0c833105e 0x1cec39c49a3932e 0x18ee31d86608e73) (w 0x2312330c9090da9 0x1b564198865058e 0x69434a87350ccd 0x9cc31786848d2b)) (q (w 0x1fa40db462f8cd6 0x1ad41bc466b9136 0x14c4299861c8d0b 0x237440281b68fd3) (w 0x24262c888f4900b 0x18d60d286350cdd 0xc1a337c0970979 0x269619683610432))) (q (q (w 0xc1a4d3c3310611 0x7fc11b49a980a2 0x26b609981649357 0x1a324d7c1ff0ae9) (w 0x14742b949b18d3a 0x26d60e4823a9367 0x1b5c4dbc73b0dc9 0xfda4ddc4ad1373)) (q (w 0x107425649bd8722 0x27061b6839c937f 0x270e441858f1115 0x27163e5858d0f91) (w 0x1544e3c1c90479 0xe761fb83f5073a 0x238c4e4c41d115d 0xc5c18a87ae9397)))))) (q (q (q (q (q (w 0x214c18a87a4939b 0x1eac18a8858939f 0x1e3c194882493a3 0x1f54407801693a7) (w 0x27560fe82388fab 0x275e2c9858f11d1 0x27660e082590475 0x214c3e381050f49)) (q (w 0xcac13a830693b7 0x18e631c870e93bb 0x1c3e4748595103d 0x1c3c2c8858d1039) (w 0x204423f88228e1f 0x20542ca88be93bf 0x231c26988a893c3 0x88c2ba49e38f3e))) (q (q (w 0xfa42c549e58436 0xe0420949e78a62 0xe6c1fb49e986fa 0x6ac0d882f093d7) (w 0x27be122835893db 0x1c5a4f8c23f0475 0x1d0438947178e5a 0xd524f9c6a70e83)) (q (w 0x27de30a89f592d6 0x1a324fcc96b0c29 0x27f638a89fb8e76 0x1c4a4ffc265060d) (w 0x17c4478496392c6 0x17c44714a019142 0x17bc4514a038bea 0xc22501ca03113a)))) (q (q (q (w 0x1ca2502c29d0546 0xeec4974a078e72 0x282e4aa82f89413 0x1994506c7330c49) (w 0x181a507c1a50006 0x123430345c98b92 0x284e2e387ce9423 0x1c9a38ac73b0e29)) (q (w 0x17a44524a158e82 0x280c453889d0b8e 0x18fc38985ae942f 0x23942fa88a48e27) (w 0x17a42f5889c9433 0x284c3e84a199432 0x179c2f588a29427 0x23dc2f888a49437))) (q (q (w 0x17cc4514a1d9436 0x17c441f4a1f905e 0xa50fca1f0bf2 0x2702312c6270c4a) (w 0x1a2c15946278762 0xc41fb463f8c7e 0x4c433781649443 0x288e2e385b08cdf)) (q (w 0x289617b89b1056d 0x189e1fc862707e9 0x8f411d82190411 0x66c0ce823c944f) (w 0x1e12513ca271453 0xbea515c2c5058e 0xb1c4054a2d92aa 0x4dc25e4a2f900e))))) (q (q (q (q (w 0x18f631e86a29463 0x2842351c5c70c29 0x38c0b24a118596 0x28d61e389309467) (w 0xfe251bc0e102c9 0x14b429045458a8a 0x1a6c39b4a398342 0x14402985789477)) (q (w 0xb2c0b88778947b 0x28fe46282ad0daa 0xd62520c3c707f1 0x7bc11e4a43858e) (w 0x116427f4a458372 0x7fc11c4a478c42 0x291e523861c9493 0x292e2e2830f0c3d))) (q (q (w 0x1ee2526c09702c9 0x17ac4174a4f858e 0x9b42d94a518bda 0x17cc2fb852094a7) (w 0xfd41c8841294ab 0x139c4cf4a5787f2 0x178a52cc4bb133f 0x261c1594a5b88aa)) (q (w 0x11d252fc35514bb 0x11d600a849301ae 0x124e3e180670ea9 0x267a530c1390979) (w 0xfe425d836d0722 0x1884153861a94c7 0x874110823894cb 0x29a610f823894cf)))) (q (q (q (w 0x299c3108a6b8436 0x29be0ef823894db 0x8f40ef802f0399 0x14411e4a718472) (w 0xbe253aca2714e7 0x5c43ba4a7784da 0x29e6156899d0596 0x188253dc44f086d)) (q (w 0xdc42614a7d88b2 0x1ccc3674a7f86de 0x181a540c6b50d9f 0x1ccc3634a838b8a) (w 0x25e626f89788d8f 0x187a542c54f0a99 0x9143ae4a878662 0x89c1238245903e))) (q (q (w 0x9161248244848f 0xfda544c2cb10e1 0xbc0b24a8b8726 0x2a3e1cb83f8951b) (w 0x1e52548c4e1070d 0x4c40b24a938642 0x2a5e0d88262952b 0x2a662488495070d)) (q (w 0xe1a54dc21f0695 0x27ec37244a18942 0x2a7626f8a9093f7 0x8f254fc4870c0d) (w 0xecc1fb4aa18402 0x50e20681429547 0x1da63b98769002d 0xde40018a0d0d69))))))) (q (q (q (q (q (q (w 0x1dce196830a8d6b 0x1e6a506c4550c35 0x147a552c895021a 0x126c285451f8a5a) (w 0x2a9e1e383f08937 0x1d2a554c4e30c3d 0x2092555c80700ce 0x18bc0d24aad8c3e)) (q (w 0x2abe490850a8c5f 0x2ac626183e10979 0x28e2559c0c102c1 0x1cec32e4ab58a92) (w 0xe416b80fe956f 0x17c42fa85208073 0x12b44fd82b285af 0xbea290c41d04da))) (q (q (w 0x41455989fb92e6 0x2aee111861a9573 0x178a55ec32906a9 0xd522dec2a10b7a) (w 0x4dc18449839306 0x2b064d1850e957f 0x2adc3724ac388ca 0x45c257890d0dcb)) (q (w 0x107c20b86b4956f 0x128c24f8386882f 0x128624e84a0958b 0x2b1e15082a7060d) (w 0x582564c9210a1d 0x24643044acb820a 0x12ba48cc551091a 0x29bc11e4acd8996)))) (q (q (q (w 0x12b44b7850a94df 0x18cc35286c8959f 0x15c2568c003077e 0x2b561e18ad38b06) (w 0x1b6a56bc3cb0af1 0x266c159498b9316 0x142a56cc1611337 0x58236cc6d9122e)) (q (w 0x26540b049179592 0x1e3a564c0cf132b 0x132c26688250676 0x2ab626284cb155a) (w 0xde2059c0b30201 0x248c34546bf8d7e 0x248e4b586168d17 0x1a4a36dc6fb0db5))) (q (q (w 0xfec1f846938d66 0xc8417c4adb8712 0x1bec39e861695bb 0x25bc28646f98df2) (w 0x2b86067816095bf 0x2b8e1f583e90a29 0x174435e86ef0e41 0x26442314ae586f2)) (q (w 0xde2574c6f515cf 0xf2c1fa46b98d72 0xb2c0c5876a95d7 0x2402576c807145e) (w 0xf0c1fa4aef8bde 0x2bce1c3814315e3 0x2bd61e284e10975 0x12ba57bc38907e5))))) (q (q (q (q (w 0x1af41bc4af9822e 0x2bee39586028d7b 0x202a540ca8106f1 0x1bec3744afd86ae) (w 0x2bfe09d84c28dd3 0xaca492c92505f9 0x244c1aa4b01819e 0xd82582c6091607)) (q (w 0x137c4964b07861e 0x2c2e19783089613 0x1852586c97b0c35 0xdcc51c4b0f9476) (w 0x2ad61b68ab49473 0xa1228fc1a10a3d 0xdc421a4285833e 0x178e29985e2886b))) (q (q (w 0x148a2f2c5330bc9 0x67c14145238342 0x8160ce82048507 0x81a104c19d0411) (w 0xdc421b4207833a 0x10e61b88438886f 0xa1a0e6c19b0399 0x14cc2f04287833e)) (q (w 0xa060cf82808bc3 0x16221e7c36f079d 0x14bc2ad45898a62 0x14be297855c8ab7) (w 0x161a2aec5310b15 0xd3c12245878a62 0x162e1b88a7a848b 0x295252dc53314b5)))) (q (q (q (w 0x14cc2de4a558342 0xb5e0d082d68b7b 0x15620f9c19503e5 0x14ac2e845598a4e) (w 0xefe1b383be8ba3 0x9ca2e9c52b0ba5 0x65c1384273832e 0x1606294858084e3)) (q (w 0x1082212c3690849 0xda4211442186d2 0x6fe0c981be8847 0x146a1c7c365071d) (w 0x29e4452451b8332 0x28a65148a7094f3 0xe72538c36715a1 0xda420b439d8022))) (q (q (w 0x18c63188002882f 0xa319c6330005 0x18ac00146298c52 0xe31680028c57) (w 0x692316c6650349 0x19a40d246658cce 0x69633681a48ccf 0xde20eec67903b9)) (q (w 0x1aec1bc46698d6e 0xf7636583dc86f3 0x19522ccc70b0b31 0x1cb432646558e76) (w 0x77639681dc8c9b 0x193a1eec71107b9 0x1bec32b464f8df6 0x190e35986428caf)))))) (q (q (q (q (q (w 0x1962328c6b30ca1 0x1ccc37f46598d66 0x19e639986c08cdb 0x18a2338c7330ce1) (w 0x1cd433246298e6a 0x19a639a86688ccb 0x199a315c7250c55 0x1c9435c46678e4a)) (q (w 0xe38680028d67 0x19221bcc70d06f1 0x1bbc36946498dde 0x1ae637786e08d6f) (w 0x1af2318c6ef0c61 0x1a9433b46bb8dde 0x19fe352867e8cef 0x1a62344c6a50d11))) (q (q (w 0x1a9431946998d4a 0x66e0cd80168c67 0x5a0d4c1a9002d 0x67400b41a18342) (w 0x67e0cf8016833b 0x5a0d3c1a7002d 0x1ec400b46a58fc6 0x1b063f980168d7b)) (q (w 0x5a365c7ff002d 0x1e3400b46d38ff6 0x1bbe40180168dc3 0x6da00bc7f7002d) (w 0x3c0db40098012 0x4e00981b6801f 0x146a0dbc7e5036d 0x147a28dc52506d6)))) (q (q (q (w 0x14b4291451f86e6 0x1bee1b98a548a47 0xb5a2dec44f0b79 0xdcc0d042d786e6) (w 0xd8e1b186a48343 0x16220dbc87f036d 0x1ef435e46a587d2 0x1b0644186c08d7b)) (q (w 0x1b4a365c88f0d95 0x1e6437046d39116 0x1bbe44886ee8dc3 0xe7200bc887002d) (w 0x164c40e439d800a 0x1c2e34e82f88dff 0x67a386c10d15b9 0xd52388c00f0012))) (q (q (w 0xb5455e4725862a 0x1cce02882068e5b 0xc34184821b040d 0x1cee31886868e6b) (w 0x1e36303899908c5 0x1ec64038aed019e 0x19723dec3c107e9 0x41c570470b8e16)) (q (w 0x1f9619386348fc7 0x43430b887b095d 0xd523f9c32109a6 0xfd23fbc31705aa) (w 0x18cc38147fb87c2 0x200e11f83568fff 0x20761ac89130c11 0x3c00980090fa9))))) (q (q (q (q (w 0x221e00381449107 0x1e3c489c1071565 0x29560c581850ed6 0x29ee32f848715cd) (w 0x2c1a568c3310c41 0x21ec2564add857a 0x12b44dc846295cf 0x2c1e20e84870182)) (q (w 0x1ec2588c59b0c09 0x62c3d9876b090e 0x27e455e47b182f2 0x10743d8880b13a6) (w 0x17d42fb881115da 0x204c279878f098a 0x13c441285c709be 0xe1c57788211046))) (q (q (w 0x13ce480880f1032 0x24023c6c0c30f19 0x13ce27987b18bd2 0x2acc4fcc6e50959) (w 0x62c3d9876b020e 0x2b9c30a4abd82f2 0x12b2573c321021a 0x18543868b138b56)) (q (w 0x2c5e4818354962b 0x304231866106b1 0x1dac3d9848705aa 0x5fc0b682491016) (w 0x29c2330c183030a 0x15ec2b84b1980c6 0x113c30f4b1b8a2e 0x2c7e1368ad8963b)))) (q (q (q (w 0x134c194896d0c29 0xcec30f496d8b8e 0x2c8e10e855c9643 0x1daa592c5710af2) (w 0x1cfc0c486b10e5a 0xca44b686150492 0x1cb62e3880b09a6 0x29544b6c0c114f5)) (q (w 0x1dac0bc87b3083a 0x17d44804a558316 0x2954593c81114f7 0x2ca6061846294ab) (w 0x1ecc0b9876b090e 0x1a9c32d89970fc6 0x17dc4038aed06b2 0x1e3c20882491202))) (q (q (w 0x2954405841d0cc2 0x2c9c5778821103e 0x2bb641184f30a2a 0x201a3c6c2cb0f19) (w 0x1e344808b2b8bee 0x24040618b2a965b 0xd54353899708c6 0x209416a861f061e)) (q (w 0x1e3c52a872d1016 0x20443b5841d0cc2 0x11dc248849f08aa 0x20641c3881f15da) (w 0x208441184f3101e 0x304231472d95de 0xd54525860694ab 0x1b744cb86b10e4e)))))))) (q (q (q (q (q (q (q (w 0x160435d870695db 0x1ffe3ff851a8e0f 0x1c3a595c53f0b59 0x2c6c3094b2f925a) (w 0x1aa43a087390b5a 0x1c3c1ab83c70d4e 0x1ffa58dc5c70652 0x16b406680c700c6)) (q (w 0x169c08185ff02c2 0x1d0431c84bf0b1e 0x1ab42af83c70cb6 0x15ec1ab85890d4e) (w 0x2aa430d830f0446 0x10542278b1b104a 0x1d243d9878f165e 0x5cc0bf880b0492))) (q (q (w 0x121c3b5818b0312 0x20641c387d3101a 0x2bbc41084f3101e 0x11822d3c3fb103e) (w 0xf1c4cb85ff925e 0x88c1ab85890d4e 0x2094554861b061e 0x62c40582491636)) (q (w 0x1054330878f0822 0x1c3a31cc81f165e 0x40c25f86ad878e 0x118c36e86631566) (w 0xe24520492f8182 0x88c23085891663 0x2094554861b15da 0x202c12482d51636)))) (q (q (q (w 0x1dac49787b302f2 0x113c330878f0c72 0x169c2088b2f082a 0xe1c28a8a7b1022) (w 0x2084279880f1032 0xfd22d3c81f15de 0x169c41146398972 0x181a2d3c72d1026)) (q (w 0x2cba330c2b30b56 0x1cb440985a70896 0x13cc4078819070e 0x169e2698ae689e7) (w 0x2c92279c7b109e5 0x43458a472d878e 0x134c256492f89a6 0xa9c2f14ae7820e))) (q (q (w 0x220a58ac61b0c42 0x2a0421148839032 0x13ec27e83869503 0x28362298a0c89fb) (w 0x174258dc51b0b5d 0x2c963018609052a 0x5ac3b580c10f65 0x22c2104b2f82fa)) (q (w 0x1f52210c5af0b5a 0x12ec25f84310256 0x2cd64ae850a9667 0x259c2854b378c2a) (w 0xf3425f4b3986aa 0xa842f14b3b8276 0x2cfe25b8308967b 0x142a5a0c3310615))))) (q (q (q (q (w 0xc5424d4ae995d2 0x2d1614f82829687 0x2d261868b478616 0x10da347c68f02c1) (w 0x2bd45a5c4bf0136 0x2d361c084e1078a 0x13b627684e9070d 0x15c42bc83eb1645)) (q (w 0x199c33d81f29647 0x1be637c850c969f 0x12ea5a8c1690f1d 0x27943104b4b9696) (w 0xc5c1aa4b538b0a 0x2d5e18b835696ab 0x1882569c3c515a5 0x6fa5acc5850672))) (q (q (w 0x2641414b5b8ce6 0x2b0a5aec3070616 0xa9c2f24b5f8182 0x16141a48620854f) (w 0xdf41c084f296c3 0x2d9618b849a96c7 0x12aa4b7c96f095d 0x2fc0b04b678dc6)) (q (w 0xfac1f184ba96d3 0x2db61f3838696d7 0x24ba5b7c3bb15ed 0x2d443d9492f8642) (w 0x25025a8c117021a 0x12aa4a0c6e71322 0x265c371846116de 0x2c8c1c08b4a96df)))) (q (q (q (w 0xf1c1fa4b718e5a 0x112e225892c96e7 0xe3a5bac3c11695 0x18cc53886c506ea) (w 0x12b4014804b0106 0xdd623184610956 0x1a02495c1d11255 0xefa12ac2550cca)) (q (w 0x15c2340c6850d8e 0xa3c2e94b779472 0x18725bcc5ad0b66 0x146c5bc4b7b8b0a) (w 0xde435d871f0e02 0x2de61c983f88e3f 0x24b24a0c9410955 0x2ca25bec459089e))) (q (q (w 0xe045ba4b298902 0x2dc61e38b7096ff 0x118c2308029071d 0x180c2cd86109703) (w 0x160c58a4b838b8e 0x10741ba4b85870e 0x112e229844a86eb 0x2e0a5c3c39307e1)) (q (w 0x1bcc37a87391222 0x10542ff4b838a12 0x203c4cf85ff925a 0x2de65bc83c71032) (w 0x2e2630485a306b1 0xf1c4968639097d 0x17fe1e385fe8c73 0xfd420e83bb1281)))))) (q (q (q (q (q (w 0x2e2e056809e9283 0x13fa395c72b0a15 0x94431a4b8d86fa 0x2e3e1ac824d849a) (w 0x16843088a070c05 0x281e2e38b830b3a 0xdd440983c716f1 0x203437889970dc6)) (q (w 0x16ac15947d38fa6 0x20443e9882096f3 0x20543d88a7b13be 0x240440f858f0abe) (w 0x207c50388250a16 0x29ec4ef88211046 0x1f4e38788150f62 0xfdc1ca8aeb0fa9))) (q (q (w 0xf0c487440f881e 0x203c2078387121f 0xe04253440f9032 0x2bbc3e944a786f6) (w 0x16e44a982068fa7 0xdd2575c3090616 0x142c37889970dc6 0x2e0e2ce861686eb)) (q (w 0x2a0a5c8c6bb0e41 0x11fc2874a83857a 0x2e561c489369727 0x2cca5cbc4650a1e) (w 0x1e3c26283c71262 0x1f4c265881309b2 0x2cce412870f102a 0x1f545ccc39b07f1)))) (q (q (q (w 0x12fc51c809b0256 0x1c3c49683c716e2 0x132c40984c51666 0x20543e984d90f1e) (w 0x265c2ff4b9b904a 0xfec40a850f0de2 0x17fe3e984c50c72 0x18e618b826d14bd)) (q (w 0x2e6a52fc9370a1d 0x17fc37f4b9b8bde 0x2ccc4088b9b1036 0x205441284cb1026) (w 0x1ec44ef4b9b8fa6 0x20545998b9b173b 0x297e3788a5e9667 0xd5c2588b510491))) (q (q (w 0x1bf437886b10dc6 0x2d443a44b9b9016 0xb3c163808704e2 0x24ec25885b31286) (w 0x1ac44db87150dea 0x2e0436e86d71322 0x1a2433686790a36 0x203440b86bf0d0a)) (q (w 0x10042874689883a 0x20244058b9b0d12 0x187c556830f068a 0x1e3c26384c9098a) (w 0x107440a87d3099a 0x143a3a4cb330abe 0x2026200855515f6 0x2024344817d1015))))) (q (q (q (q (w 0x1d242e28b2d0ed6 0xfc41dd85e91046 0x13343c784c70992 0x2c9c20e88150fa6) (w 0x14d42af88131042 0x19e45c04689903e 0x17dc51746798d0a 0x118c266878f165e)) (q (w 0x265c33c85550c12 0x1f4c26484c70a6a 0x208c40f8817101a 0x2c9c20e86f10bd2) (w 0x1bd448888211026 0x205434483fb0a1e 0xc3c1a28afc8cf3 0x1c7c30185c50c3e))) (q (q (w 0x143c20085a10b4a 0x1ac438a86f50e4e 0x1b7436b8991132e 0x205c33c838908c2) (w 0x132430684c5101a 0x1f4c266878f098e 0x2084593841d102a 0x14d4599855f1026)) (q (w 0x1b6c38c4679903e 0x1c3c33c89008d13 0x2054593845f173a 0x17fc2f489de8cf3) (w 0x17d44088679102a 0x103c52b45ff8e1e 0xc0430f8b7d0b16 0x15e451e809b040a)))) (q (q (q (w 0xf1c5698b53097e 0x2ccc33c84c5125a 0x8163e985ff1472 0x1bfa207c3e9070d) (w 0x2bbc2ff881b040a 0x17fe1c08588840b 0x118a33cc39507ed 0x107423046ff883a)) (q (w 0x1d262e389828e3f 0x13cc3b5c3c30e1d 0x50c1fa83f70766 0x203c40c820516c6) (w 0x8145b181430a2a 0x119a3e9c80f1032 0x2402404c4ab1372 0x2d8c0a183f70726))) (q (q (w 0x13cc40bc80f1032 0x8143e984f7040a 0x1dae3b583f489ef 0x1f4e5b181431545) (w 0x1282280c7fb0a01 0x18542e388230ed6 0x2dbc405873713a6 0x29ec408841d157a)) (q (w 0x8145b1814308ee 0x204c269880f1032 0x1fee27b878f104a 0x1452405c97105f5) (w 0x2d8c0a187fb0a02 0x13dc102880f1032 0x50c3de8a9889ef 0x203c40c820516c6))))))) (q (q (q (q (q (q (w 0x1ab635683f08a03 0x1c3a3fdc4f30766 0x1fec2d48205169a 0x20641028b630286) (w 0x140627b8501101e 0x20645b181431379 0x81427084f3101e 0x28e45b8870e8ff7)) (q (w 0x50c28a87fb0b52 0x814407881916c6 0x1ab23fdc4f70a02 0x138427987fb0726) (w 0x2d8c0a185010a2a 0x81427b880f1032 0x13cc577882089e7 0x125c2708b4a89e7))) (q (q (w 0x50c3b544f78942 0x814407881916c6 0x81440788190942 0x1ab64bd8b848a03) (w 0x203c40c87d30409 0x203c40c8b630d5a 0x1c3c280820509e6 0x25ec40b82048a03)) (q (w 0x2d8c0a185010a2a 0x13cc102880f1032 0x176430f420595de 0x1406061852089e7) (w 0x2cda290c2210c39 0xf9402f476b89b2 0x1f4e08684ac87cb 0x5922bbc5bb0aed)))) (q (q (q (w 0x132c5b245bb81ce 0x203e10085748ff7 0x21f240bc1fd0615 0x3ec22282930102) (w 0x54425681d7042a 0x1b8c1aa835702a6 0x1bf437886b10cb2 0x4743ec40fb862a)) (q (w 0xca426c849a888b 0x206e16a88409033 0x2d5a40fc1ff0619 0x8e2411c4cb12d2) (w 0x1112412c2fb03de 0x248c5ab4445823e 0x248e101830c90fb 0x38c3b68481105d))) (q (q (w 0xb5459c493b81a6 0x44c3194969891a 0xc8c1aa49bd821e 0xa5430a49d3859e) (w 0x904121862c852b 0xc5c5168b5693bf 0x44408a8630945f 0xc44166835494af)) (q (w 0x90412181a4859b 0xc2c14f830c8483 0x2a8e2c988388487 0x163c41e4aad9076) (w 0x17d4577c839157b 0x4c00787d895f7 0x4b41854afd906e 0x20ec2c6883c964f))))) (q (q (q (q (w 0x20dc41688fc965b 0x2b3a597c3b306fa 0x2457e4b33899a 0x2cde08182fa95fb) (w 0x15b41a38a6f15f9 0x1e44506861f16c2 0x20dc26584cd1086 0x112c418845508a6)) (q (w 0x2d462658374969b 0x2d9a5a9c1ff0615 0x142441786f1083a 0xeec23b8b4d0bea) (w 0x17bc41f844b1062 0x163c41c83f707f6 0x23f42c8880707f2 0x23f64168837107a))) (q (q (w 0xfdc47e85131065 0x23f62c8883c8a27 0x29c42584807900e 0x144c5964b4d883a) (w 0x2d8e06981648a27 0x15e428985490479 0x163441c883b0402 0x8f25b2c83d0b1e)) (q (w 0x73411e4b678a96 0x2e161008b6f94de 0x144a5cdc29f0c3d 0x164c41c805516ce) (w 0x201c5b283cb1076 0x1426265850896cb 0x21043b687f71051 0x1fde24e849f030a)))) (q (q (q (w 0x1ed420181690e95 0x45c08c83d10d02 0x132c28484ad0956 0x20ac21d87f71066) (w 0x1bc4358841d106a 0x18f44978791132e 0x1b5c4db87390dba 0x144c1c484770e3e)) (q (w 0x1c7c20e89ba8fef 0x50c2f484a69377 0xe04577839715e2 0x129e2898837105a) (w 0xfec25583bb07e9 0x20a2284c5090996 0x171c30382d5030a 0x128456288410eda))) (q (q (w 0x26dc20e85091066 0x265c39386f10dae 0x11dc22588310e3e 0x283442185130712) (w 0x20dc59784a7070e 0x210c5738791105a 0x1b5c4db841d141a 0xe1c22588310e3e)) (q (w 0x20b441b8b2f094e 0x144c1c4883f08ee 0x2bc62b6823c8a13 0x133c066804714e1) (w 0x26ec258816100f6 0x5741cd81030fb2 0x163c11282231072 0x2b9c3c8883d0aba)))))) (q (q (q (q (q (w 0x157c5b287d70c1a 0x198c20e845708a6 0x1c7c36b89b70dba 0x129c1c3844b1062) (w 0x11dc4168837165e 0x14242898389107e 0x3344864225905e 0xbec1e9804d14e2)) (q (w 0x209c08b89bb0962 0x198c20e87d70676 0x1b5c4db86dd0c7a 0x115e18788430e3e) (w 0x20cc5628ab30ed9 0x1e4408389bb099a 0xe6c3ec807b08ae 0x187c41e858f1072))) (q (q (w 0x1b7433182251086 0xe2423b882f0e3e 0x114c2af8b650a26 0xe1c225883108aa) (w 0x20b441b8b2f094e 0x896289846b107e 0x20ca22bc46b0a25 0x4343c8816d1296)) (q (w 0xc3c1fa82fb07f6 0x210c506861f15e2 0x7bc0ff88270fee 0x17a4420854b047a) (w 0x18f422a84530abe 0x1c7c4cb86f10dba 0x8943da8457105e 0x129c1c3844b1062)))) (q (q (q (w 0x11dc4168837165e 0x2bbc2898389107e 0xcc11e4225900e 0x8942f78aee88ab) (w 0x115e2d48ab4844b 0x2a42235c5630c25 0x26c25d445388a6 0x188442144a7897e)) (q (w 0x8961128b2c8a13 0x11821efc3df079d 0xc1a289c4b11372 0x4bc3ec47f784f2) (w 0x14c0b24a0d8266 0x2bc65c88b249523 0xc2257ec83715f9 0x2944420427f84fe))) (q (q (w 0x732592c48d0902 0x11cc0784b2f8a96 0x71411b4b658062 0xc2c04c83069723) (w 0x2e7e1c98386973b 0x2e862db844f0bc5 0x12f25d1c1b90479 0x9b42d74ba5933e)) (q (w 0x2ea61508282974f 0x2a5250aca150b59 0x28b41ab4bab81c6 0x26264c48358975b) (w 0x2db25d7c095033d 0x2db626184bf089a 0xf7e1fc83df07ed 0x289a5d8c1fd1691))))) (q (q (q (q (w 0x66c11e4bb3838e 0xdbc1fc4bb5833a 0xb144c44bb786da 0x2ee618a83569313) (w 0x2db25ddc4ef0f35 0xec61fc83f50762 0x13fa5dec3c70af1 0x2efe30f861d07d6)) (q (w 0x15d25e0c26d0b61 0x104a5e1c3bb0af6 0x9b41584bc587ce 0xdac2928a0e978f) (w 0xa9e30c82a69793 0x180a30cc2230ab9 0x10144784a15942a 0x2f360988a4c9797))) (q (q (w 0x2bfc21b844d097d 0x1400680f095ff 0x2f462268436979f 0x2e925e9c43312c1) (w 0x29fc1be84e7163a 0x16402d8a0e963b 0x424051815080b3 0x28e28c85ae80b7)) (q (w 0x4262b983e30af1 0x1e7a28cc0cf08c5 0x163c4654ba58652 0xe1c5ebc8d317ab) (w 0x1f2c08287a897b3 0x13642854bdb90ae 0x2f7e2c8886c97bb 0x4242b986190615)))) (q (q (q (w 0x1d7c12e886e8c33 0x3c00486ca97c3 0x95c0044be391ae 0x243ee4be584b2) (w 0x8da3eec851001e 0x3c004819d0336 0x10745674be7836e 0x1f7600987dc97d3)) (q (w 0x142626284d30a11 0x2f9a5f5c1330615 0x3c35e4be78026 0x1f1400987c50012) (w 0x187422c85e28d7b 0x4c3f047c58c42 0x2fb64338009001e 0x34c5f7c12f02c9))) (q (q (w 0x10742e385a697e3 0x1cae39586068b4f 0x130a5f9ca6b0615 0xa8c1834bf5813a) (w 0x7940f0823697ef 0x2fee19c8b5c97f3 0x178a5fec44d0869 0x7e45134a7d94fa)) (q (w 0x16142b94bff847a 0x7d45f94c0183f2 0x300e0f0823a97e7 0xa745fb4c0583ca) (w 0x178653e85e0853b 0x29f626584cd0f5d 0x213c099812f0fdd 0x301e262851497ef))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a48cc4051231 0x1e42604c84f099a 0x4bc5194c0b899a 0x16ec5d5819c981b) (w 0x2eae0fe813714fe 0xc22607c0e902c9 0x22e2608ca050506 0x304e53e879d09b2)) (q (w 0x1c1236cc6d90dfd 0xfac2c447058ce2 0x187c30e81ff182b 0x30660e1823a982f) (w 0x15e260dc1cb0479 0xbc49a4c1d83fe 0x278e60989e2983f 0x304e30e8c150c3d))) (q (q (w 0x170c2f884b517f9 0x30560e5823a97fb 0x13fa610c02f0475 0x13f41f3897b133e) (w 0x29a418343e788b2 0xf3409584be94d3 0x2c9e19d8b269847 0x1882612c33106c1)) (q (w 0x30921f3c61d07ce 0x177430d4c2785d6 0x30ae09684bc9853 0x1f2a616c30f02b9) (w 0x1ece3d98c2f8b22 0xfd23c6c4870f19 0x10744044c318822 0x30ce12b82389013)))) (q (q (q (w 0x30d642d84870edd 0x30de42084870ed9 0x1de261cc3b70a5d 0x231261dc47f090e) (w 0x30f661d87850902 0x30fe44b848d0ee9 0x310609881350335 0x30f661e8c3f1149)) (q (w 0x1dfa4b1c9630c25 0x230a621c8bf0902 0xd82622c7830902 0x8e2623c2570686) (w 0xfb402f4c4983f2 0xfb62f787cc80bf 0x107437f86890b65 0x7a40f1823a9897))) (q (q (w 0xdec1e788fe83c7 0x313e5db819a989b 0xc2418581fd175d 0x1b2633f86c898a3) (w 0x28413285c50555 0x1ce40a882f90c2a 0x314e19086550d3a 0x114a4bbc31512ed)) (q (w 0x3643ec4453892a 0xdcc2914c5581a6 0x1bee29686fa8a47 0x1a9216bc52d05ad) (w 0x116415346a58442 0x13e02783e4854f 0x30fa1f2c033165d 0x36c62a4b2f9876))))) (q (q (q (q (w 0x24ee070893a81b7 0x2f22388c0130e21 0xda454041998332 0x2d7e2408b5e9503) (w 0x2db2340c3670d01 0xe1458e4b6d94fe 0x127624e84f6963b 0x3be077800701e5)) (q (w 0x2ec2079c1b70e21 0x43407d44f7801a 0x1c4610e858881f7 0x1b6315864100d9) (w 0x19062a385bf1471 0xf3a59ec5b91679 0x1f725d8c053096e 0x1c09e47dd90a2))) (q (q (w 0xf1c6184bc9800a 0x30fe19489f69877 0x12f262ac4e3094d 0x4345f44c57898a) (w 0x144434be9899a 0x31661e383b0910f 0x82262dc9ed06c1 0x31762b68055043a)) (q (w 0x8ea62fc2090471 0x31344e04c618372 0x1543134c4d87be 0xe241dd851298c7) (w 0xe2c20b4c6587ea 0x3840728bb48717 0x319e19086a2882f 0x1572634c3c711fd)))) (q (q (q (w 0x2ed2084c5730212 0x2f942aec00f0026 0x31ae12b8259036e 0x31b60e380e50575) (w 0x2400780130ddd 0xf2c3134c6f91b6 0x225a639c00518e3 0x230c63ac8a90dfe)) (q (w 0x31e60bc88c298ef 0x31ee45185c7114d 0x185263ec093027d 0xc2243dcae710f6) (w 0x1ccc1844c7f8126 0x320620e85ac8e67 0x2372583c4d3160d 0x237646d88d70b8e))) (q (q (w 0x1bbc44985c717c5 0x2374004800f0026 0x3c00981a09127 0x3ca46ec52d0012) (w 0x4c0cd427584ea 0x23d42e388f09907 0x1eac26988b4990b 0x114422782aa990f)) (q (w 0x3226320823c88a3 0x322e41f85c71081 0xbae175825906c1 0x2e741858053027d) (w 0x323e2a88604991b 0x2fd609c8bf50611 0xfce4f3854907e5 0x1432037c06f02a5)))))) (q (q (q (q (q (w 0x2ad41fc4549880a 0x9f613e83069923 0x1bfa649c1c70475 0x17fc2f14c95890e) (w 0x246a2ffcc130f8a 0xa942ff4c97880a 0x2a161c48a849933 0x16c264dc4b71919)) (q (w 0x9ec18346898d12 0x4241108572993b 0x32860e0823a993f 0x1a8a651c9971929) (w 0x2e424aec50b12ba 0x163c3e34ca584b2 0x32960ff8ca4994f 0x1da2654c26d0565))) (q (q (w 0x243bd800f0026 0x2aec30f47698ef6 0x3c00480169577 0x672655c8cf0026) (w 0x5a656c0130012 0x237a3eac7d50b2a 0x814657c5970b2a 0x45c082879c9963)) (q (w 0x32d62c988529967 0x1b0265bc331060d 0xcc430e4cb98b2e 0x6e40f782369977) (w 0x33c05f8774997b 0x4c00487ee997f 0x45c5b447ef801e 0x317e0028c5e9983)))) (q (q (q (w 0x330e08681170f11 0x212a662c1070f25 0x331e3b787b70182 0x32fc3b680c1105d) (w 0x1fbe45d87ee9993 0x3c00980090d81 0x4c5f14ccb9196 0x1d8403387ce97c7)) (q (w 0x245648a8b68999b 0x2da2667c0cf0569 0x7fc5374cd1820a 0x33560e3893499a7) (w 0x262266bc0d902c9 0xb141aa4cd98186 0x337664f823899b7 0xbdc17c804903e5))) (q (q (w 0x22fc2c688c099bf 0x2f0620e8bc099c3 0x91e123824910d9 0x92619484d310f5) (w 0x2c7a405c80b095d 0x228243dc82f1992 0x2d865b0889f0b1a 0x812671c2390409)) (q (w 0x19c3df4ce594de 0x135435d4ce78ea2 0x33ae1fd8b7299d3 0x1afa191c3230fc9) (w 0x33a23f2c4d709aa 0x9dc1844ce989ae 0x337c0d181be99db 0x32a41368bc7004e))))) (q (q (q (q (w 0x18d20d1c69b1302 0x29a266fc2c90582 0x4944b04a6983fa 0x2444588861299df) (w 0x7bc17e4b118e72 0x228c63d8ba699e3 0x31ee2a8889c974f 0x18b4338c671037d)) (q (w 0x26ca67ac02719e7 0x72c4b049b383f2 0x33e60e58a2699ef 0x1892203c24f080d) (w 0x163c44e4cfb8226 0x33fe2c78a0299fb 0x2864680c58f1141 0x340444e4d03858e))) (q (q (w 0x34066808a029a0b 0x8fc11c4d078b52 0x19d433e81a29a13 0x592024c0490c62) (w 0xbe405c81a38206 0x9b44c0869b1952 0x20c01380488cfb 0x32a45e382f905ee)) (q (w 0xd5435389810d36 0x17a44ce404984da 0x1f9c43a80490107 0x14d44308317105e) (w 0x6fc38285589a17 0x2f1c0e883ad004e 0xd4c30286071952 0xd4e35487290d1a)))) (q (q (q (w 0x341c4518d0b1a09 0x159c5d34559844e 0xd4c34e871505ee 0x286450b826d058e) (w 0x164c44e85ef1406 0x89c41785590b1a 0xd4e43083170c1a 0xada2acc03307bd)) (q (w 0xd4c42547058372 0xd5433e86a686a7 0x15e2685c317174f 0x5f46644d0d8402) (w 0x71411d4d0f921a 0x102620487bc9a23 0x29c23dec63d1049 0x32c02383d10ac2))) (q (q (w 0x2b342868617018a 0x1ba44b28737121a 0xbe4350869b0c76 0x1a022b0c4cb022e) (w 0x15a41e8841b074e 0x12b4285850d009a 0x26dc37882fd159a 0x343c32e865b0d3a)) (q (w 0x132c2b083210f36 0x20bc13687e71132 0x62c66443a7822e 0xbe4350863b121a) (w 0x225c08b882f04da 0x1e6a2b0c84b074e 0x225c2b08321030a 0x15121d3c84b074e))))))) (q (q (q (q (q (q (w 0x227c44e8b71078e 0x1834450858d0b1e 0xe9e45183a7112a 0x13861c084e116e9) (w 0x28921d3c3a70f7d 0x8e411d81ef0372 0xd4c68383a68ac3 0x163c2f7889c874f)) (q (w 0x225c61e8c968ad3 0x1dd41658179144b 0x17a450c8a1702e2 0x163c44e860d105e) (w 0x9743a883a71142 0x15b462f4a1786a6 0x142c07c8bc696eb 0x1a8434f89650c6e))) (q (q (w 0x15840f781b905ee 0x136419082390476 0x5c444b879b0eea 0x228c136817902d6) (w 0xd4c417884b1a0e 0x336a07cca17074e 0x1dd466482c514ba 0x6e44a84353905e)) (q (w 0xfa61f48b72874f 0xbda2b0c0cb0c49 0xd243354a17997a 0x1a6c4124347868e) (w 0x209612988a08693 0x227c44e85851365 0x26ce450858d0b1e 0x22842c78d111139)))) (q (q (q (w 0x26cc64bc66b14bb 0x1ef63de86fc9367 0xd261aa83490d4d 0x26ca52eca5d068d) (w 0x34124d9c61f0bb2 0x13cc3354cbd838a 0x50c28a4347868e 0x344e26687d29a1f)) (q (w 0x1f4c1ea80a51501 0x26dc0a9815100b6 0x20c44e405b8caa 0x21d42c6858f0092) (w 0x228c41788610fce 0x174a024c2271142 0x187c45340838882 0x75467a45d3861e))) (q (q (w 0x18144a88ca90a76 0x1f9c44c88a5133a 0xc4c41788a304da 0x2862540c8610622) (w 0xbf22a0c5fd0a82 0x32c0cc8113008a 0x2f1c15b82c3018a 0x17142d78a810a82)) (q (w 0x1a6c3a089110ba6 0x9b435386ab1302 0xc44189882f1146 0x163c50c419990c2) (w 0x66468183588a83 0x218411f8227105e 0x174e02487bf0333 0x22842c785e91139))))) (q (q (q (q (w 0x126024884a99eb 0x45c20a84bd1129 0x1d0417c85b10206 0x2c41554d038d36) (w 0x32f45e3866b057a 0x212c5b0823b0372 0x171467a8a808163 0x1aac4c089110162)) (q (w 0x3e445382270d4e 0xc3c425882f1146 0x1c9c28d87128163 0x168c12686050e06) (w 0x2264452899d06b2 0x163c2c688610fce 0x22842c7889d0bd2 0x212c41788a304da))) (q (q (w 0x229c058861f0b8a 0x124188830f01f2 0x146a058c84b10c2 0x33ca2d1c58d0b1e) (w 0x2544654802703a2 0x9e188831304da 0x3e442585d30161 0x200c43040b19a0e)) (q (w 0x7345ba83f883a3 0x32f411c85e907ca 0x186c4a983e58476 0x1c4e11c80f9114e) (w 0x19ac10d821d0c41 0x32f411c87130bba 0x267407c88a70476 0x1a6c35381d106aa)))) (q (q (q (w 0x20bc451826d05f2 0x21843cd8315020a 0x341c3df80b11096 0x74668385d28163) (w 0x260434d8a1712a1 0x22944ce83550d4e 0x994430882f1096 0x212c0e880490bce)) (q (w 0x17a024c0b101f2 0xa840ae862302f6 0x3404c80910362 0x187a02fc2870502) (w 0xc543cd805f0b72 0x212c0588049061e 0x12643080f9114e 0x20bc425826d1a01))) (q (q (w 0x2461a987be80bf 0x2443df8d070331 0x26cc45340b190c2 0x2c44308091061e) (w 0x212c07c805f0092 0x8e42b6858882bb 0x21ec08184c107c6 0x18ec486889516c2)) (q (w 0x105407c88a70d22 0x1a3438a85c50b62 0x212c4178cc91952 0x574451861f0c42) (w 0xc3c18a879b0162 0x1243ba82c50122 0x3e4453882f1096 0x12602f87bf10c2)))))) (q (q (q (q (q (w 0x24621e83d10d69 0x143406280cb008e 0x243457c84ad0a16 0x1a8431d86e912ca) (w 0xe7c44b811705f2 0x13bc27e84f9112a 0x1f9c44d889910ea 0x2c626287bf10ee)) (q (w 0x18920aec1051415 0x2b2c06280cb007a 0x18ec0a982150c5a 0xafc17c86a10cae) (w 0x21d41ab83550586 0x218441787e71132 0x1e6c0ae8105098a 0xf63df882f0162))) (q (q (w 0x31406580450121 0x2be4256850b0a1a 0x1b8c4b2816105fa 0x1a9c357865b0d36) (w 0x25c457c4091822e 0x1894022804705fa 0x45c0b080c50196 0x142c20d848e8163)) (q (w 0x196c4db86f1095a 0x179c45180b10cba 0xb0c31681a50d72 0x226443a899d058e) (w 0xe7c07b882f0fce 0x22820aec861022e 0x21d4058862d04a2 0x101a0ccc7e71132)))) (q (q (q (w 0x19a40d2824d0d9a 0x10f41e886bb0d7e 0x2be4256850b0a1a 0x197432d89b70de2) (w 0x2440ae83590332 0x22541cf8897022e 0x1e6c27784fd09f2 0xf418983150622)) (q (w 0x1f9c44d889910ea 0x1efc430882f10ee 0x10f4495403d898a 0x12b4157850b0626) (w 0x336c166835907a2 0x1a3c4db86370de2 0x197432f865b0122 0x225c08b890d156e))) (q (q (w 0x13f427c8895073e 0x226c44c887509de 0xb1426288770fce 0x4143858cd08123) (w 0x3324048879b062a 0x17c024803d0eea 0x3e4453882f1096 0x26ca01ec7bf10c2)) (q (w 0x12607c88a714ba 0x228a02fc1670079 0x24601e8d07174e 0x8f40aec10319e1) (w 0x2f1c05c81b902ca 0x341c451826d1952 0xd6435389810d36 0x6663ba82c5047e))))) (q (q (q (q (w 0x2604353882506b1 0x1d4411d81b9178e 0xb1402488a302d2 0xf402f81990eea) (w 0x126425882f10c2 0x87c1a581ad04c5 0x34c2c5405f8092 0x2a9430f8165097a)) (q (w 0x228c13682f90206 0x1a6c18a882f1a0e 0x218411f8bb90d4e 0x3e4453805f0f36) (w 0x124425803d02de 0x212c18a809080bf 0x17c3ba882f058a 0x17e024879b10c2))) (q (q (w 0x29ac1f28c290695 0x3e44538ba7133a 0x1243cd8315007a 0x228c417805f10c2) (w 0x2282048cd071096 0x1aac48886050aa2 0x1754452899d06aa 0x17bc30f889d0b8a)) (q (w 0x1e6c18a80f9114e 0x244430884b0092 0x188453683e48333 0x3e44538ba7133a) (w 0x1243cd8315007a 0x20bc048805f10c2 0x12642581991146 0xf202fc5d50c3d)))) (q (q (q (w 0x5bc3a8409182ee 0x1abc4b2850d080a 0x26744b483550eea 0x15020ccc861114a) (w 0x9c1ac41d18bfa 0x1bf445186b10d26 0x30f428585690b1e 0x1f9c44c88a50332)) (q (w 0x1dd41628897044e 0x227a013c82f10c2 0x74401342158b1a 0x212c27c81671142) (w 0x131401e80f9114e 0x19f450d40278092 0x5bc3ba8c3d058a 0x1a9c45084050ea2))) (q (q (w 0x225c4bb8b4306ae 0x124262803d105e 0x212c013879b062a 0x7720e8c23f10c2) (w 0x18ac01b81bb0aa6 0x164c0f940378cce 0x22944ce80370cf6 0x83c2f785e7113a)) (q (w 0x228c133826b007e 0x29dc17d82f902a6 0x1aa4355869b0caa 0x2a943a88bb90d4e) (w 0x8fc0e884e30122 0x20bc3f3889910ea 0x131407c88a7044e 0x9c3cd83150092)))))))) (q (q (q (q (q (q (q (w 0x228201bc8611096 0x131401e88970332 0x9c3cd83150092 0xd2201ec8611096) (w 0x267401e84e3154a 0xc5402480f9114e 0x218442580270f36 0x29da013ccf5006e)) (q (w 0x32a201bc6a70d36 0x228c16589430d16 0xd1c3ba8cc9187a 0x964452882f02fa) (w 0x9743a888a104ae 0xf54342403d912e 0xd405884af00e6 0x40433186430dc6))) (q (q (w 0x143405c86fd0de2 0xd608284cd0d1e 0x2d2c1f183c70b11 0x9b401a8049912a) (w 0x228c23b848b0912 0xaa4152891b144a 0x18842e285d90bbe 0x1f9c44c88750c3e)) (q (w 0x228444b8405114a 0x2c418e862c806b 0x1bf437886631a06 0x226443a84cd0a1a) (w 0x228c024826d0fce 0x17142ec85df0592 0x1e6c30f8621006a 0x229411f882f007a)))) (q (q (q (w 0x964335833f0512 0x1d4444b840504ae 0xfd201ac8a104ba 0x85201ec8ff178a) (w 0xeec57c8895078e 0x143437886e3007a 0x225c2028035098a 0xd6450825d0ea2)) (q (w 0x1764451818b10f5 0x1dd2024c33f0c3e 0x122039c2cb0316 0x1cc0c2879b020a) (w 0x96433587bf006a 0x12641788a504ae 0x2a940c5887b19fd 0x1cc02484f909c6))) (q (q (w 0x228441787bf006a 0x29e45124035914a 0x229430f85c502e2 0xf2024c751067e) (w 0x225455284af0776 0x131428686f10dc6 0x225c4508751080a 0x227c1e3803c8123)) (q (w 0x5ac04888a10b1a 0x96433580490123 0x5e4450825d04ae 0x229c417884b006a) (w 0x187a01ac02701f2 0x300c3354049854a 0x5f41b089ed0092 0x9c07c88a7068a))))) (q (q (q (q (w 0xcfc02483608163 0x6661a18c968093 0x229c01380350092 0x161410a41d181f2) (w 0x30f448a41dd8cd6 0x22840ee82e90eea 0x20bc30f86210b8a 0x1e6c0828049114a)) (q (w 0x212c07c88a70162 0x7440138361057a 0x70c5e940b1806a 0x15b45c882370bf6) (w 0x186c1f18589079a 0x2a9425f84bd1742 0x29da0e8c66b0206 0x250c50186fd0c7a))) (q (q (w 0x1d443ba8c3d1232 0x22940ba817114f2 0xc3c41781d1112e 0x212c4508343068a) (w 0xd405887bf0092 0x74601380f9114e 0x5c4128cc0505e1 0x1efc02481d106c2)) (q (w 0x9c07c88a70162 0x318415a40b1806a 0x4145b4865f0c6e 0xd143cd8cc91096) (w 0x229c0c587750596 0x9c058803501f2 0x7463df882f114a 0x3e4453804904a1)))) (q (q (q (w 0xd40e8818b06c2 0x2c40bc80b1004e 0xcfc0cc4049804e 0x9c01a80f9114e) (w 0x33445dd88948163 0x142c37e8663121a 0x20bc3ba8cc9187a 0x31ea0ccc897098a)) (q (w 0x17142f086050bde 0x143437a861d1222 0x1d4445081dd080a 0x66417282e9030e) (w 0x212c0588361057a 0xd401380f9114e 0x229444b8049098a 0x1efc0ba8090806b))) (q (q (w 0x124013884b006a 0x2adc43d805a806b 0x1efc5b48cc90cba 0x1dd4262882f1132) (w 0x1adc052842280b7 0x6ec02c81a5029e 0xad444e826b037a 0x18dc2f787d30566)) (q (w 0x197c4518655136e 0x21ec18c831d0cba 0x1dd43a88b691992 0x62c0c687bf00b6) (w 0x2254552807302f2 0x25ec271879b073e 0x124262803509f2 0x1f9c44d889910ea)))))) (q (q (q (q (q (w 0x229c417884b10ee 0x33d4452802701f2 0xd61a1866a804f 0x9c40885911141) (w 0x1260878cfa804f 0x146a02cc0c50ac1 0x20c2d9405b8cda 0x1c8c28d80738b5e)) (q (w 0x20e31686350cda 0x204201ac33f0069 0x175c30f40918b22 0x2c666487be814b) (w 0x3e62e1809b17f9 0x53e2bc80510761 0x66633486df091d 0x15d20dec6e315f1))) (q (q (w 0x18720e8c2190442 0x34120eec2a50546 0x237a128c0270bee 0x9ae4a3826793ae) (w 0x1e42143c2c706a9 0x1cec13942a9858e 0xccc19b8afc855f 0xba620e85b085cb)) (q (w 0xd1e3608593002d 0x1ea21a4c0670409 0xd321a9c7a70b1a 0x86e184830d0436) (w 0x90435d83d90c2d 0x163c3d44241857e 0xc2a1cfc7a5069b 0x164c47643cd843a)))) (q (q (q (w 0xd941b4846687b3 0x101e11d820487cb 0x8a611f81b90452 0x21e0cb8087055d) (w 0xd620cbc58d1165 0x329a157c2c3049e 0x812211c7cb0bde 0x266c570443d8b2a)) (q (w 0x33c31f448f819e 0x132c30a44fd8d4e 0x154e5f982048aa3 0x21ac2b0c58d10d9) (w 0x16562c688be8b17 0x174e0d681b104c1 0x16442ebc0670eb9 0x142a31ac2050c47))) (q (q (w 0x65c458463f88fe 0x190e2c88204832f 0x23c2333c4cb0db1 0x19ee45984cb0db2) (w 0x19f6515881b0ed9 0x1a2e5158a890ee1 0x117c66480c30ec9 0x96e12d8ca08d6f)) (q (w 0x1ae60db800f1959 0x1b363f184cd155d 0x1b7e009800f027d 0x1c2e19c83350fdd) (w 0x23ca389c6c3071d 0x188c61747238b22 0x1cce39983068c47 0xf3239dc8d717c5))))) (q (q (q (q (w 0xb1c3a543cd8672 0x15b410347518ec2 0x16f41e684c100aa 0x4b430f83090c42) (w 0xf3659384ef0676 0x13063d481071165 0x16f635c86df0619 0x1b7e15b822f05f9)) (q (w 0x1dd623f82c71671 0xbea3f3c59110ad 0xd5c353869b0462 0x8b41188a2e9007) (w 0x8b44014231822e 0x14ac29386029007 0x225406788308a4f 0xd644c38cce9023))) (q (q (w 0x209616388f29037 0x4fa43bc12919dd 0x16f243dc005000e 0xa8407945bd81e6) (w 0x14003814691bf 0x245608b8826828f 0x46e31586530235 0x18ae163847f0c11)) (q (w 0x1eb2329c2790611 0x4c37042a98552 0x1b4a495c00f0012 0x25de00780090026) (w 0x261e136841d0b65 0x267647784cb1161 0x119234ac69505b1 0x1e521c5c4630716)))) (q (q (q (w 0x6b42ad49b3899a 0x6c419f8c128ab7 0x282e2c688d293db 0x285e360858f0da5) (w 0x197c34e86370dbd 0x164436946df8cba 0x175e2eb8c2e9437 0x4c00780090fd9)) (q (w 0x1fb646989768027 0x216a009c8ad0025 0x1ae465b4977891a 0x25de4bb876e944b) (w 0x243252ec4810ef9 0x2402536c6ff1326 0x2a061138a798bee 0x1fc44408b5111c5))) (q (q (w 0x23d2544c8af11ce 0x45c45c467b8cf6 0x89c3874aa590ba 0x2bf647f8412955f) (w 0x19c3a981170e99 0x16344764b2782c2 0x2d4611389009673 0x320a5b0c2030af1)) (q (w 0x2dd600781b70012 0x2dea290c5211825 0x2b3c4594b7b8686 0xa125d0cbdb1272) (w 0x17845bd4ba78542 0x21321a1c3430b0a 0x88413045e19812 0x2b2c486879c84c3))))))) (q (q (q (q (q (q (w 0x2f160ce85789777 0x2282495c7a31255 0x227a5e9c7810902 0x24dc2864be39886) (w 0x300e029862697fb 0x2fba602c14502c9 0xf845d84bef8172 0x91e11382469763)) (q (w 0xd0a35bc2ad0d6d 0x25463f43438362 0x30a60978a369813 0xc2a383c5290e0d) (w 0x149c5784c439936 0x318602a83f895e3 0x15cc183853101e5 0x1c7c43a49dd93ba))) (q (q (w 0x1d121b2c365111a 0x1ae263dc753099a 0x3cc5124c7f843a 0x2cce0868b32944b) (w 0x1cec4958be90fb9 0x16b2009c0130cd6 0x244438b86030a6e 0x107425689bb0dce)) (q (w 0x1e94583877c8fbb 0x26ee4ed88af11ce 0x1d0e3b084870e85 0x212a4edc0c11595) (w 0x24bc4594b07986a 0x2fa62c888f0925f 0x30d6196832b18dd 0x4221f2c3e510e9)))) (q (q (q (w 0x4344574c838446 0x9641024c978f4a 0x2a044ec82049937 0x26ae0e089aa9943) (w 0x23ca656c27b033d 0x163c45e4cbd9672 0x17dc1354cd19182 0x27760ff89dc99df)) (q (w 0x215a678c58f1511 0x23c447a87a918ce 0x142c379873919e2 0x30433d4cf393c6) (w 0x5ac67887cb0f02 0x19ee6828c3d19e6 0x11fc4274cf199a2 0x33cc6824cf59096))) (q (q (w 0x33cc23f8d0499e7 0x213c2d3879e99e7 0x231c44b88c31152 0x33c40be85a799e6) (w 0x225e51c855f16e2 0x23cc678c58f11c9 0x95c4ee889719e7 0x19ea44bca3906c2)) (q (w 0x19ee51c855f16e2 0xd7c52482e119a2 0x8146778ca1112e 0x225e2fb8cf31502) (w 0x33ee45084870f01 0x340644e84870ef9 0x8144ee82571491 0x1bfc5b8884c9a07))))) (q (q (q (q (w 0x171c48e8727132e 0x215c4298cc7090e 0x1dbc425885d10b2 0x26ea425ca3910b6) (w 0x238c3e3889d16e2 0x24ba4ddca390b1e 0x1a744db873916e2 0x1f2c3d48ab30cba)) (q (w 0x23d4450878117b6 0x212c51c89bb11e2 0x24be2c78d009097 0x340c425c84b19e5) (w 0x32845408a3904d6 0x225c0bc818b030a 0x7fc08448978bee 0x2dc42d349bb865a))) (q (q (w 0x1fba2d3c55f1472 0x5f419e83410cf6 0x9ac4dd8cf30b4e 0x2a0410285f71472) (w 0x1ea219ec8971942 0x169e3c087cb13b6 0xcac19689bb1105 0x19ee51c826b1096)) (q (w 0x5e433d89b50409 0xd7419e81850316 0xcf65408ca1112e 0x19ee477859311cd) (w 0x212e475859311c5 0xcf2441cc7304d5 0x276c3e3433d8be6 0x2274429877d0f4a)))) (q (q (q (w 0x22842d38856912f 0x26ee23f88bc8b4f 0xcf24edccb510a9 0x7bc17d433d8bf2) (w 0x215c2c788529943 0x331e2c788e6996b 0x95c6244d0391ea 0xd0412b83609893)) (q (w 0x34162c78cca8683 0xc84683c10505f1 0x319e2698c669a2b 0xd0c4ee82591355) (w 0x29e451c826b0662 0x2d2a4d5c5f3067a 0xf1c5b9803d13d2 0x24e43ee88b293bb))) (q (q (w 0x163c47988a111e2 0x345e59988ae8fbb 0x1f7444e89cb0f4a 0x4c19f82ab0b8a) (w 0x2640478cd1196a 0x5944ec8103028a 0x270c63989dd082e 0x5e40ba8171187a)) (q (w 0x29e40b58c471356 0x4e2f9833d04d6 0x332c3f789190ead 0x1da43f68c6f17ce) (w 0x29e419e826b0686 0xb7c17082db057a 0x4c1af817502f2 0x34143f640138be6)))))) (q (q (q (q (q (w 0x31bc23f87ee811f 0x2ae449542e18cd6 0xd40f786bd0ed2 0x96c11c830f067e) (w 0xd60c7825d06c2 0x45c1c48a41115d 0x24a4060891716be 0x22743be87c7117a)) (q (w 0x3164459425b8b1e 0x234c559890d0206 0x131449646bd8182 0x118c28588b3082a) (w 0x196c4c886f1192a 0x1e0406086bd0cbe 0x228447888c10f96 0xd40c0825b11e6))) (q (q (w 0x4c4d589c3196a 0xcf41358a790686 0xb7c0474035987a 0x9ac1a1803505b6) (w 0x272c68b4035867a 0x96e57e8b72811f 0xb7e56982db878e 0x227445e87a5011e)) (q (w 0x23e65a8a390b1e 0xb7c459841d1741 0x23c45088f11182 0x61c0be8a390026) (w 0xcf44d5826b006a 0x228423f88c0806b 0x26ec472408f91e6 0xd4047858f113a)))) (q (q (q (w 0x1054271892c806b 0x325423188af05bf 0x197c4c8877d0182 0x239447187c7112e) (w 0x33f40c581850b1e 0x118c16f88b28687 0x197c0608991192a 0x23c42d387cb0f02)) (q (w 0x6141a188f31142 0x9ac00989ab0316 0x33c2009c035067a 0x33ec47942df925e) (w 0xd40c5801305be 0xd667a885a8027 0x289a009c5f30025 0x32cc3e042df8372))) (q (q (w 0x17e4009433d9986 0x7d435c40138bee 0x169e0ce81088687 0x1af6434858f10d9) (w 0x9ac3abc1ff19b9 0x1f761118b9c8ed3 0x279a44bc58f0ef9 0x8e42ba83f50442)) (q (w 0x1b02497c2010796 0x28f430c46c18b1e 0xf1c544889c8c33 0x251c2c781ff0af2) (w 0x24042fc8a3904d6 0x18660fe86189357 0x15cc08487dd0da5 0x1866135861903fe))))) (q (q (q (q (w 0x1f7651c89011356 0x11fc2c785f91139 0x28e43ee89010c32 0xf1c25346198be6) (w 0x131426588af0fbb 0x239c47186c1140e 0x2404135858f125e 0x132c59a85508d83)) (q (w 0xf1c59184a69357 0x26ec4d588b29377 0xc5c135892f0da6 0x1af436088f5190a) (w 0x18644808a39196a 0x17e412846c18026 0x1b044eec47f13b3 0xf1c31346198c32))) (q (q (w 0x18662f986188d83 0x2ed2544c4cd0db1 0x9ec0ce4afd976e 0x1b82591c30b0612) (w 0x2ba259ac12f0242 0x130c25f8415098a 0x4c408e893895d3 0xae615c823c96bf)) (q (w 0x9aa5d0cc7104d5 0xb345c74ad795ae 0x196c20086a70d7e 0x104a5c7c161122e) (w 0x23fc02b858300ea 0xf2c2ba823907ea 0x15e282826b0402 0xc3203ac5f91741)))) (q (q (q (w 0x2e3a5d0c1ff04f6 0x45c55b84c9098e 0x189c1dd83c7115e 0x3843be87c705aa) (w 0x1fc413580b901aa 0x3562c788c91102 0x12c41c486e314bd 0x17cc4e545138a26)) (q (w 0x189c1dd85129397 0x22bc08b89cb0a27 0x1f1c62c8a5f8b1e 0x270c12880d502ca) (w 0x32d42c788cb10d2 0x2e2206ac26b1742 0x1bf437a86b11222 0x16942d0881c956f))) (q (q (w 0x35240ecab70a1e 0x285c5d089dd0bf2 0x1d4480801304d6 0x26ce4d9886281ab) (w 0x227423f89cb159d 0x13342fc89cb915e 0x4942c788af0f4a 0x1d450b81030272)) (q (w 0x297c3e34ab781aa 0x272c26687a5023a 0x285c4ee8103115e 0x163c44e885301aa) (w 0x9aa06ac075156e 0x3562fc80d50d82 0x1b4a360c4ef0979 0x240430c8057146e)))))))))) (q (q (q (w 0x74413149cb81aa 0x5bc135823914de 0x24e418a89690f02 0x47c09a88570f52) (w 0x21b402980510266 0x1ef611f87bc92d3 0x1ea45a1850b062a 0x4745af89dd10ae)) (q (w 0x21b44b486d3025e 0x240400989cb0206 0x2e84135496981aa 0x272e06a86d31202) (w 0x277620e85f311e1 0x17e408b88a10a26 0x215c4b487cb1166 0x234c62c851381aa))) (q (q (w 0x272c13586d3002a 0x186448080d500ae 0x25a62fc808e80af 0x15e06a850500ae) (w 0x22824e5ca3915ad 0x2b3c4ee8a5f8bf2 0x49409c88b31272 0x14144b485130206)) (w 0x35402b80750da6 0xa27 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,16644579511),(11,1053922586415644778),(19,117660227911766),(26,9150593984536695742522),(27,11843327642267988451354),(28,84629271881429188815798289),(30,123160135024784),(36,117570471193471488694116358),(39,111611974123661),(43,74961887142624318423244897),(44,117570471175457090184601610),(45,213862125977699),(47,1139547611231649980),(54,19948973277228446670471174),(55,85837127663791151585116177),(57,921139219441970303187357696050),(58,126456119255174),(65,4125806661722910743014263376384913609589063714),(67,282270278373146871828672757766),(71,1117015867252408409),(72,117659422040150),(81,13651113095330943262770),(82,1139544311153205436),(88,7896026205551489368087),(89,65289853400927223210492040),(106,74961887142613322434486369),(109,716156463526002742),(119,963870386419859607),(121,1026919683100868776),(124,9003105606939358675099),(125,7159938205905548295122350609023005),(132,1135036313881641130),(141,1338782645162543749576811622776838),(160,981886983952629915),(161,1026944424327389378),(163,981886983952621703),(167,71032804635591001436078219),(174,1414224301640867890),(203,15705260122),(204,2434136767347830231678982132613144),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,10671538203),(210,14905419600110310195234),(211,873793445264703622),(212,873797843311214726),(219,107214464712872),(222,15237424986082553323551),(223,10847144907794660253702),(230,1035927981128999046),(232,129206173704365),(238,139104060121269),(241,15637799081),(249,10994736874783114616842),(251,96768768712843),(258,1425454),(259,1053937981860438154),(260,1053944578930204810),(266,128657222672470),(269,76169411027718040785748122),(274,14564114486),(276,401447),(280,4612095881731566329887),(288,2329486767356351424437063343924869841002446768916767563810),(289,102816485294234),(290,95667175825457),(291,105562780344367),(292,37783211917454912755327005),(294,123616834470152191827386402),(296,14362820694),(298,2271877479334687806636249575604240),(301,8670978641370235355280),(304,1067450430144184464),(307,15705358442),(309,1917158),(312,11289668611578937106450),(313,11289920815357093109778),(314,8412557571359201657000),(318,1094478076094898346),(319,1094478076094660755),(320,1089973376620331187),(321,1089971177462849682),(322,1089973376486105234),(323,1441218405574606903),(330,14020088496554242416693),(334,102816753819818),(339,134706416558269),(340,9150404801458388541468),(343,1441187618577784849),(348,824257149844930711),(358,1441187618846318617),(363,1859799),(365,1058469072432890000),(367,1053944579131260967),(368,74961665921321318558793817),(370,6973711533059362496566),(372,13651113095329869389874),(373,1121502422705234089),(401,123617277192009961460531234),(414,981871590654828571),(416,869295894897729693),(417,8412557569709665771688),(419,1053968766440915078),(420,11677196305),(422,10469826588),(425,15704752156),(433,80273610948675),(434,12618662935181008764995),(442,19109802627395240610011181250073083938),(444,14794739153262386675778),(453,465523393786755840861655188370248951742470),(455,1468229558448218118),(462,7896143322233626288267),(463,15436316700),(467,11437733493362508881970),(472,1026941125121294490),(479,1486246156249423882),(486,9335169514413695025309),(487,1053962173263995018),(492,136355146301543),(494,128452353245149422426865676),(495,128657491804298),(498,188030850195478),(499,76473265980763713637466300),(500,130307900268749),(502,127004197142558),(505,76171071432868898383691943),(515,11812519982),(516,15101288653),(517,1026937277300359313),(519,8744783628215627874498),(523,7158160955549053804682),(528,916177787583101432530488442964),(529,16308748318),(530,12470512453668838203410),(538,981902380739747986),(539,1089988771796639890),(540,1089990970954113170),(542,1425515),(546,6715331001493094449206),(549,129207314882773),(552,7859263338288086687922),(553,68917073748282960992985282),(554,109413152407687),(555,124807925784691),(565,14020088509751536091179),(570,68916704763853643288092819),(583,3209985700644520189978),(585,1008893187614048303),(589,3579082729848245289008),(590,616567287988934789903635005634),(592,9187505493132019597506),(595,120960977551507),(608,981870488190181403),(624,1089994819580379341),(630,8412710713539151020189),(633,1139544311153000629),(635,8929066404873044705419),(638,11843201539279130345503),(640,2332704912893443004169322554933273),(644,71333560152741101678542877),(649,74961887300266248299815009),(652,12617969311018801094687),(653,194620672491619),(655,15705358563),(656,1139544861848338609),(657,16242262243),(659,206716307021912),(663,136355079848104),(672,8053989462),(674,15504007370),(676,1585329197751697425),(680,14020088509750865256508),(681,102815948292142),(684,1053962170780434567),(685,128108541313205),(686,68915929865478614002499718),(688,12885778496),(692,133605024997462),(699,74055672631994578025996458),(704,13429734148749316948012),(707,138554371817676),(708,130307833036972),(709,15705047104),(714,128657893761120),(716,1765472633694765102),(721,23757463651),(723,623992812530536132225398816902),(733,118208171556999),(734,564566551271195428713596698780),(740,13872496542212319518776),(744,13724936101522781667380),(745,99517682008208),(747,86871083188271),(752,8265123232005697019962),(753,1117027414004367540),(754,1135041812513849524),(767,76473708765685620539818156),(780,76171477256710726546825313),(785,10604380207),(786,14351864145614343323654),(787,126458200146054),(788,14499438098204019736582),(789,113643491624268673533354039),(790,14315123789751604543522),(791,2312442300355490579888528234397714),(792,14942159955973048975366),(793,15089733908562725388294),(794,11678122015),(795,3449143),(796,37783174906860530037088278),(797,3514655),(798,3547451),(799,1585333595798208599),(800,15235178663),(801,1425521),(804,3318037),(806,3449113),(807,3514649),(808,3547417),(809,1094478076094881946),(810,3416349),(811,3514653),(812,3547421),(813,3383583),(816,7626953570371634206016490371997718),(817,3547423),(818,14499591230488700059682),(819,37783175050993312446734358),(820,14499591248083033849922),(821,963869287847886934),(822,3187043),(823,120960977199251),(824,14352026281799475060742),(827,3350823),(828,13960290439),(829,138554170458236),(830,1116992773347090489),(831,3350827),(832,32040223946946570214768650),(833,3186995),(834,14315123807345938333762),(836,1544798451580682290),(837,1116998270905163831),(839,3579082725447916797974),(841,3547447),(842,2434136759790973803798492227059736),(844,3350841),(845,3383611),(846,3416379),(849,14020088512500852293692),(850,130307833077937),(854,5132063721132041249219137427275970),(856,3547457),(857,14647165200672710262850),(858,2028448957264014187361744988487686),(859,711652309847171095),(860,1026919682631098536),(861,14942313105852063088706),(862,15436611648),(863,15052993570294320398402),(864,1139531116342124698),(867,3187019),(868,2711851),(869,1089951383434608754),(870,29319808829440772280672285),(871,3187027),(873,80273610948720),(874,9150593972441799458873),(876,34760196396652087829258262),(877,3514711),(879,86742604520875811462660118),(880,702641815480746012),(881,3383643),(882,2842911),(884,3514715),(887,1116972981198831736),(892,4612172460519632535612),(893,1859767),(895,12618090910408166268950),(898,1396207697397170198),(899,277331515939597768003812868140),(901,9335061411529963667552),(902,11585118278274758623261),(903,1917102),(904,130307833036971),(905,1765467133854670854),(906,3416435),(907,3449203),(911,12618090910408166268998),(913,16643981359),(914,1441187618846343197),(917,4464634536726975152184),(918,1135036313882026188),(921,8633923006042299809964),(922,8633918497494601515146),(924,3416445),(925,1089970077414260850),(928,3383667),(929,9150269686874108518416),(931,711647912471961630),(932,37783396492985339442855992),(936,9150404794861318774800),(939,1135036313881764015),(948,1135033565102694575),(949,4612208489316382900253),(953,869297544030929050),(954,36573585126071831024336951),(966,4464634531228745654297),(984,2039982),(985,11678236702),(990,13024189478963041935386),(994,9335169527061367193780),(1001,12765561280206010277917),(1002,1053937980115337350),(1004,819735405792378934),(1006,129207382007955),(1008,864771402066083904),(1009,10551947485560401289245),(1010,123315045737123898500644930),(1011,12482723887),(1012,16980418748),(1014,98967590600816),(1015,1008905284121591904),(1017,4612172457219889520669),(1019,1094478076094881962),(1021,37782510941183410327478320),(1023,262474119589653374185372729350),(1025,292766965087723546),(1026,1135006073687965820),(1027,12215238710),(1028,34760011924705551143452694),(1029,27808651491857247890653210),(1031,1062978718233125003),(1032,8043744286519219970071),(1035,846779546028163211),(1036,4612122915974116933661),(1037,26296534905579585715617823),(1038,4464621025927824416824),(1039,1058448728716075162),(1041,37782510941179012280967216),(1042,1116954284601581623),(1061,133056612319346),(1083,7896048723000072126550),(1085,981871590655615111),(1086,37782916774043986845720624),(1089,15436791947),(1091,981886983818403975),(1097,76171477310752275358351477),(1099,126454038667288),(1134,124806650757288),(1135,1103507265045233832),(1150,12214255663),(1151,1654985),(1152,1884334),(1153,2629919),(1154,176473696845846),(1155,9150621011629736509529),(1156,16912449583),(1157,1117015863091658841),(1158,1288079525166702614),(1159,15772262545),(1160,3449209),(1161,10551947485558790660121),(1162,6863008500583537827867),(1163,3579064711049407315990),(1164,36574175471427282584936465),(1165,4464634536726706651192),(1166,13872496542763753201752),(1167,8486484160886587252763),(1168,2892063),(1169,1058448728715903115),(1170,1589803107410591770),(1171,1589803657770385434),(1172,1035907085978312785),(1173,810742502202245148),(1174,129207382008018),(1175,138554237116555),(1176,14430060679),(1177,13758980294),(1178,129205167055014),(1179,1622097),(1180,981870488190722141),(1181,5866744739803985289270),(1182,10551947485560669921311),(1183,702623118883528763),(1184,7674363499203963584599),(1185,1585329197751664657),(1186,15435956331),(1187,1884267),(1188,14698463371),(1189,106393515870361244291309648),(1190,8965991420966902775942),(1191,15101116561),(1192,11437526296992653131814),(1193,139104596893867),(1194,2629947),(1195,4611978784842518511658),(1196,914316493377454108),(1197,12876277769596593307714),(1198,37783396492990289057349692),(1199,1139513522008596634),(1200,963850593868234838),(1201,1670904189016703036),(1202,3514721),(1203,2892097),(1205,3121473),(1206,10588976081698453446681),(1207,1589821252104175642),(1208,2842939),(1209,2580767),(1210,8265136760946588352608),(1211,9150422813660022513722),(1212,8412728729038447321282),(1213,9335079445721964413122),(1214,878304192523108507),(1215,14765744323),(1216,3383607),(1217,4464634531777360658488),(1218,238048629981232),(1219,111829881506892948957519927),(1220,2398324453952576495638),(1221,2810167),(1222,1292563883072208918),(1223,16980418780),(1224,3449175),(1225,2810143),(1226,3247018808625449877526),(1227,3383639),(1228,3088727),(1229,1292563883072307222),(1230,9298212975316300472413),(1231,9335079443522806939842),(1232,9150593984536427307062),(1233,2892119),(1234,869297544769192109),(1235,1139516821147631770),(1236,846779546229497995),(1237,4612208489316584456252),(1238,102815008735371),(1239,1062978718233223343),(1240,2580791),(1241,8043645193034236928064),(1242,127005875372207),(1243,3416411),(1244,2842967),(1245,1135036313882026131),(1246,123615100291544634567647238),(1247,12765664863547799822362),(1248,1035945575462789254),(1249,1884355),(1250,15704768542),(1251,127005875364010),(1252,8486484121853924925523),(1253,133056343392395),(1254,1134992872366907451),(1255,8486340029205837258813),(1256,8929061886975671803965),(1257,1441220608355999797),(1258,102816149790859),(1259,1917031),(1260,12483747926),(1261,128658297012282),(1263,117269494144196338226946082),(1264,128657894260832),(1265,1135030266030686301),(1266,129206173802669),(1267,138554371612844),(1268,123159598211216),(1269,15503851655),(1270,1139544861848379573),(1271,1441187618644942865),(1272,11745411121),(1273,3039553),(1274,209461327659064),(1275,4612208486566060326968),(1276,1292583676697788442),(1277,1292566082363932698),(1278,3039543),(1279,103366643761203),(1280,7651328086),(1281,7651246166),(1282,102816753819802),(1283,37783396492999085485949016),(1284,614471),(1285,1876075),(1286,6899902026121131114550),(1287,2028404384168011861222355525255174),(1288,13872496542762679066649),(1289,9298275992726473170974),(1290,36574286205938771480477778),(1291,126453636219014),(1292,8053899350),(1293,80273610948655),(1294,8053997654),(1295,7651115062),(1296,13959880839),(1297,13651153631026661179442),(1298,76472970675220451356410024),(1299,1053944579131490442),(1300,1035927981598785687),(1301,1116976274834137143),(1302,1445688469694529562),(1303,4611978784841981575194),(1304,990912328639144095),(1305,118208171557011),(1306,129207314866311),(1307,100615985512595),(1308,16242229475),(1309,3121467),(1310,129207784136843),(1311,9150593954294085918775),(1312,15772377286),(1313,1441218405574565936),(1314,11744403495),(1315,76473265962754263198695580),(1316,129205167063215),(1317,139102985822269),(1318,116009148301459),(1319,7084261359569871495198),(1320,16710811702),(1321,13651108582383788974135),(1322,12617969311018800898073),(1323,122407096840658888262115334),(1324,76472970792326687528386754),(1325,1117027414004408500),(1326,8486186877131357364311),(1327,12281839702),(1328,990912328639144083),(1329,9335079442423026958538),(1330,139104060407989),(1331,15906234541),(1332,842270998598623371),(1333,12685009069),(1334,34759975017706603835285526),(1335,11745444009),(1336,32039338462675541940060166),(1337,96218408771723),(1338,1053944579131490459),(1339,11585073225236054728730),(1340,1499310),(1341,1761454),(1342,1134992874514653275),(1343,14698438810),(1344,1499183),(1345,1693488162481840216),(1346,1040455769877454919),(1347,1139544860908855483),(1348,34760196392146838866862102),(1349,15503851721),(1350,91819892490375),(1351,15503909066),(1352,111611101757579),(1353,7084252354570109820987),(1354,120407194779795),(1355,864790646137094288),(1356,8412728726839155589314),(1357,7084401006900703273116),(1358,8412728729038447247554),(1359,13872496542762007986201),(1360,129204361674891),(1361,126456051884086),(1362,9298140900131283918875),(1363,129207314809030),(1364,1139544861244612796),(1365,819750799357165599),(1366,128658296979510),(1367,1916975),(1368,120410617782426),(1369,1288077324264357913),(1370,133056142303399),(1372,26296350451642499535708185),(1373,139104597278893),(1374,12214657078),(1375,986391685037965471),(1376,188572754444368),(1377,3579064714900986707990),(1378,8412728726838417309849),(1379,134702725243050),(1380,3247018808627060531226),(1381,1288061931101593622),(1382,12765709902292852490266),(1383,3579082731499056414746),(1384,1139540462862344379),(1385,1139539913509396685),(1386,139103993348301),(1387,126459005190283),(1388,2066283061724846440470),(1389,13556654151),(1390,106114683740217),(1391,190771777732688),(1392,1288077325875011610),(1393,130307229155533),(1394,2515308503280075497729613917339700),(1395,12765709898993713274909),(1396,66196141802114400809312278),(1397,626471110755867013863351468170),(1398,103674724075314193145274424),(1399,15436529718),(1400,62476231120297846563851675032787419202),(1401,8670996659067816575170),(1402,1058469622188753101),(1403,13960298567),(1404,12765561280205473407007),(1405,14429896758),(1406,96217066455174),(1407,599229175598864247485581377675),(1408,11437373169657520209951),(1409,207262304403512),(1410,4464580488581832212536),(1411,9150548933144977547322),(1412,1058469622188777682),(1413,869297544366366874),(1414,76473561164708137047490754),(1415,1418702609883824188),(1416,1042471548207216034318083653688),(1417,104576400452743212436971546),(1418,9335169527061367455956),(1419,157784281153592),(1420,262466260686238046720335421446),(1421,111838699131638170830815282),(1422,1139531116543705242),(1423,34758794281953104282992662),(1424,1139544860908806301),(1425,58639839069354975732777094),(1426,819708464468508697),(1427,86446239720610822038478870),(1428,12618009843415447429145),(1429,13651113095330674655303),(1430,15704965174),(1431,1008923974476701785),(1432,15772377159),(1433,3579078226249758760989),(1434,6899798441129537486876),(1435,1414215499172503594),(1436,136355146301553),(1437,1058466873409495179),(1438,136355885252787),(1439,8154447280511064170674),(1440,1139516821147566234),(1442,1089975025887764626),(1443,73146911988722182323912850),(1444,8929066404872709161106),(1445,8929215044004330766538),(1446,470969905621178990970151087914569603039238),(1447,2150183021712667094620374800023562),(1448,1884207),(1449,1058449279075868826),(1450,1441220604597854264),(1451,1441220604597854256),(1452,1139539913106481325),(1453,14462706746241732370438),(1454,8929070911221921120426),(1456,1058470170803527819),(1457,87421510426771),(1458,896316391606640786),(1459,127006949105834),(1460,1288059732078313497),(1461,130306826453197),(1462,8412701700842472407194),(1463,1035927981598785670),(1464,9298249013467222335702),(1465,15772377296),(1466,1026919682631073959),(1467,1090000867968205002),(1468,93696068076206599713513494),(1469,1139544861915488429),(1470,134705946779861),(1471,1089992070801309901),(1472,103375185313602399407587400),(1473,14020088508101262188604),(1474,8671005642625087791238),(1475,127007553306825),(1477,64383048328715367900954771),(1478,8265136760399987286172),(1480,1040428282691272873),(1481,1585333595798167632),(1482,663623),(1483,12988048112296305287190),(1484,15503802503),(1485,1139544860908757171),(1486,103366643761299),(1487,8523422699330777702594),(1488,8670811988390866796691),(1489,11745443879),(1490,8264843975289668640829),(1491,1103514962096447634),(1492,1103514961828012178),(1493,8080642281020750913695),(1494,2398346977998698528794),(1495,873796744135131270),(1496,128657693171867),(1497,8633913996643820191879),(1498,873794544776331398),(1499,195),(1500,1441187618846277661),(1501,10552519480646496935958),(1502,129207784661162),(1503,76473561110659443088392348),(1504,111829918476942290041921591),(1505,129204025663563),(1506,71032730740514567887077510),(1507,11437499272096421175334),(1508,837756402579759239),(1509,1089933788496666641),(1510,120410684514451),(1511,963870386017198219),(1512,1089992620221554834),(1513,963853890657984601),(1514,15436914801),(1515,1884389),(1516,1035944476219605186),(1517,837756402579406875),(1518,1585335794821431325),(1519,12885426223),(1520,8929021365024385925136),(1521,8634085150470546735193),(1522,8412584591307564245127),(1523,8412526042313250930856),(1524,16241279023),(1525,846779545692659851),(1526,864790096045736000),(1527,102815008710679),(1528,102815008759955),(1529,102816082665626),(1530,986399381686542483),(1531,8264857502583775559738),(1532,101716571013289),(1533,76473487157030168680571050),(1534,193527334838364),(1535,837765749569536138),(1536,1139539913509036205),(1537,1035945572442398854),(1538,65893320073950822701088906),(1539,123709555343453),(1540,103366643605651),(1541,6715317457704702402614),(1542,118210050646163),(1543,118209782210714),(1544,73146948904731627220058258),(1545,1139544861848338604),(1546,127005405601927),(1547,76473560948512811589664939),(1548,96768768680071),(1549,127005338452103),(1550,1058470170803527855),(1551,1058448728514551943),(1552,96768768532615),(1553,1058466873409249419),(1554,1139516821147680944),(1555,9335174003719671251113),(1556,102816619421843),(1557,990912328639144093),(1558,8117274542246028476477),(1559,10603585566),(1560,15101149329),(1561,106114617548970),(1562,9150454359204419666040),(1563,9150404799260976144438),(1564,136355079921832),(1565,129207717552273),(1566,1117015867252736089),(1567,4612208486566060294173),(1568,8080547694432385982598),(1569,66800641758581733673123996),(1570,8929233021562488823895),(1571,1139516820946280621),(1572,129205569708205),(1573,34760233285634986286137366),(1574,8634112174271495225478),(1575,91819019944070),(1576,58639839069350577686372486),(1577,8458230325794783856397525666996250),(1578,1139534415481356435),(1579,120410617364573),(1580,1058471271456063642),(1581,74960522106096258035064984),(1582,130305752514731),(1583,8633913992795529773191),(1584,13288956043),(1585,1035945573516140678),(1586,62871484833978003927744538),(1587,114852565094406981922807837),(1588,15772377289),(1589,1026926829993599151),(1590,6789226075725204021383),(1591,1116991675178483832),(1593,129208053055627),(1594,846818694760842776950768074774),(1595,846824135148410040490903928854),(1596,1089977223366983776),(1597,8043483056850581823504),(1598,8043492070650799120522),(1599,1067478468093370536),(1600,13651113095330339184727),(1601,9298226495469085237418),(1602,1135040155125457008),(1603,8929206002164486258781),(1604,124806583673002),(1605,9150675031733708955702),(1606,65893947393870761792094364),(1607,13872496542763753201720),(1608,133056142327975),(1609,100617126535303),(1610,103367622207080622914215958),(1611,8486484144393913065499),(1612,626472622319213121990771024044),(1613,106114751733806),(1614,846779546565165203),(1615,1135036313881682090),(1616,1414224295265525786),(1617,124826055505240290765250582),(1618,8671010152272834715817),(1619,126454441320478),(1620,11437499272096421175318),(1621,1053941280395296874),(1622,7158178974346951868550),(1623,15705358383),(1624,15705358510),(1625,981870484633411611),(1626,15436562490),(1627,1139516821147631786),(1628,1035908187906162735),(1629,1139544861982597307),(1630,16644915320),(1631,963853886832238615),(1632,10551947470167238500377),(1633,711654509138894875),(1634,6862891406993494630427),(1635,138553901154417),(1636,963870386016215063),(1637,1035926881885814886),(1638,1116979578671136815),(1639,11437373169657520111647),(1640,15436873824),(1641,129205167055017),(1642,1058448729051619463),(1643,87421510426759),(1644,3210026233041032364057),(1645,1441187618913443865),(1646,1135036313881665706),(1647,123617129618052973334986786),(1648,15705309280),(1649,11812552750),(1650,11409891374),(1651,963857191340261423),(1652,122408351372412926619615298),(1653,15772377169),(1654,846779546430816403),(1655,1917111),(1656,136354877866097),(1657,16644882552),(1658,8265105217604838694970),(1659,69823362077430136337154134),(1660,8634116660276319305863),(1663,7651336278),(1664,8486466127797655748697),(1665,16913318012),(1667,11584825526706189361181),(1668,11745443889),(1669,48059413533649632317866039),(1670,1058470170803429515),(1671,8412728728488490205378),(1672,127005405601961),(1673,12765583798204147130397),(1674,11585118260681968443421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577098,get4 s2577098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac1e388ff14b1 0x1b4c00a809b0a26 0x354469861900ea 0x1bba02bccf300ae) (w 0x21aa03ac12f0266 0x67a06ac8690b26 0x7fc186857906de 0x205c59145139742)) (q (w 0x205e2c98cca8c33 0xbea434c2a11735 0x25fc5e24969862a 0x2ade190895c93bb) (w 0x2ee2591c2a30695 0x5545544b43945a 0x3409d8afe9553 0xdb41b783f095ff))) (q (q (w 0x8fc11c824487e3 0x27d64fa8612848b 0x11a654c846915e9 0x2c257fc3c915fd) (w 0x32342bc40b18d6e 0x2a642178af48d6f 0x1246248898f0d5a 0x169a54ccbab0619)) (q (w 0x171c4fb45a7834e 0x6842d34af58652 0x10de5e684368b4f 0x2d7e09781330da5) (w 0xe1a5c4c1fd16dd 0x20a25c7c8d31116 0xb2c3bf468b8d16 0x2e8651382049737)))) (q (q (q (w 0x1b945d5c1170959 0xc844054bc5921a 0x39c5d74c71821a 0x336c05f89049997) (w 0x33ee18b886c920b 0x5823acc2530eb1 0xdec5c6498d931a 0xb3e167862c86f7)) (q (w 0x2e3618a8b171595 0xd6249fc93f10d9 0x163442b4cfd8cfa 0x41c5b44d0590aa) (w 0x26004855c9a2f 0x157609481250341 0x26ba68cc1fd0339 0xd6268dc3eb07c2))) (q (q (w 0x28ec3864d099a12 0x1b942574a3b98ce 0x332405887b498cf 0x31c62698c708163) (w 0x119a405c10d1015 0x25f453f4cc99326 0x1f1c55c87a49a3b 0x1f4a429c77d10a6)) (q (w 0x24346624d1f92e2 0xb9c5ae4cc582c2 0xd0a690cc250662 0x309c69082e70fd2) (w 0x1ada173cc250662 0x8044e3434383fe 0x309e129875e8d6f 0x3486002800d01d9))))) (q (q (q (q (w 0x348e21f80890d69 0x111e223807d0d69 0x2ec07e807d02c1 0x36406986ca80fb) (w 0x20865f488208d6b 0x23aa491c1331245 0x45c45a4be98b1a 0x349e66982049a4b)) (q (w 0x25ea694c48d0a15 0xecc5534a8b9516 0x1bfc43143b3876a 0xae60fe82b8876b) (w 0x32542e38999153d 0x2fcc537800e9a57 0x171c54f400f83fa 0x34be03b84129a5b))) (q (q (w 0x123a698c51107ed 0x34d61368d33820a 0x119269bc26d091d 0x10742584d399316) (w 0x34f6151861e9a77 0x318a69fc6e50961 0x2a2a104c209000a 0x33c5e243f187e2)) (q (w 0x318e14e8b5c9517 0x13726a0c26d10ad 0x81226ec48512b6 0x30c414495b847a) (w 0x84417d4d438ee2 0x19f43454211842e 0x118c4c98160842f 0x2dac25f84150206)))) (q (q (q (w 0x9b415b468b87c6 0x22f42c988be9327 0x2eec662884c96d7 0x331605f89889777) (w 0x29526a2c1ff1a11 0x291417e4a55890e 0xefc36481f2948b 0x83402683d30d93)) (q (w 0xbf417c8bab0962 0x1c6c38c863d0dd2 0x8126a3c1170b66 0xf1c2614d499a8a) (w 0x3536265850a9a97 0x30ca60ccc190409 0xcb43354c3383ea 0x77c49a432d8656))) (q (q (w 0xfdc1e08b9e83bf 0x2a9a205c40b07ea 0x353e1c38b9f8726 0x15026a8c5691145) (w 0x1506430882f058e 0x145430f85db0285 0xac40ff89fe9aa7 0x8524ffc981042a)) (q (w 0x12ba6aac6a71a8a 0x15046aa4d57899a 0x3556013809110c2 0xcd433581df0471) (w 0x8544ff81ff0672 0x9c048882f1aaa 0x2e644b041df8a82 0x27fe09c813b078e)))))) (q (q (q (q (q (w 0x1e6c2698b13187d 0x27fc44a8c1b10ee 0x99444e881f0206 0x260437182b10b1e) (w 0x8540ff8d450d4e 0x35442a081df114e 0x9c048882f10c2 0x4246528a3883bf)) (q (w 0x30cc0ff8331065a 0x15062a38934865b 0x28e461981ff0212 0x15a40ff8c330212) (w 0x77c0138091042a 0x4cc67b823c905f 0x310c2a0857890ef 0x2d4c0ab8b9d10ee))) (q (q (w 0x104c1fb487783fe 0x8f41bd8033112b 0x258425b8c4302f2 0x21dc51c8a3d0af2) (w 0x20bc43481571a36 0x2e7411c8b5d04ba 0x15a41968b53060e 0x2440ef821503fe)) (q (w 0x24d404841df804e 0x8540ef81b9004e 0x6c42ee8c12804f 0x77e0ee87c48123) (w 0x32ea013c0271141 0x18045e042158bbe 0x1a4c06785191952 0x1b9c38b89910dd6)))) (q (q (q (w 0x11f435f432d883a 0xbc5d7456988f2 0x3082373c935103e 0xfe42b68aeb0d4a) (w 0x2d042dc861d07ee 0xcc41848baf0062 0x1b9c2e947c5905a 0xa0c5d48c250a42)) (q (w 0x25441687c51822 0x2d9463083310612 0xcc45a08309012a 0x20ea290c17102ea) (w 0xc2410182650146 0x322c351830f0616 0x17ac50f88391082 0x2f3c22f85f50be2))) (q (q (w 0xdf455888948147 0x10545588a310a06 0x9c36c84631062 0x20b404a8ccb16ca) (w 0x28c4cb81750172 0x1bc43a086f30e72 0x13643b68b2517ba 0x5ac3c881791066)) (q (w 0x20fc0b885211086 0xe245208b2c8147 0x294436c84651062 0xc24187895d1082) (w 0x265c26c80b90146 0x1db45928bdd0de2 0x1e440bc883302e2 0x1484421883f02d6))))) (q (q (q (q (w 0x1f162c9883a8147 0x69416885cf153d 0xe2c02e83dd0afe 0x2b3420f810b0c62) (w 0xeec3e283c71062 0xe241fb83f907f6 0x118c232838d0072 0x179c50f88391082)) (q (w 0x244405185a90bde 0x1bd432889970dc6 0x2f7437e86f10dee 0x20d4290884309b2) (w 0x1d2c05c87d71056 0x2c940b5879102ea 0x5c43b681791066 0x20c408684ae8073))) (q (q (w 0xe241fc8a410776 0x209c4cb86e308ca 0xb46592850a8147 0x38c2398c610fb1) (w 0x2e4051802701ce 0x15e41e587d88717 0x9c16b80e701c6 0x1e4405c838b0146)) (q (w 0x1bc401c8b2502d6 0x20cc0b8876d05a2 0x17bc51440a382f2 0x2cb2168c1fd09ee) (w 0x28340b282d10dce 0x78c131438b905a 0x17bc291854c871b 0x20ec1c68aa307bb)))) (q (q (q (w 0x59441686e70072 0x268c37f403980ee 0x1e4220fc4810a1e 0x5ac1ae80a30a12) (w 0x2af42a6883888e7 0x15b44188473071a 0xe45138a410ade 0x8f41fc821900ee)) (q (w 0x2a340188c211442 0x30e201cc00502ca 0xe362f4854d03c6 0x15b447f841307e9) (w 0x1fec42186210b06 0x20cc414876d164a 0x5ac0b4815502ce 0x20c40a2816d02ae))) (q (q (w 0x8f401c8007000a 0x24d4413823b047e 0x142618a8b4288e7 0x170415545219052) (w 0x12ec21b80b50b6e 0x2f941af803d13d2 0x14841ae817902e2 0x2dcc3c8839900ee)) (q (w 0x11cc1e381231482 0x24d40f7823f104e 0x1c41b823d0476 0x2efa05ac0390206) (w 0x25bc286443793d2 0x2d40e58aee88e7 0x289c0e58aa2816b 0x12ee05a883b000a))))))) (q (q (q (q (q (q (w 0x4dc1ef839b1545 0xe405a883b0976 0x2d9c5b74039800a 0x12ee0bc8832816b) (w 0x1dc3b68263083e 0x29bc0b280b901b6 0x17d401385ef107e 0x299c520883107f6)) (q (w 0x8f45b785470ae6 0xfe41e5823907ee 0x148601c8b2d016a 0x1bc4131894b0975) (w 0x40c25886e300ee 0x20c4533841d0a42 0x9c2b983bb07f6 0xfdc520883f1082))) (q (q (w 0x17a42fa854707f2 0x8f453780b50bde 0x2cb401c823916de 0x20c42668ade8977) (w 0x20fc2f786268a43 0x12b4257841d0776 0x20c4266845f0a42 0x148457d80268a43)) (q (w 0x11143c881310206 0x2cb425d82010fb2 0x94c28445218072 0x5e43a5883d1052) (w 0x1e44290883302ee 0xe2c4138103088a 0xfec01c84bb03de 0x2ee40868a2c888b)))) (q (q (q (w 0x20a44188253062a 0x1d2c3c8892d107a 0x5dc0b6851102f2 0x14e43044509904e) (w 0x244441c8841042e 0x20fc37a85ef0bce 0x1db420f850f1586 0x5ac60580a28a23)) (q (w 0x28e05c88310a22 0x1424419893b18b2 0x36c0718097004e 0x20dc1fd844502ca) (w 0x1f640f7838b105a 0xe459684bb0402 0x14260868d56888b 0x5a43a584051079))) (q (q (w 0x1b5c4db85090f22 0x24ec01384650146 0x2e40b180db01c6 0x20c41c487d9104e) (w 0x210c1878a468147 0x1e442668c711016 0x59206dc8331062 0x20cc06d811d0146)) (q (w 0x1f640f7838b104e 0x2dcc1fb80390402 0xfd42b683c30776 0x28e59684bb088a) (w 0xc544058225180d 0x5e4414816d0f22 0xfd441883bb0146 0x12ec0f7844516e6))))) (q (q (q (q (w 0xe41c58827165a 0x84c14b8a0e8073 0x1f407e81d90036 0xb3a03ec0ff06b2) (w 0xd5c1aa824b049e 0xffc20186848147 0x22cc26084ae81b7 0x12420ecc4c509c6)) (q (w 0x15dc5bd4213892a 0x14dc2d9424f8b0a 0x1a1c36182711702 0x45c08a8a570c52) (w 0x118c06380cd0a32 0x33638f83a5083a 0x2e7413e89cb0da5 0x9aa138c1c70392))) (q (q (w 0x72413882cf83fe 0xcd419c87ec84e3 0x9aa138c1c104e2 0x4241354445903e) (w 0x9d437d84450602 0x72413881c111a6 0x222c30c410994d6 0x1b4a138c109038e)) (q (w 0x71c138809915ae 0x42413e81c91472 0x4240fa830703ea 0x1b4c1678c9c84fb) (w 0x234c13e82751352 0x9c408481c10392 0x24d41354109838e 0x1fb2084c1090bee)))) (q (q (q (w 0xd52138c2dd05c6 0x10744b6407d80fa 0x216c163884484eb 0x1f34564883e84fb) (w 0x22cc08b8856859f 0xb8e40f820485bb 0x11164918203168d 0x4a248ca670409)) (q (w 0x11ac17b40138bda 0x3452235c69d0e72 0x262c654449592e6 0x144606184bb88ca) (w 0x147c65d856b196d 0x147e2f785b50b7e 0x228a290c0c3083d 0x33240b045378bea))) (q (q (w 0x16d606785368aef 0x53a2dbc3cb1a19 0x6043af414f878e 0x238c2c788f08b83) (w 0x1a1e53782628c33 0x1ab236bcc1b0d95 0x2faa24fc49f0946 0x1a2423142038406)) (q (w 0xd5c4b585508947 0xed61da88608d13 0x2192356cbd31181 0x7fc2b946f7974a) (w 0x1f1636c88b28df7 0x1fee0f08a050d71 0x1204417c0c308c9 0x50c33c8af290c3)))))) (q (q (q (q (q (w 0x105c35b8c728cf3 0xc1235bcbb701d2 0x14601430594d6 0x1444e38c0290ef) (w 0x21a40ab8c429117 0x22561988cb71682 0x23fc1fa86a507cd 0x2b441f1871087cf)) (q (w 0xa8418483e71762 0x7fc609823b18d6 0xfe21f1c3311866 0x5e43e543e79266) (w 0x1ea446088571596 0x125624a8aca914f 0x1d0e033874319cd 0x11822a8c5ab0aa1))) (q (q (w 0x13ac5bf4923882a 0x24ee09b8a989267 0x16244b0c1b117f5 0xce439d47118e22) (w 0x25b6604816492d7 0x2cd24b7c53118fd 0x6dc004498b8266 0x6560ca8b4e8013)) (q (w 0x1d0a0dbc4a5093d 0x1c442c3449f82be 0x161e1b48d22894b 0x1112007c133001d) (w 0x2c33c4445801a 0xfae1f5868a8cf3 0x15a120c3510481 0x440a743518bfa)))) (q (q (q (w 0x1a2e002888a829f 0x118a109c4970425 0x147c07c471195da 0x3e61988309150e) (w 0x237228fc47f0e55 0x1ed23a1c339066a 0x14f41c7488b949e 0x23fc20783f48a7b)) (q (w 0x1364246895c881f 0x268e086879e92bb 0x1f2a279c33f09e5 0x1fa451249a9994e) (w 0x34a43e749cb8662 0x21a407949ff8f86 0x1dbc16a885a81e7 0x287e44587ce941b))) (q (q (w 0x21b213ec27d104d 0x2d52412c83d104a 0xc5c4824a25858e 0x1e4c194885c9453) (w 0x2f442614329939a 0xc5c43e44c3897e 0x2140258a7090fb 0x25bc2bc49cd8052)) (q (w 0x4c43f0496f8ae2 0x72c06a4a31826a 0x352c2c540d5944e 0x291c09b80d4948f) (w 0x249e493850c81ab 0x8f4432832103de 0xcc262897910e6 0x24b447f8a5907f6))))) (q (q (q (q (w 0x3541e38b731482 0x2114081886710be 0x291c0918795026e 0x3545188a4681ab) (w 0xc4520858a81ab 0x3545e687e102ca 0xfe41cd86bc8fc3 0x28c409a80d50972)) (q (w 0x12e61e483b081ab 0x219c42f80d50fc2 0x4bc0198c4e81ab 0x321c47c47e1926a) (w 0x1d9416a87ce90bf 0x25c64b88a7690cf 0x1e32518c26d1475 0xd0c1024a3b883a))) (q (q (w 0xd361a689ce8687 0x1d62523c3550e4a 0xc541a647598b1e 0x2f545c7434d996a) (w 0x270c27a84f112f6 0x244c0838c6689e3 0x22bc3d2889d0efa 0x1b9448944f58f8e)) (q (w 0x2284459878103b2 0x13d42c787cb0f52 0xfdc1dd839102ee 0x13e42628c310312) (w 0x244e278840d09c6 0x1af4479834d0145 0x62c2f686250212 0x1e040108063107a)))) (q (q (q (w 0x198c559816115c2 0x13040ec86eb0d62 0x285c03d84e309f2 0x9ac4808c73072a) (w 0xe4445089130eba 0x1fe444488d109e2 0x23c424389408147 0x7662f685f311e6)) (q (w 0x7fc1628a471969 0x1af40ec8b6f107a 0x1f2c1f7839502f2 0x9ac48084f11166) (w 0x1ac427184f9098a 0x7fc42b49418dd6 0x76425780b5021a 0x28c1f783951282))) (q (q (w 0x240427887a91166 0x138c27c84c504d6 0x5cc3e540b58776 0x2d4051c7810146) (w 0xeec05140b58776 0xd340ff8b9c8147 0x1bac3588357061e 0x1af40838759095e)) (q (w 0x1df40b9818b0f8e 0x28c2c788af0f4a 0xeec27184f9098a 0xf2c50b89131202) (w 0x28e278839504d6 0xd341628c290715 0x766480835706b2 0x4340b286e71969)))))))) (q (q (q (q (q (q (q (w 0x1a9c37184af0206 0x5e435e875903b2 0x163c45787a509ea 0x3dc50b890104d6) (w 0x76405a88a083b3 0xf2c1c883950146 0xeec13584f11226 0xdb427184f9098a)) (q (w 0x28c47f84f08147 0x13c420683f68147 0x290c47640a38146 0x1e4a05ac86b1076) (w 0x1e420ecc1071986 0x25ea1a6c7931516 0xdb627c87a30f32 0x76665981d91099))) (q (q (w 0x29da1c5c9f902c1 0x197434e8ca915ba 0x2f021cac65f0c6e 0x1c5434e8a771496) (w 0x13c648a883087df 0x33ba27ac1e30409 0x17dc051491396b2 0x121c3b249139226)) (q (w 0x2e8c10249158f9e 0x25ee2fb87909283 0x1e524fcca2304da 0xb2c16a87910026) (w 0x290e1528d3c9447 0x107437f89b90fa5 0x288e5118762948f 0x265c4c08b7908c5)))) (q (q (q (w 0x29627d80a49497 0x13ee419848f0f85 0xece22583b3070d 0x112e28785a10c11) (w 0x15e2527c3ab088d 0x2c3c17d4a5185ae 0x2a664a6881e9517 0x1fda329c32b0ca5)) (q (w 0x171c5e047f78656 0x4c2fb86bc9547 0x2f24276892c957b 0x2b361be8c590856) (w 0x107456bc1170961 0x3940b24add8776 0x2bae66a8cee95bf 0x812079c98f01e5))) (q (q (w 0x320444c4aed9926 0x14ac29288ab11aa 0x17dc57589008a57 0x23945c988bc9133) (w 0x245c461489d913a 0x188c10248ab8f9a 0xb74559878095d7 0x240c4864af38f96)) (q (w 0x28242334afb96aa 0x2a945594a099a76 0xa12552c7870fa2 0x2eca142c2bb0be6) (w 0x2aec1a54b0f800a 0xf2c4074b138c3e 0x2c960028b88901f 0x8143d381ff1835))))) (q (q (q (q (w 0x143259ac5910b1a 0x2a5a5a1c6170b3a 0x7b42974a97835a 0x17d43d241ed8772) (w 0x2c425a3c58f0773 0x2e7435486ab061e 0x1e42588c1ff1a8a 0x1e4a5a7c01319be)) (q (w 0x183c4d785751942 0x2d3c3ca457b8af6 0x1e843c98329063e 0x1b82307c60d0f16) (w 0x1b8659d81ff1836 0x146c24585551429 0x15562e387030fca 0x18f439c857b0c25))) (q (q (w 0x27e22bdc7310e52 0x1e942e3859b12c6 0x2d1c3cd46138b1e 0x184c301496388fe) (w 0x15544b1860f0af6 0x129c08186e10f26 0x1e9c4968415097e 0x16343c789590f4a)) (q (w 0x1e5c3d085910b1e 0x183453e84c50b8e 0x145c2fa8b708aab 0x1d0449684150b5a) (w 0x181c2c687270f4e 0x171c2d4860d073e 0x168c210457b8f5a 0x323c1dc44218e82)))) (q (q (q (w 0x1c0436784210e4e 0x122c3cd8ce90d0a 0x135c2aa857b08fe 0x13144f18a7d09aa) (w 0x171c30687970f42 0x1eb21dcc79f0f5a 0xee4503879f12c6 0x353a1dcc7ad0f3e)) (q (w 0x16b420a8b090286 0x16a42708b710a2e 0xa4066811a8843 0x12b44fc804b010a) (w 0x12ac37f871f0516 0x10843ce82e9083a 0x1b8c3a08b470f36 0x166c3088737132e))) (q (q (w 0x1e643d186070c06 0x1e9c30687970f16 0x12b2014c5c70b1a 0x12ac37f871f139a) (w 0x10843ce82e9083a 0x1e2c3cc87a30f36 0x18442be85f50f4e 0x265c37187410e72)) (q (w 0xe7c01487270e52 0x171c2c683b90c1a 0x207c1a640298f5a 0x10e404e809b0bee) (w 0x1e4a025c79b0952 0x1c6c37086b116ae 0x12c3ce8421085a 0x62c3c4879504a6)))))) (q (q (q (q (q (w 0x16a4306844d02e6 0x1d143d187990286 0xca43ca404b8822 0x1e4439b80130c2a) (w 0x1e4c5d5832d0dc6 0x2d22042c5c70c1a 0xaa41c58b110206 0x16443c781ff0b52)) (q (w 0x2142fb8791019e 0x1e6c2c787a50f4e 0x1eb42e3858d168e 0x2140c58794810b) (w 0x2d1c3cd84870ec6 0x1e7401487ad0772 0x2140b98788810b 0x1e8c0a1804b1612))) (q (q (w 0x16443c787a70f32 0x121c3b1858f0f4a 0x171c2c68b470f36 0x12e01487ad0772) (w 0x21455383931539 0x12c28a81730f12 0x1e943d387990f46 0x1e6c24387630b1e)) (q (w 0xee42c68477168e 0x2e7a014c0290f5a 0x1e744968a9d12f2 0x1e6c0148415083a) (w 0x1e8c2c787a5168e 0x16343d383b90f32 0x288c69687628053 0x1e541638b008097)))) (q (q (q (w 0x12c0b9818b0f12 0x1c6c3a086930e4e 0x2a8c210879c8097 0x171c30687990f46) (w 0x1e6c136804b0f36 0x163c3d2879312f6 0x327a042c58d0f4e 0x7fc1838a491912)) (q (w 0x12e02582e8819b 0x46e3c885c704ca 0x2c62025c5c70095 0x1c643748d3b00ca) (w 0xaa664185728517 0x12c137828b0b59 0x207c081898b0f12 0x1d8c0c487450236))) (q (q (w 0x1e2c2678a3b083a 0x12e3c887a70b8e 0x1e744ac84a70dc1 0x33415485170096) (w 0x2142fb81ff166a 0x1e943d38b470f36 0x16442c7858d0f1e 0x1eb41dc8029098a)) (q (w 0x169437c40298c1a 0x259c5aa404b8b3e 0x1d6c129886a810b 0x46e08f8164819b) (w 0xb9208fca5d1179 0xa2e0ff8b5314de 0x39c0b2816b110d 0x33743fb8a3885cb))))) (q (q (q (q (w 0xba60ff8a4918d6 0x1260b080650091 0x21ba196c58d11e1 0xd360c28183184e) (w 0x1b2a1dcc5b5107d 0xe6c3654421825e 0x2da4165899a8957 0x4b458544ad817e)) (q (w 0x1556622850e89ab 0x23da2bdc07101fd 0x18622beca0308fe 0x80c0ff8bf10dae) (w 0x21bc410816713a2 0x27422cfc30f02e2 0x80e18781690406 0x151c5e78a3d02c9))) (q (q (w 0x140098b6f0bea 0x203a2d1c2011542 0x21bc10182630b0a 0x80411c8a6f0b46) (w 0x2072101c59f1042 0x23dc33e85f5165e 0x230c30c85e90392 0x167c47889d102da)) (q (w 0x18622c2c821047a 0x2d4c09786cb0396 0xc3c410823d0b0a 0x123440e42038406) (w 0x238c2f488f705aa 0x27440b688c30b1e 0x16140ff82028b0b 0x167c3c188f11042)))) (q (q (q (w 0x290421b83f68407 0xb2c48d83890b8a 0x30c62288f71586 0x163c4718a030bd2) (w 0x20fc3af88c3080a 0x4c0ba816b02f2 0x167c3c1820310de 0x21a101c8f1061e)) (q (w 0x238a17ac01b05ea 0x10de478858f0bee 0xe322c2c47f0a6d 0x27ac1fc838d8ade) (w 0x167e1cd81cb1836 0x352c42c890d1169 0x2b8420a810316a6 0x168e41080cf0a32))) (q (q (w 0x1bc433189971406 0x20fc2c2850f0dfa 0x17a447b830f086e 0x16b6478858f11c6) (w 0x265c2d18437107d 0x2bc439887270cc6 0xe1c451843b08fe 0x243c1fb8393072e)) (q (w 0x10041fe85a10ebe 0x22342d683fb080a 0x1834187888f11ae 0x163c47185e911ee) (w 0xa5c17a43fd91e2 0x3f407f82b30086 0x198c328869315c2 0x1f3441f80cf111a))))))) (q (q (q (q (q (q (w 0x1c7400f8670852f 0x18dc2e880ff056a 0x155c14c84410c9a 0x119430486070cbe) (w 0x1b7439885a30a32 0x89c24382cb052e 0x20fc067830f1042 0x2584343401f8f9a)) (q (w 0x21bc4e881ff1492 0x1e0c0c4818b02fe 0x230c2fb8a03003e 0x238c2f488f707fa) (w 0x23c430688210b1e 0x2d7200fc2030f9a 0x4c0ff8c1d112a 0xa5e19688ea8407))) (q (q (w 0x3440f82b91691 0x24d214cc82103fa 0xa6451e80531922 0x207a14cc2971042) (w 0x307c3658baf0126 0x20844478299052e 0xa6616582b48127 0x2b2a15cc58f11c5)) (q (w 0x20fc350863b0b6a 0x8ec0f781c905f6 0x41419088210472 0x23e43d587cd0c32) (w 0xee456542f590b2 0x1a9c0f7865b138e 0xc844108357145e 0x50a196c23f020a)))) (q (q (q (w 0x24b45b988c308a2 0x314c262885f09b2 0x2b2c24a865d04ca 0x23c42c688eb0b6a) (w 0x31ac1af835d107e 0x1864196886f0026 0x208444788d705ea 0x1eac3e6810511f2)) (q (w 0x19fc38442f590b2 0x1742b181f30b02 0x54c30b820f007e 0x21ba0f9c6550e72) (w 0xcb61ab850d18f2 0x1bac37186b10de2 0x4343f984af0b3a 0xeec5b988b510be))) (q (q (w 0x23ac11f832107ea 0xee647c87ab0b1a 0x434200cc591169 0x10de44788d70206) (w 0x83c01f805d0d91 0x26dc0a982fb095e 0xcb201fc6550d3a 0x310202ec6a90de6)) (q (w 0x7bc62c823d1836 0x1a7401f82fb116a 0x89c44788d700ba 0x83e41088eb086e) (w 0x29045e681350955 0x131442f892d18b2 0xfec03b875f041e 0x163447188eb0772))))) (q (q (q (q (w 0x223c46b823f0b1e 0x83e47c87ab0642 0xcb62c6843711d5 0x21bc3af8253145e) (w 0x1721dcc17902ee 0x1a6c34e87371706 0x136419682fb0096 0x8e40f783b91186)) (q (w 0xc8441088f1041e 0xbd447c88590f56 0x83e243882e80bb 0x29041e3839b16ed) (w 0x4ac3654147828e 0x7fc56342f5824e 0xee619a896a865b 0xbcc21dc18500b9))) (q (q (w 0x2ec50744518c1a 0xb34125802100c6 0x1f343c1875f02c2 0x1740b6817f0306) (w 0xbcc46a888d0ffa 0x18ec353835503ae 0xc5c17d86a10d36 0x1834228886f145e)) (q (w 0x48c4f381468043 0x129c25f8b730d96 0x132c45a83c71846 0x58205dc60d098a) (w 0x5ac3e641238b6a 0x143437e86630246 0x4c41f80bb028f 0xc8426c892683af)))) (q (q (q (w 0x163c47181d70f56 0x23c4202858d11d6 0xbcc410825717c2 0x75e1a780211186) (w 0x1a6c4b287371685 0x1702166c2fb0d42 0xc843d58147080a 0x20fc01088c3059a)) (q (w 0x31645f441478026 0x22d417a888f11ae 0x51c26c84cb0f56 0x75c60a80211186) (w 0x51e30c88f11042 0x23ac3d581f90175 0x23c4025858d09b2 0xc5c11f82391042))) (q (q (w 0x230c0a3886f145e 0x2ee17988210042 0x2ec47c801f1759 0x8fc4788be910de) (w 0x48c0b887cc828f 0x1bf416586630f06 0x238c2c289431236 0x17142ee88f70b1e)) (q (w 0xcfc009883f0c3e 0x23e412c82570e76 0x2f8447884050176 0x75e4108147069e) (w 0x23e414b801f05f5 0x152437e863d0176 0x23c446181d7098a 0x20840a3834f17c2)))))) (q (q (q (q (q (w 0x2ae40bc87cc83af 0x7c501818b0f06 0x6143d582970a6a 0x2ec47c814703ae) (w 0x25820a3c8f10572 0x2f820ebc1f51226 0x20fa166c8211796 0x1cea17ac0cf0bee)) (q (w 0x8442c433f99a6 0x8641081ef03fe 0x11460af82f51155 0x1e0c622848d1439) (w 0x17a42be45498a0a 0x152c15c45578a6a 0xfec410823b07ee 0x71c0e483508573))) (q (q (w 0xfe455a85788afb 0xb344e883568b03 0x1b8c35886f10a1a 0x22d428484cd0dd6) (w 0x8f42c083bb078e 0x524179823f1042 0x19f440e42cd852e 0x271c2f488f111ee)) (q (w 0x161641086190a92 0x59c2c2816b10dd 0x51c0f782cd0f56 0x59460d8420828f) (w 0x7fc478858f11c6 0x10864108093135a 0x4dc09784ab07bd 0x26b4210884b02ca)))) (q (q (q (w 0x250c47844218126 0xb141ac86af12ca 0x5a40b5875f10de 0x51c11f84370f56) (w 0x311414b842110b2 0x38c41f87831146 0x59428280e101a6 0x108442c81470206)) (q (w 0x80416687aa81c3 0x59414b86b502ce 0x108442c81470206 0x155445142cd9042) (w 0x1b2c51085bb07f6 0x6e43578aa112ca 0x21bc162898906b2 0x10dc41f87ab02d6))) (q (q (w 0x2e416687830d6e 0x40c14b80e102ca 0x8fc2108859028e 0x143a070c5051042) (w 0x193c4b280ff00e2 0x228c15a8c450d22 0x20fc0718989058a 0x2e461086b70d96)) (q (w 0x8ec0dc87830a0a 0x208407082390402 0x186460a86ca80e3 0x208411c8201023a) (w 0x1d7c038886e828f 0x51c0b2816902d6 0x2444225407181c2 0x1a8434f82cb12ca))))) (q (q (q (q (w 0x17a441f82fb11ee 0x7244788549003e 0x10dc05d861911f2 0x7fc42c80710f56) (w 0x8ec11c81ef0f06 0x1c614b80e11042 0x8ea049c09302c9 0x8e436581ff0ab2)) (q (w 0x27540498137025e 0x2eb2049c0e11042 0x23c400f886f04a6 0x8e40f7805d02e2) (w 0x1d7c049885902ce 0x1c441080e102de 0x1ad2049c103052e 0x208411c81650402))) (q (q (w 0xa5c049807101c2 0x10fc334859880e3 0x18fc1d082b907ae 0x1bc423284630a1e) (w 0x223432f865b1322 0x280c410822711aa 0x316469281228127 0x292442c888f11ae)) (q (w 0xa5c03887cd1042 0xff447c40e1907e 0x22d408b80bb05f6 0x29240f7885918b2) (w 0x208444788d70472 0x1a7414b80710f9a 0x20844da80e10cba 0x24c47b40bb8c32)))) (q (q (q (w 0x48c29a85e90aae 0x17dc41f80cf0206 0x186405d85f51146 0xa5c2af80710f9a) (w 0x141422885368127 0x163c47180710f9a 0xbd44ca40bb91e2 0x24dc1c483971146)) (q (w 0x238c03887cd0176 0x238c2ab88f10b1e 0x74205dc8f10b1e 0x216408b88b5078e) (w 0x1f34410821f16a6 0x2ec081809300e2 0xc3414f833e8127 0x40c41081ff16a6))) (q (q (w 0x1002049c0930176 0x235c0498859022e 0x40c03887cd111e 0x1bc45cb40718176) (w 0x24e32f865b1322 0x2aca038c071052d 0x1f3435381170cb6 0x5fc0b68b570f06)) (q (w 0x1c4461805d069a 0x230a02ec8f910b2 0x8f205dc0710876 0x316455a81030042) (w 0x208444788d71482 0x117c5b880711186 0x22d2010c8f90a6e 0x2ec437802100ba))))))))) (q (q (q (q (q (q (q (q (w 0x3362010c8f10a6e 0x8e43c181b9047e 0x1f340f78173047a 0x196c34d893d05f6) (w 0x230c16383550d4e 0x17629b882100e2 0xfe41fb838d0479 0xb3c4c683890372)) (q (w 0x1e0c06181790f9a 0x17dc41f85370316 0xb2c41080711186 0x21bc0c58783090e) (w 0x20fc42c853700ba 0x17603888c30bee 0x4343e6816d0f55 0x1c4461805d022e))) (q (q (w 0x7c2f488f710b2 0x15140a7401f8042 0x167c1e38c550d96 0x235c010801f116a) (w 0x7e03888c31042 0x8641085411839 0x1b2c5ce8cd30771 0x7fc2cf80210796)) (q (w 0x1d5a010c821003e 0x2084010805d8a82 0x80a00fc297003e 0x1862010c1790662) (w 0x1ac467e401f803e 0x1e042fa889680e3 0x38660f82048177 0x1a12091c5ef003d)))) (q (q (q (w 0x7a0a3c4c70992 0x3264609414f8be2 0x272c2ec80f883a3 0x1fa43fd81e10606) (w 0x30cc11c823b0662 0x305a10fc33106c2 0x95c4e587f70bb2 0x87e198821f04b2)) (q (w 0xa5e1b9836f1839 0x2efc4f487e107ed 0x8460e8203096e 0xcc45a98157147a) (w 0x7fc6444021950e 0x304c0ff83070042 0x80e12e821f0662 0xcc43f48bb707c5))) (q (q (w 0x272c1018ac7046a 0x7fc0e8420384b2 0xd8400982e718c6 0x80e198821f0406) (w 0x87c10181f512c1 0x87e38782038026 0x8d6009896103f6 0x254c10c85d518b5)) (q (w 0x316a10cc3310026 0x4c568805f04c2 0x93a02fc1ab0662 0x17c0ab821f1886) (w 0x8643b98307031a 0x62c11a82030662 0x87e2dc861c80bf 0x2aaa02fc17900bd))))) (q (q (q (q (w 0x11fc48d8747091e 0x147c4f0424f89f6 0x7ec10e8ad1098a 0x9c1278265060e) (w 0x5c402f82030662 0x7ee00982bd030e 0x2b44262851f0925 0x7ec0818b41043a)) (q (w 0x80c102805f004e 0x4c15e818702e2 0x17145bd870e80bf 0xbb4666820300be) (w 0x61c0b88203040a 0x3094110821e80bf 0xcc402f89a503f7 0x7ec183405f846a))) (q (q (w 0xcc411a805f0432 0x6c42f382f083f7 0x8d402f81fb0356 0x80c3d8405f8026) (w 0x318c2e98c2483f7 0x866198801316ba 0x3e62ec827901f1 0x104c2b6837b15a1)) (q (w 0xc1c1fb83f907ce 0x5d4198816b0e66 0x1e04061883c843b 0x8d61018900843f) (w 0x1ccc2ff82a11825 0x4c1018806849f 0x4dc5fa84c284c3 0x304c2dc81d084f3)))) (q (q (q (w 0x2b8461741d18e66 0xacc13283090206 0x119436e86630d26 0x77c2b5854d0712) (w 0x7ac0e885ef18c6 0x97c1b082bd03c2 0x74600982050662 0x265c3b286f113fd)) (q (w 0x27fa0efc4651592 0x2634348876512ca 0x7b403c41e1856a 0x7840dc854d1872) (w 0x18426281df0712 0x144543856b0b06 0xa9414e81dd0206 0x60415e835f140a))) (q (q (w 0x1860c689cb02ea 0x265203cc56d1129 0x164426041dd95ee 0x4c0138b7303ba) (w 0x3e41278205187a 0x80c02f81fb1396 0x2cfc27f41dd8662 0x187410a83e10542)) (q (w 0x1e6198807915a2 0x184612807703b9 0xcc407c824f00f2 0x30f405881d11396) (w 0x80c0fd823504c2 0x5d402f8013004e 0x1bc203cc18d0302 0x2dcc3e041dd9496)))))) (q (q (q (q (q (w 0x1e43e187891512 0x93c0308c2500ee 0x3e400f81810662 0x30f405881d11396) (w 0x8d4130818d02ea 0x4c013820303f6 0x121c45b406180be 0x1194233841d0eee)) (q (w 0x814030862280f3 0x142a07cc1790406 0x31da0e8c94318f6 0x24e20efc7790186) (w 0x25940ef850b03a2 0xe6c5af41df8db6 0xc241028591043a 0x24e43e241e18662))) (q (q (w 0x204a0f5c8c1043e 0x42c3ff41ed8b22 0x34406487670ec6 0xd945948acf0b66) (w 0x9c0f6841d0dfe 0x22da064c01f187a 0x16c420e87771422 0x3242628a870b8a)) (q (w 0x14d40e886f1132e 0x17c127855f046a 0x1c6439783310406 0x7ac130806103be) (w 0x3e40fd8c3d003e 0x2052064c013004e 0x9940f580c90b22 0x9c3d9816b03c2)))) (q (q (q (w 0x8d4009805f0406 0x7c0fd80f9187a 0x15b459e861c8193 0x4dc55f8279163a) (w 0x86406483cd031e 0x17c1018331049e 0x17bc07c806103f6 0x80c31a405f846a)) (q (w 0x231202fc06100be 0x1bc42a7850b0c12 0x196c0dc854d1222 0x2b844c683890cbe) (w 0x16e45d440619592 0x5c457540c98132 0x17e101805f030e 0x237a068c0bf0175))) (q (q (w 0x138c25e40f98a66 0x63e1ca81608217 0x19720efc5e7003d 0x13145e241e187de) (w 0x9a417c41ed87de 0x34465f41fb8632 0x994382823c81a3 0x21046528c35060e)) (q (w 0x197c31b8cbd0026 0x80c0ff8cbc8407 0x8562c788f28407 0x2f9a10cc3d911c9) (w 0x23ec4f28b91066a 0xd5c57383bb047e 0x7c187841d1a76 0x32f446d85ef173a))))) (q (q (q (q (w 0x80c4db86a710e2 0x33c570865d0cb6 0x17d42fb88a51082 0x1eb445b821511ca) (w 0x4bc09281390f9e 0xc9431742158206 0xb0c15f841d0116 0x21c415b846706ae)) (q (w 0x80c31b89910d4e 0x2b844c6865f0cb6 0x21040dc8389019e 0x22dc3d6823d07f2) (w 0x4a4029868b114a 0x1bbc2fa87cf0276 0x200446c8c1b00ea 0x8e411f82f30206))) (q (q (w 0x31ba029c21519e6 0x29bc121830b14d6 0xa43d4405380a6 0x45c18b82f88053) (w 0x80e4d882fc8117 0x7a10ac42f003d 0x170c00f421d8be6 0x93e28e801e846b)) (q (w 0x179212fc5a90bc5 0x253400f42618b52 0x9e62d4852284d3 0xa0a14ec5bf003d) (w 0x109c00f42838b52 0xae6215801e854b 0x7a166c5a90871 0x16a42fd42cf8866)))) (q (q (q (w 0xa062d4828085cf 0x296a176c5a91471 0x16a458a42f18b52 0xc0e2d48b4a85eb) (w 0x2dc218cc5a90939 0x16a427b433f8b52 0xa9e2d482a6869b 0x321213fc27f003d)) (q (w 0x16a444943658b52 0xe362d485fe86f7 0x7a1cac5a909c1 0x16a45ae43978846) (w 0xf362d48afe8773 0x11121ecc5a91689 0x16a425243e18b52 0xf9e2d4893287c7))) (q (q (w 0x6da1f7c5a91691 0x16a44b041b78b52 0x10062d484c287fb 0x7a210c4f3003d) (w 0x194c00f40a5814a 0x109e3fb801e8847 0x7a215c5a90a55 0x16a45d3442f9532)) (q (w 0x7e566801e8867 0x16020ebc5a903ad 0x16a401044378b52 0x10e63a8874e8043) (w 0x2f6221dc93f10ad 0x10fe135896f0786 0x1116002839907bd 0x112e2dd8137126a))))))) (q (q (q (q (q (q (w 0xfdc533807704c5 0x70c2228a490df6 0x4dc16b844b0066 0x4dc22241c38b76) (w 0x32401044458b76 0xc1c0a782d70eae 0x11140ff8a4906ba 0x16ec2fc81c302ea)) (q (w 0x68465b87568043 0x7fc0978133033e 0xbb4217419f852e 0x14b446e800f194a) (w 0x67c12182971866 0x67c5a0875703fe 0xc2a007c02103fe 0x9aa0cfc27f1a32))) (q (q (w 0x2bf2007c5f5001e 0x70e09780210266 0x2bd2010c02115f9 0x28cc010427f858e) (w 0xb444d640218386 0x860e18021181e 0x2e120e1cd1f0e19 0x1ef428542d1800a)) (q (w 0x260465444458936 0x11fc45b444b8d4e 0x3ec28644519152 0x21c43d684cd1666) (w 0x216c46c8801118a 0x124e0c580d088bf 0xc0a13ac2751565 0xc0e1c083c509d6)))) (q (q (q (w 0xf160bc8173042d 0xbba24dc3bb0a11 0x17d405842a38546 0xa2c62c84f085df) (w 0x196c17781610206 0x81467e88390d4e 0x1ed42c882530b1e 0x20a40b6883d165a)) (q (w 0x1d2c4168837030a 0x5fc2f4828b8306 0x5fc145449d95de 0x129653582048517) (w 0x213c67a86cd0f6d 0xab40138793109a 0x130e01b87248957 0x22da270c9a31151))) (q (q (w 0x2c0c30244eb821a 0x13ac3d644f1858e 0xefc2b2807289d7 0x191432486c70e42) (w 0x106c16382c5014e 0xf5402082930102 0x5443e984af0e4a 0x1ba438b86a702a6)) (q (w 0x1a8434f869b0cae 0x9b4086831505f2 0x3e007805e8083 0xc7c039c57f0c2d) (w 0xe3c36186690cca 0x2060ea83a50056 0x31d437f89430ea5 0x1f62053c6db12ca))))) (q (q (q (q (w 0xa020a8c1270256 0x171c3c64153853e 0xa4e0618ca883ab 0x261a14fc833109e) (w 0xd3217ccbc713fa 0x2ccc3d4434d8266 0x25c468943a590ae 0x215c3d4883d0876)) (q (w 0xa7e349829e877f 0x32aa1eac12f12d9 0xcd45ba84f39416 0xf561a68c4f07aa) (w 0x14c4097824316e9 0x7fc14b86fb0336 0x7140e5854707aa 0x24d40cdc5f7069a))) (q (q (w 0x1d41cd83de852f 0x1c436e4075826e 0x107468c846717e2 0xf7c45b83890736) (w 0x1d40b280b9176e 0x139c205819080e3 0x2fc404b866f0216 0x30e21eac165176e)) (q (w 0x27ac1cd854d03d2 0x1c419d83d483d3 0x21c403a816518a2 0x34642f4834d11b6) (w 0x6bc2794071976e 0x25b419d833507aa 0x158405a4075825e 0x1e436e86b1050e)))) (q (q (q (w 0x2e403a83df0712 0x4bc4b68165061e 0x7a468c8bf100e2 0x8f411d823f176e) (w 0xe40cd829704f2 0x17dc013834d0bd2 0x752038c05f040a 0x218c3b88873083a)) (q (w 0x1e436e86b1050e 0x2a7a03ac3df0712 0x1a8c3c384871496 0x1aa435587391222) (w 0x19bc26283550d4e 0xc3c05c807501aa 0x2fc44b68165042e 0x1d61a68039025e))) (q (q (w 0x2bf460a81cb03d1 0xd342f4827900ea 0x17a465e40758bee 0x17dc013805d00ea) (w 0x26b40b88bce80bb 0xf742f48c3880eb 0xe6c0e5825903fe 0x1e660a89eb1836)) (q (w 0x2014495876b0fdd 0xd7411d81c506f6 0x25b461e830f0656 0x5ac0bc8bf10bd2) (w 0x1d403c8afd025e 0x81403885f700ba 0xca4549887280bb 0x1d626989be80e3)))))) (q (q (q (q (q (w 0x2f5a03cc4e3131d 0x5fc3bd40d58bd2 0x21445188a3b0f46 0x9c39686fb115a) (w 0x814467837b106e 0x163409185f70bea 0xe0c2968bd70b22 0x201406a88db0a62)) (q (w 0x234c0da81b3035e 0x7a650588ce8337 0x234c42886fb0c85 0x15cc1dd81ef1016) (w 0x14b40da81e912de 0xc3c1bf836d035e 0x131429885330c3a 0x66c03c88ad131e))) (q (q (w 0x66e0918bd680f3 0x233c21e835d0471 0x18f417b81ef0ae6 0x236c335863f0dfa) (w 0x9b45eb85e90bea 0x6d400988370336 0x22ec0d981af0a5a 0x14cc30e830f00f2)) (q (w 0x21444c784c50a62 0x66c0ad834a8337 0x14cc30e81b3036a 0x205a0adc98f0a62) (w 0x6cc0da81af0bd2 0x164c2fa88ca8337 0xc3c41b87751136 0x14cc30e898f098a)))) (q (q (q (w 0x2fb403c88bb0a62 0x6d40d7815b1396 0x66e0cd88db0366 0x6bc0cd85f7102d) (w 0x25ba0cdc1b3036a 0x13fc0cd88cf078e 0x18744c7815b0676 0x14cc0d7852d036a)) (q (w 0x1e429883850706 0x281c26588ac82b7 0x17d446782e1067e 0x234c21f858d0246) (w 0x21fc1c2837f0a5a 0x6bc40280791176 0x35446d81b50366 0x1bec102407982b6))) (q (q (w 0x56e2728c2a81ab 0x20720cdcb0f06a1 0x25fa0d7c2c708fe 0xb320d9c97d09ca) (w 0x18220dac21d079a 0x26a20f4c4631332 0x45c69f42978bee 0x1d4c3a68b2705c3)) (q (w 0xb86170890c867f 0xf2c02a89c704d5 0x29045878cb080ab 0x11c404b80ed1132) (w 0x2ed465c820481db 0x25c1b880ed01be 0xd36166821c81db 0x17dc238809701da))))) (q (q (q (q (w 0x25a202ac05501db 0x22c4426879d03e2 0x1a744db84b110c6 0x7c65dd81d90cba) (w 0x7c40bd8067067d 0xeec1e58055040a 0x348400984150172 0x11c407681b5052e)) (q (w 0x3b44a483f9012e 0xf241b883b080ab 0x15da076c079096a 0x105407684bf0206) (w 0x6d412883c90712 0x11bc04b82970172 0x175c10240ed80aa 0xdf42fb89c083e3))) (q (q (w 0x25c01880ed086a 0xd32076c05508de 0xa5e04b805508de 0xa5c2fb8bbd068d) (w 0xc4076819d0342 0x15604b837100aa 0x3d40188a4104d5 0x1c3a076c055012e)) (q (w 0xca442241e383c6 0x78c61c407180e2 0x288407683dd0bd2 0x3d40188a41005e) (w 0x2eea076c055012e 0x78e05c8c1f02fe 0x2c345ab82e11171 0x196c11f8c5d0d4e)))) (q (q (q (w 0x10540f18c21047a 0x1af41be83bb072e 0x240460f8cb50316 0x113c1fc83cf0246) (w 0xe0405c837101de 0xb340178005086a 0x25c07a803101da 0x22ba0f1c07900aa)) (q (w 0x288214bc8b30b1e 0x15407a81e30826 0x3b421a838106fa 0x2b0423141e3812e) (w 0xd21a3c47f067f 0x240460f833f05c2 0xf3c09183970172 0xeec00284350702))) (q (q (w 0x28841fd803107f2 0x9c07781e30312 0x77c20a805501ea 0xcfe04b80ed059a) (w 0xd1e45b83471151 0x77c1a3833f19a1 0x28841fd81230172 0xb3407781e30312)) (q (w 0x25c07a802701da 0x156238841500aa 0x86a076c46f07ed 0x1a9454b861b0506) (w 0x3164017823b144e 0x5b40b180f1179e 0x113c208817302f2 0x1541b88143089a)))))))) (q (q (q (q (q (q (w 0x1e404b8471059a 0xad42a1846681eb 0x1a9c64b8981132e 0x32d435e8355175a) (w 0x77c0388039078a 0x7bc0ff81231626 0x8f41ef823f152e 0x2f3c01780310476)) (q (w 0x5cc0bc816d01e2 0x3d415282b9004e 0x104404b84150172 0x50c2268055089e) (w 0x2402017c07906e2 0x78e01780f58246 0x25c62c84710599 0x1540b181e306e2))) (q (q (w 0xbe017870f00f2 0x3c604b817301e1 0x3c2076c02f01d9 0xbc02a80ed1442) (w 0x87462c82cc805f 0x822076c07906e2 0x3c611d81f70392 0x58c2fb80ed04d5)) (q (w 0x15404b802f01d2 0x3c60788238805f 0x1e41b884b90869 0xe04697839c82c7) (w 0x1a2c078816306fa 0xdc45da86b7036a 0x3a4072802f012e 0x3b4387802f80aa)))) (q (q (q (w 0x3b602a809701d2 0x3a407681350699 0x286a074c09700aa 0x81402a80e5012e) (w 0x9aa017c0e9005e 0x2bf43ea40558bea 0x3b603c838681d3 0x298a078c079133d)) (q (w 0x1e423a416380f2 0x50e03c8142836b 0x2b120f1c0790941 0x1e427641f780f2) (w 0xa9603c83188437 0xec215cc07916d9 0x1e452c42cd80f2 0xcfe03c8be48633))) (q (q (w 0x31aa1a3c07912f1 0x1e42de434d80f2 0xdc603c86b886db 0x2a721bdc07908d1) (w 0x1e4004437d80f2 0xdfe03c8d528013 0x6da1c0c0790cf1 0x1e420741b780f2)) (q (w 0xe1603c8c588707 0xba21c3c0791a1d 0x1e400f42e980f2 0xe7603c83b2803f) (w 0x114a1d8c07907e1 0x30c14c407980f2 0xece0678b8c8533 0xf5c07e8a4f01fd))))) (q (q (q (q (w 0x1efc058841e879b 0xf921e7c7470eca 0x7a21eac875019e 0x17d402f41e9890e) (w 0xda41b58a5287af 0xda41b38ad687e3 0x12c40d187ba8817 0x5742bc41a38816)) (q (w 0x68a0aec3c70572 0x15c20d1c36906ce 0xae61e3872d07d2 0x8541e38c690631) (w 0x22242c8880c842b 0x102e378894287d3 0x103e444858f1101 0xfc638c83f10246))) (q (q (w 0x21d41ea89b91a75 0x4e42fa87bb10f2 0x207c0818367025e 0x103c09185b304ca) (w 0x22141b4836b0e32 0xfc442388890b1a 0x1d0c1f9441387d2 0x16dc1e58a6f126a)) (q (w 0x104c1b18a69101e 0x306c2d98265060e 0xfc442381ff0246 0xdac38c858d110a) (w 0xfa4207888906d2 0x12c409d887887e3 0xfce60d810306c6 0xda41b381ff103e)))) (q (q (q (w 0x104c2c688848827 0xfc4374840f1112 0xfcc5a9441387d2 0xf642c6888503fe) (w 0xab41b483670826 0x1ba420783e91112 0x10dc11e43d987e2 0x8061f482010796)) (q (w 0x1eec05c80e707c9 0x290443c8d470346 0x89c1b4836b0736 0x8041b140e7910a) (w 0x9b42c6888501ce 0xfa444483d9108e 0xfc437486db081e 0x4c4258887881cf))) (q (q (w 0x1eec05c81650206 0xda41b383d507ca 0x17d41f886e90db6 0x103c091840f01ce) (w 0x68e1d8851481cf 0x39e07385f71055 0x2202100c58f1111 0x341a073c20101ce)) (q (w 0x40c6a54201862a 0xbe05c802f02c2 0xd8e35889f106b1 0xd9e463805f10c9) (w 0x21121b4c14307ed 0x1a7435382f706ae 0x33b21b5c65d0cb6 0x2c5c0b043338666)))))) (q (q (q (q (q (w 0xf5608488568763 0xf1c1fc846d02c5 0x12fc253813c82c7 0x24d466981cc87b3) (w 0xf964348282839b 0x334c5f982430011 0x10a45c543e983fe 0xfce4fd816087e3)) (q (w 0x17a4135440f822e 0x10d62c688f48827 0x281c2fa847f004d 0x131c572443784d6) (w 0x215a21fc0e70992 0x21b441e88f3144a 0x17d4013444d91ea 0xd643538981199e))) (q (q (w 0x209441e8233045a 0xba2227cb51069e 0x12042874453801e 0x11b626c8ab688d3) (w 0x11be570810307d1 0x1314271863f1181 0x21b421d890488e3 0x12b42f488f288eb)) (q (w 0x120642b826d0f96 0x299455383e70b11 0xfec37887ed08e2 0x196c1c4825904ae) (w 0x2b844ca818f122e 0x17d4450808f019e 0x17a4479818b1182 0x12043c088570f96)))) (q (q (q (w 0x17d4450418f8206 0x3454350863b15c2 0x1ea43e5818f11ea 0x4e4093885704da) (w 0x28620c7c1030262 0x18ec3538ae1050e 0x10ec10086a10d36 0x1f2c081818f10da)) (q (w 0x14d409387a90262 0x20f409c885704da 0x215c0818802831f 0x49c43681390876) (w 0xe0c2b84257840a 0x26ec1e3892d09ce 0x87417683e784d6 0xf9a240c09b002a))) (q (q (w 0xf9e176809b002a 0x2b841f981f30cb9 0x53c19088a1019e 0x138c61d88f50eba) (w 0x4e442b87cb0206 0x165c240883d0f52 0x26c49684c511c2 0x4c409383e704d6)) (q (w 0x77c0a7808e824f 0x230432d86f10a16 0x7cc5708a0083e7 0x9ac49684c5024e) (w 0x40c240883d07ce 0x49e09887cb0136 0x17dc0c741f38246 0x1b7c570418f824e))))) (q (q (q (w 0x20f4450826d019e 0x81412b80130bea 0x4c43e58103031e 0x7cc093813910ae) (w 0x63e0848734824f 0x23cc460890b0e55 0x39c02480da83e7 0x18242a1808081b7)) (q (w 0x1ce4488829908ca 0x17342e78693132e 0x1bf437886f30dea 0x1fe4165863f0a3e) (w 0x1f2c06784c511a2 0x352c135408181ce 0x95e16781270246 0x11343ba86c10875))) (q (q (w 0x1bf4358883d10da 0x1ea2167c8f30c7e 0x352c02a4321892a 0x23a21f3c09d024e) (w 0x49c04e8d4b128a 0x1b044f6843a87e7 0x2040be87808903 0x17a4460808f11e6)) (w 0x1f2a040c8a109ca 0x3218642 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967791960232),(7,1139516821147607199),(9,1581239),(11,1053922586415644778),(15,581898015011939406143068102770),(16,118210050777247),(19,14362787926),(20,1116978477884399644),(23,10552596076483100991519),(26,9150593984536695742522),(27,11843327642267988451354),(28,100067303481398),(30,123160135024784),(31,69288159443515199456957111334787563537),(32,307043889754699001630491598877),(36,963203791195364248658964037649),(37,4612194978517769224241),(39,111611974123661),(41,1116995523670524024),(42,1917143),(43,1117019163707097185),(44,117570471175457090184601610),(45,213862125977699),(46,69823362131476081516896302),(47,139102583791803),(48,2765606863080066585173327414180370484304232470),(54,19948973277228446670471174),(55,85837127663791151585116177),(56,1135012671697158205),(57,14020088496555383291949),(58,104576695600647841765367834),(60,8302030249098034733250),(62,29233222134314316329596799643072931737703702249482),(64,314457631400708298414177745206117317173303),(65,4125806661722910743014263376384913609589063714),(66,1589839392301080632),(67,282270278373146871828672757766),(69,94905288935630121780789279),(71,1117015867252408409),(72,1139547610627408053),(73,1292586425275572246),(81,139103657795805),(82,1139527816330846322),(83,71284395073523871631597069622498222102),(88,963870386419859479),(89,65289853400927223210492040),(90,96723216208178772049739824),(93,14429650968),(100,134702389682331),(102,8633940996796946661425),(104,83566574952471),(106,1062978719843835950),(109,47521929330456865675567448685990297617),(112,1058448726903808046),(115,67),(116,128652659474566),(118,116561924391106),(119,963870386419859607),(120,1139532216458084546),(121,1139531664017686696),(122,1425522),(124,134702188298408),(125,7159938205905548295122350609023005),(132,102816619552880),(133,1139534415481421978),(141,87421711728779),(143,8486511163792654278743),(145,1892466),(147,120406926319728),(160,981886983952629915),(161,123709286916290),(163,117269494288334069109948482),(167,1761394),(168,8080493645739030790198),(169,851282596369686643),(173,1013430326775996573),(174,777497377402035896648162828338),(177,139103993290967),(199,70729060353995972772184176),(202,262473513392659557448776220682),(203,15705260122),(204,2434136767347830231678982132613144),(205,70730646787499860863950945),(206,873792345753075846),(207,58639839069350577686233202),(208,124804368777350),(209,1139537714419007696),(210,14905419600110310195234),(211,873793445264703622),(212,873797843311214726),(215,4464621025927757307959),(217,8302021228702559617179),(218,7933045819780329840787),(219,76473229073769164979773555),(222,15237424986082553323551),(223,10847144907794660253702),(225,37782326473739374294351901),(230,8671005645374336917638),(232,106393515609144219029741656),(234,37783396492984790827851801),(235,9335065914029274144883),(236,8043618172539943247899),(238,874021033058849703535061688342),(239,2039922),(240,5821678020403071053908916688052250),(241,1121520016837673154),(244,36573843357968115437871126),(245,4543799548086983461991037931290711),(246,567633027192194490825643574447325862641686),(248,95668115996784),(249,74961665642062953262579768),(251,1013429226861772953),(253,11585073224685896048666),(256,11584848044704326213661),(257,1400651923061030938),(258,1425454),(259,1053937981860438154),(260,8634112172070593200299),(263,12618117929805699014681),(264,1414190210337841178),(265,626468692572330524061378207938),(266,9335110967620418420850),(267,1116998272919207993),(268,136355147202680),(269,995415927595483293),(270,1499250),(271,819738702582046743),(274,14564114486),(276,401447),(280,4612095881731566329887),(282,1099002567986659442),(288,284361177655804617240852458975203837999482091549876258),(289,102816485294234),(290,93468152569905),(291,105562780344367),(292,37783211917454912755327005),(294,123616834470152191827386402),(295,129208120270962),(296,14362820694),(298,2271877479334687806636249575604240),(299,120406389178480),(301,8670978641370235355280),(303,1117027411990839411),(304,1135041810500321395),(307,15705358442),(308,7158178972145177116786),(309,1917158),(312,833266547921461360),(313,11289920815357093109778),(314,36574249204354882658844697),(316,15705333875),(318,9150449853955188408377),(319,37783396492987538466070557),(320,837769598330101875),(321,819754100241612915),(322,56221839838157080735432850),(323,1441218405574606903),(325,1117016414861107254),(329,93695994163116321169399833),(330,14020088496554242416693),(331,15436824666),(332,11437526309087280939033),(334,15235178610),(335,8782838011740538888822141059792921),(337,9150449855604658192552),(338,75263934292251464387018867),(339,134705007009907),(340,1135036313881780394),(343,1441187618577784849),(348,138554237534427),(358,120410080821402),(359,337596499861737009791390647884081951113303),(360,1058472368484507787),(363,1859799),(365,1058469072432890000),(366,981886980864598043),(367,1053944579131260967),(368,3357676757270472679446),(369,1058448728715903022),(370,8043748796172604792967),(371,1117019165787865203),(372,9298217485518836818095),(373,1121502422705234089),(374,15436898419),(375,1040431580085157911),(376,1117027412326383731),(378,9335169523761758765171),(380,284755831075917288663650066470),(385,9335110967620351402099),(386,6899884020519922909338),(396,9335038905077705801922),(400,47758325821940379813298198),(401,123617277192009961460531234),(404,1135009371148263485),(406,1103511113872875695),(409,842272646657949843),(414,981871590654828571),(415,869293696008708231),(416,869295894897729693),(417,581900130816564151433211117614),(419,1013431426891784386),(420,11677196305),(422,106114953126063),(424,1035928528602734689),(425,15704752156),(433,1950154857059459128),(434,1134973634403524720),(435,8265105218154795892800),(436,123709286826178),(437,86747511944776467148570666),(438,65893357062023359596052636),(440,98967590625448),(442,19109802627395240610011181250073083938),(444,14794739153262386675778),(445,8670983144970735247554),(446,1013431426891710658),(447,76473745582604879591391420),(448,129207717494919),(449,130306356625602),(450,129207314694298),(451,1013430876934668482),(453,3394610782210705539094),(454,76473708729631534216478835),(455,1468229558448218118),(458,1013430327044579443),(459,10604134430),(462,1058466323519602882),(463,15436316700),(466,56220806500687744691011666),(467,11437733493362508881970),(472,2398346976348290105366),(473,26296534919090934823247901),(474,846816881224440323224990384150),(476,6936818044912748806259),(479,31905244877681586810489207680446119962),(482,1117016414861123641),(486,25577393817150391245302906748612830453105021763590),(487,4340886313113935682702609931264030),(490,100617058910266),(491,139103724642491),(492,66499000662538279307149450),(494,1053969871657287846),(495,128657491804298),(496,71031291804385585078034547),(497,8744810645413869043827),(498,9335043393282626437235),(499,986406527907815536),(500,129205167055002),(501,71636935409357371346247702),(502,127004197142558),(503,6899902032168378056819),(504,64987621918987124745617555),(505,1035948322832146544),(510,9334894774494520754291),(512,8080637785666051260531),(515,11812519982),(516,15101288653),(517,1855545175393894417),(519,3357577669831192469526),(521,2040042),(523,7158160955549053804682),(527,34760196392146288641253398),(528,1139531664957284466),(529,869297544567668850),(530,12470512453668838203410),(531,869297544567799922),(533,1666451723256750181),(535,581890458266250536891381235826),(537,1103484175300837491),(538,16912449643),(539,579410949122581451492041695324),(540,9150449851753615007760),(541,864793393506418749),(542,1425515),(543,2515308503280075556285756197109812),(546,433308333595606013040101122074),(547,16617236399593237087901235419493253126),(549,11843327641718031310870),(550,96723363845181756778397808),(551,9150404777269132648479),(552,9150593986729276547159),(553,8671005648673207345311),(554,109413152407687),(555,124807925784691),(559,5030592236878516348427212140724304),(564,1585320400987488281),(565,126035128903319903525101618),(566,37783396492990288788676637),(567,86446866914429972905386015),(568,106394807174004586700472407),(569,3579082731498519478298),(570,475425195892086690212183490585),(576,42041784854063390310818491015625572413),(583,3209985700644520189978),(584,15906218030),(585,1013416022721683479),(586,4611951758295274070038),(589,12766061183063787266077),(590,123707273224246),(591,74961296707196870690463775),(593,35063091916325800731099158),(594,12684992558),(595,120960977551507),(597,4543799557759496850596632258363447),(598,4464359791307088150553),(605,284752808613717738307371589654),(608,981870488190181403),(609,284745856294081232964065402906),(618,986394433817034909),(622,168796671290074395025922142542957067337753),(624,8265123215508995792923),(629,9150566931048664883227),(632,4464634540573453680695),(634,15637749806),(637,554652149554246349471216975898),(638,11843201539279130345503),(640,2332704912893443004169322554933273),(644,12765583798203610259485),(648,284752808613717738307371589657),(649,581900129672843494267743715462),(652,12617969311018801094687),(653,194620672491619),(655,4464634536726975143992),(656,34760196392146288641499161),(659,206716307021912),(663,136355079848104),(670,12027750053606685204486),(680,940872213031940002235445379123),(681,102815948292142),(684,1053962170780434567),(685,128108541313205),(686,1022419930287661190),(692,123314123386405015691821122),(701,693273021356469244245145993233),(702,824254950284402785),(707,2028471242300489109506482273075206),(708,130307833036972),(709,15705047104),(714,128657893761120),(719,129208119844999),(723,9298217465724473000070),(731,129207784300683),(733,118208171556999),(740,13872496542212319518776),(747,86871083188271),(752,8265123232005697019962),(786,14351864145614343323654),(787,126458200146054),(788,14499438098204019736582),(789,113643491624268673533354039),(790,14315123789751604543522),(791,2312442300355490579888528234397714),(792,14942159955973048975366),(793,15089733908562725388294),(795,3449143),(796,37783174906860530037088278),(797,3514655),(798,3547451),(799,1585333595798208599),(800,15235178663),(806,3449113),(807,3514649),(808,3547417),(812,3547421),(813,3383583),(816,7626953570371634206016490371997718),(817,3547423),(818,14499591230488700059682),(819,37783175050993312446734358),(822,3187043),(824,14352026281799475060742),(827,3350823),(829,138554170458236),(830,1116992773347090489),(832,32040223946946570214768650),(833,3186995),(834,14315123807345938333762),(836,37783211944481458322112560),(839,3579082725447916797974),(841,3547447),(842,2434136759790973803798492227059736),(844,3350841),(845,3383611),(846,3416379),(849,14020088512500852293692),(854,1008923974476628057),(856,3547457),(857,14647165200672710262850),(859,1058446529491361943),(861,14942313105852063088706),(862,15436611648),(863,15052993570294320398402),(864,1139531116342124698),(870,29319808829440772280672285),(873,80273610948720),(874,9150593972441799458873),(876,34760196396652087829258262),(877,3514711),(881,3383643),(882,2842911),(883,71031550081329411241730186),(884,3514715),(891,8265006121920630620221),(895,12618090910408166268950),(899,277331515939597768003812868140),(901,9335061411529963667552),(903,1917102),(904,5131994359914411246737367526473750),(905,1765467133854670854),(906,3416435),(911,12618090910408166268998),(913,16643981359),(914,1441187618846343197),(917,4464634536726975152184),(918,1135036313882026188),(922,8633918497494601515146),(924,3416445),(928,3383667),(932,37783396492985339442855992),(939,1135036313881764015),(940,1035907086716248113),(948,1135033565102694575),(954,36573585126071831024336951),(966,4464634531228745654297),(984,2039982),(985,11678236702),(1006,129207382007955),(1008,71031734548770148672823434),(1009,10551947485560401289245),(1010,123315045737123898500644930),(1011,12482723887),(1014,98967590600816),(1028,34760011924705551143452694),(1032,8043744286519219970071),(1036,4612122915974116933661),(1037,26296534905579585715617823),(1038,4464621025927824416824),(1039,1058448728716075162),(1041,37782510941179012280967216),(1042,1116998272918880313),(1065,4665414770292824302502204343287850),(1072,12618009843414642122777),(1075,9150296712868308394014),(1076,139102986346675),(1083,126458199761035),(1085,981871590655615111),(1086,4612172457769041354800),(1089,15436791947),(1091,981886983818403975),(1093,7084369466306188484638),(1098,76472048338016765945921694),(1100,12550856839),(1102,106394622747099001271402576),(1107,86445317383413737993273366),(1150,12214255663),(1151,1654985),(1152,1884334),(1153,2629919),(1154,2398346975798534291481),(1155,9150621011629736509529),(1156,16912449583),(1157,1117015863091658841),(1158,1288079525166702614),(1160,3449209),(1162,9150296712869919252510),(1163,3579064711049407315990),(1164,36574175471427282584936465),(1166,13872496542763753201752),(1167,8486484160886587252763),(1168,2892063),(1169,1540347076943732806),(1170,1589803107410591770),(1172,1035907085978312785),(1174,129207382008018),(1175,138554237116555),(1176,14430060679),(1178,129205167055014),(1179,1622097),(1180,981870488190722141),(1181,8080642281020952273055),(1182,10551947485560669921311),(1183,864776897878794299),(1184,11408883751),(1185,1585329197751664657),(1186,15435956331),(1187,1884267),(1189,106393515870361244291309648),(1191,15101116561),(1192,11437526296992653131814),(1194,2629947),(1195,4611978784842518511658),(1197,11409866798),(1198,37783396492990286909382681),(1199,1139513522008596634),(1202,3514721),(1209,2580767),(1210,8265136760946588352608),(1211,9150422813660022513722),(1215,14765744323),(1216,3383607),(1217,4464634531777360658488),(1218,238048629981232),(1219,111829881506892948957519927),(1224,3449175),(1225,11437499272096353927190),(1227,3383639),(1230,9298212975316300472413),(1232,9150593984536427307062),(1235,1139516821147631770),(1236,15436333086),(1237,4612208489316584456252),(1241,8043645193034236928064),(1243,3416411),(1245,1135036313882026131),(1246,123615100291544634567647238),(1247,12765664863547799822362),(1248,1035945575462789254),(1249,1884355),(1250,15704768542),(1252,8486484121853924925523),(1255,8486340029205837258813),(1257,1441220608355999797),(1259,1917031),(1260,12483747926),(1261,128658297012282),(1262,581900130890490747562029564038),(1263,117269494144196338226946082),(1265,1135030266030686301),(1267,138554371612844),(1269,15503851655),(1270,1139544861848379573),(1271,1441187618644942865),(1273,3039553),(1274,4612208495362153349176),(1275,4612208486566060326968),(1280,7651328086),(1281,7651246166),(1283,37783396492999085485949016),(1284,856757874586221213378177875990),(1286,9150422813657874776121),(1288,13872496542762679066649),(1289,9298275992726473170974),(1291,126453636219014),(1292,8053899350),(1295,9150449851754554531870),(1296,13959880839),(1297,702645112874147868),(1298,11806479223652350386231),(1299,1053944579131490442),(1300,37781330205429360616488985),(1301,1116976274834137143),(1302,1445688469694529562),(1303,4611978784841981575194),(1304,37783396492986988307603485),(1306,129207314866311),(1307,100615985512595),(1309,36574286205931623916429337),(1311,9150593954294085918775),(1312,15772377286),(1313,139102986379445),(1314,11585343440663337033754),(1315,284754017687192385712879280150),(1316,129205167063215),(1318,116009148301459),(1320,129207046324394),(1322,12618117929806504124441),(1323,122407096840658888262115334),(1327,12281839702),(1328,990912328639144083),(1334,34759975017706603835285526),(1335,11745444009),(1336,32039338462675541940060166),(1337,96218408771723),(1338,1053944579131490459),(1339,11585073225236054728730),(1340,1499310),(1341,1761454),(1343,14698438810),(1344,1499183),(1345,1693488162481840216),(1346,1040455769877454919),(1347,1139544860908855483),(1349,37783211921946417352228890),(1350,91819892490375),(1351,15503909066),(1352,111611101757579),(1354,120407194779795),(1355,105565264421008),(1357,7084401006900703273116),(1359,13872496542762007986201),(1362,708177872841491411419981119575),(1364,9335151503315867771035),(1366,128658296979510),(1367,1916975),(1368,120410617782426),(1369,1288077324264357913),(1373,139104597278893),(1374,1499200),(1377,3579064714900986707990),(1380,3247018808627060531226),(1381,1288061931101593622),(1383,3579082731499056414746),(1385,1139539913509396685),(1386,139103993348301),(1388,2066283061724846440470),(1389,13556654151),(1390,104579573292723340455665695),(1391,100615985512583),(1392,1288077325875011610),(1393,130307229155533),(1396,66196141802114400809312278),(1398,100617126207534),(1399,15436529718),(1401,86446239720618525666967639),(1404,12765561280205473407007),(1405,37782289463144991978414102),(1406,96217066455174),(1408,11437373169657520209951),(1410,4464580488581832212536),(1411,9150548933144977547322),(1412,1058469622188777682),(1421,111838699131638170830815282),(1423,34758794281953104282992662),(1424,1139544860908806301),(1425,7084401006901038776476),(1426,1035930730847658123),(1428,12618009843415447429145),(1429,13651113095330674655303),(1430,15704965174),(1432,15772377159),(1433,3579078226249758760989),(1435,1414215499172503594),(1436,136355146301553),(1440,1139516821147566234),(1446,470969905621178990970151087914569603039238),(1448,1884207),(1449,1058449279075868826),(1450,1441220604597854264),(1451,1441220604597854256),(1452,1139539913106481325),(1453,14462706746241732370438),(1455,842260551895662704),(1456,1058470170803527819),(1457,87421510426771),(1461,128658297323616),(1463,1035927981598785670),(1465,15772377296),(1470,134705946779861),(1475,127007553306825),(1481,1585333595798167632),(1482,663623),(1484,15503802503),(1485,8633760840166997958711),(1486,103366643761299),(1488,1053944578527281198),(1493,12765561280206010277919),(1494,2398346977998698528794),(1495,873796744135131270),(1498,873794544776331398),(1499,195),(1500,1441187618846277661),(1502,129207784661162),(1504,111829918476942290041921591),(1505,129204025663563),(1506,3394610782212584628246),(1507,11437499272096421175334),(1511,963870386017198219),(1513,963853890657984601),(1517,837756402579406875),(1519,12885426223),(1521,8634085150470546735193),(1527,102815008710679),(1529,102816082665626),(1531,8264857502583775559738),(1532,101716571013289),(1534,193527334838364),(1535,837765749569536138),(1536,1139539913509036205),(1538,65893320073950822701088906),(1542,118210050646163),(1545,1139544861848338604),(1548,96768365748270),(1549,127005338452103),(1550,1058470170803527855),(1558,8117274542246028476477),(1559,10603585566),(1561,106115422871725),(1563,9150404799260976144438),(1564,136355079921832),(1565,129207717552273),(1566,1117015867252736089),(1571,1139516820946280621),(1572,129205569708205),(1573,34760233285634986286137366),(1574,8634112174271495225478),(1576,58639839069350577686372486),(1579,120410617364573),(1583,8633913992795529773191),(1586,62871484833978003927744538),(1588,15772377289),(1590,6789226075725204021383),(1593,129208053055627),(1594,846818694760842776950768074774),(1598,8043492070650799120522),(1606,65893947393870761792094364),(1609,100617126535303),(1610,103367622207080622914215958),(1611,8486484144393913065499),(1613,106114751733806),(1617,124826055505240290765250582),(1620,11437499272096421175318),(1621,1053941280395296874),(1622,7158178974346951868550),(1623,15705358383),(1626,15436562490),(1627,1139516821147631786),(1630,16644915320),(1632,10551947470167238500377),(1634,2398324453952576544793),(1635,138553901154417),(1636,1292580927314640918),(1639,11437373169657520111647),(1640,15436873824),(1643,87421510426759),(1645,1441187618913443865),(1648,15705309280),(1649,11812552750),(1650,11409891374),(1653,15772377169),(1655,1917111),(1656,136354877866097),(1657,16644882552),(1660,8634116660276319305863),(1661,864759855448563771),(1662,11807033199947460124720),(1663,7651336278),(1664,8486466127797655748697),(1665,16913318012),(1666,15704997946),(1668,1441248099435028536),(1669,48059413533649632317866039),(1672,127005405601961),(1673,12765583798204147130397),(1674,11585118260681968443421),(1675,10551947467966604615705),(1676,7158178969948368552070),(1678,986395533261389980),(1683,129205167005742),(1685,309521584070549423609117614102),(1686,113643639274792352479641625),(1687,1008921229187940529),(1688,15101305030),(1689,26296313544650701335158813),(1690,34759827313132582266462237),(1691,34759827313132582266462234),(1692,1400667868462891030),(1693,12765664862997775466522),(1696,837732760126152755),(1697,7084369463005371957271),(1698,11806974655902626881592),(1699,2332739577330310856679650824142879),(1700,11806974655895244832814),(1701,129207314825370),(1702,1585335794821455960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2042f482cf1181 0x131442b832109ca 0x20f43e580cf097a 0xec2040c8a10bee) (w 0x12045ed886d104a 0x23d4360809113da 0x5943e580cf0102 0x17dc41e81530502)) (q (w 0x545d7826507e6 0x49c6a58007001a 0xf9c4508257013a 0x340e48a268103) (w 0x1c3a048c26b1a96 0x72609381539a96 0xb3e13582591a21 0x9dc0e48c330fda))) (q (q (w 0x2740938d4b0102 0xc8653787ec8393 0x23c0dac3910369 0x86c46081f30e56) (w 0x5413f87a902b6 0x13140938ab104ae 0xd9416385fd14c2 0x23ca0adc8f504ae)) (q (w 0xbfc30e815b0826 0xf8c13b883d0642 0x95c558827b1a96 0x2040e4886d024e) (w 0x49c0408bf3013a 0x49c04e8d4b0e1e 0x27440f87b0813b 0xb320adc413024e)))) (q (q (q (w 0x23a0e4c127002a 0x119c1c485e906d2 0x5420a842d0a32 0xfda13fc8a1019e) (w 0x2ff44604321868e 0xda626289650642 0x11941be815b011d 0x29841b483890726)) (q (w 0x1743e580cf04fe 0x54113830d03ea 0x20f44508257024e 0x1cd41c8c09d0db6) (w 0x540768459013a 0xf1c1e08127001a 0xc8404743e794c2 0x11941f385e90726))) (q (q (w 0x1f2c06786db002a 0xc8653088a1107a 0x9dc22c85e904bd 0xe241b443e7813a) (w 0xc8600a8a610642 0x11dc2f48387011d 0x105421684b30a32 0x1f2c36d80150642)) (q (w 0xc860e488a1107a 0xe440b282a718a1 0x298412b8015000e 0xda60938321149a) (w 0x29841b483e70e69 0xc840e483c7149a 0x72612b8127001a 0x63a190c4b30599))))) (q (q (q (q (w 0x33ba0c7c00d04f6 0x9ee0938015070a 0x1bc4460808f0a1d 0xfdc4cb83fb0286) (w 0x23842f4839304fe 0x3b413d883d0b26 0x1f2c21684310782 0xe14474809702ca)) (q (w 0xc8425f8127002a 0x54c13dc127002a 0xd7c1554153824e 0xd5c436835d069a) (w 0x8e42d7823f0b8a 0x9fe17b81ef0ace 0x229c4308b9508d1 0xaae45080b90876))) (q (q (w 0x1b040b58cfb11e9 0x1c54353827f0556 0x18ec36d89650d3a 0xadc348868d1302) (w 0x25451387810372 0x2e4071808d01a6 0x352c474800d02ca 0x9b40a9812704f6)) (q (w 0xada069c25710ae 0x1a7c31b827f85be 0x49c13d8d4b001a 0x95c42b826d02a6) (w 0x1a3413f42ab8172 0x49c13d8d4b001a 0x95c42b826d02a6 0x315c30b427f8172)))) (q (q (q (w 0x23d443683170ac6 0x215c6a588e90d82 0xaac17b827f0e72 0x21b418b825704da) (w 0x49c13d86c111ea 0x2fc31c427f90ae 0x20415082808557 0xb14155408184ae)) (q (w 0x9fc04f80ab0f02 0x1f2c42b825710da 0x23d4156808101a6 0x9fe093827b0d82) (w 0x193c0c286ad01f9 0x95c654869100aa 0x28413f88571a96 0x27c0558781017e))) (q (q (w 0x49c13d82ad0102 0xbaa050c0d30f96 0x23cc1a087ed02b2 0x1e0405082bd0596) (w 0x49c04f80af0156 0x9fc156808104f6 0x17d4077408182a6 0x9fc040826b02fa)) (q (w 0xab4093827b1a96 0x11c4479408181a6 0x23d437885e9097a 0x33c57084950cb6) (w 0x352c13585f51142 0x2f6c3d4885704da 0x9ec06987cb0102 0x20f2040c257024e)))))) (q (q (q (q (q (w 0x352c0a980810122 0x1352040c12704f6 0x13a41998261013a 0x298412b81270d82) (w 0x3e2048c27b0102 0x9ec6a5809d059e 0x2860408c33024e 0x2dc04f805501dd)) (q (w 0x63c281818b02f2 0x29840488ab11a96 0xc2419589a704f6 0x2ae04081270142) (w 0x2574057c5eb11e5 0x23ca05bc78101de 0x7242f4873d0d46 0x95c474859311c2))) (q (q (w 0x29842628d4b031e 0x269c47a830f04f6 0x20409380a10612 0x24ec06b80b681a7) (w 0x116c460809f01a6 0xc3c47a80ab09be 0x1ea40508309134e 0x63c53082570122)) (q (w 0x204093827b1a96 0x1abc2fa81c88123 0x352c0c7835504d6 0x21b413d81270102) (w 0x56c412409f8122 0xc2418782a7013e 0x352c0c78a6104ae 0x244040812704f6)))) (q (q (q (w 0x97c2f489448123 0x24404e827708b2 0x298412b8d4b11d2 0x1c3c093827b0102) (w 0x206093827b1a96 0x24656589730401 0x15a04ec44b0e49 0x5cc460409f8bee)) (q (w 0x1c2f6809f0143 0x20449c80a0813f 0x662050cb63023a 0x100c1ff80411462) (w 0x53c28683bf0836 0x22cc46887f901f6 0x20f43d4808110ae 0x106073886d1142))) (q (q (w 0x1d72055c4451201 0x10ec055804102de 0x40c07b817110da 0x2840038b5f10ae) (w 0x17d408e81731182 0x10604f88a116c6 0x912055c41d077d 0x2ac0ef40b783de)) (q (w 0x21b421d877511e6 0x1c5af81031166 0x474020883d0102 0x27c05081731182) (w 0x2b0a020c17116c6 0x1c9204fc8a117a6 0x215c21d810d145a 0x8745b781cd03de))))) (q (q (q (q (w 0x1ea443688f305aa 0x1c0b6817903be 0x1043c080811166 0x189a050c12304d6) (w 0x1b8c28483bb029e 0x77c485850b0de2 0x230413581cd10ae 0x230445989390f52)) (q (w 0x260c2628c2c8157 0x77c2e288f303e6 0x189c2b7804f046a 0x25407182c517a6) (w 0x5944368097011a 0x2ac08e816b02d2 0x87441e8b6f03f2 0x48c13580a11182))) (q (q (w 0x1043c08081000e 0x23649c850a809f 0xd62027c04f01e9 0xb1435886510af6) (w 0x1bfc20f886d0dba 0x28dc05c883d02d6 0x1e0404088b302ca 0x2f4c3ae811d0082)) (q (w 0x5a4020804f1142 0x28616289ee812f 0x25e04b816d1181 0x24e436c8bef0749) (w 0x1040bb88c10d5a 0x22cc02788a1083a 0x642055c0970102 0x228435681eb0026)))) (q (q (q (w 0x272069c0410102 0x5e443640d7858a 0x34a077c83d01ae 0x13c04b80ab02f2) (w 0x1a9c65188f281f3 0x81448080a10bd2 0x1740fa83048143 0x59404a86e7189a)) (q (w 0x3e443680a1044e 0x20f410f80ef10ae 0x3400a8007146e 0x22cc45080410f02) (w 0x34c3ae87a90102 0x25602780970156 0x28615680c301dd 0x18f41ab80b705f5))) (q (q (w 0x17dc31340b78d62 0x2dc37584b10776 0x20f4009886d0876 0x40c5af88570142) (w 0x1ea405580d3012a 0x1c450841d012e 0x1043c080811166 0x25e2fc8095809e)) (q (w 0x10ec162810d0985 0x5e40b6886d0f52 0x4740b240a190ae 0x25407187250f52) (w 0x1e0404b883d058a 0x10ec53b40ab8082 0x1a6c0b28103023a 0x38c43680ab0d4e))))))) (q (q (q (q (q (q (w 0x20f402782f3012a 0x259404640ab812e 0x17ac17e890b0d42 0x23042fa8b6f03de) (w 0x29ec45987a9021a 0x284055816b011b 0x22cc00382f304da 0x13c02087810102)) (q (w 0x10604b883d012a 0x215a027cc0d0129 0x9aa020c04f0082 0x28a2027c901039a) (w 0x6fa04ac85705ba 0x19d415a809793ae 0x73c4c0806514ae 0x241466d87ed0d4e))) (q (q (w 0xccc217830f066e 0x540038125033e 0x20445987f9001a 0x1e041628067040a) (w 0x60c3ae818510da 0x5fc10e883d01a2 0x28607380410f96 0x17143038477070d)) (q (w 0x2444479861f0157 0xc3c0ef84f9014a 0x330448288f50cbe 0x28442b82dd012a) (w 0x21b410e883d058a 0x540bf81850f02 0x1043e580811166 0x9d40bf8780812b)))) (q (q (q (w 0x228404a85ed11e6 0x1043e582dd0bf2 0x29e2050c0811166 0x1372050c0a10212) (w 0x26441e9846308f6 0x30432f8bc505c2 0x22cc468841d15e6 0x39c3c088570f96)) (q (w 0x34e38a8bc0816f 0x275a071c46f0409 0x17d447082ed0eae 0x2d4c57183e281df) (w 0x13e4092833b0c42 0x215c16e8b1e81f3 0x125c19982f081f7 0x49427c80f91642))) (q (q (w 0x1d74033820501de 0x21b416280fb0306 0x5fc0688781030a 0x1f2c04a80a1107a) (w 0x1f2077c0810082 0x18c35886630ca2 0x1f607386ff0dba 0x1a1426783bd1011)) (q (w 0x1941ef86250712 0x2acc237811511d2 0x23443fc807b001a 0x1043e580811166) (w 0x3514209410d81ce 0x23cc086865b0d4e 0x3ec03382051a56 0xb1403e848508f6))))) (q (q (q (q (w 0x61443681830eba 0x254050883d01a2 0x20445980410f96 0x5fc3c087f911a2) (w 0x23d2086c0ef1142 0x1f4086847701f2 0x81407d80ef1142 0x21b43ae82c500ce)) (q (w 0x1e0406881850306 0x254050883d02fe 0x20445988d10ff2 0x282203ec0410f96) (w 0x19744db88b3083a 0x13040b0865f1322 0x1043e5808100fa 0xab4003804e812b))) (q (q (w 0x2860c58780809f 0x13c07d82cb104a 0x20402087cb055a 0x25445085f50bfa) (w 0x13e04a88a1015e 0x734140814107e1 0x10a4056845d0bbe 0x5424c85f5070e)) (q (w 0x2041a480a3000e 0x3442fa80b9055a 0x1f2c02780cf1142 0x2ba04ac07d0082) (w 0x1da442b40af9462 0x228445988f5015e 0x9aa057c2ed019e 0x1d740f880af012a)))) (q (q (q (w 0x17d4040807d0f52 0x1f2c02780cf1142 0x13c06881890082 0x20f2027c0410f96) (w 0x23ca04ac04f0bf2 0x107412483650bda 0x22cc47a80951142 0x21b404087cb0f52)) (q (w 0x1f4027883d0026 0x1bc5dc40958082 0x81408483d50876 0x1e040c4875d0bae) (w 0x1bac06086b10cb2 0x1ea43e589bf0716 0x1be20e801310da 0xec0e081e70475))) (q (q (w 0x9c420680ad0202 0x6dc6008515070e 0x8142fb82ed04d6 0x1bc262800700ce) (w 0x1f4260804f107a 0x1d7405c80811166 0x1f2c06087810312 0xee04a80150082)) (q (w 0x197c4db89911411 0x107401d81610cba 0x2043e584c11166 0x20f452f804100fa) (w 0x19e10e803b809e 0xc9435382af0c5d 0x2b641d8865b051a 0x209406787e30766)))))) (q (q (q (q (q (w 0x1ec0ef8067107a 0x1ea445988d10ff2 0x1043e5807d0982 0x62c436803b0102) (w 0xec50081890eba 0x83c2a1829880df 0x23840ef88f300f7 0x18dc0a788a10246)) (q (w 0x20f468b865f1322 0x2563c088b30026 0x20f423a82c51a89 0x130407a826b043a) (w 0x345c32d86a710da 0x1e044598067107a 0x1f2c3d4806f012a 0x10403e803b0102))) (q (q (w 0x10fa033c03b0246 0x181c2858d4d051e 0x196c1d089110de2 0x2b2448b848f0cbe) (w 0x2094037c0cf15c2 0x1f6479883d11a2 0x18c2001c0e70005 0x39c319409581ce)) (q (w 0x2be07386b2815b 0x1aea060c0e706f1 0x39c34240ef81ce 0x3e607386be81eb) (w 0x18a2080c0e70c49 0x39c1ba410981ce 0x49e07389bc821b 0x1f920a0c0e70e0d)))) (q (q (q (w 0x39c02c415381ce 0x566073824080b3 0x111a043c0e7010d 0x39c2b4415b81ce) (w 0x1b6073806c831f 0x51a024c0e70091 0x39c1e6414781ce 0x646179825081cf)) (q (w 0x84a0ccc15f03b1 0x1f841f4407980f2 0x441e482cc833f 0x342fc8400836f) (w 0x21da006c21d0792 0x3600685f90bee 0x2a3c002805116dd 0x44166800d0792))) (q (q (w 0x29cc16641c98792 0x189c1fc80110a96 0x7261e480050392 0x7660678cc915c1) (w 0x79e4e280cf1659 0x1441e48a5118e5 0x7241028caf036e 0x4d40e487b283e3)) (q (w 0x48c0f84135836e 0x7e60e4870e83e7 0x213c463826d0929 0x2c24262868f0f3e) (w 0x76420a8319125a 0x4ec0958103019e 0xfec1fc838911fe 0x9c0f9813507ea))))) (q (q (q (q (w 0x15d41c1800d151e 0x6dc1e481f900a2 0x81447e801103e2 0x2772006c00d0392) (w 0x340d0800d0fba 0x40407a4051894e 0xacc2e4826f0257 0x6de21a88ee826b)) (q (w 0x220e4c2c70cc1 0x79611d828503ca 0x2ffc0f28c3b152d 0x4c0038935000a) (w 0x2bca0f8c1c70476 0x1c41b588530b1e 0x8f40f781890306 0x79454b8177047e))) (q (q (w 0x4c003800517fe 0xaec13285f70476 0x71c49a85f904a2 0x28c07941f383e2) (w 0x7940d682bb03e6 0x17dc003800517fe 0x290a079c1c7126a 0xcf45d641f38146)) (q (w 0x2af465a81830652 0x7c42fb80f303e6 0x7bc0098a9702ee 0x79411d823f047a) (w 0x71c49a800517fe 0x1cc469640f3800e 0x17b4506885b06c6 0x9440e3876f10ba)))) (q (q (q (w 0x7ce01788b683e3 0x1ebc20a84e50979 0x7e66968a55154a 0x7e4017c02f0eed) (w 0x584565810303e6 0x7e612880b9121a 0x1d943e78d2d0fa1 0x24442f6825103f2)) (q (w 0x1a9c355865b132e 0x8ec11f81f106b2 0x3cc07280eb01be 0xba0fcc1c7126a) (w 0x1a9c32d81f305aa 0x7bc18b8b57081e 0xb5447d402f8172 0x17b4433802f0f0e))) (q (q (w 0x37c11e81f103f2 0x8fc07980e501d6 0x2af40e389350476 0x2a5c54d8620805f) (w 0x7c61fc894f0ada 0x2eb445781170f8d 0x188405b830f0b1e 0x7c42b68149196a)) (q (w 0x28c55e83f91482 0x4c017860d0bee 0x8fc11e81ef0a0a 0x37c01880e50476) (w 0x24d407980eb04a2 0x1e02017c21d038e 0x4043e580bd02ce 0x10ec188862d00b2)))))))) (q (q (q (q (q (q (q (w 0xd3c3fc88d110ae 0xde01b8356816f 0x2f616280bf01f5 0x123c06fc5f504a1) (w 0xb7442b826d01cb 0x3ce022819481d7 0x2f43c0817b0875 0x17ac1284149869e)) (q (w 0x29dc350863b15c2 0x209416e88570292 0x92c3ae834f055a 0x29dc34d86a706aa) (w 0x52616e8857006e 0x9540f8c06300b1 0xb0c15f81490c5a 0x1a9c0b08355045a))) (q (q (w 0xdc350869b0c76 0x215c3fc88d114ee 0x5ec3ae414985ba 0x1fe40b0805900c6) (w 0x157c2cb80f280b3 0x1c5417e808311a2 0x18b402c865d0d3a 0x1fe446882c3058e)) (q (w 0x2f43c082dd04da 0xd3c21d83130622 0x215c2af8149062e 0xc7c108861680b3) (w 0x6c264815a83e7 0x3f4285850f0756 0x1a44327896501fe 0x2fc1598ad90086)))) (q (q (q (w 0x6c08a80e682b7 0x3fc0b0850b0a1e 0x2fc327863b12ca 0x13242d58ace8037) (w 0x4040608273022a 0x2a432286470d06 0xebc00e807f0892 0x1fe14780ff01fa)) (q (w 0x13241d48135010d 0x142c28781150046 0x194432d86fd02c2 0xad4147807f0c96) (w 0x1cbc3488a110c12 0x123405f815b0036 0x21e5db819c80ff 0x3472054c1b314fd))) (q (q (w 0x20f205fc97f09de 0x29144a840e79a82 0x56e13684ac826b 0x6ce53b8955050d) (w 0x7e60f78203178d 0x11c20d848b0255 0x344c285850d07a2 0x1334374896515f2)) (q (w 0xaf40dc82b0808f 0xc3c0f78361046e 0x1a443508a7705fa 0x2924102412b84da) (w 0x218c08b88448403 0x163c2fa88bc8407 0xa601487ae8427 0x1a5211ac04f0da5))))) (q (q (q (q (w 0x48c135423783a6 0x8f60be87a68477 0x17c4ce838b020e 0x1f24009883b019e) (w 0x22c411d841d02e2 0x8f2120c055113e 0x90442a8bc5099a 0x33c458823b083a)) (q (w 0x4c41d8055113e 0x162211dc1710f92 0x1a54623847f07d6 0x8bc0e98621040a) (w 0xadc1878291041a 0x1a7431b8a7705fa 0x123c32e865f057a 0xd3c46687f515c2))) (q (q (w 0x15444f80cf01ee 0x215413681710f92 0x8be11d80131076 0x1f2411781050479) (w 0x8da117c85502e2 0x7ec15b863f063a 0x1a7431b86f114ee 0x34d432e865f0cb6)) (q (w 0x13bc3d381051596 0x23343fa822f098a 0x227c06780f7069e 0x8ec0b887c900aa) (w 0x4c41d885504da 0x18fc18d823683f7 0x1bc453b81f3056e 0x196c34e87390c6e)))) (q (q (q (w 0x2b84247865d0cbe 0x3020f9c26d019e 0x1a5434b831f00e6 0xa4414a407385b2) (w 0x11e423e807380e6 0xadc31f850b03a6 0x1ce431b86f11952 0x9b432e865f0cb6)) (q (w 0x172c23c84a28183 0x8cc5d0422f8832 0x3434982b70372 0x33c23e850b0dfa) (w 0x4c41d8055113e 0x8de11d81710f92 0x8cc01180db00d9 0x1a4c4b282b70a1a))) (q (q (w 0x1d6a120c73f0e7a 0x143406d8187830e 0xadc06dc69112ca 0x90411b807303a6) (w 0x7cc08781130182 0x23bc117834f01ee 0x33c42a826d03f6 0x5c43e48055113e)) (q (w 0x1fd446680131076 0xadc011809480e7 0x1bf418f8693034a 0x18fc16482c10d46) (w 0x44c060824100e6 0xd3c07b81f3021e 0x9b40fd88ef045e 0x15444f80cf10aa)))))) (q (q (q (q (q (w 0x4c41d81710f92 0x2c02039c7f5119a 0x1fd4060807301b6 0x8bc07b834f119a) (w 0x215413681fb11de 0x1f24009883b019e 0x1ce02a889f02e2 0x141c1fb83890975)) (q (w 0x1240c340c187f6 0x23343fa847d01ea 0x20ec02a889f019e 0x1260b887c90026) (w 0x143c1d080250b0d 0x33c25d851901b7 0x259436d848f0086 0x1241368b010d22))) (q (q (w 0x1fd458086910c76 0x2154136822f119a 0x1f24009883b019e 0x135c02a889f02e2) (w 0x3d60fd88ef00e6 0x49c144834d0255 0x8cc01182d9040a 0x18ec31b82b703a6)) (q (w 0x63c34c80490cbe 0xd3c46687f508fe 0x2154136822f01ee 0x1f24009883b019e) (w 0x135c02a889f02e2 0x3d40fd88ef00e6 0x42433980968093 0xadc0e982330046)))) (q (q (q (w 0x36c23240978d22 0x25c36d89650a32 0x24c570810f0226 0x15444f80cf0092) (w 0x23343fa81710f92 0x4c41d885504da 0x7ec477807309ae 0x10dc474404981ea)) (q (w 0x12402f88ef0026 0x104c476407380aa 0x8f2039c073012f 0x23bc03980db89b2) (w 0x12602a804900be 0x311c55d847f1505 0x10840ef8cab11da 0x197c48884c50092))) (q (q (w 0x21540be87a71596 0x33c06d88ef00be 0x4c41d8055113e 0x2dba039c1710f92) (w 0x964091820918be 0x17c02480730356 0x4c02a80db11de 0x247447440738e1e)) (q (w 0x24441c781df11da 0xddc08486c30dea 0xc36884250882 0x119401287f50086) (w 0x198c57080890092 0x118c11d84a90dfa 0x1cc28586f1132e 0x1f24009883b019e))))) (q (q (q (q (w 0xe02a889f02e2 0xc23f81df11d9 0xe02a889f0092 0x23b428285eb17c5) (w 0x10e001877f091a 0x1f22024c5f504cd 0x40c098885502b6 0x2152039c4bd14c2)) (q (w 0x23bc54386931952 0x2ca40ea85c50dba 0x1dfc06182cb0f1a 0x226009883b0006) (w 0x1f2403084d90f4d 0x17c09b812d11de 0x40c00b81cb14ea 0x22420a84bd00e6))) (q (q (w 0x30c165800d0a0a 0x48c13c8049113e 0x1dfc021841311da 0x5e009883b0006) (w 0x131428581dd0a3d 0xb2c0218123002e 0x227c061841311da 0x20ec001877f0092)) (q (w 0x2a4200bc2670026 0x10e1ef83f9179e 0x76c0a3853b0ce1 0x18fc30483ab003a) (w 0x1bc439380ff0532 0x1b744cb86510d26 0xb2c061820f1586 0x32a408b806e803b)))) (q (q (q (w 0x1b3400d807f0d22 0x741c480430f92 0x23343fa80970596 0x30c00b88b1044e) (w 0x20ec001877f113e 0x23b200bc0550026 0x5c5f1848d0bd6 0x1c3c001877f0a0a)) (q (w 0x52c0a68a768007 0x1a34327869d01fa 0x23a200bcca90d22 0x6e001886b103a) (w 0x218c45c88191151 0x7d4102401d8f3a 0x12607787008087 0x1d2202ac6ff116d))) (q (q (w 0x80c13a405f862e 0xd9c14f406190c6 0x22a463a8d2b0dba 0x1ce0428d4c80df) (w 0x2a7c14d83ab087d 0x3fc2858d4d0a4e 0x1944378872701fa 0x218456186dd132e)) (q (w 0x3424102407f8186 0x1f603e8396810b 0x11ba044c2e90409 0x25e1028d451206) (w 0x1ee206dc3e90409 0xcf413a406180c2 0x127441887b5104e 0x1c7a030c0610026))))))) (q (q (q (q (q (q (w 0x10742e3810d1656 0x1bc43a089970996 0x72423140ef9a9a 0x3d648886371322) (w 0x81207bcc490409 0x25433a40fd983a 0x3d402a4095837e 0x26441da80559322)) (q (w 0x23c23f8b38824f 0x23640a3838a825b 0x11f4067841d022e 0x6444d0845108fe) (w 0x52e0d788b2828f 0x15e20a6c81d0f95 0x21e00a836f010e 0x1b4a0c3c0cf1325))) (q (q (w 0x33c4047418f8102 0x287c0a6419188fe 0x19720a6c7b90f9e 0x33c53641a583da) (w 0x72608487128357 0x1e7445b82c70765 0x12ac42d41dd9062 0x52c45b41ed904e)) (q (w 0x7ce18a81b28297 0x210447d831714ed 0xc5c0d941f590e2 0x9b416384fa83f7) (w 0xfda104c9a108fe 0x11fc0d5422f98ca 0x18ec49e80de846f 0x45c42081f50d42)))) (q (q (q (w 0xd62fa803483eb 0x3aa11dc47f01bd 0x3ae2fb883d104a 0x216c13e881d109d) (w 0x7c4486423d806a 0x18b4041871b0cc6 0xb0c072408384da 0xdc18983110106)) (q (w 0x9b408b853504a6 0x351c02d81468107 0x2314128841d0356 0x17d402dc84104da) (w 0x8f42c8858d0a6a 0x2d32072c5f701d6 0x18c06384c90dc6 0x29b408686f100ca))) (q (q (w 0x17d412889a11726 0x1b5421c87d7080a 0x8f408b8535058e 0x7c60d780de828f) (w 0x20ca120c74b0eaa 0x94410480cf1286 0x196c4b2890d0bea 0x94c1ac86a70d5e)) (q (w 0x45c0af81470482 0x5ec3c84147847a 0x9444d0841d1666 0xb1c33e86d50bea) (w 0x6ac40e883282f7 0x5ec2fa82510412 0x8f408b80e5028e 0x17dc0af80eb0b1a))))) (q (q (q (q (w 0x22a40f8883081cb 0x17dc07288b71166 0x23642c6808281cb 0x20e420885b1002) (w 0x62410b80d115b1 0x9b430680830ec2 0x216c42081f5022e 0xac24181c88107)) (q (w 0x146408a811108ce 0x107457080cf199e 0x26044cb85f504a2 0x94c1ac86a70cb6) (w 0x662068c7db0a6a 0x94420e81d90306 0x10441fb85f50712 0x209c13e80d10e9a))) (q (q (w 0x17dc07280eb0106 0x13440638a7081a3 0x1b8c01f890d1a76 0x18c35386a90cb6) (w 0x94418a8bb900ca 0x127412985f50f22 0x20c16384390fae 0x20e2c68591022e)) (q (w 0xfc69d84d114e1 0x1a9c35480c70dc6 0xd641d8806500c6 0x1d2c3c88253062a) (w 0x34dc08b87d7093a 0x163404185f504a2 0x30da01fc1170b22 0x107411781d90312)))) (q (q (q (w 0x17d44a782510712 0x34408b803f0822 0xfe07285f701d6 0x17d44c088111951) (w 0x22cc12983590d4e 0x60c0ee40639062 0x18c3a985f504a2 0x213445b8831058e)) (q (w 0xfe2fb80e5007e 0x123c32e860101a5 0x17d412881ab127a 0x2af4414806384da) (w 0x21c4422820310c6 0x215a01fc123007e 0x6bc2ca4065847a 0x2b605681528107))) (q (q (w 0x86a063c1030709 0x33c04887ad18d2 0x2e6402885f504a2 0x224442d884104da) (w 0x33c07a40d1878e 0x39663480f081a7 0x20f45038843105a 0x11fc31f86f501a6)) (q (w 0x3ae26285f504a2 0x3ac08acb9900a1 0x25d43cf40eb878e 0x9440678d330c72) (w 0x9b45cc80510bea 0x3ac42788330daa 0xfc1e385f701a2 0x2b6c56440d18246)))))) (q (q (q (q (q (w 0x33c5748103122e 0x20a42fa825108fe 0x34443288710bee 0x2aa2068c03f078e) (w 0xe1c25f83d916fa 0x341e380a909c6 0xdf41a38b8681d7 0x2a41e38115028f)) (q (w 0x3460af803f01a2 0x45627283c70229 0x2b646687f50159 0x6e45f847f0035) (w 0xb1c00d858d031d 0x1c3c1288cf9197a 0x3442fb8b2d0bea 0x3442c5803f001a))) (q (q (w 0x33c0498ae08037 0x5ee0688d0482a7 0x60c35380cd0169 0x8d41a989810b1a) (w 0xb1c67c8d351952 0x2cb40678cbd0e1e 0x342fa825102f6 0x6c06885f7007e)) (q (w 0x3442c5401b8246 0x290c15d401b8036 0xbf40dd80f2807f 0x2d64c0869b12a2) (w 0x32d2066c04d05f9 0x21a401f40f38036 0x2b3c05c84c503ca 0x94423f841d14da)))) (q (q (q (w 0xd442be85f9000e 0x7e411c403f822e 0x1a9c1ac823f0452 0x157c46888e1016a) (w 0xc4c1888901044e 0xa5c08b82c70366 0x1a6c09a40b584da 0x132407c41359302)) (q (w 0xd642d2824d0a1a 0x122c09a86a70de2 0x207446487f10912 0x6cc18880b50b1e) (w 0xfc577826d058e 0xa5c08b89011802 0x3cc6798cd105da 0x23c491403f8036))) (q (q (w 0x24c418c838904a2 0x2043698c691482 0x34ba05ac3c7001a 0xd445b98c9318d2) (w 0x57207cc2ed15a6 0x31a45b986dd0c7a 0x6d4078415d816a 0x28d450b80510862)) (q (w 0x20740d7890704a2 0x9b4163815d0b1e 0x240405f80f915de 0xbb45698cf3196a) (w 0xfc66883c7001a 0x6c135801b02be 0x22c2a88baa807f 0x1aa434d86e30e72))))) (q (q (q (q (w 0x65207cc3170d4e 0x11410589d305a6 0x2a2c07c89f7106a 0x45c265868903f6) (w 0x11611883170b8e 0x7bc3718add0af1 0x2d5c51780f98d4e 0x5ee4d5829682bb)) (q (w 0x9442fc8045052d 0x171c18b817b08fe 0xae2022c01b19e6 0x32d4681804505da) (w 0x334401f855f0036 0xfc33d80458036 0x11410c403f8036 0x66c102417b8036))) (q (q (w 0x11ac056418f995e 0x44c08783ad0196 0x17c31c89f70d52 0xb1c51281fb09e2) (w 0x171c0c78aad04da 0x276c01f831702f6 0x1145b5801b008a 0x6c679403f8036)) (q (w 0x2b60bf87a4808b 0x20f20bdc39d01d5 0x5fc0178781017a 0x32d4033893f142e) (w 0x2b540bd89010b6e 0x57c4e1826b05da 0x9442fc8aee817b 0x32d408b827502b6)))) (q (q (q (w 0x163c056877c831f 0x2b665a8315017a 0x1d641ab80f91759 0xec2c7877d0312) (w 0xbc2fc8a1704a2 0x63c05681b315de 0x16dc0bd8297022e 0x2404176815f15aa)) (q (w 0x340c1358cb51386 0x116022803f0036 0x2b608b815d13b1 0x1df405681890eb1) (w 0xec4dd858f052e 0x2bbc017892f142e 0x183417682c705aa 0x2b6135890119e6))) (q (q (w 0x1bb408b810509b5 0xeb40a080af0422 0x1a6c48886050b36 0x1a9c355852907b6) (w 0x2d544fb89f50886 0xc5c4a380ad00be 0x11467985c7196a 0x1af400d803f0a0a)) (q (w 0x1b043cf403f8036 0x33ac5c940458216 0x2be204817a815b 0x2f649f858f139d) (w 0x9440c881af00f9 0x33cc0af8cd1029e 0x45c00d8aef007e 0x294055407d81e6))))))))) (q (q (q (q (q (q (q (q (w 0xc3c05e89110c3e 0x33c57083b10cbe 0x1f4051814f04a2 0x270c5778117058e) (w 0x3cc679821d052e 0x6c681801b007e 0x6bc10e8aee80fb 0x2b43788997016a)) (q (w 0x85412880af19a2 0x33cc0af80bf04d6 0x340c01f807d0036 0x53c128407d8036) (w 0x2bbc1638afb019e 0x6c14b8cf3043a 0x29603e80f3007e 0x2ae0b0810315d1))) (q (q (w 0x53c12880c715c1 0x2bbc51286a70cb6 0x270c1358cf3043a 0x6c079807d014a) (w 0x6c35e403f807e 0x2f0c30b403f807e 0x64c04a407d895e 0x32a408782b703a6)) (q (w 0x2484055409584da 0x6340c5849e814b 0x2d60098b2c8157 0x1e4418c846d1085) (w 0xe6c0a8813d0136 0xf1c520838518d2 0x20b442089a1016a 0x1414006815f0026)))) (q (q (q (w 0x33e40408bb48137 0x34001843d0b1a 0x131434740b5976e 0xe6c1fd810300a2) (w 0xf1c5208b73070a 0x26c0678bb7016a 0x51c496409b84a2 0x118c20a8b2d078e)) (q (w 0x1e44565865f1322 0x62c14582ef186e 0x57c009882d1066 0x2fe5cd88ec816b) (w 0x10f42c68cf90469 0x2fe006818b017e 0x105402281850051 0x61c34886db0a32))) (q (q (w 0x40c3878a270372 0x33c0068ae11596 0x32a2022cce1016a 0x11432f8637017e) (w 0x338412880b5019e 0x121c3b140458136 0x1a4431d8acb0f5a 0x61451381b9030e)) (q (w 0x114055818b040a 0x2d4067800d19c2 0x3452022c2510136 0x1974463879f0d3a) (w 0x2b840a380f10436 0x31a41cd810300a2 0xf1c5db8a41070a 0x26c05a826d008a))))) (q (q (q (q (w 0x292022c12304a2 0x26e1e380ad08fe 0x213c0a3818507b1 0x57c68283c70136) (w 0x209c0678849001a 0x11442d82510026 0x25944a140458bea 0x44c04a806d0d22)) (q (w 0x34e415b406d821e 0x1e42011c023004a 0x29b459980b102fa 0x4c4d08831083a) (w 0x23ca012c50502be 0x2b8204ac8b3046e 0x8c3f5809300da 0x8e13680cf0356))) (q (q (w 0x8c228847f00b5 0x9404a858d0b22 0x17d4282801304a2 0x1d32011c0450a6a) (w 0x14640c089970816 0x57c12881ed083a 0x4c413884d0a0a 0x8c01a88570bea)) (q (w 0x8e0918505008a 0x215c479815b0141 0x4c460883d05ba 0x8142c88023008a) (w 0x62c3b640258246 0x20cc2fa825100c2 0xd6009834f1082 0x341465e811700c5)))) (q (q (q (w 0x6140cc405b832e 0x62c3bb815b00c3 0x122031c8b71152 0x149428d83d30886) (w 0x351c1708bc50746 0x45c20e81ab03b2 0x37c13680cf00c6 0x157c01282270a6a)) (q (w 0x57c011803500b6 0x13e430f4025808a 0x6642e2885d068a 0x1dbc13a8a3b03aa) (w 0x17d4128841d0316 0x9442d884d109e 0x57c0228023006a 0x70a011c5e90246))) (q (q (w 0xc45f402589a6 0xfe422a8b6e8007 0x116011826a806b 0x45c4e18385052d) (w 0x12602280230206 0x28d44f384e700a1 0x2b841288b730706 0x7bc17e86a10c76)) (q (w 0xbb413685710af2 0x33c04d405b878e 0x77c679814f04a2 0x2bbc4e18c4900b6) (w 0x1bc2031c0130046 0x15e428683bb037a 0xbf412e81ef1252 0x133402386a10256)))))) (q (q (q (q (q (w 0x314065817d0f4a 0x232413682ed19a2 0x56c2c7877d0fe2 0x4c57785eb19e6) (w 0x19940008b5a80db 0xbf415b820d032a 0xb0434e863714ee 0x2b6432e865f0592)) (q (w 0x23243f8806d02c2 0x9b4113855f0b1e 0x17ac679801315de 0x15e424d87a88003) (w 0x26dc17e81ef02fa 0x2dba036c26d0d3a 0xbf41fb81ef0732 0x11c28686a107f6))) (q (q (w 0x1bcc0be87a91272 0xa5c06280cb00da 0x23443fc826d05da 0x17ac679815b0f02) (w 0x1972023c01315de 0x1e04023816100da 0x17ac679815b0002 0x2bbc176829719a2)) (q (w 0x33434040018026 0x2f1434e852507a6 0x11e423e8d4705c2 0x2b840d5841d0cba) (w 0x9b40008251019e 0x4c57782270abe 0x1246688063052e 0x54a000c023008a)))) (q (q (q (w 0x77c0a782510322 0x1246688aef0002 0x8c48080230026 0x3b400f89c08003) (w 0x7e5db8c691482 0x32d2022c385123d 0x600080478046 0x1cb200fc409003d)) (q (w 0xf1c2b880eb15c6 0xa941bd82e68093 0x4c1e380a90092 0x8c176800102be) (w 0x2bbc24980008093 0x2031c0230026 0x12b4679406d8316 0x25603080008127))) (q (q (w 0x2ec04a85eb0125 0x8c024806d04da 0xe8c3404093808e 0x10ac1e9804d0886) (w 0xb845e281d905fa 0x6ac20e869d0e2a 0x1840b082970cba 0x4136809304a2)) (q (w 0x12401180470abe 0x8c0098aef00c6 0x8c0af801e8093 0x7e0008049029e) (w 0x57c009818b0161 0x1ec3c040018002 0x19dc362404d8b1e 0xebc0ed853d037e))))) (q (q (q (q (w 0x83c07f86090056 0x1df468082990596 0x193431b8991009a 0x33cc49e865f1222) (w 0x1b45778251052e 0x53c0ef801f0002 0x11c0118013044e 0x601189010092)) (q (w 0xdcc0058011010d 0x8c000826a803f 0x8e01e80508003 0x14423f84c5140d) (w 0x17d42cf87cf04a2 0x16443e382050bd2 0x41cb87cb0b1e 0xe2015c7d1078e))) (q (q (w 0x394028403d8026 0x42c787c71732 0x1f2c3e1802b078e 0x6041e7402b8002) (w 0x11fc599878902fa 0x17a412887cf083a 0x43db80130bea 0xac3e0858f0f8e)) (q (w 0xae00087c30f96 0x96a023c16305cd 0x1261e385eb0606 0x11c2fa830305b5) (w 0x8a030c0130092 0xae417683c71732 0xac011c17500c2 0x17d4086825080c3)))) (q (q (q (w 0x32d442685e112ee 0x742031c55f0fb6 0x241c64b81ef124a 0x4c17285f516de) (w 0x1ddc165829280db 0x344c3b1407b916e 0x1b8c03d841d1652 0x1bf43788693132e)) (q (w 0x1b41288c3d03a2 0x163c102806304da 0x5ac0ba81710b22 0x944172808c80c7) (w 0x215c073890b03d6 0x5ac0b8801300c6 0x1df4494852080c7 0x163c5e983a480db))) (q (q (w 0xa5c128841d00da 0x5c403185e90bd6 0xac030816b02ea 0x28fc061806e80c3) (w 0x17a41288c3d118a 0x4c1a78cd10426 0x8c0b887791182 0x8e5db802b00c2)) (q (w 0xae01180011389 0x942030ccf90da5 0x17a448585f503d6 0x16340208061001a) (w 0xc009870f128e 0xac0b581710046 0x1eb451189188047 0xae3a287630f4a))))))) (q (q (q (q (q (q (w 0xa5a031cb3110c1 0xe2403183f90936 0x1bc456189970dc6 0x24a43be889d0186) (w 0xae61e858f0056 0x1bf42a186930531 0x18e3c0850f013e 0xfec5108b731809)) (q (w 0x238410f86d300c6 0x94461e802b0082 0x77c4418cf3196a 0x5d40b58123029e) (w 0x4009839702e2 0x48c668402b8046 0x48c13580230056 0x44d440238046))) (q (q (w 0xf62015c02302f2 0xf1c0a383c7001a 0x1402036c18500c7 0x9440588915002e) (w 0x1d9416587b70026 0xcf42fa80010f9e 0x6143c4806d0f82 0xac01183ed0316)) (q (w 0x44e280010f6e 0x1b60e082048057 0x812037c1ff0409 0x72c102407b838e) (w 0x2361138206810f 0x812049c1fd0409 0x2dbc1024095838a 0x27e5da82048137)))) (q (q (q (w 0x812050c33f0409 0x2fe410240a597fe 0x2ae49a82048153 0x81205ac4170409) (w 0x24bc10240bb98da 0x3162898204817f 0x812063c2270e69 0xe410240098012)) (q (w 0x32e60082048073 0x812066c5b70409 0x1adc10240df9836 0x39e0cf820481cb) (w 0x812075c32d0409 0x2c9410240ed8b3e 0x3ce3ab820481e3 0x81207cc1d70409))) (q (q (w 0x3464102405380a6 0x416168820481ff 0x812087cafd0409 0x3c10240218042) (w 0x44e1b18204801f 0x812095c1cd0409 0x794102413d88a6 0xbe01782048283)) (q (w 0x81201ec03d0409 0xd4102406180c2 0x4d609a8204806b 0x181a0a8ca131781) (w 0x261c12741538e62 0x23f401e415b8a2e 0x4c000803d8f6a 0x17a401540238046))))) (q (q (q (q (w 0x43e5858f0f8e 0xf45db802302f2 0x26a2000c0130002 0x1af2009c001007e) (w 0x13401340238002 0x16ec66b8981132e 0x6cc1aa81030d4e 0x143a015c2c7055a)) (q (w 0xcc0b389371216 0x1bc41ac823f080e 0x6ec05b40338d4e 0x4d44a88ca90232) (w 0x2f418980331302 0x10450b80190056 0x9b416380010b1e 0x6ca00ccb5119a2))) (q (q (w 0x5940b38103017a 0x2074013890701ba 0x41400c88e1035e 0x32d45a88cd1052e) (w 0xb1c00982ad0002 0xab402380230033 0x53c013403399e6 0x248a01ec2ad035e)) (q (w 0x1bc418c8389132e 0xf1c0568c691482 0x59c026404788fe 0x1c9c05e8693132e) (w 0x43158b050e62 0x221c66b40b7858e 0x14e403f878102ce 0x23c02388b3016e)))) (q (q (q (w 0x238450b814f004e 0xcc668803d0082 0x8c1638cb5176e 0x2d4400982ad020a) (w 0xae400c403399e6 0x66019802305da 0x1abc14b89650159 0x11fc22688f500e6)) (q (w 0x32d401182c7035e 0x400c814f004e 0x33cc66882ad0066 0xd40f78b368033) (w 0x132019c3c7070a 0x1a9c5008981132e 0x1ea449f87250056 0x163c0208a1702da))) (q (q (w 0x1af416382ad020a 0x250414c402b82e6 0x6cc17d8a0303de 0x260434d8033192e) (w 0x5b44e782870d4e 0x1af40b9802b0efa 0x32d400f82ad0002 0x33cc5a880130032)) (q (w 0x123c08180448033 0x13bc08184be8057 0x32c00f83c700b6 0x6940b0403385da) (w 0xcc48f88af1392 0x17ac01380cf0f4a 0x3ea01ec2ad0032 0x163c3d4803300b2)))))) (q (q (q (q (q (w 0x9b40678091007a 0x642f58027196a 0x77c00c4033855a 0xce01189a90066) (w 0x12401ecc97006d 0x59c05e816f0eb2 0x32d400c803303be 0x1162c780010d7a)) (q (w 0x290436d89c91651 0x144465483890d22 0x1df408f82c50186 0x9c0ef858f008a) (w 0x334415680190bd6 0x11600086bd196a 0x335c0b78049110d 0xa5a024c1df02ce))) (q (q (w 0xe2429f8a411896 0x1ab410f82c50a22 0x238450b80490f02 0x1af413680450082) (w 0x77c0828001196a 0x6401985eb004e 0x782019cb51055a 0x26a414b893d022e)) (q (w 0x32d401980a3015e 0x182a022c2ad004e 0x5b4591834b0ab6 0xe1c20685db008a) (w 0x2b540f1851506fe 0x6400080a30bd6 0xbb4065801f0066 0xce5a8801903be)))) (q (q (q (w 0x642fe802b1431 0xae4d489c304da 0x255c0a481ef1779 0xac2c788f5062e) (w 0x32d413682ed0066 0xae4d480010d7a 0x247c265804b006d 0x1af418b858f052e)) (q (w 0xae402c8cc70002 0x334435e89a90056 0x32d417680330002 0x21f42ce88228057) (w 0x239c18b84cb0096 0x51466b40458b1e 0x342c162878102ce 0x11447a8041142e))) (q (q (w 0x334435e82b9052e 0x465a802b020a 0x2d441768033055a 0x163c04588e68057) (w 0x2b6432e80590d3a 0x45c136803302c2 0x17ac0134045852e 0xae44d48045019e)) (q (w 0x641768033055a 0xf2022ccb50046 0x1ea201ec58f0eb2 0x5dc01e88f5004a) (w 0x5b414b8071083a 0x415c85eb004e 0x6401582ed0066 0x9b402282ad0046))))) (q (q (q (q (w 0x6600c81df196a 0x2112011c4fd06a9 0x532012c00100ca 0xae3e787c308fe) (w 0xac08781310709 0x7c5cc85f5004e 0x107a019c00d078e 0x85c3b88d430182)) (q (w 0x11fc08689b302ce 0x1f7c438886510c6 0x2f3c08d403d855a 0x32a40538690808b) (w 0x10408e81650172 0x30f4022810f02d2 0xab40138167042e 0x52c454404981da))) (q (q (w 0xc542d280368097 0x23c3d684eb08be 0x12c20e80010476 0x1eb201bc2ad004e) (w 0xdc1d28b33035e 0xab4013804b083a 0x1e7c27081f2806f 0x12401bc037118a)) (q (w 0x157c013802b007a 0x34401280330a6a 0x17d400082ad0032 0x17d400c40258032) (w 0x245405887108067 0x1f3c01384f902fe 0x5444f98a24807b 0x1f0420e803d0fa2)))) (q (q (q (w 0x1f3c1568027022a 0xcf40f98788807b 0x1edc3dc803d00c6 0x6406887cf1116) (w 0xab401980250002 0x3b40a38050807b 0x1aac67e4049878e 0x30c3a6805504a6)) (q (w 0x5cc583876f02ee 0x21141568033004e 0xf402488570002 0x291a025c019004a) (w 0x1242438863002e 0xf143b88d430f2a 0x9c438817302da 0x30c06b4017855a))) (q (q (w 0x7ca026c7770f3a 0x30c0b287630206 0x1b6c64a40518172 0x32a404e86910ec6) (w 0x1360b9804d00a2 0x5cc04e80c30f09 0x1360b6804d0f5a 0x12402681731455)) (q (w 0x6401e804b002e 0xcc01380250002 0x540874017855a 0x2e00b800b0022) (w 0x2f7c00540118fce 0x6e454240158002 0x2544230815b0c56 0x26044cb87411222)))))))) (q (q (q (q (w 0xbe200bc6a70d56 0x277c336851b0456 0x5c14383590622 0x9b429a855f083a) (w 0x11c4594017858e 0x23c02f88f5002e 0x23444608033004e 0xab416385910ff2)) (q (w 0x5400880190016 0x87a00bc00b0e46 0x5b43d4809d02e6 0x9c2c882c7055a) (w 0x2c61782ad0bea 0x44000801901a2 0x2c3918015002e 0x461e384008017))) (q (q (w 0x2a00ac1590a19 0x2e00c8123003e 0x1bc439b801506ad 0x17a400c40158d4e) (w 0x5e135800b8016 0x6600580010b15 0x3401b81670089 0x3414041804100c2)) (q (w 0x400d89c5197a 0x5c00585f5004e 0x5b41a9401f855a 0x9c3bf80c301ae) (w 0x1141a94025855a 0x1e0410f806101ae 0x5cc012858d009e 0x17d44e28027003e)))) (q (q (q (w 0x5c15680010036 0x17a40058d050032 0x5fc3bf4019802e 0x7e2f4803e8037) (w 0x2e0058aaf0031 0x2e0058123002d 0x1ec05d8a430281 0x47430f810f0866)) (q (w 0x5e0b2815502ae 0x2dcc313807715d9 0x334200cc3c705b6 0x64012c88700ae) (w 0x2b5406585f9002e 0x3940b282ed019a 0x5e009800b0072 0x50200cc00b15dd))) (q (w 0x1ec57680a5152e 0x40b4811d021e 0x3940b2802502ca 0xae44d480bf0032) (w 0xbb4000803f002e 0x1784d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,128657894416490),(4,98967590600750),(5,1523767),(6,1794187),(7,1139516821147476014),(8,8670956120619963531379),(9,136354878406814),(10,37635061093974723831705187140761852841602543116322),(11,9150621011632018317358),(12,15436562614),(13,1053966018399780888),(14,623989487689375270816709279792),(15,127006479433759),(16,118210050646062),(17,26296534923594534450774047),(19,14362787926),(20,1135043456009134108),(21,74961665822243225328082974),(23,1058469619772219438),(26,1035938977184825390),(28,100066228879406),(29,123704924070000),(31,136352328269855),(32,10671513712),(33,102815948431406),(41,1116995523334570030),(46,69823362131476081516896302),(51,15100698736),(54,100616656707630),(55,129205167022126),(58,104576695600647841765367834),(60,76473229073770266035413186),(62,7708172374925484602595248007774234),(64,14698045552),(65,70730425133798511757238327),(66,1441245343609454638),(67,127004801294382),(68,9298217485518836817966),(70,1053936882281431087),(71,1117015867252408409),(73,102815813951534),(74,127004935774254),(75,581888338956221946707763904543),(77,1035927981262946350),(79,873778601320824878),(80,869293696008380462),(84,101716235460654),(85,129205166981166),(88,963870386419859479),(89,65289853400927223210492040),(90,7158160946752423804974),(94,69520319015320778973880379),(98,581900129672843482721797849134),(99,8633918497493259206703),(100,134702389682331),(101,1139539913509019694),(102,129207784005678),(105,1042382087327481035551121268767),(106,1062978719843835950),(109,129205166882862),(111,127005002620974),(112,1058448726903808046),(113,86446866914381592246206495),(114,1058446528417554478),(115,8670866033784344625198),(116,128652659474566),(117,1103511113872875566),(119,2535600816706494325583344736854050),(120,1035930730847363118),(121,1135036313881763886),(122,1042382087327481035551121268758),(123,129205569691694),(124,9335065914029139451950),(126,1058470170803527726),(127,7158178967747667476526),(128,1751918947952836614),(130,1058472368484212782),(132,1769933346462318598),(133,1139534415481421978),(134,2332739578539458082276755523690530),(135,80273610948654),(137,1950149902479065134),(145,1892466),(147,69955653855569445169670854628402978838),(149,8671005645374336581678),(150,74962034901257475687391319),(158,8671005648673207214126),(161,123709286916290),(167,1761394),(169,1945621567262883896),(203,15705260122),(206,873792345753075846),(208,124804368777350),(209,1139537714419007696),(211,873793445264703622),(212,873797843311214726),(219,16913350780),(239,2039922),(243,1053942378966736919),(244,36573843357968115437871126),(251,1013429226861772953),(256,129205167063086),(267,1116998272919207993),(268,136355147202680),(270,1499250),(271,819738702582046743),(274,14564114486),(289,102816485294234),(291,105562780344367),(292,37783211917454912755327005),(296,14362820694),(308,7158178972145177116786),(309,1917158),(316,15705333875),(321,819754100241612915),(331,15436824666),(334,15235178610),(337,9150449855604658192552),(340,1135036313881780394),(348,138554237534427),(363,1859799),(369,1058448728715903022),(371,1117019165787865203),(374,15436898419),(378,9335169523761758765171),(401,123617277192009961460531234),(417,581900130816564151433211117614),(424,1035928528602734689),(425,15704752156),(435,8265105218154795892800),(438,65893357062023359596052636),(440,98967590625448),(448,129207717494919),(453,3394610782210705539094),(454,76473708729631534216478835),(455,1468229558448218118),(458,1013430327044579443),(463,15436316700),(467,11437733493362508881970),(472,2398346976348290105366),(476,6936818044912748806259),(491,139103724642491),(494,1053969871657287846),(495,128657491804298),(496,71031291804385585078034547),(497,8744810645413869043827),(498,9335043393282626437235),(503,6899902032168378056819),(510,9334894774494520754291),(515,11812519982),(527,34760196392146288641253398),(529,869297544567668850),(531,869297544567799922),(551,9150404777269132648479),(555,124807925784691),(569,3579082731498519478298),(584,15906218030),(594,12684992558),(608,981870488190181403),(632,4464634540573453680695),(634,15637749806),(663,136355079848104),(681,102815948292142),(684,1053962170780434567),(686,1022419930287661190),(709,15705047104),(723,9298217465724473000070),(733,118208171556999),(747,86871083188271),(787,126458200146054),(790,14315123789751604543522),(800,15235178663),(813,3383583),(819,37783175050993312446734358),(856,3547457),(862,15436611648),(870,29319808829440772280672285),(876,34760196396652087829258262),(881,3383643),(882,2842911),(891,8265006121920630620221),(901,9335061411529963667552),(924,3416445),(940,1035907086716248113),(1037,26296534905579585715617823),(1042,1116998272918880313),(1085,981871590655615111),(1098,76472048338016765945921694),(1100,12550856839),(1156,16912449583),(1180,981870488190722141),(1189,106393515870361244291309648),(1197,11409866798),(1199,1139513522008596634),(1216,3383607),(1218,238048629981232),(1227,3383639),(1236,15436333086),(1243,3416411),(1250,15704768542),(1265,1135030266030686301),(1269,15503851655),(1274,4612208495362153349176),(1307,100615985512595),(1311,9150593954294085918775),(1312,15772377286),(1344,1499183),(1350,91819892490375),(1354,120407194779795),(1367,1916975),(1391,100615985512583),(1392,1288077325875011610),(1399,15436529718),(1421,111838699131638170830815282),(1424,1139544860908806301),(1430,15704965174),(1440,1139516821147566234),(1448,1884207),(1452,1139539913106481325),(1455,842260551895662704),(1456,1058470170803527819),(1461,128658297323616),(1486,103366643761299),(1499,195),(1519,12885426223),(1531,8264857502583775559738),(1545,1139544861848338604),(1548,96768365748270),(1559,10603585566),(1564,136355079921832),(1574,8634112174271495225478),(1593,129208053055627),(1598,8043492070650799120522),(1606,65893947393870761792094364),(1613,106114751733806),(1622,7158178974346951868550),(1626,15436562490),(1627,1139516821147631786),(1630,16644915320),(1634,2398324453952576544793),(1648,15705309280),(1649,11812552750),(1650,11409891374),(1662,11807033199947460124720),(1663,7651336278),(1665,16913318012),(1683,129205167005742),(1685,309521584070549423609117614102),(1688,15101305030),(1693,12765664862997775466522),(1700,11806974655895244832814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xfc005821d0f69 0xe2012c0170002 0x5c0058025043a 0x2c2fb87b4802f) (w 0x9600b8001007e 0x942fb800b0071 0x642f68017802e 0x2d454a809e804b)) (q (w 0x92019cbb7001a 0x4a00bc0170bd2 0x1baa009c0190bda 0xec69d8759130a) (w 0x31cc313810f0776 0xa5c05e85f904a2 0xcc0008cb50d7a 0x5c0bb816d005e))) (q (q (w 0x6407281650206 0x9ac00c821d0026 0x400f87b48027 0x2c01c800b0026) (w 0x2d44000c0130bee 0x20f42c880008027 0x17dc00940018016 0x2e17980018002)) (q (w 0xf92009c12b0001 0x2d0465b8099096e 0xf1c01a40178002 0x228200cc00100de) (w 0x53c3e58825012e 0x7e000834f107a 0x3f4176821d0031 0x200cc001078e)))) (q (q (q (w 0x9dc000402581b6 0xde19580008067 0x201dc3350001 0x9a4000403d80de) (w 0x11609d8000807f 0x2023c1390001 0x4cc0004049826e 0x13609480008097)) (q (w 0x2027c1210001 0xcbc0004051825e 0x15e092800080ab 0x202cc3070001) (w 0xcec000405b8612 0x186186800080bf 0x2021c0430001 0xcc400040638126))) (q (q (w 0x1be17f800080cb 0x2038c3390001 0x2d6400040738602 0x1fe5ce800080f7) (w 0x2005c00b17ed 0x2ac000408b8616 0x24e2a980008123 0x204ccc8d0001)) (q (w 0x314000409d8e16 0x28e2ae8000813f 0x2052cb5f0001 0x2d8400040a7818e) (w 0x2b61b680008157 0x2057c3b90001 0xb8c00040b58686 0x2ee06a8000816f))))) (q (q (q (q (w 0x205ec2010001 0x352400040bf9a4e 0x30e1f080008183 0x2062c3e30001) (w 0x3f400040c787de 0x35644a800081a3 0x206bc3fd0001 0x2c8400040db81ce)) (q (w 0x396211800081bb 0x2073c4270001 0x3c400040eb81d6 0x3c6079800081db) (w 0x2044c0890001 0x38400040f39132 0x3e607c800081c3 0x207dc2430001))) (q (q (w 0x3fc000405380a6 0x86010800081fb 0x202ec05d0001 0xf5c000400f801e) (w 0x456656800081ff 0x208bc3670001 0x38c0004119827a 0x46e4af800081c7)) (q (w 0x22000c0970001 0x3ec049809799ca 0x3ee00c826a8127 0x3cc10c835116d5) (w 0x47e012826a823b 0x2ba090c03d04d5 0x372032c06501aa 0x4c04b887b01d6)))) (q (q (q (w 0x1a9c37184af098a 0xa5c35e82c70182 0x15e41dd806515de 0x14c08180f10196) (w 0x47c090826b05da 0x3dc04b40cb81f6 0x467f40d581ce 0x2bbc35e82c7003e)) (q (w 0x32c06a80531352 0x15644ad40018242 0x6000826a803f 0x1c601d8071012d) (w 0x34ea065c2d701e1 0x2bbc14b80e30dca 0x9408189a9004e 0xbb401e85790776))) (q (q (w 0x40ef85eb04d6 0x384051400181f6 0x40c01240a398fa 0xec04b40d582c2) (w 0x256c4c083a6812f 0x21402c86a704ca 0xd440294085858e 0x272070c03d01e6)) (q (w 0x16417680f1017e 0x407980cd022a 0x407082ed007a 0x862071c001043a) (w 0x472073c0f306a2 0x42f6800101c6 0x4024811e8003 0x30616380c081c7)))))) (q (q (q (q (q (w 0x72007c00f0d79 0x3c4f18089095e 0x1b8c01e80350776 0x1bf437886b10182) (w 0x84013847f1296 0x13c081803901c6 0x14c0128ce3047e 0x36c1fb83fb007a)) (q (w 0x45a007c001020a 0x76306809d010a 0xd6c35886eb095d 0x278c04486f710ca) (w 0x22a451f801d118e 0xd467283bb001e 0xe4071802100a6 0x338c11f804f0206))) (q (q (w 0x9ac01e8001004a 0x7607080e6801f 0x74005802516d5 0x2e007800101e6) (w 0x941ef80311899 0x401080ed02ca 0x464131400f81f6 0xf417685730922)) (q (w 0x1dc0ef80bd017e 0x9ac06d80bd07ee 0x4007804b0016 0x42f6800a8003) (w 0x240508c188003 0x1bc1c6400b81ca 0x3b400f809a801f 0x1dc05f8262803b)))) (q (q (q (w 0x5c17380790a2a 0x2ec11085790002 0x338c25b80f105da 0x48413582ed0af2) (w 0x60c1314017823e 0x4c67280bd10f6 0x15e4078806501f2 0x47c00e800105da)) (q (w 0x5e00b801d8242 0x7e57780c10d79 0x4fc06484f901b9 0x4038807f00b2) (w 0xf400c80ed023e 0xf0c0fb80b2804b 0xb41c080090546 0x24404484a50162))) (q (q (w 0x32c0098ce5006a 0x28c01e800101aa 0x3b408f802501e2 0x134c1cf40098032) (w 0x340c00f807d00aa 0x1a9c187803d052e 0x197432d89b70e72 0x6408f81030012)) (q (w 0x26012803d00a6 0x5c004829d00b1 0x26a401280f1007a 0x3ec00e400984d6) (w 0x162004c00903be 0x1ec25280f10c82 0x2fc05e8d3104c6 0x5e401e80db0122))))) (q (q (q (q (w 0x4004810502ee 0x2a415d400984d6 0xec63e80ad00da 0x3c401e805900be) (w 0x45404f80590446 0x87417680bb019a 0x24000802f0032 0x10b417a4013807a)) (q (w 0x9aa00bc4e30216 0xbc08740138026 0x47c13580510096 0x600980090002) (w 0xdc404a8c9b080d 0x162a009c0370013 0x32f4041858d0006 0x42fa8027165a))) (q (q (w 0x199a001c081016e 0x79c0cb81b7025a 0x17d401380ff19c2 0x46c0db4019816e) (w 0x1b3436c83530996 0x162c04188c1011e 0x2cb465e81e7032e 0x17d401380190056)) (q (w 0xe0008003016e 0x4021801300b5 0x27d42cd84f08027 0x32f40db82c70b8e) (w 0x31400b8b2d0b16 0x17d402d8395061e 0x5e03380b70002 0xd4c18781070761)))) (q (q (q (w 0xa200cc11b00b6 0x171c1248d2b0036 0xb1c20e8019036e 0x79c0cb858b0b1a) (w 0x5c5968cbd138a 0x42fa80270026 0xe0018067016e 0x15341db84f50a5d)) (q (w 0x4e043839b07ee 0x413c800301fa 0x1840008123016e 0x6b461c83dc8007) (w 0xa0c043839b13d6 0x5e01e800101fa 0xc00b80330011 0xfa004c0010086))) (q (q (w 0x18c02180090016 0xf400740098006 0x10c00180170066 0x23c08981528017) (w 0x6dc04182c70b8e 0x9c5968cbd0b16 0x2c6a007c03d0bea 0x44c191871b0e06)) (q (w 0x171c3fa88cd0046 0x162c0db858d058e 0x19c5968cbd138a 0x73c04a800b001e) (w 0x5c013803306e2 0x99400085350bea 0xf400480030086 0x197a001c0010246))))))) (q (q (q (q (q (w 0xc0494009824e 0x34c041808e8007 0x2cb4570865f0b16 0x24570400b804e) (w 0x68c23b8225019e 0x2c60985df0286 0x264e285f5004e 0x11c03980430206)) (q (w 0xf413c801301fa 0x2e00080ff0006 0x6dc0cb89b700e9 0x27145968ae10cba) (w 0x11c005800f8052 0x32f400980fd00ae 0x9e400085f5004e 0x2e0018103007a))) (q (q (w 0x15c005838d001d 0x9c00980fd008e 0x10c08180010bea 0xf413c800300e6) (w 0x342005c0010246 0xf1c02380450342 0x169c02f80ae8027 0x5e02b804d0352)) (q (w 0x2644ad845707f1 0x35c04b4019816a 0x4c00b80190037 0x2c001800101be) (w 0xaa42a3895a803b 0x4c00b8019003a 0x2c001800101be 0x5e06f80e88027)))) (q (q (q (w 0xc0008047008a 0x5a00cc0130016 0x3a00bc057009a 0x6e2fa80270036) (w 0x3fc06b80090719 0x6400b801b00a6 0xc081800b0026 0x9c00b800f0002)) (q (w 0xc08180010bea 0x48c00c80130016 0x17a400085f70002 0x129404540038002) (w 0x10c06f81a68013 0xc028804b0002 0x8402e80430012 0x409180010006))) (q (q (w 0x2001cb510003 0x30bc0004009955e 0x3fc5ef80008017 0x4e2f48002801f) (w 0xa00bc591089d 0x5c000400f801e 0x3e00780130016 0x5e41e85910001)) (q (w 0x68200cc9090001 0xae40408a410736 0x265c00a400d801a 0x18b41c7832708ce) (w 0xb0c15f847d08f2 0x1b0c265881b021a 0x60c08081091182 0x1ac03484c10222))))) (q (q (q (q (w 0x33c3fc88d10002 0x230200ac8b3083a 0x541c584cb0312 0x33c00688b3083a) (w 0x33143c085f5004e 0x8cc116886d0bae 0x14d4000855f0b22 0x2abc001800f0032)) (q (w 0x23c07740158002 0x63446085f5004e 0x175c479800d1166 0x157c2f485910ff2) (w 0x3c00a80190002 0x2c0008aaf0006 0xf2c055400b802e 0x4540800a801b))) (q (q (w 0x3e0ce80c68017 0x31c14181b10119 0x16440524015814e 0x36420f8780802f) (w 0x59445983fb0172 0x674013801113d6 0x2c06380c30bea 0x11ca00cc8c10bee)) (q (w 0x27ac1fc83fb0776 0x29445989390736 0x640818049009e 0x1045a88aaf1182) (w 0x6600580010b22 0x3e00580c3001d 0x10200dc5bb0015 0x3c00580010b22)))) (q (q (q (w 0x4540ce8060801f 0x342fb82ec803b 0x3451b801c801b 0x26004800b001e) (w 0x10740f4400d8036 0x164445988f30f02 0x15bc173854d0a9e 0x4405c803107f2)) (q (w 0x40638a8d02ca 0x9c00480070016 0x540098217001a 0x2400380050002) (w 0x16005800915be 0x1400581730031 0x640bc800a800b 0x87c07a4005800a))) (q (w 0x33f401386ab090e 0x23cc41e87810bea 0x3cc2c88b5110da 0x4c00b8177048e) (w 0x2c00c80050002 0x5cc00c800b02f2 0xc091800b0032 0x176e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h7 h55 h59 h61 h80 h95 h103 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577098 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4013,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1065,Z2028,Z3087⟩,⟨⟨(R u1 Z415 1),Z4091,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1283,Z2230,Z3546⟩,⟨Z615,Z1481,Z2380,Z3773⟩,⟨(R u80 Z817 80),(R u98 Z1739 98),Z2776,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4031,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1115 82),Z2086,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z459,(R Z4120 u120 120),Z459,Z459⟩,(R u82 Z1323 82),Z2266,Z3595⟩,⟨Z647,Z1510,Z2538,Z3848⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),(R u55 Z2865 55),Z3953⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4048,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1184,(R u34 Z2125 34),Z3385⟩,⟨⟨Z519,(R Z4137 u120 120),Z519,Z519⟩,Z1398,(R Z2327 u125 125),Z3642⟩,⟨Z667,Z1540,(R u55 Z2607 55),Z3881⟩,⟨Z948,(R u103 Z1880 103),(R u123 Z2954 123),Z3971⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4068,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1231 u120 120),(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨⟨Z550,(R Z4154 u120 120),Z550,Z550⟩,Z1426,Z2357,Z3730⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),(R u55 Z2703 55),Z3916⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z3013,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1074,(R u103 Z2039 103),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z4095 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2235,Z3561⟩,⟨Z625,(R (R Z1496 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3817⟩,⟨(R u80 Z821 80),Z1746,(R Z2802 u120 120),Z3940⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4035,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u7 Z1135 7),Z2094,Z3319⟩,⟨⟨(R Z484 u2 2),Z4124,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1334 82),Z2276,Z3615⟩,⟨Z652,Z1516,(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u82 Z903 82),(R u34 Z1811 34),Z2912,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4052,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u34 Z2137 34),Z3418⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,Z1403,Z2331,Z3670⟩,⟨Z671,Z1546,Z2636,Z3900⟩,⟨Z961,(R u103 Z1893 103),Z2968,Z3976⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4073,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1242,(R u123 Z2199 123),Z3491⟩,⟨⟨Z557,(R Z4158 u120 120),Z557,Z557⟩,Z1437,Z2362,Z3739⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1668 1) 34),(R u55 Z2716 55),Z3921⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R u127 (R u123 Z3049 123) 127),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4023,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1083 18),(R u103 Z2046 103),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2250,Z3578⟩,⟨Z631,Z1501,(R u80 Z2476 80),Z3830⟩,⟨(R u80 Z829 80),(R u103 Z1777 103),(R u63 (R u55 Z2815 55) 63),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u55 (R u7 Z1145 7) 55),Z2103,Z3325⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨Z657,Z1530,(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1200,(R u98 Z2152 98),Z3439⟩,⟨⟨Z532,(R Z4145 u120 120),Z532,Z532⟩,Z1410,Z2338,Z3703⟩,⟨(R Z694 u16 16),Z1617,Z2652,Z3907⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),Z2990,Z3980⟩⟩,⟨⟨⟨Z372,Z4077,Z372,Z372⟩,Z1256,(R u123 Z2212 123),Z3498⟩,⟨⟨Z562,(R Z4162 u120 120),Z562,Z562⟩,Z1444,Z2367,Z3758⟩,⟨(R u80 Z809 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2747 u119 119) u125 125),Z3925⟩,⟨Z1038,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4005⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R u82 Z1103 82),Z2067,Z3222⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1306 18),Z2256,Z3587⟩,⟨Z638,Z1506,Z2499,Z3840⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1790 103),(R u55 (R Z2829 u39 39) 55),Z3948⟩⟩,⟨⟨⟨Z158,Z4044,Z158,Z158⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2116,Z3335⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,Z1381,Z2320,Z3635⟩,⟨Z663,Z1535,(R u55 Z2600 55),Z3874⟩,⟨Z917,(R u98 Z1841 98),(R u123 Z2942 123),Z3966⟩⟩,⟨⟨⟨Z249,Z4062,Z249,Z249⟩,Z1213,(R u98 Z2160 98),Z3458⟩,⟨⟨Z543,Z4149,Z543,Z543⟩,Z1420,Z2345,Z3719⟩,⟨(R u80 Z709 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2670,Z3912⟩,⟨(R u18 Z982 18),(R u34 Z1917 34),Z2998,Z3984⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4083,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1268,Z2224,Z3510⟩,⟨⟨Z575,Z4166,Z575,Z575⟩,(R (R Z1470 u31 31) u61 61),Z2371,Z3762⟩,⟨(R u80 Z813 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3931⟩,⟨Z1053,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),(R Z4009 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,Z2029,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4092,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1285,Z2231,Z3553⟩,⟨Z618,Z1490,Z2381,Z3774⟩,⟨(R u80 Z818 80),(R u98 Z1740 98),Z2787,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1120 82),Z2088,(R Z3229 u128 128)⟩,⟨⟨Z460,Z4121,Z460,Z460⟩,(R u82 Z1325 82),Z2267,Z3596⟩,⟨Z648,Z1513,Z2539,Z3849⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),(R u55 Z2866 55),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4049,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1187,(R u34 Z2128 34),Z3399⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,Z1399,(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z668,Z1541,(R u55 Z2613 55),Z3895⟩,⟨Z949,(R u103 Z1881 103),(R Z2963 u125 125),Z3972⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4069,(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1234 u120 120),(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨⟨Z551,Z4155,Z551,Z551⟩,Z1428,Z2358,Z3733⟩,⟨(R u80 Z751 80),Z1659,(R u55 Z2704 55),Z3918⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3015,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1077 18),(R u103 Z2041 103),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4096 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2240,Z3572⟩,⟨Z627,(R (R Z1497 u95 95) u125 125),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3820⟩,⟨(R u80 Z822 80),Z1754,(R Z2805 u120 120),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u55 Z1136 55),Z2096,Z3321⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,Z1337,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z653,Z1527,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u82 Z906 82),(R u34 Z1812 34),Z2922,Z3958⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,(R u98 Z2145 98),Z3432⟩,⟨⟨Z529,Z4142,Z529,Z529⟩,Z1404,Z2332,Z3675⟩,⟨Z678,Z1547,(R u123 Z2640 123),Z3901⟩,⟨Z962,(R u103 Z1894 103),Z2971,(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4074,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1247,(R u123 Z2204 123),Z3493⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1438,Z2363,Z3741⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1669 1) 34),Z2733,Z3922⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R u127 (R u123 Z3050 123) 127),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1087 18),(R Z2063 u120 120),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4102,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1302 18),Z2253,Z3579⟩,⟨Z632,Z1502,(R u80 Z2479 80),Z3833⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1778 103),(R u63 (R u55 Z2817 55) 63),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u55 (R u7 Z1148 7) 55),Z2109,Z3327⟩,⟨⟨Z501,(R Z4129 u120 120),Z501,Z501⟩,(R (R Z1364 u31 31) u59 59),Z2307,Z3620⟩,⟨Z658,Z1532,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,(R u98 Z2154 98),Z3445⟩,⟨⟨Z539,(R Z4146 u120 120),Z539,Z539⟩,Z1412,Z2339,Z3704⟩,⟨(R Z695 u16 16),(R (R Z1628 u31 31) u64 64),Z2656,Z3908⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z2991,Z3981⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4078,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1260,(R u123 Z2216 123),Z3500⟩,⟨⟨Z563,(R Z4163 u120 120),Z563,Z563⟩,Z1447,Z2368,Z3759⟩,⟨(R u80 Z810 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2748 u119 119) u125 125),Z3927⟩,⟨Z1046,(R (R u103 (R Z2007 u71 71) 103) u119 119),(R u127 (R u123 Z3057 123) 127),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1107 82),Z2070,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1308 18),Z2258,Z3589⟩,⟨Z639,Z1507,Z2511,Z3841⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1791 103),(R u55 Z2860 55),Z3950⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4045,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2117,Z3337⟩,⟨⟨Z513,Z4134,Z513,Z513⟩,(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z664,Z1536,(R u55 Z2601 55),Z3875⟩,⟨Z926,Z1852,Z2947,Z3967⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,Z1214,(R u98 Z2161 98),Z3460⟩,⟨⟨Z544,Z4150,Z544,Z544⟩,Z1421,Z2351,Z3722⟩,⟨(R u80 Z713 80),(R (R Z1632 u16 16) u64 64),(R Z2696 u120 120),Z3913⟩,⟨(R u18 Z986 18),(R u34 Z1922 34),Z3003,Z3985⟩⟩,⟨⟨⟨Z406,Z4084,Z406,Z406⟩,Z1273,Z2227,Z3521⟩,⟨⟨Z581,Z4167,Z581,Z581⟩,(R (R Z1471 u31 31) u61 61),Z2374,Z3763⟩,⟨(R u80 Z814 80),(R u98 Z1735 98),Z2753,Z3933⟩,⟨Z1058,Z2011,(R u123 Z3068 123),(R Z4010 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,Z2031,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4093,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1286,Z2232,Z3559⟩,⟨Z621,(R Z1494 u95 95),Z2435,Z3793⟩,⟨(R u80 Z819 80),(R u98 Z1742 98),Z2788,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4033,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1121 82),Z2089,Z3317⟩,⟨⟨Z472,Z4122,Z472,Z472⟩,(R u82 Z1329 82),Z2268,Z3613⟩,⟨Z650,Z1514,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),(R u55 Z2869 55),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4050,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1190,(R u34 Z2132 34),Z3412⟩,⟨⟨Z524,Z4139,Z524,Z524⟩,Z1400,Z2329,Z3651⟩,⟨Z669,Z1542,(R u123 Z2634 123),Z3896⟩,⟨Z950,Z1886,Z2965,Z3974⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4070,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1235,(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨⟨Z555,Z4156,Z555,Z555⟩,Z1432,Z2359,Z3735⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u55 Z2712 55),Z3919⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),Z3016,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4020,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),(R u103 Z2042 103),Z3177⟩,⟨⟨(R u65 Z434 65),Z4097,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1293 18),Z2242,Z3574⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3823⟩,⟨(R u80 Z823 80),Z1766,(R u63 (R u55 Z2808 55) 63),Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u55 (R u7 Z1139 7) 55),Z2097,Z3323⟩,⟨⟨Z489,Z4126,Z489,Z489⟩,Z1341,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨Z654,Z1528,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,(R u98 Z2148 98),Z3434⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,Z1406,Z2333,Z3690⟩,⟨Z690,Z1552,(R Z2643 u119 119),Z3902⟩,⟨Z967,Z1898,Z2977,Z3978⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),(R Z4075 u120 120),(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1248,(R u123 Z2210 123),Z3495⟩,⟨⟨Z560,Z4160,Z560,Z560⟩,Z1439,Z2364,Z3745⟩,⟨(R u80 Z807 80),(R u98 (R u65 Z1689 65) 98),Z2736,Z3923⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),(R u127 (R u123 Z3051 123) 127),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1088 18),Z2064,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),Z2254,Z3582⟩,⟨Z633,Z1503,(R (R Z2482 u111 111) u128 128),Z3835⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1779 103),(R u63 (R u55 Z2821 55) 63),Z3946⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,Z1156,Z2112,Z3328⟩,⟨⟨(R Z507 u66 66),Z4130,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1366 u31 31) u59 59),Z2309,Z3632⟩,⟨Z659,Z1533,Z2594,Z3868⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R u123 Z2940 123),Z3964⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1205,(R u98 Z2157 98),Z3452⟩,⟨⟨Z541,Z4147,Z541,Z541⟩,Z1413,Z2341,Z3716⟩,⟨(R u80 Z700 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2664,Z3909⟩,⟨(R u18 Z974 18),(R u34 Z1912 34),Z2992,Z3982⟩⟩,⟨⟨⟨Z395,Z4081,Z395,Z395⟩,Z1262,(R Z2218 u111 111),Z3505⟩,⟨⟨Z564,(R Z4164 u120 120),Z564,Z564⟩,Z1453,Z2369,Z3760⟩,⟨(R u80 Z811 80),(R u34 Z1719 34),(R (R Z2750 u119 119) u125 125),Z3929⟩,⟨Z1051,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),Z2076,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4118,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2261,Z3591⟩,⟨Z645,Z1508,Z2525,Z3842⟩,⟨(R u82 (R u65 Z862 65) 82),Z1796,(R u55 Z2862 55),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4046 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3339⟩,⟨⟨Z515,Z4135,Z515,Z515⟩,Z1394,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z665,Z1538,Z2604,Z3878⟩,⟨Z937,Z1860,Z2948,Z3968⟩⟩,⟨⟨⟨Z262,Z4064,Z262,Z262⟩,Z1216,Z2166,Z3462⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,Z1423,Z2355,Z3724⟩,⟨Z722,(R u80 Z1646 80),(R Z2699 u120 120),(R Z3914 u120 120)⟩,⟨Z995,Z1929,Z3004,Z3986⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4086,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1274,Z2228,Z3524⟩,⟨(R Z588 u16 16),(R (R Z1473 u31 31) u61 61),Z2375,Z3764⟩,⟨(R u80 Z815 80),(R u98 Z1736 98),Z2767,Z3934⟩,⟨Z1063,Z2025,Z3071,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,(R Z2034 u39 39),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4094,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1287,Z2233,Z3560⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),Z2446,Z3816⟩,⟨(R u80 Z820 80),(R u98 (R Z1745 u66 66) 98),(R Z2800 u120 120),Z3939⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,Z2093,Z3318⟩,⟨⟨(R Z483 u2 2),Z4123,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1332 82),Z2270,Z3614⟩,⟨Z651,Z1515,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),(R Z2885 u64 64),Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4051,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1191,(R u34 Z2135 34),Z3417⟩,⟨⟨Z525,Z4140,Z525,Z525⟩,Z1401,Z2330,Z3661⟩,⟨Z670,Z1545,(R u123 Z2635 123),Z3897⟩,⟨Z960,(R u103 Z1892 103),Z2966,Z3975⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4072,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1236,(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨⟨Z556,Z4157,Z556,Z556⟩,Z1433,Z2361,Z3737⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1666 1) 34),(R u55 Z2713 55),Z3920⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R u127 (R u123 Z3045 123) 127),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4021,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1082 18),(R u103 Z2044 103),Z3197⟩,⟨⟨(R u65 Z437 65),Z4098,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2247,Z3575⟩,⟨Z630,Z1500,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3829⟩,⟨(R u80 Z825 80),(R Z1769 u39 39),(R u63 (R u55 Z2811 55) 63),Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u55 Z1142 55),Z2102,Z3324⟩,⟨⟨Z491,Z4127,Z491,Z491⟩,(R Z1362 u31 31),(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨Z656,Z1529,(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),(R (R Z2934 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1199,(R u98 Z2151 98),Z3437⟩,⟨⟨Z531,Z4144,Z531,Z531⟩,Z1407,Z2337,Z3697⟩,⟨(R Z693 u16 16),Z1606,Z2647,Z3903⟩,⟨Z970,Z1903,Z2978,Z3979⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4076,(R u7 Z356 7),(R u7 Z356 7)⟩,Z1251,Z2211,Z3496⟩,⟨⟨Z561,Z4161,Z561,Z561⟩,Z1442,Z2365,Z3756⟩,⟨(R u80 Z808 80),(R u98 (R u65 Z1692 65) 98),Z2745,Z3924⟩,⟨Z1023,(R u103 Z1985 103),(R u127 (R u123 Z3055 123) 127),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4026,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1094 18),Z2065,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1305 18),Z2255,Z3585⟩,⟨Z634,Z1504,Z2488,Z3837⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1789 103),(R u63 (R u55 Z2824 55) 63),Z3947⟩⟩,⟨⟨⟨Z147,Z4043,Z147,Z147⟩,(R (R Z1177 u95 95) u119 119),Z2114,Z3333⟩,⟨⟨(R Z511 u66 66),Z4131,(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2311,Z3633⟩,⟨Z660,Z1534,Z2597,Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R u123 Z2941 123),Z3965⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4061 u120 120),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1210,(R u98 Z2158 98),Z3456⟩,⟨⟨Z542,Z4148,Z542,Z542⟩,Z1414,Z2343,Z3718⟩,⟨(R u80 Z701 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2665,Z3911⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z2997,Z3983⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4082,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1267,Z2223,Z3506⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,(R (R Z1469 u31 31) u61 61),Z2370,Z3761⟩,⟨(R u80 Z812 80),(R u34 Z1720 34),(R Z2751 u125 125),Z3930⟩,⟨Z1052,(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4030 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1113 82),Z2077,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,(R u82 Z1319 82),Z2262,Z3593⟩,⟨Z646,Z1509,Z2537,Z3847⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,(R u55 Z2863 55),Z3952⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4047,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1182,(R u34 Z2122 34),Z3341⟩,⟨⟨Z518,Z4136,Z518,Z518⟩,Z1395,(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z666,Z1539,(R u55 Z2606 55),Z3879⟩,⟨Z940,(R Z1875 u39 39),(R u123 Z2953 123),Z3970⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4066,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1225,Z2170,Z3463⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,Z1425,Z2356,Z3726⟩,⟨Z724,(R u80 Z1649 80),Z2700,Z3915⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z3010,Z3987⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4090,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1280,Z2229,Z3525⟩,⟨(R Z590 u16 16),Z1478,Z2377,Z3765⟩,⟨(R u80 Z816 80),(R u98 Z1737 98),Z2773,Z3935⟩,⟨Z1064,Z2026,Z3085,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

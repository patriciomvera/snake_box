import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524816023607) (lf 3547567) (lf 16241279082)) (node (lf 17044108140563) (lf 127007083520135) (lf 3277173) (lf 17044108140563)) (node (lf 105563922071704) (lf 66526426882073) (lf 704542) (lf 105563922071704)) (node (lf 11745444006) (lf 1974385) (lf 126456320278586) (lf 11745444006))) (node (node (lf 2617434119) (lf 106115288604825) (lf 3309863) (lf 2617434119)) (node (lf 119309428072601) (lf 112163810721930) (lf 95667175669776) (lf 119309428072601)) (node (lf 1876149) (lf 14832803997) (lf 1597603) (lf 1876149)) (node (lf 132503030849681) (lf 134706483716307) (lf 136352327729216) (lf 132503030849681))) (node (node (lf 5301854225) (lf 35738221977629) (lf 3260741) (lf 5301854225)) (node (lf 12550627467) (lf 62128917192781) (lf 10939990040) (lf 12550627467)) (node (lf 8486322024707295297670) (lf 57731273252903) (lf 13087653934) (lf 8486322024707295297670)) (node (lf 133603213631667) (lf 9150688575524852891828) (lf 16644595832) (lf 133603213631667))) (node (node (lf 3422773267) (lf 1859779) (lf 3318163) (lf 3422773267)) (node (lf 53328528793625) (lf 14564368595) (lf 105563585773596) (lf 53328528793625)) (node (lf 102816082649227) (lf 136904835915977) (lf 12214517814) (lf 102816082649227)) (node (lf 1396146674501828630) (lf 16443613405) (lf 16643981398) (lf 1396146674501828630)))) (node (node (node (lf 1597575) (lf 106115288719541) (lf 3490073) (lf 136355683172466)) (node (lf 47830836371475) (lf 7047028745) (lf 3375481) (lf 47830836371475)) (node (lf 1368227) (lf 119311240331416) (lf 15435874334) (lf 1368227)) (node (lf 62126769446957) (lf 1657386792259289136) (lf 136351925076026) (lf 62126769446957))) (node (node (lf 84122371432583) (lf 7084382990303170461848) (lf 3424567) (lf 84122371432583)) (node (lf 7969822190145161576584) (lf 15906480331) (lf 9664225296) (lf 7969822190145161576584)) (node (lf 88859811084653856798556166) (lf 1585320401323032608) (lf 1335392) (lf 88859811084653856798556166)) (node (lf 106114751733905) (lf 134156727894226) (lf 1597526) (lf 106114751733905))) (node (node (lf 5301854215) (lf 1441187618644951072) (lf 3342667) (lf 5301854215)) (node (lf 121506840682651) (lf 131955422757064) (lf 105563317338136) (lf 121506840682651)) (node (lf 11879653543) (lf 127558852821190) (lf 11677769774) (lf 11879653543)) (node (lf 4094074931) (lf 1693419988130136120) (lf 1876046) (lf 4094074931))) (node (node (lf 12013707411) (lf 1745091) (lf 3490145) (lf 12013707411)) (node (lf 53328528777241) (lf 14564368533) (lf 10469851164) (lf 53328528777241)) (node (lf 11879686315) (lf 136905372803241) (lf 12214681654) (lf 11879686315)) (node (lf 101717107957911) (lf 1933532) (lf 16107044960) (lf 101717107957911)))) (node (node (node (lf 1335443) (lf 106115288719513) (lf 3359007) (lf 1335443)) (node (lf 83573018345606) (lf 15638077641) (lf 3539321) (lf 83573018345606)) (node (lf 10773348927599370633250) (lf 1728667) (lf 16643981342) (lf 10773348927599370633250)) (node (lf 106114751783085) (lf 132506990739632) (lf 12885606464) (lf 106114751783085))) (node (node (lf 900803498022609030) (lf 4094124083) (lf 3375425) (lf 900803498022609030)) (node (lf 17044376608779) (lf 14832738445) (lf 9664462864) (lf 17044376608779)) (node (lf 100616656707719) (lf 1089996469384528034) (lf 16241279011) (lf 100616656707719)) (node (lf 8855301943827497320616) (lf 2007157) (lf 15435874371) (lf 8855301943827497320616))) (node (node (lf 936836693155217544) (lf 106115221553312) (lf 3162451) (lf 936836693155217544)) (node (lf 1288047087694594070) (lf 16309199059) (lf 10201333784) (lf 1288047087694594070)) (node (lf 11879653513) (lf 1908841) (lf 131953073193006) (lf 11879653513)) (node (lf 7852171285) (lf 136905574121688) (lf 16241279054) (lf 7852171285))) (node (node (lf 14161240211) (lf 1745101) (lf 3424615) (lf 14161240211)) (node (lf 53328528744465) (lf 1540279456911474710) (lf 1335326) (lf 53328528744465)) (node (lf 15906218125) (lf 9150634525732254580904) (lf 105565599039546) (lf 15906218125)) (node (lf 101167352135830) (lf 3195139) (lf 1876074) (lf 101167352135830)))) (node (node (node (lf 4764803079) (lf 136901614297241) (lf 3522847) (lf 4764803079)) (node (lf 119307817394327) (lf 15638012041) (lf 83572547584016) (lf 119307817394327)) (node (lf 1482921) (lf 53332555702301) (lf 12482723875) (lf 1482921)) (node (lf 97318524493969) (lf 1990771) (lf 126456722931776) (lf 97318524493969))) (node (node (lf 11476885643) (lf 12550815914) (lf 3522881) (lf 11476885643)) (node (lf 102814874558603) (lf 53331750412365) (lf 133050571571216) (lf 102814874558603)) (node (lf 127005338427527) (lf 1908965) (lf 100067235512366) (lf 127005338427527)) (node (lf 102816619602099) (lf 16443662549) (lf 16107044931) (lf 102816619602099))) (node (node (lf 1204243) (lf 811075) (lf 3424599) (lf 1204243)) (node (lf 35736342749213) (lf 6241820755) (lf 136349643374616) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 108807456308923179341512744) (lf 105565330604086) (lf 8560118009301034123400)) (node (lf 16443187381) (lf 1121530463204868280) (lf 15435874390) (lf 16443187381))) (node (node (lf 954848893111279762) (lf 47834058006599) (lf 3457393) (lf 954848893111279762)) (node (lf 106113677893785) (lf 53332287348821) (lf 12885426206) (lf 106113677893785)) (node (lf 96768768688294) (lf 16175177933) (lf 12482953274) (lf 96768768688294)) (node (lf 35737953558581) (lf 3326211) (lf 16644874360) (lf 35737953558581))))) (node (node (node (node (lf 1138823) (lf 66524279136297) (lf 3383707) (lf 16643981418)) (node (lf 30238650343447) (lf 109964519030918) (lf 3309941) (lf 30238650343447)) (node (lf 105563922071696) (lf 66526963769369) (lf 786462) (lf 105563922071696)) (node (lf 1450033) (lf 1657386792527921232) (lf 12483117114) (lf 1450033))) (node (node (lf 11208417415) (lf 136902151184553) (lf 3309875) (lf 11208417415)) (node (lf 6789122479188201341064) (lf 1679437) (lf 100065222246416) (lf 6789122479188201341064)) (node (lf 1026919682631073954) (lf 14832738461) (lf 639011) (lf 1026919682631073954)) (node (lf 106114751766673) (lf 134706483716275) (lf 639043) (lf 106114751766673))) (node (node (lf 5301985297) (lf 35738221912093) (lf 3293509) (lf 5301985297)) (node (lf 33537051025429) (lf 62128917192721) (lf 95667712540696) (lf 33537051025429)) (node (lf 1384489) (lf 1612345848116297798) (lf 11677581358) (lf 1384489)) (node (lf 133603213598867) (lf 2039929) (lf 704590) (lf 133603213598867))) (node (node (lf 5570256915) (lf 696393) (lf 3375457) (lf 5570256915)) (node (lf 35736342749201) (lf 16443416787) (lf 10469621788) (lf 35736342749201)) (node (lf 783720904639398026) (lf 136904835915945) (lf 12214599734) (lf 783720904639398026)) (node (lf 1396146674501730326) (lf 16376496348) (lf 1876064) (lf 1396146674501730326)))) (node (node (node (lf 1204363) (lf 101717107974297) (lf 3522841) (lf 1204363)) (node (lf 47832447049751) (lf 14564270279) (lf 3424633) (lf 47832447049751)) (node (lf 1400995) (lf 1810643) (lf 868382) (lf 1400995)) (node (lf 35737416572945) (lf 132507057856721) (lf 12885450816) (lf 35737416572945))) (node (node (lf 92919001391241) (lf 9150418326558640242840) (lf 3506487) (lf 92919001391241)) (node (lf 7969822190145161560200) (lf 14832771277) (lf 13087408144) (lf 7969822190145161560200)) (node (lf 100617059377319) (lf 1585320401054597152) (lf 868387) (lf 100617059377319)) (node (lf 132504104607913) (lf 134156727894194) (lf 786499) (lf 132504104607913))) (node (node (lf 5301985311) (lf 12953518256) (lf 3359055) (lf 5301985311)) (node (lf 990879889489084556) (lf 1728595) (lf 13087473688) (lf 990879889489084556)) (node (lf 12416524455) (lf 127558852821158) (lf 15369355310) (lf 12416524455)) (node (lf 7852171315) (lf 1693419987324829752) (lf 15435874382) (lf 7852171315))) (node (node (lf 10403111059) (lf 1679561) (lf 3514795) (lf 10403111059)) (node (lf 35736342732817) (lf 16443482325) (lf 133051376877596) (lf 35736342732817)) (node (lf 11611234445) (lf 132506789159081) (lf 131953610063926) (lf 11611234445)) (node (lf 101717107859607) (lf 16376496348) (lf 16241279072) (lf 101717107859607)))) (node (node (node (lf 1597587) (lf 136902151184567) (lf 3440927) (lf 1597587)) (node (lf 84628054252200188107210772) (lf 14027399305) (lf 3187075) (lf 84628054252200188107210772)) (node (lf 1384611) (lf 120960373571738) (lf 11677319203) (lf 1384611)) (node (lf 97318524526737) (lf 132506990543024) (lf 12885688384) (lf 97318524526737))) (node (node (lf 221195) (lf 4094124059) (lf 3440961) (lf 221195)) (node (lf 32437673631771) (lf 15906480269) (lf 15369109520) (lf 32437673631771)) (node (lf 127005875314855) (lf 860261) (lf 16241680498) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 13724904574675183108148) (lf 15436636262) (lf 8855234388183685070992))) (node (node (lf 936845489248239752) (lf 581699) (lf 3277139) (lf 936845489248239752)) (node (lf 1318945) (lf 16309182611) (lf 15369175064) (lf 1318945)) (node (lf 15637815465) (lf 66528037642343) (lf 133052584837166) (lf 15637815465)) (node (lf 12416622771) (lf 136905574121656) (lf 16643981390) (lf 12416622771))) (node (node (lf 14161436819) (lf 1876181) (lf 3457383) (lf 14161436819)) (node (lf 53330676293657) (lf 1540279456911376406) (lf 11677319198) (lf 53330676293657)) (node (lf 1433647) (lf 9150666052578913616040) (lf 12482797626) (lf 1433647)) (node (lf 101167352037526) (lf 3227907) (lf 16108003440) (lf 101167352037526)))) (node (node (node (lf 188423) (lf 106115288703129) (lf 3178789) (lf 188423)) (node (lf 119307280507017) (lf 8560262142083443769480) (lf 85771570872336) (lf 119307280507017)) (node (lf 1876137) (lf 1810645) (lf 12483584058) (lf 1876137)) (node (lf 132503030849705) (lf 64329148424243) (lf 12885770304) (lf 132503030849705))) (node (node (lf 13624500363) (lf 12550815898) (lf 3547567) (lf 13624500363)) (node (lf 10537361547) (lf 53331750412361) (lf 136349106503696) (lf 10537361547)) (node (lf 127005875298439) (lf 1941733) (lf 102266258800686) (lf 127005875298439)) (node (lf 133602945179827) (lf 16443662517) (lf 16107724912) (lf 133602945179827))) (node (node (lf 1812111379) (lf 1630403) (lf 3473751) (lf 1812111379)) (node (lf 53328528793629) (lf 7852433491) (lf 10469228572) (lf 53328528793629)) (node (lf 102816082665643) (lf 136905372803303) (lf 12214362166) (lf 102816082665643)) (node (lf 1098979476296319124) (lf 942187) (lf 868438) (lf 1098979476296319124))) (node (node (lf 954862087250813074) (lf 56630687948871) (lf 3482023) (lf 954862087250813074)) (node (lf 106113677893777) (lf 53332287348809) (lf 548894) (lf 106113677893777)) (node (lf 96768768688294) (lf 16175177901) (lf 12483035194) (lf 96768768688294)) (node (lf 66524279136309) (lf 3449251) (lf 15435907174) (lf 66524279136309))))) (node (node (node (node (lf 1204359) (lf 66524279136281) (lf 3375385) (lf 133057014022256)) (node (lf 47830836387863) (lf 4899528713) (lf 3342709) (lf 47830836387863)) (node (lf 319523) (lf 136903762026649) (lf 827422) (lf 319523)) (node (lf 35737416622097) (lf 1657386792527921200) (lf 131953878499386) (lf 35737416622097))) (node (node (lf 13355901063) (lf 136902151184537) (lf 3326259) (lf 13355901063)) (node (lf 7969714099905612644488) (lf 6241787981) (lf 102264245534736) (lf 7969714099905612644488)) (node (lf 1368103) (lf 1585320401323098192) (lf 1335374) (lf 1368103)) (node (lf 132504104607917) (lf 134706483585203) (lf 1597518) (lf 132504104607917))) (node (node (lf 5301854219) (lf 1441187618913452064) (lf 3342661) (lf 5301854219)) (node (lf 51129237069845) (lf 132505178579089) (lf 100065759117336) (lf 51129237069845)) (node (lf 3288670247) (lf 1612345848116297766) (lf 11677646894) (lf 3288670247)) (node (lf 6863008549520194945170) (lf 1693419988130267224) (lf 786510) (lf 6863008549520194945170))) (node (node (lf 10134659219) (lf 11953940565911115726914) (lf 3440993) (lf 10134659219)) (node (lf 53328528793617) (lf 14832836821) (lf 10469687324) (lf 53328528793617)) (node (lf 837764100167843978) (lf 128108608430249) (lf 12214640694) (lf 837764100167843978)) (node (lf 1396146124410372118) (lf 1999084) (lf 15435874400) (lf 1396146124410372118)))) (node (node (node (lf 1335435) (lf 136901614297269) (lf 3244315) (lf 1335435)) (node (lf 100615582834835) (lf 15638012103) (lf 3449251) (lf 100615582834835)) (node (lf 1466531) (lf 1810587) (lf 16107044894) (lf 1466531)) (node (lf 62126769446953) (lf 132507057856689) (lf 13087801408) (lf 62126769446953))) (node (node (lf 110511187435657) (lf 9150449853405299277976) (lf 3522871) (lf 110511187435657)) (node (lf 1269787) (lf 15906513101) (lf 9664315408) (lf 1269787)) (node (lf 96218610196615) (lf 1859683) (lf 1335402) (lf 96218610196615)) (node (lf 132503030800529) (lf 134156727763122) (lf 1597536) (lf 132503030800529))) (node (node (lf 5435957257) (lf 12953518240) (lf 3440975) (lf 5435957257)) (node (lf 990878240020267148) (lf 63227757748243) (lf 10201186328) (lf 990878240020267148)) (node (lf 15637749927) (lf 127558852591782) (lf 126455514972206) (lf 15637749927)) (node (lf 4094107701) (lf 136905641238745) (lf 868430) (lf 4094107701))) (node (node (lf 12013723795) (lf 1745097) (lf 3539297) (lf 12013723795)) (node (lf 53328528777233) (lf 14832803989) (lf 136349911810076) (lf 53328528777233)) (node (lf 15906218155) (lf 136904835670185) (lf 133053121708086) (lf 15906218155)) (node (lf 100617327796375) (lf 3162371) (lf 16643981408) (lf 100617327796375)))) (node (node (node (lf 873787397950750854) (lf 101717107875993) (lf 3473695) (lf 873787397950750854)) (node (lf 84628054252200188107210760) (lf 15638143177) (lf 3219847) (lf 84628054252200188107210760)) (node (lf 1417379) (lf 1810525) (lf 11678277678) (lf 1417379)) (node (lf 132503030849709) (lf 132506722107568) (lf 12885729344) (lf 132503030849709))) (node (node (lf 614411) (lf 3959840795) (lf 3473729) (lf 614411)) (node (lf 10404224881745549475850) (lf 1504246261309063238) (lf 126453501706256) (lf 10404224881745549475850)) (node (lf 100617059360903) (lf 958565) (lf 16643981347) (lf 100617059360903)) (node (lf 1466419) (lf 16712114419) (lf 868419) (lf 1466419))) (node (node (lf 936845490254913676) (lf 614467) (lf 3342675) (lf 936845490254913676)) (node (lf 18144022470681) (lf 1089987672217763986) (lf 10201415704) (lf 18144022470681)) (node (lf 15637881001) (lf 66527500755017) (lf 136351119769646) (lf 15637881001)) (node (lf 12148170901) (lf 136905573990584) (lf 786518) (lf 12148170901))) (node (node (lf 29139004497941) (lf 1026937276964864194) (lf 3211625) (lf 29139004497941)) (node (lf 53330676293649) (lf 1540278906820018198) (lf 12214255646) (lf 53330676293649)) (node (lf 3288719399) (lf 7181459531) (lf 13087752250) (lf 3288719399)) (node (lf 100617260679318) (lf 3260675) (lf 16241279077) (lf 100617260679318)))) (node (node (node (lf 319495) (lf 136902151184565) (lf 3309861) (lf 319495)) (node (lf 119307817394325) (lf 12175328511995280900106) (lf 9663922192) (lf 119307817394325)) (node (lf 1482925) (lf 1810637) (lf 12885426211) (lf 1482925)) (node (lf 106114751783057) (lf 7718330451) (lf 131954281152576) (lf 106114751783057))) (node (node (lf 112709673787531) (lf 12550750362) (lf 3178821) (lf 112709673787531)) (node (lf 12550643867) (lf 62128917192783) (lf 85772107743256) (lf 12550643867)) (node (lf 6715398561535624495238) (lf 2007269) (lf 105564793733166) (lf 6715398561535624495238)) (node (lf 133603213615283) (lf 16712114389) (lf 16241279043) (lf 133603213615283))) (node (node (lf 3422724115) (lf 1663171) (lf 3490135) (lf 3422724115)) (node (lf 18144022437905) (lf 7852499029) (lf 95667980976156) (lf 18144022437905)) (node (lf 96218878664843) (lf 132506789404873) (lf 13087719478) (lf 96218878664843)) (node (lf 1499191) (lf 942139) (lf 16107044950) (lf 1499191))) (node (node (lf 954862087519248530) (lf 47834057990151) (lf 3506545) (lf 954862087519248530)) (node (lf 106113677861009) (lf 66526963769431) (lf 1597470) (lf 106113677861009)) (node (lf 11812593834) (lf 15906480301) (lf 12483076154) (lf 11812593834)) (node (lf 35737953558569) (lf 3482023) (lf 133056342933606) (lf 35737953558569))))) (node (node (node (node (lf 1335431) (lf 66524816023577) (lf 3424537) (lf 136355548954736)) (node (lf 47832447000599) (lf 7047094345) (lf 3252619) (lf 47832447000599)) (node (lf 417827) (lf 136903761928345) (lf 1875998) (lf 417827)) (node (lf 62126769446959) (lf 1657386792527724592) (lf 133053390143546) (lf 62126769446959))) (node (node (lf 13356032135) (lf 136901614182553) (lf 3359031) (lf 13356032135)) (node (lf 7969822186296669536392) (lf 14027432139) (lf 105562780467216) (lf 7969822186296669536392)) (node (lf 56628540203047) (lf 1585320401323098144) (lf 1335382) (lf 56628540203047)) (node (lf 132503030833297) (lf 133605898215603) (lf 704579) (lf 132503030833297))) (node (node (lf 3154370567) (lf 1441187618913386528) (lf 3211591) (lf 3154370567)) (node (lf 51131384569883) (lf 132505178546321) (lf 102264782405656) (lf 51131384569883)) (node (lf 7046897705) (lf 128108608643239) (lf 11677728814) (lf 7046897705)) (node (lf 8929043885775664726162) (lf 1693419988130267192) (lf 827470) (lf 8929043885775664726162))) (node (node (lf 10403094675) (lf 1646787) (lf 3473761) (lf 10403094675)) (node (lf 53330676293663) (lf 16443449557) (lf 10469769244) (lf 53330676293663)) (node (lf 4094042157) (lf 136905372803273) (lf 15369420854) (lf 4094042157)) (node (lf 101717107957927) (lf 1999068) (lf 868448) (lf 101717107957927)))) (node (node (node (lf 1597579) (lf 106115288719529) (lf 3326235) (lf 1597579)) (node (lf 100615582834823) (lf 14564335817) (lf 3506553) (lf 100615582834823)) (node (lf 1859747) (lf 14832787611) (lf 16241279006) (lf 1859747)) (node (lf 62126769446929) (lf 132506990739664) (lf 12885540928) (lf 62126769446929))) (node (node (lf 110512261177481) (lf 1531963) (lf 3350935) (lf 110512261177481)) (node (lf 17044376608787) (lf 15906611405) (lf 9664380944) (lf 17044376608787)) (node (lf 127005338443943) (lf 1035953273856082082) (lf 16107462768) (lf 127005338443943)) (node (lf 132504104607889) (lf 133605831098546) (lf 1876163) (lf 132504104607889))) (node (node (lf 792721505079361672) (lf 12953452704) (lf 3457359) (lf 792721505079361672)) (node (lf 2080595991) (lf 12470512450370236071954) (lf 10201251864) (lf 2080595991)) (node (lf 12416589993) (lf 127008761233574) (lf 11677810734) (lf 12416589993)) (node (lf 7852236853) (lf 136905641238713) (lf 16107044942) (lf 7852236853))) (node (node (lf 12013756563) (lf 1876169) (lf 3359079) (lf 12013756563)) (node (lf 53330676293661) (lf 1540279456911474758) (lf 286750) (lf 53330676293661)) (node (lf 15906250925) (lf 8855486620552901755048) (lf 136351656640566) (lf 15906250925)) (node (lf 101167352135846) (lf 3187075) (lf 868453) (lf 101167352135846)))) (node (node (node (lf 73735) (lf 136901614297257) (lf 3490079) (lf 73735)) (node (lf 101715631349911) (lf 14564270217) (lf 3383707) (lf 101715631349911)) (node (lf 1417385) (lf 53332555767837) (lf 12215148598) (lf 1417385)) (node (lf 106114751783081) (lf 1085497268139327664) (lf 15369502784) (lf 106114751783081))) (node (node (lf 11476770955) (lf 102816351084699) (lf 3506497) (lf 11476770955)) (node (lf 102814874558611) (lf 1712209) (lf 9664544784) (lf 102814874558611)) (node (lf 127005875364007) (lf 1876195) (lf 16644333688) (lf 127005875364007)) (node (lf 92487031319405306755432466) (lf 136905641320629) (lf 1597546) (lf 92487031319405306755432466))) (node (node (lf 7674638256168252833928) (lf 680003) (lf 3359063) (lf 7674638256168252833928)) (node (lf 18144022470673) (lf 5973385299) (lf 133051108442136) (lf 18144022470673)) (node (lf 15637749897) (lf 66528037642313) (lf 102266795671606) (lf 15637749897)) (node (lf 16443154611) (lf 136904768684216) (lf 1876054) (lf 16443154611))) (node (node (lf 46731190542357) (lf 1630279) (lf 3285391) (lf 46731190542357)) (node (lf 88521223381137) (lf 1777753) (lf 12482723870) (lf 88521223381137)) (node (lf 97318524510375) (lf 1941613) (lf 12482887738) (lf 97318524510375)) (node (lf 1515577) (lf 3293443) (lf 16242221170) (lf 1515577)))) (node (node (node (lf 581639) (lf 136901614280857) (lf 3162407) (lf 581639)) (node (lf 119307817394313) (lf 13758980235) (lf 10939924496) (lf 119307817394313)) (node (lf 1876141) (lf 1810589) (lf 12886237248) (lf 1876141)) (node (lf 132504104607919) (lf 7718199347) (lf 133053792796736) (lf 132504104607919))) (node (node (lf 3154370577) (lf 102816283967642) (lf 3195205) (lf 3154370577)) (node (lf 12550627475) (lf 53331750412305) (lf 10200793112) (lf 12550627475)) (node (lf 8486285992611741450374) (lf 1892455) (lf 11677491246) (lf 8486285992611741450374)) (node (lf 102816619585683) (lf 16712114357) (lf 16241942642) (lf 102816619585683))) (node (node (lf 5570224147) (lf 1728707) (lf 3539287) (lf 5570224147)) (node (lf 35736342749209) (lf 7852433429) (lf 102265050841116) (lf 35736342749209)) (node (lf 102815948431499) (lf 132506789404841) (lf 12214452278) (lf 102815948431499)) (node (lf 1396146674501828646) (lf 876603) (lf 16241279062) (lf 1396146674501828646))) (node (node (lf 1237015) (lf 98531217785703672605851654) (lf 3539313) (lf 1237015)) (node (lf 88521156264080) (lf 53332287348761) (lf 639006) (lf 88521156264080)) (node (lf 11812593830) (lf 1080994217999302828) (lf 15369453626) (lf 11812593830)) (node (lf 35737953558553) (lf 3514795) (lf 16107044970) (lf 35737953558553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d2305c2bd0569 0x125c237460d851e 0x104624b841088df 0x92421cc4010871) (w 0x1846056823a8c1f 0x10cc309c48d0915 0x185e12483c70c2b 0x122e245848d08c9)) (q (w 0xf1230cc3c90656 0x1044231461b86a6 0x187e24b84888c3b 0x44422184610839) (w 0xff4239462184ca 0x187e30f842688e7 0x123a153c2a70c19 0x100420c448f87fe))) (q (q (w 0x23c09a81f28803 0x188e0c382488833 0x38e07380e30961 0x189608681c30029) (w 0x5f2313c20103bd 0x5b41f24629832a 0x18b609b834a8c57 0x48a317c3b50759)) (q (w 0x149c00a46318436 0x11ac23446338b52 0xca431bc4370c6b 0x113e23d844e8c73) (w 0xca21fdc3fb0851 0x147c00a44298c3a 0x16b400a447b8b1a 0x146c00a451f8a52)))) (q (q (q (w 0x5bc127451b8aea 0x884318452987d2 0x18ee19e83e48c63 0x125c213463d8676) (w 0x123e24783c88c7f 0x10c2320c6150791 0xffc21546438c7e 0xf8a322c41703c6)) (q (w 0x1162323c33b067a 0x19262098459891a 0x125c22b464b85e6 0x19361fd841288af) (w 0x145e2ae85170029 0x1132247c48f08b9 0x644127444d88b2 0x158410085e08c9f))) (q (q (w 0x4dc0fa46518b22 0x195618e82748ca7 0x158c2b082fd0add 0x196622b84628caf) (w 0x17b21ffc3ff082d 0x105e2b185930402 0x149e2eb85270245 0x8e232dc43d04c9)) (q (w 0x18c232ec10b021a 0xf52318c65d0c7a 0x30411e465d876a 0x92c0b482388cbf) (w 0x198e19e83aa8cc3 0xe411c4665866e 0x67c12546678476 0x19ae1da83aa8cd3))))) (q (q (q (q (w 0x112a336c13702fd 0xed41e8444b892e 0x19be1bc8392892f 0x19c6097835f0699) (w 0xd32339c1a5049d 0x150400a4675826e 0x149400a45158a2a 0x75403e45258b4a)) (q (w 0x19e60b0817c8cef 0xdc209fc109027d 0xdc61c983910522 0x19ee095819702fd) (w 0xf4a33ec1b90471 0x7c233fc339067a 0xe52340c08d037e 0x11e2341c28f052a))) (q (q (w 0xbf42aa468587fa 0x47411546878a8a 0x74c11d4689822e 0x1a360ad817c8d17) (w 0x420d849307d9 0xd441e3468f8222 0xfbc1f680008d23 0x100c21381e087db)) (q (w 0x78c30f83ca87df 0x5960b481648807 0x109e0ff820109b1 0x92230fc2050791) (w 0xff421a46938402 0x11e612483fd88f2 0x13e234ac3b107cd 0x8042e046978402)))) (q (q (q (w 0xc6c32a46998b1a 0x91432181e08cab 0x1a6e18a86948c87 0xb5234ec16f02f9) (w 0xddc1f442d585c6 0x1a8617583e88d3f 0x10f4228c49308a1 0x1a8e1d883c8887b)) (q (w 0x1682352c3bd07cd 0x123423846a7840a 0x1aa6021858e88e3 0xb9e173829704e9) (w 0xf22355c1170459 0x5541b746ad8602 0x52357c3d107aa 0x1742260c4cb0982))) (q (q (w 0x44c00a46b1875a 0x9340a7822a8227 0xcb41d546b3849e 0x1ad60e081f4865b) (w 0x9d2197c337065d 0xa0a017c11b005e 0xb0c195411b8516 0x1ae6235847c8d6f)) (q (w 0xf5235dc2ff064d 0x14a35ec3d102aa 0xbc2158c2ab0562 0x342324c0d10c92) (w 0x7041d746bf810a 0x75c1d283c08d83 0x190632082448d87 0xbcc362c6590655)))))) (q (q (q (q (q (w 0x1b2607c824c8d8f 0xcaa365c1d70471 0x2cc068461d8c3a 0x21417f864a8d9b) (w 0x1ae423446cf8d7e 0x1ae60da81e088d3 0x344326c64d03c1 0x187630e80d08da3)) (q (w 0x22c325c64b01a1 0x4cc1af834a8da7 0x1b560d482508267 0x7ca36bc0db09b9) (w 0x99236cc131042a 0x1b5c0684445888a 0x1b1a36dc0ad017a 0x117236ec08701e6))) (q (q (w 0x10ec216445d88d6 0xe0c2348324885b 0x1b860d5824a8dbf 0xe1a371c21707ad) (w 0x8c09f46e5857a 0x34209fc1ef03e2 0x118424146e78116 0x120e13283b30886)) (q (w 0x1954374c3b507c5 0x1bb60a6836e8dd7 0xf12221c44304c9 0x10f413246ef8916) (w 0x384363443d859e 0x22c0f046f1810a 0x7c401181ee8de7 0x19de03486768deb)))) (q (q (q (w 0x4f2197c10f065d 0x4240a0413d8212 0xf0619e83c08283 0xa0a198c10f0661) (w 0x4340e3428384b6 0x58e0858162838f 0xdfa0e2c10d0389 0x974150437f8676)) (q (w 0x97612e82a68543 0xdca153c33906dd 0xcf4173436f8672 0xb5612f82d485cf) (w 0x46a0b2c10b02c9 0xcf4361411b84b6 0xd66199835886e7 0xa721d9c3350765))) (q (q (w 0x41c0db429d84aa 0xb3e12b82ce836f 0x9fa094c1050251 0x23c36c427f84a6) (w 0x1b6617f86dc8d87 0x21fbc3f70001 0xfc400043f987f2 0xfce1f9800087e3)) (q (w 0x442000c3f50001 0x107408843f58836 0x106e21f82648223 0x101a132c44104c9) (w 0x11ac2044407891a 0x102e21d840a8813 0xfc220ec493083d 0x125420d43f1892a))))) (q (q (q (q (w 0xfce24383f28837 0x992000c4770001 0x11841fb426588ee 0x107e230844287ef) (w 0x1092207c42f081d 0x10bc1fc4425885e 0x426084801487f3 0x52087c10f0029)) (q (w 0x43400a410b8216 0x45608a8014821b 0x52217c4f10029 0x14bc00a443b8a66) (w 0x110629b8014887f 0x52221c52d0029 0x1c0914015893e 0x360068122800f))) (q (q (w 0x48a008c0110245 0x98419741238a42 0xcc619b833088c3 0x43a1b9c2e306e5) (w 0x16bc091410f84c2 0x10be27e842e8247 0x10fa21dc5bf0875 0x1704220443f8b76)) (q (w 0x110e2db84428883 0x1b3a00ac4ab0029 0x1c086446b81c2 0xe40b14477801a) (w 0x108e1fb8422890f 0x782246c2a907d1 0x18541e54493885a 0xe3c0c183510492)))) (q (q (q (w 0x1c28a44958726 0x69424fc00d0022 0x93412782210436 0x6d419644ab8a96) (w 0x13c61a381ee865b 0x3040f7813b0a29 0xde41f445218382 0x14be0e0823a8a5b)) (q (w 0xbc2299c0850c91 0x1a541e44537810e 0x115c2ddc4890b5f 0x154c1ed854e8c2b) (w 0x9241fe83888aa7 0x1b76108824c8d9f 0x39c070853d0986 0x127e2a5849e8def))) (q (q (w 0x9d20a3c14706b1 0x93a190c3210646 0x3c429e84a1035e 0x1bda1acc0d301e6) (w 0xa441c846f781a6 0xeec1d546f98726 0xd400d83f88df7 0x12ac29e401b856a)) (q (w 0xd6426180d301de 0xb3c00d84548957 0x6e17782f300be 0xf2202fc2a90541) (w 0x93a0a3c3c5028e 0x11d40a346fd81f6 0xd414e41478836 0x18dc1934035856a))))))) (q (q (q (q (q (q (w 0x1084094429d848a 0xd3c146834a8837 0x11d624682a0851b 0x124403f840101a1) (w 0x7dc09d83c90d6a 0x2b405f85210a2a 0xeb41d884750626 0x123627981c10dee)) (q (w 0xae416c8695028d 0x192430e83270576 0x104406d861308c6 0x2f436d84dd0826) (w 0x22c23a8313015a 0x14fc2a4848d0a72 0x153c1ef853b067e 0x1514343855309e6))) (q (q (w 0x8f20a3c3810aaa 0xae606083130076 0x153c1ef853b028e 0x2f436b861c828f) (w 0x22c23a8313015a 0xf7c29d848d0a72 0x1a1c2a984f30a9e 0x154415e85550a8a)) (q (w 0xf7c29d82b9028e 0xe9411d41478a9e 0xe9618882b987ce 0xf7c29d8553028e) (w 0xec15041478a9e 0x1241fb841a88eb 0x79405880af0406 0x14e404586e703c2)))) (q (q (q (w 0x10b411d81b50382 0x36c193846d0802 0x144c29f830d09e6 0xcfc34385450aaa) (w 0xc541ef853b0aa6 0x153c0a3831f09ba 0x106e1ef854e828f 0xcbc360448d8a76)) (q (w 0x154c0a3848d0a82 0x152601d81628a43 0xc4c1f4823d02da 0xbcc22f84010db6) (w 0x13cc29085390116 0x153413d8687091a 0x186a246c545028e 0x184c00d82ef05b6))) (q (q (w 0x118c232844b08ae 0x6e13d82bd064a 0xbca16dc0bd0475 0x70422b85390116) (w 0x14ec193823b08c6 0xc7c26e841b01b6 0x123418a830d09e6 0x153413d85530d0e)) (q (w 0x14ea20dc545028e 0xc442a783df0572 0x1372188c41b0aa6 0xc9c2a8831f0956) (w 0x119418883150036 0x106c16582ef08b2 0xe640a3854d04f6 0x1554289853f0aa6))))) (q (q (q (q (w 0x34200dc6870a8a 0x10b435c41478852 0xeec0de83aa8623 0x10a605c823c8837) (w 0x7ba225c27b05dd 0x19403e448d8382 0x8fa032c0a90156 0x6c2a340ab88ea)) (q (w 0x11d6109824a8037 0xd2c1a480270279 0xb3404482f48957 0xc1c18282748113) (w 0xb94155860c859b 0xefc10683d28557 0x14861df83e68a27 0x14fe11e806f038d))) (q (q (w 0xfe422445558472 0x22401a80450092 0xd8c371403584f6 0x130c04385388113) (w 0xeba224c217044e 0x11a4194460d85a6 0x18de04180d08c37 0x1ba415e83770dbd)) (q (w 0xa541ad86550aa2 0xbdc2a5854106a2 0x1ae615083128d0f 0x14e40f0808b09e5) (w 0x1b5e0fb81b50382 0x1ba4290837d093d 0x152c2a0865504ea 0x130c04284f28db7)))) (q (q (q (w 0xbc422486db060e 0x1b5c1d682cb05c2 0x11b4231842d08ae 0x11262a283b505ee) (w 0xdec0d6821f093d 0xd641c783950986 0xaf415f85510942 0x11241928327056e)) (q (w 0x1a1c1e983df0a76 0x154c1da82f70a8e 0xf9a192c54f0036 0xed41928359862a) (w 0x1542192c01b0aa6 0xdd437483790c16 0xa541a1865504ea 0x14ec36b83d306a2))) (q (q (w 0x10b4227847307be 0xb84177845f08b6 0x9ec1d483ab0596 0x1514192854d065e) (w 0x150417b83b50a9e 0x151c00d85530a96 0x1b7c1bb83e485c3 0xe0c077861a864b)) (q (w 0xf9418f837709ba 0x130c112853d07ce 0xaf42a2832505fe 0xf441a883d50a8e) (w 0x6c2a982e1076a 0xdd61bd83e4864b 0x195413a83790dd1 0xd9c19783a905a2)))))) (q (q (q (q (q (w 0x1504192855106b6 0xb841da83d10a96 0xed41ac801b0aa6 0xa9a00dc01b0aa6) (w 0xef435742e182a6 0xbfc29b432584da 0x127e35282748893 0xc9a250c469070d)) (q (w 0x183c236448b8916 0xe0c234832a8987 0x11a617e832a8707 0xf5a26ec6ef0655) (w 0x14ee1b18537844e 0xdfa2a0c11706fd 0xed41f3454b84e2 0x153e312823a8a9b))) (q (q (w 0xf5200dc01b0a85 0xaac1e84543877e 0x154e1dd83e68aa3 0x1ada30dc16f07c9) (w 0xcba250c2c30942 0x8f2197c17f0272 0x81c2b7468782c2 0x1abe025855e8d4b)) (q (w 0x19ba35bc04b09e9 0x104251466f858a 0x4400685168daf 0x2f411e46db8ace) (w 0x1b6e00386da8dbf 0x5f2377c0410abd 0x5940c046f78342 0xc54193416582fe)))) (q (q (q (w 0x159e2b386da8dff 0x1b6e0d4822104a1 0x93a380c21b0499 0x70c11d47038346) (w 0x1836312860c8e0b 0x8e228bc55d0a2e 0x136a037c23d00de 0x75c0e3470781da)) (q (w 0xd4409284028e13 0x5f2385c349069e 0x6541b8470d82da 0x1b40864371822e) (w 0xea40eb81c48e1f 0x4240c04711875e 0x53409e47138216 0x17e238ac349069e))) (q (q (w 0x75c1f247178cfe 0x1c6e0d2824a8e33 0x179238ec0430961 0xd9c1c7471f824e) (w 0x10c025849c8e43 0x13fc01f84ac8087 0x1c8e02980438086 0x140a1c1c2bd0705)) (q (w 0x1c7c2b147258096 0x1c9e04582f08e3f 0x129a02bc0570085 0x1ca62c984f901ca) (w 0x136a395c14f07a5 0x12c27c472d81de 0xe741a1472f8b1e 0x1c21d439d85de))))) (q (q (q (q (w 0xfa2398c5f7001a 0x1a399c377062a 0x146a39ac1970322 0x146e2bf800d000e) (w 0x1c085810902f5 0x146a39bc123001a 0x4439b451b8022 0x1ce609a81808e6f)) (q (w 0x141c003800d085d 0x11ea39dc5070022 0x165c003800d0022 0x4d404781f48e7b) (w 0x122e24583c88e7f 0x1642141c28d0505 0xf022ccc59904f6 0xdec1b846a18d42))) (q (q (w 0x1d060ad823c86e3 0x53c3a1c14b02fd 0x1d1e0e982388e8b 0x1d2610e8223000d) (w 0xdfa3a5c3b507c9 0x1d361f383e5055e 0x1cec096c12d02fd 0x1c1403883ac8e9f)) (q (w 0xc0c07884a080e3 0x1d4e09c817e8ea3 0x56c0b0874f0215 0xb223a7c17d09fa) (w 0x1d5615682910716 0xfa23abc02302fd 0xa5437647598caa 0x1862376c3d307aa)))) (q (q (q (w 0x10c279475b85fa 0x1b2c01c823a89e7 0xaf4194475d83ae 0x61c1a983848ebf) (w 0x69c0d6873a8ec3 0x1a1434f83868ec7 0x13ca34fc32b08ce 0xdec37c82c7032a)) (q (w 0xdec28384fd0eb2 0x1d961df83e489e7 0x1d9e3a384870d15 0x13f41ca83670ca9) (w 0x143a3b4c5210a0e 0xe2c2a8476b87b6 0x1db628384fd0717 0x13e407984c3064d))) (q (q (w 0xb340fb821d097e 0x13f41e883d305ee 0x140c18a83bf0a0e 0x1db43b48183071a) (w 0xefc2908765055e 0x1da61da876a8987 0x1dbe35e876d8a16 0xaac1b4814f0729)) (q (w 0xf4a3b8c4fd0a0e 0x1dbc28587710ed2 0xf6c285476986d2 0x1dc6111824a8edf) (w 0xf9a3b7c76f0a1d 0x130c39d87690eda 0x1da61ee850e8987 0xf9a3b6c3bf07a1)))))))) (q (q (q (q (q (q (q (w 0xf7c28547738caa 0x9d23bbc4f70eeb 0x60c3074779858e 0x1df61b1834a8ef7) (w 0xe4a3bfc26b06dd 0x6440be44f389e6 0x162418084c68f03 0xbf418084d08f07)) (q (w 0x136417f85ec8f0b 0xc0c26747858f0a 0x1e163c285e10baa 0x1e1e2f382ff09a9) (w 0x1e2626b82ff0bd5 0x5fa3c5c1910495 0x18da3c6c153029a 0x44221463781aa))) (q (q (w 0x8742f88749001a 0xc241e847498446 0xcf43c7c2730672 0x3d4281479184de) (w 0x128a071c0e3093a 0xaf419546ef8dde 0xcc613083308f27 0x1c02071c0e30e51)) (q (w 0x3f436d470181f2 0x11de00884768e53 0xc921b8c11f06e1 0xbfc378427384e6) (w 0x1bb633f86ec864b 0x1c223bc12308ed 0x2419740718386 0x1bc60b6837e865f)))) (q (q (q (w 0x146a3cac6890495 0x824125451b8afe 0x1e66092817e8f2f 0x1e6e19c833b0721) (w 0x1bb60f981370dd9 0xa361a5828d06dd 0x1c4a1b7c2bd0a05 0x1cd43cec00d0022)) (q (w 0x1cd60c881970246 0x1c00680110881 0xa0c1a744418bf2 0xd3e0ad86288507) (w 0x8ea279c37b09e5 0x121c11d406b80d6 0x18a608e867d090f 0xdd233ec37b07d1))) (q (q (w 0x8e23cfc37b0d42 0x4408747a182da 0x1e8e19b8007001a 0x4223d2c1b908ed) (w 0x48c00687a78022 0x88c0cb824a8f53 0x2c405783f88f57 0x68c0d487a487f3)) (q (w 0x1ebe0e082388f5b 0x704246802303e1 0x4c43d281f08f63 0x4d40bf47b38046) (w 0x1a8635083e48f6b 0x1d34350854b0781 0x24007842e8a97 0xa4414783d68f6f))))) (q (q (q (q (w 0x152c0b786a08523 0x1eee095817e8f73 0x58a3dec13703dd 0x21c20147bf8016) (w 0x1302201c2050602 0x1c269800d0022 0x1c22144c189a6 0x134e2f88011001a)) (q (w 0x1f0610a812b03e5 0x1f0e00880070215 0x4400680070a49 0x49c2af47c58b92) (w 0xf7c2e647c78b96 0x15da3e5c5770f93 0xe341e947cd87be 0xf7c26947cf87ca))) (q (q (w 0xc9c2f5451b8a36 0x1f3c12547d187b6 0x1cc41ed84d28f9f 0xed41df87d38022) (w 0x69437087cf067a 0xed41e946e18496 0xf7c1ee86008f9f 0x160c1ed85868fab)) (q (w 0x19ac3e945878faa 0xdec3d1833b08ee 0x1f4e370821d0446 0x19ac39883db0e91) (w 0x88c09187a3021a 0x1a3a4c6e1043a 0x88c10e87490c76 0x323a4c7d30dc2)))) (q (q (q (w 0x88c3e987490c76 0x1e3a31dc6e1043a 0x4419e822504de 0x1b8410e82230c76) (w 0xe441e783748447 0x1f4c11181a50dc2 0x22c04184ce8447 0x44003851e84df)) (q (w 0x2142bc43cf801a 0x158231dc4c709ee 0x9be13784c5010a 0x37606e80e10961) (w 0xf3a00ac00d0029 0x4439843cf8bc6 0x1b8601f85108bc7 0x1d82398c08b03c5))) (q (q (w 0xcb223cc18708f2 0xf1c31383450762 0xcb630983fb08e2 0x17121a2c04b0b89) (w 0x1c942e243c78e3a 0x1d74035810888e3 0x7640f781f10046 0x11c42a3402383ae)) (q (w 0x109621284848a8f 0x121619e833907a1 0x15402881510361 0x5460ce824e80ab) (w 0x189e11c81e702f5 0x1c9610f82270f89 0x1aaa3a4c1c10759 0x66429346ab823a)))))) (q (q (q (q (q (w 0x1d4c319475d8326 0x8601081288ec3 0x1e3e1a5878d0519 0x1f4e2e1804b0a01) (w 0xf4a3eac12d0c65 0x4bc3be435b86b6 0x66c0ca85268efb 0x1f660c1817c8faf)) (q (w 0x5fa3edc041095d 0x4940bd47dd825e 0x1bf60ce86fc82f7 0xca23efc1d30cd1) (w 0x18d43f0c3870e66 0x10d621a84370d0a 0x1f8e2bc83df0bb5 0xeb23f2c6f90ca9))) (q (q (w 0x10741fa47e78616 0xda416683d6883b 0xb323f4c22706f2 0xed41ea87eb863a) (w 0x1fbe0ec83e68fdb 0x9d23acc6f90eb1 0x1fc61c98683055e 0xeca3f9c21d0499)) (q (w 0x1cc0e244818902 0x1fde13785008feb 0x7123f8c2e50fe1 0x1de20e2c3a905a6) (w 0x1d5c3194779858a 0x6ec1dd87e68c67 0x1f3c14a82e08eaf 0x6ec37d42e18cba)))) (q (q (q (w 0xd7416383948ff3 0x1fee025854486bb 0x163a211c423036d 0x61434947fd8082) (w 0x10a60b084288d27 0x1c006810903e9 0x7d63d281230022 0x1b9c19380c70489)) (q (w 0x18fc1ff86350862 0x64c34640c78856 0xfcc20680b48863 0x144402585d287e7) (w 0x1ffe060823e881b 0x8f23a4c2cb0e91 0x103c22a480182da 0x2d603182cf016a))) (q (q (w 0x103e129825705e9 0x4940ba817f0035 0x18421141758306 0x62c1244061820e) (w 0x1934373410783fa 0x12c2e6418b8116 0x56c22ac01b0847 0x2016025801a9007)) (q (w 0xfd2403c02b014d 0x1241f9480983f2 0xaec363480b808a 0x6a13cc27905f6) (w 0x10425c42bb8e5e 0x21c321480d8ba2 0xa54184480f83fe 0xb961ea83d305ca))))) (q (q (q (q (w 0x173a357c6af09e9 0x1a9426248118096 0x1a9c26446a5884e 0x21c25f4427884e) (w 0x1aa425346a784de 0x204e0cc87ba8d53 0x1f0e091800d0f85 0x20561df821f07a9)) (q (w 0xfa40e3816d0f7d 0x1b405348178a9a 0x19741de81c70cee 0x205401582270d7a) (w 0x2066242881508ee 0xc9a1c2c3fd0709 0x184c31a83c90d36 0x11da1fec433086e))) (q (q (w 0x18234dc1a7035a 0x5d4124481b8396 0x82c0fa481d8872 0x8c1f2481f842a) (w 0x207e40f81f09043 0xfa41d883150915 0x205c11d482387ca 0x1b7c18f80bd0a42)) (q (w 0x19542a648178206 0xbdc18383830b4a 0xcec1e9865d06a2 0x8f21c1c3b506ee) (w 0x5b41f38825861a 0xdfc1598052904f 0xf4c3aa836902a6 0x206423b809f0142)))) (q (q (q (w 0x3dc1da81bd104e 0x5b429f48298676 0x58c037453f823a 0x1d341df81c70016) (w 0x1cc189406f8a7e 0x16dc1ed843a9057 0x240078013105b 0xde41bd8819059a)) (q (w 0xcec07b882900de 0x20be02585a49053 0x15b4216881d0e61 0x7dc19483db08da) (w 0xb402980a7056e 0x5a40b58803059a 0x8f418a831d0caa 0x17420b5c11f07d2))) (q (q (w 0xaf42e8c5cd07b6 0x5640c188110d3e 0x6c19887150282 0xf3412e838f000a) (w 0x11dc32a83e30626 0x27c050811b0cfe 0x206417b8307060a 0x1a4036807302d6)) (q (w 0x71c0028013017e 0x34c41487650e96 0x8e2034c81701ee 0x1a43d08073890e) (w 0x46e186823a813f 0x1f9c374414187d2 0x12c2e8416b876a 0xda40d6839084bb))))))) (q (q (q (q (q (q (w 0xf362fb85e2860b 0x1cbc034809f0281 0x1a600d83450036 0x130c05083830a19) (w 0x34c1da88271032 0x130c037409f81ee 0x1dba037c09f0a7e 0x1882037c06f0e96)) (q (w 0x90c17d82f90632 0xcac3af81f903fa 0x10e431a8623048e 0xaf41c3847f08fa) (w 0x1e84261850d030e 0x141427d84ef06ee 0x136c0378141013f 0x140c27c84f509fe))) (q (q (w 0x34c40b80f700d2 0x5a43ac40698036 0xc12037c801047a 0xc3433e40a18fd2) (w 0x1fac40a406f80de 0x80425140f78a42 0x152418941fd8976 0x8ec1f483731002)) (q (w 0x1b7c18f80bd07ce 0xe7c1d886b085f3 0x124439383c90596 0x78440e81b508be) (w 0x80417e80c703c6 0x157c2e984e30116 0x10d431140c789fe 0x143217dc187057a)))) (q (q (q (w 0x1adc10082fb0096 0x12c2884305881a 0xe521f1c01b073f 0xee415b827506d6) (w 0xec43b181c70c32 0xf9c36584fd0e76 0xc3405f82370316 0x10360da82fd015a)) (q (w 0xdce1f383730625 0xb1c236877b00a5 0xc5432a8327005a 0x3c01d803706e6) (w 0x804206823d02c6 0x6c35b807305fa 0xdec1bc83e3081b 0x6c19d80c7060a))) (q (q (w 0x804411430585f2 0x31c1cf86b705fa 0xbe400d80d3060a 0x40c238801b0e5e) (w 0x1a600d806905f2 0xb54189803b00bd 0x2f41f3854d07d2 0x174202fc6df063e)) (q (w 0xc1610c80d30706 0x28403787a500e5 0x19fc2d283050b9e 0xf6c302406f8432) (w 0x12c3b743058bfe 0xb5616a8312873f 0x12c28683830edd 0x3c41643e38432))))) (q (q (q (q (w 0x6e423b86c30142 0xf8c1bd80730382 0x1a0433f80d300de 0x1c3a037c01b0432) (w 0x29c3d2808f02be 0x9d41eb802d06da 0xf8e10c867f059a 0x1f41f1882f0f6d)) (q (w 0xc3418e82eb047a 0x17c1f483e50282 0xbae3b282190d02 0x341f1c10903dd) (w 0x1bc175447d800e 0x17c08184710036 0x6c03482190d02 0x70440086a080df))) (q (q (w 0xbae31e823b08ee 0xb24086802900a5 0x1ebc1e0826d04d2 0x1e840b8837d02de) (w 0x1a0408e816d0cfa 0x44a238c3e907ce 0x11dc3d983c104d2 0x7c40f981c10372)) (q (w 0x10bc02585248227 0xf9c2388113011e 0x18f4340830d0182 0x195416380528227) (w 0xec1b981ad006e 0xac2a58163001e 0x6e435082eb1002 0x44c11e823b0382)))) (q (q (q (w 0x17c2029c01b0c7a 0xf6c221411387b6 0x14c08142698876 0xdce034806f05f2) (w 0x174c2e784790b95 0x1d6c2d044438b1e 0xbee18282bd05f6 0x17b42f484790bc9)) (q (w 0xa3422182fb0b26 0x1e843d781e70662 0x19f41d8837702da 0x7d418683e707d2) (w 0x82c0fb863d05d6 0xdcc04b821503eb 0x34c00d806900de 0x1be08b82ea80d3))) (q (q (w 0x1a600d80690fa5 0xdec0d387e50cf9 0xc6418b8444812f 0xbee3d2881e85d7) (w 0x13da182c0430035 0x1f221b9c5770096 0x13cc26144438096 0x11160c181870a1a)) (q (w 0x6c1b984430ee9 0x80414e406980d2 0x12c2bb429d85fa 0xd161a2801a86e7) (w 0xcce19a83330789 0x6c19ac44306e5 0x110e02084b086e7 0x11c611c87a10f85)))))) (q (q (q (q (q (w 0x18f4238853f08ed 0x121e12183f488f3 0x14fe186854d0ba1 0xacc1bc82ad00a9) (w 0xc1c16686eb06fa 0x17242d285d10cba 0x174202ac069060a 0x1c9429f88010e96)) (q (w 0x2843e2405580aa 0x17242d280f7012e 0x15417c80c68143 0x8f202ac0e70b86) (w 0xba433b40c782be 0x23c37a80a90146 0x1e9411d40298052 0x8ec0df805e8147))) (q (q (w 0x7d202fc0bd05f2 0x23c36180290432 0x30405f85248053 0x26c0d8804e8153) (w 0xf5417d813f06b6 0x8c11f80370232 0x5aa011c11d0372 0xb5209fc1c10706)) (q (w 0x195416483d3053e 0x144027829102a6 0x2241398064809f 0x4fc027803d059a) (w 0x31c2e787c50056 0x16942e480230142 0xa434085250152 0xc1402a85c300be)))) (q (q (q (w 0x14c034801b01ce 0x1f12011c30500aa 0x86410a820b00de 0x17c01480a90046) (w 0x1a418280550b86 0x8e40280e70036 0x5600380110029 0x11f2014c36907ad)) (q (w 0x4341f1402b88ee 0x8e0118372807b 0x42a027c3fd0491 0x14611c86670dea) (w 0x27a011c0230689 0x15341f480ef038e 0x2f418680bf09b6 0x1fa4006816280a7))) (q (q (w 0xed43a588270e9a 0x8f202ac63d01ee 0x18f407b805500a6 0x3bc027405389fa) (w 0xbe417e820109b6 0x14c3b5404f8a22 0x140402784ff0a16 0x8c27a80230036)) (q (w 0x3bc07a849a809f 0x15638c86a080a7 0x13e011804f09ed 0x50202fc1c10ed5) (w 0x1dac0e080730f42 0x4ec08740658a16 0x8c032406988c2 0x13e011804f09ee))))) (q (q (q (q (w 0x13fc20682f90e59 0x1114279866f0a22 0x61c28685070306 0x1962808185093a) (w 0x13da014c2270051 0x8c00d804f00ca 0x1f0c23b823880cb 0x142c02f807280df)) (q (w 0x60c27b850d09e6 0x8c00d8065030e 0x8042e9404f809e 0x8c3ba405f8abe) (w 0x4421f404f809e 0xeaa032c00d000e 0x140a044c3a90fea 0x8e15d804f0046))) (q (q (w 0x1382027c1b503c9 0xf6c2cf409f81b6 0x3f402140a18b36 0x31e0b487c28153) (w 0x6c01180a90499 0x3de1ed85da81eb 0x11e4350410d8bbe 0x894110821b0b0e)) (q (w 0x142207ac02301ea 0xf6c2f5413b8096 0x88c301413f8bce 0x464153416b8bfe) (w 0xed43e783070112 0x22611282230cba 0x88410d86730a35 0x6c60548185849a)))) (q (q (q (w 0xc7c11085290a35 0x7d638080f90d92 0xbf406d80b30c39 0x142c274808b057a) (w 0x160c2b485ff0c06 0xaf417e86c6847f 0x13dc045827b01b6 0x160426f85850b12)) (q (w 0x1f2c11f83df0aae 0x6c0d887e303ea 0x8c07a84610112 0xa34003813c8113) (w 0x54c0a4834a8363 0x1c420fac22104a2 0x4f429480050616 0x89410d828d0362))) (q (q (w 0x7d42558339049a 0x16241ef8602827b 0x36c072849a8363 0x86c0d187a283eb) (w 0x10c36d824d049e 0x2a400d8185027a 0x22407a801b0046 0x3d608e874c8113)) (q (w 0x18c429481691049 0x1ca09ec24d049e 0x11c40a0418588ee 0x2a409e423f8c7a) (w 0x22601180890036 0x4f62ab83df0ad1 0x15ea139c1a30e39 0xaee2f3829f87be))))))))) (q (q (q (q (q (q (q (q (w 0x9cc31842c98112 0x8c2e2824f049a 0x2a416480890036 0xaa044c01b0046) (w 0xf9a008c1230022 0x1b72015c3bb0eae 0x8c044801b0152 0x7d4383849c8047)) (q (w 0x2a606d86cc8113 0x42206bc0d709cd 0x7c40f786f5011a 0x9ce1dd874c83eb) (w 0xb941f342c9823a 0x132217dc3bf05ab 0x12fa182c0e701c2 0x12f219cc0e701e6))) (q (q (w 0x136a1a2c0e101b6 0x3a61a284bf01d2 0x93412581af01fd 0x1962f98064868b) (w 0x75c314804b0f99 0x5cc3a6833d0022 0x3fc0d181a90846 0x8c1a2824d0496)) (q (w 0x70412e434b82e6 0x8241078335047e 0x7043b7425d8696 0x1ddc1078209047e) (w 0xeec3b484f6866b 0xe1c1bb83e51042 0xc0c19584670d0a 0xd2e27e8023097e)))) (q (q (q (w 0x1cec1a582fb0a21 0x60c1b781a30352 0x934125850d01fe 0xcd427f8023068a) (w 0x8c074817304ba 0x3ec381425d82e6 0x1f1419ac04305f7 0x974104820f0096)) (q (w 0x93407d8042868b 0xd1612e83450697 0x82410783350e75 0x9741a5834504ba) (w 0xcd6106854284bb 0x521a2c25d0e5d 0x3c425f40158966 0x38424c40f181ca))) (q (q (w 0x11da078c0f1093a 0xf7c2c2434b8e2e 0x4743cf435b8bfe 0x16041ef85fa86df) (w 0x48c00387a686e7 0x186c3a6400d801a 0xf8e1ee86088707 0x7c40f981490f49)) (q (w 0x6ca1fec63d0496 0xf7c26a41b382de 0x10425d440d898e 0x10fe07e86d48847) (w 0x12ea222c7870bb5 0x77435344718dc2 0x11f6111836e88f3 0x25a035c06d00d5))))) (q (q (q (q (w 0x1e6c3f8406d823e 0x126e0b687c2812f 0x932255c16902c5 0xf742bd44bd8412) (w 0x14961ef85e689e7 0x142229fc0850d99 0x97c1d44543807e 0x16963c185788a93)) (q (w 0x169a279c4f30bd5 0xc0426a440f881e 0x4dc14645c98bb6 0x15e417e857a851b) (w 0x12c406b85028af3 0x35427340898112 0x18241ee858881ab 0xf762bc858881af))) (q (q (w 0x16940d883df0b91 0x9460cb82508af3 0x8e201ec1610079 0x1f0a2d2c1ef02ee) (w 0x1e942d245c982b6 0xc1419c84f88b4b 0x17a60b087fe8bc7 0x201a2f8c0bf0475)) (q (w 0x57c05145f3842a 0xf6c26a40a3847a 0xf6c2fd415f89ae 0x6fc08544d78bfa) (w 0x17da2fdc23d0476 0xf7c2cd41138226 0x27c27c45fd8ae2 0x186e1ef84b6813f)))) (q (q (q (w 0x136a0bcc1ed02f1 0x27e04f80ef01ce 0x10be23d80e7085d 0x1eea310c31f09d9) (w 0x1a1c2fd46298336 0x19be0eb83e68bf7 0x12da2ccc5990b1d 0xa6a33bc4b907b6)) (q (w 0x1cf2017c36b005e 0x3b4253429b81ce 0x1722029c05309c2 0x3b60bf8181029e) (w 0x1c4223cc4790fed 0x1a7e130825f0026 0x140a213c4270ab1 0x37607884d101ba))) (q (q (w 0x3c62f380e70b35 0x68433646a18a16 0x1ac61b486e28d4f 0x140a128c22104a1) (w 0x27c2c984e701b2 0x36632280d0813f 0x14321aec1a106b9 0x372322c4ff057a)) (q (w 0x11da06ec0d302a2 0x153a361c1bd02b6 0x1b0c11d454f8852 0x1c3ce46c3847a) (w 0x1b560cc87dc8d93 0x189405b810b0471 0x10a05bc4290a9e 0x58408540438562)))))) (q (q (q (q (q (w 0xcb6100832c8563 0x922203c4070865 0x1a3431844298fb2 0x1eba2a7c669033e) (w 0xf32318c52f0072 0x9842a446db829e 0x9bc23c84f48a93 0xd2e0dd834a84df)) (q (w 0x11e6125821d0aa9 0x172236ec80d0a1d 0x1dc423c821d0c7a 0x30405144798496) (w 0x10d621a82488b93 0x24a36dc1690db5 0x342203c623080e 0x16e040809300b6))) (q (q (w 0x20620986130b5d 0xba40ea809d00f5 0x8ec01b80cd0196 0x27605c800b047a) (w 0xb740e882c10905 0xf24195832706ae 0x10dc30986350796 0x81c31184070866)) (q (w 0xecc21281b68197 0xbf440a8608836f 0x7462f582f70f12 0x8e20eac61d0bbe) (w 0x1b72160c5f70f4a 0x4ac0bf82e98332 0xc341f442c18582 0xb040be823d02de)))) (q (q (q (w 0x1b6c18687ee8583 0x1e921abc1ef0476 0x17dc0bb835705d2 0x1e920bbc2c102b6) (w 0xba60ad85f70f76 0x5fc09a85f10875 0xb040b0817705d2 0x39c127859e82ef)) (q (w 0x5dc2c342c181a6 0x4d40df810882ef 0x1d22084c1f303e2 0xd142c941358762) (w 0xd1610581f085d3 0x8c1eb82910611 0xda41c8819b029e 0xda439583948523))) (q (q (w 0xece059818a86af 0x1442014c2cd0051 0x1d1c2aa44078986 0x87e10f83d8884b) (w 0x2921ecc6a5084d 0x18f403740a580fa 0x109e02f858e80df 0x10de180808505e1)) (q (w 0x1afa21dc73502fd 0x120e200861101be 0x1e2c33d85a50495 0x384280459f8242) (w 0x93410d84cf0baa 0x6a412745a581a6 0x34c38185a50a4e 0x175407385008b4b))))) (q (q (q (q (w 0x14022d2c5a50b22 0x169425785d501ca 0x16be21880228b4b 0x2922f8c35f0729) (w 0x1d2a052c26d051e 0xe14124428f86ee 0xf541a881f7051e 0x1e02147c5a507a2)) (q (w 0x4bc21d438582b6 0x8c18445f78a4e 0x188e02585c28613 0xedc08e83810e99) (w 0x1afe1da874c876f 0x18da36dc1170702 0x1584280826f0c9a 0x2b40da84e5099e))) (q (q (w 0x8e40fb82250192 0x18ac125824f047a 0x1f8c1da854d0706 0xedc36d85270702) (w 0x197416682e489cb 0x19361da85d70b52 0x193414782cd0451 0xed42a6874b055e)) (q (w 0x15142728591030e 0xedc36d85d70b52 0x5f40b7874a851f 0x149c147815b055f) (w 0xa3e3f183b70db6 0x175c1c282c90bed 0x188c2a243b78fc6 0xe041db84e58a02)))) (q (q (q (w 0x8ec05f8760876f 0x584097878f0746 0x60c21a45f78702 0xb2429382bd0bee) (w 0x6c0ad874d0baa 0x170c1c085a50096 0x5f43ae87da886b 0x10d411c81bd0ff6)) (q (w 0x19442c887e30b86 0xa3e280828f076e 0xd4c36782c30ba9 0x16442d285e10ca2) (w 0x53c25782e1076f 0xe040c1875d032e 0x63c1db42e18bb2 0x183438943b78b22))) (q (q (w 0x16a40be812d02c2 0x1f8c147841b05c2 0x1d740bd832c85c3 0xd4c21484af0866) (w 0x16942f08651076e 0x56c14785d90ac2 0xb8429383850b22 0x56c15787e30836)) (q (w 0x1f8c20d82e10a4e 0xe1a0bdc28f08c2 0x11fc3f0428f8e66 0xb3432e42af88da) (w 0x9c4136849e85c3 0xb0c194432d8636 0x5bc3a584248587 0x5ec2ef438782d2))))))) (q (q (q (q (q (q (w 0x1f0a07bc0f709ca 0x1d340eb854b0f56 0xefc3a6417b82b6 0xd4430b43b7823a) (w 0xe3e1c9838f0306 0x13940d587430495 0x6ae07b85dd0a4e 0xd3c38d80230d11)) (q (w 0x3dc2ee82230fc6 0x109618783ac8727 0xeec214c23b07ce 0x6ac21ac1bd0867) (w 0x6ae3f1810d0726 0x4640de84250d85 0x5f40b087d4837b 0x1c40de85270fae))) (q (q (w 0x292038c5d707ce 0xc4a052c2930206 0x18cc05241038572 0x1e1408180bd017e) (w 0xadc3bc86190542 0x9d41b583950baa 0x175c2d2837907c2 0x5841dc83b10bc2)) (q (w 0x16a41dd87d702fa 0xeec29387d70eb2 0x175c2d4865100e2 0x17740d587e3021a) (w 0xaac1ab407181ee 0xc3436140a58d7a 0x1c41da854d014a 0x3dc2ee85d70b52)))) (q (q (q (w 0x1a4a038c7e3021a 0x1de425785d50c72 0xfa41c78315056e 0x40e2eb85a50b52) (w 0x40a038c07109c9 0xee42a285e10ca2 0xdd41a7874b0762 0x17742b0807106f6)) (q (w 0x16443f1810d01ee 0x53c06340718356 0x15b207bc24f049a 0x164a081c50f0da6) (w 0xe6c17841ab860a 0x104c30984590792 0xc04041818b0c6e 0xae6104859e8527))) (q (q (w 0x1e2c0c8815b0c4d 0x4ac2468676860b 0x4ac08c84b301da 0xbd416b82ce86af) (w 0x7641e642d785e6 0xbd6127824d029e 0x15521b5c6c505e1 0x12821c7c3e70d96)) (q (w 0xec4245439386ee 0x109622b84488737 0x11da04bc2ab012d 0x70413442ab832a) (w 0x1042e84269837e 0x31c40983570ede 0x6e40e087b50e72 0x9a60f4867f04d2))))) (q (q (q (q (w 0x134428180df0355 0xe7c00d41ab8bc6 0x1742134c1c104d2 0x1722134c2690382) (w 0x9a42618357822e 0xd5a246c1e90cfe 0xfc33b43578cfe 0xb141cb449f835a)) (q (w 0x26c173803106f2 0x6a018c159052e 0xf4c018819b093e 0xd5c23b83690d62) (w 0xc0f681b90382 0x7a433f8269001e 0xb340484031891a 0xc06085fa8123))) (q (q (w 0x26e00d8269001e 0xc84066802300f5 0x1ee33f83d706da 0x1ec04883230139) (w 0x45c01b874d077a 0xc05c80a3047a 0xc2201bc67f001e 0xc048826b04e2)) (q (w 0x40402b407b801e 0x54c0ab824b0046 0x6e41be82b308ee 0x1d5404d81730cfe) (w 0x1c8a02bc1e907ae 0x9d40b781710532 0xef4007805706fe 0x1ec1eb875507aa)))) (q (q (q (w 0x26c0b981b9006e 0x6fc13480310cfe 0x9a2018c3e903d2 0x10c13a40378cbe) (w 0x28c0a9836d02ae 0xef40188037046e 0x6fc03d83d507ae 0x7a433f8269001e)) (q (w 0x1e42018c09b02e6 0x4fa01bc67f0432 0x704182801b04ba 0x15e17c80fe8087) (w 0x92c1fe87ad0062 0x19ec1078023049a 0x10c0dc863d08ee 0xae409580108087))) (q (q (w 0x147c12e851480f7 0x1bd40f8866700d6 0x7bc330807b0086 0x8fa03dc63d0086) (w 0x1ec021820f0412 0xf941dd85868087 0x2463c5801080f7 0x37404881f70735)) (q (w 0x1ec04882110f0a 0x19ec1f283e9062a 0xea203dc0430c7a 0x1d4426040918616) (w 0x6741088065002a 0x1cdc0088183033e 0x19a41648586802b 0xddc33d80150412)))))) (q (q (q (q (q (w 0x5603d80430676 0x54032c1910e19 0x14fc310401580f6 0x11b420085e10a22) (w 0x34c0218589064e 0x5418a84d90c9e 0x84403283e90f0a 0x34428840658f16)) (q (w 0xf8a03dc0d300fe 0x100403d81f10696 0x181c25d82c308da 0x1e5c0698669033a) (w 0x19ec22084bd0412 0x19402180150b12 0x1e141c983e880f7 0x35a04dc701063e))) (q (q (w 0x2cc03d83150aa6 0x12ec288809b09da 0x19a40c1819d0c0e 0x12f4104879701a6) (w 0x1624032867b0882 0xd1200ac043002a 0x64423a40658376 0x1ee02182bb002a)) (q (w 0x1ec33d802b079d 0x5204dc04309e6 0x7c43ef81d70dda 0x26a04ec2090136) (w 0x26416a4015802a 0x82400a8335077e 0x4204cc4bd013a 0x26403d8213006e)))) (q (q (q (w 0x151c008c0150cf6 0x46008801b04ba 0x560a5868b0f85 0xde17f808705e5) (w 0x7ca03dc3b50705 0x9435a40998062 0x1e8c3314025804e 0x43c12f86c0804f)) (q (w 0x1ae3d7806b0216 0x26e00d839f0ba1 0x12ac0d486cb0309 0x2760d783830346) (w 0x1be4051c19b0799 0x16fc32a83e1069e 0xe541bd80a28173 0xd9c2a883670e42))) (q (q (w 0x28e2df81130caa 0xe2a066c6d902bd 0x16fc0898765077e 0x19541b3876c81af) (w 0x183a080c5bf0226 0x1f440af846d03fe 0x60c08082f7059a 0x144c2b680d7072a)) (q (w 0xd9c18e83150c02 0x3bc2df81130caa 0x2842f5831f09d6 0x2e405140d78446) (w 0x28e2c3811301ae 0xab413d80290199 0xe541c884d7056e 0xf340cd877d06d2))))) (q (q (q (q (w 0x19f408685eb0ada 0x28c29085d102ee 0x44c19882230142 0x1a1c35c40a38b7e) (w 0x135c13d8103015a 0xbf40cd87dd0582 0x4343b785eb079a 0x17440bb867d05c6)) (q (w 0x14b430485870782 0x1b9a05cc3e70146 0x33617e82010102 0x17ac04f856d0142) (w 0x1dbc0bb8669021a 0xf9c05680bd03b2 0x161c05c866f0476 0x135a05cc0a30c12))) (q (q (w 0xbcc25c827b06ba 0xc9c23184570082 0x15b417e808b01b6 0x17440bb810d0ede) (w 0x195418a80a30c12 0x13ac2f585bf0226 0x28e04d80b9063e 0x1bc41bf811d0aa9)) (q (w 0x8f40bd823a8173 0x8fc3d5854a81af 0x2b405f81d50e12 0x1d3417a80d301ae) (w 0x17ac15e8113070a 0x22c05186050ba2 0x1dbc2c380430ada 0x1dbc2e88805021a)))) (q (q (q (w 0xfb4404873081af 0x1c9c022817500c6 0x118c13e842d08ae 0xcac363861d08da) (w 0x39c2fa85bd0a62 0x1e341eb40ef8116 0x161c21883cd044e 0x74417b818f0972)) (q (w 0x3bc17e86090f12 0x5dc2b6818d0312 0xaf406b80a10136 0x17443b780a30c0a) (w 0x1e62077c5eb021a 0xedc1e681e50332 0x12e4304874100c2 0x7e40228049015a))) (q (q (w 0x92437380410402 0x8bc21c8401085a 0x174405185bd0b0e 0x17ac06b80a101ce) (w 0x26c0bb856d0116 0xabc077810d0ede 0x35c05080e701de 0x17443b785eb057a)) (q (w 0x1d7a04dc0a30c0a 0x17fc2f382bd051e 0x11fc236809b07b6 0x9ec1a484d68147) (w 0x111404282f304ee 0xfa41bc802902be 0xf6c2db81130662 0x1112014c3690136)))))))) (q (q (q (q (q (q (q (w 0x35e1b482f70a6e 0xafc25b81ad0729 0xf6c06b832b056e 0x179c1b4846d0136) (w 0x26c1ed84d30146 0xc543af85fe8147 0x12da06bc3e706ea 0xafc1b38397034e)) (q (w 0x1d7c19485ff056e 0x16dc18a865507c2 0xdec37285fe81df 0x35c07783e906ee) (w 0x26c1ed81130bce 0x87a06bc47f08da 0x1aec19384d505ee 0xc5432a83670bce))) (q (q (w 0x28c29083bf076e 0xf6c2db811301ae 0xc9a051c46d0136 0x179c18a80d785fa) (w 0x3be04d83db07ce 0x8c080c1a10729 0xd442ff84b709aa 0xadc15e82bf040e)) (q (w 0xbf419583c9078a 0xf6c301849108da 0x3bc2f383b10136 0x26c1ed860308da) (w 0x2012051c0a30207 0xd441a984d70c5a 0x7d2085c3310712 0x1bdc40981610f4a)))) (q (q (q (w 0x17fc1b78041096e 0x7dc2db81130216 0x81c26a804b0036 0x180c10085690b0e) (w 0x10e4124809b07b6 0x42e23386850146 0x135c1a8827b0739 0x12dc0d0866d072a)) (q (w 0xadc15e82bf0bfe 0x118c22b846f0216 0x15a417e804b0036 0x26c1ed86030402) (w 0x42e05184390492 0x10640be86810079 0xafc2ff84b70342 0xbf4085832b057a))) (q (q (w 0x12c00d81f70b6e 0x8042b4820709aa 0x28c21c82490c06 0x179c2c3809b07b6) (w 0x121a01ec09b07b6 0x71c02c880b07da 0x56c26981431026 0x8bc056823d0476)) (q (w 0xf6c2da852b0bde 0x12402285870136 0x42409585c88217 0x15a403f810983e6) (w 0x12dc08586e701a2 0x7dc0e683b70082 0x12c12482470036 0x44c05184390802))))) (q (q (q (q (w 0x26c1ed85b70b0e 0x67423a84788147 0x12c020801b096e 0x166c2c3809b07b6) (w 0x28e04d83db0146 0x135c05c82a30069 0x111418a853b07d2 0x118c195875f05ee)) (q (w 0x10542088459089e 0x17fc2da852b0826 0x15540ad84d30bce 0xedc04d83db0b0e) (w 0x7e41208642806b 0x16440583ed07ea 0x2b411d81b5038e 0x11402480350dce))) (q (q (w 0x11e4050818d0312 0x14ac2f78587045e 0x28c0c185ff0b6a 0xf6c2b4808b076e) (w 0x29a01ac8050136 0x56c016823902f2 0x26c1ed84d3054e 0x7ba016c66d0b0e)) (q (w 0xb409585f30062 0x8641eb8587076e 0x2f420c85fa805b 0x1b1c17b802d00fa) (w 0x19b434084d704f6 0x179c1db832d0432 0x26c1ed81130b6e 0x1d4c2fd402d8b0e)))) (q (q (q (w 0x187413d80ad09ae 0xb40af8445064a 0x6c2c385b70bce 0x2840c784b7030e) (w 0x17fc0c1803508ea 0xb604d83db0146 0x21426a82190211 0x61c00d802d00fe)) (q (w 0x44c01a84750142 0xf6c2ff85b70b0e 0xb605181830136 0x85c018c09903dd) (w 0xaf401640358262 0x88c06d816b008b 0xc7c02a84e90786 0x17442c383e90282))) (q (q (w 0xf6c2f3876f021a 0x8dc41540598136 0x180a03ec66f038e 0x36c016861d05fa) (w 0x8ec05680bd09d2 0xc74154838f00fa 0x161c2ff80b9057a 0x15a404585e70ba2)) (q (w 0x4343b7809b07b6 0x37414984e88133 0x2b405e81f702be 0x1cc11d86690a9e) (w 0x11f43b7810d0b0e 0x26c1ed838102d6 0x1f400582a08147 0x1f61c7866f038e)))))) (q (q (q (q (q (w 0x78400d81f70cd1 0x3bc236842d0096 0xc7c1f084e901b6 0x5ac05181b500fa) (w 0x16404c838106f2 0x22c2f385d10b0e 0x1dbc04d83db0ad2 0x124c0814059821a)) (q (w 0x22c2e883c30402 0x3c4050810d0ad2 0x1dbc04d83db00b2 0x134c0e983d28147) (w 0x28c30180a506ce 0x6d403e865507c2 0xf6c2db85870226 0x2641bd83790136))) (q (q (w 0x148401484d280fb 0x334209860308b2 0x8ec056830d0dce 0x161c04c837b00fa) (w 0x15a42f3810d0ba2 0xf6c02c80f10142 0x31a014c76f0136 0x1f63ac87210522)) (q (w 0x8f403e80450bfd 0xc6c18681d700aa 0xfa41f281410caa 0x1640788029008b) (w 0x17442db85870226 0xf6c2f3876f021a 0x44c02240298136 0x179c08685d10b6e)))) (q (q (q (w 0x161c014804301e2 0x1163b7809b07b6 0x1ee40c3868d0035 0xaf4016854b007a) (w 0x179c08685d10bfe 0xa402180f10142 0x1dbc04d83db0b0e 0x1fc3e08022805b)) (q (w 0x179c19286c709aa 0x1dbc2c3804301e2 0x134c09984d704f6 0x26c1ed804506f6) (w 0x174401683310052 0x5fc4024055821a 0x15415b8395029a 0x180c01e82fd0306))) (q (q (w 0x2842f3810d0ba2 0x161c014804301e2 0xb41bd84d30ede 0xf604d83db008a) (w 0x9d401881490d05 0xf419682170d62 0xb41bc837b09a6 0xf6c2db85870226)) (q (w 0xb602280290136 0x2fc18687ef00a1 0xa401681b90476 0x161c04d83db0b6e) (w 0xb6318806a8053 0xc601487b103e2 0xdfa01ec7af0051 0x19d41f5838d0efe))))) (q (q (q (q (w 0x58c23081bd065e 0x4841dd86fb041a 0xc0188119023a 0x3b2012c029004a) (w 0x58c0bf814f004e 0xa4001803103d6 0x1aaa001c03d004a 0x23c01880030086)) (q (w 0x9e19d849a8007 0x9400180350e96 0xa4016803d0052 0x1ebc24d83e88007) (w 0xeac20d830f067a 0x30405f80690d82 0xc35a814b0a5e 0xf72001c0310052))) (q (q (w 0xf0c3f182fd0a4a 0x14642b983f2804b 0x8cc01980170186 0x91402d80950126) (w 0x117c21c84010816 0x21406f864905e2 0x30c28c83f2805b 0x24c1198033002e)) (q (w 0x102c068805b012a 0xf2432084910802 0xeb41d883b50362 0x21401682cb04ae) (w 0xc3bb80df0052 0x10342fe87e3002f 0x1952018c1f70006 0x118401ac3e706c2)))) (q (q (q (w 0xed424b848504c2 0xc417b85790cd6 0xc600180290022 0x1f3c33584f108c1) (w 0xc60188029007b 0x1f8c2bc8207002d 0x442fe81b1081a 0xf200bc0030062)) (q (w 0xc600b80290432 0x118400b87bd0045 0x3c4073829e807b 0x186c25240438bfa) (w 0x4540ae8180808b 0x4dc329873f011a 0x854105851b0046 0x5c1308461007a))) (q (q (w 0x6541ca403d8006 0xd6c1a886290f52 0x1e4c1e281ef056e 0x118c24481f70656) (w 0xcf41d884570c2a 0xaec1d7830b0756 0x1cfc01881b1004a 0x1fe43e580170046)) (q (w 0x1460018029007a 0x1fc13d865306e5 0x1f2c02882f105de 0x6c400b8023004a) (w 0x1f8c1d782cb0062 0x5e0018029007a 0x1f8c15d802506d5 0x5c00880428063))))))) (q (q (q (q (q (q (w 0xa2001c0030eee 0xf7c27440178a9a 0x544011403d89be 0x384072840d008a) (w 0x34c15d87770086 0x54404e824e8087 0x8ec0608089013e 0x10c16d863d01a6)) (q (w 0x1563cd809680a3 0x1d9a02cc1230d91 0x9b40174069823a 0x1ae07380cc805f) (w 0xba03ec3030195 0x7440d402f858e 0xcc39886f30792 0x23601983f28113))) (q (q (w 0x72c16f805d036d 0x81430f809303c2 0x10b42058301010e 0x23e22b848908be) (w 0x25e1f386ff0575 0xd617b8035092d 0x25e22b8463012d 0xa1c0888573083d)) (q (w 0x8c40e482a505ba 0xf241e58105028a 0x78c0f083270666 0x115c21684630912) (w 0xbf401882f108be 0xf7c2be403182ce 0xc412440998bde 0xbc422f8439048a)))) (q (q (q (w 0x15ca018c2fd0402 0x2762da809b87be 0x10f2050c61505e1 0x78401b828500ba) (w 0x10b422b80950126 0xb6424884890816 0x186424583c9054a 0x6c41d682050762)) (q (w 0x26402880290732 0xc09e8087013a 0x1fb201bc2cb05fe 0x89400b869f0cca) (w 0x146a02ec0030052 0x100a043c2210436 0x29609380a386a6 0x23c11a842d0de5))) (q (q (w 0xdc393853308be 0x4f402880290732 0x23e1e187770006 0x93c18a839b0705) (w 0x103404385290ce6 0x7dc15d8051011e 0x88c03d824e810f 0xbf4043407b8052)) (q (w 0x1ee15d807b0362 0xed400b805d05c9 0x814047405d8052 0x1ee03d824c810f) (w 0x1cc1dd819f01e9 0x18f4127816901ee 0x1ee014807b0472 0x12aa047c2fd0915))))) (q (q (q (q (w 0x52c21d40a78e6a 0xfa40b6802700e6 0x18f4053824b0236 0xeec11c823b0072) (w 0x1f9a01cc0290852 0xa40d8808f0762 0xe415d831500a2 0xed43f340a783ee)) (q (w 0x4a2053c029014e 0xf140228341007e 0xec407e842103ca 0xeb420683f700c2) (w 0xdc00f81fb0406 0x2bc04485190596 0x1b3439382f30162 0x10b422b86130dce))) (q (q (w 0x11b423184650802 0x1740d882fd064e 0xc7c15d803d014e 0x1440148399062a) (w 0x1ddc045809d00f6 0xde0018039027a 0x3f402280410f95 0xc043813c80bb)) (q (w 0xdc00b81b105fa 0x17420640378072 0xe43bb807b006e 0xb201bc0390576) (w 0xc415d402d8602 0x1ddc04580510596 0xdc2fe8003027a 0x4140e4868e8063)))) (q (q (q (w 0x5140318033003e 0x78439382f302ce 0x115c12486e703c6 0x122421c8401085a) (w 0x9432083c90922 0x80401883ad0762 0x27404c80510052 0x1ddc04580370bfa)) (q (w 0xbc2018c003027a 0xa41da808b012e 0xeb423082cb006a 0x19ac1da869f0cca) (w 0x4f43bb80310362 0xc602880030052 0x1b9a01ac30b0749 0xa202ec4010c22))) (q (q (w 0x58a01ac031006a 0x199c11c8117025e 0xebc230834d047e 0x1ee14582950052) (w 0x12ec043c1990ea5 0x58c05f810f0082 0x199c11c823b06fa 0x19542e983e9047e)) (q (w 0x14442fc803104ea 0xeb41dc83bb0b82 0xd41d784610c5e 0x15040a040898052) (w 0x2ac1894097847e 0xeec04b8030814f 0x9ac0148035075a 0xa0433840ab8112)))))) (q (w 0x30405f810f00e6 0x46c33e8441014e 0xeb41dd80310156 0xd41d784610c5e) (w 0xd6044826b0052 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1499314),(3,1026919682631073927),(6,1026919682631073959),(8,1581239),(10,68915671633577930871070874),(11,2040028),(13,1425454),(16,10847144907794660253719),(17,1425561),(18,12483240025),(19,130304208887976),(20,242),(21,16308953269),(22,460550267830307604527801688089),(23,596752388456989396940082192529),(24,12483706967),(26,11946360919),(27,12953469015),(28,12953542834),(30,12483526684),(33,1523745),(34,12483428368),(39,1396214294466838550),(40,1458209),(41,864776900026572833),(42,1085489020795371696),(43,9150427329358573273232),(44,1026919682832433320),(45,708186330525489717430808944659),(46,130873119857255741653254175),(47,1116992768381034553),(48,282270278373146871828672757766),(50,1094475326912929942),(52,102816753819822),(53,544730190870670862693202911258),(54,132504171683985),(55,102816418201768),(56,1491030),(57,102816284000428),(61,8006832794425162629298),(62,164715609380834053906844411840907626881046),(64,1292654047455281208),(67,1040427732532600967),(70,19949415999091713996111878),(71,36574286124867380379582496),(72,134156727894237),(75,1080976073305784498),(76,1523813),(77,12483125315),(78,1523779),(79,12886179873),(80,66495384587235043788128278),(81,36574175471421784959795225),(82,36574175471421784959868953),(83,8117513260516687364250),(84,10551974491763392094230),(90,34457485285851971472023562),(91,8965991420966634496134),(106,702614320642777113),(107,12987052816778924843040),(108,16926990787607296603275286),(113,12886081569),(116,85772108308513),(118,8412557572458780418214),(123,1026926829993549984),(128,1085495067505189009),(131,11806208971389213605905),(135,124804368777350),(141,14832591026),(150,96768768680071),(154,1094477526070108243),(157,126450682945583),(158,12483739702),(163,29319845686869884500394006),(168,106114617442449),(178,102266326794378),(197,26296202859679909463449626),(213,12886147105),(216,16644522104),(217,8855504605810728960144),(226,73753441132027985081565363),(254,9150404794861318774800),(273,16712081601),(287,102816418250920),(296,869290946692645017),(306,14794739153262386675778),(311,12215058455),(313,133606770385068),(316,3579060206902842753046),(319,12027736546106405347334),(321,127008760971398),(326,74962256293718160435437736),(333,58035080944080237218766879),(334,299610809352780439751368302624),(341,72846193157825370428661928),(344,7158178969948368552070),(349,1523808),(358,9187505488733100589209),(359,1522279351851835410),(363,103375628089502813068115986),(368,75264598415563367214678169),(370,1121530462466408600),(372,105565397712943),(373,123314123386407213708361757),(381,106114483200145),(392,1950157048700657686),(402,3579060207452397232153),(412,83569393803297),(428,1998941),(429,16107651184),(430,1085494517279613073),(440,1117025214175502509),(441,15436562534),(442,16376537261),(450,106115422871725),(451,9187320823554715820205),(466,133605428453563),(473,215419400557778545337688121373),(483,9664462895),(487,98967590600800),(492,1116998272919207993),(503,1860017436120989718),(504,14499438098204019736582),(508,123615100178952994481725446),(509,3449143),(511,3514655),(512,3547423),(513,4464580488031405129753),(515,132502694854686),(516,3514649),(518,12483493912),(519,22951780374),(520,3383583),(523,1116998272918749241),(525,133605830910133),(526,10884029392041627942946),(529,1116971880478793759),(530,15237447501882203758617),(531,1116998272918601785),(534,3547447),(535,7084207325725359611937),(536,102816082665617),(537,133603213615282),(538,16308986037),(539,12618117929806504124441),(540,3547457),(543,869295894494912657),(545,79171280298015),(548,12618009843415447429145),(549,12618036865563303231567),(550,2810191),(551,3481935),(552,3187027),(554,11677810719),(555,3383639),(556,3449175),(558,3514711),(560,1884387),(564,12987052816778589241376),(565,3579060201952221806617),(568,136349106503727),(569,3481959),(571,1026919683100868776),(573,864771402066083904),(576,1801504180029521972),(577,130873119857255742324334617),(583,1544801200426909752),(585,1950089428668399638),(586,596758433233301074223644999712),(587,136905507012824),(617,98967590600810),(622,36574286156395326617550880),(651,73450582312183234219262006),(653,102266662387880),(655,80273610948704),(656,16711909557),(673,126450682683409),(676,16376553667),(678,16712098012),(682,1089973926376145066),(691,819754099772031030),(716,126456722677824),(727,102815948284049),(733,1855604000876593208),(756,102816284008587),(760,1085494517749383337),(766,12886425664),(773,12322934001327489499206),(776,12550815771),(777,3449209),(778,1544855626588028984),(780,36574286124865180886564896),(782,29319698112917294823981078),(783,13872496542762075086873),(786,8965991420966902775942),(788,132503433502889),(789,16375980203),(794,3514721),(797,102264782405655),(798,229),(799,3383607),(800,36574286084320138514333728),(802,131947905556510),(803,1876188),(805,26599578080260235488083990),(807,106114617548960),(810,125359158264002),(811,136351656386614),(812,2892119),(813,14315123807345938333762),(814,136905506881720),(822,127005875372207),(823,14765433011),(828,102816149790859),(830,16175038637),(840,1693481561117065272),(842,1802357),(843,864757652734271518),(844,1116999922856960055),(845,8892357563211104788625),(846,130303873360042),(847,133603750527158),(848,12885770273),(849,1693488158186602552),(850,1116992773347090489),(851,1085494516071653521),(852,105562780467247),(854,13872496542762007986201),(855,12214255663),(857,9150454355355659141272),(859,100060860170287),(861,12986944727638752886809),(862,136905573990569),(863,136905507078316),(865,8966144543353965183130),(867,29319698144468883111936022),(872,16926990841650492131721238),(874,127005338443921),(875,819734302320672799),(883,10551929453568162258970),(885,9187573053174482272450),(887,100065222246431),(889,11437373169657520209951),(892,132506990485680),(894,106114617417873),(896,106115020071065),(898,133603213394067),(900,1103514961828012178),(901,571996609764109550677930729494),(909,132504104665261),(911,1035927976296177703),(916,106114214731921),(919,12885426223),(920,11437373169657520111647),(923,8412526042313250930856),(925,98967590600734),(926,864790096045736000),(930,12416573609),(933,16712098028),(934,16376529068),(935,6899893028269067485214),(943,12987016787981905813536),(952,136902151110825),(953,134155721048258),(955,1523742),(956,8892357580805304238225),(957,1950155949793017888),(962,16644243545),(965,106115221545133),(967,9150666051479267565734),(969,12987016787981637378080),(970,9150454355355390812312),(977,124806650757288),(990,1040432681274720431),(991,95669055742099),(992,824254950418882710),(995,1035927975088218151),(997,1523790),(999,136905507012792),(1006,127005405601961),(1009,1523798),(1017,136902151151776),(1020,133605830877365),(1022,105557411487761),(1026,11677589535),(1031,26296534923593984359268377),(1033,100617059377297),(1034,136903694655641),(1043,134156324921517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1e8c1af819b0721 0x1872044c3790cfa 0x2242ce82bd0c22 0x22c044c80505fa) (w 0x2c634b84f48157 0x10408780870945 0x8ec0ad80bf0f46 0x21e40285e90472)) (q (w 0x21c04582010111 0x14400184170162 0xc41dd8461006e 0xeb419e83b904ea) (w 0xebc13080350786 0x2ac2c940878052 0x1b543d140898ab2 0xbf402084b10862))) (q (q (w 0xf2402e84908157 0x176025801b0156 0x15ac055c3790929 0x158c30c82b7057a) (w 0xf0c044805d0cae 0xadc055864480bb 0x13e428182fd0c32 0xc13a808700ba)) (q (w 0x9841d8803700a2 0xeec1dc83af08c2 0xc401a83ad067a 0xd74039405d8052) (w 0x191415f867d093a 0x14428182fd0c32 0x128a043c0350062 0x1ec04b823f005e)))) (q (q (q (w 0xc04086e70082 0xa04056826100a2 0x29c06080bf021e 0xeec02e826b010e) (w 0xec41d784610062 0xbe01a8029075a 0x4e430986910699 0x1e1437380230826)) (q (w 0x21c01783c30cae 0xeb41d880510006 0x43c14080ad006a 0x9ac05380c1017e) (w 0xa41d784610062 0xd9411f402f80ba 0xf640118139069a 0x2fc0878281005e))) (q (q (w 0x17413580a70182 0xeec01880370006 0x118401a83c3075a 0xc408d8029075e) (w 0xc3c11d8030805f 0x1a5430c405d805e 0xc41d2802880f7 0x163a017c05d005e)) (q (w 0x171201bc02f006e 0x176017803505fa 0xec403081c90c81 0x1bcc00f83ad0066) (w 0x28431f82f30596 0xe6403585bb0c2a 0xc411780510052 0x17c2e2808b006a))))) (q (q (q (q (w 0xf0c001855f0b46 0x17401b802f006a 0xbc001855e80bb 0xcc00e806080bf) (w 0x1b9c39886f30482 0x10e4200842d048a 0x171427180d708da 0xc7c02f82010b46)) (q (w 0xe6401b805d062a 0xc411780510052 0xbc27f802f006a 0x1342001c00300e2) (w 0x11da00ec0e901aa 0x66c3ee402f8cde 0xd605885108063 0xaaa01bc1990259))) (q (q (w 0x4b431240518336 0x17e168802880bb 0x10e4124818300a9 0x1f8c07986bb08da) (w 0xc1c2fe82bb081a 0x1f3c111849703ee 0xd9c13383150052 0x18631e865480ab)) (q (w 0x712035c3b50a92 0x206014800308c2 0x139c2c980eb0961 0xaf42c7405380a6) (w 0x124c2ab40878b3a 0xc1c0f3846d0c76 0x125c1a6875f03ee 0xd843e585850f9e)))) (q (q (q (w 0x1ac0da857b00aa 0xa418a80430006 0x160413d85768113 0x2263f182770112) (w 0x205410c83610101 0x131c18382e1092e 0x13dc2c282bd064a 0x1ac2bd80550aee)) (q (w 0x15d43f18089063a 0x20601483b50afe 0x51c16680850819 0xd8415e80b3092e) (w 0x1ddc2f385ff007a 0x15402184610f96 0xcdc18f831d00d6 0xc541da85490122))) (q (q (w 0x2041ef80290fc6 0x1563378002807b 0xf6014803d0a99 0x1ae3c986590895) (w 0x2060c981990e75 0xa400181c30e9d 0x22608c87770102 0x25e0698151013d)) (q (w 0x2f4050c6c30051 0x75c00140a78a0e 0x2c608e874d0157 0x22604480a7012d) (w 0x6a04bc1b50005 0x156439784a71026 0x2e600886b2814f 0xb5a05fc13b0035)))))) (q (q (q (q (q (w 0x10d401440c184fa 0x31c02e800c818f 0x10c40bf80030052 0x15342d0405d8cf2) (w 0xbe323802e8197 0x3da066c77b02fd 0xbf417940d58fe6 0x6ec02840d784f6)) (q (w 0x13e206ec7bd0cda 0x4425380110ffa 0x664015873c81bf 0xa4008853d0326) (w 0x4429e866d01be 0x23604680d08057 0x1ba068c33909a1 0x540a582370866))) (q (q (w 0xe140be817f0c7a 0x9cc03740158496 0x540cf81970322 0xed43ca40158052) (w 0x37e008862b02d2 0x93412783870d65 0x1e52075c11d0022 0x441f4854d0366)) (q (w 0x5401140ef822e 0x3bc06480fe81e3 0x54125871b0346 0x3c406f823d01d6) (w 0xc342a640eb8052 0x8f408b811d0456 0xa407880df01d6 0x88c35f80df8022)))) (q (q (q (w 0x6a418f80fe81d7 0x3dc06f806f0ee2 0x18f407580110aaa 0xb92078c3bf01df) (w 0x3be07880ef03a6 0x19e176806700f1 0x3fa03cc21d03b5 0x1e403787710352)) (q (w 0x8e406a80c900ce 0x18f407880ef0476 0x1efc384406781be 0xf9c29085550072) (w 0x5400880eb00ce 0x294284403981be 0x12fc27a850d0a22 0x1a603486b280cf))) (q (q (w 0xe400a8011049a 0x13343e380a280f3 0x173c2af85cb0ba6 0x5400d80670096) (w 0x19e00880710072 0x1712051c01104dd 0x10ac22e82f304f6 0x158c268820503c6)) (q (w 0x6c2f6871f0bca 0x4403880390f0a 0xc9a052c0a3002a 0x10ac1fc863505d6) (w 0x138c1aa81e301b2 0x3ec2018205008e 0x174c2d185230b8e 0x13fc3e384ad0b96))))) (q (q (q (q (w 0x1e1403c801b01a6 0x5400880710072 0xcaa023c0a50146 0x102431a8095009a) (w 0x101c10281e30856 0x11c2a18127007e 0x19c00d80d301be 0x5401c878500f2)) (q (w 0x101a01fc0a50146 0x10b402581e3040a 0x49c13d82f308be 0x6c06f803f017e) (w 0x1c401c878500ce 0xfe05180150022 0xfc25f804b0999 0x6a01fc0150036))) (q (q (w 0x4401f80150d5e 0x1adc008855e807f 0x11e00a80110a72 0x117417982770699) (w 0x1cc0da81e10856 0x92c0fb814b02aa 0x31c037404d8352 0x11c3c2826f009a)) (q (w 0x1c400a8039007e 0x5402b80df0022 0x44034403f8072 0x5401f824d0072) (w 0x101200ac0150046 0xebc01440398c7e 0x11e3128028807f 0x1600580050006)))) (q (q (q (w 0x21c00d869b00b9 0x156404581470e5e 0x17f406380030382 0x163427c8041094e) (w 0x1cf2005c58f0b2e 0x129c218805d0332 0x31c39780410036 0x163c2cb858d09f2)) (q (w 0x13e400580b30ae2 0xfe413c82ea8017 0xfe2024c049019e 0x32a026c0af0182) (w 0x17c423b405785fa 0xadc2cc806d0d36 0xcac325859d094e 0x118c02687930082))) (q (q (w 0x1474209841108b2 0x16442cb858d0b16 0x124373404d8b1e 0x196c2288057009a) (w 0x1564045827905d6 0x17f406380030382 0x2c18a83170632 0x13e404f83990b1e)) (q (w 0x16542c5851d09c2 0x1baa005c5930b22 0x1532024c03d104e 0x1dca026c3b50122) (w 0x8a40a5834d0516 0x3b202bc3d30046 0x209c1f24067825e 0x3ac02b80670f46))))))) (q (q (q (q (q (q (w 0xf40e080c707a6 0x1341d1833704c2 0x1243d140578006 0x15c1b1804986c2) (w 0xcdc130803d018e 0x15e001804d0746 0x122033c0c50169 0x31c02b83d10d7a)) (q (w 0xe8c19b8261007a 0x132024c003009a 0x202024c04908c2 0x1360c981990536) (w 0x15e0cc819300b1 0x124421b81350d59 0xa40e0848308be 0x1a60dd802880b3))) (q (q (w 0xa2037c3a90051 0xe8c0144073875a 0x2061d3802880f3 0xa2043c3a10051) (w 0x70401440a385a6 0x2be28b8028814b 0xa2059c7050051 0x197401440b58e96)) (q (w 0x3063fc8028817f 0xa2062c69f0051 0x24401440c98836 0x32e1cc80288123) (w 0xa205bc0b70051 0x19401440cf81ba 0x2e005802880cb 0x8f2014c0490051)))) (q (q (q (w 0x24a024c0b30562 0x36c28540398072 0xb2c03740b389d2 0x23c10086a881ab) (w 0x11c41e3801b00a6 0x6c1f283b100e2 0x1be40d381a5032a 0xc7c18a837b03ba)) (q (w 0x15d2029c11f0caa 0x23a06cc5b707be 0x36400a8699013e 0x16b403883750762) (w 0xc5418f80530b82 0x9426e405383ba 0xfa206cc1b10576 0xdec05a837b00a6))) (q (q (w 0x78401081de80a7 0x3c21785ac8043 0x3a428140098012 0xae174802a801f) (w 0x78205ac42f0a3d 0x18f40034097812e 0x36e31e8736800f 0x1de2050c63d0141)) (q (w 0x18f400640dd8c7a 0x14631e8050801b 0x15a02ec63d00b9 0x18f406740578c7a) (w 0x169c045840e819f 0x14c3ee80da81bf 0x27400180c700a2 0x6c02584fa80a7))))) (q (q (q (q (w 0x14e2d18053013b 0xadc1a881010951 0x11cc15a83430082 0x22c207845b089e) (w 0x169c12c825504a6 0x168c27d80530b62 0x14c04e85a280a7 0x27606f84fa80a7)) (q (w 0x16ac04e844d0c15 0x14c2dc825504a6 0x29400140538b46 0x14c2ad809b013b) (w 0x4c00440538b6a 0x4e1fd80968013 0x1f2c02280410eed 0xc052835a808b))) (q (q (w 0x9e013869c812f 0x992000c0530001 0x14c1f8409b80a6 0x1f6029807c81bf) (w 0x1ca029c0530119 0x2361d8846d0622 0xaa074c01105d1 0x74007402b8022)) (q (w 0x7609b80cc801f 0x352009c01308c9 0x6402940d58762 0x117404a805b05e6) (w 0x1bcc215840907fe 0x20c36840198106 0x15405c4053840a 0x2cc2f3405b863e)))) (q (q (q (w 0x1c0439484d28107 0x38425b84d505f6 0x1a84285808301ca 0x193c12884d28107) (w 0xc5402a80f90046 0xbf40fb86a28167 0x134c301878b07ce 0x184c18a8055002e)) (q (w 0x2cc27480a90826 0x176c04580150b06 0x5e28580110ad2 0x5c110843f0089) (w 0x54200bc023002a 0x10425b80a981fa 0xa059c50b0b9a 0x12c13f8127009e))) (q (q (w 0xb3c13180b30036 0x37c000844708a6 0xbcc019801f00c6 0x10b422b86e705e2) (w 0xc9c23684630802 0x176c04580830a56 0x32c28580110ad2 0x89405f4001802e)) (q (w 0xbdc2ed82fd0c06 0x23404740018002 0x1bf425b4017864e 0x6d41d984e90082) (w 0xa430182050006 0x142c2e680150b06 0x442b480830bb6 0x142c22a800109aa)))))) (q (q (q (q (q (w 0x7e18f80548003 0xa24152809b0901 0x187c1e5807700ea 0x24c04a832b064e) (w 0x18fc20486350912 0x32c0da81e10856 0x13e18182050006 0x16202ac0290f09)) (q (w 0x2740d84059840e 0x1d604e87e280c7 0x4406787450459 0x6a03bc80500d2) (w 0x1e4c03e846d003a 0x81c02a807706b6 0x21400180a50132 0x35c1d8848e803b))) (q (q (w 0x74230837300de 0x1f2c042802d0596 0x81c00180a50eee 0x2842fe401d80aa) (w 0x11ac02080a7015a 0x13e42cc858f0036 0x1d400e80e90056 0x440ee80cb00c6)) (q (w 0x140c02c82ba803b 0x742c985ed0baa 0x4600881ab0022 0x5c23182cb0849) (w 0xfbc2dd401d864e 0xae0018315036a 0x4f2016c0150ab1 0xac00e40598022)))) (q (q (q (w 0x6c413786a50057 0x154008807100b2 0xf7c28c801880c7 0x2640278001036a) (w 0x8142fe87770006 0x15402c81b100c6 0x6008826f00e2 0x6c028805d0ddd)) (q (w 0x13e2af855d0096 0x6c028c05700b9 0x1594020807d0946 0x13c2b540578aba) (w 0x31c001802d00ae 0x32c2b784f50abe 0xb6000801104de 0x78400c80c30071))) (q (q (w 0xf642d0880f0316 0x14d40018015036a 0x19a00cc22f00e2 0x24c224861f05be) (w 0x18fc204845d0912 0x14c0f080330856 0x81400e8003036a 0x1c406580550032)) (q (w 0x4117801104de 0x8140154001805a 0x15401680010a22 0x6008826f00e2) (w 0x6c15d80c700a1 0x17142d684430096 0x3a000c0010a06 0x406981ab00b6))))) (q (q (q (q (w 0x28401b80488003 0x12c020801b0932 0x13141ec818b015a 0x103400181b5014a) (w 0x34426784cb097e 0x426680010992 0x3c00a840c801f 0x78a000c0290002)) (q (w 0xa0a007c0cd024a 0x7ba003c007001a 0x409b820b00d2 0x3e216800e801b) (w 0x46055809107cd 0x1ca00cc1190141 0x2ac06e802f00be 0x6e08e839500c2))) (q (q (w 0x5fc00d83470021 0x34062835d0342 0x2c400080450046 0x1e8c0c9817e801b) (w 0x4609b86a7051a 0x8c0d0806d01b5 0x1e8c003401b8002 0x8040098792800f)) (q (w 0xd6c012813d0116 0x6c3bb81b10f96 0x1f8c0118011018a 0x2c04f8001008a) (w 0x8a005c03d001a 0xaea006c0010daa 0x2e022800d0016 0x9c1f4400d803e)))) (q (q (q (w 0x1c0008023063e 0xf9a006c00b001a 0x2ec01d8313010e 0x2c18f81650302) (w 0x8c09780310f1e 0x2e01e800d0002 0x144401a82fd00f5 0x18a41b8851a801b)) (q (w 0x30436382bd012e 0x1f2c1b982fd04f6 0x1f8c00080230362 0x35406c401188c2) (w 0xd6c15e835300d6 0xdcc28d82fd06e2 0x1f0403281b10f96 0x4011801100fe))) (q (q (w 0xaec00584610fc6 0x117c06b40118086 0x8040458013801e 0x6c43e58373027a) (w 0x1f8c00080230bfa 0xaec3bb80110016 0x108a005c03d0086 0x8c17e85c100a2)) (q (w 0x31c04e80710002 0x7f41ac80168023 0x20403c8071094e 0x9dc38540178006) (w 0x3c22f801705e6 0x108c02084a703fa 0x1c400080230dae 0x5e0058011013a)))))))) (q (q (q (q (q (w 0x14200dc55d00a1 0x1a64385401d8b82 0x74028826104b6 0x8c00880170036) (w 0x2c063809d0002 0xc9c18a85ba8023 0x3c0f0846d0c7e 0x174c2af842705fa)) (q (w 0x401180110b1e 0xc0da809d00e2 0x6c37740118016 0x8c06380110116) (w 0x2c04e80710002 0x41c20e80208023 0x10e421681cf0486 0xc7c236829d09b6))) (q (q (w 0x342348619062a 0x6d4028849d057e 0x13fc17e80c70006 0x13e428884f5006a) (w 0x4428284fd09de 0xcfc000802302e6 0xe005809d00e2 0x171406380510885)) (q (w 0xc008c5ad0a06 0xe00580010046 0xa00bc5af0001 0x19e405740038052) (w 0x3242b38199006e 0x8c377801708c2 0xc005809d0002 0x129c0fe80128037)))) (q (q (q (w 0x22c2118041096a 0x1a64009401f80e2 0x74028858d0b66 0x22c23080c9003e) (w 0x1c400080230036 0x4e005809d0006 0x124417880d50791 0x22c007846108be)) (q (w 0x174c2af842705fa 0x401180130b1e 0x2c04e800300e2 0x341d88090801f) (w 0x14424e82bf0c32 0x13fc17e8461018e 0x3c27e8511006a 0xc03880010046))) (q (q (w 0x8c008800b013a 0xe014800b0002 0x5c0038037016d 0x2f400c800901c6) (w 0x8c0058003013e 0x1423d40078002 0x13439e8679006e 0x38c00b808901ce)) (q (w 0x27c05e80190012 0xc00080230016 0x28c230803e800b 0xdc33c80b5008e) (w 0x1c00283cf0332 0x2405e80170032 0x2c001809f01c6 0x112001c0010046))))) (w 0xc00080230152 0x3002a 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1401,Z3339,(R Z4159 u117 117)⟩,⟨Z513,Z1782,Z3847,Z513⟩,⟨(R (R Z826 u79 79) u112 112),Z2233,(R (R Z3970 u79 79) u107 107),(R (R Z826 u79 79) u112 112)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2859,Z4059,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z102 1),Z1437,Z3505,(R u1 Z102 1)⟩,⟨Z610,(R (R Z1901 u103 103) u117 117),Z3900,Z610⟩,⟨(R u82 Z914 82),(R u126 Z2374 126),Z3992,(R u82 Z914 82)⟩,⟨Z1218,Z2946,Z4077,Z1218⟩⟩,⟨⟨(R u7 Z309 7),Z1512,Z3637,(R u7 Z309 7)⟩,⟨(R u109 Z664 109),Z2025,Z3921,(R u109 Z664 109)⟩,⟨Z969,Z2604,Z4021,Z969⟩,⟨Z1274,Z3015,Z4100,Z1274⟩⟩,⟨⟨(R u1 Z423 1),(R u98 (R u65 Z1695 65) 98),Z3756,(R u1 Z423 1)⟩,⟨Z784,(R u98 Z2145 98),Z3946,Z784⟩,⟨Z1063,Z2681,(R Z4039 u107 107),Z1063⟩,⟨(R (R Z1364 u31 31) u59 59),(R u126 Z3220 126),(R Z4122 u107 107),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1421,Z3437,Z4165⟩,⟨Z525,(R u34 Z1815 34),Z3858,Z525⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2271 u107 107) u112 112),(R Z3975 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1197,(R (R Z2884 u55 55) u64 64),Z4063,Z1197⟩⟩,⟨⟨Z172,Z1441,Z3575,Z172⟩,⟨Z616,(R u98 Z1937 98),Z3904,Z616⟩,⟨Z940,(R (R Z2459 u47 47) u64 64),(R Z4000 u112 112),Z940⟩,⟨Z1225,(R (R Z2959 u123 123) u125 125),(R Z4082 u107 107),Z1225⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1631 u31 31) u64 64),Z3670,(R u7 Z318 7)⟩,⟨Z701,(R (R Z2058 u103 103) u112 112),Z3925,Z701⟩,⟨(R u82 Z997 82),(R (R Z2641 u119 119) u123 123),Z4026,(R u82 Z997 82)⟩,⟨(R u18 Z1293 18),(R (R Z3094 u59 59) u64 64),(R Z4107 u103 103),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1732 98),Z3762,(R u65 Z440 65)⟩,⟨Z790,(R u98 Z2158 98),(R Z3956 u117 117),Z790⟩,⟨(R u82 Z1103 82),Z2691,(R Z4045 u117 117),(R u82 Z1103 82)⟩,⟨Z1370,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z4137 u112 112),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1426,Z3460,(R u65 Z31 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1837 98),Z3864,(R (R Z560 u79 79) u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u111 (R u109 Z2315 109) 111),(R Z3979 u79 79),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1210,(R (R Z2907 u119 119) u128 128),(R Z4068 u107 107),Z1210⟩⟩,⟨⟨(R Z189 u66 66),(R u61 Z1454 61),Z3614,(R Z189 u66 66)⟩,⟨Z620,(R u98 Z1949 98),(R Z3909 u112 112),Z620⟩,⟨Z951,(R Z2539 u117 117),Z4011,Z951⟩,⟨Z1230,Z2965,Z4091,Z1230⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1657 u95 95) u128 128),Z3697,(R Z401 u71 71)⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z2096 109),(R Z3931 u112 112),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),Z2647,Z4030,(R u82 Z1008 82)⟩,⟨(R u18 Z1308 18),(R (R Z3118 u123 123) u128 128),(R Z4111 u103 103),(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1739 98),Z3787,(R u65 Z450 65)⟩,⟨Z795,(R (R Z2193 u47 47) u59 59),(R Z3962 u79 79),Z795⟩,⟨(R u82 Z1121 82),Z2697,Z4050,(R u82 Z1121 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3319,(R Z4144 u117 117),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1430,Z3467,(R u1 Z92 1)⟩,⟨Z598,(R u98 Z1841 98),Z3895,Z598⟩,⟨(R u82 Z907 82),Z2344,Z3985,(R u82 Z907 82)⟩,⟨Z1214,Z2912,Z4073,Z1214⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3619,(R u65 Z237 65)⟩,⟨Z652,Z2013,Z3915,Z652⟩,⟨Z962,(R u98 (R u82 Z2583 82) 98),Z4017,Z962⟩,⟨Z1262,(R u126 Z2997 126),Z4095,Z1262⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1669 1) 34),Z3719,Z406⟩,⟨Z780,(R u34 Z2122 34),Z3938,Z780⟩,⟨Z1021,Z2670,Z4035,Z1021⟩,⟨(R u82 Z1329 82),(R Z3123 u128 128),(R Z4118 u107 107),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z507 u66 66),Z1751,Z3829,(R Z507 u66 66)⟩,⟨Z815,Z2224,(R Z3966 u79 79),Z815⟩,⟨(R (R Z1176 u71 71) u95 95),(R u126 Z2793 126),(R Z4054 u107 107),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1395,Z3327,Z4150,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1403,Z3341,(R Z4160 u117 117)⟩,⟨Z518,(R (R Z1794 u103 103) u107 107),Z3848,Z518⟩,⟨(R (R Z827 u79 79) u112 112),Z2242,(R (R Z3972 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1182,(R (R Z2880 u55 55) u64 64),(R Z4060 u117 117),Z1182⟩⟩,⟨⟨(R u65 Z128 65),Z1438,Z3560,(R u65 Z128 65)⟩,⟨Z612,Z1905,Z3901,Z612⟩,⟨(R u82 (R Z916 u66 66) 82),(R u126 Z2375 126),(R Z3993 u103 103),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1222,Z2947,(R Z4079 u103 103),Z1222⟩⟩,⟨⟨(R u7 Z310 7),Z1514,Z3639,(R u7 Z310 7)⟩,⟨Z677,Z2031,Z3922,Z677⟩,⟨Z970,(R (R Z2615 u55 55) u59 59),(R Z4022 u103 103),Z970⟩,⟨Z1280,Z3071,(R (R Z4103 u103 103) u107 107),Z1280⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1720 34),Z3758,(R u1 Z424 1)⟩,⟨Z785,(R u98 Z2151 98),(R Z3949 u103 103),Z785⟩,⟨(R Z1072 u117 117),Z2682,(R Z4041 u112 112),(R Z1072 u117 117)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4134 u112 112),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1423,Z3439,(R u65 Z28 65)⟩,⟨Z531,(R u98 Z1827 98),Z3860,Z531⟩,⟨(R u82 (R u65 Z862 65) 82),(R u111 (R u109 Z2303 109) 111),(R (R Z3976 u79 79) u117 117),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1199,Z2897,Z4065,Z1199⟩⟩,⟨⟨Z184,Z1444,Z3578,Z184⟩,⟨Z617,(R u98 Z1942 98),Z3905,Z617⟩,⟨Z948,(R (R Z2460 u47 47) u64 64),(R Z4007 u117 117),Z948⟩,⟨Z1226,(R (R Z2960 u123 123) u125 125),(R Z4085 u112 112),Z1226⟩⟩,⟨⟨(R u7 Z320 7),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3680,(R u7 Z320 7)⟩,⟨(R Z721 u94 94),Z2064,Z3927,(R Z721 u94 94)⟩,⟨(R u82 Z998 82),(R (R Z2642 u119 119) u123 123),Z4027,(R u82 Z998 82)⟩,⟨(R u18 Z1297 18),(R (R Z3096 u59 59) u64 64),(R Z4108 u103 103),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1735 98),Z3763,(R u65 Z443 65)⟩,⟨Z791,(R u98 Z2160 98),Z3958,Z791⟩,⟨(R u82 Z1108 82),Z2692,Z4046,(R u82 Z1108 82)⟩,⟨Z1375,(R u126 (R (R Z3228 u94 94) u125 125) 126),(R Z4138 u112 112),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1427,Z3463,(R u65 Z32 65)⟩,⟨Z588,(R u98 Z1838 98),Z3866,Z588⟩,⟨(R u82 Z901 82),(R (R u109 Z2327 109) u125 125),Z3981,(R u82 Z901 82)⟩,⟨Z1211,(R (R Z2909 u119 119) u128 128),(R Z4070 u112 112),Z1211⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u61 Z1457 61),Z3616,(R u7 (R u1 Z205 1) 7)⟩,⟨Z621,(R u98 Z1950 98),Z3911,Z621⟩,⟨Z952,(R u34 (R u18 Z2557 18) 34),Z4012,Z952⟩,⟨Z1231,(R Z2990 u62 62),Z4092,Z1231⟩⟩,⟨⟨(R Z402 u71 71),(R u34 (R u1 Z1663 1) 34),Z3703,(R Z402 u71 71)⟩,⟨Z777,(R u109 Z2109 109),Z3933,Z777⟩,⟨(R u82 Z1009 82),Z2652,Z4031,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R (R Z3119 u123 123) u128 128),(R Z4112 u103 103),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1742 98),Z3789,(R u65 Z452 65)⟩,⟨Z796,(R (R Z2195 u47 47) u59 59),(R Z3963 u79 79),Z796⟩,⟨Z1129,Z2699,Z4051,Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),Z3321,Z4146,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1432,Z3488,(R u7 (R u1 Z99 1) 7)⟩,⟨Z600,Z1850,Z3896,Z600⟩,⟨(R u82 Z909 82),(R u126 (R u109 Z2361 109) 126),Z3986,(R u82 Z909 82)⟩,⟨Z1215,Z2922,(R Z4074 u117 117),Z1215⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3620,(R u65 Z239 65)⟩,⟨(R u109 Z653 109),Z2016,Z3916,(R u109 Z653 109)⟩,⟨Z963,(R u98 (R u82 Z2586 82) 98),Z4018,Z963⟩,⟨Z1265,(R u126 Z2998 126),Z4096,Z1265⟩⟩,⟨⟨(R u1 Z411 1),(R u98 (R u65 Z1689 65) 98),Z3721,(R u1 Z411 1)⟩,⟨Z781,(R u34 Z2125 34),(R Z3940 u79 79),Z781⟩,⟨Z1051,Z2678,Z4036,Z1051⟩,⟨(R Z1337 u94 94),(R u63 (R u61 Z3135 61) 63),(R (R Z4119 u107 107) u117 117),(R Z1337 u94 94)⟩⟩,⟨⟨(R Z509 u66 66),Z1763,Z3830,(R Z509 u66 66)⟩,⟨Z817,Z2228,(R Z3967 u79 79),Z817⟩,⟨(R (R Z1177 u95 95) u119 119),(R u126 Z2794 126),(R Z4056 u112 112),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1398,Z3333,(R Z4153 u117 117),Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1404,Z3432,Z4162⟩,⟨Z519,(R u34 Z1803 34),Z3849,Z519⟩,⟨(R u18 (R u1 Z833 1) 18),Z2265,(R Z3973 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1190,(R (R Z2881 u55 55) u64 64),Z4061,Z1190⟩⟩,⟨⟨(R u65 Z129 65),Z1439,Z3561,(R u65 Z129 65)⟩,⟨Z613,(R u34 Z1916 34),Z3902,Z613⟩,⟨Z917,(R (R Z2456 u47 47) u64 64),(R Z3994 u103 103),Z917⟩,⟨Z1223,Z2948,(R Z4080 u103 103),Z1223⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1629 u31 31) u64 64),Z3641,(R u7 Z315 7)⟩,⟨Z678,Z2053,Z3923,Z678⟩,⟨(R u18 Z971 18),(R (R Z2616 u55 55) u59 59),(R Z4023 u107 107),(R u18 Z971 18)⟩,⟨Z1282,(R (R Z3092 u59 59) u64 64),(R (R Z4105 u103 103) u112 112),Z1282⟩⟩,⟨⟨(R u65 Z434 65),(R u34 (R Z1729 u2 2) 34),Z3760,(R u65 Z434 65)⟩,⟨Z786,(R u98 Z2154 98),(R Z3950 u107 107),Z786⟩,⟨(R Z1074 u117 117),Z2683,Z4042,(R Z1074 u117 117)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4135 u112 112),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1424,Z3445,(R u65 Z29 65)⟩,⟨Z541,(R u98 Z1828 98),Z3861,Z541⟩,⟨(R u82 (R u65 Z864 65) 82),(R u111 (R u109 Z2306 109) 111),(R Z3977 u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1200,Z2898,Z4066,Z1200⟩⟩,⟨⟨Z185,Z1446,Z3579,Z185⟩,⟨Z618,(R u98 Z1943 98),(R Z3906 u103 103),Z618⟩,⟨Z949,Z2488,(R Z4008 u117 117),Z949⟩,⟨Z1227,(R (R Z2961 u123 123) u125 125),(R Z4086 u112 112),Z1227⟩⟩,⟨⟨(R u7 Z360 7),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3683,(R u7 Z360 7)⟩,⟨(R Z722 u94 94),Z2080,(R Z3928 u103 103),(R Z722 u94 94)⟩,⟨(R u82 Z1000 82),(R (R Z2645 u119 119) u123 123),Z4028,(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),Z3111,(R (R Z4109 u103 103) u117 117),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1736 98),Z3764,(R u65 Z446 65)⟩,⟨Z792,(R u98 Z2161 98),Z3959,Z792⟩,⟨(R u82 Z1109 82),Z2693,Z4047,(R u82 Z1109 82)⟩,⟨Z1381,Z3317,(R Z4139 u112 112),Z1381⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1428,Z3464,(R (R u65 Z34 65) u66 66)⟩,⟨Z590,(R u98 Z1839 98),Z3868,Z590⟩,⟨(R u82 Z902 82),Z2329,Z3982,(R u82 Z902 82)⟩,⟨Z1212,(R (R Z2910 u119 119) u128 128),Z4071,Z1212⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u61 Z1466 61),Z3617,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z643 u45 45),(R (R Z1979 u47 47) u55 55),Z3912,(R Z643 u45 45)⟩,⟨Z960,(R u34 (R u18 Z2561 18) 34),Z4013,Z960⟩,⟨Z1235,(R u126 Z2992 126),(R Z4093 u117 117),Z1235⟩⟩,⟨⟨(R Z403 u71 71),(R u34 (R u1 Z1666 1) 34),Z3706,(R Z403 u71 71)⟩,⟨Z778,(R Z2114 u107 107),(R Z3935 u117 117),Z778⟩,⟨(R u82 Z1011 82),Z2655,Z4032,(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),(R (R Z3120 u123 123) u128 128),(R (R Z4115 u107 107) u112 112),(R u82 Z1322 82)⟩⟩,⟨⟨Z471,(R u98 (R Z1745 u66 66) 98),Z3794,Z471⟩,⟨Z797,(R (R Z2196 u47 47) u59 59),(R Z3964 u79 79),Z797⟩,⟨(R u7 Z1135 7),(R u61 Z2717 61),Z4052,(R u7 Z1135 7)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3323,Z4147,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1433,Z3495,(R u7 (R u1 Z100 1) 7)⟩,⟨Z604,(R Z1877 u45 45),(R Z3897 u79 79),Z604⟩,⟨(R u82 Z910 82),(R u126 (R u109 Z2363 109) 126),Z3987,(R u82 Z910 82)⟩,⟨Z1216,(R u61 Z2929 61),Z4075,Z1216⟩⟩,⟨⟨Z277,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3632,Z277⟩,⟨(R u109 Z654 109),Z2019,Z3918,(R u109 Z654 109)⟩,⟨Z964,(R u98 (R u82 Z2587 82) 98),Z4019,Z964⟩,⟨Z1268,(R u126 Z3003 126),Z4097,Z1268⟩⟩,⟨⟨(R u1 Z414 1),(R u98 (R u65 Z1692 65) 98),Z3722,(R u1 Z414 1)⟩,⟨Z782,(R u34 Z2134 34),Z3943,Z782⟩,⟨Z1052,Z2679,Z4037,Z1052⟩,⟨Z1341,(R u63 (R u61 Z3137 61) 63),(R Z4120 u107 107),Z1341⟩⟩,⟨⟨(R Z510 u66 66),Z1764,Z3831,(R Z510 u66 66)⟩,⟨Z820,Z2229,(R Z3968 u79 79),Z820⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u126 Z2799 126),Z4057,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1399,Z3335,Z4155,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1413,Z3434,Z4163⟩,⟨Z522,(R u34 Z1811 34),Z3854,Z522⟩,⟨(R u18 (R u1 Z838 1) 18),Z2269,(R Z3974 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1191,(R (R Z2883 u55 55) u64 64),Z4062,Z1191⟩⟩,⟨⟨(R u65 Z130 65),Z1440,Z3572,(R u65 Z130 65)⟩,⟨Z615,(R u98 Z1932 98),Z3903,Z615⟩,⟨Z935,(R (R Z2458 u47 47) u64 64),(R Z3996 u107 107),Z935⟩,⟨Z1224,Z2958,(R Z4081 u107 107),Z1224⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1630 u31 31) u64 64),Z3644,(R u7 Z317 7)⟩,⟨Z681,Z2056,Z3924,Z681⟩,⟨(R u18 Z985 18),Z2624,(R Z4025 u112 112),(R u18 Z985 18)⟩,⟨Z1285,(R (R Z3093 u59 59) u64 64),(R Z4106 u103 103),Z1285⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1730 98),Z3761,(R u65 Z437 65)⟩,⟨Z787,(R u98 Z2157 98),(R Z3952 u112 112),Z787⟩,⟨(R u18 Z1087 18),Z2690,Z4043,(R u18 Z1087 18)⟩,⟨Z1369,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R (R Z4136 u112 112) u117 117),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1425,Z3449,(R u65 Z30 65)⟩,⟨Z546,(R u98 Z1836 98),Z3863,Z546⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z2309 109),(R Z3978 u79 79),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1202,(R (R Z2906 u119 119) u128 128),(R Z4067 u103 103),Z1202⟩⟩,⟨⟨Z186,Z1447,Z3613,Z186⟩,⟨Z619,(R u98 Z1948 98),(R Z3907 u107 107),Z619⟩,⟨Z950,(R Z2537 u117 117),Z4010,Z950⟩,⟨Z1228,(R (R Z2964 u123 123) u125 125),Z4090,Z1228⟩⟩,⟨⟨(R Z400 u71 71),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3684,(R Z400 u71 71)⟩,⟨(R u7 Z735 7),(R Z2089 u45 45),(R Z3929 u107 107),(R u7 Z735 7)⟩,⟨(R u82 Z1007 82),(R (R Z2646 u119 119) u123 123),(R Z4029 u117 117),(R u82 Z1007 82)⟩,⟨(R u18 Z1306 18),Z3112,(R Z4110 u103 103),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1737 98),Z3784,(R u65 Z449 65)⟩,⟨Z793,(R (R Z2191 u47 47) u59 59),(R Z3961 u79 79),Z793⟩,⟨(R u82 Z1115 82),Z2696,Z4048,(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3318,(R Z4143 u117 117),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1429,Z3465,(R u7 (R u1 Z89 1) 7)⟩,⟨Z597,(R u98 Z1840 98),Z3881,Z597⟩,⟨(R u82 Z906 82),Z2342,Z3984,(R u82 Z906 82)⟩,⟨Z1213,(R Z2911 u128 128),Z4072,Z1213⟩⟩,⟨⟨(R u65 Z226 65),Z1490,Z3618,(R u65 Z226 65)⟩,⟨Z650,Z2011,(R Z3913 u117 117),Z650⟩,⟨Z961,(R u98 (R u82 Z2577 82) 98),Z4014,Z961⟩,⟨Z1260,Z2995,(R Z4094 u117 117),Z1260⟩⟩,⟨⟨Z405,(R u34 (R u1 Z1668 1) 34),Z3716,Z405⟩,⟨Z779,(R u34 Z2119 34),Z3937,Z779⟩,⟨(R u82 Z1012 82),Z2664,Z4034,(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),(R (R Z3122 u123 123) u128 128),(R Z4117 u107 107),(R u82 Z1323 82)⟩⟩,⟨⟨Z472,Z1746,Z3823,Z472⟩,⟨Z814,Z2223,(R Z3965 u79 79),Z814⟩,⟨Z1156,Z2753,(R Z4053 u103 103),Z1156⟩,⟨Z1394,Z3325,Z4148,Z1394⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1436,Z3498,(R u7 (R u1 Z101 1) 7)⟩,⟨Z609,(R u109 Z1887 109),Z3899,Z609⟩,⟨(R u82 Z912 82),(R u126 (R u109 Z2365 109) 126),Z3988,(R u82 Z912 82)⟩,⟨Z1217,(R u61 Z2931 61),Z4076,Z1217⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1499 u95 95) u125 125),Z3633,(R u7 Z308 7)⟩,⟨(R u109 Z663 109),Z2020,(R Z3919 u79 79),(R u109 Z663 109)⟩,⟨Z966,Z2594,Z4020,Z966⟩,⟨Z1273,(R u126 Z3004 126),Z4098,Z1273⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R u65 Z1694 65) 98),Z3724,(R u1 Z421 1)⟩,⟨Z783,(R u34 Z2137 34),Z3945,Z783⟩,⟨Z1057,Z2680,(R Z4038 u103 103),Z1057⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u61 Z3139 61) 63),(R Z4121 u107 107),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z512,Z1769,Z3832,Z512⟩,⟨(R (R Z825 u79 79) u112 112),Z2230,(R (R Z3969 u79 79) u103 103),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2802 u117 117),Z4058,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1400,Z3337,(R Z4158 u117 117),Z1400⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

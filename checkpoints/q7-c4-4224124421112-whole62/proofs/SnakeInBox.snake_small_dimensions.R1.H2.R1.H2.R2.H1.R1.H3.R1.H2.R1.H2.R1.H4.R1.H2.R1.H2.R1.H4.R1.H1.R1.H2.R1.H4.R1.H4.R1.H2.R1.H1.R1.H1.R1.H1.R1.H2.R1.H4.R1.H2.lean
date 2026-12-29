import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 90119) (lf 66524279021593) (lf 129758144315562) (lf 10469687324)) (node (lf 5570256915) (lf 1859779) (lf 1693419988130136120) (lf 131953878499386)) (node (lf 6936696433977169445004) (lf 62128917192783) (lf 3195205) (lf 15704342624)) (node (lf 3288719403) (lf 68725987057749) (lf 3277173) (lf 3288719403))) (node (node (lf 11208302727) (lf 103916399648939) (lf 131957302051020) (lf 737315)) (node (lf 47830433718291) (lf 1646665) (lf 139104597409980) (lf 138551351017536)) (node (lf 53330676293649) (lf 50033618214931) (lf 3424597) (lf 133056611369066)) (node (lf 132504104607919) (lf 106993846205060452603936802) (lf 3506557) (lf 132504104607919))) (node (node (lf 2885902347) (lf 139101174472891) (lf 132506722107568) (lf 11677769774)) (node (lf 84626873552489231146975240) (lf 50033081294923) (lf 3244303) (lf 16643981379)) (node (lf 1368103) (lf 16443416725) (lf 3440993) (lf 1368103)) (node (lf 133603213598867) (lf 128108608643239) (lf 128652524994576) (lf 133603213598867))) (node (node (lf 1215997189231296518) (lf 11806208974138999439392) (lf 66528306159701) (lf 126456051843126)) (node (lf 50031738724379) (lf 14027432139) (lf 3309863) (lf 15435874390)) (node (lf 90067113590792198824411146) (lf 136903762026649) (lf 3457387) (lf 90067113590792198824411146)) (node (lf 3691405335) (lf 108807751488355205353373736) (lf 10201333784) (lf 3691405335)))) (node (node (node (lf 1138823) (lf 12416639129) (lf 62129722712141) (lf 128653330300956)) (node (lf 14161207443) (lf 1679561) (lf 136904835801273) (lf 12885450816)) (node (lf 1319063) (lf 62128917192777) (lf 3375433) (lf 16912449632)) (node (lf 11812593830) (lf 121510263619740) (lf 3375481) (lf 11812593830))) (node (node (lf 891803995751907463) (lf 103366643826858) (lf 62129722695729) (lf 16107044899)) (node (lf 47832446984211) (lf 99135754527527676485877768) (lf 3187075) (lf 1597526)) (node (lf 10805780625) (lf 1744981) (lf 3473751) (lf 138554572243056)) (node (lf 131953275027600) (lf 128658297348290) (lf 9663963152) (lf 131953275027600))) (node (node (lf 13624369291) (lf 12953559197) (lf 1666395641519816786) (lf 133052584837166)) (node (lf 84628054252200188107194376) (lf 50033081278475) (lf 3473689) (lf 737358)) (node (lf 127005338427527) (lf 1540279456911376406) (lf 3539297) (lf 127005338427527)) (node (lf 2007219) (lf 127008761233574) (lf 138548129792016) (lf 2007219))) (node (node (lf 3288604689) (lf 106115490054320) (lf 13724936101522781798484) (lf 136351656640566)) (node (lf 10537361547) (lf 15906513101) (lf 3162419) (lf 16643981398)) (node (lf 129205167022219) (lf 136354006204568) (lf 3244397) (lf 129205167022219)) (node (lf 101717107859607) (lf 131957033582792) (lf 131951596797976) (lf 101717107859607)))) (node (node (node (lf 1597579) (lf 136901614297241) (lf 59930564993069) (lf 138548935098396)) (node (lf 7748434236364146507923) (lf 1630279) (lf 136904768684216) (lf 12885639232)) (node (lf 18143888220177) (lf 114912656949392) (lf 3391821) (lf 16643981413)) (node (lf 62126769446959) (lf 1585320401323098192) (lf 3506553) (lf 62126769446959))) (node (node (lf 40133852274697) (lf 1548349) (lf 1657386792527724592) (lf 102266258800686)) (node (lf 12282175639) (lf 13490512009) (lf 3293443) (lf 1597541)) (node (lf 106113677861009) (lf 14564368595) (lf 3391835) (lf 106113677861009)) (node (lf 12550856883) (lf 860261) (lf 105562780467216) (lf 12550856883))) (node (node (lf 24740957888523) (lf 532535) (lf 134706483716275) (lf 105565330604086)) (node (lf 7969822190145161576596) (lf 1679437) (lf 3522845) (lf 15704342606)) (node (lf 126456052375686) (lf 53332287348809) (lf 3359079) (lf 126456052375686)) (node (lf 1548437) (lf 62129454243881) (lf 100065759117336) (lf 1548437))) (node (node (lf 936845489248239752) (lf 1597507) (lf 139104664576213) (lf 13087752250)) (node (lf 837755303000948874) (lf 44535523139655) (lf 3211577) (lf 15435874394)) (node (lf 128655344099466) (lf 1558296054712582170) (lf 3441009) (lf 128655344099466)) (node (lf 101167352135830) (lf 1630362445917470794) (lf 10469269532) (lf 101167352135830)))) (node (node (node (lf 188423) (lf 136902151184537) (lf 110016824868412175078228012) (lf 12885426211)) (node (lf 117108525703317) (lf 56630687948871) (lf 1711436585663037532) (lf 128655746220096)) (node (lf 53330676293661) (lf 63228026200147) (lf 3408207) (lf 133056342933606)) (node (lf 62125695639569) (lf 1585320401054597152) (lf 3391869) (lf 62125695639569))) (node (node (lf 1138699) (lf 68723839311901) (lf 132506789224625) (lf 11677581358)) (node (lf 1253401) (lf 15638143177) (lf 3482023) (lf 15705071722)) (node (lf 417827) (lf 14832836821) (lf 3539291) (lf 417827)) (node (lf 16308986035) (lf 1612345848116297798) (lf 9664380944) (lf 16308986035))) (node (node (lf 112160656171146) (lf 450607) (lf 1099011914909499570) (lf 12214517814)) (node (lf 1269787) (lf 6241787981) (lf 3260709) (lf 16912449614)) (node (lf 7046832169) (lf 66526963769429) (lf 3211625) (lf 7046832169)) (node (lf 1499191) (lf 66528037642313) (lf 13087473688) (lf 1499191))) (node (node (lf 5570207763) (lf 811075) (lf 16980549845) (lf 12483035194)) (node (lf 85835946946058649289785356) (lf 53331750412365) (lf 3350935) (lf 16643981402)) (node (lf 4094042157) (lf 53332555817037) (lf 3359091) (lf 4094042157)) (node (lf 66524816023607) (lf 130307900334283) (lf 105563585773596) (lf 66524816023607))))) (node (node (node (node (lf 286727) (lf 11511056563710617518104) (lf 129207784521898) (lf 10469720092)) (node (lf 10403094675) (lf 827469) (lf 1693419987324829752) (lf 133053390143546)) (node (lf 8117414157133615939732) (lf 53331750412305) (lf 3260741) (lf 16107044960)) (node (lf 385063) (lf 53332555767837) (lf 3309941) (lf 385063))) (node (node (lf 11208417415) (lf 103916399648923) (lf 138554371817676) (lf 786467)) (node (lf 30238247673863) (lf 7047028807) (lf 139104597278908) (lf 639043)) (node (lf 10805813401) (lf 63228026183699) (lf 3359063) (lf 136355146301546)) (node (lf 132503030849681) (lf 106994141352965631956762658) (lf 3383707) (lf 132503030849681))) (node (node (lf 5033385995) (lf 12685107357) (lf 1085497268139327664) (lf 126455514972206)) (node (lf 84628054144109948558278664) (lf 58829174317131) (lf 3178773) (lf 16644595832)) (node (lf 88858040197222780681601030) (lf 47834326425623) (lf 3473761) (lf 88858040197222780681601030)) (node (lf 1515699) (lf 127558852821190) (lf 131951059927056) (lf 1515699))) (node (node (lf 1187857) (lf 106115557171377) (lf 68727329415253) (lf 128655075131446)) (node (lf 50031738707979) (lf 14832738507) (lf 3162411) (lf 15704342614)) (node (lf 102816082649227) (lf 136903761928345) (lf 3506539) (lf 102816082649227)) (node (lf 3691307031) (lf 136905372803303) (lf 10201374744) (lf 3691307031)))) (node (node (node (lf 1204359) (lf 16711622839) (lf 62129722712109) (lf 131951865233436)) (node (lf 12013756563) (lf 1745097) (lf 136905574121688) (lf 13087801408)) (node (lf 1269911) (lf 53331750363153) (lf 3424585) (lf 15435874405)) (node (lf 11745444006) (lf 138553297895580) (lf 3408249) (lf 11745444006))) (node (node (lf 1122313) (lf 103366643826842) (lf 62129454063665) (lf 16643981347)) (node (lf 47832446984199) (lf 14027399367) (lf 3195139) (lf 1597530)) (node (lf 12953329817) (lf 7852433491) (lf 3490135) (lf 136355683172466)) (node (lf 131954281685136) (lf 133056343859394) (lf 95667175669776) (lf 131954281685136))) (node (node (lf 13624500363) (lf 16980123837) (lf 1666395641519816754) (lf 136351119769646)) (node (lf 101715094462601) (lf 58829174300683) (lf 3522841) (lf 786510)) (node (lf 127005875298439) (lf 1540278906820018198) (lf 3162467) (lf 127005875298439)) (node (lf 1548473) (lf 1908841) (lf 85772107743256) (lf 1548473))) (node (node (lf 97317584773261) (lf 106115490054304) (lf 139104933028083) (lf 138550679928886)) (node (lf 12550643867) (lf 14027432077) (lf 3277107) (lf 16912449622)) (node (lf 102266259726474) (lf 136354006106264) (lf 3285391) (lf 102266259726474)) (node (lf 100617327796375) (lf 136355080093896) (lf 133051108442136) (lf 100617327796375)))) (node (node (node (lf 1597587) (lf 12953526425) (lf 68727060930637) (lf 11677319203)) (node (lf 15944596496403) (lf 47834058006599) (lf 1121530463204868280) (lf 12885688384)) (node (lf 35736342732825) (lf 1728595) (lf 3440973) (lf 16912449637)) (node (lf 62125695688721) (lf 12986944727638820388896) (lf 3187075) (lf 62125695688721))) (node (node (lf 109960827576454) (lf 35738222026781) (lf 1657386792259289136) (lf 105564793733166)) (node (lf 12282159251) (lf 14564335817) (lf 3326211) (lf 15435874371)) (node (lf 864779649611399312) (lf 14832804051) (lf 3440987) (lf 864779649611399312)) (node (lf 12282388627) (lf 893029) (lf 9664225296) (lf 12282388627))) (node (node (lf 24740957921293) (lf 532527) (lf 134156727894226) (lf 12214362166)) (node (lf 7969822186296669536392) (lf 5436448843) (lf 3178789) (lf 16107044942)) (node (lf 3825541159) (lf 66526963769431) (lf 3408231) (lf 3825541159)) (node (lf 2007229) (lf 66527500755017) (lf 102264782405656) (lf 2007229))) (node (node (lf 936845490254913676) (lf 581699) (lf 16980549875) (lf 12482887738)) (node (lf 1286173) (lf 5302214727) (lf 3162431) (lf 15704342618)) (node (lf 3288703019) (lf 1558295504352788506) (lf 3457393) (lf 3288703019)) (node (lf 101167352037526) (lf 1630362445917470762) (lf 95667980976156) (lf 101167352037526)))) (node (node (node (lf 581639) (lf 1531963) (lf 139104396091627) (lf 1597475)) (node (lf 954848893111279762) (lf 47834057990151) (lf 1711436585662906428) (lf 131954281152576)) (node (lf 35736342700049) (lf 50033483997203) (lf 3440975) (lf 136354877866086)) (node (lf 62126769446929) (lf 12986944727638820388896) (lf 3416479) (lf 62126769446929))) (node (node (lf 221195) (lf 68723570745373) (lf 132506990739664) (lf 11677646894)) (node (lf 48929945346069) (lf 14564270217) (lf 3514795) (lf 16107044931)) (node (lf 811043) (lf 16443449557) (lf 3318163) (lf 811043)) (node (lf 102816619585683) (lf 1612345848116297766) (lf 9664413712) (lf 102816619585683))) (node (node (lf 5301739531) (lf 1432179869768663086) (lf 133605831098546) (lf 12214550582)) (node (lf 32437539397651) (lf 7315529805) (lf 3309861) (lf 737366)) (node (lf 7046897705) (lf 66526963769417) (lf 3309929) (lf 7046897705)) (node (lf 3825655859) (lf 66528037642281) (lf 10201186328) (lf 3825655859))) (node (node (lf 1812127763) (lf 1630403) (lf 2039929) (lf 12483076154)) (node (lf 85837127537679366701088780) (lf 62127843434573) (lf 3522881) (lf 16912449626)) (node (lf 7315267629) (lf 68725987057755) (lf 3391859) (lf 7315267629)) (node (lf 31339772715033) (lf 130307900334251) (lf 10469531676) (lf 31339772715033))))) (node (node (node (node (lf 548871) (lf 11511308765289750265880) (lf 1941613) (lf 10469769244)) (node (lf 10403111059) (lf 11953940565911115726914) (lf 136905641238713) (lf 136351925076026)) (node (lf 10805797015) (lf 62127843434513) (lf 3293509) (lf 16241279072)) (node (lf 97318524510375) (lf 53332555702301) (lf 3342709) (lf 97318524510375))) (node (node (lf 13355901063) (lf 103916399583387) (lf 138554573168844) (lf 15435874339)) (node (lf 47830433718279) (lf 4899528713) (lf 139104060407996) (lf 1597518)) (node (lf 10805813393) (lf 133055135768770) (lf 3408215) (lf 138554169589866)) (node (lf 132504104607889) (lf 106994141370980030466244642) (lf 83572547584016) (lf 132504104607889))) (node (node (lf 11476770955) (lf 16980091067) (lf 1990771) (lf 128654538260526)) (node (lf 84628054252200188107210772) (lf 58829040082955) (lf 3277077) (lf 16912449603)) (node (lf 100617059360903) (lf 1540279456911474758) (lf 3490145) (lf 100617059360903)) (node (lf 1548467) (lf 127558852821158) (lf 133050571571216) (lf 1548467))) (node (node (lf 3288473613) (lf 106115557105825) (lf 68727597867093) (lf 131953610063926)) (node (lf 10404224881745549475850) (lf 15906480331) (lf 3309867) (lf 16107044950)) (node (lf 129205167055019) (lf 136354006204616) (lf 3539307) (lf 129205167055019)) (node (lf 11437233557518980268054) (lf 132506789404873) (lf 126454038577176) (lf 11437233557518980268054)))) (node (node (node (lf 1597575) (lf 106115288719513) (lf 68726792478797) (lf 133051376877596)) (node (lf 14161240211) (lf 1745101) (lf 136905574121656) (lf 12885540928)) (node (lf 10738679958) (lf 62128917192721) (lf 3490121) (lf 15704342629)) (node (lf 1450033) (lf 138553297830044) (lf 3424633) (lf 1450033))) (node (node (lf 13745036271623) (lf 103366643761306) (lf 1657386792527921232) (lf 16912449571)) (node (lf 10268893331) (lf 14564270279) (lf 3227907) (lf 786499)) (node (lf 12953329809) (lf 7852433429) (lf 3539287) (lf 138554706460786)) (node (lf 1466419) (lf 133056612294850) (lf 100065222246416) (lf 1466419))) (node (node (lf 909820593553113227) (lf 139101174472861) (lf 1666395641519685682) (lf 138550143057966)) (node (lf 119309428072601) (lf 99740291179273090748661770) (lf 3244315) (lf 827470)) (node (lf 100067236438150) (lf 1777753) (lf 3309923) (lf 100067236438150)) (node (lf 1515669) (lf 66528037642343) (lf 10200834072) (lf 1515669))) (node (node (lf 792721505079361672) (lf 106115489988768) (lf 136905641320661) (lf 105565599039546)) (node (lf 12550627475) (lf 15906611405) (lf 3309875) (lf 786522)) (node (lf 128655344124075) (lf 1558296054712647754) (lf 3375473) (lf 128655344124075)) (node (lf 828762948696850582) (lf 136355549880520) (lf 136349643374616) (lf 828762948696850582)))) (node (node (node (lf 106662426919046) (lf 16711688377) (lf 68727060930605) (lf 12214255651)) (node (lf 46731190542357) (lf 56630151028807) (lf 2072701) (lf 12885729344)) (node (lf 53328528777241) (lf 50033618231379) (lf 3457357) (lf 128658296356966)) (node (lf 62125695672337) (lf 1585320401323098144) (lf 3219847) (lf 62125695672337))) (node (node (lf 109961364447366) (lf 68723839311931) (lf 132507057856689) (lf 11677491246)) (node (lf 12282159239) (lf 15638077641) (lf 3350935) (lf 15436636262)) (node (lf 319523) (lf 16443416787) (lf 3473755) (lf 319523)) (node (lf 16308953267) (lf 958565) (lf 13087408144) (lf 16308953267))) (node (node (lf 42333143965709) (lf 483383) (lf 134156727894194) (lf 13087719478)) (node (lf 7969822190145161576584) (lf 6241755211) (lf 3195173) (lf 16241279054)) (node (lf 7046766631) (lf 53332287348761) (lf 3457383) (lf 7046766631)) (node (lf 2007189) (lf 66527500754985) (lf 105563317338136) (lf 2007189))) (node (node (lf 936845490254913672) (lf 614467) (lf 16443662549) (lf 12482953274)) (node (lf 33537319477275) (lf 1504246261309063238) (lf 3211583) (lf 16107044954)) (node (lf 4094009387) (lf 1810525) (lf 3482023) (lf 4094009387)) (node (lf 100617260679318) (lf 1630362445917274154) (lf 100066027552796) (lf 100617260679318)))) (node (node (node (lf 2617434119) (lf 4094124083) (lf 132507057873101) (lf 639011)) (node (lf 1237015) (lf 56630687883271) (lf 1711436585126035516) (lf 133053792796736)) (node (lf 53328528744465) (lf 63227623530515) (lf 3457359) (lf 138553901154406)) (node (lf 91880723694654925561987088) (lf 1859683) (lf 3441021) (lf 91880723694654925561987088))) (node (node (lf 352267) (lf 12953559227) (lf 132506990739632) (lf 11677679662)) (node (lf 31338296188951) (lf 15638012041) (lf 3547567) (lf 16107724912)) (node (lf 335907) (lf 16443482325) (lf 3375457) (lf 335907)) (node (lf 133603213631667) (lf 1612345848116068390) (lf 9664462864) (lf 133603213631667))) (node (node (lf 5301739527) (lf 1581121) (lf 2007157) (lf 12214599734)) (node (lf 50029725442067) (lf 7315496973) (lf 3326245) (lf 786518)) (node (lf 7046766601) (lf 53332287234073) (lf 3359083) (lf 7046766601)) (node (lf 31339772796951) (lf 62129453998121) (lf 10201251864) (lf 31339772796951))) (node (node (lf 3422740499) (lf 1663171) (lf 66528306077753) (lf 126456320278586)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 3547567) (lf 827488)) (node (lf 7315365933) (lf 53332555816989) (lf 3424627) (lf 7315365933)) (node (lf 66524279136281) (lf 129758144512202) (lf 13087506460) (lf 66524279136281))))) (node (node (node (node (lf 9518817198302440800262) (lf 12953526455) (lf 68727060930667) (lf 126454307012636)) (node (lf 12013723795) (lf 1646787) (lf 136905641107641) (lf 138550948364346)) (node (lf 1319067) (lf 62128917192781) (lf 3342661) (lf 16643981408)) (node (lf 11812593834) (lf 68725987057693) (lf 3252619) (lf 11812593834))) (node (node (lf 13356032135) (lf 102816351084699) (lf 1974385) (lf 15704342563)) (node (lf 47832447000599) (lf 7047028745) (lf 3162371) (lf 704579)) (node (lf 12953329821) (lf 116562394103954) (lf 3424599) (lf 133057014022256)) (node (lf 105564995960976) (lf 133606435250403) (lf 85771570872336) (lf 105564995960976))) (node (node (lf 11476885643) (lf 139100906021021) (lf 64329148555347) (lf 131953073193006)) (node (lf 84628054252200188107210760) (lf 58829979639883) (lf 3375385) (lf 704590)) (node (lf 127005875364007) (lf 1540279456911474710) (lf 3514795) (lf 127005875364007)) (node (lf 1466517) (lf 127558852591782) (lf 136349106503696) (lf 1466517))) (node (node (lf 2214731785) (lf 106115288670369) (lf 13724918087124272316500) (lf 133053121708086)) (node (lf 10537361555) (lf 14832771277) (lf 3211569) (lf 16241279062)) (node (lf 129204361715851) (lf 119311240331416) (lf 3178861) (lf 129204361715851)) (node (lf 101717107957927) (lf 136905372803273) (lf 128653061865496) (lf 101717107957927)))) (node (node (node (lf 1204363) (lf 136902151184567) (lf 68726792478765) (lf 136349911810076)) (node (lf 14161436819) (lf 116561924391106) (lf 136905573990584) (lf 12885606464)) (node (lf 1318945) (lf 131955422757064) (lf 3342667) (lf 16107044965)) (node (lf 35737416622097) (lf 53332555800657) (lf 3449251) (lf 35737416622097))) (node (node (lf 22541666230281) (lf 102816283967642) (lf 1657386792527921200) (lf 100067235512366)) (node (lf 10268893319) (lf 15638012103) (lf 3260675) (lf 1597536)) (node (lf 106113677893777) (lf 102762974726248130400632852) (lf 3359067) (lf 138555109113976)) (node (lf 11289668611578869858322) (lf 827491) (lf 102264245534736) (lf 11289668611578869858322))) (node (node (lf 15944059559947) (lf 532539) (lf 1666395090623021106) (lf 102266795671606)) (node (lf 6789122479188201341064) (lf 112163810721930) (lf 3326235) (lf 15435874382)) (node (lf 126455515504774) (lf 53332287348821) (lf 3342691) (lf 126455515504774)) (node (lf 2007225) (lf 62129454243913) (lf 95667712540696) (lf 2007225))) (node (node (lf 936836693155217544) (lf 106115221553312) (lf 16712114419) (lf 12482797626)) (node (lf 12550627467) (lf 15906480269) (lf 3522871) (lf 827482)) (node (lf 128654538793098) (lf 1558296054712647706) (lf 3408241) (lf 128654538793098)) (node (lf 101167352135846) (lf 1925227) (lf 138548666662936) (lf 101167352135846)))) (node (node (node (lf 1105927) (lf 16711622809) (lf 68726792233005) (lf 12482723875)) (node (lf 1243039678253408274) (lf 56630687899719) (lf 68727329366109) (lf 126456722931776)) (node (lf 53328528777233) (lf 63227757764691) (lf 3359055) (lf 131956831289446)) (node (lf 35737416572945) (lf 1585320401323032608) (lf 3375485) (lf 35737416572945))) (node (node (lf 109961364504713) (lf 68723570860061) (lf 132507057660081) (lf 13087653934)) (node (lf 819738705199775878) (lf 14027399305) (lf 3449251) (lf 15704342595)) (node (lf 352291) (lf 14295916693) (lf 3490139) (lf 352291)) (node (lf 12550824083) (lf 1892455) (lf 9664315408) (lf 12550824083))) (node (node (lf 86321394720907) (lf 483375) (lf 134156727763122) (lf 12214452278)) (node (lf 7969822190145161560200) (lf 7315497035) (lf 3227941) (lf 16643981390)) (node (lf 3825606697) (lf 66526426882073) (lf 3506535) (lf 3825606697)) (node (lf 1098981675520901268) (lf 57731273269289) (lf 10201096216) (lf 1098981675520901268))) (node (node (lf 1204243) (lf 680003) (lf 16980582645) (lf 12482986042)) (node (lf 33537051025429) (lf 1712209) (lf 3277119) (lf 16241279066)) (node (lf 7315234859) (lf 53332555817045) (lf 3506545) (lf 7315234859)) (node (lf 1515577) (lf 1630361895557480490) (lf 102265050841116) (lf 1515577)))) (node (node (node (lf 4764917767) (lf 4094124059) (lf 139104127639757) (lf 704547)) (node (lf 30238247673875) (lf 109964519030918) (lf 139104597410012) (lf 136352327729216)) (node (lf 53330676293657) (lf 63228026216531) (lf 3490127) (lf 131957099724906)) (node (lf 106114751783057) (lf 63229100089443) (lf 3473789) (lf 106114751783057))) (node (node (lf 614411) (lf 106115557187741) (lf 132506990543024) (lf 11677728814)) (node (lf 31337759301641) (lf 1663051) (lf 3383707) (lf 16241942642)) (node (lf 1315106069726691362) (lf 14832803989) (lf 3408225) (lf 1315106069726691362)) (node (lf 133602945163411) (lf 1612345298024710182) (lf 126453501706256) (lf 133602945163411))) (node (node (lf 5301985297) (lf 4362477601) (lf 68727597867123) (lf 12214640694)) (node (lf 50029725442059) (lf 100344827939109294114947084) (lf 3211559) (lf 827478)) (node (lf 1400875) (lf 66526963769369) (lf 3391851) (lf 1400875)) (node (lf 3825655831) (lf 108807751456828358694338600) (lf 10201284632) (lf 3825655831))) (node (node (lf 5570224147) (lf 1728707) (lf 1693419988130267224) (lf 128655343566906)) (node (lf 85837127663781805736280076) (lf 62127843434569) (lf 3178821) (lf 15435874400)) (node (lf 1433647) (lf 68725718605853) (lf 3506547) (lf 1433647)) (node (lf 66524816023577) (lf 129758144512170) (lf 10469621788) (lf 66524816023577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ca398c3b30831 0x16c20c9c1930336 0x6460c985ab0322 0xee20c9c30105e9) (w 0xeea399c27304f2 0x154239ac1350276 0xf3438347378b46 0x12f427d47398dfe)) (q (w 0x13ee2c7858c897b 0x1cee2c6858f0ae1 0xe9c1e1473d8866 0x94c128862e8e7f) (w 0x1d0e2c785408e83 0x1d1e1cc87458b1a 0xf3423f47498902 0x1d362d1853c8e97))) (q (q (w 0xee43a7c7370b11 0x136a3a8c3cd0e96 0xa1409f85050a76 0x1d5625c85548ea7) (w 0x5941144757877e 0x1d6e2d1856c8eb3 0x62a25dc4bb0b21 0x1cf43a5475d82ca)) (q (w 0x1d7e0de81f08e7b 0x1d8637a837d0c15 0x1d8e186811d0731 0x193a3b2c2570c65) (w 0x18c23b3c24f04a2 0x18023b4c253049e 0x1b6c2ee837d0246 0xe641cb835306be)))) (q (q (q (w 0x70400a476b821e 0x13a62c984e88edb 0x15423b7c0210069 0x1a1a3b8c42d0eb6) (w 0x19b23b9c6a1047e 0x1dce3b9824d048e 0x1dd62cc859b0a7d 0x15123bbc6a90029)) (q (w 0x15d428e47798a8e 0x147e2a3851e8a3b 0x14f43bdc5a30a5d 0x1dfe35580148efb) (w 0x523c0c68b0029 0x19c400a47838d5e 0x12ee25d84808f0b 0x148a3c3c58f0a4d))) (q (q (w 0x1e2e2c487898b46 0x14aa3c6c6550029 0x1e1c28d44bb8976 0x19640fc86e88f1f) (w 0x51c0fa47918d1e 0x19641a986688f27 0x1e2429e47958cba 0x1e662cd85988f2f)) (q (w 0x1e6e189836f0d21 0x4fc278859509a9 0x1e7e11e864e8f3b 0xa123d0c23d0ce9) (w 0x12d426e47a389fe 0x58c0c544b5827e 0x1e96291834889bb 0x8aa3d3c46b091d))))) (q (q (q (q (w 0x11c11447a98482 0x3b43bf47ab8456 0x96431947ad81de 0x3bc07680148f5f) (w 0x1ece0b284008f63 0x1ed634982510cb9 0xffa3dbc1a104d1 0x51c0c447b9874e)) (q (w 0x1ef62d185168f77 0x166c29847bf8a7a 0xdbc3e0c5250a63 0x19340d087288f87) (w 0x1f1e3aa85288f8b 0x1f2e1a487c9877a 0x7ba3e6c1d3091d 0xf1a3e7c147038a))) (q (q (w 0x51c0c547d1828e 0x1c6418f86f08fa7 0x8d411986108fab 0x17cc11c864c8467) (w 0x9ec14083c8846b 0x1f661e683bc8faf 0x52102c79d0409 0x1a9400a479d8c6e)) (q (w 0x1f760b181868fb7 0x10fc21e82b507d5 0x1f860dd81f08fbf 0xace15982b90881) (w 0x192a25cc4b90ae5 0x1bb22b9c63b06a6 0x1f8e302870906fe 0x120a3f2c5a30ab9)))) (q (q (q (w 0x6340c447e78e76 0x15f62c7857c8fd3 0x15e22aec75b0ab9 0x162424145798b46) (w 0x10c42ae83f48fd7 0x126c25b859c8abb 0x72c11544b78b1a 0x164c25347ed8386)) (q (w 0x4fc00384d30fdf 0x1fce23084808fe3 0x154a3fac35f0901 0x113c1df857b0b36) (w 0x12a425380068af7 0x12a60598014894f 0x1e642b747f7816a 0x1fee22f844c8ff3))) (q (q (w 0x1fd23fec45f0935 0x12420147f583fa 0x1d142414049808e 0x200620d83fe8fff) (w 0x61a3adc75b0a2d 0x1f9c219480382ca 0x201620d849e8fcf 0x7e634581f90d85)) (q (w 0x201e1ba845d0945 0x157a404c5750ac1 0x4ac2ee455f8b36 0x1e460ec879103fa) (w 0x10ea1f2c3e50875 0x904251480b880a 0x191c0c785c2901b 0x101c24e418f8322)))))) (q (q (q (q (q (w 0x203e3c4856c8323 0x61a408c4070861 0x17c3464813808e 0x205e1f5843a902b) (w 0x206624581cf0921 0x19b240dc59b0a49 0x101c34d481d8456 0x20861ab8480903f)) (q (w 0x122a411c3cb0921 0x59c0c5482587d2 0x20a60a781f4904f 0x9b2415c5d90029) (w 0x10ca416c26f0396 0x165c24e482f8ae2 0x1fbc27f44bf897e 0xb427fc285000e))) (q (q (w 0x31c04a80930062 0x7d23f7c111018a 0x6f41174831837a 0x1f363e6826a9067) (w 0xe2e1c5828d0719 0x15da1c6c30d0731 0xcf422948358a8e 0x20de0de845a867b)) (q (w 0x31a41cc1b303e1 0x13fa41dc02f0402 0xf1a41ec2c10592 0x123a41fc2b50556) (w 0x12fc29748418396 0xc7c32c44bf86da 0x1efc1c848438cb6 0x211e1f18440908b)))) (q (q (q (w 0x21261a487970731 0x212e190831509fd 0xdb42b085750a69 0x2136163856187ee) (w 0x213e0e481d30451 0x1d1e1af87470905 0xdec1b84851879a 0x21563be839490a7)) (q (w 0x151c2bf485786de 0x143a42cc5370892 0x1c16684b309f2 0x143e41a8544859b) (w 0x114c41ac1c908b5 0x217623a845290b7 0x6b422b485f874e 0x694125842490c3))) (q (q (w 0x31a431c26b04de 0x148c08785a3098e 0x7f40538349021a 0x18bc00785cf016e) (w 0x432015c63b0056 0x1efc17a44c78252 0x1d0431947bf8732 0x16ac094886590c6)) (q (w 0x15cc14687bf0606 0x190c31d829908f6 0x2196146886490cf 0xac433810f0066) (w 0x18fc31d85730532 0x11ec31c885f0c86 0x73c0e184568057 0x1ac026402b8056))))) (q (q (q (q (w 0x4342d5844107f6 0xbdc181864708a6 0xbd40c9845d0796 0x162428d87f50906) (w 0x148c29385a30b1e 0xa641ab80a70692 0x7f431d80b70c7e 0x217c321800f0b9e)) (q (w 0x10dc187406b8c5e 0x15c037c06d00de 0x84c04c80ce861f 0x48408b86330be6) (w 0x16ac18187bf021e 0xe5204cc63f098e 0xdec2f986330232 0x1d43268057034a))) (q (q (w 0x191c2d5841b00de 0xbd40c982f70606 0x168c2c7853d0a36 0x4241a485230a4e) (w 0xa642b98099013a 0xac035863b0c7e 0x18e442f8643051a 0x8b2015c47b0c7a)) (q (w 0xdec24e86310462 0xfec20d864d04aa 0x11741e684530c8e 0x16242cb87f50906) (w 0x29c1a485230b46 0x18ec31f829906ae 0x190c20285cf03fa 0x1932035c62f10be)))) (q (q (q (w 0x32c43240998836 0x1ac0198129098e 0x18ca065c6390c7a 0x4643238075034a) (w 0xe441ca83cd05ee 0xdf429e85570772 0x17cc2d18547073a 0x15c291852b0806)) (q (w 0x2740378349008a 0x18e414c8129098e 0x19c1cc44378c7e 0x168c284853d0552) (w 0x15341d283b90aa2 0x20f425883d30a76 0xa6405480ab000e 0xdec32640678606))) (q (q (w 0x9ac1c8824d0157 0x18cc2f9853d0426 0x43c09081170b46 0x19c1a488490a46) (w 0x32c21b85ab0606 0x18ec14c863f0ae6 0x18d423d802b00d6 0xfbc22286410c26)) (q (w 0x18bc01c8329051a 0x18f442f86390c86 0x19e0e1848e8057 0xf2c035c1c30919) (w 0x151c2ab83b90197 0x173a21bc3490a56 0xa6421b8361014e 0xe74033834d0c76))))))) (q (q (q (q (q (q (w 0x18bc236845308ae 0x26432344378c86 0x149c3a183948133 0x10dc015864a898f) (w 0x10b2015c85f0c72 0x95431845098602 0x1ec631b87b10e87 0x1fd608a80e90be5)) (q (w 0xae01587b10c5d 0xe52432c1691065 0x294425486786be 0xd241a2837905fa) (w 0x14f429483950732 0x15442aa85a30aea 0x83c24683cb0772 0x184c31a87690c66))) (q (q (w 0x17ca2aac2990c82 0x47408a85ab061e 0xd431e8555021e 0xd341b0863f0b9e) (w 0x114c22b839d00ce 0x190c01c828d08da 0x217c31c88650c76 0x4b4086430f8056)) (q (w 0x20f41e983b890d3 0x12c429d854d074a 0xa6405280a1000e 0x173c095810c90d7) (w 0x15142a3855710d6 0x16ac18183990f7e 0x184c31a809d10d2 0x21ae14c80390c82)))) (q (q (q (w 0x14f420d80ab0729 0x148c18085a30c8e 0x18cc43583491092 0x18e414c83ef0ed2) (w 0xca42b9863d0c76 0x2ae222863f0c96 0x173c106814f03e5 0x21a643485ab023a)) (q (w 0x17cc02b803500dd 0x173c08e81150b56 0x1da431988690162 0xee202bc28d021e) (w 0x18fa037c54d074a 0x219418780ab00ae 0x15e015885f0c86 0x173c3fa85550c79))) (q (q (w 0x6f41a683610c7e 0xe4236845700ce 0x20f2055c85f0c86 0xd241b8801d07a6) (w 0x148c29783bf0772 0xc842a385a30aae 0xe5442b85450a7a 0x3a431e85f306fa)) (q (w 0x190430986350ae6 0x18ec31c829901b2 0x14ec270430f8c96 0x1c0aa81430962) (w 0x18fa0aac3bf0772 0x100c1ce8329061e 0xc3e42f8643008e 0x16ac319820d10c5))))) (q (q (q (q (w 0x3a42f981170232 0x18fc08787f50b9e 0xe7431c80ab061e 0x18ec02b80470806) (w 0x2172015c02b051a 0x8ba015c02b07f2 0x1d0c3b6845b07f6 0x15e01587b10c6e)) (q (w 0x116c201876d02d5 0x7dc0a781ee8157 0x16642cd858b0902 0x15cc31e837b0932) (w 0x11c4326863f0c96 0x6fc22b845d08da 0x2ac1d380570c5e 0x18dc0158015080a))) (q (q (w 0x15c31b82ce80af 0x1e92015c02b051a 0x4b403a40578b46 0x191c2d58021086a) (w 0xc0418181f3091a 0x18cc3df820f05ee 0xa642aa87690592 0x2ae31b80090fee)) (q (w 0x16ac319820f10c5 0xc3e087811d023e 0x18e431f80ab0c75 0x115c0de830f0c7a) (w 0x10dc31f8453073a 0xd341b085cf0c72 0xa34236845700ce 0xa12055c6430056)))) (q (q (q (w 0x3442e7430f8a0e 0xd240fb80bd021e 0x14fc2928481072a 0x12642cc859b0b16) (w 0x11c41a0864d06f6 0x26205ec45d0676 0xe541cc837b0602 0xca60da84568133)) (q (w 0x18dc31e87f7017a 0x18ec14c8009080a 0xd221a0c62f0c72 0x126404e85991036) (w 0x11c4326837b017a 0x78c1a440bd88ba 0x168c2ab8523077e 0xfe62a2853d0a8e))) (q (q (w 0x2f422b81b90e85 0x18ec14c84050c7a 0x192c2b983410c72 0x190c01580ab0c7e) (w 0x2ae01383c48057 0xee2015c85f0055 0x2f61e683010ee2 0xbd21a0c5470a55)) (q (w 0x1cec216443785ee 0x190c32383cd0e96 0x138627e84ee88e3 0x11c6323830108e1) (w 0x10b4277c50f0721 0x151c2d0849c8a0f 0x1cc2d5452b8a8a 0x10c4034810f031a)))))) (q (q (q (q (q (w 0x9c01281f280d3 0x15560e484528a5f 0x20941a680cb0a0d 0x15cc28340cb8c8e) (w 0xc04065864b079a 0x191c2aa84510c72 0x1014326837b0c86 0xac147841f083a)) (q (w 0x11bc32540cb8c6e 0x18e4180842d079a 0x12642cc859b0ade 0xdec065845708ba) (w 0x10743218647080a 0xac147841f0c9a 0x8c0a7402b8c6e 0x18fa065c1ef03e2))) (q (q (w 0x216a015c63d0056 0xae0158451874e 0xd122aac77d072d 0xc0414c842d101e) (w 0x3d408185f28adf 0xdbc087823101b2 0x165c2998099093a 0x149c2d1858f0a7a)) (q (w 0x18e414c83450a46 0x15b403483988133 0xd1429185a30a7a 0x11bc41240698602) (w 0xa64034834d0ae6 0x101417482ef0c72 0x191c321802b0626 0x14ec2c140698c76)))) (q (q (q (w 0x11a614284690a0a 0x15cc1e6856f0c71 0xcc419a88250c96 0x18dc31d8069051e) (w 0x190c0158313080a 0x1da2034c63f0c8e 0x115431983fb0452 0x123c03381cb042a)) (q (w 0x107414783350662 0x19e015863700d2 0x149e2a08787068d 0xdec03385730131) (w 0xccc19b8313080a 0x18ec20d864d0c7a 0x18dc034841d051e 0x19e31f86430056))) (q (q (w 0x7c2034c215091d 0x5ac20140998112 0xccc42084a2866f 0x107c235828f0662) (w 0x15be1808638883f 0xa3421245838722 0x11bc22a808f064e 0xac20f8067074e)) (q (w 0x70c22a441f8c6e 0xf14013829e8b17 0xfb41e140278786 0xc041e5842c8b33) (w 0x168c2b68639004e 0x18ec2b983450a46 0xac18984050c6e 0x107c2cc82910c8e))))) (q (q (q (q (w 0x107e31f8067074e 0xf2219bc2cf066d 0xcdc004829f029a 0x11541d381b50372) (w 0x107c20e828f066a 0x19c1d3802b0c6e 0x19e235849e8057 0x12420a6c53d072d)) (q (w 0x107e10c833787d2 0x12c41e7853b00dd 0xc8400c80071096 0x64c1a283490592) (w 0x168c2ab85170a46 0xe442a2853d0a8e 0xcda037c3010532 0x11bc19443378422))) (q (q (w 0x166603786388653 0x107c31983370e81 0x1bc1a683550b9e 0x184c31a863f06f6) (w 0x18ec32386430c82 0xfbc22283378c72 0x107e31b828f05a2 0xd2439dc7970721)) (q (w 0x107e20f863c8e87 0xd3431e85990c7d 0x11ac033882506ea 0x18d431d841f0c9a) (w 0xfbc22286410c26 0xa3c16886430056 0xa12033c6470c6e 0x14ec14a841f8a0a)))) (q (q (q (w 0x4fc1ce84db0772 0x1174232815708a6 0x15dc3a584830866 0x15142a385910aae) (w 0xf342838391082a 0x5ec41745058602 0x159c2c684190b1e 0x11742c9847f08e2)) (q (w 0xe741d284530a96 0x111432086130c6a 0xc0432183cd07de 0xdd424f44198c8e) (w 0x11742d1853d0722 0xf341dc87510aa2 0x11c632383010c86 0x106631c82990832))) (q (q (w 0x18e22b3c74508fd 0x184c31a837b0a0a 0x192c16886430c82 0x163420c864c8b1b) (w 0x191c16886430ae6 0x19c31f863b0c96 0x18f40158637051e 0x10660e284a080cf)) (q (w 0x7ca2c6c46b08ae 0x78c229862f090a 0xd241ce8141013a 0x155c29183b9077a) (w 0x151429e85470b46 0xca43a041e38796 0xc0c2d581a50c66 0x10ec21f81e30722)))))))) (q (q (q (q (q (q (q (w 0xca431745998532 0xe441fe839d07f2 0xdec2cc82f705c2 0xa3c2c6864d0c7e) (w 0x18ec14c802b0c6e 0x86409587cc8b1b 0x2c4108875e8ee3 0x18ca108c7410ed2)) (q (w 0xd542e782110ee2 0x18e431d858d069a 0x163603386430c7e 0x7419083151079) (w 0xefc17a834507a6 0x155c28b85230772 0x151429e85470b46 0x7614c83910e86))) (q (q (w 0x91c12687690c65 0xdf432685f3094a 0x18ec2b9801d06f6 0x18e41fe863f073a) (w 0x205c17b82e105ce 0x184c31a858d0c96 0xa3c321802b0c82 0x19e31e80670c6e)) (q (w 0x64a170c5470a6d 0xa6418082c1108a 0x20941a68639066e 0x11b432184450c8e) (w 0x1aa173c37b0c76 0x166417b839103c6 0x1ae31c829908ae 0x173c10c82110c65)))) (q (q (q (w 0x1ac1a68355091e 0xfbc173837b0c86 0x18ec033846d0056 0x1064326406b8c7e) (w 0x11b422b802b00d6 0x141a035c63d00ce 0x6f43a041e38826 0x12c16742118ed2)) (q (w 0x78a173c3ff07fa 0x78e1e685050602 0x78c05e84970ea1 0x11c432640bd8532) (w 0x184c31a8647017a 0xa64229839d0c82 0x127c32640bd8c86 0x18d400e837506f6))) (q (q (w 0x154200ec6410c26 0x7431e41e38e9a 0x15cc05e881705ee 0x192c32186390c7e) (w 0x1ac229839d0c76 0x7603384750056 0x8aa033c23104d1 0xbd2035c0eb047e)) (q (w 0x114400e40bd8532 0xcde107848e803b 0xc9a1d5c2810755 0x9ec14f432784fe) (w 0xb3e13e82ce853f 0x63a192c27f0649 0xec41ef418f84ba 0xf861d883e087bf))))) (q (q (q (q (w 0x6ba20cc3b508cd 0x4d40a141398272 0x58609b81608287 0xe820d7c13b0745) (w 0x4ec1d243a18276 0xe963c886e88747 0xb32233c2630f9d 0x9d441e42cd84ea)) (q (w 0x11c613b884a88db 0x1a23ac4b1000d 0x12ac00344978966 0x12b625680068957) (w 0x4fa003c4af000d 0x135409f44af89a6 0x12ce26b813e8963 0x4fa269c4d9027d))) (q (q (w 0x13dc12d413f89b6 0x135e27a825a89ab 0xa1212dc4f304b5 0x140c14244d98a02) (w 0x136e28682a8850b 0xb7a154c50b0551 0x144416f44f38a2a 0xb7e28982de89eb)) (q (w 0x13d2197c521065d 0x163c15444f58b36 0xcbe2c7832e8553 0x136a279c57509e5) (w 0x13f426544db8a8e 0x134627e84d08997 0x138a27bc5930a95 0x164c12d44e38b26)))) (q (q (q (w 0x12ae2ca84aa84b7 0x1362258c5950961 0x161c25644d98b2a 0x12ce2c384b2895b) (w 0x134a003c56b000d 0x15ac14244d38ad6 0x11d629d8474850b 0x133a20fc53b083d)) (q (w 0x13e424b44cf89f2 0x6be13c81ae892f 0xe8a1d0c2790741 0xebc0d743a384f2) (w 0xe861d783a0835f 0xea21d1c3af0745 0xa0400a44f98502 0x140630d801489fb))) (q (q (w 0x52281c6b10029 0x1afc00a45058d6a 0x142e35e80148a0f 0x52286c5fd0029) (w 0x1ae400a45118d86 0x14562da80148a27 0xc9a28bc0d90f35 0xb1c05e4521811e)) (q (w 0x148e2988518817b 0x1d4a29bc423102d 0x5ba1eac3d307aa 0x5bc117453b808e) (w 0x151e23a84ec8a8b 0x152e240878b068d 0x116a19ec3330679 0xdca19ac455066a)))))) (q (q (q (q (q (w 0x108c21d45518f82 0x15d6075822a8ad7 0x161e05a80b309f9 0x115a2c6c089064d) (w 0x2c078458f8626 0x165605981f08b27 0x148c1b64599837e 0xdbc3e083468a47)) (q (w 0x152e053854a8b37 0x12fa2d1c2e10aed 0x155a2dac407058e 0xa641dc836d05c2) (w 0x1d6c17a461b858e 0x2cc3ce46b1885a 0x29c1a346c3816a 0x152e0fe854a8e9b))) (q (q (w 0xdfc11c84b70901 0xa4c23644b788be 0x107e20f855a8ea3 0xd141f888090a51) (w 0xc7c1638299073e 0x105420987528ab7 0x1dc6203842c8ebf 0x123a3c5c31f0c75)) (q (w 0x83c248479188ba 0x1e960e984a48f37 0xff23d8c85906d9 0xc4c1b647cf85c6) (w 0xff415f836c8feb 0x203e00e83a70626 0xd9240bc2c70f7d 0x101c24c481b851a)))) (q (q (q (w 0x202e1e5880a904b 0x10f2173c28905cd 0x203a15ac43f056a 0xb9e31b83a705ce) (w 0x203e14d80190691 0x1152417c3a707f9 0x49c135483d88e6 0xb6416a82f49083)) (q (w 0xb660a183be85ab 0xbd401f8019092d 0x7760ee8138807f 0xe52420c24d1081) (w 0x2092422c49b0eea 0xa24212482588be 0xf12015c82f0056 0xe52157c3c9055e))) (q (q (w 0x71411645278a4e 0x1fd242cc22f1097 0x1fd60158451057e 0x8aa42ec2990689) (w 0x104c216485f8a76 0x6f40f7486385f6 0xf7e20f83de90cb 0x9a220fc75b0861)) (q (w 0x14ac1cb475b841e 0x7ca434c387046e 0x52c435c1f50386 0xd3c1c8486d816a) (w 0xab401343818702 0xd84147486f8786 0x864137436186c6 0xf9e1f3881886c7))))) (q (q (q (q (w 0x206623b820b0919 0x21c623b82450945 0x21ce25784e302c1 0x8aa43ac1bb03e9) (w 0x21e612188778362 0xdc243dc1bb0f39 0x110243ec3950efa 0x364086487f85ee)) (q (w 0x220e18f885c9103 0x221631b83a710dd 0x158a443c50f072d 0x6f411548898ef2) (w 0x223618087709117 0x223e23781b908ad 0x128a448c1cb0941 0x148422a48938396))) (q (q (w 0x49c2f9452188a6 0x225e20e828e912b 0xe5a3a6c3550e99 0x10c244cc30d022e) (w 0x45c2d5489b8a1e 0x1d163a28394913b 0x9b240dc2891035 0x2c40f8489f824e)) (q (w 0x228e0e0822e9143 0xe62275c4eb0271 0xe62452c42d0a1e 0x159c1cc48a786a6) (w 0x22a618483d90acf 0x30a455c3410afd 0x143c21948ad805a 0x22c6186838d115f)))) (q (q (q (w 0xd12459c31f068d 0xc7c2a548b5863e 0x92c13548b788be 0x22ee23b848e9173) (w 0x2f245ec4770941 0xe52291c2c70a46 0x10ca295c3870a56 0xe1c31c830109de)) (q (w 0x9ac0c682490be6 0x215a277c3cb04de 0x8f431880e10f16 0x9a409385f3070e) (w 0x150c25c8433031a 0xc04277810f0732 0x1bc31d478b8796 0x1924173864300df))) (q (q (w 0x184c31a86410f16 0x1914431853d0ef6 0xe1c2168405111a 0x150c25c81270be6) (w 0x18e4180810f0732 0xd3424484ef0796 0x18fc32686470c7a 0xb9c15c83ec85cf)) (q (w 0xc3444d838c85cf 0x122609681a8871b 0x2112277c1d30919 0x49c2f9878b870e) (w 0x2112431c231021e 0x11d2422c387022e 0x1efc04980a30596 0xa9c15180c9018e))))))) (q (q (q (q (q (q (w 0xb0c02a84f4917f 0x18f2161c8bf061e 0x18e4442864300de 0x1226244826a80df) (w 0x192245fc4ef04d2 0xc4c18f81e510c2 0x1e241e3874d0282 0x152429e864309c2)) (q (w 0x1d0c1c882910532 0x18e41bd80a70602 0x18bc2e7863d0c76 0x7dc243820f0432) (w 0x18fc3268647117e 0x1d4a0f2c2e7069a 0xc241ed84650476 0x10bc24c849d060e))) (q (q (w 0x14fc25c87990862 0x17cc1c383950a86 0x19041c685ab025e 0x43c0c686130c6a) (w 0xc1e1bd863c825f 0x4e2217c3cd0e79 0x1124225831d03b6 0x12bc2a784e90742)) (q (w 0xf6c18ec75f096a 0x11fc3a58481046e 0x15e43cc84fb0936 0xe5429e853f0a82) (w 0x22a409385f3070e 0x184c31a864108be 0x121e20a8407021e 0x16ac10081310b9d)))) (q (q (q (w 0x1194184830d0ebe 0xf343a584830866 0x12e427d88850c86 0xe1c1ca85430a82) (w 0x121c32481270be6 0x43c09784070c8a 0x1904134826b031a 0xd3432386130c6a)) (q (w 0x16843bc8582825f 0x117c2f983870936 0x138611886490492 0x74c32183a708a9) (w 0x167427d874b038a 0x16761c382310936 0xcc419385990c5d 0x714318845704aa))) (q (q (w 0x13842ce845d047a 0x138631f834d0c96 0x12e42cec56f0861 0x1914203849d0b3e) (w 0x9242f9838709c2 0x1386118863f031a 0x101c209806f0c89 0xe5429f8799093a)) (q (w 0x17cc22f83870c92 0x9bc087812710c6 0x1904097823109c2 0x18fc32386130c6a) (w 0x18c2037c64b069a 0x70c317825500d6 0xb140b0406b840e 0x1d7c2ce412f87e6))))) (q (q (q (q (w 0x12041ed83d908ca 0x150425c84fb0906 0x184c31a86410a86 0xe1c270c583058b) (w 0x9b40c6806b0be6 0x1ae32381f7069a 0xb1424e84290905 0x14fc2a0879909f6)) (q (w 0x18e416186448b3b 0x13cc15f802b09ae 0x139c187819d00aa 0x8dc25884b5027e) (w 0xb1424e842b02f2 0x119432186490ebe 0xf341ed83d908be 0x1e6427d84830902))) (q (q (w 0x150c29f85410996 0x17cc1c385830a92 0x43c06685cf024e 0x1bc0fb81cb00d6) (w 0x190417381e50c96 0x193432386130c6a 0x1ae1a6863f04ba 0xc72037c4650ebd)) (q (w 0x8ec11b83db07b2 0x1264240847f0e96 0x15e422f849b104a 0x13ec29f87990a7a) (w 0x121c24c40cd8a82 0x80424141e588be 0x4bc32242c387b6 0x15427982bf0056)))) (q (q (q (w 0xf64219402b833a 0x15bc219412f8612 0x192c097806f07b6 0x126c24e845d091e) (w 0x150c29f84b90f32 0x63430986350c82 0x160c135823104de 0xb9c3e6857285cf)) (q (w 0x10ca173c647060e 0x4b42d5830d1046 0x43c1ca85430972 0x18f2184c269031a) (w 0xf3432486430fea 0x1914184864b03ca 0xc341c68433080e 0x9a40c6812d0b56))) (q (q (w 0x12e429e877b0c8e 0xe5429f87990a86 0x18fc03582e7021e 0x3841b743098c9a) (w 0x7f412d863d063b 0xf6400e84830626 0xb0c03784af0542 0x794324812b0b9e)) (q (w 0x1054322848f0c96 0x12742f9845d080e 0xc24118812710c6 0x15043bd879909f6) (w 0x19041ca853d0a7e 0x97432386130c6a 0x18fc03582e7021e 0xd5431d41e58c9a)))))) (q (q (q (q (q (w 0x12e41e584328613 0xc341cb85430922 0x634087812d0b56 0x135e1ed875e890f) (w 0x150c25c84330862 0x4c42d5830d072e 0xd641ad835f0b9e 0x9a40c684870c96)) (q (w 0x43c30986350c82 0xd663c8849a8263 0xe5c186812d0b55 0x43c1ac85a10ef2) (w 0x173a098c1310462 0x4c4325835f0256 0x1ac173864703ca 0x2252098c64d0c7e))) (q (q (w 0xb9c09881e5870e 0x1ae035863f0c9a 0x63410a84e10c95 0xc1c0e581f704da) (w 0xc242e741318c8e 0x4c609885730432 0x139c27181af0055 0x12bc321854f061e)) (q (w 0x10ac23284b50962 0x56421483cd07b2 0x33424184810c92 0x1f9427d8179046e) (w 0x150c2a082c50be6 0xe542ce81270a7a 0x191c30986350c82 0x43c0fb825d0c9a)))) (q (q (q (w 0x1ac09882150c96 0x4c40f2864d0c7e 0xae326863f00d6 0xac1af82150c95) (w 0x1ac098812b0b9e 0x52015c63f0c9a 0xea2035c0230112 0x4c60b281890292)) (q (w 0xdf433582470be9 0x58c116417986f6 0x86622b866683cb 0x8ba162c1170be9) (w 0x17c31742e782ca 0xd6e113845a86b3 0xc5425384c3012d 0x13c07e88570642))) (q (q (w 0xe542a484d101fe 0xea61ec84d681ff 0x1992214c169045d 0x10ae18085ad0346) (w 0x115a243c1c5045d 0xdf442b44c3864e 0x13861cc865c89af 0x8b22b7c1a3030d)) (q (w 0xcc4193457382ca 0x16760e284a28b07 0x1cf645a831f0f85 0x6223c8c1710315) (w 0x13ec23f47c38346 0x1636198858c8feb 0x11c23f5c7890fd5 0xc0c3df482380b6))))) (q (q (q (q (w 0xe543be836c90c3 0xc7c2a8888290c7 0xdcc3e083448aa3 0x22560dc8228910b) (w 0x22a607780ed0f19 0x100c1ff82e5059d 0xda4145836a917f 0xe64154854086d3)) (q (w 0x9aa1b5c031023a 0x70411548c18426 0x2316124826a9187 0x1d3e241874f0779) (w 0x9ba463c1ff079a 0x22c11448c9825a 0xc0c32e48cb845a 0x1f041b648cd8b5a))) (q (q (w 0x199418285ac919f 0xbd416b842c91a3 0x15b42ab851f05f6 0x101421848d38e6e) (w 0x235e0f5822e91ab 0x216246cc0870029 0x51c0f948db82c6 0x237e0d0813291bb)) (q (w 0xe6e408850f0735 0x128c25082ed0711 0x122e1a6848a91c3 0xebe13c83af0fe1) (w 0xefc1fb855f0aa5 0x2d4059877691c7 0x2400780b691cb 0x7bc05a88d891cf)))) (q (q (q (w 0xacc44b48e983e6 0x62c11381f4912f 0x13c02987f091d7 0x37404980fc809f) (w 0xffc172840280a7 0x23b6182843285cb 0x1ebe3a087af0ca1 0xe52452c3011149)) (q (w 0x107c0c948ef870e 0x100c1ff82bf080a 0x15541b8441f8602 0x11d427248f186fa) (w 0x67c34e44e582c2 0x95432d48f38b8a 0x3b408648f58cee 0xd4c42b48f7815a))) (q (q (w 0x23ee18f885691f3 0x115247ec0ef0459 0xba421148ff839e 0x1542480c43d0882) (w 0x1a4c163869d06a6 0x1a5c34688ff0d1e 0x1a7c0e183ef09f2 0x23c2481c213042e)) (q (w 0x1a42482c2c70606 0x8ac10980d91206 0x95433681cb0386 0x1a4a481c2130ca2) (w 0x240a483c68f06a6 0x70c47f49038412 0x2426070890491ff 0x24123a2c7450901))))))))) (q (q (q (q (q (q (q (q (w 0x3bc3c0490b822e 0x72c40e490d81da 0x207632882550386 0xfc2487c2130412) (w 0x10ec27b8405035e 0xbf417c869b0f46 0x119422f82f70602 0x120c24083910796)) (q (w 0x1dec40484fb0a7a 0x36442985350a66 0x85c34f8907121e 0x1a34348837b058e) (w 0x1a5434481f70d26 0x214e48183b70426 0x18cc48682570cd9 0x19b2481c1470296))) (q (q (w 0x19440a48255121a 0x19b2481c9030f5e 0xabc14f47658eca 0x244610487ae921f) (w 0xa6434749138426 0x82432849158d2e 0x245e0b2866d04aa 0x19b248cc2130316)) (q (w 0x194412a81cb0452 0x70c48981850412 0x84c48b491b8426 0x247614c868c922f) (w 0x246c0c3491f8d1e 0x1a6448bc919122e 0x214e489821310a6 0x8a2489c9030d2d)))) (q (q (q (w 0x115a48cc1c30396 0x245c488491b811a 0xa441e449118426 0x156c16388850d2e) (w 0x241c347868d063e 0x248622d869c922f 0x14d247cc31f11f1 0x41c11547578eae)) (q (w 0x245a491c1c30396 0xb1c20285511226 0x241c34684a10d1e 0x72c34f881d01b2) (w 0x82434c81cf042e 0xeb434e88530d42 0x2446109868b1222 0x115c489c333064d))) (q (q (w 0x72c40e80ed0946 0x1a4448881c3039e 0x82432882550cda 0x207610988530d42) (w 0x93c12887ed0c9d 0x193a429c209103a 0x2074128824f1232 0xdc43ca88549223)) (q (w 0x59433182c7042e 0x195c1be81191222 0x1d0406c82130f6a 0x193c07585f50cb6) (w 0x20741288853049e 0xc0c18686d28e83 0xdec1be861090a7 0x17dc48286768c23))))) (q (q (q (q (w 0x215633f86730b5e 0x2152488c0d901de 0x1eb242ac0d901da 0x1f6c2868785120a) (w 0x244442a85150a26 0x3b43c1485581b2 0x1d02488c67901de 0x4542e749178412)) (q (w 0xd7c2e549258be6 0x241432249278c1e 0x1d963b487649253 0x7d2495c30d10a1) (w 0x1d940a2892d8386 0x24c602f8672925f 0x1942499c11d1255 0x24d63b3866d04aa))) (q (q (w 0x24de33c837d0bed 0x1fba49cc41b0879 0x153c0d7493b8146 0xb1c17a493d896a) (w 0x61c112826c927f 0xe5444483f69283 0x198a444c37d058e 0x183a4a1c69904a2)) (q (w 0x181430385cb1256 0x85449586f8928b 0x177c37686f10dea 0x24ac36b494783ee) (w 0x1b2c36786d3042a 0xefa495c1f70bb6 0x1efa4a4c53d0e6e 0xb1c1818905124e)))) (q (q (q (w 0x252e1bd866a924f 0x18625684c100c1 0x18e42f989290c7d 0x196a260c5ab0c7a) (w 0x1972494c63d04b2 0x1bea4a6c63f04b2 0x253e3088603070e 0x183c39189050b8d)) (q (w 0xd5c45b49518dae 0x254e1fc8394916f 0x255632c82590c75 0x1982263c4c71165) (w 0xbac02c4957873e 0x100a175c06d00ea 0xefc33083a706b6 0xa4c2a783a30306))) (q (q (w 0xb242368663092e 0x1cdc1b882bf058e 0xc7c29e86670ef6 0xe541898321062a) (w 0x17d408a837d09ae 0x36445480eb002e 0x196c32b83550fda 0x194c30a865f129a)) (q (w 0x255448b85d10c5e 0xa9423686388307 0x1dec063834906e2 0x152429e84cb0f12) (w 0x166c1ca8321062a 0x19040fb8355124a 0x245c2e780a70c26 0x24a407580d912aa)))))) (q (q (q (q (q (w 0x964077879d002e 0xa964a680ed0306 0x17cc152837d1299 0x60c12c80eb1252) (w 0x8f43d741838fda 0x60e0c187af04d6 0x16b2152c48d0cd1 0x179a1adc5ab04b2)) (q (w 0x45c18681650736 0x6e411e85a50452 0x9aa1cdc18d033e 0x25661098925847a) (w 0x1d624adc1a10bd2 0x1a7411889430372 0x36447c80ff120a 0x2bc2d8810d022e))) (q (q (w 0x1a3c30c86890346 0x1a4434d868d0baa 0x3fe0c1801712b6 0x1d6616482c108e1) (w 0x12e41b8836f025e 0x14f42a180d90ef6 0xc040578391021a 0x175434786190d2a)) (q (w 0x4be00b86910d1a 0xc042f580cd0721 0x17342eb85db0736 0x3fc09789590bc6) (w 0x17e207fc18d0306 0x3fe07f85cb12b2 0xb1c2c185511241 0x1a6434b881d01aa)))) (q (q (q (w 0x1a4434685d50d1e 0x364113822504da 0x840118149021a 0x61c0c481650262) (w 0x1a7a097c00d0016 0x4bc07f85ed12b2 0x85449240ff8306 0x5241ce83c8825f)) (q (w 0x78434b857d089e 0x166c148891f0a66 0x1a4418f873d06de 0x115a098c2510d1e) (w 0x11bc0dc848f0b06 0x43406c81310d3a 0x4bc2ea80af103a 0x60c005894f01fe))) (q (q (w 0x25642f740ff84a2 0xd4c2ee41318d42 0x4be09789590bda 0x241c34f81d5091d) (w 0x1754057881d01a2 0x4c407f834d025e 0x25642f040ff84a2 0x3fe12880ff0d26)) (q (w 0xc141b885a30861 0x1082097c2c7080e 0x12840b2813185da 0x73c48c81e18946) (w 0x176c48585e68737 0x16942ef85cb0bc2 0x168e135819f122e 0x7541c4881b01a1))))) (q (q (q (q (w 0x1284252847708f2 0x14d440483f5080a 0xdf440e82c706e2 0x17e4348868d0d32) (w 0x9b22e6c6930baa 0x59411285cd0b46 0x168e08580d902be 0x173613581c30451)) (q (w 0x91411445e38482 0x175440e80cf038e 0x168c0c580210bc6 0x60c12880ff0216) (w 0x9ac0e1822a8b47 0x2bc2ea82410bc7 0x94407f85a3021a 0x168e3cf826a81ff))) (q (q (w 0x62c01081d1019d 0x2bc0868741044a 0x71c11445eb8306 0x1e7e0108185019e) (w 0xb1c482842b11e1 0x5943cf818a8857 0x3643a0842b1286 0x46432d8657021a)) (q (w 0x2bc32e85f50ca2 0x862215c5eb0306 0xd342c181d50aa2 0x3540678661058e) (w 0x89c01081490cc6 0x10ac0c3818902ca 0x195c32d86590b46 0x2bc3a0810d01b2)))) (q (q (q (w 0x60c10d80ff0ba2 0x5240c540218016 0x2b446d878c81ab 0x60c45485d1021a) (w 0x3bc46d40ff8042 0x1e02215c1830433 0x1d0447b842b124a 0x21c11e822a8aa3)) (q (w 0x20aa2d1c0ed021a 0x3fc12885510856 0x15442ea85a30042 0x8601080ff04a2) (w 0x3ac07fc23f0bc5 0x842e882510baa 0x2494128868a8aa3 0x10ac057878d002a))) (q (q (w 0x1d0407588f7021a 0x233a010c0210aa2 0xdd4459842b863e 0x71c0dc81030d3a) (w 0xd5416382430456 0x3ac34786910d1a 0x17ae42185268aa3 0x6e4081866706ea)) (q (w 0x3ac121822b038e 0x47c32c802106aa 0x5944a1855104a2 0x27405b80230316) (w 0x2e40c1810d0f6a 0x3ac07f80eb0042 0x40e0b288be81ff 0x19822a8c23d0bc5))))))) (q (q (q (q (q (q (w 0x24822f1c69704a2 0x2224189831f073a 0x1a4434683550a4e 0x116c33347418d1e) (w 0x22241898843073a 0x196c32b83550a4e 0x1ed43a082510cb2 0x199c1aa85ea8e83)) (q (w 0xd5426345eb8cb2 0x94434786910d3a 0x17e22f5c7b50bd6 0x1d023cfc5f504a2) (w 0x17ae1be85eb0372 0x196a40dc7b50d22 0x45440d82510bd6 0x57c0b289430f3e))) (q (q (w 0x2dc3da80230316 0x60c2a8810d013a 0x154607f80210172 0xe9c0a083bf0bc5) (w 0x594201818b073a 0xb1c23689430526 0x1dec39b8371057e 0xc8418a853d0cce)) (q (w 0xdf442b83951086 0x18543da865706aa 0x5c32881130cbe 0x8445486590cb6) (w 0x21f22f5c18301b2 0x4541aa837d058e 0x36401087b50d1a 0x17ac12886910d1e)))) (q (q (q (w 0xd541be89529037 0x247c3da839d022a 0x1d740a485e3117e 0x1e0440d894302ca) (w 0x17ac128868f0d22 0x3fc01081830f3e 0x17322f5c55101de 0x61413645cd847a)) (q (w 0x115a40dc5cd044a 0x89c135881d839e 0x1d740c58721044a 0x594201481b9036) (w 0xc4c18f881a917f 0x36408a835510ae 0x233e0b285cc9037 0x233c30448f78e02))) (q (q (w 0x254e46786e29243 0x1bca40dc37d1035 0x24844a9881b119e 0x11742c7481b91ee) (w 0x8440d81828b1f 0x206e2f5855101fe 0x16f438487e3025d 0x2412097c6cb0e06)) (q (w 0x128437d48cf822a 0xfd247bc405080e 0x1e243f2834905e6 0xd5c47b84310ada) (w 0x1be436d86c9060a 0x1572179c5bb0dea 0x25422aec2c7060a 0x233c38148f786be))))) (q (q (q (q (w 0x1572467c60b0da6 0x4bc36584a1080a 0x23cc08a88f89243 0x23ce2d385c70b72) (w 0x4744a289051255 0x67c12e80b911e6 0x251a47cc1f70342 0x2e430185bb0222)) (q (w 0x23e446788f29257 0x115c495812f129e 0x108419383c70942 0xdc144828b057a) (w 0xfbc12e80b90052 0xa60d0819f031a 0x1b1c01bc0a71091 0x47449388f70cae))) (q (q (w 0x4be1f780b910a6 0x4541ab8301006d 0x171c2db85c30b72 0xbca01bc5a70b5a) (w 0xbce32d86db014e 0x16f201bc12f006d 0xbcc01b87031242 0x57c0c280290522)) (q (w 0x70c0e7810b0b9a 0x8411e826b042a 0x206c2a880d901fe 0x17ac0d0819f031a) (w 0x17ac2a889410306 0x241435240298306 0x145408880150d5e 0x3640108183033e)))) (q (q (q (w 0x3fc286881b0bd6 0x154407780290efe 0x60c2a885eb1282 0x196c12886908053) (w 0x4543a0837d006f 0xa207fc7b51286 0x3fc3cf412f8b46 0x57c04e8021025e)) (q (w 0x434043822f02ca 0x860c1802901da 0x3fe35082510cd5 0x4be2d682510b61) (w 0x21c11582430041 0x8601480ed021a 0x22ba014c94f0fc5 0xe343b184650752))) (q (q (w 0x60e088830d108a 0x128a179c91b1185 0x9aa098c4a10262 0xe321cdc23d0736) (w 0x622232c35f023a 0xae41f445518292 0xc422d1c48d091e 0x11c11545cd851a)) (q (w 0x17ae0e481d3109e 0xbd23a0c301072d 0x7723c7c3450f1e 0x90413441dd80fa) (w 0x106c3d288048fc7 0x206e1f1843c8f4b 0x152a427c2c706e1 0x13a4257454b86ae)))))) (q (q (q (q (q (w 0x233e1ba84a489d3 0x23ce018802f0ea5 0x174a47bc91701a1 0x196247cc68506ae) (w 0x174412a865d06aa 0x83c3e6490584aa 0xd4c1ab85e09237 0x17b41aa87069243)) (q (w 0xd7c2ee49279242 0x249c374892b8dba 0x24141a6891b124f 0x1a3c1aa86929283) (w 0x93c4a089458baa 0x251612789449283 0xc724a3c20f124d 0x1c1c1be830d0aaa))) (q (q (w 0xd542f345558c1e 0x7240f849518e02 0x249c19b810912a7 0x2504482834d128e) (w 0x7441354905928a 0x18bc09580b111ee 0x250648b834d0eca 0xaf424889070d3d)) (q (w 0xd340f981450066 0x71c06949458162 0x7c41a68129128a 0x71c47b49458162) (w 0x24d405881f1128a 0x7c24a2c917069a 0x2c447bc8f7038e 0x256648b812b069a)))) (q (q (q (w 0x25640e9848f0f29 0x245c095826b069a 0x93c10d8941128a 0x2416482825504ae) (w 0x225a4a0c167030d 0x1244480848d0676 0x1f8605987e0912f 0x251607681b70455)) (q (w 0x8b24acc0ef03c9 0x21524adc269030a 0x2494087812d0206 0x1e0c27e895b01d6) (w 0x86c11e894512b2 0x256e14c8848928b 0x256408682650fb9 0x248c4a2495981de))) (q (q (w 0xdf439e86be92bb 0x1f6c14c827f08b6 0x5427e87770a1a 0x1eb407689110a0a) (w 0x79c4a380d901d6 0x2574010810d028e 0x86c4ac8945122e 0x23de48b88f69223)) (q (w 0x1cf41a683550bb2 0x9fc1be88370d7e 0x1ddc28687db0532 0x141400a878309fa) (w 0x3ac07787ad01da 0x84086814701b2 0x25160d881f08bb3 0x4c34582510f1a))))) (q (q (q (q (w 0x25660db8014928f 0x123c2cb87fd0d3d 0xc941b683310ef6 0x244014869d0626) (w 0x74412186a108aa 0x1a34163824503a6 0x250c1158231006e 0x25763f0822f02ca)) (q (w 0x123c29e87950729 0xc941b683310ef6 0x74422a80910626 0x5e432b82c703a6) (w 0xdc3da895d04a2 0x8bc0b289430456 0x94432b40918fc2 0xa4189884d0d1a))) (q (q (w 0x9140e9824308ae 0x250c048839d075a 0x8ac117815f02ca 0x543f0803712b2) (w 0x41c0878911128e 0x176408388db0bb2 0xe7c3ab83728123 0x40c35c4325858e)) (q (w 0x141418f8299064a 0x22a441b81470d7e 0x1ddc128827f0d4a 0x3b4486801509fa) (w 0x50406c80ef0f5a 0xcc43f680908663 0x58c46c40919222 0x1a3a2ecc22b045a)))) (q (q (q (w 0xf7a3abc65904a2 0xf7e1d882730526 0xeb2454c28d06cd 0x9fc03543ad8502) (w 0x2366490892a80d7 0x13921d7c13b075d 0x45c48444e5826e 0xf7e14c83de91b7)) (q (w 0xea23afc3b30ebd 0xecc03743a98762 0xc2e185836a80df 0xb3a1b5c3b107a9) (w 0xece1fe83ff0096 0xc2a179c1c105e5 0x117c25d430b86ba 0x43c270435d916a))) (q (q (w 0x252a1eac255120a 0x67c136865b049a 0x47408a85ad0bea 0x16b412482c48977) (w 0x245c137826b033e 0xe441cc84bb0ba2 0x241429e83d50cba 0x86c12b862f126a)) (q (w 0xf7426942c584aa 0xcac04b84c5050a 0x38426b80fd00f2 0x197c30a8653120a) (w 0x16b408b81a10cca 0x18bc10d8935033e 0x10cc47a825504ae 0x15242a184d10972)))))))) (q (q (q (q (q (q (q (w 0xe1c20a84130732 0x19ac422811710d2 0x8c4124824b0bea 0x241405c891704d6) (w 0x19940cf85ad031a 0x95412b862f0342 0xa9203cc21b126a 0x92c2fa866b0306)) (q (w 0x8c4131824903a6 0x174432f86150ca6 0x67c2d68905031a 0x95c31781a10cca) (w 0x25e12a821b126a 0x120403784a10cd5 0x85433483d907b6 0x25c13581f7039e))) (q (q (w 0x12e427d84330796 0xe342a18541080a 0x1e42e8811d0ec6 0x67c0d085ad0cca) (w 0x18bc49a8905031a 0x86c30a865304ae 0x86c49a882d04aa 0x25e18f84d680f3)) (q (w 0x1e612a80790cb9 0x60e33083d705b1 0x215c131c75906e1 0x196c142c37d01c2) (w 0x1dec32f8615120a 0x49c2fa865d021e 0x1e409685ad00ba 0xb1412a821b126a)))) (q (q (q (w 0xe9c055829e854b 0xe8c0c180ab8e7e 0x236c45a86630cce 0x17d439b878904ae) (w 0xaa41e582a1024e 0x153c01883d50a82 0x16c25584df007e 0x1ef409685ad00ba)) (q (w 0x28430a8653058a 0x241415282931092 0x4ac2e8810f0cba 0x95410d893500f2) (w 0x1d4a018c21b11ea 0x3e41c1838502fa 0x1e606d809301f6 0x196206dc05b075d))) (q (q (w 0x23ea018c2550062 0x195a07cc90501c2 0x164a018c2550062 0x68446840fb8012) (w 0x4b44664183833e 0x18bc49a8183105a 0xc412a821b04ae 0x18e2018c2550cae)) (q (w 0x16ac31f81838606 0xa9612b882d025a 0xaa6103824b04d1 0xb1636c83030b91) (w 0xb662d383030bfd 0xb641c1c2370a55 0xcda1c2c905058a 0xa2414683eb06ce))))) (q (q (q (q (w 0x16543c143d58846 0x74c0e283d502ce 0x51c0a2820704d2 0xe140188189030e) (w 0x10fc20282a50552 0x4ac09681270882 0x20b408782f70062 0xe0e4828382854b)) (q (w 0x1e021c2c2890845 0x61a1eac0110026 0x4a43b743d782e2 0x1140388073057a) (w 0xc0c2d8818702e2 0x11040c4868d0d26 0xa943b282f7049e 0xc0c34944bb8436))) (q (q (w 0xef2270c5b1098b 0x49402c45938532 0xfac15e807500e2 0x6240c3814702ce) (w 0x1a3420e83030b62 0xc4127843f0d26 0x86c152876505ee 0x2cc41c40718976)) (q (w 0x5140b3878080eb 0x1d220ec189030e 0x107443f80710416 0x86c15287650976) (w 0x23a2038c031049e 0x2cc0078013125a 0x153c1d140138062 0x1cdc01f8883077e)))) (q (q (q (w 0x1d0c29e87bd0f12 0x12143ef42a58722 0x1a8420d88051272 0x1a44152837506f6) (w 0x241448f86930d1a 0xfbc344861900e2 0xc40a386970282 0x93c347821b0eca)) (q (w 0xc403b801300ea 0x86c1eb87648027 0x1a42009c013001e 0x4340878693102e) (w 0x1a421ebc24f120a 0xd24294851d017a 0x241414c83d7013a 0x1a5c20e869900e2))) (q (q (w 0x1e04023868f028e 0xc40c38189028a 0x93c10d87650026 0xc42009c24f0d1a) (w 0x10fc15a848f1152 0x42413742b58fbe 0xc40c4801303d2 0x12160e281f0883b)) (q (w 0xc420e820704d2 0xa8400e441d8026 0xb2418984710c92 0x215c07c805d0582) (w 0xdf43bd84c106e2 0x16ac2f9853d01c2 0x4b409383990c7a 0x2414086863f021e)))))) (q (q (q (q (q (w 0x95c31d86410c26 0x4c084882c803b 0x3841be82628977 0x107425d801c84c7) (w 0xad2038c01300e2 0x1b2c2ff8383080a 0x4ac09681270db2 0x9a412581d3021e)) (q (w 0x6240a3820704de 0xc412b80710c72 0x81c13740718026 0x4c1c1c031056b) (w 0x1c72009c071020e 0xfaa038c6d90532 0x82c2d14385870a 0x4c10d87650f76))) (q (q (w 0x168a1f5c1d30062 0x12ee0c4841d828e 0x83c25d824b0055 0x4c12b81d307d6) (w 0x11bc20e43eb8062 0x23422d44bb8312 0x2cc0df81f48b2b 0xc4c1ce84588e7f)) (q (w 0x4c10584ba900b 0xfac3ad821b0eca 0x206435043eb8062 0xef41c883cb06f6) (w 0x14a43c487550a7a 0x1a3434888b50602 0x1a5c48f86930d1e 0x1a740c48141028e)))) (q (q (q (w 0x241410d869b0eca 0xfac0098031049e 0x18e4182801c87d7 0xc408484848977) (w 0xc4107826f0eb6 0xdf407c43eb87d6 0x192431d863d01f3 0x1d6e12b85f30c7e)) (q (w 0x7ca40bc8530b85 0x11c3c04839883a 0x22c0c48187028a 0xa643e4888290d3) (w 0x39c08a85f88f93 0x1a5c2ea878110a2 0x7dc48b80470602 0x1a343498903028a))) (q (q (w 0x1a7c0fa81f1030e 0xfac009869b10d2 0x93c018821b0eca 0x2cc409878090d3) (w 0x1d940188869016a 0x1f2a409c24f0436 0x51c34b83cd123a 0x27434781890282)) (q (w 0x86c3b28031120a 0x4c127869b0d3e 0x78c1de486987d6 0xc041e682990732) (w 0x5040a386930d2e 0x4340c4868f021e 0x1a6c34f8031120a 0x21a434683eb0026))))) (q (q (q (q (w 0x93c10d87651026 0xf1415783ec83c7 0xf343f583489027 0xc044ad48698532) (w 0x1c741e6872e90ff 0xe0e1c181e28e3b 0x22a62de83050d95 0x23361c181e3025a)) (q (w 0x2334180830d0b6d 0x23361c181e3025a 0x4c46688170e05 0x205e1c181e3025a) (w 0xdf437282990549 0x18a40a0890511b6 0xc40a387170d76 0xa9419086e4854b))) (q (q (w 0x1b4c37a80e109ae 0x170c381810f120a 0x49c0c480130c16 0x205c1c181e3025a) (w 0xd1418b830e8c53 0xd0426d8705007e 0x234c05f85990a3e 0xef43e581f70aae)) (q (w 0x1b2c36e82990e9e 0x1ab437e86ff0bc2 0x241438387390c46 0x1f5218bc0770062) (w 0x1cdc3c483450fb2 0x1bc2466c3990a7a 0x23ee38c88d181f2 0xa6436a80f90d91)))) (q (q (q (w 0x233648288cd11f6 0x1b5c39588830df1 0x14f43c488cd0e36 0x4ac31483170732) (w 0x504018814703c6 0x43c48283eb0312 0x116a466c8170706 0xd141df8313073a)) (q (w 0x241438d86d70532 0x17414286f08e37 0xf6431286cf0b7e 0x1c6c24183b1079a) (w 0x23342cc81bf03ee 0x1cdc3bd8789025a 0xe642a084fb0a7a 0x78c0958629062e))) (q (q (w 0x6240a08031028e 0xe0c087890507d6 0x5ec06d4285902e 0x1741dd8433085a) (w 0x1ba42dc82c3079a 0xa142ee86e10d8e 0x150439b84b909f6 0xc5c1cc853d0a86)) (q (w 0x5041f5890500ee 0x43c0188189028e 0xe0c0f1812d0256 0x1e206dc629102e) (w 0x118423a830f05ba 0xed43bb86e70072 0x80c363829500ba 0x12c427384f1033a))))))) (q (q (q (w 0x5ec0ab813f096a 0x1cd4219842d0906 0x12e427d87d90e66 0x15041da84d10e6e) (w 0x159c2a4853d0a86 0x93c48282570732 0xc40a2814104aa 0x51c370419d879a)) (q (w 0x1ba2101c0310312 0xfac36e8203033a 0x205c1c1810f0312 0x1be20cec0db0c52) (w 0x3e6383872b01f2 0xe423a80a1068d 0x1b543ed813f088e 0xed40bd81570bb6))) (q (w 0x1ccc39a8299053a 0xeec219842d0906 0x1e241e687d90e96 0x150c25c853d0e6e) (w 0xe6447d854109f6 0x51c0a28141120a 0x2558062 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(9,16174678075),(14,58337090956980319960031291),(16,12550848672),(19,1044962122311205058),(20,16912711773),(21,1135039060446134318),(24,1491003),(27,12886392922),(31,8296332496021207130562548075782162),(36,129207784136843),(39,2028404380540865417948601748922374),(41,703177750965524787600633831443),(43,1860035030454681622),(48,19948973277228446670471174),(51,106115221553213),(52,136905573990593),(53,116009685147786),(55,2535600817311215543840439949131810),(56,1135033558256771143),(58,12349530259),(60,212523987676085549755578895146240878756293782488113164),(72,842269348794122374),(75,284755528844466903997535723546),(76,950360688727310483),(85,1094503917638443208),(94,100949254004974105169363023),(101,1035929081647349934),(102,480499473734255572127530993747382554083357),(106,127005338452103),(109,792729751550124061),(124,74962329580718472254717981),(125,102265051635847),(127,138551351492732),(129,1058470169796796554),(151,105565331259408),(152,1139544862251368636),(156,1378133375436873746),(159,1819509227992186914),(161,10846928735012546469894),(166,1855536378965262368),(170,487301465229079083184048208329127470645254),(176,10994520702001000833034),(188,57128644878783260614418486),(193,783679666912608273),(199,1080959577744744497),(200,14020088508102268911676),(201,12322934001327489499206),(206,8929016861422879465501),(215,194621209362531),(238,1378133375638200343),(240,76473561182700542774075563),(241,12886343739),(242,846779546028163211),(252,1116999922856960055),(257,792729748530446395),(258,297135834677153674679864803352),(264,133602676686913),(268,12550791307),(281,1134992872366907451),(282,9297942725251046023214),(298,22107163807168657463993842243686455746044365111325),(301,1751935443311968302),(305,3858165048411301542463756833301405698562957318),(335,13423403142),(338,2676327649230425715982312024492334839746412561),(340,139101174423728),(343,127008761258150),(345,132505715417264),(346,106115154444448),(353,13872496541112807530521),(354,1134986279256858705),(358,262466865186225991416331452422),(359,13691871370),(362,1504253408134668358),(364,702640713217220636),(367,126941195970631135958482956),(368,3514715),(370,129207784546474),(371,1058448728716075162),(373,6493974575657780330632),(377,1099011912359174291),(387,783695061149524014),(388,783679667449479193),(389,3837359656632313913361),(391,15052993570294320398402),(398,12765561280206010277917),(402,2332742054721546701969483549163546),(403,14228807826),(404,136905506832567),(407,127243722573444371188432916),(408,7084391993653261983878),(410,133605831123122),(411,1121530462130938039),(414,133605831188693),(416,3514711),(428,819750794995089425),(429,100067236249616),(430,309521584070549424160954171448),(432,1121515617918664857),(433,1121502421899804825),(436,16644776088),(437,299613227610234533880162254882),(448,12987070831177098764368),(449,11812470843),(450,9298276036165035172070),(453,16913244316),(454,34156139337730741036646417),(461,9335133471323024908448),(464,194620672491619),(465,194621209395299),(466,1116981224045748279),(468,309521583996843522005056110626),(469,16242229475),(470,16242262243),(471,3652653506969536118790),(473,129758144512204),(490,107215269707840),(491,475415524264146340043251302459),(495,297137346941367964621597106216),(496,13282196226605859799080),(498,1085497268072218825),(499,136905372664009),(501,16711548987),(508,106691504051671356668428343),(524,1675405039932162132),(526,75264635363083714307678375),(527,581900129045338900901715820592),(532,1058448728715903115),(533,12654984399105542512714),(535,36574286196931021798768688),(539,1504317179809054790),(552,133606435250386),(562,36574175493945280184918033),(563,8523265060698026549423),(564,307044495029306091031447011394),(566,2028466290842674116885172300431366),(568,2028466291749516060052333485178886),(570,14942159955973048975366),(578,103916198355094),(579,103916399575194),(580,8855306453475109773486),(581,136905574121561),(587,15089733908562725388294),(595,14351864145614343323654),(596,873798943158386822),(597,14499438098204019736582),(598,14647012050793696149510),(599,1747451633954258978),(600,1769969632091111458),(601,1787984030600593442),(602,1842027226129039394),(603,309521584070549424159477661725),(604,3481969),(605,477897449119582799253175910417),(606,3547457),(607,37782916774058281973399612),(608,70728580617034167438540826),(609,1099011913969713298),(610,864735663978184721),(611,284755528881373903497283764246),(613,3547417),(615,3350811),(616,3547421),(617,1805998429110075426),(618,1801475039213043758),(619,29319808829438021958082586),(620,14499591248083033849922),(621,129661131472797063147208712),(622,102816082608267),(624,864770298728800320),(625,3186987),(626,163425616307353245215308726278),(628,1382660064137248802),(629,1801471740409700370),(631,136904768463032),(633,128452353245149422426865676),(634,126034501605920164077453324),(635,3187043),(636,15705358563),(637,3449209),(638,124804368777350),(639,2028448957264014187361744988487686),(640,80273610948643),(641,80273610948709),(642,1035908187906162790),(643,1089951383434608754),(644,13577312604388730871887),(645,1080944184179867760),(646,702641815480746012),(647,3023201),(648,1116972981198831736),(649,1053922586415644778),(650,657604719695413264),(651,12766097264091903787072),(654,3481935),(655,3514703),(656,134156727894228),(657,264950301641537240492568870991),(659,29319845722928921511723030),(661,37782916796574629366071325),(663,109413756493959),(664,3416411),(667,623996742093032377856596476104),(669,128654538793115),(674,8633918497494601515146),(675,11326598117525976858630),(677,4464634531228745654297),(680,127005405601927),(682,5030423855269815266256870472679441),(685,284758853980834210783664201807),(686,279807093823638639888784769041),(687,3416427),(688,32342381650910976496189482),(693,9298244509318241714380),(695,132502896590993),(697,1058449279075868826),(698,103366643826845),(700,3383667),(701,34760417784597621097512998),(702,3449203),(705,14564352146),(707,124806851911818),(709,134156727894201),(710,14564352151),(711,133602609111123),(713,13208337187767973437478),(714,1094498966211616915),(716,133603012305043),(717,27808651554922487624187926),(718,139104597278899),(721,1121530463741853880),(730,309519165923766794971811274812),(742,117112015749264),(748,58639839069350577686372486),(753,126456723587174),(757,16443203723),(776,1134992874514653275),(781,2170475350252355925755882562535503),(788,96768768213051),(856,34156139369251542462447686),(865,824254399454986286),(909,59489890009551144399124541596416565286),(910,9298276032309361516649),(920,13429788191944845393964),(921,196819561537603),(922,196819561537571),(923,3383655),(924,1117019159009239136),(925,1544788004676763728),(926,34760011924706101771681818),(927,133602945056915),(928,12987016787981905813536),(929,29319845722928921377816598),(930,36574286124867380446691360),(931,36573843403003012200005657),(932,36574286124865180886564896),(933,13872496542763753201752),(934,12618009843415447429145),(935,36573843430029008950460454),(936,16617195862012337906097615151594356742),(937,247613398103517356856353030178),(938,3481959),(939,12886392918),(940,2028466291749516073564784185065478),(941,1089966777804742688),(942,129205167055014),(943,309519165997517732023195992098),(944,1080949679992873053),(945,12987016787981636935697),(946,12886425774),(947,12483739713),(948,12483674177),(949,1585355587641417808),(950,8965991420966902775942),(951,109962371203209),(952,13577366650333239771216),(953,851266649557827642),(954,3121505),(955,80273610948694),(956,3514721),(957,3383643),(958,2892123),(959,80273610948698),(960,864771402066083904),(961,80273610948704),(962,837749804301860922),(963,3449175),(964,3383639),(965,37783211944479808718897181),(966,819735405792378934),(967,26599578134329822517215302),(968,1053944579131490442),(969,1040432131183337622),(970,136351656386614),(971,2892119),(972,3416445),(973,1121523865061171383),(974,783706608773414958),(975,105565331357724),(976,106115556360250),(977,14315123807345938333762),(978,139104396075228),(979,1139547611231617208),(980,1139516821147631770),(981,103366643826827),(982,102814740168794),(983,12886393006),(984,35063091961364546388115530),(985,1062978718233223343),(986,12886392928),(987,1085473625686343855),(988,1094504467595583658),(989,127005875372207),(990,3383631),(991,29319698112943136233275424),(992,2842967),(993,132502896558225),(994,9298028305192797995054),(995,2941271),(996,284757644907386598719950020646),(997,31435871735624143372337174),(998,1121515067424571552),(999,1062978719844114637),(1000,1044962120432017583),(1001,127005875364010),(1002,1089997560506671187),(1003,15503745190),(1004,13208413754460270542886),(1005,80273610948686),(1006,102816149790859),(1007,1117025214578606256),(1008,102816686727315),(1009,1139516821147680944),(1010,3383659),(1011,36574175475925936020848688),(1012,11745411121),(1013,1544801199621603384),(1014,12550873242),(1015,3122240455364105195389349438561857214248787978),(1016,247607956756593337525648572422),(1017,13872496542212319518776),(1018,1896081971361939544),(1019,106664910053514),(1020,3121521),(1021,13651153631026661179442),(1022,14020088512500852293692),(1023,1589837195895308344),(1024,1139543212648317098),(1025,129205167063215),(1026,1099011911687364691),(1027,139100838338653),(1028,3481963),(1029,132505110683753),(1030,1139544860908855483),(1031,1540279456911450119),(1032,13577366650333239574576),(1033,1117024664487215270),(1034,105557411618833),(1035,11811823675),(1036,139104932921527),(1037,1121528814205984944),(1038,133604757151922),(1039,8855301915235832389696),(1040,13872496542762007986201),(1041,16617195862012035674647215643683856390),(1042,114852565094406983399596124),(1043,129204361674891),(1044,8486326530506415587462),(1045,684627416971264024),(1046,12953452704),(1047,1094504467595583690),(1048,1094477526070509718),(1049,1094477526070542490),(1050,134706483708114),(1051,1094498968359362743),(1052,75264635363083714307678358),(1053,693282995252667918627511648273),(1054,139104530219186),(1055,127007620407462),(1056,139101174431901),(1057,100063276326966),(1058,37783211944479808718872593),(1059,1121528813870252208),(1060,29319698144468883111936022),(1061,102816351076506),(1062,32342381650910976496230442),(1063,12765628834750780792858),(1064,299615645461932312132019552281),(1065,131947905556497),(1066,579403092211662194060695126048),(1067,29319845736440270149648410),(1068,12550750362),(1069,16309305554),(1070,12618036865563303231567),(1071,8633923006042299809963),(1072,29319698108436787558088721),(1073,29319845736440270149992480),(1074,1094477526137757862),(1075,12987052816778924392473),(1076,299615645461891783585207615510),(1077,12282282134),(1078,15503646855),(1079,1044962122311344322),(1080,139104932823227),(1081,247605538978759103909925765130),(1082,842273746773524627),(1083,103366643867802),(1084,102816619405466),(1085,56524034381554891686461486),(1086,29319845736440269612777498),(1087,279805582297415733729370046486),(1088,10738647067),(1089,103367400792108542938767439),(1090,27506309415048039130251290),(1091,1661881594988331040),(1092,2170460493158237499332609477705757),(1093,1094478076094898330),(1094,111225787599529900205940815),(1095,136905506832571),(1096,139104597409977),(1097,139104597278905),(1098,133603280773290),(1099,623997044324500793411344203952),(1100,12987016787981905403921),(1101,1589832798117167152),(1102,6420115509326666539037),(1103,106115489988765),(1104,101167352135833),(1105,1094477525197996179),(1106,34156139369260888915304480),(1107,12987052816778589241376),(1108,79172421288017),(1109,3039575),(1110,693273019548548698589418889223),(1111,1589832797848731696),(1112,34155991763778151360233489),(1113,12618090910408166268950),(1114,12618090910408166268998),(1115,37783396492986990186651673),(1116,139101174431904),(1117,139104932790456),(1118,139104932954300),(1119,1058470170803527855),(1120,106115489857689),(1121,1094478076094660755),(1122,106115221422237),(1123,299615645461891774238419107865),(1124,106115221553297),(1125,103366643761299),(1127,139104060145757),(1128,569487178452161535075688906781),(1129,13245271208861257801798),(1130,1657454962584191024),(1131,6899906535768877908119),(1132,10201538649),(1133,32342344752912630836076561),(1134,1040432681274695830),(1135,72844311567401956903420048),(1136,1139544860371943580),(1137,32342566145363964701524006),(1138,100615448510550),(1139,100065759912075),(1140,873799495061913738),(1141,6899906538517589876886),(1142,13577312602188029493265),(1143,12987070831177165439005),(1144,29319808793404826892607514),(1145,2028448957263792727353669141536777),(1146,12483739738),(1147,972878135564640406),(1148,9150422813659485626426),(1150,103366643761291),(1151,16309305529),(1152,1135039612953886896),(1153,1040437078247301184),(1154,729147),(1155,105561237168192),(1157,32342344752912628822786065),(1158,864793943195304000),(1159,1040455772092547206),(1161,14832787602),(1162,1035933472713662528),(1163,1515673),(1164,12550873258),(1165,1121515067424563360),(1167,105560029061184),(1168,83571004612695),(1169,12550873249),(1170,106115422945440),(1171,16644243545),(1172,12215238746),(1174,101717107851414),(1175,7084387495552266453127),(1176,102258474082321),(1177,36574175471427282584936465),(1178,12886425782),(1179,837755298839748666),(1181,25577393810342749760629556947743772732714110763015),(1182,34458149445222359743397922),(1183,12322906976431257542726),(1184,129204428857483),(1185,128655746842730),(1186,102816686727318),(1188,1589827299887857702),(1190,12215238752),(1191,138548934877277),(1192,1053925882802675799),(1193,134702523932822),(1194,12215238742),(1195,8486321992267675230262),(1197,255044967790932805512935505942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2c38287c90dd9 0x3e412a87390dfe 0x51c0a08905033a 0x624095810f07d6) (w 0x78c31488170062 0x1e8a07cc0db0706 0x136c1a2847f0656 0x2fc1a08589094e)) (q (w 0x1cdc46980a1014a 0x1f643e5874f0aae 0x1b2c3c182990072 0x1ab437e86ff0bc2) (w 0x148205fc7390c46 0x1b6424f819d867a 0xe740ab840500de 0x120c14b829908ba))) (q (q (w 0x1cd41dd8433085a 0xf343ec874b0e66 0xdf4131831c82af 0x189438586f104c7) (w 0xf64149830a850b 0x1b3c2df805d050a 0x12e427d81570bca 0x150c2a0877b0e6e)) (q (w 0x241405f83990a7a 0x18a440b810f0282 0x4b41f580f901b6 0x51c0f183830256) (w 0x55e0188189028a 0x1e2439b81b50e35 0x55c38383990a7a 0x51c0a083eb120a)))) (q (q (q (w 0xe0c08780310312 0x1e207cc0f9102e 0xa540bd83af00ca 0x1743ec83bb0866) (w 0x80426887370972 0x21442a4853d0a86 0x1b1c2dc8399114a 0x187c35386df0bba)) (q (w 0x50448280390dba 0x1ba41e688170256 0xe0c08781e3025a 0x3e410183eb0312) (w 0x36c07c87770c52 0x1960188189028a 0x1cdc3ec82990c01 0x17fc30283990a7a))) (q (q (w 0x18a4032860f0c0e 0xfac4828127102e 0x6240a3814103c6 0x1961c1810f0062) (w 0x13ec1f982c31279 0x1e629e85410fca 0x191c08381090975 0x78c09685ab0026)) (q (w 0xc415a806504ae 0x16c23a401383c6 0x12e025816a80cb 0x20ba06dc3ff07fa) (w 0x112c32487b90096 0x87425784f70742 0x204420a849b0c8a 0x95c32086130436))))) (q (q (q (q (w 0x6342188405076e 0xdc431e404b8026 0x130207cc73105ae 0x4b42b480f907de) (w 0x9ac259810f024e 0x184c118821f02fa 0x93c31981f70c82 0x2543a940f984ae)) (q (w 0x4ac2f985cf01fa 0x1904309810f024e 0x55e0fb88b90c6a 0xb1c407847106d9) (w 0x18ec31c863d01c6 0x18cc204840b02ae 0x13443208613049e 0x95c32687890a92))) (q (q (w 0x15e43cc804b01f2 0x10c41ed83d908fa 0x4c0c685430972 0xe4429f853d0ef6) (w 0x20bc32440e3920a 0xc741b8831f057e 0x18f442085f301c2 0x193407186450c76)) (q (w 0x18cc0fb847d0096 0x15e43bd8257049e 0x101429f87990a7a 0xe442a184b90862) (w 0xf6c009818d120a 0x18cc12584a08097 0x11742028257049e 0x13ec240806f0c9a)))) (q (q (q (w 0x150c25c84310a82 0x4c0c689050722 0x12c12b86350c26 0xaa025c3db07b2) (w 0x18cc025864b1032 0xf2c0188257049e 0x81c135404b884e 0x4b4071c24b00df)) (q (w 0x109c18685ab0056 0x22e4183864c8057 0x6a207cc12d040e 0x12c07c8013084e) (w 0x93c31980310056 0x12e12b863f04ae 0x1d6c26082a10155 0x17cc08b80e104c6))) (q (q (w 0x18f41e586410c26 0x18e431d805d0ef6 0x12c32381a50b56 0x18fc009824f0c66) (w 0x49c46240ab84ae 0x45c1be814c82af 0xc0c0ab85f30156 0x81c31f86390c7a)) (q (w 0x12c32381a50b56 0x93c31980130062 0xac219404b84ae 0x18cc009818d0062) (w 0x12e0258257049e 0xe441cc80f91139 0xac02585770ef2 0x18cc01889050c8e)))))) (q (q (q (q (q (w 0x18e2015c257049e 0x22e40848107003a 0x7612b824f0c66 0x115407083a70981) (w 0xc43ad863d036a 0xac0d285ab022e 0x17cc009824f0c66 0x211422e82570c7e)) (q (w 0xac0d285ab046e 0x93c31985f30c7e 0x12e48282570026 0x72055c3e30919) (w 0x16ac02587c50306 0x18fc0158427034a 0x17cc12786330026 0x93c319820704ae))) (q (q (w 0x55a00ec2570062 0x18cc018801d040e 0x32a00ec257049e 0x12e135802b838a) (w 0x18cc0188207003a 0x7b207cc257049e 0x6d43ad414d8366 0x45c07c810903e2)) (q (w 0x81c0ab85f30c7e 0x4c01881a50b56 0x3e612b824f0c66 0x81c0d4812d0095) (w 0x93c319801d01f2 0x7612b80310026 0x12e47481450029 0x24ba07cc37d10f9)))) (q (q (q (w 0x5ae018821b016a 0x16da0bdc24f0d19 0xc34180817b033e 0x22a40d4c01d0026) (w 0x78c0cf869283c7 0x6a400e8013049e 0x78e18f88848353 0xeb2100c9530919)) (q (w 0x6d40f74203836a 0x11bc20e81ee843b 0x1fd42b8421f836a 0xffc172842484af) (w 0x1c641e6872a84c7 0x634482842e850b 0x10ca14ac1a90026 0x4c0c6890504ae))) (q (q (w 0x2d40f642578352 0x24143f341ed828a 0xa5e0d48013031a 0xf2214ec2070d2d) (w 0x82c34f42a1921e 0xad6018824f040e 0x274350846b1071 0x15b434e83491022)) (q (w 0x146c3de831f0f0e 0x241414c80bd0f1e 0x4c0c68031049e 0xb1c0d48427003a) (w 0x23a405a83d48587 0xb760c2816703e6 0x63420f821f0755 0x1a6416e8299084e))))) (q (q (q (q (w 0x741db868f0586 0xb0e12780310026 0x1a4a16ec4b911a9 0x93c348817b0586) (w 0x80e10182a08587 0x209c00e8031028e 0x23740f788e9016a 0xb0c34b81470fae)) (q (w 0x1a7c00e8031049e 0x1442161c2b5049e 0xb9603a804b001a 0x802183c00d0eed) (w 0x1e0a185c8dd07d2 0xc2c04e859b06fa 0x14340708307063e 0x1dfc10f81570a0e))) (q (q (w 0x1d4025800d050e 0x109c018890505ca 0xb9600e82c3056a 0x1e6c246833b06cd) (w 0x22cc36e430b8162 0xe6418bc7050dda 0x9ac3c48779021e 0x10cc233856d0aee)) (q (w 0x241418583cb07d2 0x87c04e81a9031a 0x109c16182b50026 0x13ba10fc031003a) (w 0x42448d826b0572 0xb0c15a8031043e 0xc7c22b872a843f 0x1cbc1bf859b0626)))) (q (q (q (w 0x74c0e2824b01c2 0x24140ab826b0c1e 0x1ba437c809d056a 0xf7a185c2c3043e) (w 0x1fbc21986d702b6 0x150c16b84cb0972 0xe3407088f10a92 0x183c18a87631092)) (q (w 0x43c09385550e0e 0x1be42f686e90616 0x18ac36087110b8e 0x241404e80b1043e) (w 0x67c0d4818d0062 0xe400e80130586 0xc7c374421f85ca 0x171c08781270aaa))) (q (q (w 0x6d439586f9033e 0x7c4009801d0586 0x9ac15a8031043e 0x87c0f882c3038a) (w 0x1072161c2b50062 0x7cc0f882c30392 0x7401882b5043e 0x2344303421f884e)) (q (w 0x10cc1e682850dc2 0x6343b585430972 0x87c23d81a90026 0x2fc36e4285821e) (w 0x11ec0d48905050a 0x714135812b043e 0x7cc0f88141036a 0xc4103815711ba))))))) (q (q (q (q (q (q (w 0x2fe00e800f0012 0x1e0c08b812b04a9 0xc1c28a850d04d6 0x12c0a281b5038a) (w 0x1d40ab81f303e2 0x6a401880bf040e 0x74009819f043e 0x9561638372817f)) (q (w 0x15b439b891f0fb1 0x1a5c0a083cd0866 0xc412788dd03e6 0x6a400e8013031a) (w 0x1a5a142c21f017e 0x70c1e681f5028e 0x2fc14281f7052e 0x87c00e8031049e))) (q (q (w 0x45408085f8817f 0x1a4c1488849021e 0x11c02286970fa2 0x7340c583cb079a) (w 0x7dc0f482970396 0x87c04e81a9120a 0x1e0400e80b10baa 0x2fc34780b3016a)) (q (w 0x204a022c24f0062 0x7bc21381b5075a 0x209c10f847b008a 0x2fc05980b50f02) (w 0x116127801d0062 0x10cc14c80570ad9 0x11434b83cd0d1a 0x6a4009818d120a)))) (q (q (q (w 0x2fc347821f013a 0x116434e4045849e 0xeec1898447073a 0x15b43c48737068e) (w 0xa541e6845d0866 0x5040a381eb0d2e 0x93c482868f008a 0x6a400e8013031a)) (q (w 0xc405f809d043e 0x111c22c86d4808b 0x50414c83bb073a 0xc4c39b803103d6) (w 0x15b43c48349068e 0x117448280bf013a 0x1bfa02bc21f04ae 0x15c2df85e50ec6))) (q (q (w 0x51c022819f0162 0x1de4018801d0026 0x15e48280bf0aee 0x1794080c7630e71) (w 0x1de402b83cd0b7e 0x87c23d89050aee 0x51c022819f0162 0xc405f801d0026)) (q (w 0x736084826a80af 0xc5437842578496 0xf3431286b30752 0xa1412b871c850b) (w 0x14f4080425788f6 0x179412b83470f12 0x10cc21883cd0b7e 0x6a40c6890500ae))))) (q (q (q (q (w 0x2c404e821f08f6 0x4c0a38045033e 0x2fc01881e9003a 0x1de43b186dc80af) (w 0x1b841e684330aee 0x51c02b85b90bba 0x87c0d4818d120a 0x67c01880bf0162)) (q (w 0x15e009801d008a 0x2fc080c1c50399 0xa5c0fb81ef008a 0x6a602b8031043e) (w 0xa740f781010089 0xc405f8057049e 0x40610f81a9079a 0x209c103821d0759))) (q (q (w 0x15c080881309fa 0x2fc05980b5008a 0xc4213821f08f6 0xeb41504045803a) (w 0x81c10181ee80af 0x2fe0a38009104e 0x23a2080c2070095 0x51c3eb80bf040e)) (q (w 0x7d40b584a8817f 0x5ae01888e90386 0x10e441f829f0fa1 0x10141f241a9828e) (w 0xd24294880907e6 0x1a6c4828291053e 0x736127868f008a 0x1f94101c2c707ed)))) (q (q (q (w 0xf2c24185890d22 0x1a6448281cd0fa2 0xa841ce815f104e 0x274105869f03ee) (w 0x70c0fa81a90d1a 0x1f5c0b580090316 0x93c05f869b028e 0xc4009801d008a)) (q (w 0xa841d681b503de 0x2fc0b58009104e 0x7401881470fae 0x10ec177856a817f) (w 0x6a417b80bc8353 0x20f434884030d32 0x14743aa83bf073a 0x1341a483cb0a52))) (q (q (w 0x5040c2809d0f96 0x6d43c081ef03e2 0xa6400989050b32 0x11434d801d0d1a) (w 0xc434780bf0d2e 0x1fdc0a6404d849e 0x100c0c28167002a 0x7401883d50026)) (q (w 0x2fc02683ab049e 0xfdc1638690829b 0xefc0a0818b02be 0xd2429487551012) (w 0x1a3c14c801d120a 0x93c05f8697073e 0x73626283d68353 0x53434c81a9013a)))))) (q (q (q (q (q (w 0x68c2d8804d0d3a 0x7434682990026 0x2fc34b80450d36 0x16c2026c24f0d1e) (w 0x11434d81a3039a 0x5361278013003a 0xa3405e82f70a6d 0x20f419386910516)) (q (w 0x14a434e851d08b2 0x27405983490352 0x241434c84f9029a 0x2fc34b868d0532) (w 0x82c0e781c30d1e 0x11434d8031009a 0x7a4413414d849e 0xe744a441a98fee))) (q (q (w 0x61418184030ed6 0x4340fa86930282 0x82c34f814d0352 0x1a3414c804d0386) (w 0x68c2d880bf0d2e 0x4c00e80450d36 0x93c018868f07aa 0x43c4308692809b)) (q (w 0x2414086868d123e 0x11434d81a30b62 0x5361278013003a 0x14a428e84c505e9) (w 0x241434682990692 0x11434d81a30b62 0x2743478013003a 0x2fc34b82bf029a)))) (q (q (q (w 0x1a82026c04d049e 0xdd41bf86990f4a 0x24140f1873d058e 0x53612780450d36) (w 0x53434e881d0b31 0x1a3c34885f90532 0x540d9808d01ce 0xf5405f86970062)) (q (w 0x5ec02680d9049e 0x1a4c18984d68353 0xc40da890508ae 0x73c2ea8111049e) (w 0xc40da81f1122e 0x11434d81a30b62 0x93c2fc8013003a 0x1a3c14c814c839b))) (q (q (w 0x1a442fc81cd0d3a 0x2fc34b81a901d2 0x5ec02680d9049e 0x145c22e84588353) (w 0x1a8411b837f0936 0x1e641df839d107a 0x7ac34e87550a62 0x53429485250282)) (q (w 0xd240c586910bf2 0x1a3c02380e90532 0x5ec0d4809d0fee 0xc4482804d01b2) (w 0xf5400e80bf0d2e 0x5140b5404d849e 0xc40268009001a 0xa94413404d803a))))) (q (q (q (q (w 0x215c3a1871f00fe 0xdf418188db022e 0x1bd4381860b01c2 0x81c372829902ae) (w 0x67c2e18031120a 0x68436980bf0e2e 0x114009801d009a 0x404006850a80ff)) (q (w 0x684018820700ea 0x114009801d009a 0xd7c3a2400d80fe 0x7618187468027) (w 0x7c2018c0850455 0x5d4439404590f6 0x199c22f8668809b 0x6443fc881080ff))) (q (q (w 0x2fe0de8228810b 0x6f4432802303e1 0x53601189448203 0x1d220b5c323094d) (w 0x2120bdc35f061a 0xc7c30d41a9860a 0x8761c28900839b 0x126a10fc14703dd)) (q (w 0x1ff211bc36f0b1e 0x8aa127c3950eea 0x842e94257848a 0x2d44154285801a) (w 0x72c0f842958166 0x128421a848c852f 0xa960068630853b 0x9a20e6c39f0399)))) (q (q (q (w 0xa761258477053a 0x193a15ac9310b5d 0x8a2161c00d04b2 0x85414e42e58482) (w 0x5460a88188853b 0xd5445987970725 0x4542d242ef814e 0x4b41364307822e)) (q (w 0xc760dc883c8617 0x52191c1450eb9 0x8c0e985eb0062 0x7240e781ef03e2) (w 0xcee0cf826c8047 0xcf6140827f10b5 0xe0e00680210ce5 0x12a1c2c1bd08ad))) (q (q (w 0xfd21c9c7dd0fc2 0x4e21d4c18702be 0xe1c30043b589d2 0x8fe118823f0322) (w 0x14aa1eac9171141 0x51404843d7822a 0x2b4073810c87b7 0x116c19a832687bf)) (q (w 0xfae006867487cb 0x8de3cc8531046d 0x209a034c46f00d1 0x8540ab43fd8282) (w 0x102e0e1826a87ff 0x10760e281c30f6d 0x128a20fc1190db9 0x854135442588d6)))))))) (q (q (q (q (q (q (q (w 0x10e61d183be885f 0x12a21dc3cb0915 0x2c41ef810d01d2 0x11660e78890888f) (w 0x1b6a235c39f089d 0x9414f447d86fa 0x20f214fc2af0792 0x11dc09842af836a)) (q (w 0x7140e581ee8917 0x12a644b843c893f 0xe5c1a983030dad 0xc4c1c244b3872a) (w 0x27401183470977 0xcf60de833d03e2 0x160a260c7ed03e1 0x59442c44c5811a))) (q (q (w 0x18441c3860289b7 0xd4417e884889cf 0xd4c2e344e98526 0x229a259c4b3072a) (w 0x229a16cc60f05b2 0xb641c3872f058a 0xf8c33242c58966 0xaf401942d98cc2)) (q (w 0x16dc18085c28067 0x33444c42bd90a6 0xae41b340cd870e 0x12ce247848d0672) (w 0x173a278c37b098d 0x16c228ac5d504a6 0x2943a84517902a 0x22d41b6846388c6)))) (q (q (q (w 0xc7c029849b098e 0x18e432086130c92 0x18f431985f3046a 0x1dec3c4854909a2) (w 0xe5429f87990a7a 0xdb406e84628a37 0x25c26388b5089a 0x1a34348869d063e)) (q (w 0x94c34a86190bf2 0x15e43bd87890a36 0x1a72231c3950a7a 0x123a278c69109e2) (w 0x8a210bc477042e 0x4244a2451b90be 0x14de10489448a43 0x155634982530c7d))) (q (q (w 0x159e3ce82530f01 0x14263a0850f0a11 0x15a618088af0e81 0x15c631d82530d1d) (w 0x13f22c7c3e30921 0x6f408083e50f56 0xa0413d83c28b7f 0x17ae0d8825684f7)) (q (w 0x392254c3e30951 0x204256c4ad099a 0x46409085a6899b 0x128c1fd819c8c17) (w 0xe741df419d8942 0x14de058853687f7 0x8aa308c299077d 0x101c369461b8372))))) (q (q (q (q (w 0xe9c1d9461f8da2 0xa641cf857a8c4b 0x18a60a083fa8af7 0x1232315c7730bf1) (w 0x25143b246b388de 0x1ebc10487af0162 0x1b0609588c08413 0x1b5609582131171)) (q (w 0x115236fc24b0261 0x15aa22ac1c503a6 0xf0422a43118622 0x9ba2b5c901093e) (w 0x2c424246f98256 0xb0c152448584d6 0x4ac37ec0210587 0x1c4609584848e17))) (q (q (w 0x1c42385c70b0411 0x8243858711841a 0x1c5e23981308413 0x12ce23b84b30945) (w 0x1b5a38cc0eb0fd9 0x1a1238dc5db06be 0xd7c2d2471d86be 0xe5c38d83030b8e)) (q (w 0x82c45d45c7872a 0x7c40d882b48e57 0x92c1358109025a 0x169a397c00d040e) (w 0xc1e18385cb023a 0x3640ce80970d39 0x1fb448c851b0bf2 0x1a440d881cf0e32)))) (q (q (q (w 0x1d9434785d506aa 0x1c642fc419d8412 0x8242ea819d022a 0x21e20cec1cb0eca) (w 0x1cc63b2851b81d6 0x25122dfc5990b7d 0x17e41be84c7013a 0x17541aa86910e62)) (q (w 0x16fc34e868f0412 0x17e20cec765033a 0x17540ce81150a36 0x1d9412287650412) (w 0x174a0cec17f0e5e 0xe1c36c45bf8e3a 0xd54375471d8bfe 0x83c0ab472f8bde))) (q (q (w 0x1174055802a8e63 0xae118820f0936 0xc42399c3550bc9 0xc9c0d2828b051a) (w 0xe9c22b83c10ad6 0x127c22a81d30196 0x24920d2c599038a 0x3ac1164311841e)) (q (w 0x9ac09682b48ad7 0x127a2ccc20f056b 0xae406d83e90782 0x101c19b848d0cfe) (w 0xf5c340845d080a 0x1664118802b0f16 0xd541ca853f0f32 0x1a1c2e986750bee)))))) (q (q (q (q (q (w 0x83c006817f0412 0xc42015c7310052 0xaa06dc20f0a42 0x36c2e985f7022a) (w 0x340bf82090e62 0xe9c0c8867e8057 0x69422a80cb0d02 0x1a0c1188687038a)) (q (w 0x1e6415a82310ffa 0x1a1c1bd88670a7e 0x5fc10485d30cee 0x81c015800d0d0a) (w 0x32e290826a8057 0x16dc36989330d9d 0x32a06dc5db0dae 0x8f401580cb840e))) (q (q (w 0x924037402b8056 0x174c08a85f7034b 0x8f4065420f821e 0x824015820f0197) (w 0x1d94015c00d02fe 0xcf2107c17f033a 0xc4c26b80d90fda 0x37c2a34249870a)) (q (w 0x25c03d80a50272 0x92434e84f108c6 0x4541ca853d0f12 0x764011851b0bf2) (w 0x86c34586890c32 0xd54350869106f6 0x83c10485d50d1e 0x8e0bf819d0056)))) (q (q (q (w 0x1b92015c9370ced 0x1b8a09cc5e906aa 0xd5433a419d92a2 0xd54300420f8ba6) (w 0x52c47442498b96 0xadc01a42b5802a 0x8a01ac06d00e6 0x2c414a406d84ba)) (q (w 0xa5600684d480e7 0xf7a12dc00d04b5 0x125427342b78246 0x80610582008573) (w 0x132018c0870061 0x47400e404d826e 0x21e08e817a803b 0x21520bdc129088d))) (q (q (w 0xe9c2294311801a 0xa2e14585cc866f 0x174a19ec3cd1161 0x1c021e0c5af023a) (w 0x23e433a43df880e 0x19dc1bf85f687d3 0x22cc14c86f0888f 0xcf433c44538692)) (q (w 0x34340867d0b5e 0x19d41a98678867b 0x135600384ea88c7 0x1f7a273c23d0549) (w 0x139c037421d843a 0x1bc0d0882c80df 0x118e231868480df 0xcf60c6819f0679))))) (q (q (q (q (w 0xdf43a0877d109d 0x4742d840e181c2 0x19b408f85d2823b 0x1a6c129864689cf) (w 0x189c35b875e89d7 0x53e0a7887489e3 0x52290c37d098d 0x166611585478376)) (q (w 0x3bc07680eb0a19 0x3bc076850a8b9b 0x47608e85d48d9f 0x1a6434882550d19) (w 0x11ae18f846a84ab 0x2620f2c1e50b31 0x7242ce408f811e 0xab415880d28133))) (q (q (w 0xab648a868c81a7 0x1692045c08b0b29 0x80a090c121023e 0x1a4434c868d073e) (w 0x58c11742b18d3a 0x12de0ff84b68b2b 0x13c22ccc7e50751 0x449d44f1880e)) (q (w 0x167611c81908003 0xeca398c8f3018d 0x44c2fb47358836 0x44c30147398ba6) (w 0x46c2de47458bbe 0x1c0a08dc1210bc2 0xc0437a412187be 0x47434943df8d92)))) (q (q (q (w 0x187c24c411b8236 0xec02e84cc823b 0x14f43bd836d109e 0x13361638303072e) (w 0x1c222a2c76d0a89 0xb8c3d9461f8242 0x36c36542ed85da 0x1d1e120813081b7)) (q (w 0x1d2e12082130f6d 0x11e4458047017d 0x1d460d8891903e1 0x1f8a3adc2c70cc5) (w 0x1dae3758763842a 0xe423b6c32b0ebd 0x8434147738ef2 0x3bc2144775801a))) (q (q (w 0x1040bb81608853 0x1a6412a82b10ab6 0x14a4404831f001a 0x1a7444185250a62) (w 0x82020c68d0d22 0x82448b812902f6 0xd541be85d50bf2 0x1a2c3c785230d26)) (q (w 0xb1c14c800d0cda 0x8c02041618d1a 0x4941158021037a 0x17e406c84e3048e) (w 0xdf444287a30d42 0x1a541c7837706f6 0xa64006866d0d12 0xbf417c82c707de))))))) (q (q (q (q (q (q (w 0x82020c1610d26 0x245c09481a30726 0xd141aa85d50412 0x1041b685330f0e) (w 0x1a2c34983010d36 0xb1c14c800d0cda 0x586270804182c2 0x157c0af84250561)) (q (w 0xd4c28c822d0d3e 0x1e3c05e824701d6 0xdf418186a10bf2 0x34336869306f6) (w 0xdd414c83ef058e 0x5ec02085b082f7 0x1040b085228083 0x5860b287508083))) (q (q (w 0x18ca0bdc0230c66 0x95648680230646 0xc0c1cb42b18d26 0x1a34087869305fb) (w 0xc7c1b7877b0a7a 0x1a4406c868f0d3a 0x17541aa80968647 0xc8c2d881290d26)) (q (w 0x1a3c06c810f0d3a 0x95432843238d22 0xb1c2748699014e 0xd5442b80f90eb2) (w 0x186434a86910d26 0x364006866d021e 0x4a42ea438f802e 0x6c40fa438f871e)))) (q (q (q (w 0x109618f80408727 0x7cc0f881450a8d 0x104081869889c3 0x1a34006866d063e) (w 0xf5c0d1881e8083 0x1754349813306aa 0xdec34944e38bf2 0x151e08480208a47)) (q (w 0x157e006866d0166 0x151e00685470cd9 0x8be0b181b1045d 0x243434980230c66) (w 0x1e04006866d016a 0x151e2a3855f016a 0x113a2afc7970691 0x11321dac00d076a))) (q (q (w 0x1fcc23084ed03ba 0xb24006846d08ea 0x340bd866c83bb 0x51c1e4417b8d26) (w 0xab614882ad09db 0x18cc156888103c5 0x1a641d68023058e 0x151c483817b0d26)) (q (w 0x7720bdc4450d22 0x15e427d88b50526 0xe5429e85410f12 0xdf406e80a510c6) (w 0x24842fc8521012e 0x4a409286930baa 0x1a2430c8695021e 0x820eec691063e))))) (q (q (q (q (w 0x3433681dd02f6 0x1a64048882682f7 0xeac21280410012 0x151c006866d0d2e) (w 0x242020c4450d22 0xc0c3c741dd8292 0xf2414889070d26 0x1d7434c83ad058e)) (q (w 0x145c319804103ba 0x34336817b0b62 0x1a4418f84450a8e 0x8c3d7417b8d1a) (w 0x82011c6930c66 0x10419181dd11d6 0x3ac2fc84450a8e 0xdf4346800d0cda))) (q (q (w 0x3433680eb0bf2 0x78e01186930d22 0xae2020c0410d19 0x6ac3508569024a) (w 0xf2c1f188710d36 0x6241d6818d078a 0x4340ee810f0eba 0x8c0f1868d0082)) (q (w 0x151c006866d0d26 0x5ee0bd869f088a 0xfea156c3db1061 0x1a6429e81030e6e) (w 0x16c4181890b072e 0x3ac2fc837d071e 0x1a44006866d01b2 0x13e215cc009021e)))) (q (q (q (w 0x186c0dc845505ce 0x1a5c48a82b90647 0x840a081dd0122 0x343368547055a) (w 0x1fb42c1848e8573 0x5ec34e888f08de 0x16c21edc00d0cda 0x17e41be890b071e)) (q (w 0x2c1ed80d901d6 0x151c15680210d22 0x8c15c875d0d32 0x34336817b0d3a) (w 0x2f40d78202871f 0x11d43de87e50a9a 0x242c02e803b0a7a 0xc0c00684cd072e))) (q (q (w 0x148c1be862a835f 0x95c35043fb801a 0x16c4094812509c6 0x57c11883fb035e) (w 0x70445188c30312 0xe3c48683db00ee 0x43c15c875d0d32 0x1a2430c82ad0042)) (q (w 0x1a442a3800d0cda 0x1a4c0bd869d0046 0x24340a2816e8047 0x7c43f6891901de) (w 0x3433681bd1062 0x19b415c875c835f 0x1fb20e0c7af001a 0x19b40de81f104aa)))))) (q (q (q (q (q (w 0x1a4c2a381c1001a 0xae615c87ae84ab 0x1f94101839d10b5 0xe54431853d0626) (w 0xe3e34882c70d3a 0x57c1c783fb0c35 0x19b434882b90316 0x1a7c3498353001a)) (q (w 0x1a7401182550d32 0xf6e3d7810f02f6 0x36407580f90bf1 0xf6c087800d0cda) (w 0x1a6416381af0042 0x1a7c349835304aa 0x151c006866d0046 0x1a340bd869d0d22))) (q (q (w 0x34260866c8047 0x340d8866c82f7 0x20820bdc54702f6 0xb1c43141af88be) (w 0x1d7448386990d26 0x43c01183750292 0x1a34006866d0042 0x1ebc0208691063e)) (q (w 0x1d7402b425582f6 0x104006866d0122 0x5ec3d785470d3a 0x95634e825500af) (w 0x1ebc00684db0cd9 0x64c34d43db82f6 0xf1414883e30d26 0x15c34681490792)))) (q (q (q (w 0xb1c1b685350a3a 0x1a7c1ed8699075a 0x1a7418f804104aa 0x1a3401183750d22) (w 0xe3a020c17b0f5e 0xd4c15c818b02be 0x8c1ba869f0d26 0x1ebc3468021021e)) (q (w 0x19b4020844502f6 0x1e9c1c54057801a 0xd542ea89170246 0x62c0af838f069a) (w 0xdd402b86930572 0x1a34010810f0046 0x104222817b0f5e 0x1a4a011c00d0cda))) (q (q (w 0x10401186990382 0x82011c17b0d1a 0x151c1568041820e 0x15e011800d0cda) (w 0x19b402b82b10f5d 0x13e202bc023001a 0x6f441883e51206 0x19b401180ed0a8e)) (q (w 0x8c0208057001a 0x8a02bc00d0cda 0x1a3c02b869d03c6 0x15e18f83728047) (w 0x213a0bdc2e3059d 0x9ea0c9c56305c2 0x9ec01341c187c6 0x95607785ea83c7))))) (q (q (q (q (w 0xf0a156c31f0695 0x8da013c0270556 0x71422b423786fe 0x107c34742ab83a6) (w 0x45438c86008563 0x9ac10985dd0dba 0x84e1f5810f047a 0x90c2ec42b18562)) (q (w 0x824075810d015e 0x180436e811f0bba 0x84c1f5868f0562 0xe52109c10f0d52) (w 0x72c27742b186f6 0xb3e10a86b28573 0x186c44784c500d1 0xb8e1f58757047a))) (q (q (w 0x1fa21c5c23d0ead 0x16e4084846503ba 0x4ac09686dd0bba 0x101c3ab802112aa) (w 0xb8c37483eb0dd6 0x90438b42e38dc6 0x109c17183eb0eae 0xc9e046832685c7)) (q (w 0x1154115845b066a 0xb8c1d383358372 0xcd41f542e387d6 0x6e41c58228871f) (w 0xe3c27c83eb02ca 0xc341cb42e385c6 0xf6e10a86e8871f 0x1b9a1fdc3010731)))) (q (q (q (w 0x4a171c95505c6 0x11dc23e86e9074a 0x1804109813108ba 0x1b7409585dd024e) (w 0x2044287838e8027 0x1e8400986eb070e 0x109c10d8213031a 0xc3409386010dc6)) (q (w 0x4e36e812d0b72 0x14fc3cc882507b5 0x9a41098387071e 0x1d1c22e80868437) (w 0x86c375876b0dd2 0x1b8c213826903ee 0x4ac2ee81270c02 0x4c36e812d0b72))) (q (q (w 0x4e1f586590042 0xe1c2d08779071d 0x4c12086eb047e 0x4b430085b90dba) (w 0x84c1f58021024e 0x4e17186e30eae 0x102c043c1070ae5 0x4c11e81650452)) (q (w 0x4e3ab83eb12aa 0xf1210dc1c90261 0x94432c4229886a 0xb8e0b28800847f) (w 0x180436388890db5 0xe7c09386dd11b2 0x1b8c37382130dc2 0xf2c01384408427))))))))) (q (q (q (q (q (q (q (q (w 0x4b42dc86dd003a 0x7dc3a585dd04da 0x68412082690d8e 0x61c0af82130d52) (w 0x6843a5824104da 0x1b94171823f0d1e 0x1d5a013c3eb0026 0x1ba400986e5053a)) (q (w 0x6843ab4027804e 0x622109c0130dca 0x8ac082823f83ba 0x1d5c416823d083a) (w 0x4c37283eb0426 0x11ec0b2821c85c7 0x6840c3430d8342 0x4c37283eb061a))) (q (q (w 0x9e17180270eae 0xb8e10a823d04d1 0x9c37487570342 0x4e00986e507d6) (w 0xeb40b28213030d 0x4e4aa83eb0026 0x24643f6841b0a75 0xbcc489402788b2)) (q (w 0x11cc109c80d08ae 0xc9a0dcc2410372 0xe2c1f542f38666 0x84083861a861b) (w 0x4e18683eb0026 0x193a186c7ff11dd 0xc3a193c00d0042 0xc3a199c34f06a2)))) (q (q (q (w 0x22ca17dc2ff05f6 0xbfe1aa83990f2e 0xa5a1a7c23b095d 0x5140f242978362) (w 0x51436782970d7a 0x1b3c2ca438b8726 0xe2c05980b50a16 0xe940f5818a874b)) (q (w 0x58c3fb43a58716 0xe2e1c586bd074a 0x21021d2c42b1169 0x15aa1edc0eb0fda) (w 0x91c2ba440b848e 0x10960b488fc883f 0x2142215c89b072d 0xa6415644558602))) (q (q (w 0x11be1298022855b 0xc2628a85550612 0x11d615e88a90e05 0x32c10f84630679) (w 0x1edc0e4833d801a 0x38c22c82a9021e 0x1bd223ec24b0942 0x4240f8448f898e)) (q (w 0xdd415e842a898b 0x63408784c50132 0x81c154819f0f6e 0x11f4125840501c6) (w 0x38c006868081c7 0x32c12582070f6e 0xaa6006868481c7 0xaa2071c0cb01c6))))) (q (q (q (q (w 0x83424242a98196 0x72c464420d821e 0x834183819f0676 0x43c0d2820d821e) (w 0x56c1d74307854a 0x215c224807b014a 0x22cc0d7847f0476 0x1e2422f824f063e)) (q (w 0x150427d853d0af2 0x19f203dc37b072a 0x87c1ce81410c22 0x1a0c0da83e503de) (w 0x17dc2e9803900f6 0x1c4402586750ce6 0x14f439b815700ea 0xaa41838207072a))) (q (q (w 0x34343837b0ce2 0x1ee06582a501c6 0x3403d87110b7d 0x157c1ca407b8196) (w 0x93e006867881c7 0x3433b43078196 0x10740e4883900f6 0xc1c0bf80cb03e2)) (q (w 0xaa203dc109040e 0x74c23385a3067a 0x9bc135820d038a 0x81c03d81a500de) (w 0x93a037c30702fe 0x32c03782a500da 0x1ee12584b280df 0xd22065c19f04dd)))) (q (q (q (w 0x7161aa81a5814e 0x1b6438e88871021 0x634132848b040f 0x83636886d3021e) (w 0xa9612887630045 0xcac36482ef0831 0x134c2c080130e9a 0x14fc3c48799023a)) (q (w 0xe5c0cc81950a7a 0xa9436c871d040e 0x19cc36686d1041a 0x16dc087861d001a) (w 0x1b4c09585db024e 0xe0c365812d057a 0x944011847b03b2 0x344018672823b))) (q (q (w 0x8341328086841b 0xe0c1288023023a 0x21e006867303b2 0x41408ec1dd0eb9) (w 0x19cc082c23d0ae6 0x57c03c420d801a 0x3340c68195030e 0x1d1c36c8207080e)) (q (w 0x19cc36682510046 0x17fc30e86a3001a 0x117436989330732 0x1b5c2ed81fd0e92) (w 0x1c6c0ec8383021e 0x7f406d820d0da2 0x49c15e80870dae 0x176c365812d0b6e)))))) (q (q (q (q (q (w 0x8c0ec83830256 0xf2c186408784a2 0x904066c6d91202 0x219a06dc00d0ce6) (w 0x73c3bc84a306ea 0x81e1e584830b22 0xa2c3a4845d11c1 0x334103844105ee)) (q (w 0x1c6c0fe80db0f6e 0x17fc096810f0dae 0x4ac2ed86cb024e 0x8c0d081d90706) (w 0x684171808704a2 0x3433982510046 0x21c0d08803010e 0x944011800d0ce6))) (q (q (w 0x17ca043c2590c72 0x18c406c80eb012e 0x1b436540cd801a 0x21c31c865708de) (w 0x21e043865680db 0x23aa06dc41b0d01 0x1a940768015028a 0x1b4043800d0ce6)) (q (w 0x81c3f684e0840f 0x19cc352808700da 0x24426e4207801a 0x1b4103820d8012) (w 0x19ca103c00d0ce6 0x2cc3ed800d09ba 0x1b40438207016a 0x1f6c077816311ae)))) (q (q (q (w 0x19cc10380b50166 0x1b6006806d010e 0x5427e827f106d 0x72c44540878062) (w 0xe52103c1bd03e2 0x6c40f742a586a6 0xc1e02e806c8553 0x1b2043c047010d)) (q (w 0x74036433d9216 0x2e005814e803b 0x1b20a7c27b10dd 0x256c03643838aba) (w 0x1106434806c8857 0x1b2233c87f00d9 0xc0004325864a 0xe0b2821a8003))) (q (q (w 0x2088c1110e61 0x9041094001800a 0x84e22e880c800b 0x12a210dc423087d) (w 0xdec2ef44238382 0xe641cb83550e5e 0x11f6273867888f7 0x11fe2e981ff0d09)) (q (w 0x2142242c01b094d 0x7f422a44a983fe 0x17dc11c8686898b 0xbc416642338466) (w 0x1f400f82d30086 0xd1c1b6836f0ff6 0xc7c3c4877b0af2 0x1e4a00fc35306f6))))) (q (q (q (q (w 0xe741d5844f035a 0x1bc0094043888a 0x198405385e4859b 0x16ba178c85d068e) (w 0x1e5c42e44d3824a 0x5bc05f43fb87f6 0x117405540bf808e 0x5be18f854a8157)) (q (w 0xafc16384010e41 0x138e0e7889289bb 0x1392162c4950589 0x37c06e81730302) (w 0x213c1fa88110036 0x1dec3f284b9127e 0x1d0429e85430f7a 0x16cc2e18475080e))) (q (q (w 0x38416385bd070e 0x182070c5bd0b86 0x14f43de893f0036 0x23c41cb80df01ba) (w 0x166429e4061858e 0xd542dc4173858e 0x10fc2028173072a 0x4ac2d2806105ee)) (q (w 0x16b412c835b0342 0xe1c2d485b300de 0x18608780e10b7a 0xe541aa85370b49) (w 0x38600685af0b72 0xc7c22e83850b89 0x1e641b6849b0626 0x5ce29e853f0ef6)))) (q (q (q (w 0x5cc079860b01c1 0x4bc00685af0b72 0xb1c1bf85b10472 0x18401040e18b7a) (w 0x342d7406180de 0x5ce070806180c2 0x60616982db07e1 0x54e0ad81530775)) (q (w 0x56e40d82e9108d 0x1752045c3a70115 0xb4e2e585e10232 0xb6e33f839f0cf9) (w 0x1cd2174c9570cc5 0x22521ddc41b0f9e 0x1f426a43f1847a 0x234044820680fb))) (q (q (w 0x2260de883707ca 0x61c0b8800902a1 0x11c119408d8342 0x52440941518462) (w 0x2cc05a850c82e3 0x17640b184868837 0xaf41f182c4887f 0x1c0a15ec49508f6)) (q (w 0xf8c23a861f085a 0xaf42f088b70e0e 0x1bfa162c3cb092a 0x1b4178842d8e66) (w 0xaf4162865c85e3 0x12e43c3853d05e2 0xdb429a85330ef6 0x49c096812b0052))))))) (q (q (q (q (q (q (w 0xaf6087831f092a 0x17cc2e784b70c95 0x165c3fe864a858b 0xdb4323877b07c6) (w 0x8d4163837f0b6a 0xbc624a86450be6 0xaac1ce83130ac1 0x57c163861b066a)) (q (w 0x77426d818b0cc6 0x1e7c1bf81070212 0x24d433380210f5e 0xaae011825100da) (w 0x7dc23f80ab0d01 0x165c130859d0936 0x80c2b287e5097a 0x19fc2fb84470e72))) (q (q (w 0x6343e9815f02c6 0x2c427e818902a2 0xe74036800d016a 0x12540a383ad0e7e) (w 0x5460da87928157 0x2ae01183ad0156 0x2ac1d3875d0d05 0x2ae155800d028e)) (q (w 0x20c405a849f010d 0x12ec2b043358eca 0x3bc419815f03a6 0x11e03682c7008e) (w 0x11c3ce80ed0a89 0xe9c32283350296 0x17cc3b2864906fe 0x11bc140839d0156)))) (q (q (q (w 0x22432440478556 0x542055c46f0eca 0x13b40a382a1004a 0xcd60e1879282a3) (w 0x13b4150852f004a 0x11c05584b7828e 0x941c940478556 0x12dc3b283c90542)) (q (w 0xf9c49382c4804b 0x16d40a781e30c8e 0x18ec18f864505e2 0x125411a85f306fe) (w 0x1e7407687ec829f 0x79c0a782ab8852 0x1d9448b80250296 0x11bc02384b70046))) (q (q (w 0x1b0c022402580da 0xb160d88428808b 0xa82022c14b008a 0x34a1f3c3c90a5e) (w 0xf0c05883d5038e 0x114178814f03c6 0x18ec18f802507ce 0x12dc3b2802300da)) (q (w 0xaaa012c46f008e 0x1d94237814b03ce 0x6bc105864a808b 0x6b422785790b12) (w 0x245c2e7804503ea 0xeb41ce894503ee 0x943b2863b063e 0x116023846f088a))))) (q (q (q (q (w 0x1d9402282c50d85 0x111401283ad08de 0x82c3424045808e 0x10c2bc8589035e) (w 0x341f585d3063e 0x209c2c3891703ee 0x23a43ae8445075a 0xeb40228147104e)) (q (w 0x11c22280250502 0x4240ee818a804b 0x1e541d2404582ca 0x210c2da801305b2) (w 0x7741e483c50522 0x1e7c11c837f076e 0xb1c0238445075a 0x843d780450cc6))) (q (q (w 0x940118251126a 0x24d4010810900da 0x13343314025804a 0x1ed4097804506f6) (w 0x1854329810f024a 0x3449a80210f5e 0x3cc011825100da 0xeb425b4047804a)) (q (w 0x2d421f87f6829f 0x3ac3ae814f1062 0x16ba0d7c1470fae 0xbec02e86810f86) (w 0x12b4267829b05ea 0x147c170884f01ca 0x80c18a83210ac6 0xe43e9815f109a)))) (q (q (q (w 0xb1c0a8839d0f22 0x51c036867f029e 0x34337867b0c2e 0xe9c0a8403987d6) (w 0xa6c052834a81cb 0xdb41b782c9095a 0x1dc2bf834105c2 0xc7c2c384fd0086)) (q (w 0x39434184b710da 0x209c47489170ba6 0x185c33783eb0072 0x340a387d7035e) (w 0x12b201cc0f300da 0x215c05080a50592 0x10e18f84c710c6 0x10c32483a70155))) (q (q (w 0x15c42aa8309023e 0x18d4011806d001a 0x54623785cf0c26 0xc243bc811f0729) (w 0xe7410185630aaa 0x111441980ab02be 0x8242e7802300da 0x11bc322876501d6)) (q (w 0x1554184886283cf 0x18ec18f8555023e 0xb1c23785cf0046 0x19140f3864900da) (w 0x824079846f02a2 0xc2402140398072 0x18d4036800d0aaa 0x11bc31d85cf0c26)))))) (q (q (q (q (q (w 0x11c01c802482a3 0x15540d786788073 0x94023803906f6 0x24b40254025801a) (w 0xe63c28145016a 0x3433880e901ce 0xe63388038808f 0x1cfc2a781410871)) (q (w 0x2943418737092e 0x1d0c021853d0592 0xc0c10783970f7e 0x19e42d7837b099a) (w 0x174c086810f024a 0xe403b82b70166 0x3cc03683eb0532 0x11c006866f0c2e))) (q (q (w 0x1d9c00680250cfa 0x1cdc31440398046 0xafc41381670806 0xe543df867f0a7a) (w 0x16bc1078303099a 0x3cc08781250246 0xfac14c866f0c2e 0x11f410780e280ef)) (q (w 0x1dc086809d0162 0xfac14c867906f6 0x19f43b380470072 0x94011806d001a) (w 0x10e1aa80428073 0x15ca023c51b0071 0xdec26689430486 0x43c09287b5025e)))) (q (q (q (w 0x3401086150ca6 0x3cc011825100da 0xe6023803901d6 0x982023c35510c5) (w 0x14c1da8153032e 0x13443aa857d01c2 0x14d4299856f097a 0xe2c0af81770a72)) (q (w 0x16d42b0836d097e 0x44c11c837f04a2 0x1b4163839f0046 0x7d40a2833080ef) (w 0x141c18f807681c3 0x140c08180890a26 0x161c47280730a02 0x2d405980250a0a))) (q (q (w 0x3bc24381e480e7 0x4605a801102c6 0xe400880730835 0x15fc170836c8023) (w 0x144c235831f058e 0x6ec28287770a0e 0x40c2608073835a 0x1de03682070756)) (q (w 0x20c4081807301c1 0x1dc076833109fa 0xdfc008802500da 0x1cc0a2839280e7) (w 0x3bc11740738022 0x245c12483a480ef 0xb1c27080290c0a 0xeac30681030c12))))) (q (q (q (q (w 0xa642fe8077040e 0x1b430384950c02 0x1f601e807c81c7 0x15f4101834b089e) (w 0x14d429988090f0e 0xc7c163839f06e6 0x20c40b0860d0c12 0x3642e68017028a)) (q (w 0x17ec300829901c6 0x1dc03986070be2 0x944036800d0022 0x4601c80250046) (w 0x10ec03f40418082 0x1ec443181cd08ba 0x198442180130f6a 0x8c1288667004a))) (q (q (w 0x198c174806d058e 0xc8c33383ab0206 0x8c12880250082 0x1e7c1bf8021021e) (w 0x42410680390022 0xf92008c0110042 0x8042314041836a 0x1a0c0e683a50796)) (q (w 0xb1c1f582990082 0x343b3806d001e 0x127417b880a801f 0x1d542cb80bd077a) (w 0xa6429a877b0a3a 0x6fc22d404180da 0xdb4189831f0d06 0x5143c283eb0082)))) (q (q (q (w 0x3433e87910282 0xfbc27c806d058e 0x1d9c33e8109001e 0x44119800d088e) (w 0x13e40118039092a 0x19e2007c02507de 0x1062d087790e82 0x1b400786810322)) (q (w 0x44119800d088e 0x43c0118039092a 0x34020806c801f 0xf441024041821e) (w 0x23b405c8261079a 0x1b42d781330336 0x19ec30b802304a2 0xdb2039c10f001a))) (q (q (w 0xafc1e783d10eda 0x59c0c684010ad2 0x82c03a804b1282 0x4a42e984a90d0a) (w 0x12f43bd84b900e6 0xc042a4853d0a86 0x101420a86790e82 0x1b4020849d0936)) (q (w 0x185c3b380250cfa 0x8cc22386710cde 0x43c0118039092a 0x34008800f0cfe) (w 0xefc40286828083 0x1e2439b88b5068a 0x6cc14c83950a7a 0x5143c283eb041e)))))))) (q (q (q (q (q (w 0x4a433c81670282 0x19f4036856f0f86 0x164a039c10f001a 0x1b424683eb0796) (w 0x6d4341407f922e 0x50403f868508be 0x3433e83d503e6 0x1cdc058891708ba)) (q (w 0x4cc18183970a7a 0x117403985af0cf2 0x8c3b3802500da 0x19fc0878039088e) (w 0x440208681001e 0xbf42d7400f801a 0x10608781290cf2 0xfac33c83550f15))) (q (q (w 0x16843bc80410ba6 0x1b4087800f0936 0x8cc00684470bee 0x8c01c84950022) (w 0x8c1948766801f 0x220c341885d0626 0x1ce41ca853d0f12 0x19f41f58039088e)) (q (w 0x34107806d004a 0x10da020c0230022 0x1a040c6844308da 0x115413083cb07a6) (w 0x104342847f061a 0x21741a4832b014a 0x13443de878900a6 0x152429e8405097a)))) (q (q (q (w 0x83c1ca878b0a56 0x111c2fb867b0c2e 0x12541f582990466 0x1ce403680250cfa) (w 0x442e980390046 0x2ec1a54041801a 0x14cc268878701fa 0xc7c39e836f0a72)) (q (w 0x44020867880e7 0x6d41ea4041801a 0xd3447b407f8ece 0x1a0c05883eb0e7a) (w 0x2c403f8881001a 0x3c1f582990082 0x4433e8767088e 0x8c036800d0072))) (q (q (w 0x46104800f804a 0x81c27c81690fed 0x1ebc32480ab1066 0xe63b2846f0c6e) (w 0xe54020c7971105 0xe42b885550612 0xdfc012864300da 0x8c00885cf0226)) (q (w 0x1fe007846f0be6 0x50431d85530c21 0x844418839d046e 0x190c03686490156) (w 0x8c11a85f3004a 0x1fc07786c301b2 0x3c3d784950eca 0xa6403940a588de))))) (q (q (q (q (w 0x364052863b00da 0x442e7811300fe 0x12542f9823506fe 0x9423786430046) (w 0xdec2aa4011801e 0x47c0a84073801e 0xe42e780730aaa 0x4407980eb0412)) (q (w 0x11bc012800f0eca 0x17c1ad400f8046 0x1bc37e806d025a 0x10342794011801e) (w 0x7f441d87ef009e 0x13e166800e804b 0x101420686250c89 0x11c4168805509e6))) (q (q (w 0x190c3ac88f101be 0xbbc14c82930c92 0x13c18381c50e9a 0x190430985cf0be6) (w 0x150c3c480110c5e 0xd6c18183970a7a 0x49c096894d0052 0x125438586fd021e)) (q (w 0x46007806f00da 0x149c1898835066d 0xe9c08a8355014e 0x59c035810c809f) (w 0xdbc15f80d90806 0xe9c228831306da 0x2bc07d810c80bf 0x22c02480f080e7)))) (q (q (q (w 0x1a4231407f874e 0x43404e858d068e 0x14cc189878700fe 0x1cc150805f08a2) (w 0xe9c00685d30256 0x116022802080bf 0x114327804f00bd 0x44007806f001a)) (q (w 0x149a027c0f306f6 0x17e08a8355014e 0x1ff40cf83630d09 0x45c07a87990b5e) (w 0x22cc290859b0a4a 0x17c2e9812b0022 0xdec037864f063e 0x32a034c00f001a))) (q (q (w 0x220404b407f8256 0x27403f85af022e 0x4ac48b801100d2 0x193c18f805f0ba6) (w 0x3c006837b00de 0xd343e6846280d3 0x174c48b812b00d2 0x193c341831f00be)) (w 0xdec007806f001a 0xd3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,76473413374560222181712043),(2,9335151513209727836338),(3,14794586003383372562438),(5,8486344547653704138899),(6,59),(7,12885925979),(8,11677966427),(9,1491030),(14,4464580493529030270993),(15,562167241795280801243010030236815235538978),(16,12550848672),(17,1572928),(18,787449534063832772785546664340563406352126424134919816704153983143923462705332230),(19,1139543209426755758),(20,16912711773),(21,102265051127866),(24,103366643605651),(25,128102769434758),(26,6493974573458757091462),(27,12886392922),(28,1035933479089684594),(31,8296332496021207130562548075782162),(32,106691946796048773169209423),(33,1282424893761844020988037986252326666292658201),(34,1058472918575923375),(35,240188176272914189469111025689),(36,129207784136843),(37,7158165463547801387146),(38,30225396254376791973888010),(39,601709892007555938404644085789),(41,703177750965524787600633831443),(43,12765664862997775466522),(47,29319845718422571293319193),(48,477888381105830866381948821520),(50,122406654118801118360379398),(51,106115221553213),(52,73146874838483770865803293),(53,116009685147786),(54,78),(55,1581239),(56,1135033558256771143),(57,837757502091370631),(58,12349530259),(59,102816619552907),(60,32245729223885093587722448002847699104519587905561),(61,1139547607875911832),(62,163425616602532675593126993926),(66,37783101309053563100954672),(67,8965964399369407094918),(68,133605830910135),(70,72846414743941933497237679),(71,116010826260627),(72,842269348794122374),(75,284755528844466903997535723546),(76,16980345011),(95,8966171565502290649262),(102,3529523067207765513798879319277600),(105,7416487435122425118868),(106,127005338452103),(109,9335119983613819355194),(112,58035339248042367847194774),(114,1094503917570941103),(124,29319808829433623911571482),(127,138551351492732),(128,1094477526137757831),(129,1058470169796796554),(130,8671010152272834715809),(136,25577393810344079191474197003519500690074068238353),(141,105563317993505),(142,1058472918575866006),(144,1080992561818869856),(151,105565331259408),(152,1139544862251368636),(156,1080947480969617497),(159,1819509227992186914),(161,10846928735012546469894),(166,842274297670328455),(167,1089999768187756719),(168,475421568967067424878856765468),(170,487301465229079083184048208329127470645254),(171,12953518237),(173,1121528813870227632),(176,1058448729051619478),(181,963152110539021030930667094022),(183,36574286205931623916429337),(184,9150666051479267565703),(185,43525941674080270886871056),(188,57128644878783260614418486),(189,14832722058),(192,1630361895557537869),(193,783679666912608273),(199,1080959577744744497),(201,13392818133256905547802),(206,128653061865561),(210,12617969311017995788313),(212,309519165923766788373264859153),(220,139104529948859),(224,136905372786883),(230,284758551638698843234070356047),(238,1040434330005201046),(240,76473561182700542774075563),(241,127558852821192),(246,828762948696924295),(252,1116999922856960055),(257,13355924648408021327914),(260,1425561),(263,837753100084912186),(265,1139531664957333621),(267,139104932790425),(268,12550791307),(269,9298244509316631068848),(270,9298276038364058402992),(271,1040432681274720431),(276,8892398123648451748006),(287,1040434330072375446),(295,1523808),(298,139100771770507),(299,139100771729562),(301,213859307012142),(305,1135039063265132714),(317,15571148995),(322,100066296791064),(325,14295900304),(330,219906620964910),(331,103916399681686),(334,139104932995265),(335,127008760971415),(336,127008760971398),(338,12987052816778924843040),(340,102816686727334),(342,103367400792108542871592982),(343,139104530219191),(344,12987070831177367224352),(345,132505715417264),(346,8523269561548874596490),(348,16712007869),(350,318543013118331349819465669655938508447818),(353,12483739822),(359,136905507012801),(361,864776900562919448),(362,1504253408134668358),(365,8634112156672665083962),(366,1914160141344309296),(367,126941195970631135958482956),(369,136902151200944),(370,1139516821147631786),(371,1058448728716075162),(372,8634112154473641828406),(373,6493974575657780330632),(374,1058467422225785007),(375,2332717292596215012942302222221337),(377,14832787611),(382,12986944727638216015889),(383,284755528844462396549617623062),(388,105564794454105),(389,106115489988753),(390,309521583664748076135027572765),(391,15052993570294320398402),(392,70727916529743920173424672),(395,1540364119910842390),(398,139104530219195),(402,284758551601751306392154980378),(403,12215124022),(404,136905506832567),(407,127243722573444371188432916),(409,123314123386405015691821122),(410,1040433231030509718),(413,869298093920878737),(414,3948040130967424417809),(416,3514711),(423,117270416639030957860732957),(428,819750794995089425),(430,309521584070549424160954171448),(432,1121515617918664857),(436,16644776088),(437,299613227610234533880162254882),(448,12987070831177098764368),(449,34156139382768386577874961),(450,1099011913835569335),(453,1080966727188471920),(454,34156139337730741036646417),(455,12987016787981905428497),(461,9335133471323024908448),(464,194620672491619),(465,194621209395299),(466,34760011924706101771714630),(468,13356235439114648641610),(469,16242229475),(470,16242262243),(471,3652653506969536118790),(473,129758144512204),(477,1139543212648317149),(480,6862873421734660751393),(490,12282380441),(491,37782916796574629366046745),(493,139101174456477),(495,131947905630289),(496,13282196226605859799080),(500,1116994972370542650),(501,1523798),(504,133603616317610),(508,106691504051671356668428343),(509,279805582297415733729571758112),(510,129204361453607),(511,16711688349),(517,139100771664029),(524,1675405039932162132),(526,132504104624303),(527,139100771729565),(529,9298280541963484070064),(530,129205234262155),(532,129205167079563),(533,31133418919791602235080726),(534,1035911484024758359),(535,136902151209120),(544,36574175471422336863240214),(547,837755300987248698),(553,103371643597287042329468950),(556,16980476089),(561,136351924822074),(562,36574175493945280184918033),(563,34155954870290006558375958),(564,307044495029306091031447011394),(565,111829881547431942942285874),(566,2028466290842674116885172300431366),(567,1572911),(568,2028466291749516060052333485178886),(570,16107307089),(573,106394769969700992501547040),(574,864793393237540897),(575,9150422813657874776121),(578,14351886681205740027914),(580,8855306453475109773486),(581,1139547611030438076),(583,4868063064938938571150033720442902),(587,15089733908562725388294),(591,12685074598),(595,14351864145614343323654),(597,14499438098204019736582),(599,1747451633954258978),(600,1769969632091111458),(601,1139547607540367512),(602,1842027226129039394),(604,3481969),(606,3547457),(609,1099011913969713298),(610,299615645461932311582196629529),(611,284755528881373903497283764246),(613,3547417),(614,145656971797817566969107077688709546737681),(616,3547421),(617,837758051913515024),(618,163425616602532670644250820614),(619,29319808829438021958082586),(620,14499591248083033849922),(621,129205167055002),(622,73148719715562470901407819),(624,58639802162356030840946826),(625,16980345017),(626,163425616307353245215308726278),(628,3579060206902842753046),(629,131954281660528),(632,70726772642440921022529576),(633,128452353245149422426865676),(634,126034501605920164077453324),(635,3187043),(636,15705358563),(637,3449209),(638,124804368777350),(639,2028448957264014187361744988487686),(640,80273610948643),(642,1035908187906162790),(643,1089951383434608754),(644,34156139369260889183739936),(648,1116972981198831736),(649,1053922586415644778),(650,105564794454040),(653,12550856861),(654,3481935),(656,284755528844466903997535723542),(659,29319845722928921511723030),(661,37782916796574629366071325),(664,3416411),(680,127005405601927),(682,12886327392),(685,284758853980834210783664201807),(688,32342381650910976496189482),(691,864786795765776518),(692,34155991763780352463994912),(695,132502896590993),(696,12886327382),(697,1058449279075868826),(700,3383667),(701,284758551601733291994249576486),(702,3449203),(705,14564352146),(707,124806851911818),(709,134156727894201),(711,1121528813870317752),(714,842270998598467723),(735,9150422813660022513722),(739,106394622395774242019573792),(753,126456723587174),(781,133603280773274),(856,34156139369251542462447686),(864,12953551001),(865,824254399454986286),(874,16980123801),(879,1139544862251368641),(892,106115221553305),(894,12215238816),(901,12215238809),(917,139104932790455),(923,3383655),(925,1544788004676763728),(927,133602945056915),(928,12987016787981905813536),(929,29319845722928921377816598),(930,702645110793838625),(932,36574286124865180886564896),(934,12618009843415447429145),(935,36573843430029008950460454),(937,247613398103517356856353030178),(938,3481959),(940,2028466291749516073564784185065478),(941,8633895931661332865078),(942,129205167055014),(943,309519165997517732023195992098),(944,1080949679992873053),(948,12483674177),(951,109962371203209),(952,13577366650333239771216),(953,1932097572630626384),(954,133053122084978),(955,80273610948694),(956,3514721),(957,3383643),(962,837749804301860922),(963,3449175),(964,3383639),(966,819735405792378934),(967,26599578134329822517215302),(969,1040432131183337622),(970,136351656386614),(971,2892119),(972,3416445),(974,783706608773414958),(978,139104396075228),(980,1139516821147631770),(982,102814740168794),(983,12886393006),(986,12886392928),(987,1085473625686343855),(989,127005875372207),(990,3383631),(991,29319698112943136233275424),(992,2842967),(993,132502896558225),(995,2941271),(1001,127005875364010),(1002,1089997560506671187),(1003,15503745190),(1005,80273610948686),(1006,102816149790859),(1008,102816686727315),(1009,1139516821147680944),(1010,3383659),(1013,1544801199621603384),(1014,12550873242),(1015,3122240455364105195389349438561857214248787978),(1016,247607956756593337525648572422),(1019,106664910053514),(1021,13651153631026661179442),(1024,1139543212648317098),(1025,129205167063215),(1027,139100838338653),(1028,3481963),(1030,1139544860908855483),(1032,13577366650333239574576),(1033,1117024664487215270),(1036,139104932921527),(1041,16617195862012035674647215643683856390),(1043,129204361674891),(1044,8486326530506415587462),(1045,684627416971264024),(1046,12953452704),(1048,1094477526070509718),(1051,1094498968359362743),(1056,139101174431901),(1059,1121528813870252208),(1060,29319698144468883111936022),(1061,102816351076506),(1063,12765628834750780792858),(1067,29319845736440270149648410),(1068,12550750362),(1070,12618036865563303231567),(1073,29319845736440270149992480),(1075,12987052816778924392473),(1077,12282282134),(1078,15503646855),(1080,139104932823227),(1083,103366643867802),(1089,103367400792108542938767439),(1094,111225787599529900205940815),(1100,12987016787981905403921),(1103,106115489988765),(1106,34156139369260888915304480),(1109,3039575),(1110,693273019548548698589418889223),(1112,34155991763778151360233489),(1113,12618090910408166268950),(1114,12618090910408166268998),(1115,37783396492986990186651673),(1116,139101174431904),(1117,139104932790456),(1118,139104932954300),(1119,1058470170803527855),(1123,299615645461891774238419107865),(1124,106115221553297),(1125,103366643761299),(1127,139104060145757),(1132,10201538649),(1134,1040432681274695830),(1135,72844311567401956903420048),(1136,1139544860371943580),(1137,32342566145363964701524006),(1138,100615448510550),(1139,100065759912075),(1140,873799495061913738),(1142,13577312602188029493265),(1144,29319808793404826892607514),(1146,12483739738),(1151,16309305529),(1152,1135039612953886896),(1161,14832787602),(1163,1515673),(1164,12550873258),(1169,12550873249),(1171,16644243545),(1172,12215238746),(1178,12886425782),(1183,12322906976431257542726),(1185,128655746842730),(1186,102816686727318),(1190,12215238752),(1191,138548934877277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8203fc06f0089 0x1bc0278069020a 0x1f52027c011001e 0x4ac2f2805f07e2) (w 0x198433e802102ca 0x3c037800d009e 0x1bc009837b0022 0x114303404f801e)) (q (w 0x1160378021024e 0x76c45988ab0ff5 0x1dca034c31f03be 0xd742c48591003e) (w 0x118c22f80690902 0x185c009837b0d0a 0x34007806f0c9e 0x3c006868307fe))) (q (q (w 0xe9c47f8156803f 0x1142fb867d003e 0x441f7800f001a 0xe04236401f809e) (w 0x1ef4298853d06da 0xe02022c37b0a32 0xb0423683330082 0x1b414c804505ea)) (q (w 0x1cec4414041863e 0x16c24b804106a2 0xdec036830300ba 0x116096882c8083) (w 0x1d0a027c5af033e 0x342e9820f014e 0x1ef401f854e80d3 0xfe43a1853d0746)))) (q (q (q (w 0xfe03682990722 0x1cc06b80330925 0x9ac1ff81d103a6 0xce095834d08c6) (w 0x1d0c0548041007d 0xc0c03489170066 0x185c1bd83ef00c6 0x34327866f0cf6)) (q (w 0x1b400f80130532 0x34027800f00de 0xeaa019c011001e 0x200c0d0826307e2) (w 0xedc019803f82ca 0x440078495003e 0x10944658014803f 0x1d7401f82650292))) (q (q (w 0x840b286af1006 0x3c008867900de 0x7e24a801f001a 0x9a2019c215001d) (w 0x1de444c403f8572 0x67c40881730aee 0x1b4180803f031a 0xffc2fb801f0cfe)) (q (w 0x3400780110066 0xffc223800d0cf2 0x240201fc00f001a 0xfc34080418342) (w 0x7c008800d092a 0xf8c046403f801e 0x142433c404f80de 0x6a42d74063821e))))) (q (q (q (q (w 0x9ac0c6819f0462 0xffc223806304de 0xf2c0278681080e 0x3c0368033007e) (w 0x3400f867f0022 0x17dc2df852a8067 0x49c09582310cf2 0x341378269021e)) (q (w 0x101c019800f007f 0x13e006801f0cfe 0x17dc22388990cf1 0x20442bb877902ae) (w 0x6340cf85af060a 0x19fc008800f009e 0x13e036800d003e 0x10f40fe83cb0039))) (q (q (w 0x16bc20286790ba6 0x9bc464803f0256 0x4402786810342 0x1a14007806f0c9e) (w 0xbf201fc00d0066 0x19e422385af0ef2 0x43c093812d0b22 0x24041e5882d0906)) (q (w 0x13e0fb84950342 0x66403c803b0099 0x226419e852b032a 0x111c12785af071a) (w 0x227c185810f0bee 0x19ec30b817f105a 0x72c45b867f080e 0x1b402786810882)))) (q (q (q (w 0x174c05383e903ee 0x3434280130c9e 0x1bc48b8011003e 0xee01f8033001e) (w 0x67c2d784650cf1 0x1a04203803b031a 0x245c1f485d3009e 0x19fc0198685007e)) (q (w 0x44007806d001a 0x2041b84033803e 0x16c3bd84e506da 0xe0c0ba856d00ba) (w 0x1ab416380851022 0x3438081210b7a 0xa400f801102fe 0x4b42138475024e))) (q (q (w 0x1bc019802100da 0x13fa01dc00f092a 0x32402d809f012a 0x401783dd018e) (w 0x27c032403f8762 0x40368111009f 0x16e20a813f0826 0x16c04a804f0189)) (q (w 0xec4000803f027e 0x18242e0812b0bce 0x7c33186270d6e 0x15a42a484cb0826) (w 0x12e44088431082a 0xa401d83970a86 0x11d40c6810f024e 0x84036812d084e)))))) (q (q (q (q (q (w 0x3c24a806f0066 0xc641e784f0809f 0x1174225844d0742 0x13dc1678721091a) (w 0x7ec0fe84af0e46 0xf2c1d8826703b6 0x105429e85790ad2 0x179c31386630862)) (q (w 0x150c25c88110256 0x49c014803b072e 0x109c23a818d021e 0xcc010806d025a) (w 0x3c00f849500de 0xd7c248872280b7 0x179c02d804f069a 0xf2c2a184b91022))) (q (q (w 0x99c01d8569072e 0x4ac087801f031a 0x109c23a81270052 0xcc010806d025a) (w 0x13e007849500de 0x127401e81590099 0x12e43cc83f50862 0x14f42a1853f0fca)) (q (w 0xa4008817f001a 0x4b42138475024e 0x125403780330042 0x1b416383b1001e) (w 0x20241d4404d880e 0x101c163804f0022 0xb4060405b80da 0x3dc1a784a70146)))) (q (q (q (w 0xdb424e808101be 0x132429a859f109e 0x1ab401d819900b6 0x16f4302865d0c46) (w 0xb1c203804d0e82 0x7c03683b1033a 0xa4095812d021e 0x1bc0198021024e)) (q (w 0x1392016c00f092a 0xfd400d803d0102 0x1f940ca884f06da 0x9cc2de803b0ef6) (w 0x1dc435885090ada 0x5fc00682c7080e 0x49c014810f0022 0x1b4096842708ea))) (q (q (w 0x125403780330042 0x7c0ce8063801e 0x1bc01980210256 0x19c24e4065801e) (w 0x7dc203805b0b3e 0x7c032802d033a 0x8409380290256 0x3c24a806f0066)) (q (w 0x134031402d809e 0x7c2f085e7072e 0x49c014812b021e 0x84096842708ea) (w 0x3c24a806f0066 0x129c05188ac80cb 0x37c07b834f00cf 0xdb424e81590102))))) (q (q (q (q (w 0x188c356803b109e 0x167c2de86050cba 0x16c3a084c90a6a 0x1b41638407009a) (w 0x49c014812d021e 0x125403780330042 0xec4032802d001e 0x20406f84848077)) (q (w 0x1b447887bf10c6 0x106402e816a809b 0xec4195830f07b2 0x3dc033405b8b0a) (w 0xb2402d84d701ba 0x12bc25a804d0582 0xe3424c823b02b2 0x109c23a810f0a56))) (q (q (w 0xec4032802d00da 0x132c35b86270cc6 0x226429f87990a92 0x1c0409685c10c12) (w 0x49c014801f0076 0x125403780330042 0xec43f8404d801e 0xc6c153875e80b7)) (q (w 0x24c04f836f0186 0x194016810f01ba 0x132c35b86270cc6 0x226429e877b0a92) (w 0x1c0409685c10c12 0x49c014801f0076 0x125403780330042 0x23c2033c04d001e)))) (q (q (q (w 0x1a603682c901be 0x1adc313806700b5 0x1704026805d082a 0xec304870100d2) (w 0x109c23a801f024e 0x84087806d025a 0x16e007806f0066 0x104c02d81fb007d)) (q (w 0x22642a484cb009a 0x1adc30487010b82 0x7c01d86630c4e 0x4b40938029021e) (w 0x1bc019802100da 0x194016800f092a 0x1fbc04f87f08077 0x17425340018002))) (q (q (w 0x12bc134823100a6 0x132c268800103ee 0x152420a84130332 0x226445280690ad2) (w 0x1c3430487010b82 0x18c33186270d6e 0x13c032802d0076 0x7c036842708ea)) (q (w 0x49c014812d021e 0x125403780330042 0x8f43db4001801e 0x29c009402d83ee) (w 0x1c7c01687ef0077 0x84096870d0b82 0x103c1d7403f80de 0x61c0af83f50406))))))) (q (q (q (q (q (q (w 0xb1c008800f0342 0x103c257404d80da 0x134387834f07ae 0x213c00d80dd094e) (w 0x1b4034803f127e 0x49c014801f0022 0x15242658001092a 0x14f43f2877b0f7a)) (q (w 0xcc010810f0562 0x170201fc00f00de 0x4b400f806d00c2 0x3c03780330042) (w 0x6c029804c809f 0x1994331834f127e 0x1f9401f825b0cbe 0x152429e84d10f7a))) (q (q (w 0x440bf825d0562 0x12540938029003e 0x13c18180690002 0xcc010810f00da) (w 0x4a01fc00f00de 0x1fc2026c06f06aa 0x13cc06e801b082e 0xb0402a88f10f7e)) (q (w 0x150c034803f0506 0xc0c026810f072e 0x49c014806d009e 0x3c019806f0042) (w 0x80c313403f892a 0x1ada029c1370276 0xfc02dc273127e 0x14f43de87e500a6)))) (q (q (q (w 0x1b40278303072e 0x49c014810f003e 0x125403780330042 0x1334304403f801e) (w 0x1862f885fb0b4e 0xa5401d81fb018d 0x213c00d80dd000e 0x1e09e806d127e)) (q (w 0x68400e82e30e45 0x974003871f005a 0x184034802f02fe 0x1524265800d025a) (w 0xe5c29e877b0f7a 0x49c014806d0606 0x16c0378021021e 0xe5c026853d0f7a))) (q (q (w 0x184027803f0606 0x7c008806d001a 0x49c014812d021e 0x125403780330042) (w 0xaf200dc001001e 0x49c014801f039a 0x125403780330042 0x7603682c7001e)) (q (w 0x10740e780ed0985 0xb611e87b70c36 0xb4146828b0435 0x6840378021025a) (w 0x1c1400e8900805b 0x68400f8701005a 0x1254019801b0e06 0x4c00780110002))))) (q (q (q (q (w 0xc3200dc00f00de 0x1edc2f681f711b2 0x172c0d0823d05c6 0x4400d85e10bd2) (w 0x840958127021e 0x4007806f0066 0x7624a89008037 0x941f0802f000d)) (q (w 0xa8c255803b0ab2 0x24fc026805d01ba 0x19942f482c7067a 0x5fc12e86bb0e3e) (w 0xec4000812b0022 0x132c2a180690036 0x14c3bd87bd0a92 0xc0c1cb853d0fca))) (q (q (w 0x340968061009e 0x43c24a81270052 0x3c03780330042 0x72003c06d003e) (w 0x7c00880070342 0x1e00d83cb001e 0xf2c00380410e05 0x4400f80010036)) (q (w 0x98a003c495001e 0x59406a400f82ca 0x94443b86668023 0x437b401b8d3a) (w 0x1a0c12b80018e5a 0x6c341401d801a 0x964324401b801a 0x6c03786670006)))) (q (q (q (w 0x3434184270442 0x34341884b003a 0x150a000c001003a 0xe3c26e818d05ba) (w 0x1bdc1be88f104d2 0x1c1423a860d0b8a 0x24640878127025a 0x109c036806f0eea)) (q (w 0x1a0c111822701b2 0x199a001c001001a 0xc34e82510362 0x382001c00d0d06) (w 0x19243338507016a 0x11bc12880ef01da 0x400686830d3a 0x594172401b8006))) (q (q (w 0xcf400387210e5a 0x1c1430685c50dee 0x964093812d0c92 0x6c03786670eea) (w 0x1a0c00080d90006 0xcf43904001801a 0x1c1406c86f71006 0x49c306800d0d06)) (q (w 0x6843ba812d0b8a 0x1bc33382590c92 0x1bda001c0010e4e 0x1ea400dc72d000e) (w 0xe00686830006 0x3434182570035 0x761ba81928037 0xb1c251840507ea)))))) (q (q (q (q (q (w 0x57c11281cf08b2 0x1cb40b0818b0e42 0x1c3fb814503da 0x3bc07686f70a0e) (w 0x1924333801b01b2 0xc34e846f04a2 0x34341806d0d7e 0x340d886828007)) (q (w 0x1074001401b8006 0x6c33382510d3a 0x199a000c0010e4e 0x192412c846f00de) (w 0x1f0c46f40018002 0xd5c0d240038312 0xeb40c283c48037 0x237200fc573045a))) (q (q (w 0x68437c40258162 0xbe0d18044805b 0xfe12180eb0ae5 0x177a020c06f0045) (w 0x11f2022c5ef000e 0x90c018404d801a 0x13e08782848063 0xb4c027851b0099)) (q (w 0xde417c8390809b 0x89c2398004809f 0x90413481870fda 0xfc423981e0800b) (w 0x1612080050342 0x14e140827d117d 0x15cc024817b117d 0x15ca024c80d0482)))) (q (q (q (w 0x5202dc24101de 0xeac02d80118022 0x59446580530092 0x68400282410262) (w 0x8ac083839a800b 0x140d082410392 0x9a4491826c800b 0x26a002c241000a)) (q (w 0x75a024c33f0106 0xf6c1158049042a 0x12243f140498482 0xa7412080490386) (w 0xbba024c00508ee 0x16e33286f50ec2 0x82024c04910e1 0x29c332405d80de))) (q (q (w 0xdd410940618bd2 0xa64181884880c7 0x19e037865680cb 0x11b404a8461065d) (w 0xa6c14980a10686 0x14037835880e7 0x19e03785ad00ce 0x19e033812d00b9)) (q (w 0x180c0b78063098d 0x148449440638c1e 0x18e1ed806f00c6 0x18c2e585210bbd) (w 0x14009894d07b6 0x249c087806700de 0x18e0dc80010092 0x18c05382590b9d))))) (q (q (q (q (w 0x19c03780050026 0x17840538316800b 0x1843b0848e80c7 0x1402e40618e06) (w 0x1ad202ec2410d82 0x11cc36f406784f6 0x1c2417786fa80f3 0xce01986868103)) (q (w 0x2041c00d11ea 0x11cc0004085836a 0x23622b80008117 0xeb204dc3a70001) (w 0x6f4000409f888a 0x29622283aa8147 0x2054c8370001 0xca400040ab9062))) (q (q (w 0x2ee0808000815f 0x205ec3850001 0xabc00040c1863a 0x3262c580008187) (w 0x2065c61b0001 0x2fc0004087810e 0x3560728000817f 0x206bc445029d)) (q (w 0x1cfc00040898112 0x7e222801e81bb 0x2031c44500c5 0x82c0f9400180f2) (w 0x68421140798166 0x1c37640df853a 0x1c07f40e38e12 0x94401140e5806e)))) (q (q (q (w 0x3a60bb836a81cf 0x3c632d80070cd5 0x3d637980070e49 0x3de0b2800d0c9d) (w 0x10d42b0801f05d1 0x72404c84a106ea 0x914083822b0312 0x1b4193864f058e)) (q (w 0x57c07b8663001a 0x238a00fc013063e 0x77417486610532 0x198c163801f0282) (w 0x193c0b280130212 0x57c006806d064e 0x1934003863c803f 0x34019867681ef))) (q (q (w 0xa943cb88b48067 0x220a07dc37d06a6 0x1124036857f0682 0x3f618f867d05b6) (w 0xdb207fc3010f7d 0xe2418f82ed0eb6 0x34327806d0cb6 0x4c02e87af06ea)) (q (w 0x19741ca853d0ef6 0x43c1a683750672 0x21c4006864f064e 0x406078800d0c9e) (w 0xb1c330811d1285 0x3ec1be88630532 0x196c18f81090cba 0x193c1a680f100ba)))))))) (q (q (q (q (q (q (q (w 0xc9c087806d001a 0xda2082c0130cd2 0x17d408081050e16 0x41608783268203) (w 0x19e2007c09b001d 0x19f2088c375072e 0x19e208ac00d00ba 0x1bf419d81178782)) (q (w 0x486037810f001a 0x404193812306d1 0x7c21088ce8253 0x3ac20580430ae6) (w 0x12400985d10f5e 0x193c123812906c2 0x1854006806d01e2 0x3cc32a81050ca6))) (q (q (w 0x10e32d865d0202 0x404193812306cd 0x10e021828d0512 0x482024c3cb0ee1) (w 0x20c420824d122e 0x48e08780e70042 0x6342b4813900c1 0x84171810f0256)) (q (w 0xf2c014806d0106 0x8f411581c9091a 0x1bc00980e30066 0x18610a8107024e) (w 0x163c07b82590201 0x49c037806101be 0x4ac10a807b042a 0x174c18f805e80c3)))) (q (q (q (w 0x17dc33c802b0c9e 0x4c02e800d11ea 0x1ee095812700de 0x204a041c06f0105) (w 0x4740ee809f0006 0x49c04180038212 0x186030807b0256 0x37e07b825901e1)) (q (w 0x186037807b00c2 0x18403780210065 0x4841ba85c680f7 0x20b412584e3033e) (w 0x3433c806f0dfa 0x1d343c4853d0172 0x23d418f8061064e 0x3433c806f0026))) (q (q (w 0x174c10a807b00ba 0x17400688b9122e 0x174a030c06100f6 0x19a03dc00d122e) (w 0xa2033c28707da 0x1f4a014c37509c6 0x82080c793044e 0xa442b89270416)) (q (w 0x1fb406c810701d6 0x17842ef85dd063e 0x18403d8917009a 0x36426b85ca8053) (w 0x174203dc22b083e 0x131c04e894501ce 0x4841ba80988243 0x1784259892700f6))))) (q (q (q (q (w 0x1142ee85df063e 0x9140148061009a 0x10c45d404d808a 0x9403080e501ce) (w 0xaec1b2407b8412 0x41c08580cf01a2 0x7240ea847904ae 0x75c19f88e08133)) (q (w 0x33e12284a3083e 0x120c3ee85510a21 0xd22068c3cb086a 0x78c14880d3013a) (w 0x1e2427d80d10786 0x4c1ca853d0a82 0x1e52068c209004a 0x18406880d381ce))) (q (q (w 0x27c104802500f6 0x33c0db81c70f6a 0x26425184a106ea 0x9403d8061048a) (w 0x18407240d18412 0x1e32090c209004a 0x1542094c01503f2 0x6dc09481490452)) (q (w 0x26406884a1019e 0x8640308121048a 0x27c104807b004a 0x216407680108133) (w 0x86404c805302ca 0x1d7404f40118412 0x2162029c1710292 0x59408184fd01da)))) (q (q (q (w 0x2b404840998412 0x27c4098067002a 0x1ec00880530132 0x461048219076e) (w 0x824012810f0041 0x46014804d0022 0xa410480251269 0x4605c801100c2)) (q (w 0xd940e0815b051d 0x4cc0108934802b 0xc22012c01100c2 0x1eec07b40298f76) (w 0x184237804d8e56 0x1504039804680a7 0xbfc1be80fb063e 0x18f430986410732))) (q (q (w 0x18fc2e785f30c96 0x443dd863f0606 0x11e030846f00da 0x14c02387bb0b55) (w 0x94014811b08de 0x18ea023c0610022 0x10402387bb04a6 0x60c2d54025804a)) (q (w 0x201c3a440478f76 0x192c0a8824703fe 0x1da428a80f70c7a 0x10407980110f76) (w 0x4408d804700c2 0x1eec31f404780c2 0xa4237804d008e 0x9601280610022)))))) (q (q (q (q (q (w 0x24d40108109047d 0x1ebc01280610053 0x10a012c061004a 0x10e012806101ce) (w 0xacc423828b0029 0x22c41e58818802b 0x11bc07b85ab0c8e 0x10400a87bb031e)) (q (w 0xd34030811b0086 0x1554008802506d2 0x5603080430f76 0xcd405a85870541) (w 0x209c3eb802591d2 0x69c021c0d7028e 0x6aa023c061002a 0x4240ee818b003e))) (q (q (w 0x24d40728037064e 0x5407380470f5e 0x122c001401580c2 0x47409281a3048a) (w 0x24d407283270052 0x54008806101ce 0x1de41ca80628007 0xa243b740298682)) (q (w 0x62401a82eb00b2 0x27c14f40358aa2 0x21640c28165006f 0x540308035126a) (w 0xc473810b0212 0xfc01b40158022 0x540018061126a 0x61442c8934806b)))) (q (q (q (w 0xc0858061006a 0x540188934806b 0xc01a8551016e 0x1843d780610022) (w 0x1b0a00ac0430007 0x2512018c0f704aa 0x18f406680310fda 0x14542aa846f023e)) (q (w 0x5418485710ed2 0x18400880030082 0x144c16387da8007 0x36407687ad00ae) (w 0x45c18183988023 0x342d7806d0cf2 0xc63f58346802b 0xd6071805d049d))) (q (q (w 0x175c2fd838700bd 0x49c35686a70d8a 0x8413b805d0256 0x3a01bc1d901ce) (w 0x19ba007c09b0182 0x2fa01bc00d006e 0x2143c9816d052e 0x2c403b84e0807f)) (q (w 0x9c41aa85d7122e 0x94c31a800d0cde 0xdc329806f0d12 0x3428d866e8083) (w 0x1ada021c0370ca6 0x15bc0af816507ee 0x14a435d85b31012 0x1e3c1a280ff0606))))) (q (q (q (q (w 0x19bc31a86a70082 0x9cc006806d04a6 0x1a2413b827904ea 0x46401b865300de) (w 0xdc329806f0d12 0xde35680430bf6 0x1a02020c38b0d01 0x174c342867d098a)) (q (w 0x3403686790c9e 0xde41bb84688087 0x1042754047806e 0x1bd2020c00d00de) (w 0x1a0402e8729000e 0x245c016404d801a 0x29c45988f4805b 0x16fc32785d30026))) (q (q (w 0x14e006829d005a 0x22c02cc3130119 0x14c009874d083a 0x34327802d0ba6) (w 0x14c3cb801480a7 0xa7401686790b7e 0xcc037800d005e 0xc08380ca805b)) (q (w 0x8f41718803043a 0x684016802100ba 0x1406f402d80de 0xb0c002c6fd0e16) (w 0x16ba016c06f005a 0x1b40c6819f11da 0xbe016800d0d02 0x442021c10f0085)))) (q (q (q (w 0x11dc21784a3021e 0x174a029c24b001a 0x14c342801b0daa 0x15b42bb87890ef2) (w 0x67c2d783050c9e 0x1b400981150532 0xb400686810006 0x6e037805d0586)) (q (w 0xf3420288bd0d09 0xc1400d802f0862 0x1b40c6819f0b5e 0x92c016800d0d02) (w 0x1741618003022a 0x854021401b80de 0x6c134826d122e 0x174016824b0006))) (q (q (w 0xbe041801b80de 0x27c07a80490785 0x1bc42bb829100fe 0xa4040842b0e86) (w 0x29c1aa82ff00b6 0x3c402280e3129e 0x4ac093847501be 0xbc010810f025a)) (q (w 0xb403780130036 0x8f418880ca8037 0x102441140298292 0x18b438986fb0b92) (w 0xa2017c88d114a 0xd4093812d021e 0x84016801b001e 0xd543a1402980de))))))) (q (q (q (q (q (q (w 0x3c4022894f014e 0x4ac1e382910087 0x4b423a805d024e 0x8401680350026) (w 0x132014c02900de 0xa6c29384b9005e 0xd5405385430526 0x253c07a847b0086)) (q (w 0xa41e580f1008a 0x43c00d800f006a 0x11d402e81270256 0x84096802d00da) (w 0x1bc2007c06f0026 0x1b414c8071000e 0x3c037801300ba 0x174093812b0086))) (q (q (w 0x84096802d08ea 0x3e01a806f0026 0x16007806f0009 0x4b400a820f0cf1) (w 0x20a007c005001a 0x26c1d94015800a 0x13d420284090cfe 0x1d6423882d100aa)) (q (w 0x1a427481150536 0x14fc03288490a4e 0x83c47a802b0076 0x11d42fb8013001e) (w 0x4b409385af0cf2 0xb4340806d021e 0x6c33d86170c9e 0x1bc00a86d50ba6)))) (q (q (q (w 0x322007c00d000a 0xaa010c09b0116 0xa6423387430246 0x174c3278013014e) (w 0x1b401686810602 0x1b540068679041e 0x16002806f002a 0x1408a80210001)) (q (w 0x3c45c801b005a 0xff416d4001802a 0x14a43aa83b9077a 0xc7c33e885d0532) (w 0x19dc2c180af0006 0x1d41e5834d0096 0x1b440c872b0416 0xfac33880230ed2))) (q (q (w 0x4073800d0c9e 0x219c0238480800b 0x1e24274853d0b12 0xd242e9847f08fa) (w 0x19ec011809d0162 0x19e43428677000e 0xa64019800508c6 0x3432783eb0cfa)) (q (w 0x3e036800101ce 0x7c404682f309c5 0x3c086808b010a 0x4073864f0066) (w 0x244c046400f801a 0x22c042849f0946 0x1da4007814701ba 0x39c006864f0046))))) (q (q (q (q (w 0x3a2007c0330002 0x156c1dc820308c2 0x185c33f82db01fa 0x14a440487550532) (w 0x19f4036831f10ba 0x1e9200ac037001a 0x97c1fd401b8776 0x8c18083cd0866)) (q (w 0x217429484b90002 0x6c00a402180da 0x14f402780210d02 0x29433e885d0f12) (w 0x118c0078003063e 0xcc00286850cf2 0x3403683eb0cee 0xc0c269802a800b))) (q (q (w 0x14f433c8399072a 0x43c03688830f12 0x19dc006867d000a 0x34231400f801a) (w 0x543958032802b 0x193c1f5800f069a 0x3e006800101ce 0x3c00dc08503e1)) (q (w 0x4073800d0c9e 0x193c10580050212 0x86006800101ce 0x11641e680db09f1) (w 0x193c0fb874f0186 0x3c33e800101ce 0xa6400d800d0d0a 0x4241f584630066)))) (q (q (q (w 0x19f4002806d0282 0x4073864f001e 0x21aa007c00d0042 0x193c002800f0212) (w 0x3e00080e7001a 0x354084803f0fa5 0x14073800d0c9e 0x40118769001e)) (q (w 0x209c03c87848037 0x51c00d886d01ae 0x39c006864f001e 0x6e00080230ed2) (w 0x3c0a386710049 0x1da4073800d0c9e 0x1d4a010c0010046 0xa9c0ae832d05ae))) (q (q (w 0xfcc1fb848102fa 0x162413080c7018a 0x1e2425e84cb1012 0xd1c018852d0a52) (w 0x1a14087867b0c2e 0xfac0af818d0cfe 0xfc04e8005002a 0x174c00482a1073a)) (q (w 0x1f4c04283d508fe 0x8441380d70312 0x193c0078769028e 0x34000802301ce) (w 0x73c02c80370036 0x209c06b8085043e 0x193c00781470042 0x8c3b480e7001a)))))) (q (q (q (q (q (w 0x95407b40058002 0xad423780a3043e 0x4002827f011e 0x74c043400f8006) (w 0x2f405180bb03e2 0x3e002800f0006 0x8242aa830907f5 0x2004020810d021e)) (q (w 0xc7c2bd864502d2 0x11bc321863b0c7a 0x1407780a500da 0x3c41481ad0002) (w 0x423780f70012 0xd0418483488013 0x19141cf83bf0aae 0x27405881eb0852))) (q (q (w 0x18ec14c80050012 0x3c000846f0c86 0x159a004c14100da 0x40028009029a) (w 0xe2004c0050552 0x11bc05d879d01de 0x2400780050002 0x24059800a8013)) (q (w 0x12004c00f000a 0x1f1c156400b928a 0xa641cf86ab077e 0x141402585130152) (w 0x1f84036806b11ca 0x13e40a080b5013a 0x7ac002800905ce 0x142ca800f0016)))) (q (q (q (w 0x5600581eb0012 0xa6418f83250d71 0x141402581030152 0x1eb42c3806b11ca) (w 0x50400a80d901de 0x243f0800f00da 0x2600580b5000a 0x240f781b10009)) (q (w 0xab43e080108013 0x161c3d6875d0112 0x1b404e80b503d2 0x2e00280ef0012) (w 0x6401e80a109a9 0x15f4101834b08d6 0x14d429988090f0e 0x144c008831f073e))) (q (q (w 0x343d685011056 0x1407680ef01ce 0xdc03682990002 0x80c03e846a801f) (w 0x4073800d073e 0x672006c03700da 0x32008c009122e 0x14d429988090afa)) (q (w 0xb1c1928057026a 0x3618f806d0532 0x4408980970e01 0x8c00685e70c12) (w 0x3c00b80eb01b2 0x3bc1db80a50206 0x2448b80050002 0x18241be8700801b))))) (q (q (q (q (w 0x14c41b9836f058e 0xc7c00682ad0a4a 0x29408180eb01b2 0x1b400280ef076e) (w 0x60420882de801b 0x12c402882cb05aa 0x50c26f84ab09b2 0x57404a8093054e)) (q (w 0x31c06283bf0772 0x132c28e87551012 0x114c29685290f0e 0xedc000846f01ce) (w 0xdc1cf806d0532 0x177c1aa86ec8023 0x55200ac009122e 0x1efc29e82cb0e6e))) (q (q (w 0x39c03686ed0732 0x188400b800108de 0x6601b86f3073e 0xc0c1ef87c30b75) (w 0x51400c86ed00da 0x1bcc00a80110142 0x1bbc30185df0e8a 0x3c00b800d0c42)) (q (w 0x7dc01180a50206 0x3ac0778009122e 0xa641db8001000a 0x28c070400d80da) (w 0x14000800b001a 0x1041ab88c68017 0x50410580270c96 0x1b414c80230156)))) (q (q (q (w 0x3dc00489170a2a 0x36002800108de 0x44c23780970c7d 0x8c00489170a2a) (w 0x245c184400f8002 0x3400780010012 0x2c361863d0be6 0x3ac07780d908de)) (q (w 0x190a005c001000a 0x2c000846f0006 0x44c07c86fe801b 0x17943788607058e) (w 0x2d40b081010e2a 0x2448b802300da 0x400280eb01b2 0x3bc0018504801f))) (q (q (w 0x10b2008c00501da 0x4405a800f0202 0x2448b8005001a 0x52c321400d8016) (w 0x13f42c380ab01c2 0x2c00680a30112 0x1407680ef08de 0x74101400b8002)) (q (w 0x9140e7815f0946 0xe7c002806d0316 0x2ac37586e30dc2 0x51400381610202) (w 0x18ec3bb88e50db6 0x36407780ed0016 0x24000800508de 0x243f68004800f))))))))) (q (q (q (w 0x9140654007800e 0xc9c00280f1020e 0x2600080e7000e 0x2e000800701a5) (w 0x4bc2b7801f0181 0x3fc3df86650606 0x4142f184f90532 0xb1c3da800b0026)) (q (w 0xc9c08384db1286 0x1b400280f10f5e 0x1c00080e70cb6 0x2c00180088017) (w 0xdd40bc84a48017 0x156c14c83a5080a 0xc4a185e3058e 0x41c00487b509b6))) (q (q (w 0x1ebc009832700da 0x39c00380f10cb6 0x1742001c0050002 0xd343da8355042e) (w 0x4c078800b0006 0x80e7000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h55 h59 h61 h64 h79 h90 h95 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1414,(R (R Z2750 u119 119) u125 125),(R Z3950 u107 107)⟩,⟨(R u1 Z424 1),(R u98 (R u65 Z1695 65) 98),(R (R Z3094 u59 59) u64 64),Z4061⟩,⟨Z718,Z2019,Z3633,(R Z4136 u112 112)⟩,⟨(R u7 Z1132 7),Z2341,Z3847,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z117 65),Z1478,(R (R Z2802 u86 86) u114 114),(R Z3997 u109 109)⟩,⟨Z516,Z1799,(R (R Z3225 u125 125) u128 128),Z4078⟩,⟨Z797,Z2077,Z3710,Z4159⟩,⟨Z1217,Z2511,Z3878,Z1217⟩⟩,⟨⟨(R u1 Z211 1),Z1530,(R (R Z2910 u119 119) u128 128),Z4026⟩,⟨Z586,Z1854,Z3385,Z4099⟩,⟨Z917,(R u98 Z2163 98),Z3760,Z917⟩,⟨Z1280,Z2624,Z3913,Z1280⟩⟩,⟨⟨(R (R u7 Z321 7) u15 15),(R Z1632 u64 64),Z2968,Z4044⟩,⟨Z628,(R u98 Z1932 98),Z3505,(R Z4118 u107 107)⟩,⟨Z1044,Z2265,Z3806,Z1044⟩,⟨(R u31 Z1353 31),Z2673,(R Z3931 u112 112),(R u31 Z1353 31)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u90 Z1423 90),Z2756,Z3956⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),Z3117,Z4065⟩,⟨(R u111 (R u79 Z757 79) 111),Z2028,Z3652,(R Z4140 u112 112)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2377 u109 109) u112 112),Z3858,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1495 u95 95) u125 125),Z2872,Z4009⟩,⟨Z528,Z1824,Z3318,(R Z4082 u107 107)⟩,⟨(R u79 Z808 79),Z2117,Z3721,Z4164⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2537 u81 81) u114 114),Z3898,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1538 90),(R (R Z2933 u59 59) u61 61),Z4031⟩,⟨Z591,Z1867,Z3436,(R (R Z4104 u103 103) u109 109)⟩,⟨Z962,(R (R Z2195 u47 47) u59 59),Z3764,Z962⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2646 u119 119) u123 123),Z3917,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u7 Z361 7),(R (R Z1654 u95 95) u128 128),(R Z2990 u26 26),Z4048⟩,⟨(R u79 Z646 79),(R u98 Z1943 98),Z3553,(R Z4122 u107 107)⟩,⟨Z1069,(R (R Z2272 u107 107) u112 112),Z3813,Z1069⟩,⟨Z1375,(R (R Z2696 u84 84) u114 114),Z3936,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1430,Z2763,Z3960⟩,⟨Z455,Z1746,(R (R Z3122 u123 123) u128 128),(R Z4069 u109 109)⟩,⟨Z788,(R (R Z2059 u103 103) u112 112),Z3672,Z4149⟩,⟨Z1191,(R (R Z2456 u47 47) u64 64),Z3863,Z1191⟩⟩,⟨⟨Z159,Z1500,(R (R Z2883 u55 55) u64 64),Z4018⟩,⟨(R u79 Z544 79),(R u98 Z1829 98),Z3325,Z4089⟩,⟨Z820,(R u98 Z2145 98),Z3735,Z820⟩,⟨(R u90 Z1262 90),(R u34 (R u18 Z2557 18) 34),Z3903,(R u90 Z1262 90)⟩⟩,⟨⟨Z255,(R u63 (R u31 Z1560 31) 63),Z2947,Z4035⟩,⟨Z614,Z1905,Z3458,(R Z4109 u103 103)⟩,⟨(R (R Z967 u81 81) u84 84),Z2228,Z3784,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2654,Z3923,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R Z402 u71 71),Z1659,Z2997,Z4052⟩,⟨(R Z669 u109 109),Z1959,Z3582,(R Z4127 u109 109)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2300 u47 47) u61 61),Z3828,(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3941,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1439,Z2778,Z3987⟩,⟨Z498,Z1763,(R (R Z3198 u61 61) u64 64),Z4074⟩,⟨Z793,Z2070,Z3682,Z4155⟩,⟨Z1201,(R (R Z2460 u47 47) u64 64),Z3874,Z1201⟩⟩,⟨⟨Z194,Z1516,Z2904,(R Z4022 u103 103)⟩,⟨Z565,(R u98 Z1839 98),Z3335,Z4094⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3741,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 Z1268 90),(R (R Z2615 u55 55) u59 59),(R Z3907 u107 107),(R u90 Z1268 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u63 (R u31 Z1571 31) 63),(R Z2962 u123 123),(R Z4039 u107 107)⟩,⟨Z618,(R u34 Z1916 34),Z3493,(R Z4113 u103 103)⟩,⟨(R u18 Z983 18),Z2235,Z3794,(R u18 Z983 18)⟩,⟨Z1341,Z2664,Z3927,Z1341⟩⟩,⟨⟨(R u1 Z415 1),(R u34 (R u1 Z1669 1) 34),(R u90 Z3010 90),(R Z4056 u112 112)⟩,⟨Z692,Z2013,Z3613,(R Z4131 u109 109)⟩,⟨(R u18 Z1087 18),Z2331,Z3833,(R u18 Z1087 18)⟩,⟨Z1401,Z2732,Z3946,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1415 u26 26),(R (R Z2752 u119 119) u125 125),(R Z3951 u109 109)⟩,⟨(R u65 Z437 65),(R u34 Z1724 34),(R (R Z3096 u59 59) u64 64),Z4062⟩,⟨Z720,Z2020,Z3637,(R Z4137 u112 112)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2342,Z3848,(R u31 (R u7 Z1146 7) 31)⟩⟩,⟨⟨(R u65 Z128 65),Z1479,(R (R Z2804 u86 86) u114 114),(R Z3999 u112 112)⟩,⟨Z520,(R u34 Z1802 34),(R (R Z3226 u125 125) u128 128),(R Z4079 u103 103)⟩,⟨(R u79 Z804 79),Z2083,Z3716,Z4160⟩,⟨Z1218,Z2512,Z3881,Z1218⟩⟩,⟨⟨(R u1 Z212 1),(R u90 Z1532 90),(R Z2911 u128 128),Z4028⟩,⟨Z587,Z1855,Z3412,Z4100⟩,⟨Z938,Z2185,Z3761,Z938⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2641 u119 119) u123 123),Z3914,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z353,Z1643,Z2971,Z4045⟩,⟨Z638,(R u98 Z1936 98),Z3517,(R Z4119 u107 107)⟩,⟨Z1063,Z2269,Z3808,Z1063⟩,⟨(R u31 Z1358 31),Z2678,Z3932,(R u31 Z1358 31)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 Z1424 90),Z2757,Z3957⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),Z4066⟩,⟨(R u111 (R u79 Z763 79) 111),Z2029,Z3654,Z4141⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2378 u109 109) u112 112),Z3859,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z141,(R (R Z1496 u95 95) u125 125),Z2878,Z4013⟩,⟨Z532,(R u98 Z1826 98),Z3319,(R Z4084 u109 109)⟩,⟨(R u79 Z809 79),(R u34 Z2125 34),Z3722,Z4165⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2538 u81 81) u114 114),Z3900,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1539 90),(R (R Z2934 u59 59) u61 61),Z4032⟩,⟨Z599,Z1868,Z3439,(R (R Z4105 u103 103) u112 112)⟩,⟨Z963,(R (R Z2196 u47 47) u59 59),Z3765,Z963⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2647,Z3918,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z393,(R (R Z1655 u95 95) u128 128),Z2992,Z4049⟩,⟨(R u79 Z647 79),(R u98 Z1944 98),Z3559,(R Z4123 u107 107)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2274 u107 107) u112 112),Z3823,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1381,(R (R Z2697 u84 84) u114 114),Z3937,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1432 90),Z2767,Z3981⟩,⟨Z460,Z1751,(R Z3123 u128 128),(R Z4070 u112 112)⟩,⟨Z789,Z2064,Z3674,Z4151⟩,⟨Z1192,(R Z2457 u47 47),Z3866,Z1192⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1503,(R (R Z2884 u55 55) u64 64),Z4019⟩,⟨(R u79 Z550 79),(R u98 Z1836 98),Z3327,Z4091⟩,⟨(R Z829 u112 112),(R u98 Z2148 98),Z3737,(R Z829 u112 112)⟩,⟨(R u90 Z1264 90),(R u34 (R u18 Z2560 18) 34),Z3904,(R u90 Z1264 90)⟩⟩,⟨⟨Z261,(R u63 (R u31 Z1562 31) 63),(R (R Z2959 u123 123) u125 125),Z4036⟩,⟨Z615,(R u34 Z1906 34),Z3488,(R Z4110 u103 103)⟩,⟨(R u18 Z972 18),Z2229,Z3786,(R u18 Z972 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2655,Z3924,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R Z403 u71 71),(R u34 (R u1 Z1663 1) 34),(R u90 Z2998 90),(R Z4053 u103 103)⟩,⟨Z671,(R u7 Z1971 7),Z3606,(R Z4128 u109 109)⟩,⟨(R u18 Z1077 18),(R (R Z2302 u47 47) u61 61),Z3829,(R u18 Z1077 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z3943,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1447,Z2781,Z3990⟩,⟨(R Z507 u66 66),Z1764,(R (R Z3200 u61 61) u64 64),Z4075⟩,⟨Z794,Z2071,Z3683,Z4156⟩,⟨Z1202,(R Z2461 u64 64),Z3875,Z1202⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1520,(R (R Z2906 u119 119) u128 128),(R Z4023 u107 107)⟩,⟨Z569,(R u98 Z1840 98),Z3337,Z4095⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3756,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1273,(R (R Z2616 u55 55) u59 59),(R Z3908 u109 109),Z1273⟩⟩,⟨⟨(R u7 Z304 7),(R u31 (R Z1574 u15 15) 31),(R (R Z2964 u123 123) u125 125),(R Z4040 u109 109)⟩,⟨Z624,(R u34 Z1917 34),Z3495,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u18 Z985 18),Z2240,Z3799,(R u18 Z985 18)⟩,⟨(R u31 Z1342 31),Z2665,(R Z3928 u103 103),(R u31 Z1342 31)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 (R u65 Z1689 65) 98),Z3071,Z4057⟩,⟨Z693,Z2014,Z3619,(R Z4132 u109 109)⟩,⟨(R u18 Z1089 18),Z2332,Z3835,(R u18 Z1089 18)⟩,⟨Z1402,Z2733,Z3947,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1418 u26 26),Z2753,(R Z3952 u112 112)⟩,⟨(R u65 Z443 65),(R u34 (R Z1729 u2 2) 34),Z3112,Z4063⟩,⟨(R u79 Z751 79),Z2021,Z3639,(R Z4138 u112 112)⟩,⟨Z1156,Z2344,Z3849,Z1156⟩⟩,⟨⟨(R u65 Z129 65),Z1481,(R (R Z2805 u86 86) u114 114),Z4005⟩,⟨Z521,(R u34 Z1803 34),(R (R Z3227 u125 125) u128 128),(R Z4080 u103 103)⟩,⟨(R u79 Z805 79),(R (R Z2111 u107 107) u109 109),Z3718,Z4161⟩,⟨Z1228,Z2513,Z3895,Z1228⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1533 90),Z2912,Z4029⟩,⟨Z588,Z1862,Z3417,Z4101⟩,⟨Z960,(R (R Z2191 u47 47) u59 59),Z3762,Z960⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2642 u119 119) u123 123),Z3915,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u7 Z356 7),Z1646,Z2977,Z4046⟩,⟨(R Z639 u15 15),(R u98 Z1937 98),Z3524,(R Z4120 u107 107)⟩,⟨Z1064,(R (R Z2270 u107 107) u112 112),Z3809,Z1064⟩,⟨(R Z1365 u59 59),Z2679,Z3934,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1426,Z2761,Z3958⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),(R Z4067 u103 103)⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z2031,Z3658,Z4143⟩,⟨Z1182,(R (R Z2379 u109 109) u112 112),Z3860,Z1182⟩⟩,⟨⟨Z146,(R (R Z1497 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),Z4015⟩,⟨(R u79 Z539 79),(R u98 Z1827 98),Z3321,(R Z4085 u112 112)⟩,⟨(R u79 Z811 79),(R u34 Z2137 34),Z3724,Z4166⟩,⟨Z1235,(R (R Z2539 u81 81) u114 114),Z3901,Z1235⟩⟩,⟨⟨(R Z244 u71 71),Z1542,(R (R Z2935 u59 59) u61 61),Z4033⟩,⟨Z610,Z1875,Z3445,(R Z4106 u103 103)⟩,⟨(R (R Z964 u81 81) u84 84),Z2223,Z3773,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2652,Z3920,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1656 u95 95) u128 128),Z2994,Z4050⟩,⟨(R u79 Z656 79),(R u98 Z1948 98),Z3560,(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2297 u47 47) u61 61),Z3826,(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1388 u95 95),(R (R Z2699 u84 84) u114 114),Z3938,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1433 90),Z2768,Z3983⟩,⟨Z472,Z1752,Z3177,Z4071⟩,⟨Z790,Z2065,Z3675,Z4153⟩,⟨Z1198,(R (R Z2458 u47 47) u64 64),Z3868,Z1198⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1504,Z2898,Z4020⟩,⟨(R u79 Z555 79),(R u98 Z1837 98),Z3328,Z4092⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2151 98),Z3738,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 Z1265 90),(R u34 (R u18 Z2561 18) 34),Z3905,(R u90 Z1265 90)⟩⟩,⟨⟨Z262,(R u63 (R u31 Z1566 31) 63),(R (R Z2960 u123 123) u125 125),Z4037⟩,⟨Z616,(R u34 Z1910 34),Z3489,(R Z4111 u103 103)⟩,⟨(R u18 Z974 18),Z2230,Z3789,(R u18 Z974 18)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2656,Z3925,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R Z404 u71 71),(R u34 (R u1 Z1666 1) 34),(R u90 Z3001 90),(R Z4054 u107 107)⟩,⟨Z674,(R (R Z1979 u47 47) u55 55),Z3608,(R Z4129 u109 109)⟩,⟨(R u18 Z1081 18),Z2329,Z3830,(R u18 Z1081 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z3944,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u31 Z1448 31),Z2782,(R Z3993 u103 103)⟩,⟨Z512,Z1766,(R (R Z3201 u61 61) u64 64),Z4076⟩,⟨Z795,Z2074,Z3684,Z4157⟩,⟨Z1203,Z2488,Z3876,Z1203⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u90 Z1527 90),(R (R Z2907 u119 119) u128 128),(R Z4024 u109 109)⟩,⟨Z571,(R u98 Z1841 98),Z3339,Z4096⟩,⟨(R u18 Z885 18),(R u98 Z2160 98),Z3758,(R u18 Z885 18)⟩,⟨Z1274,(R (R Z2619 u55 55) u59 59),(R Z3909 u112 112),Z1274⟩⟩,⟨⟨(R u7 Z307 7),Z1606,Z2965,(R Z4041 u112 112)⟩,⟨Z625,(R u34 Z1924 34),Z3496,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u18 Z986 18),Z2241,Z3801,(R u18 Z986 18)⟩,⟨Z1344,Z2666,(R Z3929 u107 107),Z1344⟩⟩,⟨⟨(R u1 Z420 1),(R u98 (R u65 Z1692 65) 98),Z3086,Z4059⟩,⟨Z694,Z2016,Z3620,(R Z4133 u112 112)⟩,⟨(R u18 Z1094 18),Z2333,Z3837,(R u18 Z1094 18)⟩,⟨Z1404,(R (R Z2747 u119 119) u125 125),Z3948,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1421 90),Z2755,Z3955⟩,⟨(R u65 Z446 65),(R u98 Z1730 98),Z3113,Z4064⟩,⟨(R u111 (R u79 Z754 79) 111),Z2025,Z3641,(R Z4139 u112 112)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2345,Z3854,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1490,Z2859,Z4007⟩,⟨Z522,(R u34 Z1815 34),Z3317,(R Z4081 u107 107)⟩,⟨(R u79 Z806 79),(R (R Z2112 u107 107) u109 109),Z3719,Z4162⟩,⟨(R (R Z1229 u84 84) u86 86),Z2525,Z3896,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1536,Z2920,Z4030⟩,⟨Z590,Z1866,Z3432,(R (R Z4103 u103 103) u107 107)⟩,⟨Z961,(R (R Z2193 u47 47) u59 59),Z3763,Z961⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2645 u119 119) u123 123),Z3916,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u7 Z358 7),Z1649,(R Z2989 u26 26),Z4047⟩,⟨(R u79 Z645 79),(R u98 Z1942 98),Z3546,(R Z4121 u107 107)⟩,⟨Z1065,(R (R Z2271 u107 107) u112 112),Z3810,Z1065⟩,⟨Z1369,Z2690,Z3935,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1427,Z2762,Z3959⟩,⟨(R u65 Z452 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3120 u123 123) u128 128),(R Z4068 u107 107)⟩,⟨Z777,(R (R Z2058 u103 103) u112 112),Z3670,Z4145⟩,⟨Z1190,Z2446,Z3861,Z1190⟩⟩,⟨⟨Z158,(R (R Z1499 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z4017⟩,⟨(R u79 Z543 79),(R u98 Z1828 98),Z3323,(R Z4086 u112 112)⟩,⟨Z817,Z2140,Z3733,Z4167⟩,⟨(R Z1256 u26 26),(R u34 (R u18 Z2551 18) 34),Z3902,(R Z1256 u26 26)⟩⟩,⟨⟨Z249,(R u63 (R u31 Z1557 31) 63),(R (R Z2938 u59 59) u61 61),Z4034⟩,⟨Z612,(R (R Z1900 u103 103) u109 109),Z3449,(R Z4108 u103 103)⟩,⟨(R (R Z966 u81 81) u84 84),Z2224,Z3774,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2653,Z3922,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1657 u95 95) u128 128),(R u90 Z2995 90),Z4051⟩,⟨(R u79 Z658 79),(R u98 Z1950 98),Z3579,(R Z4125 u109 109)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2299 u47 47) u61 61),Z3827,(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2700,Z3939,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1436 90),Z2773,Z3985⟩,⟨(R (R Z483 u2 2) u26 26),Z1754,Z3194,Z4073⟩,⟨Z792,Z2067,Z3680,Z4154⟩,⟨Z1199,(R (R Z2459 u47 47) u64 64),Z3873,Z1199⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1510,Z2901,Z4021⟩,⟨(R Z562 u107 107),(R u98 Z1838 98),Z3333,Z4093⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2152 98),Z3739,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 Z1267 90),Z2594,(R Z3906 u103 103),(R u90 Z1267 90)⟩⟩,⟨⟨Z275,(R u63 (R u31 Z1568 31) 63),(R (R Z2961 u123 123) u125 125),(R Z4038 u103 103)⟩,⟨Z617,(R u34 Z1911 34),Z3491,(R Z4112 u103 103)⟩,⟨(R u18 Z981 18),Z2233,Z3791,(R u18 Z981 18)⟩,⟨(R u90 Z1337 90),Z2657,Z3926,(R u90 Z1337 90)⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1668 1) 34),(R u90 Z3004 90),(R Z4055 u109 109)⟩,⟨Z677,Z2011,Z3610,(R Z4130 u109 109)⟩,⟨(R u18 Z1083 18),Z2330,Z3831,(R u18 Z1083 18)⟩,⟨Z1394,(R (R Z2726 u55 55) u61 61),Z3945,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u31 Z1450 31),Z2787,(R Z3995 u107 107)⟩,⟨Z515,(R (R Z1794 u103 103) u107 107),(R (R Z3224 u125 125) u128 128),Z4077⟩,⟨Z796,Z2076,Z3686,Z4158⟩,⟨Z1216,Z2499,Z3877,Z1216⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1529,(R (R Z2909 u119 119) u128 128),(R Z4025 u112 112)⟩,⟨Z573,Z1852,Z3341,Z4098⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z2161 98),Z3759,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1277,(R (R Z2620 u55 55) u59 59),Z3912,Z1277⟩⟩,⟨⟨(R u7 Z310 7),(R u31 Z1614 31),Z2966,Z4042⟩,⟨Z627,Z1929,Z3500,(R Z4116 u107 107)⟩,⟨Z1023,Z2242,Z3803,Z1023⟩,⟨(R u31 Z1347 31),Z2671,(R Z3930 u109 109),(R u31 Z1347 31)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R u65 Z1694 65) 98),(R (R Z3092 u59 59) u64 64),Z4060⟩,⟨Z695,Z2017,Z3632,(R Z4135 u112 112)⟩,⟨Z1129,Z2339,Z3840,Z1129⟩,⟨Z1413,(R (R Z2748 u119 119) u125 125),(R Z3949 u103 103),Z1413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

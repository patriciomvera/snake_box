import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1302656 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1515699) (lf 6376087631) (lf 102264245534736)) (node (lf 1237015) (lf 680003) (lf 139104396091597) (lf 11677319203)) (node (lf 10671571094) (lf 1695823) (lf 3350935) (lf 933955)) (node (lf 1417261) (lf 12617996333166656897046) (lf 3359067) (lf 1417261))) (node (node (lf 4765048839) (lf 12416622745) (lf 1859683) (lf 95667712540696)) (node (lf 84628054252200188107210772) (lf 47834058006599) (lf 132506722107568) (lf 15704809578)) (node (lf 1400995) (lf 123709085573325) (lf 3260709) (lf 835670)) (node (lf 11142112670088899674150) (lf 1794139) (lf 3424615) (lf 11142112670088899674150))) (node (node (lf 11476885643) (lf 1548349) (lf 1908841) (lf 10469269532)) (node (lf 120407194837147) (lf 15638012103) (lf 7852597337) (lf 11677777966)) (node (lf 10846892702916925472774) (lf 1728595) (lf 3473723) (lf 131956428636256)) (node (lf 11879702673) (lf 53332555816989) (lf 3391859) (lf 11879702673))) (node (node (lf 82209907429036952849055752) (lf 16980091053) (lf 129758144512170) (lf 10940039198)) (node (lf 85837127663781805736230924) (lf 120410416439435) (lf 139104597278908) (lf 12483182650)) (node (lf 15637815465) (lf 14564368595) (lf 3260747) (lf 15704408170)) (node (lf 12148170899) (lf 123709890977949) (lf 3441021) (lf 12148170899)))) (node (node (node (lf 1597575) (lf 1466519) (lf 6375989279) (lf 119856431841296)) (node (lf 47830836371475) (lf 1728707) (lf 9298226494919463764140) (lf 1335363)) (node (lf 18144022437905) (lf 13960339658) (lf 3514795) (lf 13825130574)) (node (lf 11879686315) (lf 5973401685) (lf 3490139) (lf 11879686315))) (node (node (lf 13356032135) (lf 33539064422427) (lf 827491) (lf 113259898847256)) (node (lf 972878684850667656) (lf 56630687883271) (lf 64329148424243) (lf 1335410)) (node (lf 1384611) (lf 132506252353743) (lf 3260711) (lf 16912449622)) (node (lf 11812593834) (lf 12765570287955625000986) (lf 3391851) (lf 11812593834))) (node (node (lf 24740957921293) (lf 68723570860061) (lf 7047274537) (lf 13087506460)) (node (lf 120409073885339) (lf 15638143177) (lf 1693423836420833336) (lf 138550143057966)) (node (lf 11745419399) (lf 63228026216531) (lf 3547567) (lf 15705350250)) (node (lf 132503030833297) (lf 68725718605853) (lf 3252619) (lf 132503030833297))) (node (node (lf 5570224147) (lf 4228341791) (lf 129207784521898) (lf 13087522846)) (node (lf 121508719730837) (lf 8634004080183119200394) (lf 778303) (lf 1597526)) (node (lf 32438747488267) (lf 16443449557) (lf 3457359) (lf 16912449650)) (node (lf 3825639475) (lf 139103322218709) (lf 3359103) (lf 3825639475)))) (node (node (node (lf 1335443) (lf 3825639449) (lf 106390194929471084095537184) (lf 128652524994576)) (node (lf 87421443301511) (lf 1679555) (lf 13577380161132188991568) (lf 1335382)) (node (lf 53328528777241) (lf 53331750412361) (lf 3522841) (lf 13825261646)) (node (lf 11879686285) (lf 5973401625) (lf 3408225) (lf 11879686285))) (node (node (lf 92918464454791) (lf 11584834533905444192282) (lf 1876195) (lf 10201374744)) (node (lf 32437673631771) (lf 109964519030918) (lf 2007157) (lf 11677491246)) (node (lf 1876137) (lf 123709085556881) (lf 3162419) (lf 128657491050586)) (node (lf 62125695688749) (lf 120410684874907) (lf 3375473) (lf 62125695688749))) (node (node (lf 5301739527) (lf 12685107373) (lf 128108407095464) (lf 123155772080156)) (node (lf 120407194820747) (lf 58829979639883) (lf 14020102025498824900700) (lf 12482953274)) (node (lf 2751782921) (lf 102157552558725185994768402) (lf 3260741) (lf 1876082)) (node (lf 16174686353) (lf 53332555702301) (lf 3449251) (lf 16174686353))) (node (node (lf 10403111059) (lf 12617973936) (lf 62129722712109) (lf 123155906297886)) (node (lf 18144022454295) (lf 6241787981) (lf 8658067553) (lf 15033983072)) (node (lf 129205167038635) (lf 52232775721043) (lf 3293523) (lf 129205167038635)) (node (lf 12685058227) (lf 139103322218653) (lf 3473791) (lf 12685058227)))) (node (node (node (lf 188423) (lf 12416622745) (lf 123709823844560) (lf 85772107743256)) (node (lf 10671546503) (lf 1745101) (lf 132507057660081) (lf 15033720928)) (node (lf 352291) (lf 62127843434513) (lf 3490079) (lf 14630469718)) (node (lf 1433647) (lf 5973286937) (lf 3514795) (lf 1433647))) (node (node (lf 352267) (lf 103366643826858) (lf 57731273482311) (lf 131951596797976)) (node (lf 50031738740763) (lf 7047094345) (lf 139104664330421) (lf 119858445107246)) (node (lf 1026919682631073954) (lf 132506252353681) (lf 3326265) (lf 15033213024)) (node (lf 11879702701) (lf 120960977551514) (lf 3482023) (lf 11879702701))) (node (node (lf 3154370571) (lf 139100906021037) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 6862900449933387776138) (lf 120410416455883) (lf 139104664527037) (lf 15369453626)) (node (lf 12416524455) (lf 5973385299) (lf 3211591) (lf 16107044966)) (node (lf 63225878437907) (lf 105180088500219139439820828) (lf 3219847) (lf 63225878437907))) (node (node (lf 15944596496403) (lf 12617973936) (lf 68727060930605) (lf 128653464518686)) (node (lf 10671571094) (lf 15906480331) (lf 3162371) (lf 1597542)) (node (lf 129205167022219) (lf 48934106488855) (lf 3424599) (lf 129205167022219)) (node (lf 12685058197) (lf 6510338135) (lf 85771570872336) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 12416508055) (lf 6376087583) (lf 13087408144)) (node (lf 47830433718291) (lf 811075) (lf 139104396091565) (lf 11678277678)) (node (lf 18144022470681) (lf 12322848423588720623686) (lf 3416479) (lf 1597554)) (node (lf 3288703019) (lf 12617996333166656798742) (lf 3391835) (lf 3288703019))) (node (node (lf 11208302727) (lf 12416524441) (lf 63229100089443) (lf 102264782405656)) (node (lf 84628054252200188107210760) (lf 56630687899719) (lf 1085497268139327664) (lf 16107044899)) (node (lf 1466531) (lf 132505178595533) (lf 3309861) (lf 15704342614)) (node (lf 97318524510375) (lf 51133398278219) (lf 3457383) (lf 97318524510375))) (node (node (lf 13624369291) (lf 68723570860085) (lf 7584161895) (lf 10940022812)) (node (lf 102814874558611) (lf 14564335817) (lf 7852597305) (lf 128654538260526)) (node (lf 10847144904496058220550) (lf 50033618231379) (lf 3506491) (lf 15033319520)) (node (lf 16174686383) (lf 68725718605909) (lf 3424627) (lf 16174686383))) (node (node (lf 96766755176584) (lf 16980091037) (lf 1062978719843958954) (lf 95668115193886)) (node (lf 103914386186389) (lf 129206509461643) (lf 139104060407996) (lf 138550948364346)) (node (lf 15637881001) (lf 14832804051) (lf 3359055) (lf 138554169589866)) (node (lf 12550824083) (lf 139103053766869) (lf 3473789) (lf 12550824083)))) (node (node (node (lf 1204363) (lf 1368215) (lf 1843297) (lf 123154966773776)) (node (lf 47830836371463) (lf 1859779) (lf 9298240007367613317292) (lf 1597603)) (node (lf 53328528793625) (lf 13960339654) (lf 3547567) (lf 119860592590926)) (node (lf 12684992683) (lf 6510288983) (lf 3244381) (lf 12684992683))) (node (node (lf 891803995751907463) (lf 11584834534455804051498) (lf 860261) (lf 10201251864)) (node (lf 972878684850651272) (lf 98530627489893313900199942) (lf 1666395641519816786) (lf 16912449571)) (node (lf 1482915) (lf 123709085573265) (lf 3408175) (lf 123159932829786)) (node (lf 11812593830) (lf 12765570287955624935450) (lf 3441003) (lf 11812593830))) (node (node (lf 918828892453707914) (lf 68723570810909) (lf 7584161865) (lf 113260167282716)) (node (lf 102815008776339) (lf 14564270217) (lf 1693423835615526968) (lf 12482797626)) (node (lf 783718705347707014) (lf 50033618214931) (lf 3178821) (lf 16107044965)) (node (lf 11879653521) (lf 68725987057749) (lf 3375481) (lf 11879653521))) (node (node (lf 5570453523) (lf 4228243487) (lf 1941613) (lf 113260301500446)) (node (lf 846763051944411276) (lf 5436448843) (lf 210015311609918) (lf 14630469699)) (node (lf 58827831894059) (lf 14564368533) (lf 3490127) (lf 58827831894059)) (node (lf 4094107701) (lf 123709890928797) (lf 3383707) (lf 4094107701)))) (node (node (node (lf 1597587) (lf 3825541145) (lf 106390194929471084095471648) (lf 131951059927056)) (node (lf 10671562903) (lf 1745091) (lf 13577380161132188991536) (lf 14630469667)) (node (lf 53328528777233) (lf 62127843434569) (lf 3522845) (lf 131955220676686)) (node (lf 15906250925) (lf 5973385241) (lf 3440993) (lf 15906250925))) (node (node (lf 900812294115631238) (lf 103916399648939) (lf 1908965) (lf 15369175064)) (node (lf 50029859676187) (lf 1646665) (lf 8389566579) (lf 13087653934)) (node (lf 1482925) (lf 132506252353737) (lf 3277107) (lf 131956025983066)) (node (lf 62125695688721) (lf 120960977617098) (lf 3408241) (lf 62125695688721))) (node (node (lf 3154370577) (lf 12685107357) (lf 59930565173323) (lf 15369207836)) (node (lf 120409073901723) (lf 50033081278475) (lf 14020102025498824900668) (lf 119859250413626)) (node (lf 3825606697) (lf 102158438020455122562727954) (lf 3293509) (lf 16912449637)) (node (lf 8855234388183685070992) (lf 68725987057693) (lf 3473785) (lf 8855234388183685070992))) (node (node (lf 14161207443) (lf 1540280) (lf 68726792478797) (lf 10604027934)) (node (lf 2214846487) (lf 7315628109) (lf 1056881) (lf 1876035)) (node (lf 102816082649227) (lf 48934106587207) (lf 3342675) (lf 102816082649227)) (node (lf 16443154611) (lf 9298154428528259072156) (lf 3506559) (lf 16443154611)))) (node (node (node (lf 319495) (lf 1515689) (lf 15101296856) (lf 86871619387416)) (node (lf 1253401) (lf 1876181) (lf 132506990739664) (lf 1876003)) (node (lf 417827) (lf 62128917192781) (lf 3522847) (lf 15033172054)) (node (lf 26941189349415) (lf 123709622493337) (lf 3342691) (lf 26941189349415))) (node (node (lf 614411) (lf 103366643826842) (lf 1612345848116297798) (lf 10201481240)) (node (lf 87421711769747) (lf 99135754527527676485877768) (lf 138554908639444) (lf 123156980039726)) (node (lf 1368103) (lf 8265082710607389065360) (lf 3359035) (lf 15369764960)) (node (lf 132503030849709) (lf 120410617757850) (lf 3506545) (lf 132503030849709))) (node (node (lf 3154370567) (lf 12685058205) (lf 1630362445917274154) (lf 10469916700)) (node (lf 8043492070650799079562) (lf 129206509478091) (lf 139104127525053) (lf 12483084346)) (node (lf 15637749927) (lf 6241820755) (lf 3342663) (lf 933990)) (node (lf 11289668610479358230546) (lf 123709890978005) (lf 3375485) (lf 11289668610479358230546))) (node (node (lf 46731190542357) (lf 1597507) (lf 139104396091627) (lf 131951999451166)) (node (lf 10671571094) (lf 14832771277) (lf 3187075) (lf 15705071722)) (node (lf 6862972516324592599178) (lf 52232641470535) (lf 3473751) (lf 6862972516324592599178)) (node (lf 16443220149) (lf 6510338127) (lf 86871082516496) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 1515671) (lf 6376054863) (lf 113259361976336)) (node (lf 47830836387863) (lf 1630403) (lf 139104127393965) (lf 12482723875)) (node (lf 18144022470673) (lf 114363102478534) (lf 3449251) (lf 16912449603)) (node (lf 4094042157) (lf 12617996332616565440534) (lf 3440987) (lf 4094042157))) (node (node (lf 11208417415) (lf 1531963) (lf 106993846205060452603936802) (lf 10201096216)) (node (lf 828746454143238280) (lf 56630687948871) (lf 64329148555347) (lf 16107462768)) (node (lf 1859747) (lf 123709085573321) (lf 3326245) (lf 16107044950)) (node (lf 96768768688294) (lf 51133398278171) (lf 3506535) (lf 96768768688294))) (node (node (lf 13624500363) (lf 33539064438813) (lf 62129454243913) (lf 95667980976156)) (node (lf 120407060603027) (lf 15638077641) (lf 1693423836420964440) (lf 131953073193006)) (node (lf 11745435815) (lf 63227757764691) (lf 3522875) (lf 138553498501216)) (node (lf 11879686289) (lf 68725718605901) (lf 3473779) (lf 11879686289))) (node (node (lf 114361021636748) (lf 9298010295745849426076) (lf 129758144315562) (lf 102265185058846)) (node (lf 121506572230805) (lf 129207314768011) (lf 1056863) (lf 13826023502)) (node (lf 15637749897) (lf 16443416787) (lf 3408207) (lf 16107061360)) (node (lf 837768498751226002) (lf 139103053766861) (lf 3506557) (lf 837768498751226002)))) (node (node (node (lf 1335435) (lf 101167016493206) (lf 53332555735073) (lf 15369109520)) (node (lf 87421443301523) (lf 11953940565911115726914) (lf 1974385) (lf 13825761358)) (node (lf 53328528793617) (lf 13893189830) (lf 3383707) (lf 123159127523406)) (node (lf 15906218155) (lf 53332287348761) (lf 3318163) (lf 15906218155))) (node (node (lf 13745036271623) (lf 11584834534455804051482) (lf 893029) (lf 119856968712216)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 1666395641519816754) (lf 16912769148)) (node (lf 1417385) (lf 132505178595473) (lf 3457327) (lf 15369715802)) (node (lf 11745444006) (lf 12765570287405265141786) (lf 3457387) (lf 11745444006))) (node (node (lf 3154255883) (lf 68723570745373) (lf 7584161833) (lf 10469687324)) (node (lf 120407194820755) (lf 1663051) (lf 2072701) (lf 13087752250)) (node (lf 1384489) (lf 63227757748243) (lf 3195205) (lf 16108003440)) (node (lf 16174686377) (lf 53332555767837) (lf 3408249) (lf 16174686377))) (node (node (lf 10134659219) (lf 12685090993) (lf 68727060930667) (lf 10603905054)) (node (lf 990895282651873420) (lf 6241755211) (lf 1056893) (lf 14631329882)) (node (lf 102816082665643) (lf 16443482325) (lf 3162451) (lf 102816082665643)) (node (lf 7852204085) (lf 139103322218701) (lf 3408255) (lf 7852204085)))) (node (node (node (lf 873787397950750854) (lf 1405154423310975000) (lf 106390194929471083827036192) (lf 9664610320)) (node (lf 10268893319) (lf 1679561) (lf 13577380161132188794928) (lf 14631067738)) (node (lf 53328528744465) (lf 62128917192783) (lf 3408159) (lf 13825359950)) (node (lf 12684992653) (lf 6510288969) (lf 3473761) (lf 12684992653))) (node (node (lf 900812294652502150) (lf 103916399648923) (lf 1941733) (lf 10201382936)) (node (lf 50029725442067) (lf 7047028807) (lf 7852679253) (lf 113261375242286)) (node (lf 1876141) (lf 123709085524113) (lf 3309875) (lf 14630666330)) (node (lf 62125695672337) (lf 990912328639266970) (lf 3441009) (lf 62125695672337))) (node (node (lf 5301854225) (lf 16980091067) (lf 59930565173291) (lf 10469818396)) (node (lf 120409073868947) (lf 99739700883462732043010058) (lf 14020102025498824769596) (lf 123157785346106)) (node (lf 7046897705) (lf 116562394103954) (lf 3342661) (lf 16913309820)) (node (lf 1466419) (lf 68725718556701) (lf 3506553) (lf 1466419))) (node (node (lf 12013756563) (lf 1540272) (lf 68726792478765) (lf 15369224222)) (node (lf 2080595991) (lf 14027432139) (lf 1056865) (lf 1876163)) (node (lf 129205167055019) (lf 48934106587159) (lf 3359063) (lf 129205167055019)) (node (lf 12685090997) (lf 9298167940976408625308) (lf 3539327) (lf 12685090997)))) (node (node (node (lf 581639) (lf 1515673) (lf 15101296848) (lf 10200834072)) (node (lf 31337759301653) (lf 1026937276964864194) (lf 132506990739632) (lf 835619)) (node (lf 811043) (lf 62128917192777) (lf 3178789) (lf 827478)) (node (lf 34637770743847) (lf 123709622395033) (lf 3359079) (lf 34637770743847))) (node (node (lf 5033517067) (lf 103366643761306) (lf 1612345848116297766) (lf 138548666662936)) (node (lf 87421711769739) (lf 14027399367) (lf 138554908639412) (lf 11677769774)) (node (lf 56628003282983) (lf 8855378520966094717072) (lf 3391803) (lf 15033221216)) (node (lf 11879702697) (lf 1810525) (lf 3539313) (lf 11879702697))) (node (node (lf 5301985311) (lf 16980091061) (lf 1630361895557480490) (lf 138548935098396)) (node (lf 8043618171440365453450) (lf 129207314784459) (lf 139104597410012) (lf 128655343566906)) (node (lf 12416589993) (lf 6241853525) (lf 3424585) (lf 16912449638)) (node (lf 11289920812058490978322) (lf 123709890977997) (lf 3391869) (lf 11289920812058490978322))) (node (node (lf 954862087250813074) (lf 581699) (lf 132507057873101) (lf 10604134430)) (node (lf 1302682) (lf 15906513101) (lf 3293443) (lf 16107044931)) (node (lf 8633859947400709554314) (lf 47834326425623) (lf 3490135) (lf 8633859947400709554314)) (node (lf 12416606375) (lf 6510338079) (lf 10939924496) (lf 12416606375))))) (node (node (node (node (lf 1335431) (lf 1466535) (lf 6376054815) (lf 9664380944)) (node (lf 47830433718279) (lf 1663171) (lf 8855504637150434525356) (lf 12483584058)) (node (lf 53328528793629) (lf 114363102478534) (lf 3482023) (lf 16913031292)) (node (lf 7315365933) (lf 1777753) (lf 3473755) (lf 7315365933))) (node (node (lf 13355901063) (lf 33539064487963) (lf 125359560868002) (lf 13087473688)) (node (lf 972878684850667668) (lf 47834057990151) (lf 64329148555315) (lf 933923)) (node (lf 10773348927599370633250) (lf 132505178595529) (lf 3162407) (lf 933974)) (node (lf 96768768688294) (lf 12765570287955625001034) (lf 3359083) (lf 96768768688294))) (node (node (lf 15944059559947) (lf 68723570860077) (lf 7047274569) (lf 102265050841116)) (node (lf 102814874558603) (lf 14027399305) (lf 1693423836420964408) (lf 11677876270)) (node (lf 11342766215) (lf 63227623530515) (lf 3350935) (lf 1876070)) (node (lf 16174686381) (lf 51133398229021) (lf 3506547) (lf 16174686381))) (node (node (lf 3422740499) (lf 4228341807) (lf 1062978719843958954) (lf 10603749406)) (node (lf 121508719730843) (lf 8043708269824413548682) (lf 1056831) (lf 704579)) (node (lf 1400875) (lf 14832836821) (lf 3440975) (lf 138554572243056)) (node (lf 1482805) (lf 139103053766813) (lf 3539325) (lf 1482805)))) (node (node (node (lf 1597579) (lf 1515577) (lf 106390194929471084095537232) (lf 9664512016)) (node (lf 10268893331) (lf 1646787) (lf 62129722695761) (lf 704547)) (node (lf 18143888220177) (lf 1712209) (lf 3522833) (lf 15369617486)) (node (lf 12685025453) (lf 5973401673) (lf 3375457) (lf 12685025453))) (node (node (lf 40133852274697) (lf 11584834534455803985946) (lf 958565) (lf 123155503644696)) (node (lf 17044376608787) (lf 113812943986823) (lf 1666395641519685682) (lf 102266258800686)) (node (lf 1482921) (lf 132506252353741) (lf 3522863) (lf 14630568026)) (node (lf 1450033) (lf 121510733373595) (lf 3285391) (lf 1450033))) (node (node (lf 5301739531) (lf 12685107381) (lf 132506789159081) (lf 119857237147676)) (node (lf 102815008776331) (lf 50033081294923) (lf 68727329366109) (lf 113262180548666)) (node (lf 3825541159) (lf 63228026183699) (lf 3227973) (lf 933989)) (node (lf 132503030800529) (lf 68725987057741) (lf 3424633) (lf 132503030800529))) (node (node (lf 10403094675) (lf 12617973936) (lf 62129722712141) (lf 119857371365406)) (node (lf 1302559) (lf 7315497035) (lf 8658067569) (lf 15033172035)) (node (lf 102815948431499) (lf 14832803989) (lf 3277139) (lf 102815948431499)) (node (lf 12416622771) (lf 123709890863261) (lf 3441023) (lf 12416622771)))) (node (node (node (lf 73735) (lf 1515701) (lf 106390194929469984315408416) (lf 138548129792016)) (node (lf 10671546515) (lf 1745097) (lf 13577380161131920359472) (lf 15033172003)) (node (lf 319523) (lf 53331750412305) (lf 3440927) (lf 138552290541646)) (node (lf 15906349229) (lf 6510288921) (lf 3490145) (lf 15906349229))) (node (node (lf 1138699) (lf 103916399583387) (lf 2007269) (lf 128653061865496)) (node (lf 50031738724379) (lf 5973352521) (lf 7852679221) (lf 11677646894)) (node (lf 1876149) (lf 132505178546321) (lf 3211577) (lf 138553095848026)) (node (lf 62125695639569) (lf 120960977617050) (lf 3457393) (lf 62125695639569))) (node (node (lf 5301985297) (lf 139100906021045) (lf 1630362445917470794) (lf 128653330300956)) (node (lf 120409073868939) (lf 99740291179273090748661770) (lf 14020102025498287898684) (lf 12483076154)) (node (lf 11879653543) (lf 1744981) (lf 3162439) (lf 15704342630)) (node (lf 63225878454323) (lf 68725718491165) (lf 3187075) (lf 63225878454323))) (node (node (lf 14161240211) (lf 1507504) (lf 68727060930637) (lf 10604036126)) (node (lf 86441664369572614550798358) (lf 14832738507) (lf 8657969249) (lf 835651)) (node (lf 129204361715851) (lf 52232775721031) (lf 3408215) (lf 129204361715851)) (node (lf 16443187381) (lf 6510338139) (lf 83572547584016) (lf 16443187381)))) (node (node (node (lf 4764917767) (lf 12416524441) (lf 15101264080) (lf 10939990040)) (node (lf 31337759301641) (lf 1630279) (lf 132506990543024) (lf 1335398)) (node (lf 1368227) (lf 62128917192721) (lf 3195173) (lf 1876054)) (node (lf 4228243495) (lf 119311240331416) (lf 3408231) (lf 4228243495))) (node (node (lf 10403029131) (lf 102816283967642) (lf 1612345848116068390) (lf 86871887822876)) (node (lf 102815008792731) (lf 14564270279) (lf 134705476960436) (lf 15369355310)) (node (lf 56628003266567) (lf 8855446076609772716176) (lf 3440955) (lf 128657893703776)) (node (lf 132503030849705) (lf 68725987057755) (lf 3359091) (lf 132503030849705))) (node (node (lf 1187857) (lf 12684992669) (lf 129758144512202) (lf 10603487262)) (node (lf 1286173) (lf 129207314800843) (lf 139104597409980) (lf 131953878499386)) (node (lf 11879653513) (lf 7852499029) (lf 3162443) (lf 131957099724906)) (node (lf 12550840499) (lf 139103322218715) (lf 3416479) (lf 12550840499))) (node (node (lf 954862087519248530) (lf 614467) (lf 139104127639725) (lf 138549069316126)) (node (lf 1302678) (lf 15906611405) (lf 3326211) (lf 16107724912)) (node (lf 8633913990596238000266) (lf 12617996333166656897094) (lf 3539287) (lf 8633913990596238000266)) (node (lf 12416606359) (lf 6376087639) (lf 95667175669776) (lf 12416606359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dae13e82830875 0x1db608b811d0879 0xc223b7c2c30539 0x14c3074771861e) (w 0x16762f5859c8ee7 0x18d23bac4430e79 0x1de62218777872e 0x1dee3a083970c71)) (q (w 0x8ea3bbc7770e79 0x17442e7477d815a 0x173c2e885b48eff 0x164a3c1c4970f03) (w 0x10543c2c5cf0ba2 0x13123c4c4c90f0f 0x17a4275478b8886 0x17ac2e5478d8a1a))) (q (q (w 0x1e462f5858e8f1f 0x163c3c9c5eb0bd1 0x1e5e20a879589d6 0x1e2c21d859d0b95) (w 0xc7c30747998886 0x1634291479b8eb2 0x1e7614681270aa6 0x172a3cfc5070b45)) (q (w 0x1e8627587938f26 0xb7c1d947a38f16 0x1e9e14f830c8f4b 0xc2c3d4c2f50edd) (w 0x1eb62f585b08f57 0x13ac24b87af8bd2 0x1ece285851a8f63 0x1e2a3dac1750359)))) (q (q (q (w 0xc3c18547b78f06 0x1ccc1e086588f73 0x1ef62f984ea8f77 0x146c275850b0be9) (w 0x1efe14f830a8a37 0x1f0607f807101f9 0x10523e1c09101fd 0x1c623e2c31f022a)) (q (w 0x1caa3e3c3f707f2 0x1f1e3e3871b07fe 0x14c23d5c7ab0619 0x1e0424945318bae) (w 0x13b423684430996 0x1f2e0dd81a88f93 0x126a3bec2410ef9 0xd843d447cd88f6))) (q (q (w 0xee41db841b083a 0x162c2e4854e8f9f 0x16421ecc3d9051a 0x107a2a7c5dd0bbe) (w 0x1a4400a458b8652 0x16642cb45c98dd2 0x15a62dc85688fa3 0x15aa3e9c1cd04ed)) (q (w 0xffc337456b8b32 0x16062f585808fab 0x177c29e47d78b1e 0x1bb434a80148fb3) (w 0x1f6e2c085da8d2b 0x1f7635687070029 0x1f7e34c86f10029 0x1a1e36686870029))))) (q (q (q (q (w 0xfa43f0c3250539 0x1f8e20d841f07da 0x13aa3f0c3dd0fc1 0xc8420e45ef8bde) (w 0xe6c3f2c29d07da 0xa723f3c7e3073a 0x9d23f4c3ed07d2 0x98427187eb8326)) (q (w 0xf9416c83b88fdb 0x100420287188fdf 0x14b6283852c8fe3 0x1fce1fd84050e35) (w 0x1ca23fac3210539 0x1c223fbc67f080e 0x3623fcc66b080e 0x19b23fdc00f0026))) (q (q (w 0x10263fc8409080a 0xeca3fcc0d10029 0x13723fec2870512 0x15e23ffc435086e) (w 0x145e28b85798ba2 0x172c2bac5eb0ae9 0x12fc17e84dc9003 0x16e42f84803853a)) (q (w 0x87404980a4900b 0x14be285852e900f 0x202613081b904e9 0x17721f2c3e50539) (w 0x142428c480b8bbe 0x93c0de81388a13 0x1b4438f86910d6e 0x33c07e4519831e)))) (q (q (q (w 0x1b240dc8138901b 0x1f3a407c7550d5a 0x6f436448118ffe 0x1a4409c480f901e) (w 0x152c14648138e3e 0x10d421b84de902b 0x1d543568138902f 0x206613082748d5b)) (q (w 0x149240dc20b0359 0xee2280c1270a02 0x1cc1db452585c2 0x32c04680fa903b) (w 0x101c1fc8670903f 0x9c40c482389043 0xfe4368482384a2 0x32c34a48258daa))) (q (q (w 0xe0a413c0d3019e 0x33407d48298af2 0x160e2ef85829057 0x20be1d4882d8aee) (w 0x1d9a418c4ed0cfd 0x15ea419c7170652 0x20d61c1843f0f3e 0x98441bc1c704e9)) (q (w 0xdbc074807e9073 0x101c35b40e983f2 0xa14158483b8cc6 0x19d4203871e8563) (w 0x3a603680e8907b 0x20fe05580a90836 0x210633182690d5d 0x210413582670cc9)))))) (q (q (q (q (q (w 0x1bc071807e9083 0x20fc07d836b03f2 0x8741398093100e 0x1f563ea866c86d7) (w 0x1f5420384030e31 0x20fe17083b28fab 0x210e33484070dd1 0x1a0e34186b30029)) (q (w 0x1bc1b780e500fd 0x1b94346801481cb 0x1c6c1fe866c8d1b 0x108c33c43fd9042) (w 0x47c0a548218cfa 0x127416284508297 0x6f40d54845893e 0x2c432a4847828a))) (q (q (w 0x17ca424c6db0cee 0x13d43a045f38b32 0x77c11c484b89e6 0xb24250484d849e) (w 0x141c2db484f8586 0x21461c586b68b6f 0x19443a283c90e55 0x62c0cb846490a7)) (q (w 0x10d417e848a90ab 0x21662f585a690af 0x2343fc485b8b96 0x23607f80fd0122) (w 0x8ba102c20501fd 0x19443fcc24902d6 0x2b406980c10daa 0x17442e1485d89d2)))) (q (q (q (w 0x124c3d685a690bf 0x1d02430c4590f5b 0x218e235846d093a 0x176a2dfc5eb0b7d) (w 0x16c22f5c45710b2 0x3041fa48658b7e 0xa4414987fd0776 0x9921fac2870512)) (q (w 0x172c265486783ea 0x135428285e090d3 0x34c07e45cf8b9e 0x21b621a848890d7) (w 0xc8e250849d0646 0x1732437c20507f9 0x5b40d448719016 0x21d62eb84f890e7))) (q (q (w 0x21de09380010a3a 0x170243cc4b50991 0x12cc394487b8bbe 0x17042ef859e90fb) (w 0xb2e16580328b83 0x83243fc4b30cfd 0x2440c13b03aa 0xac227cc4fb09f2)) (q (w 0x13ee1868309057a 0x52441c00305c2 0x3f2442c099012e 0x6e40bf48878182) (w 0x116a444c1ab035a 0xeec28682cd0b4e 0x222e26b80730bb6 0x16ca446c0fd07f9))))) (q (q (q (q (w 0x70c250488f9016 0xc3c39284410d6e 0x105c3c584c502d6 0x14ec2c885cd045e) (w 0x176c2ee850d0a06 0x1c84259839709aa 0x34c41282490e4e 0xf4c088888d015a)) (q (w 0x1ca4046862b0c9a 0x139438d87230d22 0xff444383f509d2 0x218c445408d8f8e) (w 0x4e4012815b0fbe 0x5fc069824f0202 0x9c40b3818b1106 0x1f1c27281ab0352))) (q (q (w 0x1cfc39d869907fa 0x124a20bc7f30e1a 0x177428185b30eea 0x70c3a0846d09ae) (w 0x1cfc2728417035e 0x14ee1208272882f 0x16ce066881d0201 0x9dc0d6818f02fd)) (q (w 0x34c07f802504e6 0xef42d987df01fa 0x1fcc3868883082e 0xff41fc86990f8e) (w 0xfe43a2886f0a76 0x22042564025811a 0x141429585c30342 0x14f429f816b0a06)))) (q (q (q (w 0x108c069885d0daa 0x1d0c39e81010966 0xff43e384e90132 0x40406687de882f) (w 0x220c0d78885082e 0x1fcc1fc870d0d32 0x1aec13b87c707fa 0xfe43a2873f004a)) (q (w 0x1f1c1fa886f011a 0x220c442402587fa 0x47c09081ac811b 0x99413844179112) (w 0x4b409781cd0a07 0x142e28585448a0b 0xd52295c4b309a9 0xd8c07d853d80e6))) (q (q (w 0x34c29fc3bb0772 0x1ba438486d105be 0xfe41fd80250f8e 0x204080454587fa) (w 0x6ac0e188568b87 0x5ec2e481490612 0x15141128041019a 0x484213845f031a)) (q (w 0xfd438482df0e3e 0x1f1c1fc83fb07fa 0x25c0804545804a 0xb7c2a2853e903b) (w 0x943e383f50e12 0x14fe1fe83f907f6 0x1c2416f842708d1 0xfec012871f0d22))))))) (q (q (q (q (q (q (w 0xff41fa853f07f2 0x494218842687eb 0x15161e984d08a7f 0x11a21fac3f50f8d) (w 0x134a42ec0410086 0xb7c186486388d6 0x9c3f9870d10df 0x33406887df004a)) (q (w 0xff407f83f50f8e 0xee41b1853c9103 0x1f1c1fa86f10776 0x14f644083fd0202) (w 0x14f416f87f30e19 0x9601283f50f8e 0xfd638683f90e11 0x14f63f987c705be))) (q (q (w 0x1bc618f81b3092d 0x6a2440c4b109b9 0x95411c488382ea 0x222602080fc910b) (w 0xfd21f1c3e307c9 0xfe43ef43e58fe6 0xf921fac0270b92 0x34406683f5061a)) (q (w 0x14f41fe80fd01fe 0xda425f453d8f8e 0x222e0e1867a8fe7 0x22020f9c1f309c1) (w 0x182a446c4ab08d6 0x3541db489180a6 0x16e62dc85ac9127 0x7ec26e48958a82)))) (q (q (q (w 0x64c0d4489789c6 0x63c0d44899831a 0x1040d6489b8316 0x12fa44fc417113b) (w 0x11ac26e48a183f6 0x16a62ef85a89147 0xee406883f501fd 0xf9418683fd0b66)) (q (w 0x225422c48a58f8e 0x229244ac16b045e 0x1f1c012871f07c6 0xc3418482bd050a) (w 0x108c44a48a587ca 0x11ac44f873d0d76 0x138426e80290482 0x34c1b28015104a))) (q (q (w 0xee41aa80ad01a2 0xf8c3a183b30b66 0xfe434c873b0e7e 0xc2414282bd114a) (w 0x14f401284e9061a 0xa61f287c707fa 0x16cc1fa80ff07f9 0x1f1c1f282e107fa)) (q (w 0x95427043f58052 0x34c1db835506ca 0x23408048958b66 0x141c2a0822f015a) (w 0x1aec0b5845b0b5a 0x5fc24384990352 0x1374120846b032e 0xff401284e909c2))))) (q (q (q (q (w 0xb8416c82cd050e 0x1cec34c87c70052 0xfd4185853d0e7e 0xd520bfc82507ca) (w 0x86c138450786ca 0x120c26c84990272 0x136639d8699004a 0x56c0b2808d0055)) (q (w 0x98409c81cd093a 0x12e439d84d909c6 0xfd4185889502fe 0xb8434c85b3002a) (w 0x1f1c1f28029050e 0xae1fc802507fa 0x18a0b2c2610049 0x12c09c80310396))) (q (q (w 0x5439d82d902ca 0xb8434c83fd0b66 0xa414387c707ca 0x16c43ba84908063) (w 0x5ac22d85a70a1a 0x11ac24388990d76 0xcfc3a0803109c6 0x139414b84b90056)) (q (w 0xc3c39f873b059a 0x141c1db80c1104a 0xfd4185889502fe 0x9429e83e505b2) (w 0xa414385b307f2 0x12fa015c3fd0f8e 0xa416c84870266 0x14f439d83e50f8e)))) (q (q (q (w 0xc445084e28063 0x5fc015829d064e 0x941fa830b112a 0xa416c828707fa) (w 0xfe439d87c707ca 0xae1d780fc804b 0x1f1c1fe8029004a 0xc6193830a804b)) (q (w 0x1172025c499090d 0x2341fe41658846 0x1f1c1f28029050e 0xff407f80250d22) (w 0xa6285822a804b 0xeea046c36d09c5 0x15b20bfc2870512 0x175c2af422b8bae))) (q (q (w 0xb5614682d50a96 0x1f82193c4b30e2d 0x106c20f833f87b6 0xfd61ef887e87cb) (w 0x12521fec46d09ad 0x17442d044d988da 0x14f61ee829c8a1b 0x158a2a0c3670539)) (q (w 0x584228455f8f1e 0xa720b0c49b093e 0xf6c29e4563857e 0x16861c884c88adb) (w 0xc222d3c88d08ad 0x5dc0d645ad8086 0x1a6615f830a8d23 0xc943fa478f883e)))))) (q (q (q (q (q (w 0x1f86142830c8f8f 0x1fae42b81970fd5 0x1fd634a83ff0b91 0x187e313861f0029) (w 0x9d23f0c2870fc1 0x152a412c27703ea 0x152e146800110ea 0x1ec03c802f005a)) (q (w 0xb608780a10146 0xa72017c1290029 0x34407e40798666 0x107c17d841a80f7) (w 0xa5414c839f0143 0x1c2c1ff87088147 0x10142e441298fe2 0x63c13947f18d1a))) (q (q (w 0xb0c20d485784ee 0xda426e4875883a 0x1ad420286b6911b 0x1adc1ff86b8912b) (w 0x18ac1ff862c9133 0x229618f84149143 0xc12453c5990b75 0xf7c27048a985be)) (q (w 0x101c04280f69157 0x22be198841c915b 0x1e4e27587930991 0x1e5420848b18966) (w 0x22d62c185ec9167 0x152a45bc4eb074e 0xba2167c2cf05a6 0xb4e1db83b30086)))) (q (q (q (w 0x115a174c2ff0911 0x9a407b448988da 0xd0c2a548b98172 0xe6c14e434b8696) (w 0xcbc03c48bb873a 0x126c0c982e880f3 0x2c407b42e98942 0x132a45fc269117b)) (q (w 0x1e1e22183970f0e 0x23062fb81050c31 0x1f5e1d487d70821 0x12422cbc8a70b2d) (w 0x3f2222c445063a 0xf0432248a7817e 0x231628d80f69187 0x9da463c3970821))) (q (q (w 0x55c0a548c98396 0x233613182729197 0x17ce27585f30af9 0x177c2f6c5ed09d5) (w 0x177e26885dd8bba 0x9ca467c3bf1165 0x155414648d184a6 0x13ac40285a28aab)) (q (w 0x168e36284430876 0x103a402c3290611 0x15f22f4c5e90f22 0xc3c20f457d8b32) (w 0x234e28585f48f23 0x124246ac4eb0462 0x1b14221878b0f02 0x3f433148d78d82))))) (q (q (q (q (w 0x236e107827691b3 0x191246ec0fb0cc5 0xc3c24848df8492 0x238e059866291c3) (w 0x198a472c2490459 0x58c13b48e781fe 0x10720b1c1cd0942 0xe1c20d48e9861e)) (q (w 0x1ebe3d784ea91d7 0x10ea476c2551081 0x126413b48ef8886 0x124444784d091e3) (w 0x23d6171830891e7 0xa743e382db0611 0xb741ee83b285b7 0x23e604080fe91ef))) (q (q (w 0xa32183c29f060d 0x17c427545538aa6 0x17a62f484ea8be3 0x13aa2c4c5990b11) (w 0x1e8c362459991a6 0x168e2d186c091a7 0xb9a469c8d30d81 0xb9e230845f008a)) (q (w 0x8b247dc09301fd 0xf6c35d45998b32 0x1adc44c83f90f4a 0x23f63ca841287f3) (w 0xea247fc0ad0751 0x107a45ac4eb116a 0x1272480c41d06ce 0xbd420e49038882)))) (q (q (q (w 0x22541fc82da920b 0xfe635986bf004a 0xdfa483c2a50605 0xa2c29f48019002) (w 0x79609181e48a7f 0x12fa25dc4370975 0x4840bd44bf886e 0x5f6090817c82f7)) (q (w 0x12f21aac28906a9 0x10d424344bd886e 0x1ea614387a8890f 0x1142245c4350915) (w 0xa2428344518866 0x10de21b87f28a0f 0x1e2a213c125084d 0x9fc16b478b89e6))) (q (q (w 0x77608d81dc85af 0x5020edc11b03b5 0xa041a94141822e 0xd46140835086a7) (w 0xab20a1c1170285 0x9f415542ad84fa 0x47608e84248557 0x22e2025c4350095)) (q (w 0x13dc3e244258806 0x1e6627987988f8b 0xb3a3f9c4f71149 0xfdc467427f84fe) (w 0xd2e140834a859f 0x1e1a1fbc3f70fad 0x1ffc401478789ea 0x200e08484248faf)))))))) (q (q (q (q (q (q (q (w 0x227ec4fd0001 0x1474093400189fe 0x147628f812689ff 0x49a28fc521024d) (w 0x153414641278a46 0xa362a8828c8a43 0x13aa15dc55d0575 0x174415d44eb8bea)) (q (w 0x143e2a4850e8577 0x144a288c5490a21 0x175c2ab45138a92 0x149e2eb85268a47) (w 0x148228ec5d90a39 0x16bc29445218bb2 0x15262d785608a53 0xa3228fc5af0a3d))) (q (q (w 0x16342b8428d8b5e 0x13f62c684fc8a9b 0x14e22a8c58d0aa5 0x151c00045398a8e) (w 0x47e08f80148003 0x52095c12b0029 0x48400a4125824a 0x48e09180148243)) (q (w 0x522a3c6890029 0x1a7c00a45538cc2 0x157635480148aaf 0x522b0c6a50029) (w 0x1a8400a45718c86 0x562fe80148b1b 0x4e2003c0070271 0x4409c400d801a)))) (q (q (q (w 0x4e634581388023 0x47621482830239 0x492141c28b084d 0x9ec2a341258516) (w 0x4e637a813884f7 0x154a025c2fd0095 0x1be42ab44278cd2 0x151e381855c8853)) (q (w 0x15c22a9c6ff0ac1 0x1bec2c645578c92 0x5630180148abb 0xb3a2b0c2670ff1) (w 0xe242a842cf89e2 0x20043c54571871e 0x16be16889068b1b 0x160c2b245d18d6a))) (q (q (w 0xc3c19485d08acb 0x4b422884a08ba3 0x5842ebc86d0326 0x17d605b88e48bb3) (w 0x48e00680070245 0x17b22fec3bd0839 0xb4445b46038b06 0x198615b879c8c87)) (q (w 0x1e72344c8710f15 0x14d2345c4470892 0x237c26a454d8a9a 0x1a86020817c8d3f) (w 0x36e11d804101b5 0x1a9626a877d0751 0x1e342f685db0b06 0x1bd63d784948d53))))) (q (q (q (q (w 0x134c1d6822908b5 0x17b42ed85830b52 0xb6418442298f1a 0x1be627986c488b7) (w 0x1bee1d580ad01f9 0x126c250819310d9 0x12242dc85f08efb 0x121a3d7c6c30d8a)) (q (w 0xeaa3fcc4e1032e 0x2f407e48018fb6 0x22de12f8274914b 0xeac1d683c50695) (w 0x13c33180fd015a 0x17fc15382a100aa 0x107418783390606 0xc22027c6810d7a))) (q (q (w 0xfbc45742a185ee 0xf1644784d28697 0x3400880070d05 0x88c11081c71173) (w 0x233e35f827304ea 0x22b246fc0ad0b85 0x11b436248e58166 0x242612a84e2920f)) (q (w 0xeda37ac46d0de9 0x242e1c080ad0682 0x107228dc51b1159 0x90413a490d8652) (w 0x176c24b84d5035e 0x161e2c385810b6e 0x1bee22f82cd0df5 0x1ae437d88e30755)))) (q (q (q (w 0x161c1fc845f059a 0xfac32283630fd6 0x23cc23686c30a7e 0x1b141de83db061e) (w 0x1afc14e83e90d92 0x12cc36284430d66 0xa741f486c90d8e 0xfe636086b30d7e)) (q (w 0x1adc1c8821d0c41 0x1784107877f0992 0x11ac24c84d104ee 0x1b1c25986b305ce) (w 0xe9a2c3c3290a7e 0x10041a485d10aca 0x1adc19486b505a2 0x1b1c1de85870d86))) (q (q (w 0xfe436083e90d92 0x1afc14e83db0d72 0x202c2cf43f98d66 0x1afc480829c8acb) (w 0x1f6c1d445878d66 0xea441683808b3f 0x1bee1a48391010a 0x13521fcc3f90b0d)) (q (w 0x167c26a45878bba 0x161a3edc249016e 0x114c26848e38492 0x16fc40583a70956) (w 0x12cc2e585cd0b02 0x17d425483a888a7 0x75425744a989aa 0x17d62f686a910f6)))))) (q (q (q (q (q (w 0x13840fb815d1171 0x23b43f6827304ea 0x25c34146a98d7e 0x11ac22f48f38132) (w 0x24460c6848a921f 0xeb2489c45f08d2 0xfe420d49158b06 0x13742358490922f)) (q (w 0x12cc2bd86c90b6e 0x110c152858d06fe 0x12cc23688d69233 0x246e47c838091af) (w 0xe04040808511cd 0x1b043c585cb0aea 0x246a473c6c50966 0x110c24885b10aea))) (q (q (w 0x1aa426e846b0d82 0xd2436288e70d92 0x21c43b48e7861e 0x113401e818300ce) (w 0x8bc11683ad0702 0x160c2be84950922 0x17b43de85b10fb2 0x191435780b70f1a)) (q (w 0x1ac435e826304aa 0x1b2425b86c50d02 0x9041a488d30966 0x1b2427084dd08d6) (w 0xc3c47388d30966 0xda41c383f91202 0x245c35b839b0c42 0x1b1c35986bf053a)))) (q (q (q (w 0x173e2e784c891cf 0x1b0c10788f105cd 0x15a42e585d10992 0xa941bf857b0aea) (w 0x1afc35982830d82 0xb9e19486b50742 0x137424c820504ed 0xb9c25986c90d52)) (q (w 0xda41c383f91202 0x1afc14e86b70692 0x17b22e8c6c70d66 0x1abc16880b7122a) (w 0x98c12a86c30c8a 0x1b2426e84e108f6 0xca417386b50966 0xda41c383f91202))) (q (q (w 0x1afc14e86b70692 0x245c2e886c70d66 0x235c36242e791ce 0x1e2c2af83028ba3) (w 0xb3435a86c1054a 0x1744361455f8766 0x1b14259855f0f4a 0x26407f455f861e)) (q (w 0x235e06686830ba3 0x10742af86c90d52 0x10c35b83870d8e 0x245c1b083b70766) (w 0xfe435986bf053a 0x1e2c42d84888abf 0x1ae2354c4b30846 0x20a22afc2e70abe))))) (q (q (q (q (w 0xc0c3318567010a 0xecc1db82cd01a6 0x159c46b88408acf 0xc3c19486b5054a) (w 0xecc02186c1083a 0x1efc1c14567876e 0x159c31047bf8af2 0xe1c1b0839b0d6e)) (q (w 0x1afc14e855f0836 0xb9c35c83f90d66 0x159e3d3837e8abf 0x234a1d8c3b10611) (w 0x7443b47a78966 0x7640eb81830072 0x8b41178303089a 0x142c2b58491092a))) (q (q (w 0x1e3427587bd0b62 0x90412a846b0d5e 0x1e9c36488ab09ba 0x1b1434086b10d7a) (w 0xecc16686b511d2 0x22b200ec3b7015a 0x235c33141838212 0x107419585ff0306)) (q (w 0x2b400e84eb0f66 0xe1c1d983b70086 0x8b615286c0803b 0xc3c3de856b0606) (w 0xecc16686b5083a 0x188400e890d1053 0xd841cd83690d6e 0xb9c35c855f122e)))) (q (q (q (w 0xfe435986bf053a 0x174441d401d8d8e 0xedc41f80cd0d06 0xd8444c883b112a) (w 0x1afc14e801d0836 0x1f6a00ec3f90d66 0x15e448d42e78792 0x11dc3ce43f98b0a)) (q (w 0x6bc24b447988f2 0x157e10784c304ee 0x9dc139818f03a5 0x172c2af84ca8fb7) (w 0x157e2e584c50b62 0x1a0e06880cd0d05 0x20fe0e3825104e9 0xab6000855b0559))) (q (q (w 0x244a2adc7f909b9 0x2dc25447f985be 0x233c48344a98792 0x1084120845f0d86) (w 0x176c25584d109aa 0x18842c2858110be 0x2cc25986fb0752 0xfbc3f486450d92)) (q (w 0x1acc1de82ff05ee 0x1b1c1a4801d0d7e 0x2cc1e483a890b7 0x226644b87d6912b) (w 0x7246bc1fb097d 0x87413940a18142 0x2104478c25311cf 0x57c0e940ef81de))))))) (q (q (q (q (q (q (w 0x8741398277031e 0x162447f491386d6 0x12ac04885c701f6 0x119421081790242) (w 0x1342048c6b308be 0x11042f282e9120e 0x114c1d384c50b12 0x207c04886c305a2)) (q (w 0x216c17386630d5e 0x1afc35b80a30692 0xef436384b3099a 0x191417d82f705fe) (w 0x1b02048c01d07de 0xe1c35b83491232 0x107419786c5061e 0x1b1c26684bb0122))) (q (q (w 0x2461c3801d0532 0xfb420e82fd1131 0xa6435980910d92 0x28435c86b5003a) (w 0xfb629d84d48123 0x126c22087a10989 0x138a210c4b308fa 0x152a229c4dd11ae)) (q (w 0x1afc45c44bb854e 0x179618a85e88b8f 0xd24116c22d06fd 0x1ad42f785790d6e) (w 0x171a2f4c6b90d8e 0x207e12e82770446 0x17a635d88510bd1 0x171a42dc3671119)))) (q (q (q (w 0x114a0e7c1cf0392 0x54c263488d90b6 0x134244cc44d092e 0xc042f448b988da) (w 0x9d22f4c3a10816 0x191413188d783a2 0x23fe08a81110bfe 0x171a483c29708a5)) (q (w 0x127248ac2230442 0xb4a162c49f058a 0xc04359847b0902 0x54400b8140922f) (w 0xc4422382bb087e 0x1ac435e8529051a 0x83c29d40178a1a 0xd4c25988b109a6))) (q (q (w 0x1b241e780170ade 0xef435c846b122e 0xd6c1a085ed1016 0x15e41bf838300d2) (w 0xc0a0a0c2a50bde 0xcea0a8c2f105da 0xa6424d849d039e 0x13142208453052e)) (q (w 0x138c26e84b103f6 0xec0288000839f 0xc3c19b83030bfe 0x14634086b10936) (w 0x7ee35f830f02c1 0xc0c01d80190001 0x6402881fa8033 0x21441c1837f00d2))))) (q (q (q (q (w 0x1ac434086b7054a 0x131422084470aaa 0xd4c0e786c90966 0x5040a880170ade) (w 0xdfc1c1835b00d2 0x1ef42bc877f0ad6 0x1ac435e82a50bde 0xef42f4840b0602)) (q (w 0x233a00bc8510d6e 0x44c2ff81d1103e 0x3e201dc8ff0c42 0x20407986630182) (w 0x642b940518702 0xdfc1c1806906a6 0x1a644386628033 0x3ce26e836508a5))) (q (q (w 0x171a00bc0170d81 0x9dc07cc25d0396 0x44c2ff87ed04e6 0xdfc25280188283) (w 0x1b04152878b0b46 0x1adc2f486810d62 0x1dfc2bc831510a2 0x1b143de856b0bde)) (q (w 0x1443224019802e 0x105400c83cd06b6 0x17bc3de85790fa2 0x214400b86c5062a) (w 0x5e2f486b90d6e 0x12b4255806b06a1 0x1460e882768033 0x4440a089150c41)))) (q (q (q (w 0xbcc17684568283 0x9040e8827882a3 0x22c425984d5041e 0xb4c1a0822c83f7) (w 0x1b240e7847b0902 0x103c18b85ff03f6 0x15e43bf880b0fa2 0x1acc2f785ed0f7a)) (q (w 0x17a435c840b0602 0x5c2f286c50d6e 0xec0e48818839f 0x7ec36483e70c8a) (w 0x1f4420783170bfe 0x17b43de88b31016 0x1b142f486b9039e 0x5e36380170bca))) (q (q (w 0xee26a854f0821 0x5a0e4c4b31171 0x95411e401790a2 0x7ee12e84de839f) (w 0x8b616182c90f99 0x9e61dc807706a9 0xa641ee82dd11ee 0x1aec41486b68577)) (q (w 0x191216ec301002e 0x12cc1de83e111c6 0x1f3a176c0170d76 0x5c35d86bf0d66) (w 0xb74181c35500ee 0x7414b82ed05bb 0x1b1c00b86bb0576 0xe1c21042bb8d92)))))) (q (q (q (q (q (w 0x1aec00e832f0142 0xc0404840a1802e 0x1072176c0170d76 0x21d4176431180f2) (w 0x1352176c0170d76 0x202c25783a9044e 0x17bc2f6885f0b06 0x1ae41a482ed077a)) (q (w 0x1b1c25986b70576 0xa6418842278d92 0x1aec15dc6bf0d66 0xa5c18142ed802e) (w 0x1acc176801d05a6 0xbb600b86bb0602 0x31414c83550765 0x10743e7801d05ea))) (q (q (w 0x134c124864510ea 0x1acc17686c508da 0x202c36384b30d7e 0x5c35d86c30bda) (w 0xef41f0869e818b 0x12cc00b86bb018a 0x3162f6880b0d8e 0xef4236804f0d89)) (q (w 0xd2416886430452 0x160c2b580c50d72 0x89c36185ed0f7a 0x12cc35b80170d76) (w 0x1df2027c6c90d8e 0x13c35740c58592 0x1afc3598310809f 0x31420f4227852e)))) (q (q (q (w 0x28605086c6818b 0x190a114c2bb0039 0xef41ee86b90692 0x7405086c30452) (w 0x1b1c35b80170d76 0x8a614b82dc8143 0xebc11d81df0b8d 0x117c16281c7039a)) (q (w 0x1354268824108d6 0xef429f85ed1016 0x28436384b30452 0x1aea15dc04f0d92) (w 0x17d2113c017044e 0x1ae41a48227077a 0x1b1c25986b70576 0xaee364804f0142))) (q (q (w 0x9cc1c3820f0f25 0xef426a8241083e 0xccc36384b30452 0x1b2405080170d76) (w 0x89a114c5ed1016 0x1ae41a48643077a 0x28415d86c30452 0x28636386b70d92)) (q (w 0xd52113c2a506fd 0xbd41d983b901aa 0x7414c83dd083a 0x5c35d83010122) (w 0xe1c3d34091809e 0x234a114c6c9083e 0x92c23b81270ae2 0x13542688645030e))))) (q (q (q (q (w 0x226443a83bd07c2 0x1ac435e8229061e 0x1dfc36286b70d02 0x16dc2f6880b0bde) (w 0x1b2436384b30be2 0x21d41de86a4830f 0x1ae41a484af03aa 0x5c35d8091030e)) (q (w 0x17bc42f804f0d6e 0x2842f6880b0b06 0x13e36486c70966 0x11a422f81710915) (w 0x2a407480aa8123 0xa6422940a184e6 0x21d420e801d05fa 0xe24153827e81d3))) (q (q (w 0x3ec0408381070a 0x2b405980b50cc6 0x15e42c183a9074e 0x1af41a485ef0bda) (w 0x1ae435b82b30d02 0x1fa41f883df0c8a 0x1afc35980e9077a 0x1b1c00b86bb009e)) (q (w 0x2ac036807e802f 0xbfc488404f8152 0x192036c45f08d2 0x30446c40b5832a) (w 0xb342d340e98c8a 0x61e1db83b90682 0x1dba0a0c7ed0281 0xeca153c36705f6)))) (q (q (q (w 0x2154271427984f2 0x96427142b388fe 0x217c25542bb88fe 0x1ea420e42c58bde) (w 0xa6400e42dd84f2 0xd2411342ed852e 0xbd617d829c844f 0x9c217dc48309bd)) (q (w 0xb34183430384a2 0xcde12484a8860f 0x16041bf8307074d 0xa6413c43078aea) (w 0xc22036c7f900da 0xd8413c433b85be 0x2b446e43518f4a 0xe041d4808101e2))) (q (q (w 0x198a078c57d0b12 0x3a6085811101d2 0x1e9216ac03d05a9 0x3c4459435386c2) (w 0x5ea078c3490f7a 0x11fc26f43a7831a 0xdb41b287a487cf 0xc7c08984128843)) (q (w 0x1b616f806c888f 0xd4a252c5970929 0xd042b3435386ce 0xec41dc44a98f4a) (w 0x12a2257c2df0f4a 0x1e1420844a985be 0x148629085588a53 0x3e229dc25d0b8d))))))))) (q (q (q (q (q (q (q (q (w 0x3e613b8273038a 0x1dc229dc2610a75 0x1ae4207854f85be 0x1ad43c680f10b1e) (w 0xd241834559802e 0x1adc2ac86c6860f 0x3e22acc6bb10a2 0x245407c4567841e)) (q (w 0x12dc093818101f3 0x132c2648551089a 0x1b242ff856710f2 0x188418f831b063a) (w 0x1ae4074840f0392 0x22cc2c785cb0bb6 0x1af4362878d01e2 0x3c636186810d62))) (q (q (w 0x22c42ed820f07d9 0x1b1c36484b30f1a 0x233c0b1853a87db 0x103c47f830f0c42) (w 0x3c41f687950822 0x214435b86c70ab2 0x95413940f18d76 0xb06160830a87db)) (q (w 0xaaa2a0c2f70a81 0x126a010c43d0042 0x216c14e455985f2 0x3f2116c47b045a) (w 0x15ae18685678086 0x1df22b7c2f90bad 0x15bc0b045598ab2 0x191413188ce8adf)))) (q (q (q (w 0x15c647f86210226 0x16dc22c844505a9 0x17b42f887af0b52 0x5c35886bd0846) (w 0xb5636186c508da 0x1df2222c38b0829 0xa7c16c843b0882 0x1ee216cc30b0612)) (q (w 0x14fc0364573853e 0x163c2ba84a88b47 0x12bc18786bb082a 0x5c35a80f1077a) (w 0x1ae435b88510953 0x169e35d80f1077e 0x10ec27c82b91029 0x2314045837d0072))) (q (q (w 0x1ac1a083b7015a 0x115c26784ad0956 0xc3c18482cd08ba 0x16a443d850d082a) (w 0x1e342f685ef0b1e 0x1ac435e86c10846 0xf3c1e583bd0d02 0x1aec07883bf0d72)) (q (w 0x1adc36180170d6a 0xe2c36386c90b4e 0xe0201cc6bb0d6e 0x3043de857d0b86) (w 0xedc1a086b70d72 0x198c35c83bd0182 0xefc1e986450072 0x214435d86c901e2))))) (q (q (q (q (w 0x15cc1bf40398d76 0x1ef42c7857d082a 0x1aec00b86b50f1a 0x1ae436386b70692) (w 0xa6424084528183 0x1adc1c580c08573 0x126c36240c18d76 0xa7c21d8441091e)) (q (w 0x115c187830b08d6 0x163c2d4850d082a 0x108c3c685ed0bde 0xecc3d282cd0d86) (w 0x1ad407883bd0d76 0x1b1c36080c1002e 0x61c18783b086fb 0x163c2d4887b082a))) (q (q (w 0x1b0c211878d0bda 0x30425486b68763 0xef435d837d0762 0x1ad4060803901e2) (w 0xdf636386c1002e 0x5ec11b850709c1 0xee4234885d00ee 0xef43d282df0566)) (q (w 0xe406080170d6a 0x10ea01cc0f10a7e 0x8ac00c84c10042 0x1af41ca88150a46) (w 0x14340a8838b0d62 0x17b42f785a910f6 0x1aec01c86c30846 0x1b0406080170742)))) (q (q (q (w 0x3c41be835d0d8e 0xe614c84868043 0xc7c3f98597092d 0x58c12f85c68183) (w 0x1a20a8c8cf04b6 0x143416c4163821a 0x1b0416a84230bde 0xf2c1de84af0d86)) (q (w 0xefc35c86c7079e 0x1ad435d80f10d92 0x168c16a422b802e 0x17fc115832d0d82) (w 0x8400b86b502c6 0xefc35c83cf0796 0x3c436483d30c8a 0x17fa115c6c70d76))) (q (q (w 0xd241c0416382c6 0x18843f680f88567 0xb561a4837e81f3 0x6bc16cc443092d) (w 0x1e342d8826304ea 0x8ac010840d0d82 0x3c435c83c10c8a 0x132a1aec6c50d76)) (q (w 0x544310437d8f42 0x19141ae832d11fe 0x3c411586b90782 0x1aec01080170d6a) (w 0x841ae85710bfe 0x3e20a8c22b0d76 0x84115815101d2 0x58c35d80f1077a)))))) (q (q (q (q (q (w 0x1aec0a881410c8a 0x8ac01080f1077a 0xbb43e3841c8043 0x1afc00b86b50042) (w 0x1f1c3c740e98d66 0x1afc00b86b505da 0x3a41f7801d0d66 0x17cc16a40e98042)) (q (w 0xfca078c30b053e 0x3c435b40f98542 0x8417687c7070e 0x1acc35f80170d6a) (w 0x3e420c40f18d72 0x1afc17687c701e2 0x8400b86b50d66 0x1f1c11440e981d2))) (q (q (w 0x5c35a802105da 0x1df2078c6b30d7e 0x7416482bf1152 0x1acc35f82ed0f8e) (w 0xbb43e380f108b6 0x1afc00b86b50042 0xcea07cc0e90d66 0x1acc35f82ed0f8e)) (q (w 0x12ac1b984c48283 0x143442f877f0876 0x1b0422084230bde 0x12cc0a086c305d2) (w 0x3e420c80f10d6e 0x8417687c701d2 0x1acc35f80170d6a 0x1072074c6c70d92)))) (q (q (q (w 0xbb43f240f18fd2 0x1acc35f80170d6a 0x1f1c34c802101d2 0x5c35a802105da) (w 0x1f1c20f86b30d7e 0x1ad435986bf05da 0x9ca00bc021002e 0x13d435d40218a76)) (q (w 0x5c27686c881d3 0x50637c801681f3 0x1afc35982c901e1 0x54610b827281e3) (w 0x7340b1c53b0b8e 0x3c424d84a10906 0x3e400b80e9083e 0xfe433140f18282))) (q (q (w 0xb4405b8055075a 0x95436186450d5e 0xd24270822d04c6 0x1ad41c383690d6e) (w 0x1acc03c83e9065e 0x1b1c19c85ff0d7e 0x3c403c83e90836 0x1afc35980f90282)) (q (w 0x3a600b80e90d72 0x5a0a0c50b045d 0x2434362422989ea 0x1aec00b80e909e6) (w 0xca434c87e90452 0x1afc35984f30d8a 0x8a435d80e9002e 0x3e435f87e301f2))))) (q (q (q (q (w 0x8a435d80e90d66 0x3e61b082d281d3 0x8ae240847b053a 0x2232117c3df0839) (w 0xf7c35f86b30456 0x1b2407882c30df2 0x5c11486bb09da 0xf7c48640f181d2)) (q (w 0x13cc35d86c90d8a 0x5c07884f509da 0xf7c20d40f181d2 0x3c407484ed0d92) (w 0x5e00b84f50d76 0x171a074c19309bd 0x12943f940f1849e 0xf4c01d4229863e))) (q (q (w 0xf4c089803a8457 0x94c44388408077 0xefc1e986b90c8a 0x1b0422187b68543) (w 0x171c0e585ff063e 0x63c0d784e704b6 0x1dfc3c586c08587 0x19141e984d50bc2)) (q (w 0x5c27384b30586 0xb0e13b86c70482 0x12ac256834703b5 0x13fc2cd8531023a) (w 0x17fa08ec4790a02 0x85c3e285c7038a 0x57400b80ef0c42 0x86c2e3406980d2)))) (q (q (q (w 0x173a077c1f504be 0x1b1a1a3c4e70966 0x1dfc264835d8966 0x112c08e43698b26) (w 0x9341258249089a 0x72426884c50f16 0x16fc27384b309aa 0x1dfc2c8880b0b1e)) (q (w 0xb0c139411d8b26 0xea2125c6c510a2 0x92c36442c3816e 0x139c1b4424b8d76) (w 0x85c2e34369802e 0xc7c2ff81c506e7 0x9d40ae8369081e 0xe56107801709ce))) (q (q (w 0x188411180b50b8d 0x44c088830f0bfe 0x19141b48411081e 0xe5413681f501de) (w 0x2d6107801709ce 0x191413a836900d1 0xefc1e982a10d72 0x83c3628017016a)) (q (w 0x1aec364824b10a2 0x2d60b9823c80d3 0x135a125c46d10c1 0x113423c42a18492) (w 0xd2441743698896 0xb7c1a8439585aa 0xec61b3853c86a3 0x1de1dc80770765))))))) (q (q (q (q (q (q (w 0x21a21d9c77f0989 0x20b41bf43ef8aea 0xcac20e437f875a 0x72c111827687f3) (w 0x96c1108272881b 0x115e0e288b68443 0xc2418582f70ac5 0x107c1fc890105ef)) (q (w 0x129612d82728903 0x8e2254c77f0f15 0x12fa257c23d00ea 0x44c31f436586ca) (w 0x133e1f183b68983 0x211227cc5c10955 0x1162280c12d0376 0x16e4249843d0336))) (q (q (w 0x66e27285b70f3e 0xd8c17a45078bc6 0x105a17ac3bb0772 0x47c0d643638292) (w 0xe9c22f45238242 0xaf417a43a788d2 0x21da15ec30d0612 0x12aa09ec13f027a)) (q (w 0x6cc30045318846 0x158e44784968a7b 0xaae13e85210555 0xc0a290c52f0341) (w 0x12dc3ce452f838e 0x25c2e44571896a 0x21c426945738132 0xc615780308b2f)))) (q (q (q (w 0x166e0b5842308b1 0x1fd2240c32b0901 0x3fc3ea8099012e 0x1fa22d3c7d50b47) (w 0x170e15385c18d32 0xbde153836705ed 0xc2418683250561 0x11b4269430d804a)) (q (w 0x3f4021830c8baf 0xafc158430d8006 0x11c02488768bd3 0x12621184ac808f) (w 0x17d623082f908d1 0x190e02b805d0bf5 0x190c33580530c09 0x1a7e18c84968c87))) (q (q (w 0x1b3c33580b10c95 0x19ec05886588d4b 0xf4c20846c38dbe 0xa601484ea8df3) (w 0x167421f819f0f19 0x1c2a3419f854a 0x1a3b7c751001a 0x48a3b8c1bd0372)) (q (w 0x69a3c2c1bd0372 0x4e400680070242 0x47e0068007023e 0x1b6400680070d0d) (w 0x47e09c811e8f1f 0x6a21fbc34907ed 0x1e8613a879d8316 0x47a3c7c0110f1d))))) (q (q (q (q (w 0x19d4439811f8022 0x1c00684268f4b 0x1e9e33a80110cea 0xdb626f836d097d) (w 0x20041fe47af89c6 0xb4627484e705a2 0x110c2738597098d 0xbf443647b788da)) (q (w 0x132217ec49d0942 0x65c11c45298a52 0x5c4141820108c2 0xb9e1a482e68507) (w 0x69a3dcc1f50471 0xaea0acc15d02b2 0xaee12c847f06da 0x6341b6c2010471))) (q (q (w 0x23604684be8f8b 0x1ee2241c4830a01 0x23425e41ef83de 0xc5c18f8712811b) (w 0xefc1e0865c897b 0x139c0d982288f73 0x44431047cd89d2 0x44432347e58c8a)) (q (w 0xe5c30c47f58c46 0x45418f87869003 0x1b0435d86c50f0f 0x3f240ac6210bfe) (w 0xf4c39b4819913e 0x1c52327c7b90c9e 0x12cc3b04327864e 0x185c25986148f73)))) (q (q (q (w 0x13a42738528903f 0x1b1c1e483468a53 0x121a414c6450d92 0xa5c1f9482d85fe) (w 0x193c4294295852a 0xa5614a88748c9f 0x20b626f882d09c1 0xef447541f783ee)) (q (w 0xe5c08a8228905f 0xcc419a829c8453 0x6fc0dd87a68663 0x4b409987a48377) (w 0xbc433043358326 0x12440c2815303d6 0x13bc24984d309a2 0x7ae2218492830b))) (q (q (w 0x734248c25504e1 0x13e627c843a8cc3 0x1d123d2c16b08b1 0x29a428c4ed09ea) (w 0xe443114853843a 0x216e1c886b690ab 0x3fc30d48618c42 0x2062434c2690722)) (q (w 0x82c2b986918d22 0xe442b9c66d01fe 0x894134826710c2 0x82c348861e90db) (w 0x186c43480970132 0x9a4112857310da 0xb0a2b9c26710c2 0xe4430f46918692)))))) (q (q (q (q (q (w 0x21a60cb884490c3 0x21b61c583910c5d 0x21c638d83970c55 0x3fa43bc21b04ed) (w 0xa6419e48798406 0x21b44384899852e 0x15962b2843c90e3 0x227e0dc826104e1)) (q (w 0x21a245bc1450f4d 0x57c2e34869825a 0x9cc13b818f03f2 0xe1c04988530152) (w 0xa5c03f48b9843a 0x7e4019806f01c6 0x24c42980a901f6 0x9dc0de81c10f86))) (q (q (w 0x99c1c388b904e6 0xca03fc573043a 0xb1c20f40a9858e 0x214c05580950066) (w 0x6e40e087a703f2 0x8741398277037a 0x38e1c5866c8067 0x15cc1c380330ce2)) (q (w 0x89403f884104d2 0x97c12d87a68067 0x7340e387a680ff 0xca419c86428ae7) (w 0x1e419881d28f87 0x155402c800090a7 0x22e625c829c8003 0x1502025c1930095)))) (q (q (q (w 0x13bc26c4541850e 0x48e008812289b3 0xff2295c4ed0a55 0xffc15943fd89de) (w 0x120e09a84828567 0x22522d7c4010b5d 0x100411344038806 0x100608188e4844f)) (q (w 0xa0a034c02500d1 0x4cc15d4283826a 0x1bee1ff86fa8577 0x173a0bfc17f05e9) (w 0x13cc3d142f589ce 0x1e8e27688b08b9f 0x11e22f2c4f70bc9 0xffc1bf4479885a))) (q (q (w 0xda6215836886ff 0x4f201dc4f10075 0x10ac3454117822e 0x1a2e0128814827b) (w 0x157a114c4f50451 0x4e4091455f89e6 0xb561ff82d48247 0x14020e4c4f30391)) (q (w 0xfec2f24501826a 0xe561ff839487f7 0xc1a0cfc405033d 0x634243430787fe) (w 0x179636c878e87ff 0x366001800501b1 0xeda36cc3c90a55 0x2dc1fb478f877a))))) (q (q (q (q (w 0x47c2e343f78782 0x128424f8433032e 0x9dc13a88250436 0x104240ac30f04ce) (w 0x9c244ac3d30fa2 0x47c458c21704ba 0xc5c30b48cf908e 0xc5c32548d38e2e)) (q (w 0x85c13848d98bf2 0x86c10b811e91bb 0x4d40c6884491c7 0x9da0d4c8470352) (w 0x132a422c1ab10f2 0x86c1b94879841e 0x1dfc48184ca86e7 0x65c3f284150b26))) (q (q (w 0x9d4107821d06e6 0xcc27484e704ee 0x99c35d8267102a 0x9dc0778274882b) (w 0x28c1f9831081df 0x86c341800f0a76 0x9d4049809911e6 0x105417680ff04ee)) (q (w 0x3f442286bf01de 0x1272077c26709ce 0x52a20ac433086a 0x6a4471453b825e) (w 0x89442086750353 0x3be13b80ef04d2 0x8ae27484e70455 0x4205dc0bb1039)))) (q (q (q (w 0x13a441a4593908e 0x110c1f783828d07 0xfbe27484e7054a 0x1e9a3f2c3bd11d1) (w 0x6ac0a282170f42 0x1d723d0c27704d2 0x21143d048158886 0x20761e086088f43)) (q (w 0x13a412484b30075 0x14ac36348358066 0x28c00e8875077a 0x9dc13a821d0482) (w 0x110c26585cd1016 0x99c3d080ef0d8a 0x3bc034803309ce 0x1b0426682670f42))) (q (q (w 0xdca077c2670f42 0x1b2413b827504c2 0x3be13387a101de 0x5ea030c04700c1) (w 0x1336230845f008a 0x9ca077c8db01dd 0x7140b147a186e6 0x139c43c41638396)) (q (w 0x1ff435c48458066 0x1afc1de83c90622 0x21d4148801c90f3 0x239617686bf0622) (w 0x274043804701c1 0x1ad415283830106 0xafc31088a9021e 0x11f400e88bb07e6)))))))) (q (q (q (q (q (q (q (w 0x214c20f849b05d2 0x1314220844911ca 0x178428985750efe 0x13541a385e70bb6) (w 0x1b1c35b84b310f2 0x8413986c90482 0xcc27484e705da 0x1ac435e86810d7e)) (q (w 0x7442ff86b30d82 0x171c252864503ce 0x3bc0e38373039a 0x20d4363404784ce) (w 0x7442ff80210d92 0x7342e384a50c8a 0x1aec07781c706e6 0x23ba023c267008e))) (q (q (w 0x1afc17b409d8b3a 0x1b22070c2670d66 0x72c25988450042 0x15d42ff858d0b96) (w 0x1ad41138319054a 0xc3c20f841d01c2 0xd24077803309d2 0x110c35b86b90d8e)) (q (w 0x99c02386c50d82 0x1f1c2fe83068043 0x157c2ba82270d6a 0xcc27382ed0042) (w 0x1b1c35c86b30d7e 0x1b1436084430d6e 0x230a010c267008e 0x1dfc2078845119a)))) (q (q (q (w 0x125c2dd85b50fa2 0x6bc01984e909ce 0x17fa070c26701de 0x1a4070831f02c6) (w 0x1ae422180210d76 0x11c36286c101de 0x874345402184ce 0xb62070c267041e)) (q (w 0x44c3f985950b6e 0xc7c07088cd0c8a 0x1aec03481630bfe 0x6bc01984e909ce) (w 0x11c36286c101de 0x21d43eb40e184ce 0x1acc1ef825d083a 0x63c443826482c7))) (q (q (w 0x12cc344852a844f 0x214c20e86c7077a 0x58c3648227025e 0x1afc1398241031e) (w 0x58e36286b30d82 0x1b2412483470d8d 0xef41f083df0c8a 0x874051801d10ea)) (q (w 0x3841768163041e 0xcc27380470042 0x99c112884101de 0x25c04c85228043) (w 0x11440d8100808f 0x3fa022c3090b5a 0x1f840228047808e 0x9a407781c10bf6))))) (q (q (q (q (w 0xc540e086050042 0xc3c01080ef063e 0x3863f08046808b 0x3fc3e080990029) (w 0x1f0404c868c8203 0x22720b1c0e101fe 0x8407f80fd0416 0x40418c8162844f)) (q (w 0x3bc01081c1044e 0x58e1a4837e8203 0xb543c583f50cdd 0x167420c857d0b96) (w 0xac421f82bf0b4a 0x83409d830b053e 0xc3c019800503c2 0x6f40dc87a7042e))) (q (q (w 0x7042fd83190cd6 0x114338802101de 0x19dc221866d0cfa 0x109a0f0c2690202) (w 0xc2417082df06c6 0x9741f884e0844f 0x2dc258887f0c7e 0x19bc1a481630b1a)) (q (w 0xc24113829f059a 0xcc11284e90616 0x6f40dc87a7061e 0x7042fd83190cd6) (w 0x114338802101de 0x404336867d0cee 0x7ec43f416384d2 0x124c3c5846b0962)))) (q (q (q (w 0x15ec2ba85b70b96 0x1e9c0d7803309ce 0x3bc01081bd0372 0x40433b84430cfa) (w 0x1aa433f41fb84d2 0xedc33c82cd07be 0xa7c337886f060a 0x1cc0fd83830566)) (q (w 0x58c0f0808100e2 0x13a433b867d0cda 0xc64335830f0066 0x8407781c10bf6) (w 0x9a402281010ce2 0x406124852a808b 0x21fc0b1c25d04e5 0x125c2da877f0f16))) (q (q (w 0x85c33b867d0886 0x139c0dc81bd0f4e 0x3bc0d7803304d2 0x16d20f0c0450042) (w 0x1d1424b84b30766 0xcc27387750e86 0x7ee02280ef035e 0x183c3ad88350ca9)) (q (w 0x5dc02342278886 0x11842fa848a808f 0xb6629f804702ef 0x82e07f820b1031) (w 0xef432787fd05b2 0x89c40a42e98266 0x103c2ca85b7092e 0x9cc12e81fb05d2)))))) (q (q (q (q (q (w 0xcc11284e909ce 0x704022848d035e 0x784252802101de 0x89e221875a83f7) (w 0x14fc16c828708bd 0xb64051848a85b3 0x97407f820b0126 0x8411281fb04e6)) (q (w 0x7ee09981e1091a 0x82e00680110a45 0x6e40de81390ee2 0x3bc01081fb05b3) (w 0xf7c348872c85d3 0xef4329840f0e76 0x12cc40787ff119a 0x16d43e8877f0f16))) (q (q (w 0x157c24b85810b76 0xba43a387510886 0x139c0dc81bd1026 0x6bc019826709d2) (w 0x7ec022802101de 0x340088428808b 0x7ee0de81b90ee2 0x112133c0971055)) (q (w 0x7ea022c1e1040a 0x13ea0f0c747042e 0x1c6a171c00305c6 0xba63a1872b0566) (w 0x16ba17bc87d0e4d 0x3840104363861e 0x10e02184fa81c3 0x38607e80e10006)))) (q (q (q (w 0x1140e187c10aa5 0x105a1bfc0ef0042 0x240a481ad008e 0xdfe010822506fe) (w 0xeac26182ef0059 0x1d9c1e484d509ae 0x202c139824104ba 0x15fc2bb85110b06)) (q (w 0x1c9415283830d06 0x3fc04080930c72 0x6b439986590276 0x10406880bd042e) (w 0x2b41bf8037001a 0x1d64070871301fa 0x1a8c37e874d0e96 0x70c0dc81bd0c26))) (q (q (w 0xcc27484e70382 0x222c022802101de 0x9a40778021008a 0x10540d482768043) (w 0x9ac2e3402d8386 0x1a8411d40338ae6 0x1161278133109a 0x14038814b0419)) (q (w 0x3861278150800b 0xca077c02d1082 0x3bc01681c7039a 0xdcc13587a68067) (w 0x210413b883f0436 0xb601980ef005a 0xce33b826b0d81 0x3be33f826b0d91))))) (q (q (q (q (w 0x6a61cb83d30a51 0x9d4134c18906d9 0xdb61b9884104a2 0xef443a839f0835) (w 0x904363885b068e 0x139c17680ef04e6 0x9e21b6c36d0136 0x20a41de86b9120a)) (q (w 0x1b1c1c388bb068e 0x94c2e3815f009e 0x9cc120818f049e 0x1acc35f821d04ee) (w 0x18821bfc4e705da 0x3bc420837f06da 0x108c2b284d286db 0x1bea1bfc4e708da))) (q (q (w 0x236c1b643b38792 0xfd63f2849687e7 0x174c40585b709aa 0xe1c207c78b0b9a) (w 0x9cc1208253009e 0x13e22184e705da 0x139c120885b081d 0xfcc0198443035e)) (q (w 0x9cc01686c501de 0x4bc0af804f0c42 0xfcc3628033035e 0xb4420836d041e) (w 0xdb410787db01de 0x722019c05f005a 0x9ca027c4ab0746 0x17fc0e581c501e2)))) (q (q (q (w 0xdb410783f30066 0xce077835d1082 0x1d52077c43111c5 0x1dba078c7510966) (w 0x3400887dd0966 0x21ca078c0f1000e 0x85c078835d8372 0xca1b6c0330436)) (q (w 0xb64471435d86ba 0x202c02784888747 0x172c2e688590b7e 0x1d242218423098e) (w 0x1d443aa872d0e8e 0xe8a027c4e70e9a 0x5d423043f3842e 0xe8c29f8435009e))) (q (q (w 0xcc10b820f005a 0x492027c35d06da 0x10c4003800d0022 0xd741f98032824b) (w 0x11640b382388067 0x11b43db84230482 0xfbc387806d0e92 0x204c42c8391010a)) (q (w 0x110c26382010b96 0x83c273804f0e8e 0x86c09287a706da 0xb43a6835d042e) (w 0x1d543a8821d0c66 0x77c09140338066 0xc0e0dc8302809f 0xd763b384b30ec9))))))) (q (q (q (q (q (w 0x124a1b6c1a304e1 0x108c22184ad10ca 0x21fc33e43a389ce 0xa1c148809087df) (w 0x139c22340918516 0x72c3d3428b89d2 0x9dc128824f0523 0x51c10643f384e6)) (q (w 0x13c0a281ac881f 0x10fe44784d88863 0x30c11f43fd87fa 0xcd429f8460888f) (w 0xcd6010866502ea 0x199402288230f4d 0xd640c244498042 0x176c26284c70956))) (q (q (w 0x21643bf885f0b62 0x208422184590b56 0x139c339865f0cce 0x117e33e867908da) (w 0x137c23ec67f07de 0x62c0b8818d011a 0xb410b867b0f4e 0x8433286770436)) (q (w 0x4cc0fb417182ce 0x86c12887a683ef 0x8040b8823903de 0x19b20b8c0210cca) (w 0x231a0f7c61b0722 0xb42249c4e909ce 0xe4415942d18792 0x144612c87a689af)))) (q (q (q (w 0x20b43d78039097d 0xe5c18f87888073 0x69a289c4e909ce 0x167c29541bb8376) (w 0x1442291c4e90792 0xd24291867f04ae 0x19bc33681450cfa 0x30c06a820d0c7e)) (q (w 0x8fc12080ad00e2 0x19940f18171095e 0x23b425745118042 0x148e1a485228acb) (w 0x354337866d0cfa 0x12bc120823f015a 0x111c31f85650cfe 0x8433281e30a22))) (q (q (w 0x841298664888f 0xb412881768a23 0x109c0a481470892 0x19fc291866f01ae) (w 0x14fc056824102e2 0x144431f866d0cfa 0x111c0108665047e 0x95c12c88b681af)) (q (w 0x8433280d711da 0x8fe0d688ec81af 0x11f433c819d06fd 0x94433d81770886) (w 0xfbc0d68663005a 0x19f406b823f0cfe 0x1994120853f0cee 0x96421840d78042))))) (q (q (q (q (w 0x8433280d70cea 0x19e423683a2847f 0x6943da8677035e 0x77c0ea81bb0cf6) (w 0x19f411f887f0cfe 0x696010866501ae 0x10f422185010cf5 0x208425685c50f3e)) (q (w 0x13c33b8335032e 0x21fc0d2813b028a 0x19f40ea8675047e 0x4ee010866501ae) (w 0x696016853f02ed 0x16fc25688210ced 0x19e423684d30bb6 0x19fc43f867b034a))) (q (q (w 0x4ec476802d04a2 0x139c06b81d50cfa 0x35e12080210cca 0x4ee01c81930f5d) (w 0x35c0d2c17104e5 0x5dc0c9846081af 0x8fe0d985fa8377 0x224c2ba84d70cdd)) (q (w 0xbd426483bd0b96 0x1994273867f07de 0x9da17ac3910042 0x62c12787a702ae) (w 0x5c40108665034a 0xd1423c41a581ae 0xe0c1c084d30546 0x172c2e685751016)))) (q (q (w 0x7bc17a878b0422 0x199c039808f0c36 0x19ec27484e70cbe 0x19b433b8081005a) (w 0x1e3a17ac87f0cfe 0xe04295866f0682 0x17342ba880b09ae 0x186c0f7878b0b96)) (q (w 0x53417a8427012a 0x93c33f887f0f4e 0x13a4120823704aa 0x19f4016867b01ae) (w 0x1994411820d0102 0x69433686770042 0x6960b8827302e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16617053857906804222925970538349346822),(2,6789203555527574118547),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,95663820357678),(12,916177787583101432530488442964),(14,8301953677456122576942),(16,516155),(18,1835103),(20,38689094494810157191938090),(21,121510733373599),(22,16174530623),(23,873791246241448070),(24,132505044328583),(25,76170628512829653052284974),(28,9335133493863080427692),(29,309520072249205630018011766801),(33,113809856487558),(34,1053945129290055854),(35,1058452576805413023),(36,13651113095330943262770),(37,130307833077937),(39,1026923531391565992),(40,16174743697),(48,203543699298603833271004418297796624095009789439967238),(52,1135039062526509102),(54,9298240006267967594703),(59,120960977551507),(60,8892357587952331268290),(61,14698143883),(63,851272699154243614),(70,134706013634740),(72,1135039063264878779),(78,1860048775424000070),(80,995414277253963912),(81,15101173912),(84,941344690761965702),(90,846779546028163211),(93,10671595667),(96,2596428235151942711924780267995153),(98,76171219020331187833503945),(107,93469092077598),(108,837756402579759239),(109,539798683541831705747122258066),(112,1532085),(113,86867928883230),(114,121508115734677),(116,1139544858761240749),(119,1022418832051265708),(120,1135006073687965813),(121,139104060408019),(124,579422437386288075773136437442),(128,14020088509200773636125),(139,2089335797133173826439968242941962),(142,480499473612556158816159750003381940535325),(143,8412526042313250930856),(144,873792345753075846),(145,1026919683100868776),(146,124806650757288),(147,14905419600110310195234),(148,14631419999),(149,873797843311214726),(156,107214464712872),(157,9335133493863080427697),(158,259998541189180248672323338274),(160,15975159623998677270554),(161,1324114368224616454),(165,95668787273862),(168,1540277),(172,101716571013289),(176,1085497267870892232),(177,16980050101),(178,13355960682153647882282),(184,101715429285918),(187,9298240006267967209642),(189,837765199746654346),(190,1053937981860438154),(191,8412701700842472407194),(193,86441406115155032525709329),(194,34714767393885933500583382057903757640672481845282),(195,7505387898412236316570225952514146),(205,8620303888645783627377463232553007),(207,124826313710124323868106799),(210,801727604352081950),(212,309520072249066000835498188825),(221,9298240006267967250602),(228,14020088509202183315548),(231,139100771664026),(237,1378133375302656018),(238,1378164161628233746),(240,101716705271910),(242,102266662445202),(245,13577380161132188983344),(249,1139531664621740211),(251,9335133493863080468661),(253,1026919682966675558),(258,1515679),(261,68915929865478614002499718),(272,12147990681),(275,7651336297),(276,34156139337734039571472401),(277,309520072249178594676352221213),(278,76473450479740094625972418),(279,139103322202320),(287,5829819707764255350814),(293,316950433158366410535554383914),(307,14698143891),(308,846779546699440301),(316,120960977633482),(317,80273610948675),(319,2028466290842674116885172300431366),(321,129205167136941),(325,106389641527147771350720529),(326,14794739153262386675778),(328,6641625098238087536670),(330,1135030815786868892),(336,114852675792881974466011165),(339,1026942225639678146),(341,247614002861602096447494873094),(342,2068998919981883390543564107759622),(344,13423403142),(345,12618090910408166268950),(348,139104395952333),(349,139103993028781),(350,8412701699742960730266),(352,128107064975561),(353,104575551798932480008347677),(354,38689906390261073732845630),(357,977373487780929670),(359,4612122917624927993888),(360,2535581007247460636867288379924506),(361,70730278001252019864174786),(362,12618090910408166268998),(363,12175328513094859710474),(364,125356406612143),(365,71032804631083553853604034),(366,8412728728488691572948),(369,15772278923),(371,2596457949340327102683570799861789),(372,12618581872587074895894),(374,1013427025824710702),(379,16912392278),(381,1139544862318100653),(382,9298244509318241452204),(385,102816686661805),(387,1022601344229814078840305811543),(390,113810124922975),(392,8892357587952868163778),(401,76171219020335036056862892),(403,138552290484302),(408,8412728724089973784721),(411,517286693199637728055689100903967705489437),(413,129207314809039),(415,68917073748282960456048834),(419,37783175028473663364497464),(421,123708816728209),(424,1058466873409741007),(425,1058466323519676623),(426,14228807826),(430,138554572185712),(433,100953017158786137765634127),(434,16443400372),(436,309519165997612314212440637474),(437,123705729687688),(438,846777896760860839),(441,101716503920686),(446,4722834908913844338744),(458,34760011924706101771681818),(467,8670987639222433071242),(472,68917073748282960992862402),(473,309519769796358240940650086425),(482,13614273655877214765116),(492,2028478672963555933725056765018140),(497,9335079443522806939842),(498,8412728727938734350530),(499,1139544861915447469),(502,16980074680),(503,138549069258782),(505,842274295992426526),(506,111229477015901935061671984),(507,2596433184796258281169247512297501),(508,123709823770769),(509,4169401060405654708286),(510,37783101309053563100954672),(511,1080994218401956011),(512,86441553801714655652192281),(513,12765709898993713274909),(516,13825720415),(518,11342651537),(519,828760199313670279),(522,16175112368),(523,1053944579131490442),(528,1103511116020621519),(530,10551947470165694996502),(531,711649014735487006),(532,80273610948710),(539,16443449524),(543,14056981996249687916592),(546,106390194929471083759927328),(552,15638003880),(553,139104060408020),(555,11611119761),(557,120410483581133),(559,4746475074090117075916174219624478),(572,2535581007851665260734022372622370),(576,1026944423991722129),(577,139104395583661),(579,1080994218401956012),(580,13356005721448725102666),(581,1135039063399170220),(584,139100771778736),(585,12986944727637142274073),(594,12349513885),(596,1896079222381535320),(599,103366643761299),(605,136127403826747570550662301185919206703114),(606,1080977166776803345),(607,16443408564),(608,5829873742162616893457),(614,8707921672960638042284),(615,76472970792326687394119834),(619,12618090910408098652182),(620,13577366650333239574576),(629,237503102304318),(636,35063091988392191936053318),(637,13893189766),(638,14942159955973048975366),(639,14315123789751604543522),(641,76169189653278357254930588),(642,9298244482926741102748),(643,7727877866085110128723784175968303),(644,3514655),(645,3547451),(646,3449191),(647,3547409),(649,287236244847564444915432890385),(651,2810143),(652,851277642123919406),(653,316941063023831003756406980633),(654,14499591230488700059682),(655,14794739135668052885538),(656,15975159617400802197542),(657,309519769796358258534916530202),(658,990912328437547147),(659,3186983),(660,35062427851554094177517600),(661,1711436585595797564),(662,3481903),(663,132503702012077),(664,13651113095330943262802),(668,3350841),(669,99517480624262),(670,6862837375892594237487),(671,227),(672,1026942225639629000),(674,114852675792886373586575389),(675,80273610948722),(676,3285323),(677,2028448957264014187361744988487686),(678,2777395),(679,129207314800721),(680,14942313105852063088706),(681,1080944184179867760),(682,15052993570294320398402),(683,702641815480746012),(684,9298244509318241714379),(685,9335151511563212128460),(686,1053922586415644778),(687,1855545175863656528),(688,94905289007684416478355482),(689,14056995507048368701488),(691,13624402059),(692,3481935),(693,113812742332555),(694,8412728729038447247554),(695,76171219020332837100937416),(696,2373326680062230796825448426045474),(697,1085466478122352670),(698,3383639),(700,3449175),(702,3514711),(704,3383643),(705,3416411),(707,38690238436155800974508092),(708,3514715),(709,132506252411087),(713,1026919682832433299),(715,13909421561056567590972),(716,38689094494810157191938074),(717,109412029912708484048576559),(718,3383655),(720,13872528067959399579673),(721,119857438867551),(723,14630862943),(724,3416427),(729,120960977199251),(731,3481969),(732,3481963),(735,3383667),(736,626466576952150700959834169538),(737,76472970819354333613252802),(739,810743601982406702),(740,80273610948694),(743,4280153588489666625598),(744,1302663),(747,114852675792886373922201660),(748,76171219020332837100945608),(750,209465555796030),(751,38690238436163497690366014),(754,837768498281513018),(756,14564253830),(757,1715930838837510218),(758,228707009282110),(759,230906032537662),(760,233105055793214),(761,188574834868286),(769,190773858123838),(783,684627416971264024),(801,113260302041135),(807,1135030266030686301),(816,1139543209426747561),(835,837749804301860922),(836,1715935237286715480),(838,927821796849270862),(840,856689267271199337875698573341),(842,981864992377716826),(844,119310971953353),(847,111225898279992691517685777),(850,7600896314770914394139),(852,37783175123059703584325706),(854,1135006073687965820),(865,8855274911783164182555),(876,14020088509200706535453),(888,111225898279992692725637137),(890,316950433158366405036788400176),(892,871548477895258300936769241117),(949,196819561537603),(950,196819561537571),(951,810742502202163314),(953,79171682689055),(954,123152886472800),(955,123155503693913),(956,684609272814510169),(957,1080987066072694873),(958,9298244509318241714380),(959,3449209),(960,3088753),(961,13909421554458692288560),(962,68915929865480813361356946),(963,34155954870293303012827153),(965,1693417239149863000),(966,227057741840446),(968,15101263953),(969,4722888952109372784696),(970,194072393007166),(971,38689205319405182097276960),(972,4280153588489935061062),(973,1080943082252017745),(974,103915661418669),(976,103365771362350),(977,4612203984067488104504),(978,13355929156955920621615),(979,810742502202261534),(980,1026940026280878283),(981,8412692695292820635842),(982,13392912720395093475376),(983,139104060145844),(984,38689795660254835611516976),(985,3547423),(988,128651250016362),(989,8855419025868775497821),(990,235304079048766),(991,127247117292271189629788182),(992,1302675),(993,1085491219281461295),(994,1067456478330691757),(995,8412728724089973891266),(996,37783101309059610951745584),(997,132502896615594),(998,279807093454690238819551412241),(999,8412728728488691384474),(1000,3514721),(1001,16174743721),(1002,14631026783),(1003,76472675612895760893886644),(1004,3416379),(1005,1080965077316993168),(1006,1134987379708313724),(1007,1008886590141939808),(1009,9335079445721628926146),(1011,9335079445721024839833),(1012,9335079445721964413122),(1013,138554573168849),(1014,16980345005),(1015,1139531116141191322),(1016,927821796849270879),(1018,6862891440531216744481),(1019,138549069316191),(1020,76171182131347190535807180),(1021,878304192523108507),(1022,14765744323),(1023,16980418780),(1024,702645111263797276),(1025,86441553675596823252877329),(1026,132506252337354),(1027,87421443276936),(1028,16979976365),(1029,3416445),(1030,12550660235),(1031,1135006074023149614),(1032,9335065932174168965274),(1033,98967590600790),(1034,138546787524713),(1035,16980418748),(1038,8043428987816261165072),(1039,138548129734672),(1040,1053929181136314398),(1042,1482928),(1043,842260551895662682),(1046,9335151511563211866284),(1047,15100256345),(1048,138549069357086),(1049,9298172437973059895374),(1051,16174776493),(1052,16980517037),(1053,95668115595310),(1054,15369224287),(1055,16174768301),(1057,13087522911),(1059,1433769),(1060,837756402579324955),(1061,16107962497),(1062,12550840490),(1063,132505715417264),(1064,16913268865),(1066,837753099548024890),(1067,1507501),(1068,3383659),(1070,129207784136843),(1071,3449203),(1072,5608467799828595417175),(1073,14020592919508079771708),(1075,9298010295746184970396),(1076,1085492867206873261),(1077,14698373279),(1078,123155503587415),(1080,15033630809),(1082,15101296841),(1083,1441961),(1085,3416435),(1087,1134993975368638494),(1088,139104060407925),(1089,129205167063215),(1090,139100771729578),(1091,14698143901),(1092,11476918411),(1094,139104060408025),(1096,1008885487811026975),(1098,1062191243945206863271234371613),(1099,139104060407989),(1100,1080981022584717456),(1101,12685009069),(1103,139100570378413),(1104,119856968753176),(1105,139104597278829),(1106,10671595659),(1107,12550660253),(1109,1139544861244612796),(1110,86441406115155582617075737),(1111,123709823754385),(1112,16980025520),(1113,38689205319407381657403424),(1114,38689094629935189986885658),(1116,76473598022154291630325941),(1117,8412728726838417309849),(1118,708130114515660456140170567702),(1119,86441664356061815668711446),(1120,5756068777307792465944),(1122,38689094494794762149904406),(1124,12349415569),(1125,97318457368710),(1126,16980050077),(1127,1139536061862895788),(1128,12550865053),(1129,9298086833846011830353),(1130,38689094494809606832078874),(1131,16174776465),(1132,7600761199081552486428),(1134,12617949360),(1135,10670530583),(1136,13577744960948678787176),(1139,1540249),(1140,15101296721),(1143,1612350795918622790),(1144,12550643865),(1146,129206576603275),(1148,1302551),(1149,1302681),(1150,38689205319407381120532512),(1152,15101239504),(1153,132506990280809),(1155,139104060408009),(1156,139104060407995),(1157,846817485871376203669716557846),(1159,129207784521837),(1161,8855450560964926316688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1302656,get4 s1302656 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1302656 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1820f7c57509ad 0x131426584b7013e 0x16f42da850f0efe 0x8cc1394061892e) (w 0x5c40108665034a 0x117c33b409f81ae 0x5c633f867d10fe 0x19ec0b3823b04aa)) (q (w 0x27c0bc8041005a 0x69606b80210cca 0x19ec0b3803902e1 0x27c0b78179005a) (w 0x199406b823303be 0x173a016c1a50042 0x1774295409f8722 0x176c43140d789da))) (q (q (w 0xb406b867c82df 0x19c41e980250482 0x94c31f82550cfe 0x106c0af80a082e3) (w 0xe3c26240a184ee 0x696276847906d2 0x12cc221850709a5 0x18a2119c46d09de)) (q (w 0xbd631584050616 0xbd219ac41f0049 0xf6c14e8335057e 0x941ee86270c66) (w 0xcfc45042bf9142 0x943138633057e 0x18a4202862a857f 0x4430f42bf857e)))) (q (q (q (w 0x18cc0038633001a 0x34003855c85eb 0x48219ac7490022 0x1a321a0c011000e) (w 0x1c3c008800d000e 0x916122811686ff 0xe3e00b80210d5d 0x1c5208fc415023d)) (q (w 0x1a521d1c61500ae 0x1c2ab87df0782 0x1f7a202c00d0022 0x10c60068011000e) (w 0x1c2ab81130029 0x17da223c00d0022 0x1e5a089c1130222 0x2e431f444989ea))) (q (q (w 0x214368445f816e 0x5223ec6230cca 0x1cec21844e9801a 0x4400384288863) (w 0x1dba280c747001a 0x148427545078022 0x1854029867c8a1f 0xcb619684a08a23)) (q (w 0x128601084ef0be1 0x1c32290c0210b31 0x15f4174456580ba 0xb6135802c8aef) (w 0x22ea135c46d0f49 0x9d22bdc6530c92 0x71413a457f8382 0x181c029866c8b1b))))) (q (q (q (q (w 0xf3c1e585508b33 0x68400d81428b3f 0x1e3200dc4ff0a4e 0x50427541438042) (w 0x106c1f583308283 0x6861a588bb083e 0x19341e9831711f9 0xfae12f88128697)) (q (w 0x9dc12f82231025 0x116a27fc22104ea 0x22ec1f245278642 0x6f40dc88128b4b) (w 0xfaa27fc4ff0442 0xf4c47e43eb84b6 0x13bc012871b063e 0x9d43ce82648b5b))) (q (q (w 0x16ee43888b28b5f 0x29c05280230595 0x1e4a011c1f503f2 0x1f1c20c40a590e2) (w 0x941ef87d4814f 0x29601280a48597 0x106c20e839b0661 0x179e01088b28b7b)) (q (w 0x1c222fac2611025 0xbfc14e45fd80ba 0x181a17fc49f109e 0x5ac01445ff80a6) (w 0x9742fa40298042 0x16c02c84fc8beb 0xbfe1b382fe89fb 0x1a7a30fc0570c0d)))) (q (q (q (w 0x5ac00d46278b62 0x17b42d4845c8037 0x20bc2e746338846 0x8c106464981ae) (w 0x204a011c1f1025e 0x85c10d83eb0b1a 0x9dc0e583ea8cd7 0x1632335c66b04e6)) (q (w 0x85c10d88130bea 0x9dc0e585f48d03 0x1972340c68104e6 0x19fa341c65b0966) (w 0xe2c208468b80a6 0x1a8602e87168d1b 0xe1613e82810709 0x17e2357c0530c25))) (q (q (w 0x236422246b180a6 0xf4c46984448d6b 0x184a222c68d0d6a 0x12f625e8605062a) (w 0xa2a302c3490805 0x161a08ec3d3023a 0x174389428b877e 0x1c5c02e867e8b0f)) (q (w 0x4e400683408d1b 0x16241ba83a88683 0xbac02d800086eb 0xea41d5834f06b2) (w 0x23f44598583056e 0x605983c10bda 0x22cc3de83751189 0x15f41d28380856f)))))) (q (q (q (q (q (w 0xbae3de88b3118a 0x1e5a1a7c7510a0d 0x12f43cb4315862a 0x185c1df860886b3) (w 0xf441e6855486eb 0xefe03581da874b 0x19921bac05306e9 0x18021e8c6cf00ba)) (q (w 0xf0415b450780a6 0x5ac0a042b78172 0x155635281408783 0x10be217842b0989) (w 0x1a3c38c80010c99 0x182639386e70e3a 0x13a6003801109d1 0x125a35ac0530029))) (q (q (w 0x442ab46bb86d2 0x154a35ec00d000e 0x1bee00680070022 0x48a24ec1970939) (w 0x95440b8039039a 0x181c1a587288e1f 0x1cee1c587928697 0x1d26130825d0249)) (q (w 0x1d2e083810d0bf1 0x1d7a11fc23f0cf5 0x1c223b7c6df02d6 0x6cc30b434b8696) (w 0x4bc09981d28ee3 0x1d2c26085fa8f13 0x14f629e86de8983 0x1e3e0bb84350681)))) (q (q (q (w 0x19420b7c78d02dd 0xb94017479d820a 0x2c40a0479f850e 0x1ede34586168f6b) (w 0x19ea3efc2510b19 0x71c13846af8d5e 0xe3404282ea8fc3 0x1f9602985f685d7)) (q (w 0x4400680070d29 0x195415b872e8d2b 0x41c30c42b78db6 0x44431f47f38216) (w 0x1bea40cc7f30c36 0xe5c31446fb8e9a 0x1a5639686949037 0x206c18b83970bed))) (q (q (w 0x221218bc4110826 0x205c209c04f0682 0x206e30684e88e5b 0x44c30c81150bf1) (w 0xbd408886bc8227 0x20a6130858c9047 0x188a415c3970c79 0x1a944564835872e)) (q (w 0x22b42fb48418c52 0xf4c32c484580a6 0x74437d484f8ece 0x1743854853838a) (w 0x1ca4200865c90b7 0x193c2dd48658c7a 0x43408a861a8b77 0x1f4e10d87d290df))))) (q (q (q (q (w 0x21ce31481110c95 0x196243cc7a3069d 0x21cc1fd86390222 0xbd4088865287f7) (w 0xbdc26a48239046 0xdbc03e48738e52 0x12f203ec0eb01da 0x9ba075c1c5038e)) (q (w 0x96c1a740ed838a 0x15e4485426f84be 0xdbe04285ef118a 0x2143dfc7bf0bdd) (w 0x126c123886290fb 0x218e2628441027a 0x19f243ec30f10f9 0x223e016888b8f46))) (q (q (w 0x1efe3cb830f0f7d 0x224e12f825b0d29 0x22cc1b7c3bd06dd 0x133244ec38d0216) (w 0x20e429f847b88f6 0x2276016889c9143 0x1c5415985170849 0x227402e86cf0e16)) (q (w 0x1096042838d0216 0x1efa28bc2e3074d 0xb4042838d0216 0xb3c42d4425884a) (w 0x1efc1c6810b0d42 0xe34085802d113a 0x5441a046a1810a 0x14fc15d846910b7)))) (q (q (q (w 0x22a612a881705be 0x20e4027885b0471 0x1a5242dc255102e 0x22de12a82bb02a2) (w 0x2424027848507fd 0x2b41de81cf0476 0xbac45b88c51166 0x95440b889d10b6)) (q (w 0x42c01684250d42 0x1a820e7c085071a 0x73c10d842507da 0x3dc02e86a4839f) (w 0xbae43c86ac81ef 0x104207bc02d01ed 0x173a1bac79506ea 0x21c4392872105ee))) (q (q (w 0x1d9c3d18764871b 0x1a0c3c58654884b 0x1b8c0b58762890b 0x8441e588628d43) (w 0xc3c17885cb0bb6 0x1e5c3c687931166 0x21c4390838d0966 0x1ca434786e70da2)) (q (w 0x26c016840b0e4e 0x166a352c1cf0216 0x185430b860108da 0x1123cac6110c26) (w 0xc541bf404583be 0x207c3c548798df6 0x13a3cdc79b0c26 0x324138823b039a))))))) (q (q (q (q (q (q (w 0x1c64297864d04a6 0xb3c107872507a6 0xbdc3c985cf1166 0xb4394871f0e42) (w 0xe5c35281cf0216 0xb3e13087e08193 0x19820f9c25d03e5 0x582330c85b0436)) (q (w 0xc3c22c846b120e 0x5ac21183bd0b52 0x1c8c45985ed0f2e 0x1c84330847b0da2) (w 0x1c9c29f88390e3e 0x73c085802d0332 0x20b20b0c3970192 0x9841f340e981d2))) (q (q (w 0x11ee221837c87cf 0x1802352c7210e4a 0x1e1e36d86df0f0e 0xc5639283150e11) (w 0xf9a0f9c1f303c9 0x236130847f011a 0x42c1cb802d0629 0xaaa18ac161039e)) (q (w 0x10ec326813f079a 0x181c247866b087a 0x143418f831b0f4a 0x22cc211831d0b52) (w 0x1c8c2f685ef0f2e 0x1c9c39087250da2 0xb7c304413f8e3a 0x23d430383a70cd6)))) (q (q (q (w 0x4fc3cb830f063e 0x66429f810b0e4a 0xb418a83970602 0x182209fc161039e) (w 0x181c46681cb1152 0x1c9424881af0182 0x85c10d88128557 0x1242155c2bb0556)) (q (w 0x114352813b041e 0x1c8439284430556 0xe5c0cc8255005a 0x3240b0813f062a) (w 0x150a064c10b039e 0x86c03f413f912a 0x1fa0b0c05111ae 0x1e9a0e7c2731192))) (q (q (w 0xaae10b821b08ae 0x19f4108887f10c5 0xf2c2e585db111e 0x22cc3c6830f079e) (w 0x199c01686770892 0xe5c332867f0cbe 0x5842fd43158192 0x26c18a881910de)) (q (w 0x91c09341618192 0x176c2cf847909a6 0x84c108831d0796 0x1e8c22488b30f1a) (w 0x19cc32f866710fe 0xb433e83970cfe 0xaac0e742478cf6 0x91c40c886f0bf6))))) (q (q (q (q (w 0x324332809b02c2 0x73e466881882c3 0x91e16788970f4d 0x11ac12381cd093d) (w 0x228433c88210f4a 0x91e33b86650332 0x49c0d888a303d5 0x12d425b82130aa2)) (q (w 0x173c18e837d0962 0xbc4123867b0886 0x1124459830f077a 0x584339865f0cce) (w 0x16a43c685b1072e 0x19dc016867d0bda 0x58404d81cf0192 0x98417d867a824f))) (q (q (w 0x1e4c3d384430962 0x83c10b821b06fa 0x5841cb8677024e 0x9ca093c0c9005a) (w 0x49c0b0c40b02e2 0xe5c44541718192 0xb433f8171041e 0x11ec33d41b18192)) (q (w 0x83c1cb86770cc2 0x32409381b102e2 0x97c37d40c9805a 0x4fc2b041278442) (w 0x1d7c09386c30cb2 0xcd209fc7670dbe 0x20620b8c22104be 0x17dc46482f504b6)))) (q (q (q (w 0x6c61398277031e 0x1d2c306822109d1 0x64c0e941cf821a 0xbee25282f48557) (w 0x97c092878f0999 0x1aec24a431584b6 0xf2e06487e48637 0x13321e6c4430de1)) (q (w 0x73435680f102de 0x9cc13b824104be 0xe9a1e7c1990442 0x111447a83e785be) (w 0x163c187864f0b32 0x6643c687971166 0x10ee260802d0816 0x10ec24fc38b0b31))) (q (q (w 0x190a1e7c02d079e 0x97c0dd817b05c6 0x10ee0cc827304ee 0x127c1ba806d0889) (w 0x163c21d84c10b32 0xf2c29f83cf0f1a 0x232417d4375805a 0x72c28142fb90ae)) (q (w 0x18621e5c12f025a 0xf3e43888b307a6 0x102c31e81b105f6 0xf4202fc05f005a) (w 0x5ec171805d0aaa 0xc540e281bb02ce 0x14413982770482 0xdd429f805f081a)))))) (q (q (q (q (q (w 0x17e064802d0332 0x184c0d8c46d03d5 0x14c17dc6170c22 0xf4623687b886eb) (w 0x1d6c3ab84b30bad 0x4f2274c7590eba 0x7a41778475068a 0x1e9416284ad098a)) (q (w 0x108c25987a30c66 0x18ac438863b02d6 0x188c31e86370c6a 0x1e342e5861d0c4a) (w 0xbbe2f6887b0b52 0x50432180f50f7d 0x17940e7838b02d6 0x90401683eb02e2))) (q (q (w 0xdd43b941cf84be 0x1e342d881cf039a 0x13a20e7c1af005a 0x1794356826b0846) (w 0x1034429834f02e2 0x90412f81cf00a2 0x176c110827304ee 0xb42f685a90f1a)) (q (w 0x10cc16085d882e3 0x14c3cd41cf8efa 0xc3c327845b039e 0x127c22488b3088a) (w 0x172c2c784c10b32 0x32417781710f1a 0x73e02f840b005a 0xf4c37186a10f69)))) (q (q (q (w 0x172c459813f090a 0x4fe120802d0f1a 0x4fc08384850cb1 0x4fe016878d0b96) (w 0x193443983d30e51 0x90409f82c18716 0x73c028840d04e6 0x1e342ed82ef02e2)) (q (w 0x324016840b00be 0x8842b9827680bf 0x19ec07185ce827f 0x32430d887f027e) (w 0x17c33b802d0cfa 0x9241f784d4827f 0x176c09f863f07a6 0x17c332867f0f1a))) (q (q (w 0x115c3f2405f805a 0x85c17a861b027f 0x32402f821d0436 0x92406b863a82e3) (w 0x18f40b8861907a6 0xb402f821d0c46 0x4fc17a405f8192 0x186a09fc2170436)) (q (w 0x17a0b8c5f700a6 0x239c30d813f119a 0x4fe02f80c904c6 0x90445083c10c6d) (w 0x2c4016819904e6 0x73e311861b0c32 0x85c10d883905e9 0x32409f805f039e))))) (q (q (q (q (w 0xbbe16f8516839f 0x10f403381d70489 0x5ac21188d50282 0x14fc22182ef0c6e) (w 0x17402c86290c6a 0x23142f7862d0a1a 0xb40cc863b0002 0x1fcc312861d0c62)) (q (w 0x186c09f86190162 0x3240e786390c46 0x73e27e85348003 0x974122c1cb0d79) (w 0x9cc13b88570ca6 0x21e21bac1070e96 0x12f4075825d0396 0xe2c3cb827304ee))) (q (q (w 0x152a075c02d0bfa 0x110c1af876d0ed6 0xadc3c5831d00b2 0x23d41d382df0f76) (w 0xc3c178808b0112 0x22cc3cb842f0f7e 0x14343c685cb0716 0x1662044c1990bde)) (q (w 0x3ac044808b8d02 0x664450853f005a 0x410e813f00be 0x195c21181868113) (w 0x2b442480b10cb6 0xb340b5816481d7 0xc24308860f0c2a 0xc3c321850700a6)))) (q (q (q (w 0x179407583c082cb 0x90412e8405066a 0x59420682730fda 0x22cc3cb83bd0ffe) (w 0x16a443d808b0716 0xb420580890bda 0x410e813f00be 0x87409f805f06ea)) (q (w 0xc3c12340898002 0x38c4598797077a 0x42f685a9043a 0x22e044802d00be) (w 0x9dc130825d0521 0x16c41e640e384e6 0x22c33b867b0f1a 0x22407185fb0982))) (q (q (w 0x17c09f8001043a 0x17e4688001805a 0x18f4016840b079e 0x71c19640898192) (w 0x14c31c86290bee 0x131c220877900ba 0x12cc3d1878d0b96 0x83c31e802d0c76)) (q (w 0x22410b821b05ea 0x115c17a40898192 0x17dc02f82170436 0x324044810d0fe6) (w 0x2261e9865280bf 0x17fc321838b0f7d 0x11141a5408b805a 0x193a071c78d0b1e)))))))) (q (q (q (q (q (q (q (w 0x102c45987970a9e 0xb7c487854481d7 0x182432682f70e52 0x176c07180eb0716) (w 0x234401680eb8f1a 0x87402880010a7e 0x194c35e410d80be 0xe2c45983d3027f)) (q (w 0x43402286ad1026 0x234401681990a5e 0x436000805f043a 0x1ab41a0808901ad) (w 0x93c12881bb069e 0x234413982770482 0x1e6c18f884e8113 0x1e342e588b30f2e))) (q (q (w 0x19342d6872882cb 0x5941c586070e4a 0x6c435641878816 0x6bc42984e9066a) (w 0x9cc13b824104a2 0x176c0448045030e 0x2344016878d0b62 0x14fc000805f043a)) (q (w 0xee2044c199021a 0xef4327830f0ade 0xb0420588b30f2e 0x56c227820d046a) (w 0x3ac2ed80810646 0xb43c6808b01c6 0x4b429f800111a2 0x9c4120840d0262)))) (q (q (q (w 0x17c10e8089039a 0x2344044840d030e 0x17c10e8001005a 0x22e12880ec8113) (w 0x22410e88d10981 0x912075c00100be 0x9cc13b824f04a2 0x41c47880ed8ca6)) (q (w 0x17c10e808901d6 0x2344076405f8002 0x17c1f680008113 0x41e3e287ae81d7) (w 0x85c10e821b05ea 0x32402f825501d6 0x8740b0405f8002 0x4064805f0c36))) (q (q (w 0x17e20585ba8003 0x3c4266802102dd 0x97c0e685e50d5a 0x129413982770482) (w 0x38a064c53f0332 0x14fc0cc805f05de 0x11ac26640e38226 0x9c426881c701d7)) (q (w 0x8ac2c882411016 0x1b841e984b30926 0x8431186e30c8e 0x21c4064811301c6) (w 0x32629f840b0332 0x1e5c46983d311b1 0xf4c400410d9166 0x44c08683171056))))) (q (q (q (q (w 0x224a086c78d0b1e 0x3c4010828b110e 0x97c0e685e50d5a 0x129413982770482) (w 0x1d74319876882b7 0xf4c16686a10ec6 0x131414b868304f2 0x116c3be844108a2)) (q (w 0x1e5c2e583bd061e 0x1e34086805f1166 0x17e089840b10e2 0x12b42558533077d) (w 0x84412685bf0a3e 0x14a4115858f0426 0x108c1e984b30926 0x1b7436d86470dc2))) (q (q (w 0x188c34286d70dc6 0x44c282805f0042 0x102c064887102b6 0x11b411440c98002) (w 0x17e418f8658821b 0x102c438816482b7 0x6cc08641618226 0x188c30086dd0dbe)) (q (w 0x5be444817a821b 0xa7c2a9856b0e25 0xe0c17d83cd00ae 0x16dc405857909d2) (w 0xe342f885ed0bde 0x1b8a0bdc40b10e2 0x5dc0bd8021021a 0x834040809902de)))) (q (q (q (w 0x97c0d7853f02ae 0x9dc3ed81e50482 0x66405d84a504e6 0x17da086c0c90002) (w 0x1dec2db8397079a 0x102c0b285f10eee 0x59608681130192 0x1b5c34288350239)) (q (w 0x1b8436f80210d96 0x8437186010c8e 0x326064810d02ca 0x10a4086c4b30b9d) (w 0x154c3ee802110e2 0x2ec45285470d0e 0x3242e8840b00a2 0xf4c06b41658002))) (q (q (w 0x1a1c3ee85570042 0x148c369417b8a8e 0x5ea0d8c6d10c8e 0x1a1c3ee85570492) (w 0x84e1fd88b282f7 0x8437181b10dc1 0x193c27d80ad0426 0x5ec03d856701fa)) (q (w 0x9940f8820d012e 0x52c12081c503a2 0xf2c139827710e2 0x66406485d102ca) (w 0x447d80010816 0x52e3c386228193 0x5960e3849d04e9 0x18c03282c70069)))))) (q (q (q (q (q (w 0x18e010837c806b 0x1a1c2a981b18886 0x843d142138852 0x8a62a386870fba) (w 0x1b8432384b30351 0x8d601086230dc6 0x20da02fc0e300bd 0x229411440e384be)) (q (w 0xe5c3c942298176 0xbd42f280f10042 0x87410b820f01c6 0x17a122c0c90436) (w 0x91408982350436 0x17e064820f043a 0x840b085d10451 0x102c438805f0296))) (q (q (w 0x32410e820f0002 0x843fa823480bf 0x8d60ca80348297 0x8a62e888710451) (w 0xbaa122c7c10001 0x3f401f8035038a 0x1744438824502f6 0x86c02f82290296)) (q (w 0x8742058001042e 0x214a01ac0c9041e 0x84118405f8396 0x52e3a381fa8193) (w 0x2320bdc1f503ed 0x88c050408d8266 0x7de27885448143 0xf320f5c4f303d5)))) (q (q (q (w 0xb401941fb89e6 0x1603a80048067 0x144a03ac1110351 0x7d40114111822a) (w 0x30627b80c08047 0xcda0a0c0210281 0x108c11941a98042 0x8a6276831a8447)) (q (w 0xbfa118c4ef0de9 0x13cc0304233882a 0x8e421a812280c3 0x8aa091c84d08c2) (w 0xec3c6860d088e 0xf4c295838b0bb6 0xd3c078813f1026 0x93c0e681d10d5a))) (q (q (w 0x9cc13b824104a6 0x208c37c403b907e 0x17543e888a7027e 0x1ab407888710992) (w 0x83c10d8217043a 0x20fc20580010076 0x11b40fb403b806a 0x1bec35680f1027e)) (q (w 0x25c09041f7866a 0xc9c3c5422b8132 0x1b9a122c7130e22 0x91e13e870105aa) (w 0x18e4392835d0b41 0x1dfc3c58428849b 0x12cc1a483a90b0a 0x17243ee85470716))))) (q (q (q (q (w 0x33c06588270aa6 0x102c32780fd015a 0x4453886b0ba2 0x74a01ac03b006a) (w 0x2ec03e82750322 0x85c10d80bf04a6 0x1c3c11c403b843a 0x1143d7819302fa)) (q (w 0x6341a0407d84aa 0x56c18f881c819f 0x56e45987970f76 0x86c10b82bb0825) (w 0x2034139827500fa 0x40cc8255102e 0x1e2409d407d806a 0x4fc1fb85e482fb))) (q (q (w 0x63634a8813069e 0x6cc0c8c4430181 0x64e36f86db0c02 0x180213ec15b0042) (w 0x16dc36f86db03f6 0x104445985950042 0x1fbc24380f283f7 0x64c0108797097a)) (q (w 0x3ce0fd83bd076e 0xa2e43c80210bc9 0xd62079c0f304f9 0x179c1de83b905be) (w 0x22840c9802102b6 0x15c2148c0350332 0x604237844b089a 0x6cc3e680c10222)))) (q (q (q (w 0x1b5c30086230bca 0x1b7c36586e10d0a 0xba060c0210dba 0xef43fe81e5081e) (w 0x9f40fd80d1019a 0x1e7c2344111825e 0x14fc0f2820d028e 0xae445c4147825e)) (q (w 0xade09b83e309c2 0x1f413e81cb0319 0x98412e8277119a 0x21c213ec03504e6) (w 0x102c13e82b991f6 0x1ff4017427d8002 0x33408883bd0132 0x72c07981fb01a2))) (q (q (w 0x9dc00088cd00fa 0xd413e827304c2 0x3f4056814081e7 0x4462f2833502d6) (w 0x90403e800101e6 0xd4139826104ba 0x1bc07281f281e7 0x201c04980fb041a)) (q (w 0x72c0ab815f0226 0x9cc12e8277119a 0x1bc47d882280df 0x98415c80f300df) (w 0x102c466827304ba 0x39603e80350002 0x34003831f0029 0x1fb43ff86fb0022))))))) (q (q (q (q (q (q (w 0x3044598797077a 0x2b425380c8802b 0x3f428585a90f4a 0x13ac2f68797091e) (w 0x8439d837d02d6 0x1bec2f2834f066a 0x21c400a86811052 0x5f413a40158816)) (q (w 0x20b2060c11304c6 0x8439d82630962 0x1a0441485e51046 0x85c10e80150182) (w 0x664072820f0436 0x5603e80350002 0x3343cf8099028d 0x2174010815b074e))) (q (q (w 0x14fc0e582910326 0xd400088cd0332 0xa2c177818c8183 0x2340b780c10e92) (w 0x9dc466807d002a 0x66420580010572 0x1bc01a827304ba 0x4466827304ba)) (q (w 0xd400a808d00fa 0x44200ac001040a 0x9dc120825d039a 0x10a2037c273059e) (w 0x34003846b0b36 0xef43ff84dd0022 0x17b445984b10b52 0xd3c19a80210e76)))) (q (q (q (w 0x86c10785e51026 0x1bc10e8871042e 0x1f400a81991142 0x3062058001006a) (w 0x235c307846b0b35 0x208c08a826309be 0x17b406084b10b52 0xcd417a80210e76)) (q (w 0x20e42f28813069e 0x83c10d8217043a 0x66400a88a100de 0x603e80350002) (w 0x5612e878911b9 0x58a01ac1cb10ed 0xda4269406f842e 0x1dfc40583d5098a))) (q (q (w 0x17bc2f680d70422 0x12cc01082490f46 0x131421c84aa80fb 0x16143bf885f0183) (w 0x3261a483a9072a 0x16fc3bf80c105a9 0xd242ed85e10aea 0x1641a682ac8183)) (q (w 0x112c1c0838300b6 0x173c262808500ba 0x1a5c377886d0c5e 0x17bc2bc878d0b96) (w 0x7a40e781da80b3 0xd140eb813c80b7 0xb14256847308ea 0x16e425984230f4a))))) (q (q (q (q (w 0x3362f7885f0be2 0x39643f8053103d 0x1abc22187730ced 0x1e3407285cb098a) (w 0x5c2079c511005a 0x3cc2cc81118722 0x1142b982fc81e7 0x19e406686650a5e)) (q (w 0x197c220802d0332 0x177a022c67f0cce 0xcec235866f0792 0x1143e186430936) (w 0x83c33f863f0cee 0x1e342e584c50882 0xe0a022c02d0f26 0x46c02d40f581ea))) (q (q (w 0x217c16284ad0502 0x10e407a405b8bde 0x2bc058877300b6 0x131402286b1108a) (w 0x172c3d985790f26 0x1e3427585ef01ca 0xecc31a4045805a 0x2124397875d0caa)) (q (w 0x144402280f280b7 0x2be173862c808b 0x1162cc81110089 0x141a07ac3910c79) (w 0x1ac428488450162 0x4462cc802d0f7a 0x108c22c819d0879 0x45604288be8227)))) (q (q (q (w 0x167442c81130f19 0x44e23681eb0b62 0x172c2ba88f905d1 0x1d0443582b90f16) (w 0x8415c85ce8237 0x1d14259811b0daa 0x439e87410e86 0x20fc07084308237)) (q (w 0x3ac26941478fa6 0x9dc39f8241031e 0x131410780cd04e6 0x1bbc0cc8871014a) (w 0x1d14259871b0d2e 0x50c2ed85cb0042 0x40a386d50e7a 0x23ec00087430a7e))) (q (q (w 0x1b6439840eb8236 0x1734089880b0cae 0x46e259878b0886 0x1ccc1e480c10a55) (w 0x306259811b0cb2 0xc3c18c83070e21 0x13a41e485db07fa 0x19543ac87570e5e)) (q (w 0x44a08dc0c10c1e 0x18e431b81638886 0x46e08d83910c6a 0x5e40b8c22b01fd) (w 0x14fc08d809102ee 0xb8c0b840918482 0xcf41fe87610376 0xa741e48901061e)))))) (q (q (q (q (q (w 0x1c0c32d87650e6a 0x904051853f0122 0x2464358295035e 0xacc154808300c1) (w 0xc3c2af857505aa 0x43c14e83911202 0x1d9c39b88150eba 0x1d4c3b486170c7a)) (q (w 0x1c1432e87070d56 0x4c40a682950122 0x1f6c1288253035e 0x664435827304ee) (w 0x1e8a030c0eb0146 0x1a541c883c9068e 0x90412882f5027e 0x46e13481d28123))) (q (q (w 0x83c435809104ea 0x18401d82170436 0xc3c3c141718332 0xe440bcc9010996) (w 0x1d9c40a829d0366 0x1d5438386170c7a 0x6cc113817882fb 0x18543b2829d0722)) (q (w 0x5c43a887030c76 0x83c01d829502fa 0x28c0cc886b00c2 0xc3c2b1406181d6) (w 0xa741e4890110e6 0x229c12082950c9a 0x1c7c374872904e6 0x204a0b8c7190e4a)))) (q (q (q (w 0x5c410d82170506 0x6cc22181130e46 0x1c9c30387210e4a 0x3ac05180610e52) (w 0x24041cf406190d6 0x244c0304113883e 0x1572030c0eb0332 0x44a0b8c42902c6)) (q (w 0x1b4a0bcc0a3067a 0x842ed862303de 0xba0bec0d70a56 0x21d41cf8293114a) (w 0x842f9418d8836 0x18f4371873709ae 0x1c940b187228327 0x3f20cec7290e42))) (q (q (w 0x83404c818d01ce 0x55c13280bb03ca 0x9dc3ed818f0f12 0x184075891304e6) (w 0x10fc0e440e78332 0x1cc41c880c882af 0x12cc0ab87570c6e 0x16d426c86dc8193)) (q (w 0x1e8c264877f0042 0x3241de841b070e 0x9240a040c98966 0x32436f86590ede) (w 0x44c18780fd015a 0x20bc3d140c9852a 0x8412080d702af 0x6360d7853d04ea))))) (q (q (q (q (w 0x172a0d9c5d102e1 0x72e36f824d0286 0x3f405d80bd0365 0x72c0c6819d0192) (w 0x3ac48980e7041e 0x18a05dc0610332 0x18f437188150722 0x72c05d872900c7)) (q (w 0x244c03080e7041e 0x6ea05dc19901d6 0x118205ec1d30312 0x2f413a88670316) (w 0x244c14a81130fd6 0x62423040bd8436 0x32613a81d30556 0x841c887a30d59))) (q (q (w 0x97c1f585e505ea 0x244c05d80bd0192 0x66429f806101d6 0x39c10b821b041e) (w 0x1b6c0b186dc8177 0x18dc3c884d8817b 0x1e4c2db83870722 0x12cc05e80210942)) (q (w 0x1dc2031c19d00c6 0x18e0e58063031a 0xaac0c4802b08c9 0x215436840bd83a6) (w 0x32606b8021068e 0x62c0cb802b08cd 0xf8405e827510ce 0x18c036817910ea)))) (q (q (q (w 0x66407589130176 0x86c107853f00c2 0x89c1be402b81ce 0x1b843b283910042) (w 0x83c015863b0e4e 0x664075891301ce 0x2bc30c402b80c2 0x186259839110aa)) (q (w 0x35a031c1a90e65 0x8430140af8792 0x193401080ae8177 0x1b4438c83eb015f) (w 0x148a05ec2410e52 0xf2406b80fd015a 0xd3c35686951026 0x904129824f01da))) (q (q (w 0x5c2045c08b04e6 0x1f243a3800d0022 0xbd440983350722 0x16340d7805f0d5a) (w 0x24440940e784ea 0x24612882530d5a 0x3f423080cb0241 0x39c2458139101a)) (q (w 0xd3c29f80910b1a 0x28c045820f042e 0x1f7c43580350ba2 0x5c2045c0eb0056) (w 0x24613286fb114a 0x1cbc32a82d10461 0xc3c38887590eae 0x44c158856b0182))))))))) (q (q (q (q (q (q (q (q (w 0x129414a80dd00c2 0x3f405680050122 0x90447d85d10332 0x2f413b818f035e) (w 0x1972002c03504e6 0x1a842528141016e 0x1437187370d5a 0xac47d808b006a)) (q (w 0x9cc13b818f0482 0x14fc266400581d6 0x11b42db81ea8123 0x1d943ad87610942) (w 0x24400286e10ed2 0x122c0d7808b0332 0x28c1398277031e 0x191a002c0eb11f6))) (q (q (w 0xb0a060c6d30792 0x173c21440bb8176 0x1a1c43084b30042 0x151c2e485530fba) (w 0x1744002807b04ce 0x1e4a002c8fb0116 0x3c440980210722 0x1634065c5e505ea)) (q (w 0x174411a80ca81cf 0x83c10b80e704da 0x23ec0458035000a 0xf2409f40058056) (w 0x3ec05680bf0752 0x15d42c084d70102 0x204c2d083490b96 0x1ab417a80f10d2a)))) (q (q (q (w 0xae1078217069e 0x160426b88df0751 0xd2429585db0aea 0xbd434a88130792) (w 0x93c09f834f0d5a 0xac139824104a6 0x23ec3e9883f10d6 0x85c0e380ca8057)) (q (w 0x1f4c1398275041e 0x22e002802b11f6 0x15f405fc8f909ad 0x204c2f280210f7a) (w 0x23ec3e982f50d2a 0x12ea073c277031e 0xbcc349870b069a 0xe041c18037056a))) (q (q (w 0x10bc26982b3070a 0x176c2bc812b098a 0x17bc14983570b96 0x106c010839f0f1a) (w 0x25c0be83bd0182 0x25e03084b30102 0x3b60f8853b0419 0x20414a80970325)) (q (w 0x25e0cc824101da 0x1ca436880af0e31 0xa540898329012e 0x90447d80e7094a) (w 0x14015808b0ba2 0xca41d1409781d6 0xd3c25282950226 0x1f4c13b818f012e))))) (q (q (q (q (w 0x22c075800511f6 0x1e4c01080c0812f 0x2be25980610192 0x84073c90306f9) (w 0x2bc31e86e30722 0x90406580e3032e 0x19341e480c8815f 0x2bc394871907d6)) (q (w 0x65c07340af8482 0x1b841a783910042 0x9b4057863b0e4e 0x23ec3e9820f042e) (w 0x22e04580050056 0x22c13b81d1012d 0x1ec095408b800a 0x2be089828f012f))) (q (q (w 0x25a073c07b0d0d 0x25e20d839f0526 0x1e438380d70e05 0x8404b83bd07b6) (w 0x4dc057833301ce 0x9040c7888704ca 0x23ec13982770ba2 0xb2408940af84ce)) (q (w 0x322076c41f0946 0x15c41940c982ae 0x3b424680c90c2e 0xca41d180e70042) (w 0x3b42e8833901da 0x71c13a8241032e 0x2bc10782170196 0x23ec015808b04ce)))) (q (q (q (w 0x1607580050fa6 0x18bc04285770f79 0xb438d867110e2 0xdf43d188148057) (w 0x2be0c1863c8117 0x39e33f88650e6d 0x9d410d81990235 0x21426b40eb84e6)) (q (w 0xd3c17a88130237 0x3ac0e287a70d2a 0x9d401685ef0af2 0x1413982170436) (w 0x19f4200865a81d7 0x17e2095c63b0e4e 0x100409f41098212 0x1e9c34a82f51026))) (q (q (w 0x94c12780f3006a 0x1ef4075850904a2 0x35a075c005005a 0x55e3a187450c9e) (w 0x15ea0b1c52b0f6d 0x1f1c19086ed0792 0x176c0b186430736 0xef420e802d0f1a)) (q (w 0x144401687b701ae 0x8743ed81310142 0x904129819902ae 0x1401680eb11ce) (w 0x181440941638002 0xfcc34a834f0d5a 0x160c0b180350112 0x94410e802d0bda)))))) (q (q (q (q (q (w 0x1407588e7049e 0x3ae18782288113 0x90c20f86250c3a 0xe1c42a83910712) (w 0x200a0b1c7a30192 0x1b8c39b8171810a 0x58c33f86170c7a 0x5c439a417d805a)) (q (w 0x18ec33e86150dc2 0x32c0e2859902fa 0x86c10b81af049a 0x2241398275041e) (w 0x172c2d880010056 0xb43de85090f1a 0x33436f4171800a 0x131437e86a30ebe))) (q (q (w 0xef420d83870f16 0x32a066c0d70966 0x3ca0bec20f0436 0x9fc32540f3800a) (w 0x19c00f82b50c82 0xb541e48521075a 0x7e22f83490566 0x1bac349844b08f1)) (q (w 0xe7c1ab801f0e66 0x30426981550836 0xcac21784c5077a 0x18406480d70966) (w 0xa5407381e70226 0x1e342ed85cb04ca 0x17b42c185ef0af2 0x7e12087bd0a12)))) (q (q (q (w 0x1fc449811b05e9 0x17bc2bc801f04b6 0x39c10780c8803f 0x7c0e2845704ee) (w 0x2f412087bd0a12 0x9bc095401f805a 0x3cc01a801f0e6a 0xb43de850902e2)) (q (w 0x4002802b0112 0x75c0a681a4803f 0x134c1e185210862 0x12cc06b80b90442) (w 0x1d0439581570daa 0x1c6c3a187450ce2 0x176c2e586ef0d2e 0x334345402b8f1a))) (q (q (w 0x10ec0ce84e90f2a 0x6643c4853f04ca 0x16a43c685db0b96 0x63c01581af0bda) (w 0x874139824104ee 0x140168089003e 0x22bc2bd40678002 0x35c1de83c90836)) (q (w 0x16f41de82c28183 0x30438386e30cba 0xef42de40c18692 0x30439b86ed01ae) (w 0x3061208265026e 0x1bcc0eb80eb0839 0x14841de83c30d36 0x4e405c80d70342))))) (q (q (q (q (w 0x1fc44985e50d5a 0x16c406081270442 0xb42f685830f1a 0x19c01a80bd0482) (w 0x9dc0c7802b035e 0x7c10e82730482 0x4002802d0112 0xe6c16d871480cf)) (q (w 0x89c050869f073a 0x9dc0d787db0c2a 0x1d943818751043a 0xa3418982d6817b) (w 0x8a40ee85330a92 0xeac1a1806b08ee 0xef40f384030542 0x6842de834f0cb6))) (q (q (w 0x5a43b080bd006a 0x2e40a0852102d6 0x1b843b487650e6a 0x1a9c3a787270cfa) (w 0x19c38087510e06 0x9040d7818f0056 0x40cc827304ee 0x16c400f821d0112)) (q (w 0x17b42c1878d0bb6 0x1c6a00fc005005a 0x1c32015c00100b2 0x14fc3ba806d0d3e) (w 0x11b401a873f0c16 0x93c0d784d30862 0x9cc13b824104a2 0x16c42ed802b043a)))) (q (q (q (w 0x19c43a084b30f1a 0xb400087430e8a 0x186a015c01f000a 0x40c32e40679182) (w 0x40c32c40898cfe 0xe4440940bd8cf6 0x714060c2eb05ea 0x9cc13a820f042e)) (q (w 0xe441b7411b806a 0x1ab4409810301ae 0x93c09f82f50f4e 0x46c120825104a6) (w 0x1401680f3006a 0x93c1a740f3803e 0x144401a811b04a2 0x3ce002802d01e6))) (q (q (w 0xef41d880d70e0d 0x2841ce839b05ba 0x173c3a3414d8262 0xef420d85bd070e) (w 0x1ab4078813901ae 0x9040a687db0df6 0x874139824f04a2 0x5a61d882dc82af)) (q (w 0xd3c050839d0736 0x93c0ab87510e06 0x3cc10e827304a2 0x1401681990056) (w 0x96c218402b803e 0x1d04259805881e7 0x438d87450ce2 0x90c0754059805a))))))) (q (q (q (q (q (q (w 0x1b9c368841f0726 0x58c1c3862b0d1e 0x1682075c0c90f46 0x3ac394863d01ca) (w 0x9d410781af049a 0x1e342e585b104e6 0x2bc33f40e5805a 0x6740568795019a)) (q (w 0x13343fe87cf09d2 0x4c4245826507c2 0x6bc0c787890a7e 0x7c0cc82770fb6) (w 0x16a43c685db0b96 0xb43de85090bda 0x16407282410146 0x442057c0050056))) (q (q (w 0x97c33f863d0112 0x83c10b817d0192 0xb40728241015e 0x2be002802b00b2) (w 0x37c225827b07b1 0x1bec003800d0022 0x69433d40cd84ca 0x37e336865f0cce)) (q (w 0xe1407b810307b1 0x18741b440e5810a 0x10b422580e50c4a 0x1c92072c58705e6) (w 0x39434786e70452 0x3340f3825b01be 0x131414d835702aa 0xfe41878387073e)))) (q (q (q (w 0xbcc20e841b10ea 0x35c26983bd085a 0x172c2d884b30192 0x17bc2bc878d0bb6) (w 0x90401687bd0a12 0x22fa066c18f035e 0x21412d865d0112 0x1ca431e86e30d5a)) (q (w 0x14240c780cd0cfe 0x452066c02d0f7a 0x18f4371865d0112 0x32422b867f0e52) (w 0x209413b820f02fa 0x408d8241019a 0x1ef4284801f0742 0x140158059005a))) (q (q (w 0x22fa02cc0af006a 0x89c2af40898206 0x196c1f0841d061e 0x1d941c880850112) (w 0x18ec393867d0dc2 0x7c00080590e86 0xac3de85090f1a 0x159202cc005005a)) (q (w 0x5040b3846505be 0x10c412d86510162 0x11b439f8891006a 0x1b5425984d308d6) (w 0x43a286710e82 0x904016878d0bb6 0x2be1398277031e 0x63c120814d03a5))))) (q (q (q (q (w 0x32610e827304ee 0x99423683150669 0xed202fc18f00be 0x16f43d482890ff6) (w 0xe6c02f813704b6 0x134c1de841d0836 0x9042ed84b30a56 0xcc445d841e80bf)) (q (w 0x3362de83db07ba 0xd402f87550e0e 0x7c0cc80af0192 0x14016802b0f1a) (w 0x16410e827704e6 0x33400285110057 0xac3a887430e06 0x7e00f800100b2))) (q (q (w 0x1942015c12d0121 0x9dc044818f01e6 0x1ef4107850904e6 0x18bc36a87a3010a) (w 0x1d14338814710e2 0x1663e9871b0e86 0x17e10782170181 0xbd408181d10089)) (q (w 0x94c127813f0ae6 0x20fc02f827304ee 0xb400f80590fa6 0x17a044c001000a) (w 0x1f4c1398275038e 0x18fc087804480bf 0x1430d85fb00fe 0x42203fc01f0fa6)))) (q (q (q (w 0x1402280670206 0x2463e1841c808b 0x135c1a740af87c2 0xbd404280af1126) (w 0x1fc02283eb04b6 0x7440c787d3000a 0x15e40008059003e 0xb400f805f0bde)) (q (w 0x11403f4085800a 0x38c0cb80ed0672 0x214412827702fa 0x402c808900be) (w 0x11600f8005005a 0x142402cc105117d 0x8c3de86510102 0x182c21886d504b6))) (q (q (w 0x1443e98671028e 0x8741398277031e 0x35c1de809080bf 0x93c1a786ad00ff) (w 0xc42042c241005a 0x35c1de841b0736 0x19d4334867f0cfa 0x1fe016807e8113)) (q (w 0x1b8430a80590cb5 0x8c04087b700fe 0x1ef4284805104ca 0x1f4c13b818f010a) (w 0x904000805f0112 0x7c022821d04e6 0xcd2028c005005a 0x11540b382cd08c6)))))) (q (q (q (q (q (w 0x11ac1628141075a 0x1a5426983490172 0x179435680f1024a 0x8841f580af069e) (w 0x176c120808900a2 0x2142f685830f1a 0x9dc0c7800100be 0x1f4c022821d04e6)) (q (w 0x16002802d003e 0x45a00fc6990225 0x143c0ec81d7009a 0x1cfc0b5802908e2) (w 0x16c40f5846b0056 0xd43c6860b0e7a 0x1d0436a84310042 0x66437787390e86))) (q (q (w 0x6bc13982410002 0x170c446402984ee 0x1f040174045890e 0x4c43f1804505c6) (w 0x13613982610ba2 0x110c18c819f0abd 0x14402686ce80a3 0x1b3436f86db10aa)) (q (w 0x28c01a86d10c02 0x125a028c27304aa 0x10a418785cf0986 0x44c43082130aa6) (w 0xa3c00780130dd2 0x192a02cc78d0b62 0x17e38587090d22 0xe0c15982a50e5d)))) (q (q (q (w 0x18d41b1862c80ff 0xe1c1c8841f0c6e 0x3fc040861f00fe 0xef426d802b00be) (w 0x664026817910ea 0x954051803504c6 0x344017405f84e6 0x17c1ef82670f9e)) (q (w 0x15e42c1856900b2 0x842f785ed0be2 0x9dc09881af00a2 0x95413080290ba2) (w 0xbe002806f04e6 0x1343c686270e29 0x18543818277035e 0x89c3708021006a))) (q (q (w 0xbc13982550eca 0x95413080290146 0xbe002806f04e6 0x11ac26d88e90929) (w 0x11602287e2809b 0x190c022800900b1 0x16c4357804d0056 0x28c0cc81310f1a)) (q (w 0xa40d7802f005a 0x1bc13b803504c2 0xae002827304aa 0xb63f487d70839) (w 0x3c00986b50cd1 0xe741cd802d0012 0x57c01580a106d6 0xa413b8131006a))))) (q (q (q (q (w 0x1bc139825504c2 0x223420d400f800a 0x1e9a015c3df0027 0xb60108401017e) (w 0xd2416183bd0025 0x160c026802b0d2a 0x843c685ed0b62 0x17941a786fb027e)) (q (w 0x6bc014800f0bea 0x9dc12a826104c6 0x3e002806f04e6 0x11fc067804f1109) (w 0x4e40b87af0276 0x14b422684430035 0x17c41be873f096e 0x840c0808d014a))) (q (q (w 0x1d0436a843110e2 0x6e34b87390e86 0xb427083f1027d 0x1e4c284857d0962) (w 0x1a541c880210f7a 0xd3c40982f50bca 0x106c21b84e08053 0xa404680e88057)) (q (w 0xac1f484bf07be 0x9d40d780130036 0x3c107821b043a 0x6e002806f0002) (w 0xf1c01e81190a95 0xeb404180870282 0x135c05b82470586 0x17bc2bc83910692)))) (q (q (q (w 0xa601085ed0b06 0x1c00680110425 0xa434a83df0ffe 0x1e4c215844b096a) (w 0x4fc1c8802106fa 0xd3c37d82f50bca 0x98413185f50862 0x87400d824104aa)) (q (w 0x4007820f0436 0x1792006c00500de 0x4fc1a4872d0176 0xef41ef83f10d2a) (w 0xd3c00084310056 0x3e03787d31072 0x2dc34a83df1021 0xcd40b58141015a))) (q (q (w 0x98c45085e5027e 0x204c007824104aa 0x20e43e984310272 0x1bc0008199001a) (w 0x7c20f4001800a 0x1c8c1c88636800b 0x7ac3c0878a801b 0x462cb878a801f)) (q (w 0x191435c80b30a45 0x3a00dc6c70d92 0x4fa00fc46d0966 0x3c435682f500ea) (w 0xb60ba81228053 0x1b6c30081910da9 0x1cf2017c0210dbe 0x1d143a18741021a)))))))) (q (q (q (q (q (w 0x1b441c586d4807b 0x185a017c021005e 0xe4431c404580aa 0x22c113404d8e4a) (w 0xe4431a405186fa 0x4ac39a40598e42 0x7a02fc0e70966 0x1b8436f86db0722)) (q (w 0x1b7431186d10dc6 0x18f405888ac803f 0x173c23682f70cfe 0x13a203ac02103d6) (w 0x1d8a03fc75d0492 0x7ac2e7807507a2 0x1d6010848500fe 0x7ac23680f50e51))) (q (q (w 0x1d603a800d00b2 0x18e436188ad0cf5 0x176c28480750e4a 0x1e343de85b10b96) (w 0x220a03ac01f0042 0x1b3a016c02d0372 0xe0c36982a500da 0x1e2c2e585750566)) (q (w 0x1b6c23e83910966 0x1b4437186e10dbe 0x91203fc53f0c46 0x142434f805f00da) (w 0x1ef440f85b10b96 0x14fc22185cf0f1a 0x1c84036805a80bf 0x19dc30780550e22)))) (q (q (q (w 0x16e29f805f0eb6 0x160c405806d00c5 0x15428a87130fb2 0x1b0c33d86590306) (w 0x1d9c39286130c72 0x8429f805b0eca 0x18ec080863c80b7 0x92443940638c32)) (q (w 0x18c1c887290c9a 0x125c1878419077a 0x110c3c685b10bb6 0x134031c3870042) (w 0x13603f805b00b2 0x1b54300811d0c8d 0x1b7c36b86cb0d0a 0x16e01086e30dc2))) (q (q (w 0x5da041c185098d 0x1402042c25102ea 0x134c2f0877f0f16 0x1bec17a846d0722) (w 0xcd440980f10d5a 0x21e120824f04a2 0x11b442a84b30021 0x1b8c37086df0db6)) (q (w 0xfba008c6dd0da2 0x147429b8215022a 0xbdc40f81ed036a 0x173c217848502a6) (w 0x14243c685cb00a2 0x1434221876d0f7a 0x23ba028c0210bde 0x18ec45f842306f2))))) (q (q (q (q (w 0x2261c886190c36 0x22417b85d70e51 0x1e342ed8051001a 0x1ef428485ef0a1a) (w 0x45432c400d8042 0x3439286390cf6 0x1ef42ed850909d2 0x1d400880210f1a)) (q (w 0x171a006c241010e 0x461278251010a 0x1d743ad807d0c69 0x1214028869d0dee) (w 0x146010878d0b96 0x18402a806d1081 0x17dc30d863b0c7a 0x11e2030c0210722))) (q (q (w 0x6dc10883930732 0x181c31584d3098e 0x1db43b582f70e52 0x14402c844300c2) (w 0x172c2ed850d0a12 0x14fc3c685ef0f7a 0x19ea028c07f0042 0x1c9431c86c30a36)) (q (w 0x1fc010804d00a2 0x90429f800d0022 0x93c12885c6801b 0xa42184011871e) (w 0x83c10b802985d6 0x1360dc81bd04e6 0x134028c085010d 0x136438853f037a)))) (q (w 0x944107821b0051 0x134412827504ee 0xe2c254402990e2 0x7dc078814b0bc2) (w 0x21428c86fb0862 0x9cc18181bd049e 0x14fc014821d04ee 0x14c22500d2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8590704687),(2,123709018464408),(3,1026919682631073927),(6,23021327183671081284566105775618909641025419329568),(7,4280153591239049674800),(8,851275998359699502),(9,76473413374560222248837288),(10,1139542659268198544),(11,95663820357678),(12,916177787583101432530488442964),(13,5111707014571378301869736046477343),(14,8301953677456122576942),(15,76171182126821596178366512),(16,516155),(17,851279845644222608),(18,1835103),(20,623994323613992140222336057390),(21,1139534415548350644),(22,8670987631525918793896),(23,594278925565718316632932483104),(24,132505044328583),(25,9298172425882526007359),(26,1384593),(28,9335133493863080427692),(29,72542449092422917101428880),(30,76171182081736117989343294),(33,113809856487558),(34,1134986279256711199),(35,1058452576805413023),(36,13651113095330943262770),(37,130307833077937),(39,1026923531391565992),(40,5111761499650360449122418346360960),(44,10201383001),(45,623994323613987636623782379583),(47,188590712400095026868356739999267879735409299006406704),(49,343042013558119692561406021355369864323120),(51,5829873772406635765784),(52,1135039062526509102),(54,9298240006267967594703),(55,2072757),(59,120960977551507),(60,8892357587952331268290),(61,14698143883),(62,174245343383711539885586200857215072706585),(65,284384107951089109857325359643142087811400273578442786),(66,76171182131347188522377391),(75,4564086920634979549478472220033158),(78,1860048775424000070),(79,35063018196907348929789977),(80,123709555024025),(81,15101173912),(83,68917073743777711762563266),(84,941344690761965702),(90,846779546028163211),(94,8855148809891132743705),(98,76171219020331187833503945),(101,5111627788222843427604947618480184),(108,837756402579759239),(109,539798683541831705747122258066),(112,1532085),(119,1022418832051265708),(120,1135006073687965813),(124,579422437386288075773136437442),(131,9334899280843732582573),(137,123709018407064),(143,8892141388229699272872),(144,873792345753075846),(147,8855288428079671877744),(148,14631419999),(156,107214464712872),(157,9335133493863080427697),(158,259998541189180248672323338274),(159,810742502202245148),(161,227057741840443),(165,98967926202470),(168,1540277),(172,101716571013289),(173,39881261825121890560614788444459614240),(176,5111761478492793353124326016794686),(178,16175136941),(180,68917073739274661890949314),(183,837765199746654367),(189,1139542662825058485),(190,623978001676549788579444818014),(191,8412701700842472407194),(195,5111761478492498133144509994221600),(205,8620303888645783627377463232553007),(212,63145348290971402350547985950191345693),(216,38689795655751236520992824),(228,14020088509202183315548),(237,1378133375302656018),(240,101716705271910),(245,1657386792527913008),(261,68915929865478614002499718),(272,12147990681),(273,309519770608105091763265830959),(277,873792346625597578),(278,76473450479740094625972418),(279,139103322202320),(281,8892326058356624605360),(287,8855148803289835233310),(290,13873086582490900660302),(293,316950433158366410535554383914),(307,14698143891),(309,109412398870107956040917039),(316,120960977633482),(325,326705303637966283191929257871357973823520),(330,1135030815786868892),(339,1026942225639678146),(347,76473450407667105881620661),(350,8412701699742960730266),(351,121506236194840),(357,139103053267039),(361,70730278001252019864174786),(364,125356406612143),(365,71032804631083553853604034),(369,15772278923),(374,1013427025824710702),(378,810742502202212376),(379,16912392278),(381,7464550728467797449364106182524944),(390,113810124922975),(392,8892357587952868163778),(410,1053941280395296874),(413,129207314809039),(415,68917073748282960456048834),(416,1026919682631098536),(423,98967590600818),(424,1058466873409741007),(425,1058466323519676623),(426,14228807826),(430,138554572185712),(434,16443400372),(438,846777896760860839),(441,101716503920686),(447,927840490828922958),(455,102266259095598),(458,34760011924706101771681818),(466,123314123386407213708361757),(482,13614273655877214765116),(498,8412728727938734350530),(499,71032730817082911062605962),(501,103915124400214),(503,138549069258782),(506,111229477015901935061671984),(508,123709823770769),(511,1080994218401956011),(516,13825720415),(522,16175112368),(523,1053944579131490442),(528,1103511116020621519),(530,76171181577331859809353784),(531,711649014735487006),(532,80273610948710),(535,206716776783960),(536,1008905284121591904),(539,16443449524),(552,15638003880),(553,139104060408020),(573,38689795655751236521017400),(576,1026944423991722129),(577,139104395583661),(579,1080994218401956012),(580,13356005721448725102666),(584,139100771778736),(594,12349513885),(599,103366643761299),(606,1080977169931051089),(608,711654512695975969),(614,8707921672960638042284),(615,76472970792326687394119834),(628,114857251103395483231240252),(636,35063091988392191936053318),(639,96217804775510),(640,98967590600806),(644,3514655),(646,3449191),(652,851277642123919406),(658,990912328437547147),(659,123709756661965),(661,1711436585595797564),(664,13651113095330943262802),(668,3350841),(671,227),(672,1026942225639629000),(675,80273610948722),(677,2028448957264014187361744988487686),(678,2777395),(679,129207314800721),(681,1080944184179867760),(684,9298244509318241714379),(685,9335151511563212128460),(686,1053922586415644778),(687,1855545175863656528),(694,8412728729038447247554),(695,76171219020332837100937416),(698,3383639),(703,12617900177),(705,3416411),(708,3514715),(709,132506252411087),(713,1026919682832433299),(716,86871082975279),(721,119857438867551),(722,68917073739269163795890329),(723,14630862943),(727,9297996781648164020380),(729,120960977199251),(731,3481969),(735,3383667),(736,626466576952150700959834169538),(739,810743601982406702),(740,80273610948694),(743,4280153588489666625598),(744,1302663),(748,76171219020332837100945608),(750,209465555796030),(754,837768498281513018),(756,14564253830),(757,1715930838837510218),(758,228707009282110),(759,230906032537662),(760,233105055793214),(804,4563851680894539219381444634198076),(816,16980517051),(835,837749804301860922),(836,1715935237286715480),(838,1135020366399242287),(840,856689267271199337875698573341),(842,981883686357368922),(847,111225898279992691517685777),(852,37783175123059703584325706),(854,1135006073687965820),(865,8855274911783164182555),(893,1080962878159519856),(949,196819561537603),(959,3449209),(962,68915929865480813361356946),(965,1693417239149863000),(966,227057741840446),(971,38689205319405182097276960),(972,4280153588489935061062),(974,8264843959342521901073),(976,103365771362350),(979,810742502202261534),(981,8412692695292820635842),(982,13392912720395093475376),(984,38689795660254835611516976),(990,235304079048766),(992,1302675),(995,8412728724089973891266),(996,37783101309059610951745584),(997,132502896615594),(999,8412728728488691384474),(1000,3514721),(1001,1974441),(1002,14631026783),(1003,76472675612895760893886644),(1004,3416379),(1006,1134987379708313724),(1009,9335079445721628926146),(1011,9335079445721024839833),(1014,16980345005),(1016,927821796849270879),(1019,138549069316191),(1020,76171182131347190535807180),(1022,14765744323),(1023,16980418780),(1026,132506252337354),(1028,16979976365),(1029,3416445),(1031,1135006074023149614),(1033,98967590600790),(1037,810742502202146832),(1039,138548129734672),(1040,1053929181136314398),(1042,1482928),(1044,16979959953),(1046,9335151511563211866284),(1048,138549069357086),(1052,16980517037),(1053,95668115595310),(1054,15369224287),(1055,16174768301),(1057,13087522911),(1059,1433769),(1060,837756402579324955),(1061,16107962497),(1064,16913268865),(1066,837753099548024890),(1068,3383659),(1076,1085492867206873261),(1077,14698373279),(1080,15033630809),(1081,14020660473500275490876),(1082,15101296841),(1086,4198775729018956614865915641847833),(1087,1134993975368638494),(1088,139104060407925),(1090,139100771729578),(1094,139104060408025),(1100,1080981022584717456),(1101,12685009069),(1103,139100570378413),(1105,139104597278829),(1109,1139544861244612796),(1112,16980025520),(1114,38689094629935189986885658),(1118,708130114515660456140170567702),(1122,38689094494794762149904406),(1125,97318457368710),(1127,1139536061862895788),(1131,16174776465),(1136,13577744960948678787176),(1139,1540249),(1143,1612350795918622790),(1149,1302681),(1152,15101239504),(1161,8855450560964926316688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1302656 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb437d87c90669 0x6e40f08871101e 0x83c10b815d035e 0x94c139827511ce) (w 0x4034853f0052 0x83c10b80ca8053 0xf2026c1b9037a 0x21c40e0805b02c2)) (q (w 0x1b5428488bc807b 0x61c3de86710ca2 0x1e74338402f805e 0x24c01784c10c16) (w 0x9cc13280230102 0x7040dc803d043a 0x20942d7402f835e 0x842e7402f805e))) (q (q (w 0x179437d80f10296 0x21c4026827304b6 0xf60dc81bd005e 0x52c010838b0b9d) (w 0x49c2f2843101e2 0xf447384ff0442 0xf601781bd0372 0x97c02dc21d02f9)) (q (w 0xf4412827504ee 0x40348029005e 0x9cc120852a8053 0xef42e680331016) (w 0xa5443a878b10d6 0x188400e84b30722 0x5c36486b70d82 0x28c00086c70d8a)))) (q (q (q (w 0xe443e4401d8052 0x203c17a86fb1026 0x83c10b81e1066a 0x6f40d78273005a) (w 0x6f4028802d8372 0x76000853f003a 0xe7433181690035 0x4401a80a11226)) (q (w 0x5c35986bf05da 0x9cc12080290002 0xf140f5401b843a 0x52c042833508da) (w 0x1bec12081af0a7e 0x3c40c7824f037a 0x1464407801b037a 0x874139818f049e))) (q (q (w 0x6e1128001003a 0x171c01981c50075 0x760ae8217002e 0x239c00e853f0059) (w 0x400d825304e6 0x3bc028401b8052 0x94410e821b06e6 0x400d827504ee)) (q (w 0xc3c00282448037 0x16c4221855f0d3e 0x11d409e40058b96 0x134c26283d707aa) (w 0x19643af835d0a56 0x1d9435186fd0ece 0x176c27485cb000a 0x1d9c1de852a803b))))) (q (q (q (q (w 0xe1c031841b0eca 0x13a417d801d005b 0x843c685b10bb6 0x14aa00ec241003e) (w 0x174c40585b707ea 0x12cc221878b0b9a 0x1b8436f86db10aa 0x7e01086d10dc6)) (q (w 0x1e342e78005103d 0x21d41338096800b 0x14ac0d483bd0e66 0x1d943b386590dbe) (w 0x176c3ec8583000a 0x9940e0878d0bda 0x6bc120801f0372 0xe3c02682730ba2))) (q (q (w 0x1600d80290002 0x18d432a807d0db5 0x1bdc3ae875b0eb2 0x1600d80050d3a) (w 0x17c32a81030ced 0x140068067017a 0x6e413281e7003a 0x90400f81bd0382)) (q (w 0x41c7804d04e6 0x16014801b035e 0xef4016885510e5 0x1642ee83870836) (w 0x6bc014801f000a 0xe3c02682730482 0x27a002c0010036 0xbd437d80f10042)))) (q (q (q (w 0x96c1f585e50296 0x6f40268273000a 0x400d838f0372 0xa8c1eb854a800b) (w 0x14ac1a2834d0552 0x15d440583810706 0xdc3c585cb0b9a 0x1a1432386870966)) (q (w 0x1b8436f86d70d96 0x1502006c6d10dc6 0x107420f8309073a 0x157c34f830f048a) (w 0x1e3440f85b10b96 0x231200ec4430b9e 0x19ec361801f820a 0x8400e86590c26))) (q (q (w 0x2a4055400d801a 0x8400f401d883e 0x183c36d86771092 0x741c3800d0caa) (w 0x20404780950126 0x99409b81f90046 0x6e40e081bd035e 0x3610e82730482)) (q (w 0x3c41a780210c91 0x49c40785e50296 0x6f4014800d04b6 0x400d838f0372) (w 0x1410e82730482 0xe3c44d805a800b 0x9d441280010036 0x1e82002c00504ee)))))) (q (q (q (q (q (w 0x209408f400d8022 0x363e9800d0386 0x4d40e3886904e9 0x160008005001a) (w 0x4a008c2170949 0x9d407082730436 0x14330800504aa 0x4c000838e8027)) (q (w 0xa94185837e8003 0x143418788ef053e 0x110c2d885ef092e 0x1bec21181430042) (w 0xd3c40983350bca 0x9dc0a581af037a 0x1444f801300de 0x11c230401b8002))) (q (q (w 0x17c42db81eb08d6 0x4e42f286fb0042 0x9dc0a581af037a 0x4c29f801b00de) (w 0x6e0008005113e 0x1bec28083910361 0x202417a88130bca 0x83c10b821d0436)) (q (w 0x400980050036 0x1e5c43e828a8037 0x1e9c409843105ea 0xc7429c83a4803b) (w 0x1dac21e814f042a 0x11ec3cb8411096e 0x108c217878b0886 0xcd437d85010862)))) (q (q (q (w 0x1ef43e8813f069e 0x7e2f7850d0efe 0x8e409838b0861 0x1e5c0ad854f0979) (w 0x138c235800e8053 0x42c00e402d8962 0x843d3843105ea 0x130400f401d8bca)) (q (w 0x9cc13b82630382 0x11ec00e820f0136 0x10c42f285010042 0x1bc00d8013108e) (w 0x7600280011012 0x98c0e084c10051 0x11ec107827304ee 0x1794010801b003a))) (q (q (w 0x10c437d85010026 0x1bc0008809108e 0x20240378023000a 0x6e0008847000a) (w 0xef41ef86910d29 0xc3c131841d027e 0x83c2c4855f04e6 0xd3c23d87bd0f1a)) (q (w 0x204c22185e50042 0x76404806f108e 0x87413b81af0f61 0xe4420f82f5061e) (w 0x110c00d801d070e 0x179440985010042 0x1bc40488470df6 0x4e0008013000a))))) (q (q (q (q (w 0x70c2418415119d 0x600280130002 0x1bc12a813b04e9 0xfc4131802a800b) (w 0x9d402584e28027 0x6e1f88263083a 0x8f411d81e30241 0xf94012401d816a)) (q (w 0x19e42038722803f 0x9ac23687ac8043 0x1382011c7f709ca 0x8fc0114029805a) (w 0xd9445181ea8047 0xfe41db823f002a 0x19fc42c82cb0b62 0xaf416686a908ba))) (q (q (w 0x102441e8009004a 0x19f433b84231076 0x8a015c5d10cf6 0x3641f0801b07f2) (w 0x5ac33d84430056 0x19dc211883b0cca 0x14fc1f380210cfa 0x101c30d83910006)) (q (w 0x149c41e80090b4a 0x8e2e88409004a 0x9419480310225 0x12042cc402b8812) (w 0x242d2802b0046 0x94293883b107a 0xf92011c5d10812 0x105c19d87c706a6)))) (q (q (q (w 0xc01280230292 0x1744204883d0012 0xdc41bb84f88047 0x66c2e984c50057) (w 0x143fb887f08da 0x84272867d1042 0x19ec33b84431076 0xac007402d880e)) (q (w 0x17440168022801f 0xbe0028022805b 0x1ac00c854d03b5 0x1240e481e906b6) (w 0x17142f184c70956 0xbdc236819b0ba6 0x108c221802f0fee 0xb439387210e4a))) (q (q (w 0x8c11283a109ca 0x662e8883b0042 0xca433080310bb1 0x149c011883d0032) (w 0x6601285d10812 0x95c1b28297099d 0x138c26e8453046e 0x3a016c83d0596)) (q (w 0xfbc23684431042 0x101c33d86770cfa 0x108c221824a801f 0x3c39387210e4a) (w 0x13941ff802d0fee 0x9429380210012 0x6ac0d781ad02ce 0x102400c80230292))))))) (q (q (q (q (q (q (w 0x95c15b400f8ba2 0xc40df85d9000e 0x6ac0b6800f0652 0x149c00c8149035a) (w 0x102441e8009004a 0x22aa007c0230ba2 0xb7c23487f9046e 0x1f1c0bf84210a7e)) (q (w 0x201418483250642 0x1024011800f05be 0x2401285d1107a 0x2400185a68013) (w 0x19f4354867a8007 0x101c21340098cee 0x101c33b400f8b92 0x101c33d40198e42))) (q (q (w 0xe4400440238e4a 0x17ac0e440098cda 0x2420387270846 0xf7c15f87f708da) (w 0xeec1db82cd077a 0x940388073011e 0x3c01180190faa 0x14c2004c0210006)) (q (w 0x1e642e5837b0b7e 0x208443f802b0f16 0xb620384430cfa 0x1dfc24388810989) (w 0x117401485ab04c2 0x186c11f816b0722 0x139420388210cca 0x16941fc85990886)))) (q (q (q (w 0x149c41e8843000a 0x8c3ea80250812 0xb34165883b0042 0x3c3ea82cb00ee) (w 0x174c3c540058006 0x20841f7819b0056 0xa622184070cfa 0x75410688cb04e1)) (q (w 0x17142638049041e 0x88c0cd82410ba6 0xa439382f70846 0x20ec00287f708da) (w 0x24221802109ca 0x1600c80230006 0x164a004c809090d 0x138c22984b904c2))) (q (q (w 0x20f4165800909ba 0x1f5401284090a4e 0x160028003001e 0x1dfc2d885db0105) (w 0x12241c985ab10b2 0x11b422184e50d52 0xa7c04e40098846 0xcfc0e483050bb6)) (q (w 0x108c0128077077a 0x242d2862a8053 0x1c9c17b8029059a 0xb434786e70e3a) (w 0x210c01080050fee 0x942048527107a 0x3c01180190faa 0xb2c03b40058006))))) (q (q (q (q (w 0x3c00282df00da 0x10243ea853f0006 0xee41ed8354800b 0x10c004c0250776) (w 0x143ea800b05c2 0x2382002c4090006 0xb342e983090b6e 0x13941c386a90f16)) (q (w 0xc12005c44308da 0x22aa007c285050e 0x22340998197086e 0xd44243401987be) (w 0x149c1ef888d0032 0x1ffc00f4021804a 0x941ef80210ffa 0x860688524803f))) (q (q (w 0x8e14c82f904f1 0x1dc00480d10fe1 0xb942d987f08053 0x223400c8023090e) (w 0x941ef801f0052 0xf7c20d8003000a 0x12cc0054019804a 0x154c2ae84290a8e)) (q (w 0x1b400185b30fba 0x14010853f0032 0x12005c0250836 0xac344401f84ce) (w 0x11b426884430846 0x157421485470966 0x13943ee85530b92 0x34417080088043)))) (q (q (q (w 0x14001801f0042 0xef429f801900da 0x1ec00240098016 0x24001801f0fe2) (w 0x168c18680048013 0x240948009000a 0x262f4830a800b 0x2e2b784330ab1)) (q (w 0xca40018009083d 0x126a002c005004a 0x1fc2004c433086a 0x4a4001826700f6) (w 0x1d9a001c0050812 0x1c4a002c4f309da 0x13cc399401989e6 0x8627a8430803f))) (q (q (w 0x82a011c4f30cf5 0x36c4424007800e 0xc45a402584aa 0x5e00180168053) (w 0x32015c0030849 0xc000400d8006 0xe02980168003 0xa2016c233083d)) (q (w 0xce402240298692 0xc62798000805f 0x6e002801b1095 0xce14e856d01f1) (w 0x13a01bc3330ad9 0x1d3411c81fd113e 0x22c41a0403b828a 0x1d3401d816d0346)))))) (q (q (q (q (q (w 0x96437d403b828a 0xee0a2803b04ae 0x226c0a2824f0df5 0x52437f801c807b) (w 0x31c2a9401d807a 0x81c11c40438186 0x8e2022c03d02da 0xa43b240418082)) (q (w 0x1ccc1e48725000a 0x13c020855301aa 0x1d9c0a2874d008a 0x1964056803d0076) (w 0x760a4801d0086 0x2014c36d095d 0x7600e803b89ce 0x63c37d403d835a))) (q (q (w 0x1060fa81a702b2 0x7d410d82510df5 0x1410084908087 0x77c0f187850002) (w 0x832022c6ff0e9a 0x10e022801d0086 0x11e10c821f0df5 0xe44015817b0071)) (q (w 0x5b402180470c72 0x83c392803d02ea 0x7401d8045041a 0x85c10d86fa803b) (w 0x5b402082388057 0x7410181ff0056 0x93c42380068057 0xf40b6874d0dfe)))) (q (q (q (w 0x1c4c3d580a6800f 0x9402a84b907be 0x1400d8613105a 0xb6400081c11096) (w 0x8ec0388553004e 0x19ec0b6874d0412 0x7437f81730456 0x6ac01e800702ea)) (q (w 0x52401485528037 0xac0b980070036 0xa9c1194007807a 0x3e00786e48037) (w 0x20a400ec4f30df5 0x96002803500de 0x170420e40278002 0xae3f187c70053))) (q (q (w 0x154a001c8470005 0xb8c07f87c10132 0x10dc01583670ab6 0xc01187e30146) (w 0x1bfc3f38613025e 0x4c4002884b09e6 0x9c000803b0032 0x4600880128007)) (q (w 0x4e002806f0df5 0xc2c05b829f0729 0xfa41ef87c7003e 0xe4400987ed077a) (w 0x1d9432c87e70c72 0x1d3436f86ff0e4a 0x212c002801109e6 0xe00180010032))))) (q (q (q (q (w 0xb6a008c4ed0d59 0x24157800b1202 0x214419483090616 0x2c2f4858a8017) (w 0x3c42883290616 0xc00088510652 0x4e42880008017 0x1f4c41c806f0041)) (q (w 0x2c00fc0010033 0xa43f140218006 0x3c004c3290012 0xc00580210652) (w 0x20e4037837e8017 0xe00580030fa6 0xc38b84ed0001 0xc400340038016))) (q (q (w 0x95408340078006 0x9400a821b003a 0x1c1398001000a 0xc000800504aa) (w 0x2e1278010800f 0x22007c01102a2 0x1bc00c837f0272 0x43e9883f001e)) (q (w 0x6a001c0070006 0x9540054007882a 0x212c00f80128013 0x14062800b8002) (w 0x71c00840138002 0x141398275042e 0xa7401b8012802b 0x1c1c1ee83db0eaa)))) (q (q (q (w 0x41ef800509da 0x70c01640138016 0x3ea00cc4ed0e0e 0xb941d787dd0132) (w 0x1a340b7826708d2 0x1f4c00381c7001e 0x1e400c8017083e 0xc0427687550e0e)) (q (w 0x14fc1ed84e70006 0x41ef80050026 0xbc20e40078016 0x13b40038005001f) (w 0x4e00580010006 0x106c00183010065 0x1d5438388fb0146 0x4003887509da))) (q (q (w 0x126426640198016 0x343568199104a 0x114400c81650a7e 0x19fc20e87d310ea) (w 0x13b400280070026 0x1f3a009c00b0002 0x3c418401981a6 0x1d5438380130032)) (q (w 0x4001800509da 0x184a007c0070016 0x8b4169401389e6 0x1ffc188832f06c2) (w 0x1f5a00cc22f0ffa 0x21d400c80251132 0xc04117841b00de 0x3c3fe80010006)))))))) (q (q (q (w 0x185a003c0070016 0x20e4006400f89da 0x3200cc00f0026 0x642bf80251136) (w 0xc02e8055002e 0xfc06e401989ce 0x1e9c13180fd0f82 0x20940ca80110012)) (q (w 0xce40e888d700ca 0x1c0058025006a 0x3c037881a800f 0x1c001800d00ae) (w 0x5a004c7d30032 0x5402b818b0f96 0x1f4c0048839001e 0x6400384e70006))) (q (w 0x211c404801c8013 0x1402b806f002e 0x6400380090026 0x800309ce) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h55 h59 h60 h61 h80 h91 h95 h96 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1302656 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u123 (R u91 Z1371 91) 123),(R u63 Z2396 63),Z3902⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),Z2793,Z3981⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1958,Z3328,(R Z4097 u121 121)⟩,⟨Z1076,(R Z2193 u59 59),Z3733,Z1076⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1432 96),Z2488,Z3922⟩,⟨Z588,Z1751,(R (R Z2910 u119 119) u128 128),Z4008⟩,⟨(R u82 (R u65 Z862 65) 82),Z2039,Z3493,(R (R Z4118 u107 107) u115 115)⟩,⟨(R Z1151 u55 55),Z2276,Z3787,(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1500,Z2647,Z3941⟩,⟨Z648,(R u98 Z1828 98),(R u60 Z3085 60),(R Z4028 u115 115)⟩,⟨(R Z938 u27 27),Z2064,Z3594,Z4137⟩,⟨(R u96 Z1216 96),Z2333,Z3835,(R u96 Z1216 96)⟩⟩,⟨⟨Z379,(R u96 Z1541 96),(R (R Z2748 u119 119) u125 125),Z3962⟩,⟨Z697,Z1893,(R (R Z3226 u125 125) u128 128),(R Z4062 u121 121)⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),Z3666,(R Z4159 u121 121)⟩,⟨(R u91 Z1264 91),Z2359,Z3876,(R u91 Z1264 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u123 (R u91 Z1383 91) 123),(R u63 Z2402 63),Z3908⟩,⟨Z525,(R u98 (R u65 Z1694 65) 98),Z2804,Z3991⟩,⟨Z782,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3337,(R Z4103 u107 107)⟩,⟨(R u82 Z1103 82),(R u60 Z2226 60),Z3739,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1455,(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨(R Z616 u80 80),Z1766,Z2922,(R Z4012 u121 121)⟩,⟨(R u82 Z901 82),Z2045,Z3503,(R Z4123 u107 107)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2299 u61 61),Z3803,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z261,Z1510,(R u60 Z2656 60),Z3948⟩,⟨Z654,(R u98 Z1839 98),(R u60 (R Z3094 u59 59) 60),Z4033⟩,⟨(R u91 Z960 91),Z2076,Z3620,Z4144⟩,⟨Z1224,Z2339,Z3854,Z1224⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1569 63),(R (R Z2752 u119 119) u125 125),Z3968⟩,⟨Z716,Z1901,(R u63 Z3246 63),(R Z4082 u107 107)⟩,⟨Z1037,(R u98 Z2157 98),Z3684,(R Z4166 u121 121)⟩,⟨(R u18 Z1290 18),Z2367,Z3880,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z1410 60),Z2458,Z3913⟩,⟨Z543,(R u98 Z1731 98),(R Z2880 u55 55),(R Z3996 u107 107)⟩,⟨Z790,Z2016,Z3439,(R Z4108 u115 115)⟩,⟨(R u82 Z1114 82),(R u60 Z2233 60),Z3759,(R u82 Z1114 82)⟩⟩,⟨⟨Z173,(R Z1473 u61 61),(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨Z621,(R (R Z1796 u107 107) u115 115),Z2965,Z4020⟩,⟨(R u82 Z909 82),Z2052,Z3553,Z4128⟩,⟨Z1186,Z2320,Z3826,Z1186⟩⟩,⟨⟨(R u7 Z307 7),(R u96 Z1528 96),(R (R Z2697 u115 115) u124 124),Z3952⟩,⟨Z659,Z1866,(R Z3198 u61 61),(R Z4054 u107 107)⟩,⟨(R u18 Z973 18),Z2086,Z3637,(R Z4148 u121 121)⟩,⟨(R u96 Z1228 96),Z2344,Z3861,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z443 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2757,Z3972⟩,⟨Z725,(R u34 Z1916 34),(R u63 Z3267 63),Z4086⟩,⟨Z1058,Z2171,Z3704,Z1058⟩,⟨(R u82 Z1319 82),Z2371,Z3884,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u91 Z1423 91),(R (R Z2482 u111 111) u128 128),Z3918⟩,⟨(R u91 Z555 91),(R u98 Z1739 98),Z2901,Z4000⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,Z3465,(R Z4114 u107 107)⟩,⟨Z1129,(R u60 Z2243 60),Z3763,Z1129⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1495 u95 95) u125 125),Z2597,Z3936⟩,⟨Z634,(R u34 Z1811 34),Z3010,Z4024⟩,⟨(R u82 (R Z916 u66 66) 82),Z2057,Z3587,Z4133⟩,⟨(R u96 Z1210 96),(R (R Z2326 u111 111) u125 125),Z3830,(R u96 Z1210 96)⟩⟩,⟨⟨(R u7 Z314 7),Z1535,(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨Z665,Z1880,Z3221,Z4058⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3644,(R Z4154 u115 115)⟩,⟨Z1254,Z2351,Z3868,Z1254⟩⟩,⟨⟨Z460,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2768,Z3976⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u98 Z1937 98),Z3317,(R Z4092 u115 115)⟩,⟨Z1069,Z2179,Z3719,Z1069⟩,⟨(R u82 Z1331 82),(R u63 Z2388 63),Z3896,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u91 Z1375 91),(R u63 Z2398 63),Z3905⟩,⟨Z516,(R u34 (R u1 Z1669 1) 34),Z2794,Z3982⟩,⟨Z778,(R Z1979 u55 55),Z3331,(R Z4098 u121 121)⟩,⟨(R u18 Z1077 18),(R Z2195 u59 59),Z3735,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1437 96),Z2499,Z3924⟩,⟨Z590,Z1754,(R Z2911 u128 128),Z4009⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,Z3495,(R Z4119 u107 107)⟩,⟨Z1156,Z2281,Z3789,Z1156⟩⟩,⟨⟨(R u65 Z238 65),Z1507,(R u60 Z2652 60),Z3942⟩,⟨Z650,(R u98 Z1836 98),(R u60 Z3086 60),Z4029⟩,⟨(R Z941 u27 27),Z2065,Z3595,(R Z4138 u121 121)⟩,⟨(R u96 Z1217 96),Z2335,Z3837,(R u96 Z1217 96)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R u96 Z1542 96),(R Z2749 u119 119),Z3963⟩,⟨Z703,Z1894,(R (R Z3227 u125 125) u128 128),Z4064⟩,⟨(R u82 Z1011 82),(R u98 Z2148 98),Z3680,Z4161⟩,⟨(R u91 Z1273 91),Z2361,Z3877,(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u123 (R u91 Z1387 91) 123),Z2435,Z3909⟩,⟨Z530,(R u98 (R u65 Z1695 65) 98),Z2805,Z3992⟩,⟨Z784,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3339,Z4104⟩,⟨(R u82 Z1107 82),(R u60 Z2229 60),Z3745,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z139 u71 71),(R Z1469 u61 61),(R u34 (R u18 Z2557 18) 34),(R Z3929 u107 107)⟩,⟨(R Z617 u80 80),Z1768,(R (R Z2933 u59 59) u61 61),Z4015⟩,⟨(R u82 Z903 82),Z2046,Z3538,Z4124⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2300 u61 61),Z3805,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1519,(R u60 Z2664 60),Z3949⟩,⟨Z656,(R u98 Z1840 98),(R u60 (R Z3096 u59 59) 60),Z4051⟩,⟨(R Z966 u115 115),Z2077,Z3632,Z4145⟩,⟨(R u96 Z1225 96),Z2341,Z3858,(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u63 Z1573 63),Z2753,Z3969⟩,⟨(R Z718 u80 80),(R u34 Z1906 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4083⟩,⟨Z1038,(R u98 Z2158 98),Z3686,Z1038⟩,⟨(R u18 Z1299 18),Z2368,Z3881,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 Z1414 60),Z2459,Z3914⟩,⟨(R u91 Z544 91),(R u98 Z1732 98),(R Z2881 u55 55),Z3997⟩,⟨Z792,Z2017,Z3458,Z4110⟩,⟨(R u82 Z1115 82),(R u60 Z2239 60),Z3760,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1478,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z622,Z1799,(R u60 Z2966 60),Z4021⟩,⟨(R u82 Z910 82),Z2054,Z3559,Z4129⟩,⟨Z1192,(R (R Z2323 u111 111) u125 125),Z3827,Z1192⟩⟩,⟨⟨(R u7 Z308 7),(R u96 Z1529 96),Z2706,Z3954⟩,⟨Z660,Z1867,(R Z3199 u61 61),Z4055⟩,⟨(R u18 Z981 18),Z2089,Z3639,Z4151⟩,⟨Z1231,Z2345,Z3862,Z1231⟩⟩,⟨⟨(R u65 Z447 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2761,Z3973⟩,⟨(R u7 Z729 7),(R u34 Z1922 34),(R u63 (R u60 Z3269 60) 63),Z4088⟩,⟨Z1063,Z2172,Z3706,Z1063⟩,⟨(R u82 Z1323 82),Z2380,Z3885,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 (R u91 Z1425 91) 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3919⟩,⟨Z565,(R u98 Z1742 98),(R (R Z2906 u119 119) u128 128),Z4002⟩,⟨(R u18 (R u1 Z838 1) 18),Z2025,Z3467,(R Z4115 u107 107)⟩,⟨Z1130,Z2262,Z3774,Z1130⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R Z3937 u121 121)⟩,⟨Z645,Z1824,(R (R Z3012 u121 121) u124 124),Z4025⟩,⟨Z917,Z2059,Z3589,Z4134⟩,⟨Z1212,(R (R Z2328 u111 111) u125 125),Z3831,Z1212⟩⟩,⟨⟨(R u7 Z317 7),(R u96 Z1538 96),(R (R Z2724 u55 55) u61 61),(R Z3958 u121 121)⟩,⟨Z666,Z1881,Z3223,(R Z4059 u115 115)⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3651,(R (R Z4155 u115 115) u121 121)⟩,⟨(R Z1256 u27 27),Z2356,Z3873,(R Z1256 u27 27)⟩⟩,⟨⟨Z472,Z1659,Z2781,Z3977⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1942 98),Z3318,Z4094⟩,⟨Z1070,Z2181,Z3721,Z1070⟩,⟨(R u82 Z1332 82),(R u63 Z2390 63),Z3897,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 (R u91 Z1377 91) 123),(R u63 Z2399 63),Z3906⟩,⟨Z519,(R u98 (R u65 Z1689 65) 98),Z2799,Z3985⟩,⟨Z779,(R (R Z2005 u111 111) u119 119),Z3333,Z4101⟩,⟨(R u18 Z1087 18),(R Z2196 u59 59),Z3737,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1447,Z2511,Z3926⟩,⟨(R Z612 u80 80),Z1763,Z2920,Z4010⟩,⟨(R u82 (R u65 Z866 65) 82),Z2042,Z3496,(R Z4120 u107 107)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2283,Z3791,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1508,Z2653,Z3943⟩,⟨Z651,(R u98 Z1837 98),(R u60 (R Z3092 u59 59) 60),Z4030⟩,⟨(R u91 Z948 91),Z2067,Z3596,Z4140⟩,⟨(R u96 Z1222 96),Z2337,Z3839,(R u96 Z1222 96)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z1551,(R (R Z2750 u119 119) u125 125),Z3965⟩,⟨Z704,Z1898,(R u63 Z3235 63),Z4080⟩,⟨(R u82 Z1012 82),(R u98 Z2151 98),Z3682,(R Z4162 u121 121)⟩,⟨(R Z1286 u121 121),Z2363,Z3878,(R Z1286 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u91 Z1388 91) u95 95),Z2450,Z3911⟩,⟨Z539,(R u34 (R Z1729 u2 2) 34),Z2859,Z3994⟩,⟨Z786,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3341,Z4105⟩,⟨(R u82 Z1109 82),Z2230,Z3756,(R u82 Z1109 82)⟩⟩,⟨⟨Z146,(R Z1470 u61 61),(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨Z618,Z1769,(R (R Z2934 u59 59) u61 61),Z4016⟩,⟨(R u82 Z906 82),Z2047,Z3540,Z4126⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2302 u61 61),Z3806,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z303 7),Z1520,(R u60 Z2665 60),(R Z3950 u107 107)⟩,⟨Z657,Z1852,Z3177,Z4052⟩,⟨Z970,Z2080,Z3633,Z4146⟩,⟨(R u96 Z1226 96),Z2342,Z3859,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u96 Z1643 96),Z2755,(R Z3970 u107 107)⟩,⟨(R Z721 u80 80),(R u34 Z1910 34),(R u63 (R u60 Z3265 60) 63),Z4084⟩,⟨Z1051,(R u98 Z2160 98),Z3697,Z1051⟩,⟨(R u18 Z1303 18),Z2369,Z3882,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1415 u27 27) u32 32),Z2460,(R Z3915 u121 121)⟩,⟨(R u91 Z546 91),(R u98 Z1735 98),(R Z2883 u55 55),Z3998⟩,⟨Z795,Z2019,Z3462,(R Z4111 u121 121)⟩,⟨(R u82 Z1119 82),(R u60 Z2240 60),Z3761,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1479,(R u98 (R u82 Z2586 82) 98),(R Z3934 u115 115)⟩,⟨Z625,(R u34 Z1802 34),(R u60 Z2968 60),Z4022⟩,⟨(R u82 Z912 82),Z2055,Z3560,(R Z4130 u121 121)⟩,⟨Z1198,(R Z2324 u111 111),Z3828,Z1198⟩⟩,⟨⟨(R u7 Z309 7),(R u96 Z1530 96),Z2707,(R Z3955 u115 115)⟩,⟨Z663,Z1874,(R Z3200 u61 61),Z4056⟩,⟨(R u18 Z985 18),(R (R Z2114 u107 107) u121 121),Z3641,Z4152⟩,⟨Z1235,Z2348,Z3863,Z1235⟩⟩,⟨⟨(R u65 Z449 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2762,Z3974⟩,⟨(R u7 Z735 7),(R u98 Z1932 98),(R u63 (R u60 Z3270 60) 63),Z4090⟩,⟨Z1064,Z2174,Z3716,Z1064⟩,⟨(R u82 Z1325 82),Z2381,Z3886,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 (R u91 Z1426 91) 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3920⟩,⟨Z568,(R u98 (R Z1745 u66 66) 98),(R (R Z2907 u119 119) u128 128),(R Z4005 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2028,Z3488,(R Z4116 u107 107)⟩,⟨Z1140,Z2267,Z3784,Z1140⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3939⟩,⟨Z646,(R u98 Z1826 98),(R (R Z3013 u121 121) u124 124),Z4026⟩,⟨Z924,Z2060,Z3591,(R Z4135 u115 115)⟩,⟨(R u96 Z1213 96),Z2329,Z3832,(R u96 Z1213 96)⟩⟩,⟨⟨(R u7 Z320 7),(R u96 Z1539 96),(R (R Z2726 u55 55) u61 61),Z3960⟩,⟨Z669,Z1886,(R (R Z3224 u125 125) u128 128),Z4060⟩,⟨(R u82 Z1007 82),(R u34 Z2128 34),Z3654,(R Z4157 u115 115)⟩,⟨(R Z1259 u27 27),Z2357,Z3874,(R Z1259 u27 27)⟩⟩,⟨⟨(R Z509 u66 66),(R u34 (R u1 Z1663 1) 34),Z2782,(R Z3978 u121 121)⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R u98 Z1943 98),Z3325,Z4095⟩,⟨Z1072,Z2185,Z3722,Z1072⟩,⟨(R u91 Z1369 91),(R u63 Z2392 63),Z3899,(R u91 Z1369 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 (R u91 Z1382 91) 123),(R u63 Z2401 63),(R Z3907 u107 107)⟩,⟨Z521,(R u98 (R u65 Z1692 65) 98),Z2802,Z3986⟩,⟨Z781,(R (R Z2007 u71 71) u119 119),Z3335,Z4102⟩,⟨(R u18 Z1094 18),Z2223,Z3738,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1453,(R (R Z2538 u115 115) u121 121),Z3927⟩,⟨(R Z614 u80 80),Z1764,Z2921,(R Z4011 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2043,Z3498,(R (R Z4121 u107 107) u121 121)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2297 u61 61),Z3801,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z249,Z1509,(R u60 Z2655 60),Z3945⟩,⟨Z652,(R u98 Z1838 98),(R u60 (R Z3093 u59 59) 60),(R Z4031 u121 121)⟩,⟨(R u91 Z951 91),Z2074,Z3613,(R Z4142 u115 115)⟩,⟨(R u96 Z1223 96),Z2338,Z3840,(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1568 63),(R Z2751 u125 125),Z3967⟩,⟨Z707,Z1900,(R u63 Z3236 63),(R Z4081 u107 107)⟩,⟨Z1023,(R u98 Z2154 98),Z3683,Z4164⟩,⟨Z1288,Z2365,Z3879,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1394,Z2456,(R Z3912 u115 115)⟩,⟨(R u91 Z541 91),(R u98 Z1730 98),Z2871,(R Z3995 u107 107)⟩,⟨Z788,Z2011,Z3399,Z4107⟩,⟨(R u82 Z1113 82),(R u60 Z2231 60),Z3758,(R u82 Z1113 82)⟩⟩,⟨⟨Z159,(R Z1471 u61 61),(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨Z619,Z1779,(R (R Z2935 u59 59) u61 61),Z4018⟩,⟨(R u82 Z907 82),Z2051,Z3543,(R Z4127 u115 115)⟩,⟨Z1182,Z2311,Z3823,Z1182⟩⟩,⟨⟨(R u7 Z304 7),(R u96 Z1527 96),Z2692,Z3951⟩,⟨Z658,Z1854,Z3194,Z4053⟩,⟨(R u18 Z972 18),Z2083,Z3635,(R Z4147 u121 121)⟩,⟨Z1227,Z2343,Z3860,Z1227⟩⟩,⟨⟨(R u65 Z437 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2756,Z3971⟩,⟨Z724,(R u34 Z1911 34),(R u63 Z3266 63),Z4085⟩,⟨Z1057,(R u98 Z2161 98),Z3703,Z1057⟩,⟨(R u82 Z1316 82),Z2370,Z3883,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 (R u91 Z1421 91) 96),Z2461,Z3917⟩,⟨(R u91 Z550 91),(R u98 Z1736 98),(R Z2884 u55 55),Z3999⟩,⟨(R u18 (R u1 Z833 1) 18),Z2020,Z3463,Z4113⟩,⟨(R u82 Z1120 82),(R u60 Z2242 60),Z3762,(R u82 Z1120 82)⟩⟩,⟨⟨Z194,Z1481,(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨Z628,(R u34 Z1810 34),(R u60 Z2969 60),(R Z4023 u107 107)⟩,⟨(R u82 Z914 82),Z2056,Z3582,Z4132⟩,⟨Z1201,(R (R Z2325 u111 111) u125 125),Z3829,Z1201⟩⟩,⟨⟨(R u7 Z310 7),Z1533,(R (R Z2721 u55 55) u61 61),Z3956⟩,⟨Z664,Z1875,(R Z3201 u61 61),Z4057⟩,⟨(R u82 Z997 82),Z2117,Z3642,(R Z4153 u115 115)⟩,⟨Z1242,Z2349,Z3866,Z1242⟩⟩,⟨⟨(R u65 Z450 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2767,(R Z3975 u115 115)⟩,⟨Z747,(R u98 Z1936 98),(R u63 Z3272 63),(R Z4091 u115 115)⟩,⟨Z1065,Z2175,Z3718,Z1065⟩,⟨(R u82 Z1329 82),(R u63 Z2385 63),Z3895,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u91 Z1428 91),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3921⟩,⟨Z573,Z1746,(R (R Z2909 u119 119) u128 128),(R Z4006 u115 115)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,Z3489,(R Z4117 u107 107)⟩,⟨(R u7 Z1146 7),(R (R Z2273 u107 107) u124 124),Z3786,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3940⟩,⟨Z647,(R u98 Z1827 98),(R (R Z3015 u121 121) u124 124),Z4027⟩,⟨Z936,Z2063,Z3593,Z4136⟩,⟨Z1215,Z2332,Z3833,Z1215⟩⟩,⟨⟨Z353,(R u96 Z1540 96),(R (R Z2747 u119 119) u125 125),Z3961⟩,⟨Z671,Z1892,(R (R Z3225 u125 125) u128 128),Z4061⟩,⟨(R u82 Z1008 82),(R u34 Z2134 34),Z3661,Z4158⟩,⟨(R u91 Z1262 91),Z2358,Z3875,(R u91 Z1262 91)⟩⟩,⟨⟨(R Z510 u66 66),(R u34 (R u1 Z1666 1) 34),Z2788,Z3980⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R u98 Z1948 98),Z3327,Z4096⟩,⟨Z1074,(R Z2191 u59 59),Z3724,Z1074⟩,⟨(R u91 Z1370 91),(R u63 Z2394 63),Z3900,(R u91 Z1370 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

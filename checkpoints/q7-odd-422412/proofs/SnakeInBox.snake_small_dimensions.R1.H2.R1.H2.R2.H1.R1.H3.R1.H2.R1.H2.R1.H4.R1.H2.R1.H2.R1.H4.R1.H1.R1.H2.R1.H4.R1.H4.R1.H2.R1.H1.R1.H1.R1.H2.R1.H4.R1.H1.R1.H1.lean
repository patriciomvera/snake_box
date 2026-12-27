import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117658213859356) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811084653856798556166) (lf 12175328511995280900106) (lf 925803)) (node (node (lf 1215997189231296518) (lf 131953073193006) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 35737416622125) (lf 133605092925651) (lf 1121530463204868280)) (node (node (lf 100615985488007) (lf 15369715802) (lf 100615985488007) (lf 100615985488007)) (lf 35737953558569) (lf 119311441666201) (lf 3309875)) (node (lf 86322065875085) (lf 106115557073053) (lf 123709890961617) (lf 3506547))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 15906480331) (lf 16175169768)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 7852433491) (lf 16980549853)) (node (node (lf 101715094462601) (lf 868453) (lf 101715094462601) (lf 101715094462601)) (lf 106115288719513) (lf 1558296054712647754) (lf 3440961)) (node (lf 10671571094) (lf 12953551032) (lf 2007269) (lf 3441021))) (node (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 62128917192777) (lf 68727597867123)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (lf 7852171315) (lf 1761367) (lf 3547567)) (node (node (lf 32437673615379) (lf 16643981418) (lf 32437673615379) (lf 32437673615379)) (lf 33539064487963) (lf 51133398229021) (lf 3244369)) (node (lf 35736342732825) (lf 1630279) (lf 66527500754985) (lf 15369109520))) (node (node (node (lf 15944059559947) (lf 16241680498) (lf 15944059559947) (lf 15944059559947)) (lf 15906218155) (lf 132506252353737) (lf 9150688575524852891828)) (node (node (lf 30238650327047) (lf 16107044931) (lf 30238650327047) (lf 30238650327047)) (lf 31339772796951) (lf 66526963769431) (lf 3490079)) (node (lf 102815008776339) (lf 68723570860085) (lf 139103322218701) (lf 3375457)) (node (lf 1466531) (lf 5436416009) (lf 59930565173323) (lf 119856968712216)))) (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 119860459298954) (lf 876591)) (node (node (lf 114358941221000) (lf 102266795671606) (lf 114358941221000) (lf 114358941221000)) (lf 62126769446957) (lf 133604958691475) (lf 1990875)) (node (node (lf 6715326495144419672198) (lf 133055537627226) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136281) (lf 136903762026649) (lf 3506487)) (node (lf 121506572230797) (lf 139100905906333) (lf 15101264080) (lf 3252619))) (node (node (node (lf 13355901063) (lf 15369224222) (lf 13355901063) (lf 13355901063)) (lf 7046766601) (lf 14027432077) (lf 132506990739664)) (node (node (lf 10403111059) (lf 117660227125306) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 7852433429) (lf 139104664527037)) (node (node (lf 119309428007061) (lf 16242221170) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703129) (lf 14832853203) (lf 3178821)) (node (lf 10671571094) (lf 614467) (lf 7047274535) (lf 83572547584016))) (node (node (node (lf 352267) (lf 14362632278) (lf 352267) (lf 352267)) (lf 1417261) (lf 15101206733) (lf 68727597867061)) (node (node (lf 117110136316053) (lf 15369502784) (lf 117110136316053) (lf 117110136316053)) (lf 4094074901) (lf 1540279456911376406) (lf 3178773)) (node (node (lf 50031738740763) (lf 138554572243056) (lf 50031738740763) (lf 50031738740763)) (lf 1414162721943142426) (lf 68725987057741) (lf 3359063)) (node (lf 53330676293661) (lf 127008023060679) (lf 132506789404873) (lf 133050571571216))) (node (node (node (lf 95117487743115) (lf 16912769148) (lf 95117487743115) (lf 95117487743115)) (lf 1062952877763674252) (lf 8855446076609772716176) (lf 66528305946681)) (node (node (lf 87421443301523) (lf 119861129461846) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674501730326) (lf 53332287332377) (lf 3195173)) (node (lf 120409073901723) (lf 68723839311925) (lf 139103053652125) (lf 3514795)) (node (lf 1417379) (lf 14027399367) (lf 7181262891) (lf 10201415704)))) (node (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (lf 127005875298439) (lf 7315497035) (lf 7584194641)) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 1089990970954121427) (lf 2072701)) (node (node (lf 7896026205551489900678) (lf 126458870415456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524816023593) (lf 136903761928345) (lf 3359035)) (node (lf 990878240020267148) (lf 1581121) (lf 133056209641634) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 133051511095326) (lf 110510650499207) (lf 110510650499207)) (lf 12416524425) (lf 14027415751) (lf 1666395641519816754)) (node (node (lf 14161240211) (lf 15369453626) (lf 14161240211) (lf 14161240211)) (lf 133602945163411) (lf 14295916693) (lf 3227907)) (node (node (lf 972878684850667668) (lf 16913309820) (lf 972878684850667668) (lf 972878684850667668)) (lf 136902151184553) (lf 14698504347) (lf 3293509)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 128108608413863) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 1876131) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 16174948553) (lf 136905641320661)) (node (node (lf 17044108140563) (lf 133053792796736) (lf 17044108140563) (lf 17044108140563)) (lf 16443154611) (lf 118211661586583) (lf 3522841)) (node (lf 87421711769739) (lf 12550758555) (lf 123709890977997) (lf 3539287)) (node (lf 53330676293649) (lf 15503777927) (lf 136905372803273) (lf 86871619387416))) (node (node (node (lf 112711552868493) (lf 11677491246) (lf 112711552868493) (lf 112711552868493)) (lf 401455) (lf 63228026200147) (lf 1693419987324829752)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 8043618172539944263818) (lf 106115557187757) (lf 9298154428528259072156) (lf 3309929)) (node (lf 1876137) (lf 14564335817) (lf 68726792233005) (lf 138548666662936)))) (node (node (node (node (lf 581639) (lf 95668115193886) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 7315628109) (lf 7583965233)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 32439284424723) (lf 1089990970954113170) (lf 1711436585662906428)) (node (node (lf 84628054252200188107210772) (lf 136354475212896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719541) (lf 9150593986187843141784) (lf 3522875)) (node (lf 990895282651824268) (lf 1441187618913386528) (lf 958565) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 11678277678) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 1704134) (lf 16309313715)) (node (node (lf 10182981059645284720658) (lf 133053390143546) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929061901273685835922) (lf 16443482325) (lf 3326211)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 9150449853405433594024) (lf 53332555817037) (lf 3424585)) (node (lf 35736342749201) (lf 1745101) (lf 1044962122311188646) (lf 9664225296))) (node (node (node (lf 11476885643) (lf 1335402) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 16174948497) (lf 139104933028021)) (node (node (lf 47832447000599) (lf 14630469699) (lf 47832447000599) (lf 47832447000599)) (lf 16443220149) (lf 118211594469526) (lf 3522845)) (node (lf 120407060603027) (lf 35738222026797) (lf 121510733389981) (lf 3440987)) (node (lf 417827) (lf 5436416071) (lf 9150666052578913616040) (lf 102264782405656))) (node (node (node (lf 2080514059) (lf 11677769774) (lf 2080514059) (lf 2080514059)) (lf 11745444006) (lf 102157552558725185994768402) (lf 136905574121688)) (node (node (lf 118209782161559) (lf 136353804124246) (lf 118209782161559) (lf 118209782161559)) (lf 100617260679318) (lf 123709622509769) (lf 3326251)) (node (lf 33537319477275) (lf 103916399599773) (lf 1585320401323098192) (lf 3285391)) (node (lf 1026919682631073954) (lf 14564270217) (lf 132507057627309) (lf 100066027552796))))) (node (node (node (node (node (lf 1138823) (lf 119857237147676) (lf 1138823) (lf 1138823)) (lf 100617059377319) (lf 14698520779) (lf 925799)) (node (node (lf 1187857) (lf 133052584837166) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 118211795902611) (lf 2072819)) (node (node (lf 118208171532423) (lf 126458467762266) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558553) (lf 136903762043033) (lf 3359031)) (node (lf 103914386186389) (lf 139101174472877) (lf 123709823844560) (lf 3539315))) (node (node (node (lf 11208302727) (lf 117658348077086) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 13758980237) (lf 132506990739664)) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 5973385237) (lf 16980484317)) (node (node (lf 119307280507017) (lf 1876074) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184567) (lf 1558296054712647706) (lf 3506497)) (node (lf 10671571094) (lf 1581244) (lf 1892455) (lf 3506557))) (node (node (node (lf 106507) (lf 12885426211) (lf 106507) (lf 106507)) (lf 102816082649227) (lf 53331750363153) (lf 66528306159701)) (node (node (lf 117108525670547) (lf 119859653066816) (lf 117108525670547) (lf 117108525670547)) (lf 4094107701) (lf 1540279456911474758) (lf 3383707)) (node (node (lf 50029859659795) (lf 16912449642) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272303001642) (lf 68725718605853) (lf 3162451)) (node (lf 53328528777241) (lf 12027736542807803314182) (lf 66527500509225) (lf 126453501706256))) (node (node (node (lf 42333143965709) (lf 16643981347) (lf 42333143965709) (lf 42333143965709)) (lf 12684992653) (lf 123709085524113) (lf 9298262528114529304756)) (node (node (lf 47830836371463) (lf 16241279043) (lf 47830836371463) (lf 47830836371463)) (lf 11437233557518980268054) (lf 53332287348761) (lf 3522847)) (node (lf 120407194820755) (lf 33539064438813) (lf 123709890863261) (lf 3408225)) (node (lf 1859747) (lf 7047159881) (lf 59930564976683) (lf 123155503644696)))) (node (node (node (node (lf 1335435) (lf 10469851164) (lf 1335435) (lf 1335435)) (lf 100617059360903) (lf 1679437) (lf 843823)) (node (node (lf 13959831692) (lf 105565330604086) (lf 13959831692) (lf 13959831692)) (lf 35737416572945) (lf 133605361377491) (lf 1990843)) (node (node (lf 7895918115861830975622) (lf 136354072559706) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953542169) (lf 136904298930377) (lf 3522871)) (node (lf 103914386137229) (lf 7084401006900703232156) (lf 123709823844560) (lf 3375481))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 15906611405) (lf 1990771)) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (lf 102816485367955) (lf 14564368595) (lf 1139544861982818492)) (node (node (lf 119309428007049) (lf 16643981413) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184565) (lf 14832853195) (lf 3195205)) (node (lf 18144022470681) (lf 680003) (lf 6913024071) (lf 85771570872336))) (node (node (node (lf 614411) (lf 14630469667) (lf 614411) (lf 614411)) (lf 3288703019) (lf 16174948557) (lf 112434676543674628493180980)) (node (node (lf 117110136348821) (lf 126456722931776) (lf 117110136348821) (lf 117110136348821)) (lf 12416622771) (lf 1540278906820018198) (lf 3277077)) (node (node (lf 50031738707979) (lf 136355683172466) (lf 50031738707979) (lf 50031738707979)) (lf 12685107379) (lf 53332555702301) (lf 3408215)) (node (lf 35736342700049) (lf 118210990497927) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 95118293049483) (lf 100067235512366) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 1728595) (lf 1693419988130267224)) (node (node (lf 100615582834835) (lf 123159664394326) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 66526963769417) (lf 3227941)) (node (lf 120409073868947) (lf 68723839311917) (lf 9298167940976811344076) (lf 3539297)) (node (lf 1482915) (lf 14564270279) (lf 1941613) (lf 131951596797976)))) (node (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 6241787981) (lf 7584194609)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 981902380739747986) (lf 68727329235005)) (node (node (lf 7896026205551422750854) (lf 15033253984) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023577) (lf 9150593986187843240136) (lf 3391803)) (node (lf 990895282651873428) (lf 35738222010417) (lf 827491) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 136350046027806) (lf 92919001325703) (lf 92919001325703)) (lf 15637881001) (lf 13960298694) (lf 1666395641519685682)) (node (node (lf 14161436819) (lf 126456320278586) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 14832836821) (lf 3260675)) (node (node (lf 7969822186296669536392) (lf 15435907174) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184537) (lf 990912328639266970) (lf 3342661)) (node (lf 18144022437905) (lf 1679561) (lf 127008828350631) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 15435874339) (lf 10403029131) (lf 10403029131)) (lf 4094042157) (lf 14027399313) (lf 136905641320629)) (node (node (lf 17044108140551) (lf 136352327729216) (lf 17044108140551) (lf 17044108140551)) (lf 12685090997) (lf 118761685926086) (lf 3244315)) (node (lf 102815008792731) (lf 846779546229620890) (lf 139103322218715) (lf 3293529)) (node (lf 87045020344130017658339344) (lf 127008023044231) (lf 136905372803241) (lf 10939990040))) (node (node (node (lf 112711552966797) (lf 117659421818926) (lf 112711552966797) (lf 112711552966797)) (lf 3154468903) (lf 63228026216531) (lf 136905641238745)) (node (node (lf 118208171548823) (lf 14362165334) (lf 118208171548823) (lf 118208171548823)) (lf 101167352135846) (lf 123709622509781) (lf 3162407)) (node (lf 8043618171440365453450) (lf 106115557187741) (lf 1843297) (lf 3244397)) (node (lf 1482925) (lf 15638077641) (lf 110016382146554406048989228) (lf 86871887822876)))) (node (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 7315496973) (lf 62129722695729)) (node (node (lf 1812127763) (lf 12214681654) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 84628054252200188107210760) (lf 138553498501216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974297) (lf 9150593986187708924056) (lf 3350935)) (node (lf 1302559) (lf 1441187618644951072) (lf 1876195) (lf 3375485))) (node (node (node (lf 110512261177481) (lf 12214255651) (lf 110512261177481) (lf 110512261177481)) (lf 58827831861259) (lf 1654982) (lf 16309182643)) (node (node (lf 10182981059645553156114) (lf 136351925076026) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 14832803989) (lf 3350935)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 9150418326558640242840) (lf 68725987057755) (lf 3293515)) (node (lf 53328528793617) (lf 1876173) (lf 127558852591782) (lf 117657408552976))) (node (node (node (lf 13624369291) (lf 16107044899) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 132506252353741) (lf 136905641074869)) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (lf 16443154581) (lf 1777753) (lf 3359007)) (node (lf 102814874558603) (lf 35738222026781) (lf 139103053766813) (lf 3490139)) (node (lf 811043) (lf 7047028807) (lf 7315742819) (lf 105563317338136))) (node (node (node (lf 2080514055) (lf 15369355310) (lf 2080514055) (lf 2080514055)) (lf 1433770) (lf 102158438002440724053245970) (lf 136905574121656)) (node (node (lf 100615985488019) (lf 138552827412566) (lf 100615985488019) (lf 100615985488019)) (lf 1515577) (lf 136904298930391) (lf 3211569)) (node (lf 51129237069845) (lf 139100906021021) (lf 1585320401323098144) (lf 3359091)) (node (lf 1368103) (lf 8560262142083443769480) (lf 1135039063399366828) (lf 102265050841116))))) (node (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 13758980235) (lf 925743)) (node (node (lf 9731932296) (lf 136351119769646) (lf 9731932296) (lf 9731932296)) (lf 35737416622097) (lf 133605361361107) (lf 2072795)) (node (node (lf 118209782210711) (lf 14630600794) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023607) (lf 136904298930389) (lf 3408183)) (node (lf 121506572230805) (lf 139101174472861) (lf 15101296856) (lf 3309941))) (node (node (node (lf 13355786375) (lf 119857371365406) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 14832771277) (lf 16175169744)) (node (node (lf 10403094675) (lf 105565599039546) (lf 10403094675) (lf 10403094675)) (lf 102816619602099) (lf 7852499029) (lf 16980484285)) (node (node (lf 119309428007063) (lf 16107044965) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297257) (lf 1558296054712582170) (lf 3522881)) (node (lf 1302682) (lf 1581240) (lf 7047274595) (lf 3539325))) (node (node (node (lf 2885787659) (lf 12886237248) (lf 2885787659) (lf 2885787659)) (lf 837765199746654370) (lf 62128917192721) (lf 66528306159669)) (node (node (lf 99516339658901) (lf 123158187999296) (lf 99516339658901) (lf 99516339658901)) (lf 3825639445) (lf 12617969311018801217558) (lf 3244301)) (node (node (lf 32437673615371) (lf 133057014022256) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272303001626) (lf 68725987057749) (lf 3277139)) (node (lf 35736342732817) (lf 14430052551) (lf 108807456308923179341512744) (lf 9664544784))) (node (node (node (lf 9887797121270329483274) (lf 16644333688) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906349229) (lf 132505178546321) (lf 9298276040562678857908)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828646) (lf 66526426882121) (lf 3244321)) (node (lf 102815008776331) (lf 68723570860077) (lf 139103322218653) (lf 3440993)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 7181459531) (lf 15369175064)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 5436448843) (lf 1974385)) (node (node (lf 13959831688) (lf 12214362166) (lf 13959831688) (lf 13959831688)) (lf 62126769446953) (lf 120410953375891) (lf 1794235)) (node (node (lf 7896026205551489900690) (lf 138553095848026) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 66524816023605) (lf 123709622395033) (lf 3211577)) (node (lf 121506572181645) (lf 9298023808194401697964) (lf 106993846205060452603936802) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 10604068894) (lf 40134926016521) (lf 40134926016521)) (lf 11342766217) (lf 14832738445) (lf 64329148424243)) (node (node (lf 14161207443) (lf 123157785346106) (lf 14161207443) (lf 14161207443)) (lf 102816619585683) (lf 14832804051) (lf 3162371)) (node (node (lf 828746454143238280) (lf 16644874360) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614280857) (lf 14698569931) (lf 3227973)) (node (lf 18144022470673) (lf 811075) (lf 128108608643271) (lf 86871082516496))) (node (node (node (lf 2885902347) (lf 14631067738) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 14027432081) (lf 112434676557187076642734132)) (node (node (lf 954862087519248530) (lf 12885770304) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685058227) (lf 119311441748119) (lf 3375385)) (node (node (lf 85232590957988797898440714) (lf 138554706460786) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12685107371) (lf 68725987057693) (lf 3424599)) (node (lf 53328528744465) (lf 15503909063) (lf 136904835915977) (lf 138548129792016))) (node (node (node (lf 95118293082253) (lf 102266258800686) (lf 95118293082253) (lf 95118293082253)) (lf 3288719403) (lf 50033618231379) (lf 1693419988130267192)) (node (node (lf 118207768879251) (lf 14362124374) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 53332287234073) (lf 3260709)) (node (lf 120409073868939) (lf 68723839311901) (lf 9298167940976811344028) (lf 3162467)) (node (lf 1417385) (lf 15638012103) (lf 68727060930667) (lf 133051108442136)))) (node (node (node (node (lf 188423) (lf 10603487262) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 7315529805) (lf 7584161873)) (node (node (lf 1812111379) (lf 12214640694) (lf 1812111379) (lf 1812111379)) (lf 32439284441139) (lf 1089988771796639890) (lf 1711436585663037532)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 8265118743802991411352) (lf 3440955)) (node (lf 990895282651873420) (lf 1441187618913452080) (lf 860261) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 138549069316126) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 13960298694) (lf 1666395090623021106)) (node (node (lf 7748434236364146507923) (lf 12483117114) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929061901273753084066) (lf 16443449557) (lf 3285391)) (node (node (lf 972878684850667656) (lf 131956831289446) (lf 972878684850667656) (lf 972878684850667656)) (lf 136901614182553) (lf 1810525) (lf 3162439)) (node (lf 35736342749209) (lf 1745097) (lf 127558852821190) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 15436374118) (lf 11476770955) (lf 11476770955)) (lf 3288702989) (lf 16175079633) (lf 134706483601589)) (node (node (lf 30238650343447) (lf 138551351017536) (lf 30238650343447) (lf 30238650343447)) (lf 12416622741) (lf 118761685926038) (lf 3391773)) (node (lf 120407194837147) (lf 1548349) (lf 123709890977949) (lf 3359067)) (node (lf 319523) (lf 1035945575462789254) (lf 8855486620552901755048) (lf 95667712540696))) (node (node (node (lf 918828891648401546) (lf 119858445107246) (lf 918828891648401546) (lf 918828891648401546)) (lf 385067) (lf 63227757748243) (lf 136905641107641)) (node (node (lf 100615582834823) (lf 131955757547606) (lf 100615582834823) (lf 100615582834823)) (lf 101167352135830) (lf 136903762043093) (lf 3309863)) (node (lf 8043618172539877081226) (lf 139101174472891) (lf 53332555800657) (lf 3309933)) (node (lf 1876141) (lf 14027399305) (lf 139104396091597) (lf 10940022812)))) (node (node (node (node (lf 4764917767) (lf 102265185058846) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 14027432139) (lf 132507057856721)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 5973385299) (lf 14020088509751603462204)) (node (node (lf 84122774184073) (lf 15435874405) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297269) (lf 1794139) (lf 3375425)) (node (lf 18144022454295) (lf 12953551032) (lf 1908965) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 12215148598) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884478223274941366282) (lf 1712209) (lf 1099011914909499570)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 16443416725) (lf 3449251)) (node (node (lf 50029859676187) (lf 16107044970) (lf 50029859676187) (lf 50029859676187)) (lf 9150449853405299277976) (lf 53332555816989) (lf 3342667)) (node (lf 53330676293663) (lf 1876181) (lf 127008761233574) (lf 119856431841296))) (node (node (node (lf 13624500363) (lf 16107462768) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 123709085556881) (lf 139104664330421)) (node (node (lf 47830836371475) (lf 15435874371) (lf 47830836371475) (lf 47830836371475)) (lf 9002857885867424759956) (lf 53332287348821) (lf 3408159)) (node (lf 120407060603019) (lf 68723839311931) (lf 139103322218709) (lf 3539291)) (node (lf 1368227) (lf 5973352521) (lf 7315742795) (lf 10201096216))) (node (node (node (lf 3154370577) (lf 126455514972206) (lf 3154370577) (lf 3154370577)) (lf 1433766) (lf 102158438020455122562727954) (lf 136905573990584)) (node (node (lf 118208171532435) (lf 123159932829786) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558581) (lf 123709622509721) (lf 3162419)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 1585320401323032608) (lf 3391859)) (node (lf 56628540153895) (lf 1663051) (lf 1080994217999302828) (lf 105563585773596))))) (node (node (node (node (node (lf 1335431) (lf 15369207836) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 14698504331) (lf 876647)) (node (node (lf 114358941221000) (lf 138550143057966) (lf 114358941221000) (lf 114358941221000)) (lf 35737416605713) (lf 120410819158163) (lf 2072763)) (node (node (lf 118209782145159) (lf 131956025983066) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136297) (lf 123709622493337) (lf 3424567)) (node (lf 103914386186381) (lf 139100905971869) (lf 15101296848) (lf 3342709))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 15906513101) (lf 16175136976)) (node (node (lf 12013707411) (lf 12482797626) (lf 12013707411) (lf 12013707411)) (lf 100617462112403) (lf 6241820693) (lf 16980353213)) (node (node (lf 101715094446217) (lf 16108003440) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 1558295504352788506) (lf 3547567)) (node (lf 1302678) (lf 581699) (lf 7047274567) (lf 3383707))) (node (node (node (lf 221195) (lf 14362001443) (lf 221195) (lf 221195)) (lf 837764100167843978) (lf 12396716465226405969936) (lf 68727329415253)) (node (node (lf 117108525703317) (lf 12885729344) (lf 117108525703317) (lf 117108525703317)) (lf 7852204085) (lf 1540279456911474710) (lf 3244303)) (node (node (lf 50029859659787) (lf 136355548954736) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272302936090) (lf 53332555767837) (lf 3342675)) (node (lf 53328528777233) (lf 15503794375) (lf 136905372803303) (lf 131951059927056))) (node (node (node (lf 86321394720907) (lf 16912449571) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 132506252353681) (lf 2039929)) (node (node (lf 47832446984199) (lf 16912449603) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501828630) (lf 66526426882073) (lf 3178789)) (node (lf 120407194820747) (lf 68723570860061) (lf 139103053717661) (lf 3490145)) (node (lf 1384611) (lf 99135754527527676485877768) (lf 7181459499) (lf 126454038577176)))) (node (node (node (node (lf 89070240874630) (lf 133051376877596) (lf 89070240874630) (lf 89070240874630)) (lf 127005338427527) (lf 6241755211) (lf 7584194665)) (node (node (lf 114358941221000) (lf 117659958689846) (lf 114358941221000) (lf 114358941221000)) (lf 62126769446929) (lf 133605092909203) (lf 138554707230906)) (node (node (lf 7896026202252887867526) (lf 15369764960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953443865) (lf 136904298930329) (lf 3277113)) (node (lf 846763051944411276) (lf 9298010295745849426076) (lf 126459139874978) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 131951999451166) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 15906480269) (lf 1666395641519816786)) (node (node (lf 12013756563) (lf 12483076154) (lf 12013756563) (lf 12013756563)) (lf 133603213631667) (lf 16443416787) (lf 3187075)) (node (node (lf 972861642219094152) (lf 16912449637) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115288604825) (lf 120410684874907) (lf 3260741)) (node (lf 35736342749213) (lf 630857) (lf 128108608643239) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 15033720928) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 15101206729) (lf 139104933028083)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 119311441649815) (lf 3490073)) (node (node (lf 87421711769747) (lf 138555109113976) (lf 87421711769747) (lf 87421711769747)) (lf 12550824107) (lf 123709890978005) (lf 3490135)) (node (lf 53330676293657) (lf 14430036103) (lf 136904835915945) (lf 85772107743256))) (node (node (node (lf 112710479126669) (lf 105564793733166) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 63227757764691) (lf 1693419988130136120)) (node (node (lf 87421443301511) (lf 15369683030) (lf 87421443301511) (lf 87421443301511)) (lf 101717107859607) (lf 66526963769369) (lf 3309861)) (node (lf 8043618172539944263826) (lf 106115557187765) (lf 9298167940976811278492) (lf 3211625)) (node (lf 1482921) (lf 13490512009) (lf 68726792478765) (lf 136349643374616)))) (node (node (node (node (lf 319495) (lf 10940039198) (lf 319495) (lf 319495)) (lf 8486322021408760414342) (lf 5436448781) (lf 7584161841)) (node (node (lf 3422724115) (lf 15369420854) (lf 3422724115) (lf 3422724115)) (lf 63225878454323) (lf 1089990970819895442) (lf 1711436585663037500)) (node (node (lf 48932092846101) (lf 133055940280416) (lf 48932092846101) (lf 48932092846101)) (lf 94300641436780481642561560) (lf 9150562459341049888920) (lf 3506491)) (node (lf 8117414155484147122316) (lf 1441187618913452064) (lf 893029) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 11677319203) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 1704138) (lf 16309313747)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 8929061900174174208146) (lf 14564368533) (lf 3293443)) (node (node (lf 972878684850651272) (lf 133056342933606) (lf 972878684850651272) (lf 972878684850651272)) (lf 7084382990303170461848) (lf 53332555817045) (lf 3342663)) (node (lf 53328528793625) (lf 1876169) (lf 127558852821158) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 868387) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 15101206673) (lf 139104933028053)) (node (node (lf 47830836387863) (lf 14362001475) (lf 47830836387863) (lf 47830836387863)) (lf 16443187381) (lf 118761685827734) (lf 3490077)) (node (lf 102814874558611) (lf 35738222026805) (lf 121510733455517) (lf 3391835)) (node (lf 352291) (lf 1646665) (lf 9150634525732254580904) (lf 100065759117336))) (node (node (node (lf 918828892453707914) (lf 123156980039726) (lf 918828892453707914) (lf 918828892453707914)) (lf 385063) (lf 63228026183699) (lf 136904835801273)) (node (node (lf 118207768879239) (lf 133055269191766) (lf 118207768879239) (lf 118207768879239)) (lf 101167352037526) (lf 119311441764505) (lf 3244331)) (node (lf 1286173) (lf 103916399665309) (lf 53332555800609) (lf 3342701)) (node (lf 1876149) (lf 15638143177) (lf 139104396091565) (lf 95667980976156)))) (node (node (node (node (lf 4765048839) (lf 105563719991326) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 14832738507) (lf 132506990739664)) (node (node (lf 3422773267) (lf 133053121708086) (lf 3422773267) (lf 3422773267)) (lf 92484965266054652776169490) (lf 6241820755) (lf 16980549869)) (node (node (lf 101715094462613) (lf 15436914790) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719529) (lf 51133398212635) (lf 3408193)) (node (lf 1288047087694594070) (lf 12953551032) (lf 1941733) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 12482723875) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 53331750395921) (lf 2007157)) (node (node (lf 99516071190675) (lf 12885450816) (lf 99516071190675) (lf 99516071190675)) (lf 4094074931) (lf 9003002018649834406036) (lf 3514795)) (node (node (lf 50031738724379) (lf 16241279082) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 68725718605909) (lf 3211601)) (node (lf 18143888220177) (lf 125358554317000) (lf 1908841) (lf 123154966773776))) (node (node (node (lf 909820593553113227) (lf 16241279011) (lf 909820593553113227) (lf 909820593553113227)) (lf 11611234445) (lf 132505178579089) (lf 9298276040563618513076)) (node (node (lf 47832446984211) (lf 868419) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 53332287348809) (lf 3440927)) (node (lf 120409073885339) (lf 33539064504349) (lf 123709890928797) (lf 3318163)) (node (lf 1400995) (lf 7047094345) (lf 7315742763) (lf 117657945423896))) (node (node (node (lf 3154370571) (lf 11677810734) (lf 3154370571) (lf 3154370571)) (lf 11745444006) (lf 120410953392339) (lf 136904768684216)) (node (node (lf 118209782145171) (lf 14630559834) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136309) (lf 136903762043081) (lf 3277107)) (node (lf 85837127663781805736280076) (lf 139101174472885) (lf 1585320401054597152) (lf 3424627)) (node (lf 56628540203047) (lf 58829979607051) (lf 1135037413527748780) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da4a8c3f1077d 0x21f24a9c43b07d2 0x22024aac9350c0a 0x25564aa86030c16) (w 0x1c7436dc7a70db5 0x1f9a4acc19f12af 0x5240cf495b89de 0x257e226843692bb)) (q (w 0x2442392c6c10e49 0x1e3a4adc93912b6 0x258e39089618f22 0xefa4b2c1491159) (w 0x1e443b249678a02 0x15fc3c7c78f12d3 0x15fa4b6c66f12d7 0x524459496f837a))) (q (q (w 0x1b6c3b049719206 0x25d63d3878a92e7 0x1d84388c7a70e21 0x1bba4bcc34712ef) (w 0x25ee0f287310ebe 0x25d4381497d8762 0x25fe1e0843a92eb 0x17624c0c2fb05e9)) (q (w 0x10744a84983845e 0x10e24c3c439130b 0x114c1df4989883a 0x10141df498b889a) (w 0x263e35f8792931b 0x10e2371c6c10dc5 0x3944ae4991887a 0x20324cac1bd1327)))) (q (q (q (w 0xf0421c499786b6 0x6924cdc4c31333 0x267e0d3899d8152 0x24d24d0c0ef034d) (w 0x10ea49ac6010c0e 0x101c21d4987930e 0x6f40dc87be9347 0x1eec1e687c2934b)) (q (w 0x23a41e68902934f 0x26ae22b84389353 0x1b9c37ec7970df9 0x6a24d6c1e50542) (w 0xc1417249af820a 0xfb42d885d69363 0x26d616b86649367 0x26de32483610d2d))) (q (q (w 0x26e631384270c41 0x26ee1f483f109ad 0x26f61f4844b077d 0x1c724dfc2cb0565) (w 0x270e1a189c18e22 0x27160de835d072e 0x230c462855311a9 0x271e19481f88aa7)) (q (w 0x1d8a4e4c50d0b11 0x16224e5c79d0f3e 0x3cc0d349cd88aa 0x2746424800e939f) (w 0x1c8c4e9c7690ecd 0x16224ebc57d13ab 0x1af438349d988c2 0x1c1e4b9857c8d7b))))) (q (q (q (q (w 0x276e3ce879f0e3d 0x27760ac815d001d 0x1d843aac7a70ea9 0x278635f871693bf) (w 0x1b74389c79f0e25 0x27864f0875a93c7 0x277642089dd1155 0x56c426c84d001d)) (q (w 0x57e4ee815f02ae 0xe624eec7550f35 0x21a400749d793ae 0x2116422800e93cb) (w 0x3a427c84f001d 0x53c0a888419082 0x1b2c3bc86ec93cf 0xefa05cc0b903ca))) (q (q (w 0x15842ae89e9889e 0x27b62c2858913d7 0x27a24f7c3cd0865 0x11242c349e98aa2) (w 0x141c4f8c3bf0ac2 0xefa4f9c9ed0a1a 0x271a4fac5610aba 0x13dc4b349c7865e)) (q (w 0x27de4ea839892cf 0x5be0b8800902dd 0x3a0b8c449077d 0x1c0a428c3bf10a2) (w 0x263c33749f98f4e 0x27ee4b1866e931f 0xba44fec9f90e39 0x280635f870893ff)))) (q (q (q (w 0x1d32501c6e105d2 0x281e36f8a058f22 0x1e9c3a44a098992 0x1b7a505c78b0e93) (w 0x20f40074a0d8d7a 0x263e4c7874e907b 0xe8a507c24104f5 0xc1447c4a118706)) (q (w 0xbe2509c8c1111e 0x13844504a15841a 0x1d8250bc893111e 0x1e7c3ce4a198e92) (w 0x1afe35f86e08f3b 0x224c46283051231 0x1c343cc86e88dc3 0x5940d2470d83ca))) (q (q (w 0x225c4f988a29437 0xa8c35a86fe943b 0x21240fc46b58dda 0x1ca41d846ed91de) (w 0x24c443481f89093 0x181430585c490d3 0x79435d86f0943f 0xec4162897a8d77)) (q (w 0x25ee121827e8de3 0x584510c0e90345 0x2896327867c9447 0xbe2513c48d09a9) (w 0x69a514c1dd03c2 0x1c4c3824a2b820a 0x28be1758345145b 0x3a518c1630345)))))) (q (q (q (q (q (w 0x83413e4a3382c6 0x28de3cf8756946b 0x28ee2918a398e96 0x10e251ec3cd0871) (w 0x11cc2914a3f878a 0x290e32786789483 0x291647a85c711e1 0x16ea523c5f50c49)) (q (w 0x161a524c2070b96 0x292e2248437083e 0xefa526c3210749 0x11242c38433083e) (w 0x20bc300882c949f 0x294e106827e94a3 0x10e421b83d500ba 0xd741ad881294ab))) (q (q (w 0x22cc1ad880894af 0x203c1ad88b894b3 0x297641c800e94b7 0x332514ca29001d) (w 0x4f447e4a5f859e 0x90c13d4a61900a 0x29964de862694c7 0x299e2b48389032d)) (q (w 0x13dc534c48309a9 0x8560ee821494d7 0x189431083f30bad 0x181c301893c94db) (w 0x29c6101827c94df 0x29ce2ce85a10cf5 0x29d607582ad05e9 0xfc453bc3f70c4d)))) (q (q (q (w 0xfc420e846894f3 0x220253dc4390876 0x21fa440c93d0c12 0x220453ec6050c02) (w 0x21cc27088849103 0x2a06304891294ff 0x150c47e4a8390ee 0x11a2542c8051236)) (q (w 0x10e2543c3b50772 0x8e41a34a8987a2 0x7cc19d4a8b86ce 0xa141cd4a8d83da) (w 0x1dfe3c8877e951f 0x1e9c3bd4a918e2a 0x188421385fe8ef7 0x1e9e0f882330c4e))) (q (q (w 0xe5a549c3cf0871 0x2a5e34c8a9593b6 0x2a663be879f0e09 0xfea54dc14f0345) (w 0xb4c1c743fb8466 0x40c07e800e953b 0x2a862cf85fe953f 0x9ea551c79d0f19)) (q (w 0xff44bf4aa5847e 0x2a9e4e0834492ff 0x1b9c554c7970d59 0x19b2555c1e50002) (w 0x190c3374aad8b7e 0x2abe277866e8c87 0x1e2a3bec79f0ef9 0xc144664ab18ef6))))) (q (q (q (q (w 0x1ab40004ab39282 0xfa41ea46ad8d5e 0x1b0c38182e68d5f 0x1c0e01484388d87) (w 0x213a55ac6410c65 0x25d43384ab782c6 0x10da55dc2e91573 0x1fba357c43b0d5e)) (q (w 0xd1a55ec303060a 0xe3c1cf4abf9382 0x21ba560c1ed03de 0xefa561c86b060a) (w 0x1b0438c4ac588a2 0x1c6632086988d83 0x6a2557c309155d 0x3ec0d44ac781fa))) (q (q (w 0x2b2e388879a9593 0x19c2566c3050735 0x8d413f4acf8f1e 0x28b41724ad183f6) (w 0x2b4e182881e945b 0x198256ac0590349 0x27f41734ad7896a 0x97413d4ad9872e)) (q (w 0x2b7614d834495b7 0x187a56fc4af0929 0x17ac30f4ae18b92 0x1ca43cb874295c7) (w 0x28ce519890a8e87 0x160a4f4c54f13d1 0x7ec1744ae588aa 0x2ba614982f495cf)))) (q (q (q (w 0x10e2575c30911a5 0x13cc1df4aed878e 0x2bbe26c84d5078a 0x2bc627c83c509ad) (w 0xefa579c3cd0875 0xd9c3fe4af58aa2 0x2be656a827a95ef 0x135457dc4b3077d)) (q (w 0x10ca57ec4251376 0x16413d4aff878a 0x2c0e25a83be9603 0x2c1627984f9077d) (w 0xefa583c3cf09b1 0xb5c3314b098a16 0x2bd2585c6790cfe 0x139c3374af58a9e))) (q (q (w 0x2c3e02d8436961b 0x19e433e82330ba9 0x2c461f584388bab 0x113c0b84b138b12) (w 0x2c5622a843282e3 0xbe417a822b0429 0x1f4e3e9800e962f 0x2c661d282d30745)) (q (w 0xec40008aa90e51 0xacc16683a08e53 0xa645554aa9937e 0x79c0074b1b852a) (w 0x118623083be83cf 0x2c7633c85a11615 0x161258fc1670349 0x145c590c589084a))))))) (q (q (q (q (q (q (w 0x69a591c3b30772 0xfc42c24b258152 0x166c2c74b278b0e 0x7c401d83be8b1f) (w 0x27de4fb857a8077 0x15b62b683b90add 0x10ea2b7c4450afd 0x8cc33e4b2980b6)) (q (w 0xf340894b2b8cf2 0x1ad40f24b2d8052 0x2cbe4b9857a8d6b 0x35c0cf4b31833e) (w 0x2cd615382f49667 0x161a59bc79f0db9 0xfa42dd4b3988ba 0x278c1a34b3b87e6))) (q (q (w 0x2cfe09d8b33167b 0xe5a5a0c36d072d 0x10ac2ff49fb93f6 0x941f7803e8bff) (w 0x2d0e2e38626804b 0x13245a2ca190afd 0x1d5e59b8756968f 0x2cde0a4852512ba)) (q (w 0x2d262868507077d 0x19c45a5c5bf0c4d 0x14145844b4d8626 0x118622d84609613) (w 0x81c007824103f1 0x17e41df4b4f841e 0x15fa5a8ca790c42 0x4ec0cf4b5392e6)))) (q (q (q (w 0x35c2718a0896ab 0x6b43e74b579666 0xf3426c4b598f52 0x2d7629d852496b7) (w 0x149c5afc3fd086d 0x148c4ef857a96c3 0x1ae438d873c96c7 0x6925b2c0010802)) (q (w 0x5540d24b6782a6 0x2806500874e96d3 0x28341734b6b85ce 0x15ea5b7c19f16db) (w 0x67a3a6c74d12d2 0x28240cf496996a6 0x5443fb4a0981ca 0x2d4e0db81c31032))) (q (q (w 0x1f525b8c3850741 0xdcc1d04b73836e 0x1cce39983b096eb 0x2125bbc0f90fa9) (w 0x276c34d4b798242 0x1d8421e857c93b7 0x115421b4b7b886e 0x2dfe30e867896fb)) (q (w 0x2e0606c81cf168d 0xe923a7c7690e9d 0x1c945a049c7938e 0x69440c4b838ed6) (w 0x1c2e393870a970b 0x20625c3c4550871 0xa426a4b89834e 0xc9c33e4b8b89a6))))) (q (q (q (q (w 0x2e3e1ae886e971b 0xe925c8c3670689 0x1e8c34d4b9385f6 0xbaa3b3c7670ed2) (w 0x13ec2c14b958e16 0x2e664ef857c972f 0x4e40bc81930fed 0x3940cf417986aa)) (q (w 0x1cc43af87849737 0x1f525cec3b10c96 0x6f40db886f138e 0x131a4e3c87b1072) (w 0x2e863b28b9f940a 0x173c2db822b0cfd 0x2e9610485b69747 0x1cb41d84ba78b9e))) (q (q (w 0x2ea61e885bc8e5b 0x260e2da89830b79 0x2d7a5d5c5c70cf1 0x2dcc40c4bad887a) (w 0x3c54f80ed16e7 0x5241a448399072 0x2ebe0a48524953f 0x2ec62648a190af1)) (q (w 0x19aa398c7310761 0x112c21b4bb38f1e 0x1d0e3a183b0976b 0x1d6a5dbc5090cf9) (w 0x394173475b8ed2 0x2eee06384be9773 0x69a5c1cb830af5 0x5e434c4bbd81e2)))) (q (q (q (w 0x1d643d0857b16ba 0x2dda0bcc53b0eca 0x2dde4378ac30626 0xe7a5dfc963072d) (w 0x12cc2c44bc186aa 0x10f42bf4bc38b0e 0x2f1e1e684d2978b 0x297a5e4c5c70c3d)) (q (w 0x78c2c74a5f814e 0xade0f082b68b1f 0x862109c1dd0425 0x1684330421983ba) (w 0x198e2d086628cc3 0x9122c8c1e30b21 0x77c123424583be 0x85e0ee8216848f))) (q (q (w 0x26ca15cc1e10571 0x168432f49b38b3a 0xad60f082b48cbf 0x26d2159c1e10565) (w 0x168433249b58b42 0x17f62cf85fc8ccb 0x17ea2ecc59d0bb1 0x16742eb45fb8b3e)) (q (w 0x26fe0f089be8baf 0x8f256bc5a115ad 0x16542e2423d83ae 0x192e2cc864a8b8b) (w 0x1932200c3a90801 0x764151464d8b32 0xa860ec82a08547 0x17ca14fc1d9053d)))))) (q (q (q (q (q (w 0xeac23e45f38b2e 0x11e61d5847888fb 0x80223dc3ab08f5 0xe9c1e1420183aa) (w 0x76e0ed858c8787 0x29aa2c6c595143d 0x1cc5334a1f81da 0x28ce4328a3294cf)) (q (w 0x26b2535c1e11551 0x77c5a749ad83b2 0x2d3e1d48b649553 0x2e02527c3b3149d) (w 0x1adc0004b6589c6 0x1ae635c80008d6f 0x2358c6b10001 0x1b9c0f240018d66))) (q (q (w 0x1b9e37481e48d67 0x792374c6eb03c9 0x1cac1d841e58dde 0xec639783b08dd7) (w 0x1b521f3c73907cd 0x1e441f346d58f3e 0x1b3e3b486ce87cf 0x1b4236bc7690dad)) (q (w 0x1c9c36c46d18e4e 0x1bbe3cb876c8db3 0x1bca393c7970e69 0x1e6437346f38f2e) (w 0x1bae3cc86ea8dcf 0x1ba2358c7890d61 0x1e2439646e98f12 0x63bc80008e57)))) (q (q (q (w 0x1cea1d8c7790761 0x1d7c3a9472d8ebe 0x1ade3af86b68e5f 0x1be2398c75f0e61) (w 0x1c6c35c46f98e36 0x7760ee800e8d73 0x3a0f5c1eb001d 0x77c00741e383c6)) (q (w 0x7860f0800e83bf 0x3a0f4c1e9001d 0x2154007471b902e 0x1ce6430800e8e6b) (w 0x3a39dc85d001d 0x219400747538fea 0x1da642c800e8ebf 0x7e2007c7af001d))) (q (q (w 0x2c0fc4007800e 0x3600681f88017 0x76e2c983ad03b5 0x26ca0fcc59b0b21) (w 0xc52a4591845e 0x1de60d58b3e8edb 0x293a3c4c1b716ad 0x1c4c1a247918776)) (q (w 0x7b42eb86268f2f 0x1e7e31287999542 0x26fa3d7c13f1721 0x181c43e47f585da) (w 0xe5a42ac87f102f 0x178c34e485986b6 0x28dc3ce83470a4a 0x1adc380469d8e26))))) (q (q (q (q (w 0x21762028a5c8e03 0x21863378a0b098d 0x692432c403086d 0x1e5c36e49b38272) (w 0x1b7c4b086708f2f 0x293e09e8b9a937f 0x149252ac36b0d75 0x150c09f869b13ba)) (q (w 0x19445d54b3f86ce 0x2e060a881a496af 0x161a5c8c3810745 0x2f364408bcb88aa) (w 0x124a5e7c41f086d 0x158c59c4bd1815a 0x2f5608181a697a7 0x258e1cd89630ce1))) (q (q (w 0x2c006800714b9 0x16fc0fd85ba97af 0x5ca5edc3c117b3 0x17ac3124bdd800a) (w 0xac407d82f497bf 0x2606149898097c3 0x2e7e36f84e7173d 0x1f525f1c2fb1781)) (q (w 0x2d5a5f2c8191666 0x27742914be78a0a 0x2fae5af852097d3 0x148a430c0d910c1) (w 0x2fa434c4bed8eae 0x1a525f4c367027e 0x1e74290862f0bc2 0xefc25989cc8bc3)))) (q (q (q (w 0x10e25f7c88110f6 0x2fce0018bf187aa 0xe5a5fac4370812 0xa6c5b74bf792ae) (w 0x2e7e06b8b9e97f3 0x69a5fdc0d9098d 0xc244304bfd819e 0x1b9c3b785c490c3)) (q (w 0x30062d5862e97ff 0x19ba601c101034d 0x4ca602c2e70c5a 0x6cc5994c07807a) (w 0x2fa62a18be89813 0x2f32605c4551101 0xbbc0d34bcd97de 0x59c0b18a5c97df))) (q (q (w 0x303e1b883a2981b 0x19f2608c46b09a9 0x304e34c82fb0c7e 0x305609e85430a45) (w 0x11ea5ebc87b17ad 0x7ec2db47438e86 0x89c2e24c178b7e 0x159c2b483be9833)) (q (w 0x30761978bd69837 0xe8a60fc79d0d29 0x2b424b4c21870a 0x21ba611c4d709a6) (w 0x1dcc2f94c258746 0x309e2e485b48ee7 0x16fc5714c298792 0x84a615c66b0d2a)))))))) (q (q (q (q (q (q (q (w 0x30843fb4c2d81f2 0xfa430f4c2f90de 0xfcc31043e987da 0xb1c3254c318c4a) (w 0x21ba325c66b0ce2 0x2da440c4c338742 0x19ac60c866e986b 0xe845c7829e9833)) (q (w 0xafc1aa82fb05c2 0x1bac3b78c18857f 0x2e3e1be800a8edf 0x20e408180f716e5) (w 0x2dce4e5857a9073 0x27542bd4c378d32 0x1bd41004c39872e 0x16f41f685b69877))) (q (q (w 0x30fe21e861e987b 0x2972383c707033d 0xbd2620c0f701da 0x11842c34c43815e) (w 0xed41e48c22988b 0x31262e48626988f 0x30ae3ce89611855 0xefa625c2fb072d)) (q (w 0x19ea2acc5590aae 0xe5c34c82fb0c7e 0x1dac3b187250f3a 0x31365a1843d0afa) (w 0x1bde37486f70479 0xe7a626c5c71899 0x1d9c2be4c4f8646 0x314e2a6836718a3)))) (q (q (q (w 0x31563fb81551709 0x16dc2da802b0425 0xbdc16582b698af 0x4041088c5985f2) (w 0x2616255898498b7 0xefa62ec5d1077d 0x16d262fc4ff09ea 0x14241df4c618b9a)) (q (w 0xb443314c638a22 0x21ac193867b05ea 0x33c06b80e50faa 0x319619983a485a3) (w 0x171c5d584b91615 0x12cc212895098cf 0xed42e88b0a92a3 0x31a6199867e9617))) (q (q (w 0x21bc635c35d072d 0x31be1ae839898db 0x31c632c831d0cf5 0x31ce0db80d7168d) (w 0x19f263ac2ad05f1 0xb643314c77863a 0xed41dc8bcc98f3 0xe1c1c48bd698f7)) (q (w 0x31fe1ae89f698fb 0x1892640cc7d0d55 0x31da641c579087a 0x2e8c62b4c778ca6) (w 0x321e1ae8c4c990b 0x67a644c3f11891 0x274c2bf4c8b81aa 0x323e0368084991b))))) (q (q (q (q (w 0x2e12648c3cd130d 0x266a649c1390292 0x21f24cdc759140a 0x21fc30388810b8e) (w 0x70c62a8818992b 0xf342da4c55836e 0x2d4c41c81a6992f 0x20e60db8819170a)) (q (w 0x15e45a9c43d0c4d 0x11cc2618a050eca 0x30342848be49933 0x10c429983bf0272) (w 0x11ac31389510896 0x1d8437187490986 0x136c43d857b0ed6 0x2f961e883c11912))) (q (q (w 0x2202606c421086d 0x7343ea4c9b8c4e 0x11641df87b10a12 0x21d45f28c9b0896) (w 0x325c1e088731932 0x220443e8c890b6a 0x325443f81f90c0e 0x136c441887710f6)) (q (w 0x1cdc1d783c297cb 0x13c04d86b9169e 0x130c2908523003a 0x86c4be409b898e) (w 0xa4437386fa875f 0xed432b85d48523 0x181c64b887c8dcf 0x1bee43f81f9192a)))) (q (q (q (w 0x85239bc4af077d 0x14824bec5d30b8e 0x3194437499b9336 0x32660e681d10faa) (w 0x138c0e7874d0985 0xc9c19187d510de 0x21f42da8c850782 0x7e464a86070cfe)) (q (w 0x1bec439847310fe 0x326e5f2888310ee 0x189a5fdc4e317f5 0x327e4408c9d992a) (w 0x328633f83271909 0x1a344378c8710d9 0x32143d883231932 0x325464f84590cfe))) (q (q (w 0x7e434288871102 0x326c43a8be510ee 0x28dc5f54be590aa 0x130c00e83c297d7) (w 0x183c34a401d898e 0x26a1e1c6410cd6 0x30ac3b2409b88e6 0xf14611460f8ec6)) (q (w 0x25841e14c2b876a 0x15e43b187650f3a 0x135c62087d48787 0xe6a620c4db09de) (w 0x18c230bc6710c2e 0xe945bb4ae995d2 0x148423582fb16b6 0x2584338843b07fa)))))) (q (q (q (q (q (w 0x15e43b087650eaa 0x21d42df888510ee 0x28f45f283cd087a 0x30b25bbc1f9192e) (w 0x310426b87d50006 0x221a616c4db09de 0x258433586410d0a 0x28f421e85790eca)) (q (w 0x16fc1178c2d16ee 0x21dc1e68c970b7a 0x7e44418be5110a 0x11cc1fe899a96ef) (w 0x14824cdc875086e 0x1d542618c4192fe 0x10f42bc87610e92 0x266e43a84731336))) (q (q (w 0x1a641aa835d1849 0x16fc335878d0f3a 0x21b444386270c82 0x266c440868d0d0a) (w 0x2ec2612c88310e6 0xf0437e8475057e 0x16d4359862f0c62 0x89c2f785db06c2)) (q (w 0x1a5434c866f0b7e 0x21b444386410cd6 0x20dc43c868d0d0a 0x1d943bd879d12c2) (w 0x10f42bc87610ec6 0x21cc53f899b184a 0x2f94442887716ee 0x89e441887f03f2)))) (q (q (q (w 0x215215fc78f0af5 0xa3435d4227844e 0x2a8c33542898512 0xf0c30886150d2a) (w 0x18b417343c38c82 0xaf615e89ac8f1f 0x2bea4cdc43d1479 0x2f643384aa3883e)) (q (w 0x123c07f84d496ef 0x2f96210861e97b3 0x309622585c713de 0x1a64642c3550745) (w 0xc8c64cc67b0c7e 0x1d8c3ce8c8710de 0x326e2e388770af6 0x21ec62f8c2510a9))) (q (q (w 0xbec57385ba993f 0x1944264867b0782 0x21cc3ea851501b2 0x328c1998c989947) (w 0x21ac38587490f3a 0x1dac3b0876310de 0x21dc2bd8c871936 0x3266345886d0b8e)) (q (w 0x1ec464dc4590c4d 0x328e43b87d5039a 0xefa652cc0d0c3d 0x326465185091372) (w 0x221c64f887b1912 0x326644085c7044e 0x2152562c44b1589 0x17443134c999932))))) (q (q (q (q (w 0x328e1df8451193f 0x2bfa5dacbb5077d 0x2d5c40b4aff88a2 0x21fc64e844b1946) (w 0x2204113887b1932 0x327664e88849933 0x11441df8b5710a9 0x326426d8c9d0896)) (q (w 0x2204442822710f6 0x215264cc2270d06 0x2ddc1744c9d947a 0x2064082886b0612) (w 0xf345ad80cf12ba 0x1a24436887510aa 0x1c2c4b088390d16 0x1d943ea84810dc6))) (q (q (w 0x15e44b383bf0ed6 0x327421e844b08a2 0x2204113887710f6 0x144a41cc4db1932) (w 0x6425bbc3b30772 0x29745eb8b0f00d6 0x2e2264ec2b10552 0x33c64e886b01ca)) (q (w 0x1d243d784c90fee 0x2cb2653c2930e22 0x1ebc3fb8c9d1702 0x132452e87510d82) (w 0xf441e080cf0156 0xe945614b2d8526 0x19c417d8b2d05ee 0x164431e8ca70f16)))) (q (q (q (w 0x10e41e083d10b5a 0x199c31385bf0b96 0x21d4345886d110e 0x16c0d24b2d8d12) (w 0x2974653c43b193b 0x257440c80ef01d2 0xf40964ca9819e 0x19c417d82f70422)) (q (w 0x31b2655c5bf0b96 0xbd4636c2fb0642 0x21b465585b50c72 0x264c5c446398d16) (w 0x32a431c8cab90d6 0x1a2c4368c89110e 0x1c9422c868910ea 0x1d944b0876b0dc6))) (q (q (w 0x18e626d843d0af2 0x1bfc1a489b70541 0x149400085e90bba 0xa860a480e300f2) (w 0x20dc43882df1712 0x1d543b586c1110e 0x15e43b1879d0ec2 0x27465580cf09b6)) (q (w 0xf045d884c3019e 0x1a2c436862b0c72 0x1ec443f868910ea 0x1d243b586e308b2) (w 0x136c21e85790ec2 0xb4c1c08c1c8c73 0x1fdc43783a3074a 0x1ec431c81c703a2))))))) (q (q (q (q (q (q (w 0x12ac25b8b2d08b2 0x144c28c84b50966 0x89c43b88551912 0x20e443984db1102) (w 0x1a6a31ccc990cce 0x177c1a1483995c6 0x2b124dbc35d0d36 0x21ec5e38a3d0902)) (q (w 0x10843cc4ae390aa 0x2cb631284370f33 0x21ac4c981a31031 0x1a2c43682b1015e) (w 0x2e26067868910ea 0xacc60ec37d0741 0x26dc17b87f710de 0xa4c5c480cf0f5e))) (q (q (w 0x19c431e84c905f6 0x16fc2d685910782 0x258431f86270872 0x1b8c36087490f3a) (w 0x1d843b187650c1e 0x21fc333857b0ed6 0x21d4345886d110e 0xb34159460f8d12)) (q (w 0x16fc5c986708567 0xbec06782f71586 0x16441e086710992 0x258431384390b7e) (w 0x199c3b087650e92 0x26d416c83a0859b 0x17e464142d98cca 0x17e431247af938e)))) (q (q (q (w 0x18f41d282cb17ae 0xb6465285cb0b5a 0x3a442e42d98772 0x73c3ea8437034e) (w 0x1ebc40c82d910de 0x199c53f843907a2 0x5e42ee869485b3 0x19ac3c689610f3a)) (q (w 0x5e631f84b9097a 0x2f5c31282650745 0x6923d7c3a50596 0x2064204885d961e) (w 0x1ebc43781bd086e 0x172c2d681790c7a 0xefc31384390b7e 0x21ec30782cd05b2))) (q (q (w 0x21fc3338a7f10e6 0x5e63448875110e 0xf042618beb0e95 0x21d40bc846b0872) (w 0x199c53f88730d12 0xb363cc862482f3 0x5e633381791659 0x2574150809d16c5)) (q (w 0x102216cc9930292 0x2064225843b193a 0x21b4344887505b2 0x1d543b1879d0d16) (w 0x1dac37186c10ec2 0x11643d8843d0af2 0x199c53f887f02f2 0x20dc315888710e6))))) (q (q (q (q (w 0x2ff426445ad90e2 0xb6440c85ad0782 0x21cc315883710e2 0x1b0437184590f62) (w 0x1d843aa87490ed6 0x1d8c3ce888710fe 0x29fc0bc843d0af2 0x21d4345886d0cce)) (q (w 0x172c31042d98d12 0xe041be8aa117ae 0x71c43787f70746 0x1ec422582d903a2) (w 0x5e4303887d08b2 0xfb4313417990fe 0x5e416cc4510872 0x89c43b863915c6))) (q (q (w 0x10e20bccc991102 0x1a0c0bc45ad88b2 0x112c4324179844e 0x7440e38c2e844f) (w 0x1d243aa809a8c1f 0xa7a04dc57b0ec2 0x1cc43c2429f8dfe 0x1bfe270857e8c73)) (q (w 0x25aa3c2c5c7192d 0x16fc51e866b087a 0x1904303887d192e 0x7e443f86fb110a) (w 0x1e664418877110e 0x325c2de85cb1859 0x1bec4428817079a 0x220443f88730f32)))) (q (q (q (w 0x2d1a37dc87703f2 0x1424650479996a6 0x1e6406b82d10faa 0x325443e85b50782) (w 0xb460fc887f0c0e 0x13242bf83c11321 0x1e4c3a489d30f5f 0xf6c3cc48378f16)) (q (w 0x20dc3b7866b0b7e 0x1dbe306887110f2 0x10e42c88c6d05ed 0x1c944e9857f087a) (w 0x16fc33587950f26 0x14ec43a868d10da 0x221443b8179110e 0xd541ae8c328f33))) (q (q (w 0xa4c31885db0d2e 0x258433782fb05ea 0x1d8c3b2877b0f3a 0x176e06786410ec2) (w 0x176c41bcb530afd 0x35c43587d50f32 0x181c3b780cf01ca 0x151416888850c82)) (q (w 0x21fc346886d0a92 0x5e429d88751102 0x220c37d888710ee 0x3254650887c85a3) (w 0x29fc27187d50c0e 0x1bec26082d109b6 0xb4643b887f03f2 0x2b622edc3d10875)))))) (q (q (q (q (q (w 0x30d237dc35d0536 0x21d42a687f705a2 0x21dc44381790a76 0x1dbe1088ba885a3) (w 0x16ea3ccc9910afd 0x25ae108887d87a2 0x14ec43a868905a1 0xb460bc8877110e)) (q (w 0x125a3ccc7610f31 0x2b45e349918956 0x15fa4dbc3cd09ae 0x12d45e3499b9336) (w 0x18741df86ab095e 0x8bc63e8a3d0896 0x7e42de85b51852 0xb4429a887b1102))) (q (q (w 0x5e443a853d0fee 0x2b8e43983cd10ee 0x2cb605880a916b5 0x19f2571cae310a9) (w 0xfdc4c14b5385de 0x2ecc2bf4b898b6a 0x2124393801c9767 0x1c9e3a78780803b)) (q (w 0x130c5028765106d 0x20de2e385b50782 0x1d2c51b8c9316c1 0x21b421c83c10986) (w 0x220c43a84730d0e 0x3202436c2d115c6 0x16f42da82090c3a 0xbec31f8b711586)))) (q (q (q (w 0xf041ed86710cd6 0x1d244b084c3003a 0x10f42bf87610eca 0x22142d1887110f2) (w 0x14d4440886d106e 0x1fdc29b853905a2 0x11cc43b81790a7a 0x7e443a888315c6)) (q (w 0x19fa00ec87f102e 0x220241bc5cf066a 0x21540fc8ca10b8e 0x136c53f84e30faa) (w 0x21dc57184c1003a 0x318200ec2d10d0a 0x109c1df4855878e 0xb44341801c90db))) (q (q (w 0x173c192867a803b 0x98c4e38b8485a3 0xefc06381910326 0x1f5443d85330806) (w 0x14c421b487198aa 0x21c4296843690f3 0x1fdc29a8c4910f2 0x14ec43a801d0a9a)) (q (w 0x220443b8179110e 0x1ec40dd8c3490e3 0x74440887108b2 0x14ec43a854d0fee) (w 0x205c43b8179110e 0x11cc263487190fe 0x2216033808a90f3 0x1022443c4730985))))) (q (q (q (q (w 0x116421b8885148e 0x21d429e87f71102 0x1ec443b817910e2 0x21c443b801d0c1e) (w 0x27ea00ec8710d0a 0x5c42c341798c82 0x21ec00e8c7b0c1f 0x31ec0b88b128f63)) (q (w 0x1ec42b18bcd10f6 0x28e426547b1803a 0x2f3c2b847f78a42 0x7463d81710b0e) (w 0xd1a3d8c7b110f6 0x29dc5e6487193c2 0x219443d8c7b02e2 0x7463d81711102))) (q (q (w 0x205a432c7b110f6 0x205e440887f1892 0x21942c18551179a 0x7463d81710f62) (w 0x31ec4f847b190f6 0x2c4400e87b110f6 0x21ec00e8c7b02e2 0x160c40b89f490cb)) (q (w 0x21ec63d817110ca 0xefa00ec01d0f62 0x142c4fa47b18972 0x187a40bc5890b0e) (w 0x2c22432c3bf0856 0x19cc30f48758892 0x21ee5f68b9a90ef 0x19f41d084b918f1)))) (q (q (q (w 0x198e25a866290ff 0x30da442c54d186d 0x148a4e3c54d038e 0x2b40ee49f1827e) (w 0x69440d49fb804e 0x29fe1e784d694ef 0x2e2561c53b18fd 0x45c25182c50132)) (q (w 0x5f4291822104aa 0x1d541cb839902fe 0x1dac3b087250db2 0x128c378409986b6) (w 0x5f41108255082e 0x53c41e40b982fe 0xb162a68b82822f 0x2282251c74508f9))) (q (q (w 0x1640ef46f18626 0x10ec22684088e8b 0x2c4e1b3869a95c7 0xd1c5b0c23504f5) (w 0x45e0a881169707 0x30e24edc9db18dd 0x1ae25c2c4ef0626 0xe5a5e6c141028a)) (q (w 0x1a625f5c30d06d2 0xda41cb82c7858e 0xd7455f8c6e9853 0x158c2af83be985b) (w 0xd5c1858396985f 0x226c30388989867 0x34005883c986b 0x19043174c37912e))))))))) (q (q (q (q (q (q (q (q (w 0xed444b898698ab 0xfc421c4c6187d6 0x108421a4c6d87d6 0x31e629e8b62886b) (w 0x26a61bc007186d 0x16bc13e4c7b8a76 0x31fe1ae871898fb 0x32062398b4f0a4d)) (q (w 0x1022641c60510d5 0x21ac21d827b00ba 0x227428e844b0c12 0x324e21c889b0c02) (w 0x228464cc6410cd5 0x7e42da85bf0b8e 0x2264300889d113e 0xd22650c89b0c0e))) (q (q (w 0x3f441e4ca58bd2 0x2882654c4d90206 0x268441e4cab82c6 0x1a240fc4cad9956) (w 0x32b428c85c70b6a 0x226421d84071952 0xefc25584550c0e 0x10e4300889d0896)) (q (w 0x324c448889718c2 0x1a1445145199136 0x1d944b086891942 0x146440d81bb0afe) (w 0x224c26d84590f66 0x324c448843d08aa 0x10e444d8601113a 0x12ac58085328a33)))) (q (q (q (w 0x2544630844b077e 0x226a649c897086e 0x324c650c89d0c02 0x32a625584929927) (w 0xa843eb85091141 0x130c40d809d18e6 0x1d243aa879d0352 0x1d843b180cf0d82)) (q (w 0x18ac2bc8bb10ed6 0x2234451868f0a76 0x14641e084db1076 0x276444889b1122) (w 0x1d842bf81bb14ed 0x1a0c44f88870e92 0x9ec1218059013a 0xf0426d83cd111e))) (q (q (w 0x224c21e88910a32 0xefc22c87b308aa 0x30d444b8c610896 0xa8664984371942) (w 0xa8453bc05d04f5 0x324e304889a8543 0xa861508cad90d6 0x25ba657c53b0af1)) (q (w 0x177c34b496f9432 0x189c2d8827c9963 0x21ac28c84551967 0x2264300889d0c12) (w 0x21aa65ac89b0c0e 0x180444e86091966 0x10c444d86071132 0x225c5da4cb38a32))))) (q (q (q (q (w 0x32cc300889d18c2 0x1e7438c4bb59136 0x15ec63187631142 0x6c42a683670fae) (w 0x56440d87f90f12 0x12ac299813902c6 0x228c4448bb50772 0x1a24342868d113e)) (q (w 0xf0426d88971966 0xf4441e83cd111e 0x146444d86071132 0x2ed665a88930542) (w 0x12cc4a88b430a25 0x318444b8cb5176a 0x22641e68601113a 0x2ed628c889b0c0e))) (q (q (w 0x12cc4a88bcf077d 0x2dda659cc61112e 0x227444b83b9188a 0x181c44c83cd0c02) (w 0x2dde65985191136 0x2ed41508409086d 0x16cc31e4b7796ee 0x1a2c04e80af04fa)) (q (w 0x1d843a48887113e 0xf0426d88a3195e 0xf34447860910d6 0x181c44c83d1107a) (w 0x10f45da88910542 0x1ecc22a88930a32 0xefc25584b508b2 0x226c300889d0896)))) (q (q (q (w 0x1fe204ec89718c2 0x71c150c88b1842 0x1d243b0857f03a2 0x274341889f110e) (w 0x115422c88930f66 0x22741e084db087a 0x22641e6888f0c02 0x224428c889b0c0e)) (q (w 0x2d0c44c409d976a 0x227404e8b770c0e 0x16da04ec89b0c02 0x12ac5e84519840e) (w 0x107620e840890d7 0x277e2bd89df0a41 0x2dde2938a390985 0x192a5dac05b0351))) (q (q (w 0x225c61b46398c72 0x2f4622b85868c97 0xe8261bc32f0749 0x32be1be8c618652) (w 0x64a659cbd31691 0xdf43254cb582ae 0x30465a4cb78702 0x6540528198996b)) (q (w 0x32e61178216814b 0x192a65dc20704f1 0x1d265ec37106de 0x32fe0c8819304c6) (w 0x192a545c13f1515 0xefa660c329065e 0x7ec13f4cc3878e 0x331e0e387f2998b)))))) (q (q (q (q (q (w 0xbec3178a9905d1 0x332633c867f0c7e 0x332e26989fb09ad 0x16f42df81fb1575) (w 0x98413d4ccd8b6a 0x33460f68a6c999f 0xe6a55fcabf0731 0x264426b49ff93fe)) (q (w 0x334e081884e9323 0x91a66ac0ab03c1 0x9f413d821703da 0x10e266bc27b00b2) (w 0x336621d841d883a 0x261621c898509ad 0x336e1e78b070876 0x9f266ec0fd1461))) (q (q (w 0x10942994cdf8416 0x77c0ee827e99c3 0x339653b843699c7 0x84a4ffc30313fd) (w 0x339e2da85bd045e 0x6822e0c5c11555 0x73c3f04ce982a2 0x33b65ea884e99d7)) (q (w 0x135a677c0fd034d 0x33c61e78b070956 0xd1255bc167156d 0xfdc2dd4a2d945a) (w 0x33d61e685bc99e7 0xbd2673c3cd19cd 0x8540f7822b056e 0x264426c421598b2)))) (q (q (q (w 0x33de14d86329323 0x11a2539ca731259 0xa6c1724cf9884a 0x167464b891e99f7) (w 0x26145ad4cfd8b36 0x16ea4c2c3cd15e6 0xfb426b4cff879a 0x1b140324d0187ee)) (q (w 0x26ec51f40658d62 0x28fe1428c6e8d8b 0x340e08080fb13a1 0x34160018009021d) (w 0x3352234cb3b08d1 0x341e17b82f30202 0xf52684c5c70b6d 0x157c0b84d0b88a2))) (q (q (w 0xf1c6794d0d8b12 0x343e43a881699e7 0xf52688c41f0811 0x174430f4d1387d6) (w 0x345e07284c69a2b 0x231440f81bb0f6d 0x346e301891e9a33 0x15ea5b5cb6b17f5)) (q (w 0x1c39c4bfb8a9a 0x210268ec9290016 0x347e458800b000e 0x3486005800719c5) (w 0x347a691c47316c5 0x346904d1f801a 0x1c005871a9a43 0x3496414800d1052))))) (q (q (q (q (w 0x1c005800d1089 0x109c5504d279192 0x2fa2694c6210c4e 0xafc3374be98c82) (w 0x5840b28844857f 0x34b625684929a57 0x334201ac035025d 0x8ac13e4d2f8bee)) (q (w 0x14ec29e88129a63 0x5940b0884e9a67 0x12ac28d4d35915a 0x340668085d69a6f) (w 0x34e6456853d0ff5 0xafa563c14f158d 0x4145144d3b8c82 0x34fe29d8b629a7b))) (q (q (w 0x35064db8677192d 0x24326a1c483077d 0x34ce69988030a9a 0x15c24c8c68b1321) (w 0x21e26a2c5851642 0xdbc1d0474d8e9a 0x35261a8827e9a8f 0x9fa6a5c20504f9)) (q (w 0x352c6924d4d841e 0x353e21680749a97 0x35461d983b50ae1 0x2c9a542cd331509) (w 0xcc41d24d519aa2 0x13545c581089aa7 0x3556107827c9717 0x8fc1218d4b03bd)))) (q (q (q (w 0x118c1df4d4b84f6 0x9c13e4d5788ba 0x74106882a9ab3 0x4ba6adc6090c0e) (w 0x11846244d5d8072 0x171c3104c49876a 0x3586303882a9abf 0x20b26b1c5d30c4d)) (q (w 0x195c5624d658c0e 0x35a630488189acf 0x7e411585b71ac1 0x193c2e9867f105a) (w 0x35866b2882a8c9f 0x193e3278d659756 0x35926b5c6590cf1 0x193e3278d250cb2))) (q (q (w 0x189a6b2c5c71ac1 0x3594327882912a2 0x35be304882c9adb 0x34c46b448199032) (w 0xefc32b882d0cf6 0xfc441486210bea 0x35943278d250c4e 0x1aac169867a87e3)) (q (w 0xa6c5b54d698cb2 0x206c17d847301b2 0x31c433d8831104a 0x196440e86830d0a) (w 0x2c2441187d1104e 0x35a42fa8c5f18c6 0x193c6b28d6d07e2 0xefa1f8c8290d0e))))))) (q (q (q (q (q (q (w 0x12e46a2464f88ca 0xfdc2ec4b6b8b0a 0x16da6a2c6770466 0x139c43045cf8b9e) (w 0x359622b843690c3 0x35b660d83890d55 0x1f5a6b8c4730fed 0x332a6b9c8a109ce)) (q (w 0xfcc2ec4d758056 0x138427387e29aef 0x1fbc27189189af3 0x13bc3ef4d799af2) (w 0xc7c1d24d7b91d6 0x16141f987b09afb 0x7723d8c5891642 0x23e26bfc16302ce))) (q (q (w 0x1fa26bdcd791af6 0x245a6c0c91309c6 0xada6c1c7ed09c6 0xade17b82f30156) (w 0xee42ae85fd0d55 0xe041be8d249b0b 0xecc5a489d89b0f 0xadc1a582f29b13)) (q (w 0x21e439386348697 0x8bc13e4d8b88e6 0xecc20489529b1b 0x36462e98d289b1f) (w 0x1cf26c9c1ab1915 0xccc5ba473d8df2 0x1eb40e8882696eb 0x13cc0b849a5934a)))) (q (q (q (w 0x2c142c44d958b0e 0x366606281369b2f 0x275e1ad81c913ad 0x366e07480ef1079) (w 0x17fa435c4cd10d5 0x41468145ff8b3e 0x33061908cc09a07 0x366a4d2c9a51a31)) (q (w 0xddc65a4d1981e2 0x34562288d14996b 0x2c2a697c1f51a5d 0xee43c84b0b876e) (w 0x1d0e1d587428f23 0x316a373c3bd0dcd 0x138c6394c5b800a 0x1ec62ce87b098e7))) (q (q (w 0x36426b6c1f51ad9 0x7d45a84d9183da 0x434002811096a3 0x44627f8c2a821b) (w 0x33424c8c68d1321 0x73c5c24c2b83ea 0x26609f8098970b 0x2022fec2610bf9)) (q (w 0x347a040c6b10d8e 0x19044c746c79162 0x9c0d348b1910e 0x14f409f8d22931f) (w 0x2f760018bdc99a3 0x32e268fca8d073d 0xe7a691c02b0b62 0x29c4690831906fe))))) (q (q (q (q (w 0x17413082469b37 0x367e1d98aa09b3b 0x368613e82031a41 0x6a26d1c24704f5) (w 0x342c21d4da59afe 0x167c3104d0b886e 0x11ac31e4da78b3a 0x367c2eb4da98c7e)) (q (w 0x36ae56d838e9b3f 0xf526d6c14f1591 0x1aba6d7ccd91b1e 0xff45bb4db180ba) (w 0x1ff26d9c4370782 0x30f42ec4db58386 0x2a8c2c34c3d8b6e 0x36e656d83a29b6f))) (q (q (w 0x692621cc431591 0x19044e34dbb9afe 0x3c40d149c786ce 0x36fe036808a9b7b) (w 0x341e683820b03b9 0x370607d810119c5 0x1c005800d0ebd 0x37046214dc3925a)) (q (w 0x21e44754c439a0e 0x371648b8d0791fa 0x18f23cfc43d0f3d 0x14ec46a4dc78caa) (w 0x30544ee86989b93 0x10be217807693bb 0x305613e85910871 0x372e1b8836f1a41)))) (q (q (q (w 0x2c126e6c0f905e9 0x19044984dcf8ac6 0x3472498c92d1252 0x343af89e50c82) (w 0x24c649880070016 0x1c005800d03c5 0x83461e459b8b36 0x374e00681dc9ba3)) (q (w 0x37564a486411289 0x375e40885431215 0x5fa6ecc6411141 0x2bea027c04f00c2) (w 0x18626a84d907d6 0x18ca6edc4e710f1 0x367c69446338e4e 0x367e07f82f48e4f))) (q (q (w 0x272e2bd89cb0e31 0x20aa6eec4550c4d 0x36455d4ddf8c06 0xb9a55dc30909ce) (w 0x4043e94de18536 0x343e94de381f6 0x1f9400387e50016 0x2c00387689bcb)) (q (w 0x77a6f3c923001a 0x1da26f4c00d000e 0x297652e8deb8c12 0x24ca6f6c2a705e5) (w 0x746f7c60b0c12 0x37ce09d88029be3 0x315a6fac6091bcd 0x9e45eb4c578b8e)))))) (q (q (q (q (q (w 0x7740ef8de70c12 0x29cc006800b000e 0xe7c1bf83830cce 0x37de3038de694e7) (w 0x174c33d86a90c41 0x1882354ca73073e 0x182445a4a738d4a 0x37ce0a48df29bf3)) (q (w 0x16126fdc6071165 0x182c39a4dfd93ea 0x3806305891e9bff 0xcc41958dff000e) (w 0x38040054e038d52 0x1aa419583311c06 0x380c700800c9c07 0x315c35483310656))) (q (q (w 0xcc42cd832304d6 0x3482700c6a90656 0xcac7008bd71b4e 0x9f25ebc6a90662) (w 0x28445eb4e01842e 0x39406a87de97af 0x381630587e69c07 0x2132703c3191be9)) (q (w 0x1c3a9884f0a7a 0x213a704c00b001a 0x382e005800d000e 0x38360e381c30f51) (w 0x6640c9805300e9 0x322e0a48c8a80eb 0x368a6bac0031ae9 0x5243f94e0f8006)))) (q (q (q (w 0x4f43fd4e11827e 0x1f5c06b888e9c27 0x6dc3df4e159c06 0x2c0074e178366) (w 0x382e4878e0a9c33 0x3470dc0070e69 0xe8a70ec91f0016 0x3468e4a7394e6)) (q (w 0x1f1403e882c9a3b 0x388607282e89c3f 0x26d2711c13b1b25 0x11643114e25896a) (w 0xc0c0da83968c47 0x3b407b81de9c4f 0x38ae30089149c53 0x9cc1744e2d9226))) (q (q (w 0x1b7c38986bd068e 0x1bc2b54e2f8dba 0x33da718c193031e 0x1ec433f4cf788e6) (w 0x69a3d8c50f0cfa 0x167433c4e3381d2 0x1a845b54e358b42 0x6d44154b6b8b0a)) (q (w 0x150c4ee4e378fce 0x180447a49dd86da 0x38ee2fb8e3991e6 0x1cc271ec27b0039) (w 0xda452a4e3f8a8a 0x295668181a686d3 0x1cca681cb671045 0x38fa720c5490a8a))))) (q (q (q (q (w 0x18ac15b4e3f8a92 0x2ea61078ba89c87 0x391618382ff0d75 0x2882723c067031d) (w 0x1bcc1004a21829e 0x6e00d86b31c93 0x27ea725c28b088d 0x101c21b4e4d880e)) (q (w 0x39460a286ac9c9f 0x19f2729c5c70cf5 0x81c2e74e558a1e 0x1dce37487728b9f) (w 0x395e6af82611a51 0x33ea72cc60711e1 0x115c2c44e5b8e16 0x39746db8d649cbb))) (q (q (w 0x1eec62484551b6f 0x23bc0de81b911d6 0x32ce6598e5c9cbf 0x16242c2855f1aad) (w 0x398e2018b7c9cc3 0x39963dd8cb31001 0x18d43a3864708f1 0x179c0a48bcd0c62)) (q (w 0xd0c1a280db01c2 0x27e4388877b1bc2 0xa6c1ae83970e3a 0x1d1c29f847a88f3) (w 0x17a435c85250a4e 0xd1c06d80e10092 0x1b6c388875512ba 0x19445a8447b8292)))) (q (q (q (w 0x29147298d290cfe 0x1c741cb82fb1426 0x23d44788e5f08f6 0x211c46b86010c0e) (w 0x23041ae8691111e 0x23aa23dc8f30c56 0x6f40dc81af1cca 0x11ec474453f91de)) (q (w 0x1f7a23dc8230d12 0x23ca29fc1b50a7e 0x23dc42388d708f2 0x2304411853f111e) (w 0x19fc1138c6288f3 0x180430388f5148a 0x1a4447788f30d1e 0xc0c3ef8a1305f6))) (q (q (w 0x2304454847b08f2 0x4e40d44479911e 0x37841a2847b819e 0x2d4614d89f90e22) (w 0x274272fc02b19b1 0x2a413d8d5900b2 0x399e72c88f29ccb 0x178e34d85e30a49)) (q (w 0x39960d38e650349 0x2d4438e447988f2 0x11825a8c35d072e 0xe043764be797ce) (w 0xe0419786ec9cd3 0x39ae65783a3074a 0x2e0a736c20704f9 0x11545a14e6f8d82)))))))) (q (q (q (q (q (q (q (w 0x39ce56d8a9c9ce3 0x39d61d18e6b074a 0x39a273bc60111e5 0xcac33e4e6986fa) (w 0x33c5174e798ca6 0xcac60e4a2f83f6 0x29163038a449cf7 0xe7c47986210676)) (q (w 0x23d4376825d04c2 0x39fe02e843a9cfb 0x7cc69482470b62 0x9ec13e82071cfa) (w 0x23d4479860711e2 0x11e43488e771cea 0x39d607086ac88f3 0x2d2273ecad10685))) (q (q (w 0xf743944e818892 0x10c2548093002a 0x15ec2be8699082e 0x1e6c0bf817d033e) (w 0x1c4436b86bf13a6 0x4ec2a683450e2e 0x14ec383409386ce 0x1c445c144178292)) (q (w 0x181c10388f09707 0x23ea741c8f304fa 0x1612742c4790d06 0x39bc3b54e879692) (w 0x3a261038e669cdf 0x160a745c0390119 0x14f44f84e8d82e2 0x3a4634288e89d1f)))) (q (q (q (w 0x12843264e938292 0x16a410f801a8943 0x284c33689b11bc2 0xa6c42388ed11f2) (w 0xd5c1ac888f11ee 0x3a4c5c1401b9182 0x1804522464d91f6 0x3962522c67b11e6)) (q (w 0x2e0e34f88f31abe 0x291472cce7711ea 0x29161cb82fb1426 0x23ec454864d0e3a) (w 0xb72326c8c108f2 0x33ec37682fb018a 0x38ec13e81fb1d12 0x6a744c8a90d56))) (q (q (w 0x2584744863f1cb2 0x9ac38e872113f2 0x223c47b847911f6 0xd2200dc3551152) (w 0x23a4389814916c2 0xa6c74486850e0a 0x11443134b619152 0x181c1df88f10b92)) (q (w 0x17d437688f30cba 0x38ec71c88ef1d06 0x15f232ec47911f6 0x7944e987310a72) (w 0x25b4145879309d6 0x23ac3dd849b0cda 0x116456285bf0736 0x23e4509843d08aa))))) (q (q (q (q (w 0x23d45c186250c42 0x1a1447988e90c02 0x6c5b0863f0cba 0x211c47788ed11ae) (w 0x223c47b847911f6 0x19341ab835906aa 0x3a1441188a91182 0x11e452288fa8037)) (q (w 0xa6c1a287110e3a 0xd6c09d888f11ee 0x6c45488c11002 0x208a00dce851046) (w 0x29c0c9464d8c9a 0x200434182b9015e 0x6c326835506b6 0x230423c88fb1152))) (q (q (w 0xa6c74288f68037 0x3a42053c88f1152 0x378438486bf12ba 0x38541818e8511ee) (w 0x223c454801b0fbe 0x208c460847911f6 0x127420687288037 0x36c070804b0c9b)) (q (w 0x2ebc291857b0afa 0x1afc3ad89d312ba 0x23ac0a483450e2e 0x306c2b288e907ae) (w 0x23bc47688d70ab6 0x197629a8823108e 0x1ab2522c13b154d 0x2d5406d80e10086)))) (q (q (q (w 0x1afc0bf82550d66 0xbf41a287170dae 0x235c1cc83970602 0x2304447884711da) (w 0x2004522813b0a6a 0x10e411888f0cba 0x36c07080490c99 0x2ebc291857b0afa)) (q (w 0x1d544e9819f0692 0x1c7439186db0e22 0x27845d742558292 0x1ab4024804b0692) (w 0x5240cf80db01c2 0x15ec23884f08c9b 0x1b6c51b87610a46 0x289447b864d0dba))) (q (q (w 0x144435981e50e5e 0xbec50983050602 0x223c42388ed11ae 0x23040a483d7022a) (w 0x23d42328e8a89e3 0x1acc145828d0f76 0x211c47688d70c9a 0xa2439f8e4a8a23)) (q (w 0x1cc439986eb03ca 0x15ec2be849d081a 0x28dc3b08baf0a46 0xe6c28886dd0db6) (w 0x23ac0a4825509e2 0x306c2b288e907ae 0xd6c1ab88010ab6 0x23b446b804306b2)))))) (q (q (q (q (q (w 0x2304447884711de 0xeba021c5351046 0xb8c2bd8359093a 0x30cc1cd840d0a46) (w 0x28dc35e87611c4e 0x1b7c36d82550e0e 0x5244ae8b370dba 0x159447483d711d6)) (q (w 0x23b446b855b1836 0xc0c29a884711de 0x4ec3cb8e2284ab 0x385412a880106b6) (w 0x29c00d80430fbe 0x11e447d888f1152 0x208c29f88231182 0x14142c2401b9182))) (q (q (w 0x10f45a64043988a 0x6e732801a814f 0x355a12ac4b70331 0xb8e2c285870a0e) (w 0x2b721d7ce7d19f5 0x10da1ebc71d0e22 0x1bb2278c95319f2 0x2ae467d45119a62)) (q (w 0x1442326c1fb0b7e 0x2c641d283a30706 0x6e00d847911f6 0x23ca23cc71315b9) (w 0x197643985118c12 0x10ac1df401b8036 0x22a215c62514f2 0x504728442d885a)))) (q (q (q (w 0x1cbe06d8e748dd7 0x1cfe72e8bd31611 0x5c43cbcb090b11 0x2c22439c55f0ac6) (w 0x223e2c385890ac6 0x18d2477c6ef03b5 0x1e1c0ed86310942 0x76e35986bb0dde)) (q (w 0x161a250cb3b15c1 0x385441146ef88ce 0x10ae259842a8f0f 0x1f7a509c4db0b05) (w 0x28d44784a45977a 0x197400d88f30c0e 0x178e2f18346954f 0x189431385f918b9))) (q (q (w 0x17e422f864e8bf3 0xd0c04f82bc8c9f 0x3ac4e842bd868e 0x2b861198ba49573) (w 0xada5b0c5550b0d 0x11844474b838406 0x48c0434ba58abe 0x33e6036819898bb)) (q (w 0x106c022825b00c9 0xd1c34d80d101a6 0x1b043ce8b5502fe 0x1dac3b186e30db2) (w 0x24ca032c13b06ce 0x34a4069c93514de 0x106e182839684b7 0x2ad249ac3050ff1))))) (q (q (q (q (w 0x1c041514e3988e6 0x253c29d890a8e03 0xe5c349866e9c77 0x8fc6944e4b8f16) (w 0x1cd430387689ca3 0x399603e801c9cb3 0x203273ac5cb1935 0x53273ec80b0c02)) (q (w 0x25020a6c6b10da6 0x181c4a046b18c12 0x3a0e30489428da7 0x3a161d383ab0995) (w 0x9bc744c27d0039 0x27c380426f83f6 0x1804483409f83b2 0x3a2e145839a8e03))) (q (q (w 0x72748c60b0039 0x2db45cd4e938c12 0x3943614b6d81ca 0x14ec34c46c38e3a) (w 0x3a561328d5e8d33 0x244a74bc601119d 0x13842bd4e998c02 0x3a76300882e9d37)) (q (w 0x2332598c13d1661 0x14ec3a64e9f8c12 0x2af437887d69d43 0x2af457587da8de3) (w 0x385406c87d095d7 0x2c6f44ea38982 0x293c29e8b2e9bd3 0x3a9e2fb86249d4b)))) (q (q (q (w 0x9bc1cd4ea988b2 0x2cc629e8b309d57 0x1eca68ec9291a39 0xbca756c7cb060a) (w 0x14ec3de4eaf83ba 0xdb44a44eb18f9a 0x4f44834eb3901a 0x151c3994eb5901a)) (q (w 0x9cc1a445478a96 0xc1461c454b85d6 0x82415b4c3989c2 0x1c4413a8346856f) (w 0x30b275bc3990e3a 0x9d60a4827104ea 0x19aa75bc2711d6d 0x19fa75cc5990b2a))) (q (q (w 0x3944484ebb8b8e 0x27f47104ebd91d2 0x2e565ca875093fb 0xe6a75fc06f010d) (w 0x3b060de89fd93fa 0x3862761c0cf0e0d 0x222270cc007001a 0x31c0c84ec58292)) (q (w 0x7847574ec78aae 0x1cac3a084469d5f 0x15ec24f83d90a72 0x3ae474284c70992) (w 0x1b6c4b08a050ec2 0x13844ae89690dbe 0x16fc61f44478292 0x1d0603380868e57))))))) (q (q (q (q (q (q (w 0x30fe0e481d10f55 0x19f2764c0eb0e35 0x19c2765c32d0ca6 0x3492766c30509c2) (w 0x20421bcc37906ee 0x31c09b4935926a 0x1c00687529d9f 0x3439d4ed18016)) (q (w 0x18d2769c00b000e 0x34a276ac29b08e6 0x241276bc62104ca 0x189276cc9430a76) (w 0x194c7294edb88b2 0x3b7e30588ca9dbb 0x19ea386c70d062d 0x11bc3944ee18ca6))) (q (q (w 0x3b960d887fc9dc7 0x1ff254fc239153d 0x17d45e44ee78a7a 0x3ba613286209793) (w 0x3bae0a383ff0a4d 0x1fea776c15b1089 0x2f5c4a04eef8362 0x1f12778c943127a)) (q (w 0x6ec3d54ef380fa 0x2a2c4854ef58362 0x22ec4a0894f1022 0x31861bf8c609def) (w 0x331e77a8cc70f59 0x201277cc1b116a9 0x112c3124efb835a 0x1c4c35e854a9dfb)))) (q (q (q (w 0x3a922a5c6dd0dbe 0x6ec20b4ea58362 0x1fac0e788ce9dff 0x6f40db87da9e03) (w 0x6f40e787d09e07 0x2c003884c9e0b 0x6c43e7484d801a 0x70c3f94f07836e)) (q (w 0x3b4a783cf070fa2 0x52445d4ed3924e 0x24044264f099216 0x24060058e1a909b) (w 0x1eaa70dc7c11c31 0x383670687cf039a 0x3c2e4a4854d1019 0x3c363f884e311f5))) (q (q (w 0x3c3e0dd81cd0fa1 0x3c3c3d681b70f51 0x3c4627187e69e1f 0x1f12779c6091de5) (w 0x2e446f34f1388b2 0x3c5e304880b1e2b 0x3c661d283190a9a 0xf044408f130871)) (q (w 0x1d2413586090992 0x35c03e857b0ec2 0xe8a789cd6f1e32 0x3c4c78381b71b0e) (w 0x2132789ce83022a 0x3c4a78cc38106fa 0x1aa44404f1389c6 0x1aa613583231e26))))) (q (q (q (q (w 0x250445a807d088d 0x281c4ae4447920a 0x18242234f1b90f2 0x1a1406b81b70c1a) (w 0x9ac3548f131102 0x111a354c68b088f 0x31ec49b4f138d1a 0x240c49d885311ba)) (q (w 0x24fc76c874c98f7 0x1aa47898609120a 0x1a1c06b84e3036e 0x9ac4404447888e) (w 0x111e6be84468d53 0x2d8a789c3fd166d 0x370c29d814909de 0x6dc42688690d8e))) (q (q (w 0x13a427687429e3b 0x2a7c291857b0146 0x10343898a370ec2 0x2cdc20b86dd0db6) (w 0x52429d81b712ba 0x1ed454f87c48147 0x1dac360807d0f7a 0x1ef478987b489d3)) (q (w 0x15cc542807d0876 0x116451e44ed836e 0x2a7e5c484d68e87 0x23b445480a311e5) (w 0x65a051c8e911f6 0xe0403589690272 0x13b425b84b3087a 0x33cc3a1851b0872)))) (q (q (q (w 0x166c5e384db1a8a 0x33d42dd863703c6 0x6dc08a8573079a 0xe9417783230632) (w 0x33c05180ff020e 0x28e223862b0d12 0x120478e81f51589 0x1ac0cb44ed88d6)) (q (w 0x28e0518dee8a37 0x15ec0328b911001 0x1bb46bd853b00fa 0x23ec42388d71152) (w 0x6dc08a857311d2 0x13b6276843880cb 0x13b23a1cb5b079a 0x13b658b8b07079e))) (q (q (w 0x189c21e84e90afd 0xa4c31d84d509b6 0x1d0c6808c9b09da 0x19405181b704d6) (w 0x1a241d283190646 0x18dc4c14065888e 0x2d6c1e68cfd0d8a 0x19435440a38b46)) (q (w 0x1ef40a487b480cb 0x192274c19f00fa 0x2e3a032c68b1afa 0x18044a044ed8702) (w 0x18ee0ae85328c6f 0x10e426b84ab1589 0x168c5ad83cd19fa 0x211e2d886268e87)))))) (q (q (q (q (q (w 0x2a7a476c26b12a9 0x27ba54fc3cd19fa 0x35dc5e38c471c9a 0x33f464b8b891306) (w 0x2e3e61e85a3079a 0x311e62c82111451 0xada54fc5a3153d 0xbbc1d242b783de)) (q (w 0x18244798cf50e86 0x37bc032844703f2 0x33ce2ce85b480cb 0xd2a032c0650d51) (w 0xc7c1cf81ef0412 0x2f1c2578c228413 0xf3426b4c23879a 0x39361c1839e9a8b))) (q (q (w 0x374e00580071ba5 0x39341d0837f0696 0xd2e539859d0412 0xd2c1778cf50a21) (w 0x14421a5c68303f2 0x1946f7834b0e86 0x1961358881088e 0x34a21a5cd391155)) (q (w 0x35ba223c1ed0b96 0x32bc70c406580ca 0x14460dd8ef50f82 0x1fa22e5c4ed0739) (w 0x271c4054d398c12 0x22d449f89410f8a 0x2cd24e3c6091d06 0x12c452f4b3581d6)))) (q (q (q (w 0x3e46e684d50262 0x373601b808494bf 0x1941d283211a71 0x2d544ae880280cb) (w 0x39364038ed09c33 0x271a768c4071d5d 0x138c47a49c79af6 0x36044794ef58fd6)) (q (w 0x1f6427188a89e27 0x3c7e02d86ae9e3b 0x3c5a774cee90745 0x19c477b4f1782ee) (w 0x1dac3b286c112c2 0x16fc312843d0af2 0x2a745428ee904ca 0xbec2b98d7b1e2e))) (q (q (w 0xc643448a2b0746 0xe9418f83230642 0x3ec0d34ef780ca 0x22c1fa803e9e2f) (w 0x3bdc354403f810a 0x271e2b989c69def 0x22c41e08bef0b79 0x35ec5b486ed109a)) (q (w 0x21a46e18d1d05f6 0x33a462348b18b36 0x36b45c888b1020a 0xc7c19183210632) (w 0xc8c77b89c69163 0x22c44e3c3a50642 0x3bdc51583a50ae6 0x247c4804c4780ca))))) (q (q (q (q (w 0x1946d68b910c16 0xe94623831f0632 0x24060328a2b138e 0x271e54e8263007d) (w 0xc7c19085731162 0xe8c6018ef7074a 0x37fa458c90100ca 0x271c6018dad1702)) (q (w 0xc7c19083a31162 0x1944808c03074a 0xc86133842e80cb 0x3a8a217c0f11bc5) (w 0xedc62448b185be 0x271e6d38a6c9203 0x29922cbc5970ee5 0x6c404947739b4e))) (q (q (w 0x7660ec8b1a8127 0x193a2fcc1f50bf1 0x3ae431c464f83ea 0xede1db8d888c73) (w 0x2cc2215cda70855 0x7241624a658362 0x303c1048e06858b 0x37bc03283a50d16)) (q (w 0x23d46ea8b0c80cb 0xe8a104c7eb128e 0x9846f44a6d86e6 0x2cc609f8c789637) (w 0xc7c18c8a111be9 0xd12032c065074a 0x178218cc75d0d82 0x2a022f0ca370efa)))) (q (q (q (w 0x35c5aa4c4780ca 0x31e630189149893 0x162428bcbc30a2d 0x378e30289449b13) (w 0x273422a8a790a2d 0x37d625585328a2f 0x9562af82550b09 0x20943de81b30fc1)) (q (w 0x381e0d987aa9bff 0x20325accb590fa1 0x3472751c82f0356 0x162277bc37106de) (w 0x6ac7034f219692 0x141c6224e0796b2 0x3622791c5850a0f 0x145c5404d899622))) (q (q (w 0x145e52686a900ca 0x145c191c3230749 0x29366c485888a2f 0x362647984e70fd1) (w 0x273422a842b0b0d 0x3c9e31b89469e4b 0x3ca648a86031221 0x22a645484e11159)) (q (w 0x203214fc001053d 0x31263f5882f1892 0x24ea795ca350039 0x20b2796c9430c0e) (w 0x181c49b4f2f9ab6 0x1c9c4e34f31927e 0x1efc77d88268e4f 0x36ac1d14efb998e)))))))))) (q (q (q (q (q (w 0x312445b4dab9632 0x138447d4c4991ea 0x28d406948fb9236 0x145c79ac01d1e67) (w 0x34a46c687269e6f 0x37ee6fd88b48e4f 0x3ce640486071015 0x3cee48186071209)) (q (w 0x1c9e3938ccf1855 0x3cac79b8517003a 0x3a8c3f54ccf8a2e 0x3cde0d588049d47) (w 0xe7a5c1c1ef1705 0x14ec1e14f3d8702 0x2a7c1178b8e8787 0x7e454fcc9719ea))) (q (q (w 0x3cfe09d8344971f 0x6ac4074f4186ce 0xbbc0514f438fda 0x333a051c3cd0b76) (w 0x28f25c7c0d3171e 0xe9418f80a31aee 0x28e5c780d3199e 0x28f25c7c60b1c39)) (q (w 0x1945418d7788aa 0x740518ccf1be2 0x35dc623801c80cb 0x154448083be988f) (w 0xc7c5c145518a9e 0x28c3938064863f 0x1eb2032c065146a 0x381c5ac87f3037e)))) (q (q (q (w 0x370c2708e0a8147 0x138448a47278dda 0x22ea5acc94711ea 0x14f44854ccf9152) (w 0x3d160fd827c9c0f 0x3d1e7088df31049 0x37c46978da71b35 0x37426cdc06501a6)) (q (w 0x1a0c34381f9063e 0x1960328d9b1102 0x19400e8c470a2d 0x1966cd8a351b36) (w 0x31ca18fc2ad1b3d 0x6ec2b745178782 0x311e1588d9e8adf 0xfa513c0ff144d))) (q (q (w 0x207a6cdc27b04be 0x1eda7a4cf031e0a 0x180c4674f4b839a 0x73c3ec4f4d9196) (w 0x3fc58b4f4f914a 0x17421b4b17855a 0x3d4e07c8a289ea3 0x1a6629d8b730d31)) (q (w 0x2dce17c80b318b1 0x3bb27aac53d0e99 0x207c0d887fd02ae 0x3e455c4d2b9a56) (w 0x3b260788ec89573 0x1d4e0b081530ea5 0x4b2776cf4b0fb5 0x70c3ed4f4b817a))))) (q (q (q (q (w 0x5440d387fd01e2 0x3b96772881e9eaf 0x136c27084d5154d 0x2a455c87d29eb3) (w 0x54407887ce9573 0x2a476487d29eb7 0x3d4e7a987d29d93 0x149c1e087550f31)) (q (w 0x1abc1fe879996ee 0x1c944b086169ebb 0x258a30bc76b0eca 0x185c2bf86190c2a) (w 0x7ac08a833c8c2f 0x258e7a98eaf03ce 0x1fca773cee71185 0x3b9677281c9037a))) (q (q (w 0x3d7e46581bd1055 0x5440e481cf0f9d 0x1c6a7abcbbd1eae 0x34ac0ab8f61837a) (w 0x3d844224f639dca 0x5402585c09ec3 0x25844ae85250ce2 0xd641ab86e30eaa)) (q (w 0x2e143b587610eca 0x170618981490af6 0xefc3aa840516f5 0x11ac24083c50a46) (w 0xcf25bdc4d509ae 0x2d410182d50252 0x123c6238bd905f2 0x38927b2c0ff0562)))) (q (q (q (w 0x2332712c63d0d06 0x221a7b3c8cb0c0e 0x1d843a487551882 0x3cb27b4c4730af6) (w 0x13847b4853b0d0e 0x37c27b5cf311cce 0x2c5c4b14f6d94c6 0x13843438c7a9edf)) (q (w 0x3dbc305860911e2 0x31ee7b68065003a 0x221c31785ab1265 0x1d8c3a4877b0bc2) (w 0x1904239857b0ec2 0x399c7968f310a76 0x16ac2708e668b57 0x3cc429d8d3a8b57))) (q (q (w 0x120c3b945e19e5a 0x178426d84d509ae 0x1a1c18f82fb01fe 0x3fc63a82031a02) (w 0x19463d8f6b12c6 0x3cec3458f6d01a6 0x20b46de87e88ee7 0x20ac6de87e698eb)) (w 0x10f45a68c750c0e 0x1d843c5895d0afe 0x21e43a887490dc6 0xc7589c2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,117660227911766),(14,1425454),(18,109412682498185),(26,7969898747490334834823),(29,954875282531164297),(31,756688310013886598),(33,1121528813669064924),(39,703177750375228977241928114187),(48,8412710711340798935190),(50,16644579511),(58,66498447197157976588845200),(64,19948973277228446670471174),(73,2535548817783202240660741470543901),(76,58654213782778251633642296189116481565),(77,156547503123621811077211596800598703620128),(78,14564114486),(79,282270278373146871828672757766),(81,711654513233231905),(82,990895282651816076),(83,113647918919402609286062105),(92,212523165492200682788326650029407069528578917757329434),(105,1966310),(134,963870386419859607),(136,1121529362753708233),(139,6715331001493094449206),(166,1825580289944514897476308764278790),(175,707150362641645626),(183,981886983952629915),(184,125359426797777),(188,309521584070535900715876286496),(236,2028404386284037923462673126735878),(237,4125806661722910743014263376384913609589063714),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(252,1982691),(256,10847144907794660253702),(260,7626810007715158032282968411471928),(265,819750800968704134),(266,599232499111764944048062873734),(267,1035927981128999046),(268,1035927981531652230),(275,16175030477),(286,10994736874783114616842),(290,102266259734699),(291,102266125508746),(298,1013427026764472460),(301,138554036240556),(311,401447),(314,37782289463144991374442527),(324,123616834470152191827386402),(328,2271877479334687806636249575604240),(335,1338782651207984607975840436797446),(336,1139510765578272796),(337,11289920815357093109778),(345,851282596369686674),(346,1089973376620331187),(347,8929264565456276480169),(348,1089973376620322962),(350,52174511276858908223245567086349860904),(351,36574286124867380446691360),(354,4612122915974116999197),(355,14020088496554242416693),(358,76171477306276165937881288),(360,1121530463137489065),(364,1974473),(369,1026944424863801489),(396,1562782060006227994),(399,968376736571383955),(400,130302598029450),(401,16711688375),(421,8265123232005697019962),(436,123617277192009961460531234),(444,6973711525362110013470),(471,6369444191265729078415270944890930),(472,14794739153262386675778),(475,132506252288153),(481,37783396492999085485940824),(491,11843327642267988451354),(499,127243279833567804797796360),(500,132506990485703),(504,9335174030106943537182),(509,65289669010057027776749704),(512,1486246156249423882),(523,309514329630138465305336471574),(525,11806461178467179749408),(526,119860392149130),(533,132505983983824),(534,121509995192465),(535,824246153117777944),(538,130306088214726),(547,138554640228521),(560,1085492869623087313),(564,72544072581561033482879120),(572,15385102504420222361626),(573,10670530583),(574,12470512453668838203410),(592,1085497268072161446),(593,14757908718808822603794),(628,708167595791243854139286085654),(630,8412584596254762442891),(632,1080987070703943824),(643,8892357587952868204697),(648,477896845173195353846318374943),(651,7342241038334381252633),(652,1044962122311000233),(653,66497856833785376934101131),(671,963817603619627039),(675,123314123386407213708361757),(677,86742604520875811462660118),(680,8892371100401353335003),(681,8154325639884241059904),(684,1026942225773822109),(694,1135030266232520860),(695,12987016787981636984849),(710,1621353595046060072),(711,1884387),(712,136355079839911),(715,277331515939561726010775109666),(717,124806650757288),(725,623994928298384454367843147808),(726,16174858385),(736,741804924664903434641039105032363283916028151027669868562),(738,13282160193960348811304),(741,8412584593505983373451),(743,1121523315976298665),(746,75264635363109006095352008),(747,1117020816129196200),(748,1117024664621220008),(749,15503802503),(752,5111766452616934247693971297337376),(753,63145348290970494991996903881989120026),(761,13429734148749316948012),(764,1121528812595183789),(765,138554573168812),(766,131957301805227),(767,138554371711148),(775,125359426863316),(779,36574175444400737622622240),(785,132506990739601),(793,1544798451580682290),(795,16643981425),(796,62476231120297846563851675032787419202),(797,8117553796212875042955),(801,13872496542212319518776),(805,819754099772031030),(806,576930535424586147048366473271),(807,1121528812594897041),(814,14362722390),(815,1135043461982863540),(816,1117027414004367540),(817,1135041812513890484),(818,1135043461982617780),(844,37783211944481459865616416),(846,8458074324795364698291946002014234),(852,1966127),(854,14351864145614343323654),(855,126458200146054),(856,16643981359),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,3514655),(864,3547451),(865,11843201539279130345503),(866,14430052502),(867,837768498281513018),(871,3514649),(872,3547417),(873,16643981415),(874,3416349),(875,3514653),(876,3547421),(877,3383583),(880,9150593972441799458873),(881,3547423),(883,9335174029561080512725),(884,14647165183078376472610),(885,117570471193471488694116358),(886,963869287847886934),(887,132506252443793),(888,1116992773347090489),(889,3186983),(891,2150183021712667094620374800023562),(892,3350827),(893,309519768837001462063827255318),(894,3186995),(895,12987052816778589241376),(896,131956025942106),(897,13959880839),(899,29319845686869884500394006),(901,3547447),(902,2434136759790973803798492227059736),(904,3383611),(905,3416379),(908,14020088512500852293692),(909,711649014735487006),(914,3547457),(915,74961665921321318558793817),(916,2028448957264014187361744988487686),(917,132506989699153),(918,3318091),(919,117570471175457090184601610),(920,14942313105852063088706),(921,15052993570294320398402),(922,1035908187906162790),(923,1103507267192979656),(924,1089951383434608754),(925,1080944184179867760),(926,2711851),(927,1121521666641600657),(928,936835043887767688),(929,132506655056022),(930,94018647244934),(932,3383639),(934,284755528881373903497283764246),(935,3514711),(937,6899798441129537486876),(938,3383643),(939,2842911),(941,3514715),(943,1116972981198831736),(947,1589839395187032124),(948,80273610948714),(950,7896143322233626288267),(951,127008761110663),(953,5030607100017042615578636518694944),(956,26296350451642499535708185),(957,3383667),(958,3416435),(959,3449203),(962,1121528813870399703),(963,7896026205551489368087),(964,3579060201952221806617),(967,93696068076206599713513494),(968,15101173958),(971,1121521666642018508),(972,240187873930778821369560039450),(974,3416445),(975,76171477306276165669421137),(979,1135039609665061033),(983,106398090135931332912742422),(984,136904298659993),(1001,684627416971264024),(1018,837771247530205330),(1019,27808651550416138681237526),(1035,1139547610225058000),(1036,11678236702),(1051,1121523315305160857),(1052,114856845238982770749571132),(1054,819735405792378934),(1056,837749804301860922),(1058,864771402066083904),(1059,1085494517749571751),(1060,14315123807345938333762),(1062,981883686357368922),(1063,1008886590141939808),(1064,7822338331537795268742),(1066,136904701657289),(1068,11806208973589243494429),(1070,13959946379),(1072,4464634531228745654297),(1074,72846340947973834312122568),(1076,1135006073687965820),(1077,119861331779735),(1078,1067478470241165512),(1080,1562782060006162458),(1081,1121521666642124957),(1082,1121521666642092241),(1083,9187582063123053093072),(1084,12618090910408166268950),(1085,227808473501008997628787286042),(1086,127558852329607),(1087,76171514204262965718819000),(1088,1966254),(1090,37783211944479808718897181),(1091,12618090910408166268998),(1095,1121521666642018461),(1108,8265105217604838694970),(1112,711652309847171095),(1142,16108011567),(1143,213862125977699),(1149,9298167937122211668057),(1152,132506655137993),(1176,76171477310752275358351477),(1178,9150404801458388541468),(1192,125359158403281),(1193,1654985),(1194,16108011694),(1195,2629919),(1196,1445673074652561430),(1197,9150621011629736509529),(1198,10551947470165694996502),(1199,13758972049),(1200,3449209),(1201,74961333780850447507079302),(1202,8264979067335235330075),(1203,1026940026482163865),(1204,29319698112917294823981078),(1205,127558852468871),(1206,36574286124865180886564896),(1207,12654903332112488210463),(1208,8486484160886587252763),(1209,2892063),(1210,3088695),(1211,2892091),(1212,1589803657770385434),(1213,102816082608267),(1214,9187564044322335940742),(1215,614471),(1216,100615380738099),(1217,74962256293719262832951494),(1218,127008895590550),(1219,125358889926854),(1220,13758980294),(1221,125358554357905),(1222,1026937276897755275),(1223,11208482951),(1224,968382784086392978),(1225,86441553801713007995387935),(1226,708131022280062442320593084447),(1227,8855139778499468304443),(1228,1704007),(1229,12987548277609457188896),(1230,10671546515),(1231,1302675),(1232,10671562887),(1233,14698463371),(1234,1008911880251637793),(1235,896295497529737232),(1236,981894127019573334),(1237,15101116561),(1238,282280554095039643588122443794),(1239,118209782210714),(1240,11437526296992653131814),(1241,1302555),(1242,1135043461982617785),(1243,127008090284179),(1244,16175136973),(1245,118211527385238),(1246,1085492868750647495),(1247,1292599620488855608),(1248,2629947),(1249,1445688469694595114),(1250,309514328670813196232205615135),(1251,1117025214578606248),(1252,123709018415257),(1253,309521584070576447957808676896),(1254,16175079640),(1255,14429708441),(1256,963850593868234838),(1257,3514721),(1258,2892097),(1259,29319845686888028321480733),(1260,132506252411081),(1261,309517654212968340240143351840),(1262,37783211917454912755327005),(1263,29319845736440270149992480),(1264,2842939),(1265,2580767),(1266,1134987379708313724),(1267,6862904954082770862138),(1268,1026944424931451089),(1269,1139536065151606993),(1270,139103523578072),(1271,127008023118026),(1272,12765561280206010277917),(1273,139103523578009),(1274,1139536065151606984),(1275,29319845722916825407553568),(1276,3383607),(1277,116009685147786),(1278,215421213946507966182341214239),(1279,19647073926779507122053142),(1280,2810167),(1281,1292563883072208918),(1282,3449175),(1283,2810143),(1284,26599578080272879938953242),(1285,3088727),(1286,2547999),(1287,11745468555),(1288,16980123821),(1289,123709823778905),(1290,1040432131183337622),(1291,9150593984536427307062),(1292,2892119),(1293,12550660235),(1294,1013409981985161270),(1295,118211795427475),(1296,87421711753363),(1297,102815008759955),(1298,1139547611231617208),(1299,986407080079843475),(1300,824241204979908742),(1301,14429905055),(1302,18136064262251954405949466),(1303,50478224155869445255217178),(1304,120407194779795),(1305,74959267578856266007511130),(1306,15503646895),(1307,3416411),(1308,2842967),(1309,1544785255830536218),(1310,15503909072),(1311,96718677547955175890878481),(1312,12765664863547799822362),(1313,1139547611231748312),(1314,963870936242241560),(1315,139104395854029),(1316,1085494517078286505),(1317,1843405),(1318,1117016417009008792),(1319,86441553801710807428620317),(1320,16107421726),(1321,127005875364010),(1322,100615985381462),(1323,1134992872366907451),(1324,8486340029205837258813),(1325,8929061886975671803965),(1326,95667310641286),(1327,7969961814929762910361),(1328,8265123215508995563547),(1329,12550791307),(1330,3579078226246335963158),(1331,9334975834338937225364),(1332,972895731307430035),(1333,869296994879168658),(1334,12953542813),(1335,1966183),(1336,12282355881),(1337,139104396050625),(1338,842274297670213779),(1339,13624533131),(1340,16175014089),(1341,1080987070435475600),(1342,1425521),(1343,118761685434503),(1344,15033172015),(1345,15033811040),(1346,1135030266030686301),(1347,1080987070167130256),(1348,15503851655),(1349,94905289007702009469853725),(1350,1116994424628682904),(1351,11806208971939372072977),(1352,3039547),(1353,14430109831),(1354,1715907196183052320),(1355,37783211921949166198521888),(1356,3039543),(1357,87421711728787),(1358,9298010295746184970396),(1359,9150675063626660593879),(1360,138554371571884),(1361,1026942225639629000),(1362,12550791341),(1363,14362820694),(1364,69823878608786598065922194),(1365,2028404384168011861222355525255174),(1366,1693481561117065272),(1367,13872496542762679066649),(1368,3088755),(1369,1116998267818156087),(1370,13651153631026661179442),(1371,8265127720761850642528),(1372,55314075418151553732362264),(1373,4464580488031405129753),(1374,1116976274834137143),(1375,19647258443765338347929626),(1376,9298028310144627318940),(1377,309514329630174497402702397472),(1378,132506453704913),(1379,118208171581587),(1380,100615985512595),(1381,3121467),(1382,11806461178466844147744),(1383,1589837195895308344),(1384,11744403495),(1385,7084261359569871495198),(1386,11476918411),(1387,1117027414004408500),(1388,19647258430258388293386262),(1389,12685009069),(1390,11585073225236054728730),(1391,1103514963975757970),(1392,1040455771153162409),(1393,981899631020613770),(1394,132506252443864),(1395,1396207697464320022),(1396,111832427540413526741770338),(1397,1116998270905163831),(1398,15503851721),(1399,8412728725739308417174),(1400,123709488177302),(1401,15503909066),(1402,1026944424931451080),(1403,7084252354570109820987),(1404,11745353867),(1405,1026942225639637192),(1406,8412710711340798976150),(1407,132505581207753),(1408,11745321099),(1409,1103507267595632840),(1410,1026944424662982860),(1411,118211594076295),(1412,1121521666642092236),(1413,9298280542513911234761),(1414,13872496542762007986201),(1415,13959913611),(1416,14564327625),(1417,14020088505352482938909),(1418,132506252296390),(1419,69521167570066619963170950),(1420,1581237),(1421,1067478468093370536),(1422,9298280542513307254996),(1423,14698143883),(1424,15101264077),(1425,1117016417008984216),(1426,10671579283),(1427,15101296841),(1428,13288824971),(1429,136905573990569),(1430,127008022683795),(1431,1292586425544015904),(1432,29319808829438023770046493),(1433,10551929440923711389721),(1434,828762948898070675),(1435,27808651491856696322809878),(1436,123709823754385),(1437,127007620407462),(1438,1292566082363932698),(1439,4612172457219889520669),(1440,11806479192865420607517),(1441,136905372786896),(1442,1544788004408262688),(1443,29319698144468883111936022),(1444,1026944424662892697),(1445,16174940265),(1446,113647919311233919278915609),(1447,32039338462675541940060166),(1448,393702715667657787947958591520),(1449,9187577545775973195927),(1450,10551803340134145040406),(1451,9187573055923462799573),(1452,9150666047630171045977),(1453,127008023134358),(1454,12765709902292852490266),(1455,1704011),(1456,123709756670109),(1457,29319845736440270149648410),(1458,29319661219450040407744537),(1459,12550660253),(1460,14698143901),(1461,1103505618395398300),(1462,26296202859679909463449626),(1463,16926990841650492131721238),(1464,139101174431901),(1465,8929174493463661822102),(1466,1121502422637977753),(1467,27506309415048039130251290),(1468,833250053837693068),(1469,330792348026564890534278269316542396366874),(1470,16175079626),(1471,9187577559523492823249),(1472,10671595659),(1473,8929061902373466005673),(1474,4464548965583463874585),(1475,16175079622),(1476,74962256293719262833090758),(1477,65289927304997658451706002),(1478,1121530462130856089),(1479,1035926881885814831),(1480,12953428125),(1481,1581113),(1482,1544764912113598486),(1483,1121520017039089872),(1484,1562802403186180128),(1485,10551929453568162258970),(1486,2515308503280075497729613917339700),(1487,10588976081698453446681),(1488,1589819052812550166),(1489,1121523315976634537),(1490,9187564041576979865757),(1491,1121523315976364201),(1492,127008761045127),(1493,1121530463808970968),(1494,663627),(1495,12765561280205473407007),(1496,29319845722928921377816598),(1497,36574286156395326617550880),(1498,111611101757579),(1499,1121530461929537689),(1500,11437373169657520209951),(1501,73752592536779443454320793),(1502,12282224793),(1503,1697892797673570336),(1504,12953518141),(1505,15101239504),(1506,1585381974309797920),(1507,127008090284242),(1508,9335174030110903369933),(1509,16175079644),(1510,123615100291544634567647238),(1511,14832763085),(1512,15101296785),(1513,123708816728209),(1514,14429708423),(1515,139104932995265),(1516,1094493471136735379),(1517,127000640020519),(1518,981886983818403975),(1519,16174940269),(1520,1094475876803010707),(1521,12952510521),(1522,1085495067505434827),(1523,75264598474125008059506897),(1524,37783396492986989851140125),(1525,11806479223652350337056),(1526,1292583676697788442),(1527,101717107859615),(1528,1035945575999668358),(1529,1035945575999668363),(1530,8486484176286864998600),(1531,1292568831210225696),(1532,284744042757759830836367278102),(1533,12987070831177165439005),(1534,1302551),(1535,2271889873848535090615370251567138),(1536,13651113095330674655303),(1537,12282224775),(1538,7626953570371634206016490371997718),(1539,4381495706021261461097490666356870),(1540,10551929440373620023313),(1541,15101206702),(1542,15906504909),(1543,12953542829),(1544,118761685434451),(1545,114857140314784724117061689),(1546,136355079913647),(1547,127008760471591),(1548,931039717331005828323848421448),(1549,1139536064882999453),(1550,106115221594269),(1551,1878069771875745884),(1552,16980123805),(1553,9039994594235728462039),(1554,1121528813870309581),(1555,1085494518957547718),(1556,114859759342597481028821024),(1557,1117025214578606253),(1558,37781330205425513064038426),(1559,1026944424931295389),(1560,16175169737),(1561,11806208973589042167833),(1562,15436529718),(1563,12953395353),(1564,299610809352780439751368302624),(1565,14905428604010761609222),(1566,9150666051479267508390),(1567,702640713217089569),(1568,1558296054712647751),(1569,828762948495466634),(1570,1085492869623152852),(1571,1094492919300546707),(1572,5801363422547628973613459480379424),(1573,1441253589946695712),(1574,5050916748228279694518374927663136),(1575,136902151209143),(1576,37782916796576829731733536),(1577,37782916796570231252451357),(1578,13651153631026661310546),(1579,75264524642109965081100456),(1580,8929061901822569136274),(1581,8929264565456209174663),(1582,8006823760835212615820),(1583,1121521666105204940),(1584,139101174407321),(1585,1121521666105114777),(1586,16711688345),(1587,623997044361412295409798979800),(1588,1121523865061171353),(1589,11806479192865622130720),(1590,1777865),(1591,11806479192865622065184),(1592,1139547610493149365),(1593,3579060207452397232153),(1594,22016433247106838906606411856830562157027897114646),(1595,1121529912375042229),(1596,131956428562528),(1598,128108608643247),(1599,114852565094406981989965883),(1600,470969905621178990970151087914569603039238),(1601,100067235995702),(1602,1581117),(1603,5050916748228279694518374927654944),(1604,132506655072457),(1605,86441553675610017862246425),(1606,1932097572362125344),(1607,95118293082248),(1608,1040456872812536020),(1609,12214255663),(1610,136904835448878),(1611,127558852821207),(1612,13872514559911175979096),(1613,16175136913),(1614,13624402059),(1615,136905372598473),(1616,16107618358),(1617,1121528813668958412),(1618,11585037204685372932122),(1619,13288857739),(1620,981904030141407378),(1621,120407194804371),(1622,12215238710),(1623,106115020071065),(1624,14020088509751536091179),(1625,1026944420635943057),(1626,990894734506696851),(1627,7121294492848293650486),(1628,1049465169229701254),(1629,127005338452137),(1630,7121294495598012334134),(1631,66498447057536491931697290),(1632,869296444452053046),(1633,1040456872476901575),(1634,11745443879),(1635,711654512695975969),(1636,5050894460773731803735194545209366),(1637,972895730300936330),(1638,571996609764109550677930729494),(1639,9150593984536695742522),(1640,284755528844466903999347687453),(1641,67707778714526292569571424),(1642,98416425255046),(1643,8486340043504388104326),(1644,14631354506),(1645,125358755201159),(1646,120410952949907),(1647,12282355847),(1648,8080619775119255486618),(1649,96217066455174),(1650,13960077451),(1651,8523413693779313803398),(1652,87421711728779),(1653,8043465016613079097377),(1654,8265109706362737213536),(1655,14429708435),(1656,118211795402887),(1657,127008962789574),(1658,127008761372838),(1659,111829918476942290041921591),(1660,8117414164280441471121),(1661,11437499272096421175334),(1662,15369691238),(1663,127558852731046),(1665,963873135131279390),(1666,963870386017198219),(1667,846818694760842776950768074774),(1668,1121528813870399654),(1669,1085493968396435590),(1670,1026944424931426461),(1671,1139547610225058009),(1672,121510666264714),(1673,1035947225669755014),(1674,136905372827849),(1675,12617969311018801094687),(1676,716156463526002742),(1677,15436914801),(1678,1089970077414260850),(1679,9150454358654328348824),(1680,1026919682832433320),(1681,128106460790951),(1682,810742502202261534),(1683,864790096045736000),(1684,138554640236716),(1685,58035339121917383789772833),(1686,995415378779332754),(1687,1139547061341700269),(1688,12416573609),(1689,1135026963334570077),(1690,8264857502583775559738),(1691,9150593986187641815192),(1692,10200932376),(1694,7932924197847889428614),(1695,37782510941183411468107802),(1696,9187519004480523149459),(1697,8412683687543608770707),(1698,127008090284182),(1699,106115422945461),(1700,102816082608283),(1701,6899893027718170820638),(1702,127005338452103),(1703,995390085313699978),(1704,1135030815786868892),(1705,16711688361),(1706,15503581319),(1707,1026944424327389329),(1708,11745288327),(1709,824250551633797150),(1710,7969898747490334834833),(1711,136905372827879),(1712,15436333086),(1713,136905372598441),(1714,15101149329),(1715,9335174032310597877969),(1716,9335174027362191507637),(1717,1139547610493419701),(1718,9335151509361906786461),(1719,10603585566),(1720,34760011924705551143452694),(1721,9150404799260976144438),(1722,118761685573767),(1723,132506655138007),(1724,1117015863091470423),(1725,1117015867252736089),(1726,12953510057),(1727,986380138286637190),(1728,1008889886528970839),(1729,8929233021562488823895),(1730,76473561182720885484126380),(1731,7121294485151041167390),(1732,963853891262038105),(1733,34760233285634986286137366),(1734,15637799081),(1735,14631379082),(1736,138555177181353),(1737,10551785325185745502233),(1738,1026944424864325847),(1739,1026944424528707788),(1740,7969822201690302128264),(1741,6457139640903056629894),(1742,130305752514731),(1743,968375087236792467),(1744,1026921332435443884),(1745,102266326843530),(1746,986380138286596230),(1747,1974501),(1748,1094498966211305555),(1749,1135013221453127836),(1750,100615985537171),(1751,1035947775425069190),(1752,1035945573516140678),(1753,62871484833978003927744538),(1754,7084252339176946802713),(1755,1026944424058880145),(1756,12953444525),(1757,120407731724422),(1759,114360820408465),(1760,824254949747777674),(1761,1116991675178483832),(1762,846824135148410040490903928854),(1763,8966135550450710519986),(1764,9298023757610624966720),(1765,8412584596256037658792),(1766,92919001391244),(1767,8412728729038313152669),(1768,74962256293718160435437736),(1769,1026919682631073959),(1770,9298249016208954138736),(1771,9150566931049000927325),(1772,9150404784419448447030),(1773,103367622207080622914215958),(1774,16175136993),(1775,126454441320478),(1776,11437499272096421175318),(1777,133057014022191),(1778,810742502202212376),(1779,98967590600810),(1780,1026919682631098536),(1781,80273610948655),(1782,828762948898177171),(1783,1884207),(1784,1884334),(1785,981870484633411611),(1786,8117553800061904306330),(1787,98967590600807),(1788,12482723887),(1789,15436562490),(1790,1139536065151566024),(1791,8043492068451037167649),(1792,1035927981598769286),(1793,963853886832238615),(1794,126454038126616),(1795,9150566911255912357917),(1796,564568365803622983227350941789),(1797,1008905284121591904),(1798,702645114417979425),(1799,102266326843527),(1800,711654509138894875),(1801,6862891406993494630427),(1802,963870386016215063),(1803,1008885483583037465),(1804,86446239585456102966550550),(1805,810742502202146832),(1806,1035926881885814886),(1807,86871083139119),(1808,11437373169657520111647),(1809,10551803352778528759833),(1810,74962366951659658565591218),(1811,11806208974138932191257),(1812,968367938397724810),(1813,131956428595296),(1814,16107962464),(1815,710595718614070529746301829142),(1816,5111721883152100232445456947511441),(1817,10671562899),(1818,16711983320),(1819,8486213926217247629345),(1820,111830250545370408986271794),(1821,9298276025712023183453),(1822,1392686),(1823,122408351372412926619615298),(1824,123315045737123898500644930),(1825,6863017558368784269427),(1826,123617129618052973334986786),(1827,6936682921528617214091),(1828,14352026281799475060742),(1829,8357145076113027251948350610014240),(1830,810742502202245148),(1831,14698545291),(1832,9298244508215709917355),(1833,1121530463808970936),(1834,1121530462734844057),(1835,9298280541963551563947),(1836,126453636219014),(1837,15975398314228970872870),(1838,15101264017),(1839,119857975738503),(1840,1026944424595398801),(1841,132506252435661),(1842,11677196305),(1843,15436791894),(1844,7896075762190894997590),(1845,963876433666711638),(1846,15503581353),(1847,1589866879756230682),(1848,136905372786913),(1849,9298010295746184994972),(1850,132506654679185),(1851,14362222678),(1852,1121529912375124149),(1853,136902151151773),(1854,16107405340),(1855,13288956043),(1856,1026944424662933657),(1857,16912449583),(1858,188022327369750),(1859,1026944424864219289),(1860,1359918),(1861,11806208971938969419793),(1862,1026944424864317652),(1863,12765583798204147130397),(1864,1425511),(1865,1425515),(1866,1121528813870096557),(1867,131954281111616),(1868,15033311328),(1869,12987052816778924843040),(1870,131951999410206),(1871,12885426223),(1872,309519770017737215563647942678),(1873,8855148809893817745441),(1874,29319808829440772280672285),(1875,139104395853997),(1876,139104395567249),(1877,1441187618644877344),(1878,9150404794861318774800),(1879,828762946549137542),(1880,9298140877039728304144),(1881,9298239962829606625341),(1882,8855419025868774957083),(1883,2398346977998631338010),(1884,206716307021912),(1885,1121528813870317752),(1886,8043744286519219970071),(1887,936861432972189832),(1888,240186664156269352916145717279),(1889,45640528773177699329105946),(1890,6863008500583537827867),(1891,8080633257327412322444),(1892,55314075418151553731903512),(1893,1121529912375025817),(1894,113643491624268673533354039),(1895,7969952807728763314312),(1896,8080588236176491692166),(1897,1080962878159519856),(1898,111829881506892948957519927),(1899,138554640236733),(1900,1135026959979126877),(1901,16175169681),(1902,9187573055923462537397),(1903,126456722620463),(1904,1121529913448792245),(1905,156546505898354161178027518096747805097990),(1906,864778000343506977),(1907,8043645193034236928064),(1908,132506721984685),(1909,12765628834200420605963),(1910,7084234350619175419937),(1911,6862891410292029530143),(1912,869262905857409130),(1913,9664061471),(1914,8855401009271242760281),(1915,8929093430319905046642),(1916,10551974491763392094230),(1917,1008893188419747873),(1918,16175169741),(1919,309514329630138465305269288977),(1920,8855301930079440609313),(1921,864774697848676383),(1922,711652310518341665),(1923,711654513232846881),(1924,9150566947541339070491),(1925,9298239962829606887517),(1926,9298122867041077305433),(1927,711652313672720417),(1928,8486186877131357364311),(1929,1008923974476578905),(1930,869293695404580970),(1931,12282224787),(1932,8043649714780571410522),(1933,284753715345052498618726211606),(1934,7896044216647773003834),(1935,1035945572442398854),(1936,1026944424058912921),(1937,1085492869623152793),(1938,1974497),(1939,16644964472),(1940,131956832206944),(1941,15503646766),(1942,16913318012),(1943,100616522416158),(1944,16242229362),(1945,16107626671),(1946,16107626542),(1947,8264843959342521901081),(1948,15436316700),(1949,15436824666),(1950,106115221528733),(1951,11584825526706189361181),(1952,11585118260681968443421),(1953,8928926776787827171359),(1954,1433639),(1955,981871590654828571),(1956,864778000075071521),(1957,6789108968389319221384),(1958,131956831944768),(1959,7084387477404552478753),(1960,13960044683),(1961,7932924190700526944280),(1962,284755528844466903997535723542),(1963,58035191565990740313776161),(1964,7748470262960195641433),(1965,55314223010125689078906904),(1966,38219645646268763140766532141893025818),(1967,8486367051903113371681),(1968,58034269170230913495998497),(1969,475425498197522270584937652257),(1970,614091709662054948512950599827),(1971,15436611648),(1972,34760196396652087829258272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3740a48b4f0f31 0x181c42b882d01c6 0x5247ae47998082 0x1e64680c82b18f7) (w 0x14e463a80cf0352 0x3d9c7988f6908e6 0x1e6655384e11bf6 0x29a63ac3111d15)) (q (w 0x52436f896912c2 0x20b43f480a792ba 0x20ac05387e69a77 0x33c07c8d3b0c0e) (w 0x3b6463f40a79ece 0x259c3f44c7f9286 0x11ac23b84d50b82 0x248442b814916c6))) (q (q (w 0x9ea23bc8df1246 0xe1c2e0c19700aa 0x14d429e8f390196 0x34bc00584771a77) (w 0x15fc3b1879d18fe 0x339421e844b158a 0x1a7223bc6071246 0x1a761ae853b0c82)) (q (w 0x12dc1aa819314b1 0x17a426a8061068e 0x5245b18baf08d6 0x34bc0058d3b123e) (w 0x1b043aa869d1e5a 0x15fc3b587610ec6 0x339421e844b158a 0x52423b891f1266)))) (q (q (q (w 0x29c62c82031e5e 0x34c3cc89af0012 0x3d9c3b98dfb1be2 0x301a030cf3100ca) (w 0x3d446f484590636 0x12c4101827b0482 0x1b147ac8c59092e 0x248c3f480a781f2)) (q (w 0x13bc26d80090c0e 0x247c053895a88ef 0x1e6403084db08ee 0x1dcc004857300ca) (w 0xefa030c0d31be2 0x177c37b40a7948e 0xc4412b82bd03ae 0xe5c34d8beb1d72))) (q (q (w 0x1c94360879d12c2 0x1d8c3b28ac306ba 0x14ec2bd8f670ed6 0xb7c27084779e5a) (w 0x9ac02084768d3b 0x256c30387e888ef 0x29660a48b7a8f33 0x2dee303891f1056)) (q (w 0x2dec4918a591059 0x15cc29d879901f2 0x3cb427784db135e 0x37ec34e8aa708ee) (w 0x18ac020806505be 0x1dcc6f8868304d6 0xd7434c406180c2 0x20b223bcf2d0c82))))) (q (q (q (q (w 0x13843038ac918f6 0x11cc0308e591bf6 0x340252cc773154e 0x39642398a591592) (w 0x13840308dfb1e62 0x2ba252cc773154e 0x19ac33785a505f6 0x1d843b2877b12c2)) (q (w 0x22f429d86410af6 0x3d9a2d2c8b31172 0x3fc03285a508ee 0x112c05344779e62) (w 0x34bc6d145a58772 0x34c3b9847715d3 0x1946f8806112c6 0xd7454b447794b2))) (q (q (w 0x3cb47b3853b0c82 0x20e25bdc2fb00ca 0xd741cb871f0f3a 0x24a44a689bd0a76) (w 0x34c0328b7b11a2 0xbec07f84db09ae 0x2dee6fb8e1c9073 0x20e469787990636)) (q (w 0x367c10185911bf6 0x135c24180b316e6 0x11dc26d84ef1eb2 0x19452c896301fe) (w 0x37c403087730ae6 0xc4c586431b81a6 0x2ebc1fe86ae88ef 0x2b243b0881f0eaa)))) (q (q (q (w 0x20e646a853b0af6 0x52c34c8da916c5 0x3cb434e8ed906ba 0x181c34cc62b0b1e) (w 0xac441c8aa704d6 0x1dcc0308dfb1cb2 0x1946f8831b0d06 0x52c11d834694b3)) (q (w 0x1dac34e86990d82 0x24ec29d835d0af6 0x3964158883914b2 0x18ac1358065154e) (w 0x37c418d8dfb0d06 0x258a0a5c77300c2 0x13840a546999eca 0x37c418d8699154e))) (q (q (w 0x3cec3b9806500c2 0x52e3038e1c80c3 0xc6e79889cb1e59 0x2b1234cc68d00c1) (w 0x1a76357843708fe 0x1a723b9c6071246 0x1a762998773123e 0x30ac1338265032d)) (q (w 0x2f459a8de70ee7 0x20e630387e91da2 0x2f459a87730019 0x20e448f87e71da2) (w 0xc4c79c8b830d3a 0x5e429a854d05f6 0x37ec798835d0636 0x18434c8df11ece)))))) (q (q (q (q (q (w 0x1dce796806501a6 0x3d6420385290d39 0x289c4b1879901f2 0x136c27084ef154e) (w 0x34c2b980650ee6 0x10e207cc69900c2 0xd6c1a34529958a 0x18434280f88d33)) (q (w 0x10ca030c0610d12 0xdb479c40f9958a 0x34cc18d8f2d1ece 0xc6e030806502b6) (w 0x3cea2d5c5ab1e75 0x258c18f82fb0bc2 0xc6e032831b0b56 0x17866f88b0100c1))) (q (q (w 0x17842d58ab909a9 0x13bc27084db00c2 0x2c047a945ab8636 0x13bc2d580b10932) (w 0x1a3c6f880610636 0x5ac0b68e588637 0x16ae6f78e3c82db 0x295c44245e180b2)) (q (w 0x37ec7b38f390c82 0x39640ac8f311e5a 0x297a34ec16d0bc2 0xd742a68a9705f6) (w 0x3d9c79c87990c82 0x5747988f2d1bf6 0x138455384ef0ae6 0x289c72c84db00ca)))) (q (q (q (w 0x1a7426d84e1154e 0x184032831b02da 0x5b61b389ca82bb 0x5ca18dc68702b9) (w 0x1a7618d80610bc2 0x18434e81511cb1 0x1a742f081748d3b 0x722f0c31b00c2)) (q (w 0x17840048def15d2 0x1a1418d815d01a6 0xc6e345815d82ba 0x1e7a2f0cf1f1cb1) (w 0x26d44b683b50772 0x18f417a863f05f6 0x178405780a90162 0x34c55384e10d06))) (q (q (w 0xc6c2c7815d00c2 0x18458089628637 0x17860328df10636 0x2f6434ece251b3d) (w 0xc6c2f080af0162 0x1862c7815d00c2 0x5760e881cf0f51 0x69418dc60b1ebd)) (q (w 0x17860308065003a 0x34ac0b281c90ea5 0x73c76481a68ea7 0x2c947ab819b108a) (w 0x178403280610ee7 0x3b940ad8f628bc3 0x178418d801c8f33 0x14ca18dc06100ca))))) (q (q (q (q (w 0x1947b345e18806 0x1e7c0de8d608f3f 0x1eda3cfc061034a 0x20e661f87fd038e) (w 0x232442cb011ec1 0x135450f89bd0256 0xf52095cd9f09b2 0x10e404689638072)) (q (w 0x15cc4d28f4908b2 0x16442cf8622936b 0x26d426c812b05f2 0x221405780a90162) (w 0x1e7c3b98f49134a 0xc6c030857300ca 0x1b4c49c406181a6 0x3b8a095c0610163))) (q (q (w 0x1164727431b88ea 0xe5c4c0834488eb 0x2c22311c7230e2e 0x125c58346d38806) (w 0x371a24bc00519e2 0x350c57747738552 0x3c419e479f95e2 0x7740f08eaf05f2)) (q (w 0x29a19ec1eb03ce 0x189a053c4f309f2 0x115405344f98b3a 0x16763608346814f) (w 0x33d2442ccf31711 0xf344db8ccb03c6 0x26d62408bc69303 0x1a5a15bcae1056d)))) (q (q (q (w 0x2a4456e49b7952a 0x287e2018b04937b 0x2d6a3c3c8b10f0d 0x7143d44a27819e) (w 0x7040e587aa94b3 0x296652c87ce94bf 0x2a463e381cb0fd5 0x2a5621b80030811)) (q (w 0x2a240ee81e71879 0x9f255cca8903c6 0x18fc54b4ae19aea 0x2ba633f867905f6) (w 0x18f2577cd9118ad 0x27b225cc4ad0972 0x102421d4af1960a 0xe8c5468a9c960f))) (q (q (w 0x249c1df4a9d874a 0x1c063808904966b 0x204252cca5f14b1 0x2bac4454a5f86ce) (w 0x2e2674b88cc96e7 0x301e3f486010fd5 0x30ae0dc81af0f55 0x1d5c61fc1490a45)) (q (w 0x18044914c7b92ba 0x1f8c70b88269247 0x14447054c7f9e1e 0x244c0de88cc99e3) (w 0x34060de88c299e7 0x1f12699cb811089 0x34044124d3b83a2 0x350e679882c9a03))))))) (q (q (q (q (q (q (w 0x35d641281af1005 0x1ff43ed81ab103d 0x36f611c801c9b53 0x230a6e3c1b50f9d) (w 0x73c3f44ceb99d6 0xc246664df7919a 0x389c06a89589c2f 0xecc1da856a92b3)) (q (w 0x34ee69d89128ad7 0x5743f181cb0f7d 0x389636082bc82bb 0x30fa680cd0111f9) (w 0x382a438c14910e2 0x118c2c44e8b9632 0x2ae05587f49d73 0x1e922eace350ba9))) (q (q (w 0x1094216459d8b3a 0x6f45cc8bae884b 0x2e660d78dc68feb 0x209a6e3cdf71225) (w 0x3b944628805035e 0x280e501819e9bef 0x3b2605e80ed025d 0x2d52186c30d0d65)) (q (w 0x2312768c35b17ee 0x233a771c15d1dda 0x180445b4997932e 0x7043f94ee5916a) (w 0x36a66d48b990fa2 0x16226c9c13d1b25 0x83c2de4eed89fa 0x90c0ef43d387a6)))) (q (q (q (w 0x1fcc0e287ac9e1f 0x20340e489149ea7 0x24640de88329eaf 0x224c0de881a9eb3) (w 0xbd643582f49ebb 0x1c62615cc2b1ea5 0xba2565c3451596 0x206a7a9c70b198a)) (q (w 0x1b4a3c3ce150f0e 0x1b4e22a843709f2 0x132a17ac2f50c79 0x2bd42c14a07940e) (w 0xcc41958d209c2b 0x67c4ae8e129ec7 0x27be20189ee9c27 0xcda7b2c0670321))) (q (q (w 0x3f439c42d785ae 0x3da65c081a70206 0x31ba22dc45b1791 0x7e42de4bc98e3a) (w 0x84610883d11ed7 0x29a2153c2a71b3d 0x41c53f4a6981fe 0x19f42e8873694ff)) (q (w 0x99c0cb47378cfe 0x367e02e8af284cf 0x28624f80a10e51 0x127e25380950e51) (w 0x2eaa253c48d16b5 0x2540cf47298cae 0x1ce204ac0d10232 0x33a44d081a3029e))))) (q (q (q (q (w 0x73c3f681c9101e 0x1ce2068c1bd1062 0x3a40778f6d9702 0x20c43f6880f01a2) (w 0x3460de81cf0392 0x3dbe07780e90e71 0xe8c7b8c1870109 0x234439c81a50042)) (q (w 0x1fb40e687c901a2 0x26764ce8b811ede 0x2de60298b790749 0x1fb43e48f6f034a) (w 0x267440781c3038e 0x2124cec0d111a2 0x4842e54f73823a 0x24a40338085006e))) (q (q (w 0x3dd63e487ed11a2 0x3dde19783291a39 0x3dc4042806d073a 0x2a47ba87390042) (w 0x203c3e487ed11a2 0x3dd67bb83a49ee3 0x34727bcc80f00da 0x63c1c0837d1b9a)) (q (w 0x3dc44078f791ee6 0x6ec0d887ed0f92 0x23444ce8831036e 0x2e447ba499d81a2) (w 0xdc60e8d1c9b9b 0x37344074c1d825a 0x23440d188310362 0x30726e6c99d01a2)))) (q (q (q (w 0x60c1ce4c1d9eee 0x23a0c1cf77183a 0x60a60ec12f12a2 0x6c43e4880f1722) (w 0x267406888d10376 0x69c41840d19b9a 0x3464ce80d10307 0x3443f681b70305)) (q (w 0x62404340d1933a 0x3445e889168307 0x30bc1f589aa8313 0x34448b8e610312) (w 0x2c4461741899252 0x34448b89290b0e 0x69c6ac810e933b 0x21d40328f69133e))) (q (q (w 0x34448b8605003a 0x6243e481b31062 0x626494899d0fda 0x245c0c48bcb1289) (w 0x1604215499d81a2 0x245c0c48945133a 0x34342c2418981a2 0x245c4948189133b)) (q (w 0x341455c418981a2 0x19430189371922 0x2c2249bc60d1252 0x69c5e18937085a) (w 0x115c72e8bd1133e 0x20c406889171252 0x203c0df87c91e86 0x1622216c7ed0312)))))) (q (q (q (q (q (w 0x24de23386ef0856 0x6fc3e4842d128a 0x245c3f68189101e 0x2a8c21b418981a2) (w 0xedc49485890b0e 0x11540c480d1122e 0x1e420c4c0d1122e 0x180449f442d8782)) (q (w 0x6245e1c9451573 0x30bc22789c88313 0x245c49481c5101e 0x1f240c488d101a2) (w 0x14c62e8e5c9797 0x115c0d281a71ede 0x31765e580d1122e 0x20c40d78cb3101d))) (q (q (w 0x34448b892918ba 0x2f2e5e5818911a2 0xb8a62ec305113d 0x2f2c06889171252) (w 0x6e40d288309797 0x6244688bcb0f92 0x5444d087389b9b 0x7144078dcd029e)) (q (w 0x2f2c3e481b91062 0x3ae25e5c18911a2 0x30bc588cd571622 0x34448b89290abe) (w 0x70440781cb0f92 0x6244688bcb0fda 0x157c3778de28abf 0x72c3e480d1122e)))) (q (q (q (w 0x6244688bcb0fda 0x2a46ac87389b9b 0x373400e81a7034a 0x2f2c3f681b51062) (w 0x6426e6c18911a2 0x37346f1c06702a2 0x157c2c38d57096e 0x20c43e4880f1cc2)) (q (w 0x1fb40da81cb0382 0x245c0c488d11796 0x27d2068c92901a2 0x86c1b4418995da) (w 0xda643c88c28437 0x2c322afc1b30fb5 0x2f2e6ed86411416 0x6a26e6c20d0b79))) (q (q (w 0x19045864d499a92 0x40c07e8844961b 0xa6c09d8b6c9bb7 0x3da614d8b6c9e87) (w 0x221a7b7ca010991 0x11cc2934f718e9e 0x98e131808e9ee7 0x149a4dec9bd19ed)) (q (w 0x15c19047578eae 0x36c2044c4370112 0x37a2190c2470006 0x2fd219ac335065a) (w 0x2d0c31385f50ba2 0x1d5c5274bf58c4a 0x3d4402f4db1827a 0x7202fc407161e))))) (q (q (q (q (w 0x2a546894f7584fe 0x26e254ac43918be 0x222a4dcc6ab0ce6 0xd1a7bbc7db01b2) (w 0x2dca12cc25904a2 0xa6c5164b738de2 0x3de62b28584945b 0x37f27bdc29b05d5)) (q (w 0x27646fe4f7d9d72 0x290c0fc8ba293b3 0x195c3274a438ba6 0x379a327c5f71ada) (w 0x1aaa5d1c61d1ad6 0x2b145a14b7f96fe 0x1ca65d587290b42 0x3400580071cb1))) (q (q (w 0x17dc6b186591ad7 0x37f627c861f0cf2 0x174c27c85f71ad5 0x37c26b5c6251bfa) (w 0x2fd4549821704fa 0x19f4342831d0ba6 0x1ca46fe8d6b0cb2 0x244430389129527)) (q (w 0x1c8c4e9857d17eb 0x17dc0a58ba29ad7 0x2e8e1c48b7a8297 0x32521c5c6870715) (w 0x974310827b1bde 0x2a4c0a58ba30716 0x2164402414b8e52 0x3ce21c5c8c5115a)))) (q (q (q (w 0x3d9a64acf6706b6 0xbec6fd8c95072e 0x195c343867d1ad6 0x269421e81f5158a) (w 0x2dee5bd845908aa 0x2b1460d865716fd 0x2dec71a8c9588a2 0x52e3948a930296)) (q (w 0x174c3408d311be1 0x52c0f88ac50cae 0x22aa0a5c7291526 0xb4c33e45d39c26) (w 0x38642e946818cb2 0x1dac37186870ba7 0x1e1a5bdc43d0afa 0x22b26b5c0cf15fa))) (q (q (w 0x29844ac835b0d0e 0x231440288930fc6 0xcb418e8d6b16f6 0x1a145bf867d095a) (w 0xfc45628681192a 0x52c0f981f70cb2 0x2a4c22c8455134a 0xfc62d08d668297)) (q (w 0x2e8c704825d0b55 0x115434282d31656 0x14d41f88b7f0cfa 0x2a4c394814b1c6a) (w 0x348c0018cd88297 0xfc433c827d1972 0x16863428def003a 0x2c1a2d5cbef04f9)))))))) (q (q (q (q (q (q (q (w 0x25f401586818006 0x140808c5892fb 0x1abc5348d3c94c3 0x3c7c0d24b2b8812) (w 0x2cac0048215020a 0x16ac33c897d14c2 0x1a14343844b158a 0x168433e8e350d06)) (q (w 0x1ca4549814b07e2 0x16860da8958842b 0x8f22d5cad10691 0x103c394c4010e7a) (w 0x30fc293824d00a2 0x1b043ad8349068a 0x52431a87830f02 0x1cf60da8b32881f))) (q (q (w 0x372a4acc02f0119 0x340c400497d986e 0x2a4e50d89d094c3 0x2b464118a231342) (w 0x6c191c32300c9 0x6ac0d288229657 0x1f7c1d183731002 0x2c6437683a5065e)) (q (w 0x2125bdcb2b181e 0x2c8c5bd816500ee 0x70c0d588eb1046 0xcbc11888010fbe) (w 0x354c1d183a506e6 0x2cac6078b190dda 0x6bc56887de80ef 0x1dc4608aa70382)))) (q (q (q (w 0x20045b38aa691d7 0xbc04348eb91d6 0x23ac29f882295a3 0x230203bc0771182) (w 0x268441181b91cd6 0x208a29fc0770f76 0x14fc40081ad1342 0x6a29fc0770f76)) (q (w 0x20044118b6714aa 0x14fc3ef81bf0366 0x14fe03b87bb0006 0x6b40df8a451045) (w 0x1eec6be8e691002 0x313c03248eb80ee 0x288c549406591d6 0x6b40df88230fbe))) (q (q (w 0x6c1d183731002 0x14fc03b87bb00ca 0xedc6178f2280cb 0x7140dc8a608a7f) (w 0x1eec0328aa71182 0x14ec2bd406580ee 0x33625d80cc80ef 0x19fa25dc32b1dc1)) (q (w 0xe7a16bc67905ae 0x100c66147bb8656 0x1f7e4c584370872 0x27d4400c50d1d71) (w 0x1a1c00d482385c6 0x291629e852491d7 0x2ffa376ce6d0dd9 0x7cc6944a55844a))))) (q (q (q (q (w 0x298455286ec94c3 0x23ac00d88f90b8e 0x9f2376ce7711ea 0x1a342c8ccd90b22) (w 0x23d469482430cce 0x9ec00d823f1cee 0x6e73388eb0dda 0x198e72986631d75)) (q (w 0x149200dc01b0cb9 0x2fea32ec69b0bba 0x394413d46ed959e 0x37843348cf691d7) (w 0x1d7438580e51a2e 0x11cc3ac877f140a 0x137426f873291f3 0x29863c58b4c8e67))) (q (q (w 0x21e2549cb0515c9 0x2a96271857f1432 0x1612522c13f1489 0x45c0d14b23813a) (w 0x94c1648aaa9657 0x25408c82230022 0xc32111c11b0736 0xe641cb82870516)) (q (w 0x10fc221884884a7 0x10e41f58aa28593 0x3044291430d886e 0x88e1118396887f) (w 0x41e07f81070e75 0x230a221c473173d 0x150c4054b4d9aea 0x3af44124b679286)))) (q (q (q (w 0x22925bdc8870992 0x161a5bfc8bb060a 0x2a8c5e84b9f861a 0x2e8e6b28e5d0a1a) (w 0x2fbe4838149116d 0xd0a5ffcf031189 0x3046389879d1962 0x313e17d839f0dc1)) (q (w 0x388c62cc9e31e81 0x28046f04c958536 0x364661c4c91963 0x10e26b3c4e71a07) (w 0x3645524d6b9a46 0x22ac45687d91172 0x132c24e847c9aeb 0x261447b447d8992))) (q (q (w 0x35f61ab81e4893b 0x1fb44a58c631d75 0x24a417d8303060a 0x33c072849c9b97) (w 0x2e7c4e6449d9252 0x4c41fc8afa973f 0x55c0c74afb825a 0xc601880869bfb)) (q (w 0x782215c9510855 0xd3c13f41e1855a 0xd3e31984c6855b 0x1f8c41381b517fd) (w 0x25cc03b46339e92 0x38d627187a89c13 0x182c3048f6b1265 0x784157802905e2)))))) (q (q (q (q (q (w 0x784156801c83c3 0x343c4f641e185e2 0x5c443a86e69a1f 0xda61b488c08dcf) (w 0xa9434386631be1 0x784176897b055e 0x3bd448a42a585e2 0x25ec1528880855f)) (q (w 0x33d20f0c1e105e2 0x133c1ea42a583f2 0xc034803e85e3 0x11cc29d8c7a8cc7) (w 0x25ee2708bfa9183 0x2f9e0fa8be71685 0x31da5fdc31d1db9 0xc74154865305ea))) (q (q (w 0x29e423085148553 0x394c75d8b43096a 0x36426442f59b4e 0x3c7a63bc4e30ca7) (w 0x294c78f4e518006 0x133c6894e6980b2 0x26264c4843a9cd7 0xefa62ccc5916a9)) (q (w 0x13e45cf4e779312 0x161c63689f49dbb 0x3b8622a84f913da 0x13620f0c1e105ed) (w 0xbde1e6848f01fe 0x8520f0c1e105e5 0x167c58d44d998be 0x3bd6197839c9637)))) (q (q (q (w 0x1ff440f81ad0f6d 0x2c7c3b44f039856 0x3c8e6558f1f9342 0x2bb27a4cbd70429) (w 0x1458b4aed889e 0x3d6e7ad842e962f 0x198a215cda70855 0x3a8c624466383da)) (q (w 0x75e0eb86f69893 0x359a37bc59514a9 0x17d44dc4a558612 0x2861d580a09373) (w 0xc6a5bdc4c116f5 0x7b46cd431b8756 0x366e0148e6a9acf 0x39a2030c66700c1))) (q (q (w 0xca40034e698006 0x171c6944e6b865e 0x5560aa81a29eff 0x206a7c0c4e1057d) (w 0x32446654ad395a6 0x339c67a83cd0006 0x254c43684369f07 0x3e1609f880490db)) (q (w 0x200a6efcddf105d 0x17b46294f87835a 0x314e56d839e8bdb 0x138c786853b0fc1) (w 0x3e26260857f0afa 0x1f8a7a7cf4f1159 0x1a6a79bcf071e6e 0x14c0cc459d8b3a))))) (q (q (q (q (w 0x9ea0b7c17502de 0x3d6446941759636 0x2b4e56988329637 0x251a5bfcb7f1111) (w 0x3d6644e88cf060a 0x31aa332c4b50cc9 0xd742d04f8b860a 0x3d2e0768f4a9f1b)) (q (w 0x22f2764c9671d91 0x3e3e52b87fb06da 0x3bea0b7c16f0325 0xd744ed4f91995e) (w 0x354422b8db693b7 0x36de22a8f509aa3 0x3e4e0b381631089 0x15f27cac6890929))) (q (q (w 0x35647c9497992f2 0x132a7c9c1a5034e 0x3dd27cbc2eb1402 0x21920ffc1fb03fe) (w 0x1efa432c4b312a2 0x20e440288c5038a 0x13412581d69073 0x2e27bac3450686)) (q (w 0xf1429440b987ba 0x39c06f8aaa87bb 0xdec6d440df860e 0x34a4528437586ea) (w 0x23ac6ef437b8466 0x1a1c13e8d8d040e 0x2f4c2048d649557 0x241d18da90d1a)))) (q (q (q (w 0x3e661d186329bbf 0xdc41d2837b1a49 0x81c6b0437b86de 0xdec6d4827d06f2) (w 0x377c7cc437586ea 0x35846aa8a630e36 0xb3c0c7437586ea 0x56c121806706a6)) (q (w 0xdbc1b88d2482b7 0x2e8a167cc370746 0xdd41678df71052 0x1b405e8dfc859f) (w 0xdc61bc8d251a96 0x17fc1bdcedb1d39 0x17fe0f9882d196a 0x4bc1a889510325))) (q (q (w 0xbc4ac8d5904f6 0x31441485ff0e36 0xde41ba837102b6 0x56e3438aab059e) (w 0x15947bc8b271605 0x2f4c22b8d96859f 0xdd61b385e286e3 0x18f21bcc6d31c29)) (q (w 0x2f641588c470cea 0x123c17b858f0d3a 0x319a2f1cbd90562 0x3a4a2ffc5c710ca) (w 0x18247444675946a 0x9f234ec82d1ab6 0x182400e8aab9ad6 0x1a7422a8b038c4e))))))) (q (q (q (q (q (q (w 0x2b72593ca51105a 0x11cc43049e193c2 0x311e1938e5497b3 0x15744fa8d1b1669) (w 0x1a8c1f44b358ac2 0x34c22a84f913ea 0x10e2633cb8709f3 0x319c27c8b35089e)) (q (w 0x226c566894089f3 0x1a8433c4acd919a 0x4d416a812e8cf3 0x2cd60d7839a8d43) (w 0x319e09e8e110ff5 0x22aa68dc8c913e9 0x202a633cdf318ce 0x2326a5c7c5035a))) (q (q (w 0x2fb40cf403b8076 0x356e2878eba97db 0x2b726b5c4e714c1 0x1b743898de117c6) (w 0x1eca5f1c6df0d7a 0x1ef26efc88b0372 0x22426f9c8c30372 0x363400e4dfd9d8a)) (q (w 0x242c23b87e09c23 0x203223bc8e91186 0x72474c82f035e 0x1da662c235198a) (w 0x28e44f84e1589b6 0x246251cc47310f2 0x7243f787cb1046 0x395649681c1038a)))) (q (q (q (w 0x351a585c62b1615 0x1e3c2634d478656 0x2d0a3c7c74913f2 0x285274ecd5f084e) (w 0x1f6a762c2b10152 0x3e663e787e30392 0x209a7cdc1c11009 0x127a7cec89316da)) (q (w 0x9dc1744f9f87c2 0x3b407b88449f43 0x3e9661785869f47 0x1d127d3cb0f0351) (w 0x69413d89a101d2 0x34ac0d24745834e 0x200457a4d2b914a 0x68c0a788449003))) (q (q (w 0x1f1c0dc882e9f53 0x377c40d4fab919e 0x1edc29f855e9bbf 0x1f0429f455f9192) (w 0x157c0da81b90f52 0x11cc47c8c3e8abf 0x30fe07781a08f83 0x3eb623981490a4d)) (q (w 0x727d7c3231d3d 0x21147d78fb199be 0x181c3f34faf8646 0xb345be4fb38fd2) (w 0x8463458210859b 0x1ef43e58e390f99 0x37ce6f988249c73 0x3ed643988750b09))))) (q (q (q (q (w 0x84600e82111bdd 0x336401482ad05f1 0x1a3400182110416 0x1fbc0da88328417) (w 0xab64c584388423 0x220217cc5c712d5 0x257217cc2f919be 0x132a4abcc6b12ae)) (q (w 0x11cc4b5cf7312fe 0x3ee61fe8b7c9f6f 0x337c00e82f91bdd 0x2a9c2718e0485f3) (w 0x3eee66f8df09c0b 0x34a40018cb904f9 0xe7c13d825d048e 0x20a40d788069f7b))) (q (q (w 0x2e8c78148299192 0x20a64148da91bee 0x2e8c6154fbf8646 0xe446fb8b99100e) (w 0x73c7ad4b998fe6 0x3d6e38883429857 0x8c1168061042d 0x1d243928e4a9f83)) (q (w 0x186c34b4e4b8ea2 0x3a042c24395872a 0x1864628461b8b0e 0x275463546138c26) (w 0x1f1414788cc93ab 0x374c2cd8d0898a3 0x339c0138cda9d03 0x25444da4fc399ea)))) (q (q (q (w 0x16224daca3d158a 0x33f473b4fc589f6 0x3a3c4054cfd879a 0xdf41c0800c9cef) (w 0x3c4678889109f8f 0xe8a7e4c4e313bd 0x7ec67a497d92fa 0x3f361e68cd89f97)) (q (w 0x2c6460782331a41 0x1a444758da7074a 0x348c73f824691d7 0x3b5c629827d04f6) (w 0x1a441cf832311d6 0x14746918cd898a7 0x3d8c191827b0482 0x314e13e8c531b4e))) (q (q (w 0x20ca2e0cb010b81 0x1baa73fc139034a 0x2e7a7b1c19f00f6 0x1b46c24b9f88aa) (w 0x2f4c6ab82cf04aa 0x1ce212ac5650b0e 0x182449f42cf82c2 0x3f3e18685889b0b)) (q (w 0x3592441cd851105 0x28847b64c9d993a 0x298c4414d859342 0xc147a9876a9edb) (w 0x3ac47b889f1d36 0x252c5c287ed01da 0x2424468853b189a 0x1a341aa8ef7129a)))))) (q (q (q (q (q (w 0x32ec05483530d0e 0x35344a2873919aa 0x33c4418f310c02 0xf0466c40eb927e) (w 0x3a6c3b087490992 0x3dfc4a5435389c2 0x3f3429d88f706a6 0x1a1c4a6868d1212)) (q (w 0x33c7988601128a 0x344075823f127e 0x3112075cf6d1106 0x10dc20483b9083e) (w 0x24a4300894508aa 0x3db449f80eb122e 0xc2417440eb8d1a 0x8fc7368d1c970b))) (q (q (w 0x1be43bb4c459106 0x305211ec23d0be6 0x1be622a8ddd0b8e 0x1ca23bbc8470871) (w 0x1494127804500c6 0x1c4c51b817f068e 0x139c32940458daa 0x5fe19682dc80c7)) (q (w 0x2512127c3a311a1 0xb764948ab9173e 0x372c1828e9d1295 0x67a329ca35113e) (w 0x2c6468e46d5893a 0x220c13e82071722 0x220c348833f1b56 0x31744a547299e62)))) (q (q (q (w 0x9847988d5f041a 0x112c6e548479106 0x83402a805f113e 0x17e4418f31048e) (w 0x103412b85dd0b2d 0x14ec614857d0d36 0x2ae61cb822116ba 0x211c55c805f1211)) (q (w 0x9f413d8bc30c1a 0x274c38e879b072e 0xd1c38b87110eb6 0x1ca44688c2d06ba) (w 0x220c42f82dd122e 0x194c798405f867e 0x261216ec883072e 0x13bc47b87ed01e6))) (q (q (w 0x1ddc21e857f09c2 0x3cc436a827d1062 0x274c35f88831252 0x2f5c4a58323113e) (w 0x9f216ec2dd11a2 0x367421b46538eee 0x245c22a827b0c4a 0x1c5c388871d05ba)) (q (w 0x17c4a6833f068e 0x1be479842dd9106 0x16c421c47299106 0x211e313827d1e62) (w 0x367c4c048d19106 0x3cc42708d5511ee 0x220c7a4827b1296 0x234421e857f09b6))))) (q (q (q (q (w 0x1ca64e98729122e 0x26143f680d911ed 0x20c417480cf1b0a 0x83444f86d51b96) (w 0x3cc4225827d03f6 0x2346441892911a2 0x23dc06385c11301 0x252c27784e10fda)) (q (w 0x306c2bf84db1e92 0x11445628d55122e 0x24a421e8f3108aa 0x1b6c3b088471106) (w 0x296c394870911a2 0xd5412783551106 0x17c4a6833f05ba 0x93e13d888280bf))) (q (q (w 0x3b0216ecc451e61 0xcb475d45c1860a 0x136c6c184e11296 0x17466c47298ae6) (w 0x1746c748478876 0x395a468c3d50d5e 0x2aac3134a5b8b8e 0x355425387389573)) (q (w 0x26cc02f4b5d9106 0x220c13d823501a2 0x298c16781a8973f 0x22e2167c88301d6) (w 0x35544a282cf173e 0x220c49f8f310c02 0x8345798112859f 0x3554004827d00ba)))) (q (q (q (w 0x97412f818e973f 0x2e7c39c8247017a 0x22e402f813b101e 0xb3c41880d101d6) (w 0x25144418f311aaa 0x3ae11a893f0c02 0x15642e484510c51 0x97c0a481971212)) (q (w 0x91c02f825d04c2 0x8d406889291172 0x23dc072835284bf 0x24247e6894b0a76) (w 0x1a344a68a5b113e 0xb741558687142a 0x20c406880bd04be 0x24fc3008945059e))) (q (q (w 0x3cc46aa873901d6 0x21ec47b425f9106 0x3444848fcd027a 0xd4e79882cf1062) (w 0x3943948ba112f5 0x252c1a98b5d11ee 0x296c44f846b0a9a 0x1a1c50a80b5129a)) (q (w 0x34416e82ab017e 0x18044a282cf1062 0x355439c80eb127e 0x97c40788831e62) (w 0x22e409d805e817f 0x34412f880f017e 0x18044a282cf1062 0x2d1a05fc235127e))))))))) (q (q (q (q (q (q (q (q (w 0x23dc1e0849d0e52 0x261421e843b113e 0x3d4402e8aa9041a 0x3ac05f800904fa) (w 0x20c406888831252 0x18044a28f31059e 0x145c47b40bf927e 0x2e7c4c2843d0876)) (q (w 0x220c4948f5100ba 0x3ae79882cf1062 0x211c000851d0945 0x227c68b801900f2) (w 0xf043b08dcd0e92 0x31cc2bf849b0f92 0x217c21e8ac508b2 0x344441892911c6))) (q (q (w 0x18044a28f3103f2 0x61678831127e 0x18044a286531105 0x360c0008f31127e) (w 0x3ac39c80910ae6 0x220c7988d550fda 0x227c0678e168003 0x373426d894b16ba)) (q (w 0xf344c087851f9a 0x1fb4075800111ee 0x3cc46aa81f9017e 0x24fc30089451106) (w 0x1ca403b4001849e 0x1a1c16e8909129a 0x8d402f88b902d6 0x1d8459688f7049e)))) (q (q (q (w 0x285444f86d50db6 0x355439c80a9015e 0x4e406888831602 0xb3c4188f310002) (w 0x649f8601128a 0x1b6c50287610f5d 0xb242bf405f8dbe 0x1c8c4fb89d30a8a)) (q (w 0x8f205fcc6f06ba 0x149412880510822 0x31bc38e875513b6 0x377422a8aaa81a3) (w 0x448b8601128a 0x220c51a893f1106 0x28d443740019e62 0x3a541c640eb8646))) (q (q (w 0x13cc6488fb2847b 0x2f7c59f424f8fca 0x97e1da83dc84a3 0xc8c76b8d1f1a51) (w 0xb762c784b8859f 0x1fa21a9cd771f65 0xd4c60343dd8c02 0xd746098c6a86a7)) (q (w 0x1c2c36083ae88a3 0x34e43ea43af8536 0x2a46ac87d28937 0x126c5c081a5034e) (w 0xe1e1c3856a893b 0x128e29b85391091 0x3c141c8849d1f31 0x2b1c3e9449d8fc6))))) (q (q (q (q (w 0x22a25ccb8117aa 0x1516226851780de 0x22b5c6830001 0x354c6f245c98d12) (w 0x34e413d87d48ca7 0x2f543e981a500b2 0x2ee2341cf0719de 0x2272344c66f12ea)) (q (w 0x226236ac7eb01b2 0x3646e247298c16 0x29c4ec47398fc6 0x27644fa8506814f) (w 0x2a408743b7876e 0xc8c0d28bdd034e 0x1a2e34580008a0f 0x1f623d7c0d506a5))) (q (q (w 0x2f8c0cf47c981aa 0xed41f685288fa7 0x5cc0d247d58bae 0x11cc7cb47ed933e) (w 0xd7c14b8344901f 0xd7e3d78e02852f 0x15c23d7c4731b61 0x35445e883bb077a)) (q (w 0x24645d187ca8777 0x6ac0d881ad0fde 0x32d21dec811125a 0xddc060818f1a9e) (w 0x3972418c1f302ae 0x1e7432e485f89fa 0x2e4479b465d946e 0x3dda437c19b17fe)))) (q (q (q (w 0x1f6a43dc0d9093a 0x14446924883893a 0x1f0c0dc88ca8a23 0x22e6700801c913f) (w 0xb4c0cc842900e9 0x6d43d448e385aa 0x6e43e847a98f5a 0x1d23d4c7a90396)) (q (w 0xd741a247ad818e 0xbf47ba47d18292 0x18ea47bc2210536 0x231dc4070ab2) (w 0x1954000448b8916 0x18f631e80008cab 0x7e2330c62b0cc1 0x120400041f98c56))) (q (q (w 0x121624280008903 0x1242244c4890001 0x18ac24a44918c56 0x12663158498892b) (w 0x1a3a247c48f0001 0x18ac15c468f8c56 0x197e315865e8573 0x215ac62b0569)) (q (w 0xac400046518ca2 0x24263158ade8563 0x2c7248bc62b15ad 0x2d5c00049298c56) (w 0x24fe5f08000925b 0x4424a2c62b18b5 0x18ac43f41118c56 0x252e3158dd490ff)))))) (q (q (q (q (q (w 0x2498c62b1261 0x18ac104494d944a 0x25d63158a9e8413 0x2e0a512c62b1845) (w 0x18ac24b4a9f8c56 0xade31582b6892f 0x23b9c7730001 0x18ac6ba4ad79cf2)) (q (w 0x12ee25d800095bf 0x258ecbfb0001 0x18ac1524b3f97ce 0xaa61548000854b) (w 0x217bc2f70001 0x26d400045e38bc6 0x17fe31585fe936b 0x25abcec50001))) (q (q (w 0x18ac7b542dd85ba 0x18ae315873896bb 0x1eda000cecb0001 0x200417147399d5a) (w 0x265e4cb88b69003 0x146a4802b1321 0x381c48c402b8206 0x1e9e0f687a68207)) (q (w 0x584015816519c5 0x34f441e402b834a 0x4fc2a1837482c3 0x26461e68ca686eb) (w 0x23244c88ddb1309 0x2e864e783529707 0x338a5e1ce6f0af5 0x37825eecaf314ee)))) (q (q (q (w 0x338a5efc71d13f2 0x264607e83d31322 0xc0f78af31c01 0x126404e84be83df) (w 0x242a0f7c00903de 0x65a25fc8fd09c2 0x163c1544be18196 0x112c60642a9963a)) (q (w 0x242a58ec2611542 0x32435e817f1362 0x2d941a187e10e2a 0x230c448835b0536) (w 0x1c56455880311fa 0x14f459880990af9 0x218c48c88d31022 0x221a5b2c8bb1256))) (q (q (w 0x14f42708e9b1432 0x4fc1ad8a2c97c7 0x22b462788c51126 0x28044434a2d97c6) (w 0x1ff414d84e11362 0x28b43fd87f9100a 0x2b7a516c47316ca 0x221c0f787511cb6)) (q (w 0x136c25b8c6305f6 0x1c545168f491ca6 0x2a9c15c8be11072 0x8d4579820d1552) (w 0x1a8c35286850ad6 0x16400485f50d3e 0x167c4368db700aa 0x10ec1e08459087a))))) (q (q (q (q (w 0x7ec30e8a731b3a 0x9141238f5104fa 0x7be1308b1d0d0e 0x4fc1ad853d12f1) (w 0x20e45fa8f391bf6 0x181c4d442459ece 0x13040ca8245120a 0x187453981ef0d5e)) (q (w 0x36dc21d843d08b2 0xc02c80551ea2 0x1a9435182471b3a 0x8d458e86870d0a) (w 0x3d4412341ef84c2 0x17f42fd84270d0e 0x20420f7c26103de 0x1c02122c9191d1e))) (q (q (w 0x5c10042b98d0a 0x1aaa213c6b30de6 0x73c24e459f92a2 0x17ee67a80d2893b) (w 0x17f640581b11059 0x2e044d08d191655 0xe1467c8cc08c3b 0x110e2218b328d3f)) (q (w 0x26846558b1f1079 0x1eca352c81b0fae 0x21dc35546f39046 0x21b60c580848e2b) (w 0x27d43fc81c31125 0xa8243bc8971836 0x3ae2150c1cf0386 0x1fe40df87b3013a)))) (q (q (q (w 0x21dc15088930aca 0x33041d242a18fae 0x25e615088779422 0x7240e286f31125) (w 0x25e444546f3912e 0x33024bcc2a10de6 0x7444458b711422 0x1fe42b288930542)) (q (w 0x2f441e49a992f2 0x3462516cce91aba 0x306c5168a739702 0x6146ae4a2d912e) (w 0x306c5168c3f01de 0x60c61f4185912e 0x21c0338d188307 0x25440c181170342))) (q (q (w 0x225c60d8039030a 0xe846478cc0810f 0x21c7ae888b070a 0x15944d487b30072) (w 0xa844bc87f91836 0x49c6474087912e 0xe141d0869f1982 0x208c0438f5d1116)) (q (w 0x222a0c1c61d112e 0x60c3fc86f310ee 0x224c04e8f7c8307 0x1f5c44b87f90386) (w 0x2747bc41858306 0x308444581cf1126 0x60e0c281830fae 0x72c4498a1d0fad))))))) (q (q (q (q (q (q (w 0x1a44610888b03a2 0x224a0c2c1830f66 0x1fe40e382a19646 0x21c0c187b3030a) (w 0x60e04e8b20810f 0xe9466080710115 0x70c3eb81c70f66 0x11343fc81831126)) (q (w 0x60c44981c70f66 0x181471e40718ff2 0x60c22c889c8307 0xe941d18cc104ba) (w 0x98c09081a6830b 0x6141d283a31982 0x1f5c0e182a0830b 0x224a0c2c7f9030a))) (q (q (w 0x6fc0e387d71d0e 0x1fe444b81850f66 0xb8c3d9418580e2 0x6c40d687d71126) (w 0x225c0c2881b0356 0x6c435241858ff2 0x21c449856d0386 0xeea131c7f9030a)) (q (w 0x21c44b82a19002 0x198c3f642e384c6 0x118c65e864b15ea 0x61444b87971aa6) (w 0x2c6403882e304c6 0x118c01d456d8746 0xcec1dd8af50a9e 0x225c1d28b190ada)))) (q (q (q (w 0xb8c1318185010e 0x60c44e403b80e2 0x225c4a889cd00b2 0x6fc3eb81a71a32) (w 0x98c0d2803b0f66 0x162201dc7f9030a 0xee131803b013a 0x98c0d68e5d0f65)) (q (w 0x27401d881b0ff2 0x70415087d68077 0x224c0e287b3010e 0x1fe401d888b0392) (w 0x30fc7ae403b912e 0x2f41ce883d1116 0xec033818b0302 0x3d741d2888a80e3))) (q (q (w 0x19c038812d1a32 0x3b3c6ab40718076 0x225c21480711692 0x1c604680850076) (w 0xcbc65b8c1d0331 0x4a4092803b112e 0x60e0d38f5c8253 0xee444b8d57011d)) (q (w 0x222c03881250306 0x60e5a48182811f 0x1c40928897011e 0x1bc0c1408f9116) (w 0xec44b888b011e 0x4a2047c071024a 0xec0478cc100da 0x30fc41e408f80e2))))) (q (q (q (q (w 0x346409780bd0302 0x23e01d8067011e 0x222c0478cb31eb9 0xec44b806d1982) (w 0xea038c08500e2 0x692047c8971966 0x32dc4458f5d022e 0x1c401b802f0076)) (q (w 0x391c68c4125811e 0xec08b81a1023a 0x4760928071005e 0x3d7444581210741) (w 0x1c4092808f023a 0x6065c88cc08253 0x3d74445809d0262 0xec094808f023a))) (q (q (w 0x4a4093839c8253 0x49408e8f5d1116 0x32da038c071011e 0x60401d83a1186e) (w 0x186c449408f8076 0x225c047888b03a2 0x4ba08ec0710f66 0x14344e483f514e6)) (q (w 0x377c0e88893185e 0x1ecc01d88971116 0x23e047811d00e2 0x183a08ec5631e41) (w 0xec04780c7112e 0x31c44b8171023a 0x206a047c03b011e 0x23c44981bb0c3a)))) (q (q (q (w 0x1c601d80710f66 0x2672000c50f0001 0x23e04e803b112e 0x180c44c8e6d1905) (w 0x73c44583a3196e 0x1c43eb808f1126 0x326c44e411d8076 0xe9465b8233023a)) (q (w 0x73444587b30746 0xec0478893039e 0x161201dc0710fae 0x113c6cb40719b2a) (w 0x1c60388c2f0ac6 0x2c8c04e88971a19 0x4767da888e811f 0x3b6c69184351541))) (q (q (w 0x49613e84591936 0x18a2094c2fb151d 0x3b6c01e418188ca 0xce409881370042) (w 0x860f682df03e6 0x1d3c3c5887908ed 0x21ec6f0870913f2 0x6c0108f4f1af6)) (q (w 0x17dc618413785be 0x1a142fb81370307 0x4de0fa89d91422 0x35b441c845f0c49) (w 0x7d40f98661077e 0x20420c2ca110bee 0x20e20c5c8d31caa 0x98e6b681a19db6)))))) (q (q (q (q (q (w 0x4dc0c18185097a 0x7d44ec8a110bee 0x28442fb8262826f 0x4dc31f81f513b2) (w 0x35b209bc5f71862 0x7cc48b85f714f2 0x98e75488388307 0x60c75384551422)) (q (w 0xefa09bc687026e 0x4dc2b542a18ac2 0xe0c1c48262826f 0x29a171c1f5014e) (w 0x289219cc13703ea 0x10d60f986ab122e 0x10d421584ad178d 0x15ac6188d2f030a))) (q (q (w 0xb8c19c81858bee 0x61209bc685026e 0x62a053c1f5014e 0x3b9c51c418599d2) (w 0x33a469581d30ad6 0x66c08a8a110106 0x1b9467488c31072 0x22fc42186e901be)) (q (w 0xc1c17f84e1118e 0x7a40208185060a 0x29c00d8aeb0492 0x284409b86e10d0a) (w 0x2bec0c9404185be 0x20e405e814f14ce 0x2bac17d81f51d52 0x2baa053ca11026e)))) (q (q (q (w 0x10409b8a111342 0x2b541344041814e 0x3b7a034c5f700d2 0x1ac0ca8c1b0942) (w 0x1ce441c81d102a2 0x283c00e821300d2 0x10407780e903d2 0x2bac2fb81f503da)) (q (w 0xb7c50881370dc2 0x17dc76d89a48083 0x2bac1db80411422 0x10609b81f51422) (w 0x17dc0fa83b70341 0x4dc1c18aeb0712 0x72445640418082 0x98a034c8a50ff6))) (q (q (w 0x1ae020838917ae 0x10c40b855d08c1 0x1040fa806b014f 0x1045eb81a080d7) (w 0x17440c040df8bee 0x7a209bc5f70c9e 0x2940ca81511342 0x6040398ca28303)) (q (w 0x17dc0fa86ab0cae 0x1ce5eb8137134a 0x1cc2b48c631e91 0x7d40e7888300e7) (w 0x1045eb80df00d6 0x6046af8f668303 0x6060208bd70bee 0x604462807302b9))))) (q (q (q (q (w 0x2f5c0fa80df026e 0x104053804100d6 0x2b1438a404183ea 0x17dc355865703ea) (w 0x306a035c3891e92 0x17dc0fa806b1a2a 0x309a039c18300d7 0x7d460d40a787d2)) (q (w 0x37e2fb81f9014e 0x10f44568ccf12d9 0x2dfc3ec86250a7e 0x15fc395866a826f) (w 0x1e2c3c089d309c2 0x843f141818ef6 0x4dc67b818115ca 0x1040fa82df17b2))) (q (q (w 0x29c0398a110d0e 0x198425e863f03f2 0x37c355806b03e6 0x8626085f70712) (w 0x2b9447e84e112d9 0x230c1828625087a 0x284434280410042 0x37c355863f00e6)) (q (w 0x6a010c5f70712 0x1cc16f8021178e 0x1ac0f98661095e 0x17dc1c480df0d56) (w 0x188450785908043 0x844a080739d26 0x34bc03585f70d0a 0x2072010c56b00d6)))) (q (q (q (w 0x22ac45688a91d4a 0x1ae16f801b0ff6 0x2072053c2451215 0xf5a06fce2119f6) (w 0x22d409f885906b6 0x4de482880b119a 0x1ce34285f700e5 0x1a140398ab3026d)) (q (w 0x1a1c50880210082 0x9744dc40738ad6 0x3d2413d8c630856 0xc0c3f48def003a) (w 0x1a140fa88cd026e 0x1a1c50880210082 0x17dc2b580731abe 0x3d24339859e8043))) (q (q (w 0x189403981f515b6 0x8474985f70c42 0x1067c288fc8043 0x19b2039c13f1215) (w 0x204209bc305177e 0x9ec749407380e6 0x60e2f8869a8303 0x20244cf8b810e69)) (q (w 0x3b8448881c91ebe 0x2b1452341859196 0x1f9c7a4850918c6 0x247c18283031272) (w 0x73c4d087e68317 0x61477089111ebe 0xbc40d441858722 0x310c34288471602)))))))) (q (q (q (q (q (q (q (w 0x65653c8cdf04f6 0x2a920d0c5f51df9 0x2a54553843d01ae 0x1a1c2b586851206) (w 0x20ac0d0891f18be 0x2c244884195832a 0x24e410a81a1032a 0x6141c8891f0626)) (q (w 0x62e0c5889905f6 0x19dc70e85f70c41 0x1f9c0ca8325063a 0x684584891118c6) (w 0x1a144814195923e 0x266466141d3954a 0x10f434388b30427 0x65444c80d903a6))) (q (q (w 0x23c4488818b0ad6 0x318c62f8b090fce 0x3a4c0c2891f0342 0x232c4998f4909b6) (w 0x2a0c2c0d317ae 0x3a0c5c329065e 0x1f120cac84f0376 0x308444141bb9d26)) (q (w 0xda40e78d0683a7 0x98e4d98522848b 0x19e2134c90f0559 0xefc0ae826907da) (w 0x138c6bd890f118a 0x15a403281d309b6 0x5762b28c210ace 0x23f4131c47304c5)))) (q (q (q (w 0x9a63a58a370c66 0x28dc134826319d5 0x74c0ae82450e96 0x18cc29a855b00ca) (w 0x18cc5fe85651842 0x21120aec5651842 0x18cc5638b8117aa 0x334a0e9c15d0aca)) (q (w 0x2a6c676424581fa 0x73c131cb81048a 0x3084319888303a6 0x3e6a0aec56502ba) (w 0x36d446241d3839e 0x1eda0e9c88303a6 0x1f6c68d81bf1622 0x74c2ae88c90ffa))) (q (q (w 0x704403426982ba 0x355c04642ad8fca 0x74c1568f7d07f2 0x9a415689f514b2) (w 0x5760ae81d30aba 0x574134c6a70745 0xab6783882682bb 0x8c604282310749)) (q (w 0xb8e3858b931bc1 0x2ada122c245034d 0x244a178c1a51342 0x1dfc1a48ed50bce) (w 0x27c43ae87590d82 0x26cc17888fd08e6 0x19434388ad0536 0xc8c043815d0a6a))))) (q (q (q (q (w 0x21e0ae89cf100a 0xbc670d81c71c99 0xce641c86a70741 0xcbc1948a1105e1) (w 0x20e477d80870672 0x714726408782ba 0x27b219ccd271c36 0x7c4150c2a10a1a)) (q (w 0x21c2ae815d0672 0x7dc15041f184d2 0x57404381f10aba 0x7de507801c83e3) (w 0x5740f881f50541 0x21e2043c0870aba 0x30620aec4731476 0x225471f8dd90ee2))) (q (q (w 0x7c64b088a1111a 0x21820fac4ab0921 0x2a6476a42698c82 0x2cc440642a199f6) (w 0xcc0964339916e 0x6441c3803c8067 0x2c0628d99031e 0x2e52062c0550482)) (q (w 0x136c04e88790536 0x144c74e83be831f 0xede71a87be870f 0x1d3c4e9857b0c55) (w 0xfb652182d687d3 0x338a1fcce3b1231 0x184c489442b9436 0x2ea221ac6011286)))) (q (q (q (w 0x10ae4cf842b03f2 0x2ab222fc99f19c5 0x10ac00e44618c82 0x3e3c57b88d48857) (w 0x11de491892688cb 0x185a248ccdf00c1 0x11da250c30509c2 0x3d8442744779b4e)) (q (w 0x1a2c34684988a27 0x131c50586708a9f 0x17545a982a48ab7 0x97c4c680f8854b) (w 0x5243ab455d88ee 0x15a603e81ba8acf 0x25722b6cef30d39 0x4ac5fa45678ace))) (q (q (w 0x34c22a87370257 0x17413f8a5305de 0x26242b6801d19c6 0x133453f843b0872) (w 0x18ca177c477015a 0xa944ba456d8b12 0x7e425784cd01a6 0x262c22c84530902)) (q (w 0xa9623b82ef0872 0xa940568fbb0215 0xbbc07a8e5885df 0xee458340f5815a) (w 0x12141df42ef8926 0x1c0c4c481f91676 0x78c17784770b7a 0xa9405680f50b7a)))))) (q (q (q (q (q (w 0x2ca40c840f593f6 0xc8c41489a500ce 0x15c02d819080cf 0x12c42c2806685df) (w 0x268c6548d2d0926 0x114e53b80f480cf 0x22ac40182390d31 0x28dc29388c3120a)) (q (w 0x174c63386dd0e26 0xff4229801d05de 0x19c191846b019e 0x124c2588d2d0d3a) (w 0x2b415280f50a9e 0x19e07a89a30876 0x294a07ac5690039 0x374211cc0f5173e))) (q (q (w 0x22045c682a5856e 0xf5411c847503f2 0x125448483b50956 0x42c34e854f0b92) (w 0x19c26880ad0052 0x3d9434585d28473 0x2a9a15bc19f0272 0x115c2c544538d16)) (q (w 0x294c7498cf2892b 0xadc4148f6500b2 0xc8c26587510dc6 0xf042588ca9092a) (w 0xed41ea845308d6 0xade69684990926 0x1f12229c1bd119d 0x1f407544958c02)))) (q (q (q (w 0xc8c7d584950372 0x64402a8a52892b 0x13a42e98139003a 0x2a9c24a8a07033e) (w 0x32a42358ae50a9e 0x64624984b11a5a 0x2a9c00e8a0709d1 0x26941e0846b146a)) (q (w 0xadc0c8868b0646 0x124c24c83b507aa 0xf0434e80cf0472 0x19c26880ad0052) (w 0x20a402f85d28323 0x2b940b7884f0e4e 0x15ac5c6838d187a 0x12c4257868b07aa))) (q (q (w 0x34b42498499076a 0x1a7419180cf1952 0x78c0f389fb0216 0x7ac0f484d113a2) (w 0x2b403380290322 0x1845298a5c83d3 0x77e42781df0ebe 0x77e0ef83271d5d)) (q (w 0x11dc1e38af50c35 0x6440f481df1cb2 0x19c26880290216 0x23ec4a74067815a) (w 0x11947c788a48217 0xa4296843a8323 0x77e03380ad0226 0x1a020f4cb45098d))))) (q (q (q (q (w 0xee403381130052 0x77e05681df0926 0x7ae3df8eb10af9 0x1bea11cc96f098d) (w 0x65438d42b78606 0x20740db87d8832b 0x11964fd85fa871b 0x12560ef84d10875)) (q (w 0x7e424a840708c9 0x134429481df0916 0x119623b81df08fe 0x294213fc84704fd) (w 0x134421c8481158a 0x9ea245c47703be 0x9c6738495908e 0x358424581f919ea))) (q (q (w 0x11940ef84d100ce 0x22442b388888917 0x9ec673821889d3 0x332c013843b00ba) (w 0x133426881f900ce 0x9fc6f8406783be 0x19c67a846509a2 0x34a033c1f903be)) (q (w 0x125407a4219947a 0x120424584651316 0x11dc0ef84d100ce 0x19c240855d0432) (w 0x3362033c1df09a2 0x77c033846509a2 0x77e268843880cf 0x5c425684ab0b09)))) (q (q (q (w 0x1344653421988ee 0x161c57a8ca884ff 0x2b408789c90b12 0x8640ef446588ee) (w 0x77c381846483bf 0x3e5469641df8432 0x4140568583095a 0x3e5210cc06703be)) (q (w 0x2b410c8ca90956 0x86603381df020a 0x414056854f154d 0x834190446580ce) (w 0x302a190c27d141e 0x77c10c84551e66 0x866190827a83bf 0x692190cf950925))) (q (q (w 0x4040568ce31cd2 0x2352245c067020a 0x233446788a50bda 0x220224ac7fd118a) (w 0x2864262448b8916 0xbec17944ad8afe 0x2a3c046800e85e7 0x9426287510e4a)) (q (w 0x3c423580cf0782 0x138c671801d03ce 0x335417981cf08ca 0x4044fd842f1f5e) (w 0x9621c80ad00ce 0x3c3b58725151d 0x9421e84590afe 0x7427181cf05e6))))))) (q (q (q (q (q (w 0x27ec2178faf19aa 0x19c08080ad19c6 0x3812012c48b08ca 0x12ac2578d7b1756) (w 0x74421e8ac50afe 0x15d464342f388ee 0x3c345f98d7b1e3a 0x15ac1da84c51f12)) (q (w 0x10e424c84930782 0x1d244e982f31c9e 0x153c235871d0e46 0x35e4263442f83a2) (w 0x11dc17d846b0e6e 0xbcc25587610e92 0xe6c42e8ac50896 0x153c0e88285085e))) (q (q (w 0xedc0f4428588ee 0x11ac21e84591dc6 0xc8c0ef80cf10ba 0x94245846501e2) (w 0x86400e41e980ce 0x77c06782850433 0x153c245846501e2 0x2b40338105004a)) (q (w 0x37247e4428583d2 0x101c24c88c30ad6 0xbce191846b07fa 0x10ec21e83c10959) (w 0x1f6c27182f3086e 0x7a404182851dc6 0x2b423580cf004a 0x414078832303be)))) (q (q (q (w 0x862012c46500ce 0xc4c3a88725151e 0x2eac6bc8919098a 0x2b143df84ab095e) (w 0x33c21b86af08b2 0x2314245846508d6 0x153c07887e30646 0x77c0808025109e)) (q (w 0x11dc0568067020a 0xed43b68a828107 0x41421884070926 0x4040568025109e) (w 0x3b8a0f4c1df00ce 0x7a421b808308b2 0x122c07883230782 0x213c65381df00ce))) (q (q (w 0x19c0568101004a 0x14bc0d2402583be 0x22ea041c9890812 0x338c52e40a7814e) (w 0x1344265801a81e3 0x40623580cf0782 0x2a120f4c56b1db1 0x10410cc5230ad6)) (q (w 0x3c2142c8fd115a 0x20c21d40f1815a 0x20e03380f10052 0x20c012827f1a09) (w 0x86438040f180ce 0x11646f181a50272 0x29c27085788433 0x15ac5c08285150a))))) (q (q (w 0x864543892d0d16 0x1d2c3a48a370ec2 0x12c4653810107aa 0x12642498d2d076a) (w 0x77c056846b10d6 0x3cc00d80830006 0x10f4012806701e2 0x29e58f8066804b)) (q (w 0x20c053802510b9 0x8b42e5402580ce 0x62c02a827d010a 0x312033c4770482) (w 0x9040c58067186e 0x1c4001827b00b2 0x5988ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121520014421336178),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,14362787926),(14,1425454),(16,139104395567159),(18,1728663),(21,118210050777247),(24,936859233143586951),(25,6789163011584847675527),(26,7969898747490334834823),(29,12214255649),(31,756688310013886598),(32,8265123215508995792923),(33,1121528813669064924),(34,567608602161276513951392656056229189337105),(39,703177750375228977241928114187),(44,539807147055654232472446771339),(47,10588867995857487921174),(48,1035928528602734689),(49,12618117929805699014681),(50,14362001441),(52,8265006138415385100321),(53,4543799557759496850596632258363447),(56,125359426822301),(57,9150566931048664883227),(58,66498447197157976588845200),(59,12987070831177367224352),(64,19948973277228446670471174),(67,9335047882586253582369),(68,1067467471366267016),(71,123707273224246),(73,2535548817783202240660741470543901),(74,708186330525489717430808944659),(76,58654213782778251633642296189116481565),(77,156547503123621811077211596800598703620128),(78,14564114486),(79,282270278373146871828672757766),(80,2028471242300489109506482273075206),(81,711654513233231905),(82,990895282651816076),(85,102266997989527),(88,16644882552),(92,25942769225122153660669548427196984680334556897306),(95,528139004677211781937263213393462801203217),(102,995394484165582994),(104,1393949039022681677936019624959045249339228186),(105,1966310),(111,767579045237236939775961128998),(117,127005874454574),(122,11678122015),(124,1085492868750590150),(129,9150593986731289845789),(131,8855405529915917942896),(133,9298276029016866521177),(134,963870386419859607),(136,1121516168412733555),(139,6715331001493094449206),(142,136904500322461),(146,9298244480727113891985),(148,11806749408842458857489),(149,1117019166458962054),(155,36574286156377732552253472),(165,9335174030109896605854),(166,1825580289944514897476308764278790),(170,120407194837142),(173,6899870500373311791134),(174,34760011924706101771321366),(175,707150362641645626),(176,7932816104309470052406),(182,2535600816706162261670368614023197),(183,544759510679549846363074363538),(184,125359426797777),(186,130304208920744),(188,309521584070535900715876286496),(191,75264635128894884081246356),(192,1392747),(193,14020088496555383291949),(194,139104932905062),(196,9335092958170382573776),(197,8412584594056007590027),(199,537320987417808517285672173590),(200,1135012671697158205),(202,67705675727151245697269793),(208,16980517069),(221,11678122000),(233,1008911880117485601),(235,262473513392659557448776220682),(236,2028404386284037923462673126735878),(237,4125806661722910743014263376384913609589063714),(238,91819019944070),(240,1121499123901980838),(241,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,981847398043885661),(245,871585958248666644077842006032),(247,1941675),(248,4694644454641154232316379653527020616353906742),(250,981904030141407347),(251,11610972206),(252,1859699),(255,93465401024551),(256,10847144907794660253702),(260,7626810007715084128178995918143544),(261,12550856839),(264,9150296712871999447073),(265,515017816207050917526622363670),(266,1139547611097399488),(267,1035927981128999046),(269,1012672734756945604285275889698),(273,239478555724302879372056982676053456799775627191435274),(275,16175030477),(280,106114214666380),(284,240186967199498103152007438358),(286,623997044324473749823011897524),(290,1008924524702416992),(291,102266125508746),(295,1013429227599626264),(296,72845455040316057116434461),(297,7870367244415686452791706793541649),(298,76473413554725098601291921),(300,1414190210337841178),(301,138554036240556),(303,132506453729481),(305,1008924524702572640),(307,71636972226331059042861204),(308,37783396492984790827851801),(311,401447),(314,37782289463144991374442527),(324,123616834470152191827386402),(328,2271877479334687806636249575604240),(331,11585073224685896048666),(335,1338782651207984607975840436797446),(336,284755831075917288663650066470),(337,11289920815357093109778),(338,614090803558139171936910303347),(339,968375087236817043),(340,9187564036076602826866),(342,8264852999535111446558),(343,8855446079355061403737),(344,100617327632498),(345,851282596369686674),(346,837769598330101875),(347,309519768837001461512527880214),(348,16980508762),(350,52174511276858908223245567086349860904),(351,36574286124867380446691360),(354,4612122915974116999197),(355,14020088496554242416693),(356,117269494288329120636485649),(358,76171477306276167078772936),(359,9298276038363923882136),(360,1121530463137489065),(363,75264192533143952200892568),(364,1974473),(366,1035949424625729650),(369,15975749625786432675862),(375,990903528989032587),(376,54408008319310177917214753),(378,9187564043225508806808),(379,1040449723704696946),(380,16711606407),(390,125359158403280),(396,1562782060006227994),(397,2332724718724998253256490438705158),(399,968376736571383955),(400,117661972979858),(401,1581239),(410,9187505471138766872729),(412,4868238865723254535751849076211744),(414,74960485190077466081837190),(421,8265123232005697019962),(423,35063091916325800731099158),(425,123709487775768),(431,1013393482733314071),(436,846816881224440323224990384150),(440,1026944424528289937),(442,940939013525403961419945697309),(444,75264524628598618926481608),(445,1062936383209693214),(451,596756922814360260575678333128),(453,792349332072929274772731658272),(454,6862900447730471485473),(458,7708107968795989421022639869624376),(471,130872676851656352961331255),(472,14794739153262386675778),(477,1135030815786500241),(478,1116978477548183583),(481,37783396492999085485940824),(489,1040455773166362759),(491,11843327642267988451354),(494,10201473048),(499,127243279833567804797796360),(500,583961764442307558823894739001171610361888),(502,5132066196709777698117437411999896),(504,1139547611366039761),(508,9298276029017134923869),(509,65289669010057027776749704),(512,1486246156249423882),(519,2332739577330310856679650824142879),(523,309514329630138465305336471574),(525,11806461178467179749408),(526,119860392149130),(530,14832738449),(531,252569993078376515249381892130),(533,1040434328931033134),(534,15101173831),(538,76170591286023999340290080),(543,104580053358461655569883162),(545,299616249482075199291347124249),(547,138554640228521),(552,7708108006276379231926934898696224),(553,8855301908088200896543),(557,9335174030110903509197),(559,96217938870406),(560,13873000950870357991480),(564,72544072581561033482879120),(570,132505849176203),(571,229),(572,15385102504420222361626),(573,10670530583),(574,846853145309220564801958363154),(576,118211795902578),(578,120410819158130),(580,117112149532786),(583,118211661160562),(584,1035928531354198113),(586,5111761499046008215265495122182176),(587,981902926334189683),(589,11678187544),(590,1008889885924794401),(591,16617236399593237087901235419493253126),(592,36574175444400187866800160),(593,117269494288334069109948482),(595,1040451924875460755),(604,968361341596401688),(605,1121523863517569138),(607,9150593986729276547159),(620,76473745654666871608803520),(628,4422025862299828705672540457263126),(630,8412584596254762442891),(632,1080987070703943824),(636,139103657795805),(643,65894353244757831045054616),(648,3914950763908924189811467533164577),(649,67706930159792552986853409),(651,114362967892113),(652,1044962122311000233),(653,66497856833785376934101131),(671,1085492869622636697),(674,13758603409),(675,123314123386407213708361757),(677,86742604520875811462660118),(680,8892371100401353335003),(681,8154325639884241059904),(684,1026942225773822109),(685,36573843362474465589395478),(687,72846082531392026856136735),(691,27506087995559712257204246),(693,2072690),(694,7969930294128740073505),(695,12987016787981636984849),(710,1621353595046060072),(711,1884387),(715,277331515939561726010775109666),(717,124806650757288),(718,37782916774041237999403034),(720,2398346975798534291481),(722,1139543212178383048),(725,11585343440663337033754),(726,16174858385),(736,299610809168213914324107051039),(738,13282160193960348811304),(740,1794162),(743,1121523315976298665),(745,86446239720617418101612566),(747,1117020816129196200),(748,1117024664621220008),(749,15503802503),(752,990912328639291546),(753,118209782112370),(761,13429734148749316948012),(764,1121528812595183789),(766,711654510145839137),(767,623997044324473769616368795763),(777,37783101264017565484982304),(779,36574175444400737622622240),(781,125359426863257),(785,1059731987518848873676346228762),(793,1008911880251703329),(795,16643981425),(796,62476231120297846563851675032787419202),(797,8412701701392093651083),(798,1099002567986659442),(801,13872496542212319518776),(806,576930535424586147048366473271),(808,136905641074802),(809,9187347842403029680152),(810,134704470073458),(814,126035128862779262621941786),(815,1135043461982355571),(818,1135043461982658740),(826,15503646827),(833,7932802596806370533400),(836,299616551602849651702133833759),(837,1532018),(839,138553096355955),(848,972877035583225992),(852,1966127),(854,14351864145614343323654),(855,126458200146054),(856,16643981359),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,3514655),(864,3547451),(865,11843201539279130345503),(866,14430052502),(867,837768498281513018),(871,3514649),(872,3547417),(873,1121528813467689177),(874,8855256894083166822423),(875,3514653),(876,3547421),(877,3383583),(880,9150593972441799458873),(881,3547423),(883,76473745650164372365648081),(885,117570471193471488694116358),(886,309521583664748076135027572765),(887,132506252443793),(888,1116992773347090489),(891,277330306866150144393750085666),(892,132506655137967),(893,309519768837001462063827255318),(894,3186995),(895,12987052816778589241376),(896,16107913306),(899,29319845686869884500394006),(901,3547447),(902,2434136759790973803798492227059736),(904,3383611),(905,3416379),(908,14020088512500852293692),(909,711649014735487006),(914,3547457),(916,126456051449903),(918,3318091),(919,117570471175457090184601610),(920,14942313105852063088706),(921,123314123386405015691821122),(922,1035908187906162790),(924,9150449851753615007760),(925,1080944184179867760),(926,10551929459065653248025),(927,1121521666641600657),(928,936835043887767688),(929,132506655056022),(930,11745353881),(932,3383639),(934,284755528881373903497283764246),(935,3514711),(937,58035339139943329654644769),(938,3383643),(941,3514715),(943,1116972981198831736),(947,1589839395187032124),(948,80273610948714),(950,7896143322233626288267),(951,127008761110663),(953,8338887703498350567538),(955,132506654998695),(956,26296350451642499535708185),(957,3383667),(958,3416435),(962,1121528813870399703),(963,963870386419859479),(964,3579060201952221806617),(967,1022573837773095336522956595222),(968,15101173958),(972,58035339135439730027274273),(974,3416445),(975,8412728725738905321619),(979,138554639851689),(980,711652313672458273),(982,544758000112580153331147808912),(983,284753715308100461477128036381),(984,136904298659993),(989,136902151209141),(992,299616249518986732075724759071),(996,6862873374452841963543),(1000,94905288935630121780789279),(1001,477879613958434222971333853206),(1002,9150670556178675433640),(1007,1040456872946729105),(1014,981886984019738762),(1018,240188176272882659873069162527),(1019,27808651550416138681237526),(1024,1026944424796692625),(1031,284753715308082447079826571286),(1036,11678236702),(1041,1139536065151049873),(1044,105563720744993),(1048,6899897521421455327370),(1051,1121523315305160857),(1052,1008911880117420065),(1054,819735405792378934),(1056,837749804301860922),(1058,864771402066083904),(1059,14631354539),(1060,14315123807345938333762),(1062,981883686357368922),(1063,1008886590141939808),(1064,7822338331537795268742),(1066,136904701657289),(1068,11806208973589243494429),(1071,123709487784081),(1074,8892375604000712237256),(1076,1135006073687965820),(1078,851266651236212872),(1079,8264920551324593168415),(1080,27808651527886044909617183),(1081,1121521666642124957),(1082,1121521666642092241),(1084,12618090910408166268950),(1086,127558852329607),(1087,76171514109684623221391475),(1088,1966254),(1089,1008911879848075288),(1090,9150666051479267909830),(1091,12618090910408166268998),(1103,8486367044206531452959),(1112,711652309847171095),(1116,1035927981128728622),(1120,2535585955985303265378411156332566),(1128,8486484176286260748422),(1137,66498631651092863611281552),(1140,8855148809891133005857),(1141,1085473625619161213),(1142,16108011567),(1143,213862125977699),(1147,427413762655321143917864083924467887513646),(1148,859166961513258265664530341919),(1152,132506655137993),(1172,9298280537014675341427),(1174,9187564043225643262066),(1176,76171477031524700146016371),(1178,9150404801458388541468),(1179,16175079569),(1183,828762947421626482),(1186,8523233532200489115763),(1189,9298239943588489093232),(1190,1139547609419415666),(1192,125359158403281),(1193,1654985),(1194,16108011694),(1195,309512515282083774287235506198),(1196,114359478132871),(1197,9150621011629736509529),(1198,10551947470165694996502),(1199,13758972049),(1200,3449209),(1201,69521130730605173451858054),(1202,8264979067335235330075),(1203,1026940026482163865),(1204,29319698112917294823981078),(1205,856757874586221213378177875990),(1206,36574286124865180886564896),(1208,8486484160886587252763),(1209,2892063),(1210,9150666051479267893363),(1211,2892091),(1213,106390084357094681826557981),(1214,1026926830463344793),(1215,614471),(1216,1040450275607920774),(1217,74962256293719262832951494),(1218,127008895590550),(1219,125358889926854),(1220,1679558),(1221,125358554357905),(1223,11208482951),(1224,8523413693778843918487),(1225,86441553801713007995387935),(1226,708131022280062442320593084447),(1227,8855301948774091194429),(1228,1704007),(1229,12987548277609457188896),(1230,125359426830493),(1231,1302675),(1232,10671562887),(1233,14698463371),(1234,1008911880251637793),(1235,896295497529737232),(1237,15101116561),(1238,282280554095039643588122443794),(1239,118209782210714),(1240,11437526296992653131814),(1242,8892371100401084850290),(1243,37783211994006760236449824),(1245,118211527385238),(1246,287236849089221411937397956634),(1247,1292599620488855608),(1248,2629947),(1249,1445688469694595114),(1250,309514328670813196232205615135),(1251,1117025214578606248),(1253,309521584070576447957808676896),(1254,16175079640),(1255,14429708441),(1257,3514721),(1258,13023964301730452537376),(1259,29319845686888028321480733),(1261,37782916774043986778521632),(1262,37783211917454912755327005),(1263,29319845736440270149992480),(1264,12802558334100885135386),(1265,2580767),(1266,1134987379708313724),(1267,6862904954082770862138),(1268,1026944424931451089),(1269,1139536065151606993),(1271,1040451924875935949),(1273,139103523578009),(1274,1139536065151606984),(1275,29319845722916825407553568),(1276,3383607),(1278,215421213946507966182341214239),(1279,19647073926779507122053142),(1280,2810167),(1281,16926990787607296603275286),(1282,3449175),(1283,1292580927314640918),(1284,26599578080272879938953242),(1286,2547999),(1287,11745468555),(1288,16980123821),(1289,123709823778905),(1290,1040432131183337622),(1291,9150593984536427307062),(1293,12550660235),(1294,1013409981985161270),(1295,8412728727938801524939),(1296,87421711753363),(1297,102815008759955),(1299,127008023134231),(1300,824241204979908742),(1301,14429905055),(1303,50478224155869445255217178),(1304,120407194779795),(1305,74959267578856266007511130),(1306,15503646895),(1307,3416411),(1310,15503909072),(1311,96718677547955175890878481),(1312,12765664863547799822362),(1313,9335174030110903435433),(1314,12765583798203610259485),(1315,139104395854029),(1316,1085494517078286505),(1317,1843405),(1318,1117016417009008792),(1319,86441553801710807428620317),(1320,16107421726),(1322,36574249186331140179812377),(1323,1134992872366907451),(1324,702645114417717281),(1325,1135044011470151851),(1327,9150287690829337698363),(1328,124528251687765581851271193),(1329,12550791307),(1330,3579078226246335963158),(1332,972895731307700371),(1333,869296994879168658),(1334,12953542813),(1335,1966183),(1336,12282355881),(1338,842274297670213779),(1341,1080987070435475600),(1342,1425521),(1344,15033172015),(1345,15033811040),(1346,1135030266030686301),(1347,1080987070167130256),(1348,15503851655),(1349,94905289007702009469853725),(1350,1116994424628682904),(1352,8855121781696299016225),(1353,8892357587952868188364),(1355,37783211921949166198521888),(1356,3039543),(1358,76171477090079192823070872),(1359,6863017558368448749683),(1361,1026942225639629000),(1362,284755528844462396549617623062),(1363,14362820694),(1364,69823878608786598065922194),(1365,128107064770735),(1367,13872496542762679066649),(1368,3088755),(1369,1116998267818156087),(1370,13651153631026661179442),(1372,132505111281839),(1373,4464580488031405129753),(1374,1116976274834137143),(1375,19647258443765338347929626),(1376,9298028310144627318940),(1377,309514329630174497402702397472),(1378,132506453704913),(1379,118208171581587),(1380,100615985512595),(1381,309521584070553912365539541018),(1382,96723216019022085041291296),(1383,1589837195895308344),(1384,936832844864520327),(1385,9150449851754554531870),(1387,1121515067424546930),(1388,19647258430258388293386262),(1389,12685009069),(1390,11585073225236054728730),(1392,118761685639303),(1393,981899631020613770),(1394,132506252443864),(1395,1396207697464320022),(1396,616564265231213465769741877280),(1398,15503990985),(1399,76171514199764864320585902),(1400,1139536065151557836),(1401,15503909066),(1402,1026944424931451080),(1404,11745353867),(1406,8412710711340798976150),(1407,132505581207753),(1408,11745321099),(1409,132505111281771),(1410,1026944424662982860),(1411,119860459257994),(1412,1121521666642092236),(1413,9298280541962477576307),(1414,113643639274792352479641625),(1415,13959913611),(1417,14020088505352482938909),(1418,132506252296390),(1419,8486470650642897944723),(1420,1581237),(1421,9150593972440189042721),(1426,10671579283),(1427,15100788766),(1430,127008022683795),(1431,1292586425544015904),(1432,29319808829438023770046493),(1433,10551929440923711389721),(1434,11806208971939439173661),(1435,27808651491856696322809878),(1436,123709823754385),(1438,1292566082363932698),(1439,9187564043226246914162),(1440,11806479192865420607517),(1441,136905372786896),(1442,1544788004408262688),(1443,29319698144468883111936022),(1444,1026944424662892697),(1445,16174940265),(1446,8043645194137707954209),(1447,32039338462675541940060166),(1448,393702715667657787947958591520),(1450,10551803340134145040406),(1451,8523220017003292156018),(1452,9150666047630171045977),(1453,127008023134358),(1454,127006881923187),(1455,1704011),(1456,123709756670109),(1457,29319845736440270149648410),(1458,41210611604508805926315721856813498400),(1459,1134992875118633051),(1460,14698143901),(1461,1103505618395398300),(1462,26296202859679909463449626),(1463,16926990841650492131721238),(1464,139101174431901),(1465,1116998272919207993),(1466,1121502422637977753),(1467,27506309415048039130251290),(1468,7121141354516903501963),(1469,846816880043695580120248672326),(1470,16175079626),(1471,9150449853955188408377),(1472,10671595659),(1473,1040449724308774976),(1474,11437526291493953937430),(1475,16175079622),(1476,16107700288),(1477,65289927304997658451706002),(1479,1035926881885814831),(1480,12953428125),(1483,1121520017039089872),(1484,711654507393851420),(1485,10551929453568162258970),(1486,2515308503280075497729613917339700),(1488,123709487833112),(1489,125359426314385),(1490,9187564041576979865757),(1491,1121523315976364201),(1492,127008761045127),(1493,1121530463808970968),(1494,663627),(1495,12765561280205473407007),(1496,29319845722928921377816598),(1497,36574286156395326617550880),(1498,111611101757579),(1499,1121530461929537689),(1500,11437373169657520209951),(1501,73752592536779443454320793),(1502,12282224793),(1504,12953518141),(1505,433308333595606010291254722586),(1506,1585381974309797920),(1507,127008090284242),(1508,15200680102428179562528),(1509,309521584070549423609117614102),(1510,123615100291544634567647238),(1511,14832763085),(1512,15101296785),(1513,123708816728209),(1514,14429708423),(1515,139104932995265),(1517,127000640020519),(1518,1040449723167817862),(1519,11843327641718031310870),(1521,299616249703454172813558284317),(1522,1085495067505434827),(1524,37783396492986989851140125),(1525,11806479223652350337056),(1526,27808651527870649867649046),(1527,8855419042361449373723),(1528,1035945575999668358),(1530,15436873824),(1531,1292568831210225696),(1532,284744042757759830836367278102),(1534,1302551),(1536,13651113095330674655303),(1537,12282224775),(1538,7626953570371634206016490371997718),(1540,10551929440373620023313),(1542,15906504909),(1543,12953542829),(1544,126035128903319903525101618),(1547,127008760471591),(1549,1139536064882999453),(1551,1878069771875745884),(1554,1121528813870309581),(1556,114859759342597481028821024),(1557,453134114898949621847144275996),(1559,1026944424931295389),(1561,11806208973589042167833),(1562,15436529718),(1563,12953395353),(1564,299610809352780439751368302624),(1565,14905428604010761609222),(1568,1558296054712647751),(1571,1121530462734835865),(1572,708174245916458614943049252976),(1573,1441253589946695712),(1574,5050916748228279694518374927663136),(1576,864770300876505137),(1577,75264524651099021923819611),(1578,13651153631026661310546),(1579,75264524642109965081100456),(1580,37781108803955435071840278),(1583,1121521666105204940),(1584,139101174407321),(1585,1121521666105114777),(1586,16711688345),(1587,8043618172539943247899),(1588,1121523865061171353),(1589,11806479192865622130720),(1590,1777865),(1591,11806479192865622065184),(1592,1139547610493149365),(1593,3579060207452397232153),(1594,11806461178465904492561),(1595,12618009843414642122777),(1596,131956428562528),(1597,27808651527885493341773846),(1598,128108608643247),(1599,1008893188151312417),(1600,470969905621178990970151087914569603039238),(1602,1581117),(1603,5050916748228279694518374927654944),(1604,132506655072457),(1605,86441553675610017862246425),(1606,1932097572362125344),(1607,95118293082248),(1609,12214255663),(1610,37783174879836731571675161),(1611,127558852821207),(1612,13872514559911175979096),(1613,16175136913),(1614,123705729622155),(1615,136905372598473),(1616,16107618358),(1617,1121528813668958412),(1618,11585037204685372932122),(1619,13288857739),(1621,120407194804371),(1622,12215238710),(1623,106115020071065),(1624,12654984380961251581974),(1625,1026944420635943057),(1628,1049465169229701254),(1629,127005338452137),(1631,66498447057536491931697290),(1633,284752808613717738307371589654),(1634,3087360039),(1635,711654512695975969),(1636,5050894460773731803735194545209366),(1638,571996609764109550677930729494),(1639,9150593984536695742522),(1640,284755528844466903999347687453),(1643,8486340043504388104326),(1644,14631354506),(1645,125358755201159),(1646,120410952949907),(1648,8080619775119255486618),(1649,96217066455174),(1650,13960077451),(1651,8523413693779313803398),(1652,87421711728779),(1656,4543737650481146651058823999266847),(1658,127008761372838),(1659,111829918476942290041921591),(1661,11437499272096421175334),(1662,1040449725651288166),(1663,127558852731046),(1664,8265123235304366096417),(1665,284752808613717738307371589657),(1666,963870386017198219),(1668,1121528813870399654),(1669,1085493968396435590),(1671,139104932888801),(1672,121510666264714),(1673,1035947225669755014),(1675,12617969311018801094687),(1680,1026919682832433320),(1681,128106460790951),(1682,810742502202261534),(1684,138554640236716),(1688,12416573609),(1689,7084265882966681501760),(1690,8264857502583775559738),(1691,9150593986187641815192),(1692,10200932376),(1693,1008885488482263073),(1695,37782510941183411468107802),(1696,9187519004480523149459),(1697,1008911880251326497),(1698,127008090284182),(1699,136902151200949),(1701,702640713820807199),(1705,16711688361),(1706,15503581319),(1708,11745288327),(1709,9187564043226247004313),(1711,136905372827879),(1712,15436333086),(1713,136905372598441),(1714,15101149329),(1715,788225052747374726),(1716,9335174027362191507637),(1717,124528251687765581784162329),(1719,10603585566),(1720,34760011924705551143452694),(1721,9150404799260976144438),(1723,132506655138007),(1724,1117015863091470423),(1725,1117015867252736089),(1726,1000285777286429109445917474850),(1727,986380138286637190),(1728,1008889886528970839),(1731,7121294485151041167390),(1732,963853891262038105),(1733,34760233285634986286137366),(1734,15637799081),(1736,138555177181353),(1737,10551947467966604615705),(1739,1026944424528707788),(1741,126458401448087),(1744,1026921332435443884),(1745,102266326843530),(1746,986380138286596230),(1748,864778000343957537),(1750,100615985537171),(1751,1035947775425069190),(1753,62871484833978003927744538),(1756,12953444525),(1757,120407731724422),(1758,95664692748331),(1759,114360820408465),(1760,824254949747777674),(1761,1116991675178483832),(1763,1008911879848673313),(1766,1040455772025577647),(1767,8412728729038313152669),(1769,1026919682631073959),(1771,9150566931049000927325),(1773,7932964730244871307328),(1776,11437499272096421175318),(1778,810742502202212376),(1779,98967590600810),(1780,1026919682631098536),(1781,80273610948655),(1782,828762948898177171),(1783,1884207),(1784,1884334),(1785,8043645194136902647841),(1786,8117553800061904306330),(1787,1008911880251736097),(1788,12482723887),(1789,15436562490),(1790,8043618185727237677083),(1791,8043492068451037167649),(1792,1035927981598769286),(1796,10588994101595125514272),(1797,1008905284121591904),(1798,702645114417979425),(1799,102266326843527),(1800,15637749806),(1801,86445058993852977741291542),(1802,12987485177736650776608),(1803,571996609764109550677863374870),(1804,86446239585456102966550550),(1806,1035926881885814886),(1807,86871083139119),(1808,11437373169657520111647),(1809,10551803352778528759833),(1810,71946777714159531832689697108019986472),(1811,11806208974138932191257),(1812,968367938397724810),(1813,131956428595296),(1814,16107962464),(1815,710595718614070529746301829142),(1816,5111721883152100232445456947511441),(1817,10671562899),(1819,8486213926217247629345),(1820,7505115550092362133623752429551632),(1822,1392686),(1823,122408351372412926619615298),(1824,123315045737123898500644930),(1825,6863017558368784269427),(1826,123617129618052973334986786),(1828,14352026281799475060742),(1829,849264650346164774728439889952),(1830,810742502202245148),(1832,126458199761035),(1833,1121530463808970936),(1838,15101264017),(1839,119857975738503),(1840,1026944424595398801),(1841,132506252435661),(1842,11677196305),(1843,15436791894),(1845,8412584594056007590023),(1846,15503581353),(1848,136905372786913),(1849,9298010295746184994972),(1850,132506654679185),(1851,104577839258251313914986555),(1853,136902151151773),(1854,16107405340),(1855,136347495153691),(1856,75264524642111064458494120),(1857,16912449583),(1858,188022327369750),(1860,1359918),(1861,1008912430947172448),(1862,1026944424864317652),(1863,12765583798204147130397),(1864,1425511),(1865,1425515),(1866,1121528813870096557),(1867,131954281111616),(1868,15033311328),(1869,12987052816778924843040),(1871,12885426223),(1872,309519770017737215563647942678),(1873,8855148809893817745441),(1874,29319808829440772280672285),(1877,1441187618644877344),(1879,828762946549137542),(1881,9298239962829606625341),(1882,8855419025868774957083),(1883,2398346977998631338010),(1885,1121528813870317752),(1886,8043744286519219970071),(1887,936861432972189832),(1889,45640528773177699329105946),(1891,8080633257327412322444),(1892,68916704736806203980669064),(1894,113643491624268673533354039),(1896,19647221536757595215470614),(1897,1080962878159519856),(1898,111829881506892948957519927),(1899,138554640236733),(1900,1135026959979126877),(1901,16175169681),(1902,16175079632),(1904,16980517089),(1906,16107651130),(1908,132506721984685),(1909,12765628834200420605963),(1910,123709488234649),(1911,6862891410292029530143),(1912,869262905857409130),(1913,9664061471),(1914,106115489931417),(1916,10551974491763392094230),(1917,1008893188419747873),(1919,309514329630138465305269288977),(1920,8855301930079440609313),(1921,864778000343892001),(1923,711654513232846881),(1924,9150566947541339070491),(1925,9298239962829606887517),(1927,842269349062525062),(1928,8486511163792654278743),(1929,1008923974476578905),(1930,869293695404580970),(1931,12282224787),(1932,8043649714780571410522),(1933,284753715345052498618726211606),(1935,986375739837399146),(1937,120407194804330),(1938,1974497),(1939,16644964472),(1940,131956832206944),(1941,15503646766),(1942,16913318012),(1943,100616522416158),(1945,16107626671),(1946,16107626542),(1947,8264852999535111446559),(1948,15436316700),(1949,15436824666),(1950,106115221528733),(1951,11584825526706189361181),(1952,11585118260681968443421),(1953,284752505349182113926925770781),(1954,1433639),(1955,981871590654828571),(1956,139104932995288),(1957,7932928700348475007112),(1958,131956831944768),(1959,8265006138415116664865),(1962,284755528844466903997535723542),(1963,8855446047466539458593),(1964,9150666030035837517881),(1965,1860019635412680746),(1967,8486367051903113371681),(1969,7890565457472423925014783756255249),(1970,8117274542246028517515),(1971,15436611648),(1972,284752505349182113926925770778),(1975,1400667868462891030),(1976,15827824379233628250182),(1977,12765664862997775466522),(1979,7084369463005371957271),(1980,139103322177693),(1981,11437499272096353927190),(1984,36574286124867380379582496),(1985,69823878815974173909106862),(1987,8043483027159472398353),(1988,871585958027008451779867836448),(1989,96718677800160054364004384),(1990,37781330205429360616488985),(1992,67706967156870089911959585),(1993,986393883255758912),(1995,26297162157928486757777430),(1998,4543710409148386094868209466605594),(1999,136128400686889749762659555718424179056646),(2000,1396146674501804054),(2001,7932964726946336424000),(2002,1026944424058880157),(2003,114359880827019),(2004,58034306113265254154682432),(2005,8855301933380123099169),(2006,104576326557677776622018591),(2008,12282028078),(2009,15436283928),(2011,104584701487575831710744598),(2012,16175079499),(2013,15436537991),(2014,623994626066835010858341810351),(2015,100615918420001),(2016,1035919732711039073),(2017,8523422707028097155246),(2018,136904298914000),(2019,8412584596254762442899),(2021,127008761372711),(2023,125359426871504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc26784f7130d 0x254c31d805880cf 0x94033827b00ba 0x3bfc49d405988ee) (w 0x244448188b30f86 0x163c31e40839056 0x42402c8df0814f 0xc0898025178e)) (q (w 0x42408980670646 0x13b202cc3230006 0x11dc1b8406788ee 0x11dc5c88d20818b) (w 0x44c67a8b8e81e3 0xc8c0038dd30b36 0x42a080c4770652 0x77e33686710c82))) (q (q (w 0x3c400e8b910201 0x317c5c541018652 0x3b6404d421988ee 0x8b648288df10ae) (w 0x27ca13fc477077d 0x11dc4fa428588ee 0xdc623b896685e7 0x5c21dac47715f9)) (q (w 0x11dc582417188ee 0xefe23b8aa8876f 0x261a217c4771305 0x11dc584446588ee) (w 0x124e23b8b488917 0x2a006c4770019 0x11dc003400b88ee 0x126623b8ca2800f)))) (q (q (q (w 0x2542256c47718bd 0x11dc2ac44af88ee 0x131623b8c628963 0x306a266c47710e9) (w 0x11dc66d44cf88ee 0x13b623b898489a3 0x2b12291c47713d1 0x11dc551452988ee)) (q (w 0x153e23b8d208a5f 0x32ca2acc47710e5 0x11dc6f4455d88ee 0x154623b85508ad3) (w 0x169207cc47701f1 0x11dc3cf457988ee 0x167e23b8a1e8b23 0x373a2d2c47715e9))) (q (q (w 0x11dc57845bd88ee 0x175623b8c2e8b97 0x14fa19ac4770669 0x11dc186453f88ee) (w 0x17b623b8d96861b 0x208a2f8c4771745 0x11dc4c545fb88ee 0x187623b8da08c1f)) (q (w 0x1b9a314c4771ba5 0x11dc7c1462b88ee 0x193e23b8d0e8c97 0x39aa26cc47709b1) (w 0x11dc1bc466188ee 0x198e23b886486f3 0x1f7a339c4770e7d 0x11dc4da467988ee))))) (q (q (q (q (w 0x1a6623b8fce8d03 0x3f0a2ffc4770bfd 0x11dc4be469d88ee 0x1a9623b8e808d3f) (w 0x3f1a353c4771d19 0x11dc7d246e588ee 0x186e23b861a8dcf 0x10a12ac47704a9)) (q (w 0x11dc400404388ee 0x1bce23b87d48dd3 0x18ea381c4771749 0x11dc0c4463b88ee) (w 0x97e23b825e8313 0x398238ac47713d5 0x11dc038472788ee 0x1cae23b899c80e3))) (q (q (w 0x2a4a08ec4770239 0x11dc764473788ee 0x62e23b818a8e7f 0x2e121c3c477070d) (w 0x34c42a7447781b2 0x1d5e5c88b19074a 0x2f5c6c88a5b042d 0x36e470547598646)) (q (w 0x1d7658c83a51a62 0x23f23bfca5b04f5 0x39476847818b92 0x3e7c08d4797835e) (w 0x19b23cfc4130232 0x1121cac78b072a 0x150c1ba8f4706ce 0xeac1d68c548cdb)))) (q (q (q (w 0x13845a284c28fab 0x23943dc88db038e 0x1d6421e845908aa 0x9ec3ff827d1572) (w 0x130e1d583a70eae 0x130a3dcc43d1571 0x946a244c385be 0x3f45ee47df978e)) (q (w 0x16fc37647e589da 0x3a5477488e711ca 0xbec2a787ff0706 0xe8c1d28b190eae) (w 0xf345248f250eba 0x130c46b87df09b6 0x6c43ff43839aaa 0xe0c792875d0eae))) (q (q (w 0x130c46b87e51042 0x1f7a1c1ce931aaa 0x1bb661284c3895a 0x14fc3498e270fb9) (w 0x1df43ff88db0c5e 0x1d2c2a1853b0e4a 0x39474287f70ea2 0xeac1d683a9074e)) (q (w 0xe9c2158820874f 0x9ac3458383117e 0x1a3446c868711ce 0x1f545588670874f) (w 0x136c2df88e5060a 0x235c3ef8c970f0a 0x22fc34388e7074e 0x3a4c34581f90706)))))) (q (q (q (q (q (w 0x83c6bf88d8874f 0xea409c827d0a4e 0x1d2c51b81a50756 0xeb67498bfd1d0a) (w 0x389c39e83411771 0xd041cb462f8606 0x14fc46d81bd1736 0x1f743cb8bb90ffe)) (q (w 0xe1a1a0c8bf0c5e 0x394c75d84b51912 0xbec18288e51ab6 0x1c2c31787dd0682) (w 0x3a143a887250dc6 0x13041d6882101ca 0xe9c4538383117e 0xf344c483708683))) (q (q (w 0x32fc3ff43878fbe 0x11644b481390276 0x268c25984b7087a 0x236c23289890872) (w 0x23643ef84db079a 0xeac1d480d50ace 0x235c1c387dd036a 0x22fc1d388a70682)) (q (w 0x167c58a43ad8706 0x3542b388d9075a 0xea41c387dd036a 0x229c1c188bf0756) (w 0x235c3ef83cd074e 0x2f543f243838682 0xd0446b83831042 0x32bc07843419d26)))) (q (q (q (w 0x5640c94383986e 0xd0446f43a78962 0xea621e8b4a8683 0xeae3c5857f0ce2) (w 0x18c1d6c7491ad5 0xed676183b48b3f 0x18be31281ef04f5 0x1a4e46e860711bd)) (q (w 0x13ec3ef43418682 0x238430088de8e7b 0x3a4c46f43418682 0x14d421e83b48fab) (w 0x1f760c48582876b 0xd044468a350fa9 0x385422843418d26 0x1f561ad8f3e8d27))) (q (q (w 0xf343ef84f308c9 0x1ffe2d28ae489e7 0x20066d68c031a65 0x1bda403cbf7033d) (w 0x1916338866f0c8a 0x207a404cb3d033d 0x1ea43ed87b70366 0x14e429b8b9c8f53)) (q (w 0xfdc64b45378682 0x3fc25343f78fbe 0x205e59c83b681ff 0x230a0e0c1c110b1) (w 0x2522410c8c51a7e 0x3c4447848238ad6 0x2176271857e9057 0x390a0b6c54d02d9))))) (q (q (q (q (w 0x107457948619bda 0x21961e68884883b 0x3eac0de855d1229 0x25d2435c8cf105e) (w 0x34a439c7df0a06 0x265c2d04875894e 0x1a144a44877919e 0x20344178c9510f7)) (q (w 0x129c47a4885916e 0x1ba43e381ad1736 0x3d0448a87170d7e 0x216c34289490126) (w 0x203441780a9124a 0x22143f588b70536 0x4e40b1816b02b2 0x3ada446c89d0682))) (q (q (w 0x5ac4cb88b70272 0x5640b188cf11d2 0x1ba43e3488f803a 0x3a8c0d881ad122a) (w 0x223244bc80d105e 0x34c05780a9142a 0x3942a58b9a815f 0x129c44e88f50536)) (q (w 0x2bc00e888f0646 0x58c41780a90272 0x1724069816b116e 0x2be0b18159112e) (w 0xe641cb82210579 0xb220b1c7250d82 0x3a6a0b5c3411ec6 0x182479a422192e6)))) (q (q (q (w 0x7cc6d142bd927a 0x182400e82bd056a 0xad649e80090b92 0x3e5a15ec67901a5) (w 0x10ec1e0827d03f6 0x22dc44e829b01ca 0x14b4357868d142a 0x2cc23585c9000a)) (q (w 0x6a4417848d11ea 0x2b644080ad015e 0xbaa059c0af0349 0xa6c44087051e8a) (w 0xb2606785c9116e 0x14cc20184c50cf9 0x304442a863f0962 0x24f417d8f5901a6))) (q (q (w 0x2524467835d05be 0x1bea296c8b70d0a 0xa6c0fc852d10d6 0x22dc3428949119e) (w 0x1fac0da82b68a5b 0x172406782c90a5a 0x252446780b3105e 0x22dc05780ad0d0a)) (q (w 0x3540da86fa856f 0x2f43f582c98606 0x172446782b7016a 0xad4059882f116e) (w 0x2bc05686851292 0x4741578118856f 0x1e2c3e382090366 0x27e443a82bd0d9e))))))) (q (q (q (q (q (q (w 0x22dc2e48de10e12 0x35406180b70d0a 0xad405a80bd0fd6 0x2cc41780af015a) (w 0x3cf46a98ed28413 0x82417d8309128e 0x2d406080bd0fd6 0xadc15a80ad015e)) (q (w 0x2479e8da28413 0xad617d8881056e 0xaf61d08c370dc9 0x19ba296c5550c35) (w 0x152e4a38b591296 0x14b42a583330579 0xaf634285c901da 0x25d425885e10959))) (q (q (w 0xaf408683f71302 0x37844fc80d30f16 0xadc10480cf056a 0x2b40fc8009000a) (w 0xb7c45b85c9015e 0x316443d40ad8166 0x34c43988f501ca 0x203445b829b03f2)) (q (w 0x2b444b88850fd6 0x2b62e480b3105e 0x22040568f331139 0x278c3ea40ad8d1a) (w 0x2f7c42c40af9df2 0x8264e986228167 0x24f215ac3030165 0xc0c0e042b786ea)))) (q (q (q (w 0x15ac15b89488383 0x123c27e84d4856f 0x3eaa15ec8f501da 0x123e3f583f78be2) (w 0x280c36d871d1d55 0x241c45b8bef1916 0x152e3f5830306be 0x22042a58757119d)) (q (w 0x267c41780ad0d16 0x115c1868bd08a97 0x6cc3e38727061b 0x267c41787eb0a96) (w 0x1cac25786988a97 0x152e2a585e18c36 0x32fc0538b571101 0x5c424480c3096a))) (q (q (w 0xac400485870892 0x201a25ac54b113a 0x23d41ae831301ae 0x15642de8949128e) (w 0x233c0da84b50aca 0x1a2c5f788b70646 0x267c417854b113a 0xd744a444b5815a)) (q (w 0x35c1898565100e 0x115c47a89470b0e 0x1cac25a80c50ce6 0x2b434588b717de) (w 0x233c4cf882f036a 0x1fac2a5889d0646 0x2fbc7c644b58bc2 0x3ccc732454b916e))))) (q (q (q (q (w 0x188e1ae88228b7b 0x33da339cf331101 0x17945a747278efa 0x3b547b9807b00f2) (w 0x241c42d88b717de 0xdcc7ac866e9047 0x55c14281931296 0x28dc3be878b1046)) (q (w 0x11cc68b874b0e92 0x23d44a3840b0ac6 0x136c27e850f0926 0x20bc05689070122) (w 0x12d4339889d133e 0x1cac2ae87c7017a 0x9a42ac894682af 0x19cc44e85651292))) (q (q (w 0x23d423981570fd6 0x2b448384b500e2 0x30e0618cbe86e7 0x302422481710272) (w 0x21e43a886e30b0e 0x23d41b9858509b6 0x241c00487c700e2 0xd7c3f584b5015a)) (q (w 0x22744cf882f02ae 0x397418681578ce6 0x1f7c069415782ae 0x22dc5f78bf8861b) (w 0x7ec1e08b5c86e7 0x28dc7db89068817 0x67c36f8a050dba 0x20bc05681571d6a)))) (q (q (q (w 0x26043154449933e 0x2400284fb172e 0x17a402881d6896b 0x2b74183834906c6) (w 0x22dc1b9829b052e 0x1b74389880d124a 0x251c3438eb5033e 0x2fb42938535096a)) (q (w 0x67c36e8a37120e 0x20bc05681571d6a 0x9ac22488f5133e 0xbec5e08f5880a3) (w 0x1a1c45b837315ba 0x1b7438982df0cce 0x2b40ab8eb5033e 0xbca14bc99f105e))) (q (q (w 0x12d426984f90792 0x11ac14b894709f6 0x14622488f500a2 0x2400284fb1301) (w 0xf262ee893c852f 0x252c4a3829701a5 0x150c29283c90d2a 0x203448380511292)) (q (w 0x67c36e879d146e 0x20bc05681571d6a 0x14622488f5133e 0x23d402884f312a9) (w 0x57447a40518892 0x150c72e84db09fa 0x6b43e385fb1292 0x203448380511d46)))))) (q (q (q (q (q (w 0x267c41781571d6a 0x26040694051815a 0x23d4004835f09fa 0x267c417805101ca) (w 0x35044ba4051800a 0x3ccc18f8b1703f2 0x574056868e82bb 0x251a0aec051113a)) (q (w 0x18fc4a587eb188e 0x11cc5f689dd01ae 0x25242a1815d11ea 0x20bc75a880d120e) (w 0xc8c46788e9015a 0x267c0ab8051113a 0x17ec2de87c682bb 0x227441780d70fd6))) (q (q (w 0xa5e0ae899f00a2 0x1b7c51b8a0512d5 0x11cc14b819f0dba 0x2b44178eb5120e) (w 0x227419188cf11d2 0xa5e4cf815700a2 0xc7e2f685610b0d 0x7e41e4c86501a5)) (q (w 0x112614b88f509f6 0x2408385610b21 0x14444e829711ea 0x41e224858502ba) (w 0x10da0aec65d0db9 0xa5e28684af0a5e 0x1c7c5a08a351eb1 0x203449e80d30cba)))) (q (q (q (w 0x241c4678eb31292 0x1126414882f1d6a 0x112427c87150311 0x186c05685351102) (w 0x201a0c4c157133e 0x227417d844981ca 0x2f3a25acc470cfa 0x12d4328857102e2)) (q (w 0x15ac14b8eb51d66 0xaf446788290312 0x20bc0ab81070c36 0x22da0c4c0ad133e) (w 0x1c4c51b879d056e 0x293c14bc6dd0d16 0x203448387c7035a 0xaf40c48323113a))) (q (q (w 0x267c4178157020e 0xade2c48457015a 0x1f1a216c42d1411 0x124c21681ad0be2) (w 0xc8c44e82b709b6 0x3ad440682bd0312 0x2b44cf882f02ae 0xa5c6c94189820e)) (q (w 0x1fac4838323113a 0x22743458876852f 0x26b43ea42b79d6a 0x8dc389830f0616) (w 0x35c3bc86dd100e 0x22dc4cb88f51892 0xadc16f868b05ee 0xa5c46780d3127a))))) (q (q (q (q (w 0x2440c487eb1d46 0x55c75a880d124a 0x41c056899f105e 0x22747ac8448820f) (w 0xb0429b4157919e 0x1d84337857b00ee 0x1b7c36d83d912c2 0x2e6c504896916da)) (q (w 0x3d640de818981ca 0x251c44e8925119e 0xb041ef8536852f 0x19bc338857b00ee) (w 0x1b7c36d89610ec2 0xade0cf896916de 0x1ae215ec3410d6d 0xd041d842f78682))) (q (q (w 0xc3e1a087308617 0x1ab21d8c3411091 0xd0404d442d8682 0x11261a08bcc8137) (w 0x38fa25ac3410c71 0xd04720450d8682 0x24e1a080928a5f 0x76229bc3410e5d)) (q (w 0xd0437541d98682 0x151e1a085468ac3 0x27a0a6c3410299 0xd0424f409f8682) (w 0x88e1a08222893f 0x2022b1c3410e65 0xd0405c40818682 0xa7e1a0829e8173)))) (q (q (q (w 0x2fa2b2c3411ec5 0xd0425140bf8682 0xd061a0879e8947 0x1f7c1e684f508c9) (w 0x16460e2880c8ae3 0x3cda2dec33f154d 0x66c63346398336 0x16600480588d2b)) (q (w 0x1272156c6390559 0xc8c535449d8ae6 0x85619182148d5b 0x20c235bc19b1f7d) (w 0x1d4c3cc46b98012 0x1c5619188008dd7 0x238a26ccbd709b1 0x1c0c021472f83e6))) (q (q (w 0x3c661b80f08e07 0x18aa19ec3230679 0xc8c54e462b88aa 0xfa626083e88e63) (w 0x22d2399c3231f79 0x3aea3a9ca351d26 0x3c4c3bcc941064e 0x274c2bf84db09c2)) (q (w 0x10f45538a3f0e46 0x10dc5798d3b1226 0x250c19188cd16fa 0x28d400e84750cea) (w 0x11d40dd8753080e 0x1aba0ddc68d146a 0x1e6620380030982 0x157e4d2855f1e05)))))))) (q (q (q (q (q (q (q (w 0x14cc797813b0769 0x2fd4580827d135e 0x37ec6f78f39003a 0x14a423f863b1072) (w 0x11d41918b7d086e 0x6ec3cc8aa715fe 0x1a14339868d080e 0xed60f682168377)) (q (w 0x90413e8d2304b5 0x2bcc21d868504f6 0x2e6a120c1bb080e 0x328212dc0e5140e) (w 0xe3a31dca5101ca 0xe3e1d18b190eae 0x2a1c27883210a65 0x90420384370012))) (q (q (w 0x283c1c743219602 0x34a2278c68d0d0a 0x6ec21d827d1a46 0x19ce50784070d0a) (w 0x37da257c4af1be9 0x1e660d2803f1d8e 0x32e25880cb1ec9 0x328438e829b1eb5)) (q (w 0x4c23cfc3971dca 0x694089803f0192 0x64424a879f05f6 0x183c25787990196) (w 0x10dc21e89531aca 0x13c42e4868d0d0a 0xefc10381bb0ce6 0x904357800904fa)))) (q (q (q (w 0x9ec02a82350006 0x3b9202ac4071602 0x29440728f970536 0x11ac0128ca10352) (w 0x15419085a50a66 0x1724339827d03f6 0x90400d8b010d1a 0x101c21d89530782)) (q (w 0x3e2c4a040558376 0x250c44d88cd116a 0x3a4c07a882c8193 0x44e0d280550197) (w 0x15408984751101 0x6ee3d38ac08227 0x15444084750195 0xd02089c11302ce))) (q (q (w 0x10b41d842418612 0xb9c321829d0643 0x16142918588853b 0xefe1828c048763) (w 0x101e0b281510321 0xd1223ac9c318dd 0x1faa026c343009a 0x6f40da89150aba)) (q (w 0x233c41788e91f56 0xf5e1eb8398868b 0x1b742b387131949 0x3945cd8473092b) (w 0x24f40fc88730036 0x2a9a278c29b05be 0x2db4291c0cf09da 0x2fbc45b829b06e6))))) (q (q (q (q (w 0x12602481d686e7 0x1a6a2aec0790a6d 0x53212cc36504b2 0x11c08d80950022) (w 0x4429c849e812b 0x4642bd857f07c2 0x1c2436789d30236 0x6dc1738b6f008e)) (q (w 0x51c1a0414d81aa 0x67c2bd857f0022 0x1b3c35f89d30236 0x2d8a008c0d5036e) (w 0xa8c0a385390c5a 0x1b2c37e842d0616 0x25c25480bb0d92 0x46c08c83e50026))) (q (q (w 0x27a04bc2c1036e 0x5c29c83df053a 0x67c2bd857f028e 0x1b3436886db0ed6) (w 0x19c417482c1012e 0x443c98709155e 0x13bc0db80d5029a 0x27e58c854e812f)) (q (w 0x263c67140bb9cda 0x53613e899f15f2 0x83c1038d67013d 0x31fc13e8d61022a) (w 0x4542b9814d0c66 0x39d419d409f836e 0x1a920cfc323022a 0xe9458c819f0662)))) (q (q (q (w 0x22a0cfc8811722 0xe8c0d28459030e 0x70c405819f12aa 0x6dc04f88191d26) (w 0x27c74981151b8e 0x27c74987c50ae6 0x28843b4409f839a 0x3a4c5c0809f0fd2)) (q (w 0x61c4d087e8830f 0x338a0c3c09f1d26 0x67e4cf81a71ab2 0x14420c3cb81030e) (w 0x31fc5c88caf186e 0x3a4a0c3c573030e 0x720dbc7c51b72 0x202a0e6c34304e6))) (q (q (w 0x9740db81c70302 0x30dc19482f10746 0x2ec20c0c1871c1a 0x6041d241878782) (w 0x2e044d0845e8303 0x38cc00741b7803a 0x20e44d28b811342 0x15cc0c0809f1106)) (q (w 0xa764d08fa884e7 0x34ca151c1a71349 0x74415180ef01d2 0x220c4d2883904e6) (w 0x60604f85730302 0x20ba0e8c1f50169 0x6f440e427388a6 0x6f446a42a3914a)))))) (q (q (q (q (q (w 0xe240cc42c1906a 0xed413e419980da 0x95c0b142f1848e 0x11dc60b867082c7) (w 0x1d443a4870b0f16 0x7e470b83c10992 0x385a12bc30901b2 0xc8c12b801b079a)) (q (w 0x129c0ee434183f2 0xd04067805519ea 0x95c00d81f907a6 0x3545b740558646) (w 0x16ac4d843418612 0xed614d83408713 0xf9656e89c10835 0xe22229c5370945))) (q (q (w 0xc8222fc7090e2e 0x1034025847109d6 0x2ebc747857b0afa 0xc8629e875b13a6) (w 0x9e417d81fb05c9 0xd241aa8235073e 0xa6c384871715ba 0x230c0a488a484f3)) (q (w 0x3dc01786a0881b 0x127e777881c88e3 0x3c1a254cadb0a9d 0x2e4404f86531cf6) (w 0x2a341d245119e0e 0x9f424d45ab8646 0xe8c1be8de50456 0x14442d5809f074a)))) (q (q (q (w 0x12e4341449b9e0e 0x1f8a24dc09f0936 0x126c13144b986a6 0x14c118803e8a23) (w 0x6fc3df8bd5034a 0x126c25c8511100a 0x37aa01fc49b048a 0x3143f6405399ba)) (q (w 0x14e5ea803f00a6 0x54c34686870775 0x327401f8053034a 0x1e442f64053807e) (w 0x6fc3e389a708aa 0x3a4c30580711016 0x12e413584c10c0a 0x14e029803f0936))) (q (q (w 0x1f7c5ea8cd70349 0x14c00e802b0646 0x14c52583b680a7 0x13ec72e403f807e) (w 0x3932029c0c50e62 0x56c60781ab1a62 0xfc24d84b900a6 0x3141d283a305a6)) (q (w 0xedc179858480a7 0x14c18f845d08c6 0x8c603880a280a7 0x126c3ae803f00a6) (w 0x126c5c88e8a80a7 0x182c67f8910848b 0x9141d282330456 0x314029801d0936))))) (q (q (q (q (w 0x14e0298a7c8467 0x17b2122c8170b09 0x14c7518467084a 0xfc11982ad048a) (w 0x14c1188c7e80a7 0x18046a5403f807e 0x14e73e81ad0f8e 0x217c7928071164e)) (q (w 0x1640f34231807e 0x21b409641e781ee 0xdc1978f4b03ce 0x214201bc03f1dea) (w 0x62c330806f1376 0x47c6478085011a 0xe740b780c7024e 0x2f40cc800c823f))) (q (q (w 0xe141ce8329023e 0xdf41c08868824f 0x1b4052811e82df 0xe741948869014b) (w 0xfc01b812702de 0xca4052884c823f 0x292093cf19073a 0xe941948e0b0702)) (q (w 0x8c408f81270a76 0x29629a8037007e 0x19bc3c68c110ed1 0xbec1998dc31262) (w 0x15dc1d2800706aa 0x1b1c70585c90536 0xe0403386e502de 0x2941d1838506fa)))) (q (q (q (w 0x8c401f83230076 0x3c40e64067806e 0x67438586c105d6 0xa6c38c8acb0f4a) (w 0xb8a052c3230076 0x1c6456587a5033a 0x172414d8c651b86 0xe046c3816f0d8e)) (q (w 0xfc1aa838506fa 0x19c01b83230076 0x4041d240f18746 0xe3c6de8de68203) (w 0x18f208fc6c710e2 0x140c3328dc3014a 0x40408f846b09aa 0xacc0b7859b0d8e))) (q (q (w 0xe046c386e51e32 0xe8c1aa838506fa 0xfc191806701e2 0x382a01bca6d006e) (w 0x19e7268d250362 0x19c132837b0bf9 0x209c1d1803f065e 0x2961d280370462)) (q (w 0xdc0338c37007d 0x99476d40f18462 0x39f2078c3a301e2 0x3c405280370362) (w 0x2c6411880f11c5a 0xfc1188f91006f 0x19840198006814b 0x1640ca403381ee))))))) (q (q (q (q (q (q (w 0xdc77d803f01da 0x33c46c340598462 0x3c677d8381065e 0xd628080f70069) (w 0x40628083ef09ad 0xfc0808c370079 0xe8a01ec059006e 0x16401e812d01e2)) (q (w 0xfc1188037014a 0xf45c88032807b 0xdc01f8efb014a 0x2c0ca40338462) (w 0x2f41978b91000e 0x8c401b8efb014a 0x273c01f8033074a 0x10a40424033807e))) (q (q (w 0x6fc3fe4037811a 0xfea01eca590f6e 0x1b413f80070796 0x16244d2400780de) (w 0xfe5ea803315a2 0x1ea42c580310ba9 0x2f54019803f0c66 0x2f54019856c8063)) (q (w 0x17540c68034807f 0x31c00340358b16 0xbc2388135025e 0xfc07b8035134a) (w 0x1e5ea80330062 0xcc00385891bed 0x3d7c488400797aa 0xd615188ac8063)))) (q (q (q (w 0x37dc4d2802f1d7d 0x2f5401984fd06e2 0x3143d44007800e 0x1c319803f9b52) (w 0x1612003cbd50066 0x269478184fd0baa 0xfd45ea80330f52 0x3146d44059800e)) (q (w 0x164017806d8c66 0xfa017cbd50066 0x5c201fcbd50066 0x3dc0978007018e) (w 0x166017803f09fa 0x4bc02c80cd0b09 0xfc07b84fd0d42 0x183a01fc02f000a))) (q (q (w 0xbc07b812f018e 0xfc4d28df70c66 0xbe003803317aa 0x269401784f70c1d) (w 0x2f54003803f0c66 0x18046a140078066 0x12340ac8532805f 0x166160891a807f)) (q (w 0x1be01989cf03a5 0x1ba042c4db0fbd 0x12746ed40a584c6 0x2940d3803301e6) (w 0xb92037c06f1702 0xf41a940a585f6 0x2e8201ec9cf0066 0xcc422800f0396))))) (q (q (q (q (w 0xf45c08ac7000e 0x108c045400f80de 0x115c6b28589076e 0x1cea007c00f00de) (w 0x874386403d80a2 0xc4301827280df 0x29a062c0330fbe 0x33624080a78ca2)) (q (w 0x1f7c01880c518f1 0x2694226845906e2 0x31600780330c66 0x3c63d485e11e05) (w 0x3c01980c508ae 0x1ea477689a4818b 0x3142c440f78066 0x189c6c685d68203))) (q (q (w 0x180c3058345003a 0x3c0808031018a 0x1cfc289411f8066 0x47c1d980390e82) (w 0x1c01981011bee 0x1e00780c501ee 0x140427b851704fd 0x13f46fb80c501ee)) (q (w 0x1e0078033000e 0x1b201cc6071a85 0x3c01980f7000e 0x8444694007818a) (w 0x3de28b83b680db 0x3f14018c0390061 0x3c06280070066 0x33f201cc7df000f)))) (q (q (q (w 0x168c01c84f70a02 0x3dc0804007800e 0x1c3198da90f52 0x1e019800f018a) (w 0x3e39c81b915a5 0x6940a8814f0ed1 0xf4457140339342 0x202a01cc0031512)) (q (w 0x350c6e381c90066 0x379a062c573119a 0x3141be8381186e 0x406062839d01ef) (w 0x3bd408083291e29 0x1fa207bc0c501ee 0x69a07bc0f7013e 0x3142fe81a516f2))) (q (q (w 0x70c3f481c70f8a 0x1da2080c0f71016 0x1fa44d081011c66 0x3dc40585fd0386) (w 0x69c090808881ef 0x22041d284591db6 0x2c0407481728113 0x2240d281a70d3e)) (q (w 0x288c50d87688113 0xcc79180888203 0xdfc76c81868067 0x16c21d80cf0742) (w 0x23cc0c58de71b76 0x36e413e8769034e 0x6944cf89a1070e 0x1f1449e844501a6)))))) (q (q (q (q (q (w 0x379a044cc370066 0xc8c44d8c610042 0x44c3b4411f986e 0x33c26488f28243) (w 0x329c0d389cf0782 0x1d843a489a10ed2 0x3dc78f890500ee 0x17cc3968774824f)) (q (w 0x96402784110802 0x4e41b38b13148a 0x3dc51081a31016 0x241407480330f8a) (w 0x1b043aa879d1956 0x1dac3b087630db2 0x32ac4828ed900ee 0x250c07b860d024e))) (q (q (w 0x13e04488808067 0xce027811f0065 0x13844a083331d75 0x136c6f787df11e6) (w 0xe8c56d8de6809f 0x13c00e83a50652 0x2502027c033186e 0x329c2d884e118d2)) (q (w 0x1f7c3b4827d11e6 0x220406989a1133e 0xce01984db009e 0x402027c025034d) (w 0xce01988b51342 0x1cca044c5030fbd 0x23ac00e410197ae 0x1a1c4758942823f)))) (q (q (q (w 0x1a141908904824f 0x1f4c4a180e101b6 0x4ec049812d84f2 0x202c09388b50536) (w 0x37bc069801d0706 0x226c07b892110ae 0x2504019882d0646 0x4d63ef812f98ca)) (q (w 0x202c09d816d0259 0x3dc49088570706 0xcc41683231136 0x4d426d8c651282) (w 0x13dc0fc83230c96 0x7e4439412d826a 0x22d4093864a82df 0x7e4191816f025a))) (q (q (w 0x4b6097813509ee 0x6ec13d81ef138d 0x37bc00e868b0706 0x4b42b5812d18ca) (w 0x4b61c3893314de 0x1b6c3b081e90af5 0x3dc34588b51326 0xc8c44d812d11e6)) (q (w 0x4be4828033105a 0x105c36e8611183d 0x22d209ac0e51326 0x250c09a816f8d16) (w 0x3aec4a6863f127a 0x2504199867d03d2 0x3dc09784db09c2 0xcc41683231136))))) (q (q (q (q (w 0x4be482812d11e6 0x13844a083330201 0x741c1880b1d4a 0x4bc3458def01a6) (w 0xc8c44d812d11e6 0x4064828033105a 0x4f44a08b751015 0x3b643a68bed09c2)) (q (w 0x226c07280f70d0e 0x11cc019882d0646 0x4b447989050202 0xbec5b8880a825f) (w 0x31ec5b68ed90a7a 0x4bc45a829b0292 0x3dc482810108e6 0x226c09688f301ca))) (q (q (w 0x406019882d0646 0xd84037412f8d0a 0x2b7412c82eb1d36 0x1c4c3ce86bd0ec2) (w 0x2db436e86df0db6 0x1be14d80e51736 0x1c3c1b281830615 0xb1a09ac3170e1a)) (q (w 0x137426f81350586 0xbac74d857b043a 0x1e7435e87611bc2 0xa6c36e86df0db6) (w 0x191c26e834e826b 0x5ac040413d88de 0xbac2be8277002e 0x1e943d1870b13a6)))) (q (q (q (w 0x5ce632894082d7 0x79417580170579 0x1c643b583650e16 0x5cc74d830705fe) (w 0x5040a2813502d6 0x4f41c8811500de 0x22d414d812f1286 0x20b409688f301ca)) (q (w 0x3dc191889b0066 0x5ca08ac8571242 0x2ee438489d31d36 0x22d414d80f7022a) (w 0xcc41683231136 0x84a08ac12d11e6 0x28209ac43d0aea 0x4f62bf83d90032))) (q (q (w 0x11c0728cc31a2e 0x1c244e9874f16da 0x5ca023c29b1772 0x5ae09688f309c2) (w 0x720b9c0f700bd 0x1c2417582770706 0x345c09e84c88307 0x5140c1874f13a6)) (q (w 0x3dc0b581731736 0x202c09688f301ca 0x215c019882d0126 0x226c45a829b1242) (w 0x250c08a85490646 0xf642bf4033825e 0x152429785630992 0x27e400b82ea822b))))))))) (q (q (q (q (q (q (q (q (w 0x1a34019412d81ca 0xce08085c90202 0x3f624680fd09a9 0x34c01f84311571) (w 0x134c1e287df0962 0x24c4058121091a 0x250c4908857105a 0x172445a829b0d0a)) (q (w 0x1a3457083231136 0x136c2b980331e26 0xfc07e8120807f 0x15cc26d8f1315c2) (w 0x274c42e403f8066 0x189407ec709087a 0x9ec17d81ef05ce 0x40606c80d30e66))) (q (q (w 0x16d442e843d1555 0x330c38483c113a6 0x9741cf82fb05ce 0xfc07b827b048e) (w 0x1fa447980d90226 0x22d414d81f90066 0x404191889b0d1a 0x1a1434688b50536)) (q (w 0xcc3f488f301ee 0x4062e483231136 0x100c2468b2d19c1 0x2ea4261876913de) (w 0x17240fc811301a6 0x2b8417841218202 0x9ec0f786210cee 0x1a1419187850e66)))) (q (q (q (w 0x4842e481f90d1a 0xb3a080c1010226 0x24cc301893d0d0a 0x15fa090c1010066) (w 0x19c43c989d30f72 0x180c49e81210b7e 0x250418480f71266 0xc8c44d80330fd2)) (q (w 0x172402a803f0202 0x1fa40808941007e 0xfe191889b0066 0x12ec02ac1750c41) (w 0x3bc476c8c530e9a 0x3dc3068bd71b22 0x1fa406c803f120a 0x2504191889b0066))) (q (q (w 0x10ec6828bb48203 0x322c0b7412199b2 0x31dc1e08121105a 0x1dac3b086e30e92) (w 0x3dc3488077045a 0xcc3f483231136 0x404537803f120a 0x23bc251412f91e6)) (q (w 0xa6c3a684411b16 0x1a1c45a856b154a 0x24f4537812f1286 0x241407b89210202) (w 0x1fa447980d9007e 0x406191889b0066 0x8a425185a91c91 0x3a6c33883e10026))))) (q (q (q (q (w 0x1d843c5811b08ee 0x1d443a486d10e16 0xc2406c8063168e 0x37840a48188825f) (w 0x3a9400880970e12 0x4bc1e08121105a 0x248442b81010612 0xfc482826b01ee)) (q (w 0xcc3f488f301b2 0x2dc2008c3231136 0x1d6410b82cf0456 0x211c1e783cd1a46) (w 0x406191827d04f6 0x12cc25b82ef19b1 0x1f7c1e68af308ca 0xfc019810101a6))) (q (q (w 0x15ac16741218022 0x9f43ac8cb904f2 0xff457980d304f6 0xac45a813f148a) (w 0x1d546c9882d17aa 0x1dac3b089d30dc6 0x484405853d0af6 0x1fa4191889b01ee)) (q (w 0x4401f89050066 0x314c56b80548023 0x36440938ef10d1e 0x2504482860d17ae) (w 0x136c78984ef061a 0xcc3f485730022 0xf3c3b44011807e 0x44c26a84d7091a)))) (q (q (q (w 0x171c76b83a2807f 0x744408def17ae 0x1dc42c640558022 0x1294114830f0243) (w 0x2abc33883e10826 0x1e2c08d857f0af6 0x13bc18486cd0ec2 0x49c4fc8fa0824f)) (q (w 0x4400e80f71242 0x1fa402a89410612 0x49e191889b0066 0x68c0a88bd50ed1) (w 0x354479882d158e 0x202c09380cf01b2 0xcc3f483231136 0x2d6c3628d36824f))) (q (q (w 0x742b98def1a8a 0x23cc06780550022 0x226c01987e901b2 0x1724482412f8646) (w 0x5ae093853d027b 0x16ec47983c100c5 0x19c40fd85bf19fe 0x1c2c3a4896105d2)) (q (w 0x37bc3b587610eca 0x4400e816b0af6 0x250409784ef0612 0x226c01987e900aa) (w 0x23ca0b5c0f70646 0x1c2c3c782e91f96 0xafc6f7876b0ec2 0xc24008801d0af6)))))) (q (q (q (q (q (w 0x1544a0812f09de 0xc8c44d80330fd2 0x460b581f901ee 0x2414019c6851285) (w 0x49c008853d0a9a 0x27e44e983aa8023 0x24f46f081278e12 0x4446680f70c2e)) (q (w 0x87c2d485c4825f 0x1dc434388b519f6 0xf7c2098943061e 0x19c4321857f0c82) (w 0x27e44b089d30cde 0x248438e87210e46 0x4446680f70c2e 0x49e07b812682d7))) (q (q (w 0x24f4093826f19f5 0x4446680f70c2e 0x49c34388b4824f 0x3b6434680c8824f) (w 0xb7c0b58acd024e 0x32600880f70cce 0x49e2d184f915c9 0x720b5c23f0039)) (q (w 0xd740bc416f9cda 0x230c206844282e7 0x13a441f809682eb 0x156c28f81490b2a) (w 0x11cc3a68f550886 0x217420980468307 0x378438489d307d2 0x212c47f88911156)))) (q (q (q (w 0x32c443c40478306 0x61e04a8b9a8307 0x25a0c5c9d500ed 0x22bc035881d02ee) (w 0x17120c6c889107e 0x12d43b886150b4e 0x1dc2368539061e 0x1d841ec84c70af6)) (q (w 0x1e244b48961140a 0x25740a486df0db6 0x225444888891036 0x9020cac309062a) (w 0x46c174857b0026 0x514368870b0ec2 0x282463987510e92 0x10f4530401398ee))) (q (q (w 0x15ea0cccb470e92 0x1d8408c809502f6 0x1d443a486e30da2 0xc2463b8a090026) (w 0x2560ba881e8027 0x206c4448f470885 0x254191808f1122 0x21e4586890c812b)) (q (w 0x26fa08cc7510f2a 0x300444341758b7e 0x14ec23986410136 0x1dc3b0877b0e92) (w 0x28141df84c682f7 0x22f20cec9610d7a 0x88a0d1c8ab1d42 0x1b441818b33028e))))) (q (q (q (q (w 0x20fc45787250dc6 0x3c6c3a88889114a 0x88a0a3c0d710f2 0x51436786bf0e3a) (w 0x37845b7870913f2 0x224445583030536 0x51c42588ff1186 0x3c6c44440d781ae)) (q (w 0x15448941479036 0x80415e86f480ab 0x70e4b288fc837f 0x37840e3c39311ed) (w 0x1c7409684488393 0xa6c1448c6f07ae 0x138431b41cb86ba 0x128c5f641cd96b2))) (q (q (w 0x39423981491256 0x285c25f84e109be 0x128448341e78b7a 0x1b040e48c6e83d3) (w 0x3dea0e4c7250e16 0x2b439d420181ca 0x84e0728f1a8423 0x226c46689951169)) (q (w 0x264c45e4217920a 0x162a10fc90d1146 0x23c3fc42238baa 0x8a61ae8be907ca) (w 0x1e5a116c6411379 0x2244401890b060a 0x222403588ba8463 0x39418282b680d7)))) (q (q (q (w 0x14ec11089928467 0xf6400f80a08443 0x132468b82e90afe 0x15240a289f913a6) (w 0x201c38e87231c96 0xc141ae8f8b1872 0x25243008942803f 0x9063b38e9a847f)) (q (w 0x333200fc4e1003d 0xd6c1f242458782 0x253c1ae8adc84c7 0x1f82137c8d31142) (w 0x66c5a681b50a7e 0xd741f242899186 0x66c1448d008547 0x1ed42f887d88513))) (q (q (w 0x2160428aa6855b 0x373407ac5ad01e9 0xf045bb42b3879a 0x14e403f80f5169e) (w 0x3c6c5b180dd01c6 0x3a4c4a0885709c2 0x11cc51a801d1506 0x1d4c0a482b3154e)) (q (w 0x17c470f407f83f2 0x2a9c0a484430fd2 0x3a4c27988b51282 0x66c03f8a35003a) (w 0xace29f8e1280ff 0x35422583710fb1 0xf3426d8ccd147a 0xade44488bb0fbe))))))) (q (q (q (q (q (q (w 0x333c11c83a90ab5 0x2a9c07288bb115a 0x1b7c15987d88473 0x1f7426d819d01ae) (w 0x11cc072823908aa 0x22245bf82b7154e 0x7e403f88a51176 0xdc406a87ee81af)) (q (w 0x8e626d891912d2 0x1f8c3ed8c8d08bd 0x8e41da84db06e2 0x10f422a844b0d3a) (w 0x1f7c04e8a3d0536 0x39424a423983f2 0x22844a089950536 0x11cc0a4891911a6))) (q (q (w 0xa6c1828f9c8567 0x10e215bca1709c2 0xd646be42c19b66 0x10b415e825318ea) (w 0x1ecc3b580790e4a 0xb0421e84590dfe 0x225441d80dd01c6 0xadc1098f1b1126)) (q (w 0x94e23981490336 0x2314163c4e10425 0x94e15982531116 0x1f7426d82130139) (w 0x8e4553825308aa 0x1a3c03f80d70292 0x35e13a8f2a80ff 0x148a11cc8cd1286)))) (q (q (q (w 0x1c5c35f895d1326 0x94e0a488a104de 0x2822137c1dd19e9 0x250444d891309c2) (w 0xace03f856a84eb 0xb4e4568ccf00ed 0x1d4c51a8e930471 0x2f9407c42e38566)) (q (w 0x13dc1b885bf0a52 0x25c4b087d90ce2 0x136c03b82c50eca 0x189207cc83f115e) (w 0x115439b8b150842 0x22245bf80f9115a 0x3e645288bb117a 0x33c4b489571235))) (q (q (w 0xdc42408b7316b6 0x28f421e844b0a52 0x13cc0a487df09b6 0x10f4513870685cb) (w 0x208451e853b08d6 0x5243ef84db118a 0x5d464542ef91aa 0x13f425c8b730c4e)) (q (w 0x234c177857308aa 0x136c07c82e51116 0x1fc3ef83cd0d02 0x1ad207cc2e30566) (w 0xe6c5dc8ecd044a 0x1c94385896106d6 0x1d9461c81430c92 0x14ec0c48f810ed6))))) (q (q (q (q (w 0x2a9c4568ccf05a6 0x50e45d883f115e 0x5d634a8191100d 0x5d429f859f0fb1) (w 0x50c22a8b870782 0x22f44448b7f01ca 0xacc03f88a51176 0x228a0a1c2e3154e)) (q (w 0x24bc085891b0466 0x5744c94189929e 0x8960a488a107f2 0x14ec03b865d0ec5) (w 0x8ce0a48a171126 0x8cc18280e512ad 0x9d40c4835d044a 0x9d60a484390782))) (q (q (w 0x235446982211189 0x1fc2110c2751116 0x3946b581750a7e 0x87c45186db060a) (w 0x17a42ce4175929e 0x1fe42a182510bba 0x87e1ae889b011e 0x1bc432e85e11bad)) (q (w 0x1b744ab8ab3060a 0xd7410f899301ca 0x18a0bac14902ea 0x14fc3ed821f9332) (w 0x1e7450283750ffa 0x1b7436f8713146e 0x235446988cd1326 0xacc11081751116)))) (q (q (q (w 0x3e40a182e3154e 0x8cc44d417580fe 0x255c20b86e08443 0x6241ae822101ca) (w 0x13844b441898292 0x222c46988c501ca 0x5d421e84550312 0x3e455381430292)) (q (w 0x1fe17182b300fe 0x1fc51a8e931209 0x25845a5866a81f3 0x18942f586970f42) (w 0x19320a1c64106ba 0x1f7c67a8c9709b6 0x1bfc1ef864482eb 0x212c47e84bf1d9a))) (q (q (w 0x1f820c4c90b060a 0x62422a853f1ad6 0x1e2c20d839b06b2 0x1c244fc89d30e3a) (w 0x5d455382311772 0xc1430685a303f2 0x224414d88c31216 0x62603f88ab01f2)) (q (w 0x266c47e42218ad6 0x1f7c1e684db170e 0x1d1c1e0847c8463 0x5c47e8449170e) (w 0x2e6c710801f0282 0x274c1188aa71d7a 0x1c8c36d89f90e92 0x8844868f8b0e3a)))))) (q (q (q (q (q (w 0x3e444883050312 0x23fc45588c31216 0x2a0a00fc07f1096 0x14fc526407f946a) (w 0x1c0de807f01f3 0x1adc0cd855f08b2 0x28d400e8e9f003e 0x23e45af8f728313)) (q (w 0xd458d81c30443 0x157c22c82891dc2 0x1940c4803b0336 0x8c600f81bd000e) (w 0x1640e1835d0459 0x1940cd80351636 0x1f02116c1bd000e 0x161c03687d90a6a))) (q (q (w 0x6d4118822d0be2 0x1164144800700ca 0x62401d819b0abe 0x884469406d803e) (w 0xa24036840d114a 0xec0cd855f08b2 0x7c00380650312 0x8866df812480db)) (q (w 0x20a42b584591506 0x11642f88a4c845b 0x6240de822c8463 0x1c2af806d0462) (w 0x882116c01f0336 0x9d6749822188b2 0x8b42b588c5018a 0x62403688290462)))) (q (q (q (w 0x66c00f80070abe 0x1b603c8452803f 0x31626d87df199d 0x3b920c4c1f90549) (w 0x624440422d803e 0x13843ef8aa68463 0xace30b828989b6 0x62630281890039)) (q (w 0xdca169c01f0461 0xb4c00f889d1eb2 0x2dfc30b88ac85c7 0x2572172c0c51176) (w 0x76c3c186e30aba 0x2dba177c29b0d66 0xbbc1808b6d0a46 0xa3c1eb835906ae))) (q (q (w 0xbbe14d81490b46 0x84c20788ef03cd 0xa6c48c8aa708e6 0x18dc17141e79142) (w 0x14e43aa8c808617 0x1d8403d807901ba 0x285c37f8f1b0136 0x27422287df154e)) (q (w 0xc1437087391076 0xc3617281490b46 0x1284042c0850c2d 0x224a187c7b30f7e) (w 0x2a9c15b80e50ade 0x274c4ae80cf09da 0xe6c38e87230db6 0x66c186830f051e))))) (q (q (q (q (w 0x4c2186c2e50292 0x33c30787f9018e 0x11cc78d82c11662 0x2741c38aa7142e) (w 0xbec18286f10dc2 0x33c5fc430f8292 0xc563ef84ed013a 0xadc10986171125)) (q (w 0xc341878315154e 0x180417281490616 0xade169819b05c6 0x224425083050109) (w 0xadc485890711fa 0xbba042c2d3003e 0x22ec431892b0c02 0xd7c5b742b79142))) (q (q (w 0x1f2c2fd8b7305cb 0x52414d8691056e 0x94e45d88a104a6 0x94c15bc3051941) (w 0x13f414d82e48617 0x2d3a172c7df013a 0x1d540228f730a82 0x1e438e871f01ba)) (q (w 0xd6c59a880700f6 0x23c3d987f9051e 0x2a9c7b481491076 0x1814300830b05ca) (w 0x17ec451428f8292 0xb0412d82291ae6 0x26ac55383c108e6 0x524147845709e6)))) (q (q (q (w 0x7c1718253045a 0x7c380808505a6 0x24540cd802e810b 0x214017c01f037a) (w 0x66c0c4848e8453 0x21411481b5003e 0x378454c8e388313 0x1943d4800f050a)) (q (w 0x3e01d829b000e 0x10e426d83c70445 0x52400784570582 0xec0728b99055a) (w 0x1940cd84730312 0x1c0da81af0372 0x1f82007c229010a 0x8a40078df30be2))) (q (q (w 0x3e0cd8085036a 0x2db436e86690e4d 0x21655382131326 0x3e00f800f1711) (w 0x8b406b856b047d 0x7c380800f003e 0x1074004810881af 0x2601c84ed070e)) (q (w 0x185a01cc6bb0ac5 0x29ea084c893142e 0x263ef83cd0012 0x2d6414b41898336) (w 0x7c48a8189154e 0x8b40a480d7001e 0x6be1c386f08313 0x136c0d786171d31)))))))) (q (q (q (q (q (q (w 0x128474c41af8fbe 0x2a9c15b81090373 0x7c0c48637035e 0x188c0ab410981ae) (w 0x3c00f84f3154e 0x424116814901ae 0x954628839a801f 0x39f44a183550e3a)) (q (w 0x18044ab88070db6 0x328407289930f2e 0x18dc2798aa7056e 0x8b40a48109001e) (w 0x7c38080d7003e 0xbc007c01f1712 0x35e0cd80f0805f 0x10dc04580570811))) (q (q (w 0xbc06b84570a8a 0x2e24007819b1052 0x14dc2b2400f803e 0x1c5c35986bf003f) (w 0xa2c14381c705fa 0x22e17b852e805f 0x228a06bc4eb0a8d 0x3c627089cb1872)) (q (w 0x246c084c0e50df5 0x626072819c82af 0x1fe449a81091025 0x154c62c87fc8213) (w 0x6be2b9851d0aaa 0x88e0cd86ef0abd 0x22e49088570115 0x44c67a80ff03b9)))) (q (q (q (w 0xc140ba40ff8ede 0x2502114c7df013a 0x2184757422d8cea 0x14340904253841a) (w 0x1e5437f866b07be 0x31ba090c4e10ed6 0x272c090872504e2 0x1a144a1835d0c82)) (q (w 0xc44129801d1d26 0x13843b7811305f6 0x4860fc80ff154e 0x5cc51a8e930065) (w 0x2a9c27087530242 0xce11681f901fe 0x94c49782fb02e5 0xcc4908e930d0a))) (q (q (w 0x1d4c3b7811309c2 0x8b40fc80ff154e 0xa94440403380fe 0x2dcc37d894e80ff) (w 0x129c06780ed0d0a 0x44c67a83d303ba 0x30ec10040ed9142 0x5144fc812d057a)) (q (w 0xa6c1cc83d70e3a 0x10542f7803881ff 0x1e943b5857d0d36 0xa1c09287ca8073) (w 0xe42bd41218492 0x1b8c5028761022a 0xa442b286df0db6 0x183409086bb0d66))))) (q (q (q (q (w 0x3944a088631256 0xbf4180894f06ba 0x50407f41219142 0x218c180812107ae) (w 0x1bec4a7835d1142 0x2a9c0728685129e 0x22843048e9301da 0x168c45d89191282)) (q (w 0x3b6007803303f2 0xf341b887c91999 0x452090c9ef0fbe 0x2a9c0728e210436) (w 0x1c2c4e9839b0242 0x1e4c21e8e4b0e4a 0x19bc4b682bf0f2a 0x1a1445e864102f2))) (q (q (w 0x22b4062888916fe 0xcc0fc88af107e 0x3be2092c0ed001e 0x1b6c0f282bd002a) (w 0x2afc38e82370476 0x4ba00ac13b0732 0x244c44d84e101ca 0x3a6c09a86fe825f)) (q (w 0x79607281890eca 0x7c210dc685001d 0x2d1c5d9876507b6 0x18340a1843d0dfe) (w 0x4c20f8c4e10c82 0x20f405e81f1019e 0x3c404e81130b46 0x228c0b687f906ba)))) (q (q (q (w 0x226c7498d5509c2 0xbec37886e1060a 0xcc0928229154e 0x86c0fc80ed001e) (w 0x5cc0f288a281e3 0x55c449413189c2 0x2a9c10d80f10262 0x7e407681250452)) (q (w 0x842076c00f0066 0xc1409780f18c02 0x22045538d551e4e 0x3b465089751dca) (w 0x3c08981f90066 0x2c0c33a8d428067 0x66c6a189a508b2 0x350c0de8e2b0066))) (q (q (w 0x3aa019c19b0066 0x3b646680eb8c12 0x5d42538fa316e5 0x49644588d30226) (w 0x3a6c1b18e450a8d 0xf64389876115ba 0x28244b486dd0db6 0x138409d8f431df2)) (q (w 0x4b42b0412f81ca 0xa6c2bd806f0ec2 0x1bc29a819280df 0x13841aa83650d66) (w 0xc2417f830702b2 0x231c09787fd017a 0xf7c18d406f9086 0x345c26481450032)))))) (q (q (q (w 0x15243358b9b0dfe 0x1e3436e87630e96 0x138414d8c111396 0x2dca05ec64101ca) (w 0x1a2444588d300de 0x1a1446a8641017a 0x21140928aa709c2 0x222c14d8e931aaa)) (q (w 0x3c08981f901da 0x234c45288c71086 0x1be01988c5119a 0x2694075868504e9) (w 0x3c0cd806f1bee 0x233474b8033119a 0x172400740338066 0x1ec0ec40338066))) (q (q (w 0x8dc11d80150522 0x182414c82950602 0xd6c05787971012 0x58a00ac0e50276) (w 0x9044fb876b0bbe 0x2e6a037c35d1d36 0x88a05ec0e500be 0x2d8440540eb8aa2)) (q (w 0x250c1898172825b 0x182469c88b51282 0x28d400e8e630926 0x24042d28ae509b6) (w 0x3b4019800f0436 0x3ac03f40ed8462 0x3c01981f901da 0x3fc00f0b92)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121520014421336178),(3,1761313),(4,72544072581565982023532702),(5,98967590600843),(6,98967590600851),(7,9150625511933514039327),(8,12952879201),(9,11053721301619393815416615307103829986468274839574),(10,1248987388588074614052579228117423105622925341),(13,14362787926),(14,1425454),(15,7890565455356656166736593024065546),(16,139104395567159),(18,1728663),(21,118210050777247),(23,86062899969516624201809365889015948418143135778086922),(24,1035951072483721249),(25,9150625515232048922655),(26,8265006138415519318049),(27,13758505096),(28,39461938150166757315176349699717342854711643226144),(29,12214255649),(30,72543850833281343355224119),(31,986407080079573098),(32,8265123215508995792923),(33,136905372737756),(34,567608602161276513951392656056229189337105),(35,1373279148574574851845795863720805445308424411847330045974),(36,32040223802814887383883816),(38,1414163272303001611),(39,1728671),(40,8855450546118566215735),(41,1080949682139832351),(42,136904231624810),(44,9298167925029865488417),(47,10588867995857487921174),(48,1035928528602734689),(49,12618117929805699014681),(50,14362001441),(51,67706487500997274711064609),(52,8265006138415385100321),(53,5030592244737567328732507689680954),(54,16617317571327355649384538369299767313),(55,11419330891918729920039061796979641835655765868576),(56,15101255837),(57,9150566931048664883227),(58,66498447197157976588845200),(59,12987070831177367224352),(63,9150625497639460200479),(64,1697253587065287819270),(65,41875347376096720800587234044216475670),(66,291312613089681639774820795995570206662682),(67,9335047882586253582369),(68,136904701567129),(69,309517049934652081046535880710),(71,123707273224246),(73,309515236545769524621889232925),(74,306290355464649167980447840779882201350169),(75,164713282907300581937537245383196120678425),(76,58654213782778251633642296189116481565),(77,19109802627395240610011181250072821792),(78,14564114486),(79,6509830169),(80,2028471242300489109506482273075206),(81,711654513233231905),(82,1396217593001820198),(83,9187514493733734596722),(85,102266997989527),(86,131956093378672),(87,29318849468124207614500886),(88,16644882552),(89,284745856257174233466464870422),(92,3166841946426044148029137236295895989476368410),(93,127006546452652),(94,29319698144455136666443802),(95,64470093344386203849759068954793607185),(97,544758000112440531846423511178),(98,9150625515231645474874),(100,299616250035522591037837475895),(101,11678236816),(102,9187514494833447551090),(104,1393949039022681677936019624959045249339228186),(105,1966310),(107,123314898163171308824371229),(111,767579045237236939775961128998),(117,72846304040973787155669023),(120,1080984316354281579),(122,132504440127519),(123,7114334241),(124,9150670551779555016861),(126,11474816119501614219289),(127,86062534449152447851824828839845156601116689093091346),(128,72845824380577579642626200),(129,9150593986731289845789),(131,131956496031856),(132,343045835615960123479830018270087063265308),(133,9298276029016866521177),(134,963870386419859607),(136,1121516168412733555),(137,1794187),(138,67797768039999964398932169738355474454),(139,6715331001493094449206),(140,71783423479384008735369059903935291414),(142,16711950493),(143,1085473625618751534),(144,2576043722081961118934479338857560115780182047),(146,337598494028316098350829394120240880156731),(147,1139543211977146471),(148,11806749408842458857489),(149,1117019166458962054),(150,1013430326641115164),(154,2332717292898298866860227270467606),(155,36574286156377732552253472),(158,7651278938),(161,596749967690404270428587040827),(163,30908242691770971038228546022875070486),(165,9335174030109896605854),(166,1433759),(170,120407194837142),(173,6899870500373311791134),(174,86745039725303814443991066),(175,707150362641645626),(176,7932816104309470052406),(181,102815948431406),(182,309521584070576445756839034909),(183,15503532078),(184,15101231313),(185,309521584070535900715809177632),(186,571996610391298864027663794231),(188,309521584070535900715876286496),(189,20771641890459601515178760084308377632),(191,75264635128894884081246356),(192,9664471073),(193,284753715345052498620337020950),(194,139104932905062),(195,214036185039945394703035726201010019436605648744423446),(196,1042382087327481035551121268767),(197,309514329630174497402702463008),(198,2497980224020006716282850654372152990708989977),(199,537320987417808517285672173590),(200,1135012671697158205),(202,19915034025688833434291163847892609296730515775510),(204,466907452863312341471472753933402264248342),(206,1042382087327481035551121268758),(207,11745353866),(208,16980517069),(209,41875103893066900871162440650368221206),(215,37389020336248933952370309821897105430),(219,87421711753262),(220,67704310519439662506237984),(221,9298244486775166017692),(223,252553672137058329290067755014),(224,11806208973589176360985),(225,8265123232001669980187),(227,52174531574135881825906638357912756270),(228,589389831027239135962893374267281216110614),(229,37361029557394780168056576227783341733437218488351),(230,74962256262186360202010711),(232,4422102624257213091369524367876211),(233,1008911880117485601),(235,262473513392659557448776220682),(237,4125806661722910743014263376384913609589063714),(238,91819019944070),(239,7626810007714493832351594782195768),(240,1121499123901980838),(241,124804368777350),(243,1520403213154090195655481592596785783224400341759372296223),(244,4868318083307114444611828096360480),(245,871585958248666644077842006032),(247,1941675),(250,981904030141407347),(251,11610972206),(252,1859699),(255,93465401024551),(256,93695994163116321102151711),(260,874040981626041832441477595162),(261,12550856839),(265,284753715345052498620269723679),(266,1139547611097399479),(267,5801308946536808517059803033034783),(268,616559127075475008566062153874),(269,9335169521011100434463),(271,12618509761666118770713),(272,9298244480727113769105),(274,188591443028341265815401741608677431139017603959488543),(275,16175030477),(276,571996610391573586907226447931),(281,2765597333179099025725408398248082840494538783),(284,5111739206453562119786481041276959),(286,623997044324473749823011897524),(287,16913399932),(290,571996606923162335193107718166),(291,102266125508746),(295,1013429227599626264),(296,72845455040316057116434461),(299,69819930712773014048923673),(300,114859537981668596111482906),(303,16174997705),(305,299616248522718419313334919194),(307,71636972226331059042861204),(308,37783396492984790827851801),(311,8523413693776897589382),(313,8855301933377975492641),(316,129362183930170934248792090),(319,14228750536),(322,16980385945),(324,1040433776624935001),(334,58034306113266904227463232),(335,143617366974359995321851920390),(336,284755831075917288663650066470),(337,309521584070432314625576140826),(339,968375087236817043),(340,9187564036076602826866),(343,8855446079355061403737),(344,100617327632498),(345,571984517665078793186300067872),(346,284745856257169717222252421142),(348,16980508762),(351,36574286124867380446691360),(352,7674255410613614952474),(354,4612122915974116999197),(355,2454456317570696583682623694700575),(356,37783174906860529969782809),(358,76171477306276167078772936),(359,9298276038363923882136),(360,1121530463137489065),(363,75264192533143952200892568),(364,1974473),(366,1035949424625729650),(375,11601224276475768768470177866736542921750614166983051638464529),(376,69520097636387948424413318),(377,139103322218696),(378,9187564043225508806808),(379,1841990940500246534),(380,16711606407),(396,1562782060006227994),(401,1581239),(410,1121498023584948377),(412,4868238865723254535751849076211744),(414,9150409306712719835270),(416,36572035410388216220696601),(421,8265123232005697019962),(431,1013393482733314071),(436,846816881224440323224990384150),(442,940939013525403961419945697309),(444,9187564039927309664456),(449,106114617417881),(451,15503909017),(452,6369444191265950461862153529212954),(453,792349332072929274772731658272),(454,6862900447730471485473),(458,68462949890891963628448042178331508792),(467,8080574727574888022163),(470,103674281299413228520480793),(471,130872676851656352961331255),(472,15101288664),(474,299616248301339463385859964953),(478,1116978477548183583),(481,37783396492999085485940824),(484,1117024664151597271),(489,1040455773166362759),(491,284745856294081232413839851546),(494,10201473048),(498,299616248522722925113529073690),(499,127243279833567804797796360),(502,5132066196709777698117437411999896),(504,1139547611366039761),(507,72543851076488919922901025),(508,9298276029017134923869),(515,9298023791699646570557),(517,127001311109159),(523,309514329630138465305336471574),(525,11806461178467179749408),(531,252569993078376515249381892130),(533,1040434328931033134),(535,9150666051479267770566),(538,76170591286023999340290080),(543,104580053358461655569883162),(547,138554640228521),(552,7708108006276379231926934898696224),(557,9335174030110903509197),(560,13873000950870357991480),(562,14564360390),(564,72544072581561033482879120),(570,309504657079788835163043348512),(571,11437526309087280939033),(572,15385102504420222361626),(573,10670530583),(576,118211795902578),(578,120410819158130),(580,117112149532786),(581,136904298930380),(583,72543851076488917170790424),(584,1035928531354198113),(585,123709622419609),(587,981902926334189683),(588,136905372631244),(591,6862900449929494741025),(592,36574175444400187866800160),(593,14315123814493904920648),(595,1040451924875460755),(596,103915929854120),(598,136903762043084),(599,8080651302515938771098),(605,1121523863517569138),(607,9150593986729276547159),(610,136903761952921),(614,136904298930385),(615,139103053611165),(616,14429634695),(620,1139547611097391308),(630,15503909014),(632,326709456805972643791691455264168085807130),(633,15503990999),(636,139103657795805),(643,65894353244757831045054616),(649,67706930159792552986853409),(652,1044962122311000233),(653,66497856833785376934101131),(660,16174973137),(662,123709756252313),(667,14351814606019314769930),(671,132506251927705),(677,4868318102953192130084776423186457),(679,98967791960232),(680,1085494518890602715),(684,136904298963101),(686,14351814606019314769937),(687,8892195421527541555231),(690,963203790936997240536834424849),(691,27506087995559712257204246),(692,98967590625448),(693,2072690),(695,12987016787981636984849),(696,16711999703),(700,139104395829448),(711,1884387),(712,8855139778499468075025),(715,277331515939561726010775109666),(720,2398346975798534291481),(722,123709890977992),(736,299610809168213914324107051039),(740,1794162),(741,139103322169548),(743,1121523315976298665),(745,86446239720617418101612566),(746,123709890822301),(748,1117024664621220008),(749,15503802503),(752,15100780697),(753,118209782112370),(760,15100747921),(764,1121528812595183789),(767,76171514199764863985188979),(777,37783101264017565484982304),(781,15101296793),(782,100617394970796),(788,98967590600871),(789,1139547610359275729),(791,16174940335),(793,1008911880251703329),(795,16643981425),(796,1008892088638775327),(797,1080963976730959895),(798,1099002567986659442),(807,16980582625),(808,136905641074802),(810,134704470073458),(814,126035128862779262621941786),(815,1135043461982355571),(817,1085495068377948360),(822,312071160099040055815785258366232608255925964108963857),(828,127008291586193),(837,1532018),(839,138553096355955),(841,517287690242628605853346771535619414253600),(842,981886983817388059),(844,15101305040),(846,1040455773166420142),(850,9187564043223227007144),(851,123709823844564),(852,1966127),(854,106115355795602),(855,126458200146054),(856,16643981359),(857,14315123789751604543522),(860,842272646657892496),(862,3449143),(863,3514655),(864,3547451),(865,11843201539279130345503),(871,3514649),(872,3547417),(873,1121528813467689177),(874,8855256894083166822423),(875,3514653),(876,3547421),(877,3383583),(880,9150593972441799458873),(881,3547423),(883,123709018407069),(884,123709756219537),(885,7084391982655930638369),(886,136905372786903),(887,132506252443793),(889,1117025214377279656),(891,277330306866150144393750085666),(892,132506655137967),(893,309519768837001462063827255318),(895,12987052816778589241376),(896,16107913306),(897,136905372737693),(899,29319845686869884500394006),(901,3547447),(904,3383611),(905,3416379),(906,100615985537088),(908,14020088512500852293692),(909,711649014735487006),(914,3547457),(916,126456051449903),(917,15101264029),(919,8117508746471296704656),(922,1035908187906162790),(925,1080944184179867760),(926,136904701649111),(929,132506655056022),(930,11745353881),(932,3383639),(934,284755528881373903497283764246),(935,3514711),(938,3383643),(939,12953444509),(942,123158255755360),(943,1116972981198831736),(948,80273610948714),(950,7896143322233626288267),(953,8338887703498350567538),(955,132506654998695),(956,72846304000421596683501674),(957,3383667),(958,3416435),(959,1135044011470151855),(960,123152953507930),(963,963870386419859479),(974,3416445),(980,864778000075456545),(982,544758000112580153331147808912),(983,284753715308100461477128036381),(984,136904298659993),(989,136902151209141),(992,299616249518986732075724759071),(1000,94905288935630121780789279),(1001,477879613958434222971333853206),(1006,1139537714419007696),(1007,15503917271),(1010,1040449723167924358),(1018,240188176272882659873069162527),(1019,27808651550416138681237526),(1023,1085491219953025224),(1027,19647258430245742634549270),(1031,284753715308082447079826571286),(1044,105563720744993),(1045,8486511197880870289497),(1051,1121523315305160857),(1056,837749804301860922),(1058,864771402066083904),(1059,14631354539),(1063,1008886590141939808),(1066,136904701657289),(1079,8264920551324593168415),(1084,12618090910408166268950),(1086,127558852329607),(1087,76171514109684623221391475),(1088,1966254),(1091,12618090910408166268998),(1103,8486367044206531452959),(1112,711652309847171095),(1116,1035927981128728622),(1120,2535585955985303265378411156332566),(1128,8486484176286260748422),(1142,16108011567),(1148,859166961513258265664530341919),(1152,132506655137993),(1172,9298280537014675341427),(1174,9187564043225643262066),(1179,16175079569),(1183,828762947421626482),(1186,8523233532200489115763),(1195,309512515282083774287235506198),(1196,114359478132871),(1197,9150621011629736509529),(1198,10551947470165694996502),(1199,13758972049),(1200,3449209),(1201,69521130730605173451858054),(1206,36574286124865180886564896),(1208,8486484160886587252763),(1210,9150666051479267893363),(1211,2892091),(1213,106390084357094681826557981),(1215,614471),(1220,1679558),(1224,8523413693778843918487),(1225,86441553801713007995387935),(1227,8855301948774091194429),(1231,1302675),(1232,10671562887),(1234,1008911880251637793),(1235,896295497529737232),(1239,118209782210714),(1240,11437526296992653131814),(1243,37783211994006760236449824),(1250,309514328670813196232205615135),(1254,16175079640),(1257,3514721),(1259,29319845686888028321480733),(1261,37782916774043986778521632),(1262,37783211917454912755327005),(1263,29319845736440270149992480),(1264,12802558334100885135386),(1265,2580767),(1266,1134987379708313724),(1267,6862904954082770862138),(1276,3383607),(1278,215421213946507966182341214239),(1279,19647073926779507122053142),(1280,2810167),(1282,3449175),(1284,26599578080272879938953242),(1286,2547999),(1288,16980123821),(1289,123709823778905),(1291,9150593984536427307062),(1294,1013409981985161270),(1296,87421711753363),(1300,824241204979908742),(1301,14429905055),(1303,50478224155869445255217178),(1304,120407194779795),(1305,74959267578856266007511130),(1307,3416411),(1310,15503909072),(1312,12765664863547799822362),(1313,9335174030110903435433),(1315,139104395854029),(1317,1843405),(1318,1117016417009008792),(1319,86441553801710807428620317),(1320,16107421726),(1322,36574249186331140179812377),(1323,1134992872366907451),(1325,1135044011470151851),(1327,9150287690829337698363),(1328,124528251687765581851271193),(1329,12550791307),(1330,3579078226246335963158),(1332,972895731307700371),(1334,12953542813),(1336,12282355881),(1338,842274297670213779),(1344,15033172015),(1345,15033811040),(1346,1135030266030686301),(1348,15503851655),(1349,94905289007702009469853725),(1352,8855121781696299016225),(1355,37783211921949166198521888),(1359,6863017558368448749683),(1363,14362820694),(1369,1116998267818156087),(1370,13651153631026661179442),(1372,132505111281839),(1373,4464580488031405129753),(1374,1116976274834137143),(1377,309514329630174497402702397472),(1380,100615985512595),(1383,1589837195895308344),(1385,9150449851754554531870),(1388,19647258430258388293386262),(1390,11585073225236054728730),(1394,132506252443864),(1395,1396207697464320022),(1396,616564265231213465769741877280),(1398,15503990985),(1399,76171514199764864320585902),(1404,11745353867),(1409,132505111281771),(1411,119860459257994),(1413,9298280541962477576307),(1415,13959913611),(1417,14020088505352482938909),(1420,1581237),(1426,10671579283),(1431,1292586425544015904),(1432,29319808829438023770046493),(1435,27808651491856696322809878),(1439,9187564043226246914162),(1441,136905372786896),(1448,393702715667657787947958591520),(1450,10551803340134145040406),(1452,9150666047630171045977),(1457,29319845736440270149648410),(1458,41210611604508805926315721856813498400),(1459,1134992875118633051),(1460,14698143901),(1461,1103505618395398300),(1463,16926990841650492131721238),(1465,1116998272919207993),(1469,846816880043695580120248672326),(1470,16175079626),(1471,9150449853955188408377),(1472,10671595659),(1473,1040449724308774976),(1476,16107700288),(1483,1121520017039089872),(1485,10551929453568162258970),(1491,1121523315976364201),(1492,127008761045127),(1493,1121530463808970968),(1494,663627),(1497,36574286156395326617550880),(1499,1121530461929537689),(1500,11437373169657520209951),(1501,73752592536779443454320793),(1502,12282224793),(1505,433308333595606010291254722586),(1506,1585381974309797920),(1508,15200680102428179562528),(1509,309521584070549423609117614102),(1512,15101296785),(1513,123708816728209),(1514,14429708423),(1515,139104932995265),(1517,127000640020519),(1521,299616249703454172813558284317),(1524,37783396492986989851140125),(1525,11806479223652350337056),(1527,8855419042361449373723),(1528,1035945575999668358),(1530,15436873824),(1537,12282224775),(1542,15906504909),(1543,12953542829),(1544,126035128903319903525101618),(1556,114859759342597481028821024),(1557,453134114898949621847144275996),(1561,11806208973589042167833),(1562,15436529718),(1563,12953395353),(1564,299610809352780439751368302624),(1568,1558296054712647751),(1573,1441253589946695712),(1574,5050916748228279694518374927663136),(1579,75264524642109965081100456),(1580,37781108803955435071840278),(1584,139101174407321),(1586,16711688345),(1589,11806479192865622130720),(1590,1777865),(1591,11806479192865622065184),(1592,1139547610493149365),(1594,11806461178465904492561),(1595,12618009843414642122777),(1598,128108608643247),(1602,1581117),(1603,5050916748228279694518374927654944),(1609,12214255663),(1611,127558852821207),(1612,13872514559911175979096),(1613,16175136913),(1614,123705729622155),(1615,136905372598473),(1616,16107618358),(1619,13288857739),(1621,120407194804371),(1622,12215238710),(1628,1049465169229701254),(1629,127005338452137),(1633,284752808613717738307371589654),(1634,3087360039),(1635,711654512695975969),(1636,5050894460773731803735194545209366),(1640,284755528844466903999347687453),(1643,8486340043504388104326),(1644,14631354506),(1649,96217066455174),(1650,13960077451),(1651,8523413693779313803398),(1652,87421711728779),(1658,127008761372838),(1661,11437499272096421175334),(1662,1040449725651288166),(1665,284752808613717738307371589657),(1666,963870386017198219),(1668,1121528813870399654),(1669,1085493968396435590),(1672,121510666264714),(1673,1035947225669755014),(1682,810742502202261534),(1684,138554640236716),(1688,12416573609),(1690,8264857502583775559738),(1692,10200932376),(1699,136902151200949),(1701,702640713820807199),(1705,16711688361),(1706,15503581319),(1711,136905372827879),(1712,15436333086),(1713,136905372598441),(1714,15101149329),(1716,9335174027362191507637),(1719,10603585566),(1720,34760011924705551143452694),(1723,132506655138007),(1724,1117015863091470423),(1725,1117015867252736089),(1727,986380138286637190),(1728,1008889886528970839),(1731,7121294485151041167390),(1732,963853891262038105),(1733,34760233285634986286137366),(1734,15637799081),(1736,138555177181353),(1741,126458401448087),(1746,986380138286596230),(1748,864778000343957537),(1750,100615985537171),(1751,1035947775425069190),(1756,12953444525),(1757,120407731724422),(1760,824254949747777674),(1776,11437499272096421175318),(1779,98967590600810),(1781,80273610948655),(1783,1884207),(1784,1884334),(1787,1008911880251736097),(1788,12482723887),(1789,15436562490),(1790,8043618185727237677083),(1791,8043492068451037167649),(1792,1035927981598769286),(1796,10588994101595125514272),(1799,102266326843527),(1800,15637749806),(1803,571996609764109550677863374870),(1804,86446239585456102966550550),(1806,1035926881885814886),(1809,10551803352778528759833),(1810,71946777714159531832689697108019986472),(1812,968367938397724810),(1814,16107962464),(1815,710595718614070529746301829142),(1816,5111721883152100232445456947511441),(1819,8486213926217247629345),(1822,1392686),(1829,849264650346164774728439889952),(1832,126458199761035),(1833,1121530463808970936),(1839,119857975738503),(1843,15436791894),(1848,136905372786913),(1849,9298010295746184994972),(1851,104577839258251313914986555),(1854,16107405340),(1855,136347495153691),(1857,16912449583),(1860,1359918),(1863,12765583798204147130397),(1864,1425511),(1865,1425515),(1866,1121528813870096557),(1867,131954281111616),(1868,15033311328),(1869,12987052816778924843040),(1871,12885426223),(1872,309519770017737215563647942678),(1879,828762946549137542),(1885,1121528813870317752),(1899,138554640236733),(1900,1135026959979126877),(1902,16175079632),(1904,16980517089),(1906,16107651130),(1908,132506721984685),(1909,12765628834200420605963),(1913,9664061471),(1920,8855301930079440609313),(1924,9150566947541339070491),(1925,9298239962829606887517),(1927,842269349062525062),(1929,1008923974476578905),(1931,12282224787),(1938,1974497),(1939,16644964472),(1940,131956832206944),(1941,15503646766),(1942,16913318012),(1948,15436316700),(1949,15436824666),(1950,106115221528733),(1955,981871590654828571),(1956,139104932995288),(1958,131956831944768),(1959,8265006138415116664865),(1963,8855446047466539458593),(1964,9150666030035837517881),(1967,8486367051903113371681),(1971,15436611648),(1975,1400667868462891030),(1976,15827824379233628250182),(1979,7084369463005371957271),(1980,139103322177693),(1984,36574286124867380379582496),(1987,8043483027159472398353),(1988,871585958027008451779867836448),(1989,96718677800160054364004384),(1993,986393883255758912),(1995,26297162157928486757777430),(2003,114359880827019),(2006,104576326557677776622018591),(2008,12282028078),(2009,15436283928),(2012,16175079499),(2013,15436537991),(2016,1035919732711039073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7c3ec86d1030d 0x624072853f0f2a 0x2a9c0c8836d0cde 0x22f409081790c82) (w 0x147441f88bb16fe 0x27426d845503f2 0x86c48085a515ca 0x3b603f8033001e)) (q (w 0x4865b9835f15b1 0x4241e0813b1411 0x13f42018aa70866 0x11540c881210926) (w 0x274076829b09b6 0x86c48085a515ca 0x42603f8033001e 0x27e44a78a610fe1))) (q (q (w 0x2dcc1af82e70df6 0x3b414d81090a7e 0x169457284db013a 0xcc00784551202) (w 0x3282076c07f0436 0x3b92084c0ed00fe 0xc1431b412181da 0x1bec11f412f9eb2)) (q (w 0x4240728121025e 0x7e40768975154e 0x3c2e4821b00fe 0x3b9409d8e7c81db) (w 0x330a084c191100e 0x14fc26d8b73048a 0x3a5c07281f915ca 0x3940d78c590ffa)))) (q (q (q (w 0x35544228125154e 0x86c46a8609003a 0x44c01981f90536 0x233446988a5001e) (w 0x172403f80ed1116 0x1c741ca40ed801e 0x27e4320835d0f3a 0x3b946f0823f0e0a)) (q (w 0x6d4097848f0c6e 0x1c03280e50336 0x1a14075807f0076 0x2e24007803301da) (w 0x3b4019800f01d6 0x17845e887a88067 0x3c01985c880ff 0x241473b8912801f))) (q (q (w 0x3ae0078dfa8067 0x182076c00f0161 0x3c07680619f76 0x4860078bf5186a) (w 0x1f1406484eb00d9 0x10dc21e84590fea 0x248414d830516de 0x122036c14910ae)) (q (w 0x1c444d8834903fa 0x31c0cb404993f2 0x102413f805700b6 0x15e12f8579099e) (w 0xd541da87e900da 0x1c8202dc14907ca 0xb463a85c307ce 0x14dc25186b309d6))))) (q (q (q (q (w 0xf043fa89a700f2 0x10dc21d843d08b2 0x1f9c48e885300ae 0xed4163805b0c0e) (w 0xd5414d830516de 0xd6c79c835906ae 0xb679d814907ca 0x1c7429b8c750d65)) (q (w 0x11643e280490096 0x248442b8933086e 0xf941ac83570536 0x31d2024c3fd0292) (w 0x1c4435980810e3a 0x247442983490a6e 0x12430385e907fe 0xd6407080db005a))) (q (q (w 0xf945b78aa706ae 0x3cec6f78149058e 0xa6c00780ed060a 0x3c5fa80eb0242) (w 0x1c441c4402d8d0a 0xb4069404993f2 0x136c21f402d801e 0x3c0168f2c80af)) (q (w 0x16e248801c805b 0xf8c0708c110115 0x2a5c38f81450282 0xa8c09b81730df6) (w 0x30d414d83051f16 0xd74076864100c2 0x2fd40078dfb005a 0x1e40eb402d801e)))) (q (q (q (w 0x22e2f589b680db 0x1bca063ca130285 0x115400e86271b1a 0xb400780ed9bde) (w 0x3c7b3800f01a6 0x4861fe8d64805b 0x49622a82d90599 0x3c796802d0ad5)) (q (w 0x1d5406780568263 0xc1438e89570316 0x14ec0308c351f16 0x2c479d8bf50292) (w 0x15e0758131001e 0x14ec0308c391869 0x2a9c0588f3b17ea 0x4c41ae800f00ae))) (q (q (w 0x3ee4128405781d6 0x1a44092805680c3 0x3c069800f0262 0x2cda016c02d0b92) (w 0x15e29d8417175a 0xb6007802d1ecd 0x2344ac89630871 0x18cc4d28f2908b2)) (q (w 0x6f4003800f0336 0x17c471b40eb805a 0x1faa098c19b113e 0x157a09bc7a9126e) (w 0xfdc0a1c19b0be2 0x3ac0988603026e 0xb40da800f0336 0x2347e088c481d7)))))) (q (q (q (q (q (w 0x116400e827d1dba 0x232c7a6860b0abe 0x3c01680eb11a6 0x195c13f402d8336) (w 0xc04146839a811b 0x4c618e82a681d7 0x4de2be80cf0411 0x2c2a0abc7630af9)) (q (w 0xc9454f416389fe 0x18fc0458d5e82f3 0x3aec5d5835d05f6 0x215a045c09d1146) (w 0x7540df41878c02 0x1d7400e4189843a 0x2844630854e8327 0x6241754197986e))) (q (q (w 0x62614d8de10282 0x6be09d854d0e0d 0xec20dac1e304dd 0x13d467e41bf89b6) (w 0x2eda0ecc5a30fbe 0xbec56741e38ca2 0x18841cf86ff0b7e 0x91c130825d087a)) (q (w 0x3284749827b1572 0x228450b83231136 0x15cc55381130646 0x14d432f8bba83cb) (w 0x20440f984db1af2 0x15fc2be84870d0a 0x274c09d82470dfe 0x1f4c13d843d0a52)))) (q (q (q (w 0x2b41008ab90e12 0x355413e8ce303f6 0xc8c0088e930c02 0x79407285730226) (w 0x24043ff41e5954e 0xc8c449809d1942 0x7f63ae8a8283e3 0x220474984550259)) (q (w 0x113c22a842e825b 0x1d3c26483c10872 0x9f40fd82010e12 0x7c40728b55025a) (w 0x1322096c1fd03f2 0x1af450282010816 0x7c4072812d0dbe 0x7f40df81e5154e))) (q (q (w 0x6fc489412d83ca 0x4b42e441bf8022 0x16fc3208bb2825b 0x10f43428621117a) (w 0x9ec3bb824704c2 0x3b9408984e104fa 0x22b20f2c8b51d26 0x3b940f281f19e4a)) (q (w 0x4b445d85c9154e 0x44c25381b4825b 0x1ddc5e2875c836b 0x1f7c26d89d309e6) (w 0x22ec64c88bc83cb 0x1e4c38482eb0536 0x1a140da80cf03ca 0x7ec2df869d07a6))))) (q (q (q (q (w 0x7e41e48cf5192e 0x4b43ef809d09b6 0x15ba096c5c90646 0x624040870913a6) (w 0xbaa040c141028a 0x5e00b80191ede 0x251a00cc3231941 0x2e6a0a0c907058e)) (q (w 0x5c425805f0102 0x5e14d80e50426 0x5c25f84e103cd 0x640a086010c0a) (w 0x5e2b98323154e 0x168c00b81f912e9 0xf0c45e4017825a 0x5e00b8ee480bf))) (q (q (w 0x8fc0e68e091325 0x2cba040c5730e02 0x5062b985d3150a 0x1f8400983c11c2d) (w 0x3c240a4884b11fe 0x15ac040401381ca 0x5c0968aa70032 0x4b40cd83230012)) (q (w 0x1eb2004cee50ae6 0x112c22c8a11070a 0x1fe416088a30a52 0x2d8c59885350a76) (w 0x37f40a384730f0e 0xc8c4448a171122 0x5e55385730336 0xe0c3f08309008d)))) (q (q (q (w 0x3c2434a814909c2 0x3942b983230fa6 0x11e74980108033 0x4b400480170032) (w 0x2c0c45a4019954e 0x1d243b0857f087a 0x6445580c510f2 0xc8c553801701ca)) (q (w 0x5e0048573025a 0xdfc38580a5073d 0x842bf86290ed6 0x28f40fd843d0d1e) (w 0x7e464b8cf5045e 0xc8c3ef809d09b6 0xc8c3ef809d0536 0x6600b8009025a))) (q (q (w 0xe0c3ec8309012d 0x1d0c0678a650ff6 0x20fc45d88ab008e 0x136c04e8019115e) (w 0x4b419180170fbe 0x321411940178012 0x22442b580111146 0x5c2b9812d0646)) (q (w 0x2f463e80128033 0x4b40a08383059e 0x5c023856b01ca 0xe0c52f40138012) (w 0x13846bc810b044a 0x15ac0088013097e 0x4b41918019008e 0x4e55380170ae6))))))) (q (q (q (q (q (q (w 0xe0c3ec81950319 0x1ac07288b51d26 0x22ec4558889018a 0x66c1918aa70026) (w 0x4e00b8573025a 0x33c0a083830201 0x136c023856b0e86 0x2400b80130fbe)) (q (w 0x27344494009825a 0x32a009c323013a 0x5241a08d390be2 0x22d44a089050536) (w 0x66c749801d1506 0x2409688810026 0x5e22a80f88027 0x38bc20883070b2d))) (q (q (w 0x2c4c59b8259052a 0x250c5b38c5906ce 0x1e74389814910ae 0x3944c9880b0dba) (w 0x250445a8aa7002e 0xf3407a4019920a 0x1814541856b0032 0x4c44d8881003a)) (q (w 0xc8c09680091d26 0x1f5c5f48a1c8027 0x2a9c04a87f908e6 0x224c44887df011e) (w 0xe4404e88891142 0xa6c04240198646 0x3b94793814912ea 0x462023c70103f2)))) (q (q (q (w 0x139c1848de10e16 0x316440185e10fc2 0x1ae072829b121a 0x4b400480470031) (w 0x3b8403540478336 0x1f4c78481c30292 0x35dc47e406b81ca 0x1f4c06787428103)) (q (w 0x1ac55380810292 0x66c09680090032 0x2402381f1008e 0x11e00481fc8033) (w 0x1f12035c7570025 0xdd459b80818242 0x66c73e866d0a86 0x28dc389870104d6))) (q (q (w 0x25636e80858f3a 0x1c0411f899300d6 0x15ac553804701ca 0xc8c0968ca10026) (w 0x25471140478032 0x13f473e835f049e 0x1f7c3ae823f00e2 0x3284009856b008e)) (q (w 0x64191812d0012 0x1be43ae40199dca 0x2600480130032 0x220402a8d5501e1) (w 0x3162009c1130012 0x169473e861b06be 0x328411f829b023a 0x4c57686851dca))))) (q (q (q (q (w 0x1f4a009c0090646 0x180427887eb01aa 0x1547728ca10292 0x2419180130e02) (w 0x52407287d28033 0x4c19187011942 0x2400c873d154e 0x1dfc57740139dca)) (q (w 0x665eb832303f2 0x1d72009c0090026 0x474042404780ae 0x18ec4c986dd008e) (w 0x3b942e487010336 0x15ac11f83231942 0x11e00980091102 0x240238571154d))) (q (q (w 0x111c59f8de6808f 0x12ec5eb8e9300aa 0x2f5c009877f0b8e 0x161a004c009008e) (w 0x4e1d885a5099a 0x3dc30080ad19c5 0x24089875d1aaa 0x95c3f440479102)) (q (w 0x1ba43f440558a5a 0x15473e8d4b0356 0x355401e8601037e 0xec00380651e4e) (w 0x11c08988810646 0x2154009403d8012 0xf602381f9007a 0x23e429385e51b15)))) (q (q (q (w 0x52423980f7039a 0x394380875d1e4e 0xec14d800700ca 0x65c02f40478646) (w 0x31445b88ad071a 0x66c02388bb1156 0x11e01e88810012 0xcc4195886f0a9d)) (q (w 0xe4402383a50666 0x1a62023c8810012 0x39f202acbd108ae 0x37fc3de85e1035a) (w 0x179c0eb405f8336 0x12c10e82c3049a 0x378456e83491f5a 0x164c38586c1146e))) (q (q (w 0x21e46c587510e96 0x19407284db031e 0x52401d829b000e 0x14d43e083bc8097) (w 0x19402585850e56 0x9ac191803b000e 0x1f642f087fa80d7 0x2563da81b3035a)) (q (w 0x25401e806b00bd 0x24023888100aa 0x1ef408e8f8680bf 0x28c199887e80d7) (w 0x12c2c2872b010e 0x15404a805f00d6 0x2204135803d008e 0xf600483230336)))))) (q (q (q (q (q (w 0x11e74980f71505 0x77c408404b8012 0x3ba474a83810b7e 0x8d465d854f0042) (w 0x1c4c56e83430276 0x37841d787050f2a 0xe8c58c82fb06aa 0x39414d804b074a)) (q (w 0x1c03283230076 0x11a02fc03d0012 0x22b424f838d0706 0x17e004819b00be) (w 0xf602f8f250079 0x39ca02fc0f71225 0xe942b583a30eae 0x14a01ec03d0096))) (q (q (w 0x220400480550eae 0x2601e8f25007a 0x34a008c0111225 0x86419d403d8012) (w 0x81423f81f31e7a 0x112c2948247000a 0x2ae413d827d05e2 0x44c191819b154e)) (q (w 0x3ce41c181491e76 0x622002c0090276 0x9ac03d8ab901fa 0x1f9c00280d5028a) (w 0x181c79c87c30706 0xc8c01e80110276 0x35c2be40058012 0xbdc49c8f390afe)))) (q (q (q (w 0x1e46328383087a 0x214c3e187e71572 0x3544e98607123a 0x1f4c13c80db01c2) (w 0xc8c01e8011000a 0x241918c350012 0xe0c0dd8e00800b 0x2a9c3f3856b09a2)) (q (w 0xc8c06780e501aa 0x10f4317404b8012 0x12c2b585c90106 0x44004819b0c0e) (w 0xc8c61a8005007a 0x116455c40058012 0xf419180050097 0x2fd2002c0111d26))) (q (q (w 0x12a2002c0050012 0xe941d18b191a62 0x16002804700a7 0x1600280091bf5) (w 0x1422a83231571 0x1ae0fd8476800b 0x5e3818071002d 0xf400480051be1)) (q (w 0x267498010800b 0x1dac4bd403d833e 0x5d41d787f3154e 0xbec1aa8d871066) (w 0xe941d181f90032 0x294474984470b92 0x209c40e80111ac2 0xf43428005106a))))) (q (q (q (q (w 0x13840bd40198226 0x197421e815680e3 0x99429e88350c4a 0x34947a387f30042) (w 0xe8c69883551b0e 0x294474983a51632 0x2094413881d0022 0x3a4a00cc0050032)) (q (w 0x64008803d15f2 0x26845c0873a8033 0x26845108734807b 0x20e6dc80ba80f7) (w 0x6600c83231869 0x2600c80830011 0x7200cc0831959 0x1f7c4ad408380a6))) (q (q (w 0x14528408789b6 0x25e6aa873a812b 0x35ea002c0051ac1 0x142c0094087810e) (w 0x14c74840138762 0x115464f837880a7 0x296101801c8147 0x7205dc20f0039)) (q (w 0x83400e40bd8486 0x356103801c8197 0x7206bca630039 0x339400e40db8eda) (w 0x3c6671801c81c3 0x339a07bccd70039 0x370400e40f984d6 0x406707801c81fb)))) (q (q (q (w 0x72085c26b18ad 0x9ac577411994e2 0x4862e7801c823b 0x72096cd550039) (w 0x146400e41418a9e 0x55e30e801c828f 0x720bdcdb90039 0x3e4c00e415b82b6)) (q (w 0x636135869c8313 0x720c7c7450039 0x3c3c00e41959572 0x66e5e1801c832f) (w 0x720d5cba90039 0xac00e41ad9322 0x6ce3f2801c8057 0x11a0dac2f10039))) (q (q (w 0x12c00e404784d6 0x5e60bc801c8097 0x7207ac26b01e9 0x25c00e419f833e) (w 0x5360a6801c812f 0x720ddc2210039 0x21400e40498092 0x1960038064803b)) (q (w 0x12042c5d104fd 0x160088609029a 0x3a2458c817b0c51 0x19f2002c00502de) (w 0x12046c5cd011a 0x11da002c009008e 0x141a004c06317b6 0x67c2e582851702)))))))) (q (q (q (q (q (q (q (w 0x25435486851496 0xf044074063800a 0x6fe06781fb0e02 0x3a240b38ca70036) (w 0x6940cf8975034e 0xc8c14d86a903f2 0x59e04a80d31dca 0x16cc0b886550c79)) (q (w 0x329c58780d50c52 0x67c744817b0d5a 0x1aa40d2899f009e 0x1a3a06ac0d3000a) (w 0x18c06a81670026 0x12009c005012a 0x2262002c0131e4a 0x64191800500a6))) (q (q (w 0x122002c323000a 0xf92009cde108f6 0x204c52b80b308f6 0x3de44144019860a) (w 0xa7407488448093 0x164c31840539342 0x2f4c6d440638b32 0x124287848b0f52)) (q (w 0x26844f381a48093 0x1a60028f4f00d2 0x62a04ac55900fd 0x35615787eb0606) (w 0x1d243aa8c410995 0x230446141678ec2 0x278c3e84171918a 0x3940b8417b9326)))) (q (q (q (w 0x1e6c3494171903e 0x1c5c38889d30e3a 0x3ddc271874c8387 0x75e3fe81b70fb6) (w 0x13140f180850cfd 0xc0c06c86fa810b 0x796361839683bf 0x207a0f3c0e518b1)) (q (w 0x7a448541898312 0x7c66828ce883d3 0xf5a0f4c1e911f9 0x1cc5b2835b0c32) (w 0x141448b591022 0xb7c00d81e908e6 0x2cc4250881083e7 0x7a423981f30672))) (q (q (w 0x98a0f4c2df0036 0x7a448c88050082 0x14e5c080528083 0x2e044d08a2113c9) (w 0x15f44bb81c683d3 0x280417441c793ae 0x3ae07581da83e7 0x236262808d0cfd)) (q (w 0xd20edc2f30b05 0x14ec643403580d2 0x20dc19686a480d3 0xd20fec4c51d76) (w 0x2544144035800a 0x202a101c005012b 0x2e22102c7e90382 0xff44af4207800a))))) (q (q (q (q (w 0x8360db81f08413 0x267c04b81130082 0x29447938ee50372 0x25d400d8005001e) (w 0x10616f80d303f2 0x60c73e8b690e01 0x1fa46c480d9056a 0x83e16f801b060a)) (q (w 0x25c15a81f11cf9 0x180402887eb0daa 0x6c0208285041e 0x3c793897514a2) (w 0x34c0fc82df000a 0x762007cee5040e 0x3aa020c1f910aa 0xd5c1ac877d0e3a))) (q (q (w 0x2ee40f2870513f2 0x8243e240518536 0x1c0423982ef0ace 0x294433386910d0a) (w 0x3c020801b0c76 0xb7c06982071dca 0x3ae30088571242 0x3ac181808d0fd1)) (q (w 0x248442b805105f6 0x199c34885a30c02 0x3b9400780410036 0x294416f80d3040e) (w 0x84c27882ae80a3 0x144342870117de 0x3c020801b14a2 0x14616f80d31dca)))) (q (q (q (w 0xd6c075c13f13c1 0x60a019ce7d0066 0x3c4c0ecc30301b2 0x11cc01981b70fd2) (w 0x3a3a019c2df0036 0x1473e899701d6 0x25c10680eb9dca 0xcc3008915133e)) (q (w 0x14415c868508e6 0x3b9400780410036 0x193c16f80d3040e 0x124716400f801e) (w 0x14528802d037a 0x44c0df8ca68067 0xcc0cf81a71d12 0x3c0328ee50536))) (q (q (w 0x45421a400f840e 0x2443a8876b01fe 0x244c3b481c90396 0xbf40c386011242) (w 0xa6c1ae81e50602 0x44c05680968067 0x1462f087e88093 0x44c02486010066)) (q (w 0x79c0bd8e7d0e02 0x104164801b0c76 0xb7c528802d0356 0x8fc06985a303f2) (w 0x2e24772829b001e 0x18444ed4033800a 0x39f42a68613038e 0x248448987e9036e)))))) (q (q (q (q (q (w 0x2d44181835d0c02 0x1c0423980ea8123 0x24543f58049036e 0x10400d83030122) (w 0x8fc0198b51025e 0x3b940028b89001e 0x122020c2df01a6 0x10434787b107ba)) (q (w 0x2d4417d812f0606 0x8fc7728b890066 0x3c06982df000a 0x3c040db82728067) (w 0x17c30089151eae 0x25401640419712 0x246002804114a2 0x69c09c8a2f1d11))) (q (q (w 0xd7414d8091034a 0xcc11f8ee51712 0x3e3548005001e 0xce0678ae71d11) (w 0x17a04bc00f0ad5 0x267c01e40eb8c02 0x18dc1598e98807b 0x17240c5870081ff)) (q (w 0x252448a89470512 0xb7c103812f01fe 0x1404b8ee5001e 0xcc0d340ff81a6) (w 0x3fc00280408067 0x12145dd40ff8d52 0x19e432885570a12 0x61e04b823e822b)))) (q (q (q (w 0x3b6436d86131791 0xd7416f8005042e 0x6c04b85c90c02 0x81c06981870ae2) (w 0xb7c0078ee501fe 0x276c30889d6837b 0x6fe1ae854d0c26 0x6fc73e820d033d)) (q (w 0x18042b881bd105a 0x81c07f8ee505be 0x11a20dec18701a6 0x2ec54481150806) (w 0x5439d8e7d0bb6 0x249442d80ad0226 0xb7c044801b127a 0x264c29d815c802b))) (q (q (w 0x6c00a870117de 0x3fc00782df0112 0x3b940c3835d01a6 0x560de893d040e) (w 0x543f580490a95 0x6f40c380d3040e 0x2e436c8038802b 0x31ac63782fd0602)) (q (w 0x197404c871f0afa 0x2034785813f0336 0xe6492885b06ba 0x1c0401c81b701a9) (w 0x20bc2b8801b0092 0x61c0de893d002a 0x3fc04b8ee505be 0x1aa471680d3040e))))) (q (q (q (q (w 0x543548040802b 0x2e040cf4015800a 0x1c744fc80328073 0x294411f8f271f16) (w 0xb7c002802d025e 0x12604b82071dca 0x78c00e85a50d4d 0x4245aa82fb0dba)) (q (w 0x1428785e11cfa 0x760698aed047e 0xc0c4ab85c90e01 0x22611f86010fd2) (w 0x2243f585c90a95 0x6c31d801d047e 0x294416f80d30e7a 0x5410380970092))) (q (q (w 0x18f200ec00f1dca 0x2dac74480ab0b5e 0x1ec40d38ae9009e 0x1492027c5c90a1e) (w 0x1c7c3aa80450102 0x11609f82050e3a 0x19743f5871f0381 0x150c02780450c02)) (q (w 0xd743808e7d027e 0x34c11f85c90072 0x25c1038ee5003a 0x1aa400a8049001e) (w 0x202a00ec091001f 0x67c64e87c5038a 0x3c00a86010072 0x164201cc207003a)))) (q (q (q (w 0xf654887c7007a 0xe401e8c9d033d 0x740078015040e 0x334400d400f8d52) (w 0x5602983870ffa 0x5d400d8f770305 0x624461801516e6 0x229416f8f670512)) (q (w 0x14016881f11a6 0x28041b4401583f2 0x7ec0138dbb05d6 0x69c27080cf1d12) (w 0xa6c00a800700ca 0xb440f88d3114a 0x562b58005118a 0x10e400d83c114a9))) (q (q (w 0x1f6c7b3817508aa 0xb7c0fc828516e6 0x1446988a5001e 0x2334304856b002a) (w 0x4b40784015800a 0x277a00ec1131956 0xd2c2398be312fe 0x1fec00d801d1156)) (q (w 0x22b416f81b7070e 0x6b42764039806a 0x1161238e3c807b 0x15ec10681130695) (w 0x3640ce8765008a 0xe43ec803d0036 0x22b401a8dfb018a 0x54007802105be))))))) (q (q (q (q (q (q (w 0xb440e88bb03f2 0x1260078ee1000a 0xf64027c3590ded 0x15fc1a1839b0ce2) (w 0x1c4c38e878b16f6 0x27e42f3874f13a6 0xa8415d87090e0a 0x5bc0fd8d2501be)) (q (w 0x3c010860d1d12 0x181c40a8ad30536 0x8a400d8289105a 0x124419801503f2) (w 0x3584342882505be 0x12c4d28005005a 0x1401682df104e 0x7bc3104053801e))) (q (q (w 0x38f474481011972 0x196007802105be 0xc1414d89f90025 0x83437f838a8027) (w 0x38f40ca8247087a 0x4c00d871d0ec2 0x8416f80050452 0x5418281f9001e)) (q (w 0x20603280530092 0x1cc1ad83191481 0x7440881031216 0x8344084073836e) (w 0x1fbc06c80b3008a 0xf400d807316e6 0xb7c00280650102 0x7e400a800f0042)))) (q (q (q (w 0x12602980490536 0x3a24013818f021d 0x1c0d381a50152 0x9e16f80530092) (w 0x15ac0138ee1001d 0x26c3428904804f 0x7e406482290036 0x2acc2b5885705be)) (q (w 0x22d44a082891282 0x37bc304860b1502 0x11c0138015000a 0x560078ee1004e) (w 0x8ac04684ad05e9 0x357c08585f51486 0x1ea013c5c70b6e 0xbec72940499702))) (q (q (w 0x1a940fd865919f6 0x840fc81210b6e 0x7ec74440538b8e 0x65203dccfb00cb) (w 0x274c2bf8081887a 0x37ec6f7807b0e12 0x542b58f4909b6 0x131203dc2df001e)) (q (w 0x1ec18187e90342 0x6145fa86071e92 0x5400780051ece 0x3640f98c7680f7) (w 0x1f82044c8ad0fb2 0x14c68187091ee2 0x17d4256801b0112 0xcb434286631ad2))))) (q (q (q (q (w 0x394c26d83eb05f6 0xf0435286591756 0x9c2da814703f6 0x8416f81f90b6e) (w 0x14e00780150b8e 0x1fa203dc07b0ad6 0x143c79d801b03b2 0x49c26d86d309f6)) (q (w 0x3d9c0c28dfb0c0e 0x5400782df000a 0xfb2046c56b00f6 0x171c22d848b03fa) (w 0xb7c002807b011a 0x8600a800f0042 0x5402f86070309 0x13e402140218042))) (q (q (w 0x5600a800f0042 0x3c00a8ee100a5 0x331467d40158ad6 0x1c746b089f9138a) (w 0x3cb46f78c6b16a2 0xa6c0028f67002a 0x136c01f40219bf6 0xbac05f801b019e)) (q (w 0x27e400f8f3b0402 0x1c740a281490db6 0xd7416f8c6f07ae 0x7e42b89210536) (w 0x7fa017c079005d 0x1c743888343046a 0x1f140178c6f003e 0x37bc49088571266)))) (q (q (q (w 0x11d200fc29b06ba 0xbe1ae8237050e 0x15741758a0d0ac9 0x1f0c01786b3084e) (w 0x7c3038853123a 0xc0417e829b1bde 0x153404081c6803f 0x24843f481b71e72)) (q (w 0x8400f8d610606 0x37ec00782df0096 0x5479680051ece 0x2dc0be402f9bde) (w 0x136c38b81330dae 0x3dc0cd8add0046 0x3a2416f81a90272 0x38f402e87348047))) (q (q (w 0x3cc07780e91a16 0x12479c854d0046 0x358401786070fce 0x8417d8303003e) (w 0x37bc6fd835d0096 0x147968bf51ece 0x7e00a800f05be 0x73c7af818f0fcd)) (q (w 0x11c5fa8f670c0e 0x7e002801f00be 0x13ec5cb853508a1 0x1c4400d871d0f36) (w 0x8616f87d102f6 0x7e0078f25003d 0x2142258c0d0c49 0xcc0c78abc8047)))))) (q (q (q (q (q (w 0xce00f85c8805f 0x14016814d1ac1 0x1b2024cdef007f 0xd1c068824b0516) (w 0x70c3e88149052a 0x1f140198f3b1db2 0x3cb41ae860d1242 0x147b38dfb002a)) (q (w 0x37bc16f80490096 0xb844ae4053801e 0x1c7c36e87d118d6 0x25c429d865d0386) (w 0x14c30380331e76 0x37ec00a8f2d06ba 0xce02480051ece 0x14e2c182dd0bf1))) (q (q (w 0x1fa4000850f1bce 0x14c70e405f9ac6 0x181c3f380010a1e 0x842d0829300be) (w 0x28c6b18f3b0292 0xd740198bf508aa 0x3d9c6fd80151e5a 0x7c024800f000a)) (q (w 0x33429480e08003 0x6a401488d1036a 0xd1c1a181390526 0x37ec00a8f2d06ba) (w 0x211c11a80051ece 0x37bc2e482df1c7a 0x8600f8049001e 0xbec18180231f65)))) (q (q (q (w 0x84388871d18d6 0x7c00780011ac2 0x3d9c6fd80151e5a 0x2fd2000c049000a) (w 0x12c00081811e4a 0x600782df1bde 0x230c00d853b03ad 0xa240c48b8302da)) (q (w 0x234c40f88c50c12 0xb7c45288cd11aa 0x140168001002a 0x392c21e821e803f) (w 0xafc4b6801b0fb2 0x31401e80390c82 0x2dfc456881d0c12 0xb7c45a88bd1176))) (q (q (w 0x140168001002a 0x4d2010c01f03f2 0x1bfc74d87f101b2 0x4c00d81b70ec2) (w 0x20d401e8019060a 0x7e416f891b129e 0x39fc23085b68027 0x258467d8add03f6)) (q (w 0x1c7439089f90e22 0x14016800118d6 0x2b4a00cc35d03f2 0x416f8019007a) (w 0x660fc8005005a 0x26dc20c84e50141 0x190438c8173156a 0x13403181d51cfe))))) (q (q (q (q (w 0x1dec3ce8cfb15ba 0x1c7c07389f90e22 0xb463586fb0e3a 0x8e1ae829b000a) (w 0x2b4c18280731579 0x4c00c801b0046 0xb4000801505be 0x8414d801f000a)) (q (w 0x2acc14481728027 0x182454089431282 0x1400f80210026 0x1f6a009c001002a) (w 0x207c462809f031e 0x140a680588033 0x37da00fc047002a 0x8602389a50376))) (q (q (w 0x694382813908f1 0x7c1ae8021005e 0x4c02380350032 0xb400a800f05be) (w 0x1ac7444013800a 0xdd43fe81b70fb6 0x1c2c36087550f3a 0x1dc3b587610ec6)) (q (w 0x6245c188c30036 0x234c40f88c50512 0xb7c45288cd11aa 0x140168001002a) (w 0xce5ea81b28047 0x2fac37b40398002 0x27fc4fc83db0e3a 0x92423b80891576)))) (q (q (q (w 0x364744804503f6 0x1f6401c801b041a 0x31416287fb036e 0x22ec5bf88ad103a) (w 0x183416f883f117a 0x3c00085a3002a 0xe60118005005a 0x64461c85c91509)) (q (w 0x5448d800503d2 0x30cc1f0804e807b 0x1c7408d86ff0836 0x1c244fc86cf13a6) (w 0xc1423b8abb13fe 0xf43f8806501b2 0x20d414480330036 0xb7c433891b129e))) (q (q (w 0x42d180150c1a 0x4c002802d001e 0x209201ec0390046 0x209c144818b0b92) (w 0x416f8ad31066 0xf40098005005a 0x3a22022c0230072 0x31dc06787e11b4a)) (q (w 0x10e454483c10992 0x1d244e9857f087a 0x31ac0c5871d0e46 0x6c0c78b731af6) (w 0x8c01c803d0066 0x11416f80050002 0x20141ba87808093 0x19c2026c913036e))))))))) (q (q (q (q (q (q (q (q (w 0x1346bd87e30012 0x1d243aa879d12c2 0x1c7c39089f90e22 0x1b8448c8c6b0e3a) (w 0x114019801b0092 0x4c0118039007a 0x2616f80050002 0x2acc144818b0279)) (q (w 0x233445a89431282 0x5400486091502 0x260008013000a 0x4e41a382351c79) (w 0xbc38281a50e26 0x8401a801906ba 0xb7c0048047003e 0x14016800f002a))) (q (q (w 0x4e792800e8013 0x10c429940098012 0x3e5c23586270033 0xf042ff87fd02b2) (w 0x24c08981fb03ba 0x34240d585b510aa 0x171c0fc829b02e2 0x231446a88c71086)) (q (w 0x1bb400d881f01ca 0x2ec43e401f85be 0x15c2e488c28043 0x207c46280e5003e) (w 0x5400288a511aa 0x2416f86ed0036 0x6200fc001001e 0x12643138019890e)))) (q (q (q (w 0x44c0af8841044e 0x17fc2e385b50a3a 0x2400a81f910aa 0x3322011c001001e) (w 0x14ec2398d710bca 0x8c0d188ab09b6 0x22f4456881d01ca 0x1bb400d8015116a)) (q (w 0xf0468481fb05be 0x242e381f90b6a 0x99a011c00f0002 0x12f46af8d291dae) (w 0x4e426d8bab1252 0x1afc3a78b9b0992 0x7ec07282010e12 0x7e42da83c11a12))) (q (q (w 0x64294402f8b8e 0x44c38d81590033 0x209c41a8069104a 0x1bb400d8023005e) (w 0x171c2da801f0042 0x7e45a188550bfe 0x3c00a80010012 0x1534626402385be)) (q (w 0x3c45e88ad0ff6 0x540c880090002 0x394057402f800a 0xce48d88351026) (w 0x1f3c17d84c51d75 0x321a01ac1e703ca 0xd441387f30a9a 0xbc14d803303be))))) (q (q (q (q (w 0x2d0c22580230322 0x1bb400d8015000a 0xb7c000800f0012 0x14244964023803e) (w 0xce21e85291f12 0x8f419b81ed00e9 0x5400782df0e5e 0xd600280090002)) (q (w 0x17240198e19104d 0x1c7439186db13a6 0xd40c8802f072e 0x12dc72988b105f6) (w 0x24b432884b30a12 0x8c5a1844b0a52 0x1bb4025801b003e 0x2400a82df000a))) (q (q (w 0x12ba00fc001001e 0x2d0c16b85150862 0x34242da801d1afe 0xb7c00281f90d1e) (w 0x5bc2e380210dda 0x3c00482d90002 0x16cc7444021802a 0x69a011c00119b2)) (q (w 0xb2c31e80231a0a 0x14242558e53066e 0x2d0c294892d0ca2 0x1bb40b780210b92) (w 0x2400782df000a 0x7e00f80218002 0x1402580211349 0x7e00f800f05be)))) (q (q (q (w 0x250c03481f90279 0x11c08e88cd116a 0x1400f86091502 0x3c004801505be) (w 0x209a000c0130002 0x440d883300b6 0x3282004c005005a 0x3e0698f2b0002)) (q (w 0x44c07e8a3101e1 0x560fb81568027 0x7e0cf8e510349 0x3cac01d4021800e) (w 0x18ac0ed40238002 0x30d2017c4fb0222 0x3d2404540358002 0x6642654039813a))) (q (q (w 0x33640d483c1019e 0x6dc10681170fae 0x22442398b310ff2 0x228c5b98172807b) (w 0x285c01e8685003a 0x2743ef8aa71126 0xb440d81ab1142 0x3c44588890072)) (q (w 0x7e401a8001000a 0x1f74295868e803b 0x7422a8b7d15ca 0xd4000800f013a) (w 0x1a42e48890803b 0x1bc1c3801a8073 0xa2429d818b16e6 0x2224002888b1126)))))) (q (q (q (q (q (w 0x445088a3112a 0x1fe41fe8250807b 0x11622a808f16fa 0x11444980690079) (w 0x17242b588911146 0x222444d8035003a 0x3c00080051116 0x12b4534827e803b)) (q (w 0xb46b0403d82c6 0x17471e4045800a 0x3ec4024c6af1b5e 0x4c4514404d8d0a) (w 0x10dc6cd8141080a 0x13d422589890bf2 0x3ec4007804d09b2 0x52c00e8179009b))) (q (q (w 0x13e022800f000a 0x4ec2a68137035d 0x2fd47968f671e72 0x37ec06181911ac2) (w 0x14c421c843d08b2 0xf435783d50a56 0x3c416c80050932 0x114027868f0226)) (q (w 0x89c00e8fb1001e 0x28c007804f0d1e 0x3c022804f0d1e 0x13e7d8812a808b) (w 0x366c30f86a315c9 0x102408c8fa70de6 0x11545be8439148e 0x3c7d88013009e)))) (q (q (q (w 0x1a3a027c045003a 0x740278fb10026 0x1347a4404f808a 0xbe40bc80130d1e) (w 0x740078045009e 0x15ac0928008808b 0x3c2004c00f008a 0x29a026cdaf0bc6)) (q (w 0x358c006404f8912 0xac402785290bf2 0x132006c5c90552 0xbe42e482a9002a) (w 0x7400780450012 0x943b9827e8013 0x1abc0d4840505b2 0x13400a8a2b1ca2))) (q (q (w 0x3c7d8858f0026 0x3cac00e80450012 0x7e46844009803a 0xec795803e8027) (w 0xc200ec0010012 0x740028021012a 0x32c00940218012 0xec007801d0042)) (q (w 0x144a009c0010012 0x67c04a8023001a 0xbe42e482a9002a 0x2401d8013003a) (w 0x260008005001e 0x2b243af400d91da 0x37bc004400f9466 0x300c78b884e8027))))) (q (q (q (q (w 0xb46b78008802b 0x1824004401d800a 0x202a010c0011136 0x250c07d816d02aa) (w 0x1a1430488b50ed2 0x4c4a280090512 0x3c0898021003a 0x4c4a2851d0226)) (q (w 0x22007c021003a 0x1474f40238d52 0x4143a140258012 0x2e046d6833c805b) (w 0x26c29e880b007f 0x25142d1802d154e 0x840118289003a 0x3c48288570026))) (q (q (w 0x2435880090c12 0x1724007c0091502 0xa0c1368e24805b 0x2b0c0c5876b0502) (w 0x3b644a1857b06ba 0x449088b5120a 0x1400482891d3e 0x4c004856b0c12)) (q (w 0x2a04358802d001e 0x37e4004400f8012 0x15440638e82805b 0x4c22a80090d0a) (w 0x3c011802d004a 0x1fa41d68886805b 0x10e41e08609120a 0x1f7426d8d77154e)))) (q (q (q (w 0x94016868f050a 0x3c004802308aa 0x1844a140258026 0x37e430489051016) (w 0x11542e489010dce 0x24012856b0046 0x24358800f0026 0x965de81d2801f)) (q (w 0xfc012402d8e2a 0x3c94011403f9806 0x74007803b007e 0x472007c001000a) (w 0x7604e81f91e92 0x2d0c74a83f10d55 0x2e9c01fc6290bee 0x31b433181f91a12))) (q (q (w 0x1162e3814b18e2 0x2403e8c9b0f69 0x56400c8626809b 0x250c643854d1016) (w 0x1343048a81119a 0x21542da81dd0bfe 0xbe408981f91a12 0x2400980450b8e)) (q (w 0x1400780210046 0x182411c89048033 0x11400c804d809a 0x3c00280130b8e) (w 0x6601180090042 0x33424082ed09a9 0x126425686510cfa 0x142b5804c808b))))))) (q (q (q (q (q (q (w 0x2400c80210b92 0x8c00780130b8e 0x2c2a00cc0091ade 0x11543698379042a) (w 0x3c5a180128043 0x66011801908aa 0x269422c8b430061 0x640078023000a)) (q (w 0x6600780190406 0x4007809d1e91 0x1ca400e80388063 0x222444980311146) (w 0x2400080051116 0xfa00ec00f0046 0x34245d38c710cc6 0x31b40fc80130b8e))) (q (q (w 0x740118f490ad6 0x2b240ee4031801e 0x44c0098d091afe 0x7417c81f90d1e) (w 0xc400780190046 0x1142258fa68073 0xbe408285e302c2 0x1ff40a8851a807f)) (q (w 0x12cc360800b1516 0x24b425b876b05a2 0x235429480330ca2 0x211431385c91186) (w 0xbe400488a5119a 0xc4002823d0b8e 0xe400c85c90552 0x4c3768aa7003a)))) (q (q (q (w 0x692005c00f0046 0x210429d8c4d080e 0xbe400288bd1156 0x7401c85c90062) (w 0x3c01180130032 0x1c9409440458016 0x1f34328876b1ca6 0x13622c85290066)) (q (w 0xd7472987251895 0xcc02686510ed6 0x2c02286270a52 0xe42e480310012) (w 0x4c3768aa70b8e 0x1ff2005c00f0046 0x233446a88c31516 0x53c0c88397114a))) (q (q (w 0x1dac05a87250d82 0xcc244892d096e 0xac417d8b430a52 0x2a9c00580fb127e) (w 0xe42e480130dda 0x8c00480050062 0x2a04007801d0032 0x344c23240098012)) (q (w 0x1a3c7a4802f0a0a 0x3c01a802105f2 0x2fc2005c009001a 0xd417c82d9007e) (w 0x400684550016 0x2e00780090032 0x3c0058e710011 0x30ac0d240098046))))) (q (q (q (q (w 0x5dc5c08015034e 0x2fc2005c025005a 0x11544e6850b1686 0xec601800b0046) (w 0x3c00c8009000e 0xcfc000c001000a 0x331c0d8815a800b 0x2e34680008013)) (q (w 0x2004c0090001 0xaac000400d8d0e 0x4e1b78000801f 0x200ac3770001) (w 0x594000401982d2 0x860a98000803b 0x2011c3510001 0xd3400040258d16))) (q (q (w 0xbe0b58000805b 0x2018c0bd0001 0x35c000403394ea 0xe60028d34806b) (w 0x201dcc0f0001 0x29b4000403f83c2 0x13608f8000808b 0x2002c005053d)) (q (w 0x1ae4000404f8416 0x15e6a3800080a7 0x202cc6eb0001 0xac000405b832e) (w 0x621580008057 0xfa004c1770011 0x4aa01fc325014a 0x397c744404f809e)))) (q (q (q (w 0xca4197856880bb 0x1fa4303808680bf 0x16c241852880c3 0x7bc24b84d50c4a) (w 0x13bc0308e3d1c52 0x3e0415f8e6709b6 0x190429d8f67060a 0x2c479d8f2d009a)) (q (w 0x2c00680d3006a 0x22e2026c025186a 0x13401a8d9100ba 0x2fd4005800d01a6) (w 0x13404189a4809b 0x13c025c0d30096 0x12617c8048809b 0x112c2fc404f800e))) (q (q (w 0xf46f3805d8772 0x186006803f0262 0x184031c05b1c79 0x124026406185f2) (w 0x34c030800b0096 0x18a024c04b009a 0x17470e406185f2 0x181c0308131007a)) (q (w 0xf6069800d007e 0x148400285e50c69 0x3740718c291dd6 0x1c943aa877b0f3a) (w 0x1dac3b0876302ce 0xcc757400588e6 0x10f4585832701b6 0x1dc2be84db1056)))))) (q (q (q (q (q (w 0x399c29d8853000a 0x3cec7968f670c0e 0xb7c024803d1ac2 0x34c00682f90646) (w 0x2c025804d009e 0x7a002c02517ea 0xe2002c0050056 0x3b4069401f80b2)) (q (w 0x1604526402b800a 0x1c03f872b0bc2 0x15c6a98568800f 0x344421b4033805e) (w 0x10a01cc45515ca 0xe42458437083e 0x115401580350016 0x2e22002c0d3000a))) (q (q (w 0x3c9c0dc86010022 0x144ba801b1942 0xae05680eb03f2 0x1c0411f81cd1d41) (w 0x6c00681930c76 0x8fa01ac1f912ea 0x2d643a6853b001a 0x1c045c481b9122a)) (q (w 0xd46508f270c76 0xd60fc89750036 0x64c00480451cf9 0x1401580350082) (w 0xe8400985688013 0x9a43f4805f186e 0x1c04300823f08e6 0x340058ca11e4e)))) (q (q (q (w 0x144ba801b005e 0x4e004810703f2 0x27745e580511cf9 0x11cc006823f0c82) (w 0x1c045c48601060a 0x32847938a510c76 0x25d400d80130016 0x2408381f9000a)) (q (w 0xfcc70885d88013 0x2ec1e884390b72 0x140fc800900b6 0x211a004ce3d004a) (w 0x16c44234013879a 0xbc694802b9d12 0x14004800d0016 0x260028f2b1c7a))) (q (q (w 0x1c040298a4f1cf9 0x48c371803714a2 0x2dec05a8751021a 0x136c04e81f504fe) (w 0x19ec33f865b05b6 0xb5a01ac01b001e 0xcd416a810d03a2 0xac66c83c1006a)) (q (w 0xb43dd800f0062 0x4c01781210ad2 0x1400488550016 0x12009c05b03f2) (w 0x5fa015c1f90356 0x541d38e310cb6 0x37dc31989a50182 0x24006809510aa))))) (q (q (q (q (w 0x4c019800f000a 0x4842b4802b00b6 0xbc002800903f2 0x3e0128e3d0046) (w 0x140068a5b1c79 0x147958009001e 0x601280050002 0x11640f540059bde)) (q (w 0x2004c43d08aa 0x17044a7400f8d52 0x234a009c8d51236 0x210c46188c500e2) (w 0x23f42e0890a802b 0xff41e087f68047 0x59c00484370872 0xc144fe400980fa))) (q (q (w 0x8c239800907f2 0x9c40728013002a 0x3c9400d860904ee 0x34007811d0016) (w 0x400281f9031a 0x4630480108013 0x1eac1fe87af0f79 0x5c03e8b7d00aa)) (q (w 0x6c004800b0022 0x400781f9031a 0x324c0008d6f000a 0x326c77940058002) (w 0x37bc000800f0b8e 0xf3407a40098002 0x4e00780011bde 0x24042ea86ef1de5)))) (q (q (q (w 0x1c44ee8a811016 0x1904005890508e6 0x2334479800d1286 0x4c6f7894110ae) (w 0x40048609001e 0x46b780050646 0x2c6401d8066800b 0x260228639186e)) (q (w 0x4e00280470001 0x50c04a80071b51 0x1e00780050026 0x3c0038f250011) (w 0x160008d6f000a 0x472003c00b19b1 0x1a004c001004e 0x112c58340078052))) (q (q (w 0x37ba009ca8907a2 0x5600081f901f2 0x32404d800b1209 0x24559894109c2) (w 0x37bc540889b10ae 0x3c00a801b03f2 0x5600086090c16 0x1c426d87791b01)) (q (w 0x3476c89430136 0x2c42b88f3120a 0x544d78def1502 0x1824305800f000a) (w 0x1c0d4400b8002 0xe002800b0006 0x14592801d0ed1 0x1c0098dee800f)))))))) (q (q (w 0x1824001801d0032 0xe00780050002 0x840e989a1003d 0xe0028003034a) (w 0xe00180110001 0x37ba003c1a50009 0x7e400780010012 0x2417c8dea8013)) (q (w 0x1c592801d0002 0x2a240924009800a 0x40078deb08aa 0x1c592801d0006) (w 0x94004800d000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h80 h88 h95 h97 h103 h117 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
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
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3950,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z940,(R Z1875 u39 39),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z4030,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1184,Z2093,(R Z3123 u128 128)⟩,⟨⟨Z555,Z4126,Z555,Z555⟩,Z1399,Z2258,Z3560⟩,⟨Z702,Z1540,Z2472,Z3840⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3967,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),(R u98 Z1937 98),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4048,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,(R u34 Z2125 34),(R u125 Z3209 125)⟩,⟨⟨Z599,(R Z4143 u117 117),Z599,Z599⟩,Z1426,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3876⟩⟩,⟨⟨⟨Z194,Z3986,Z194,Z194⟩,Z1052,Z2028,Z2966⟩,⟨⟨Z491,Z4068,Z491,Z491⟩,(R u18 Z1297 18),Z2170,Z3339⟩,⟨⟨Z630,(R Z4160 u117 117),Z630,Z630⟩,Z1453,Z2338,Z3691⟩,⟨Z789,Z1746,Z2656,Z3911⟩⟩,⟨⟨⟨Z249,Z4012,Z249,Z249⟩,(R u82 Z1109 82),Z2054,Z3015⟩,⟨⟨Z529,Z4095,Z529,Z529⟩,Z1344,Z2229,Z3465⟩,⟨Z656,Z1507,Z2369,Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),Z2706,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R (R Z1903 u97 97) u117 117),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R (R Z402 u71 71) u88 88),Z4034,(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,Z1197,Z2100,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z559,Z4130,Z559,Z559⟩,Z1404,Z2265,Z3578⟩,⟨Z706,Z1546,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3974,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z986 18),(R u98 Z1944 98),(R (R Z2911 u88 88) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4054,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,(R u34 Z2137 34),Z3221⟩,⟨⟨Z607,Z4148,Z607,Z607⟩,Z1432,(R u125 Z2308 125),Z3632⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R u55 Z2601 55),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3996,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1076,(R u103 Z2039 103),Z2978⟩,⟨⟨Z501,Z4072,Z501,Z501⟩,(R u18 Z1305 18),(R (R Z2195 u47 47) u59 59),Z3412⟩,⟨⟨Z634,Z4164,Z634,Z634⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3716⟩,⟨Z793,Z1780,Z2679,Z3915⟩⟩,⟨⟨⟨Z276,Z4016,Z276,Z276⟩,(R Z1126 u88 88),Z2063,Z3087⟩,⟨⟨Z539,Z4114,Z539,Z539⟩,(R (R Z1366 u31 31) u59 59),Z2236,Z3489⟩,⟨Z660,Z1513,Z2375,Z3763⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R u55 Z2716 55),(R Z3935 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z963,(R u34 Z1911 34),(R u55 Z2862 55)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,Z1205,(R Z2111 u97 97),Z3177⟩,⟨⟨Z563,Z4135,Z563,Z563⟩,Z1412,Z2269,Z3589⟩,⟨(R Z719 u80 80),Z1606,(R (R Z2539 u97 97) u117 117),Z3861⟩⟩,⟨⟨⟨Z174,Z3978,Z174,Z174⟩,(R u82 Z1010 82),(R u103 Z1985 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4058,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1277,(R u98 Z2152 98),Z3321⟩,⟨⟨(R Z614 u80 80),Z4152,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1438,(R u125 Z2322 125),Z3639⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),Z2630,Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4004,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R u103 Z2043 103),Z2994⟩,⟨⟨Z513,Z4076,Z513,Z513⟩,(R u82 Z1323 82),Z2211,Z3439⟩,⟨Z646,(R u125 Z1493 125),Z2357,Z3724⟩,⟨Z797,(R u103 Z1791 103),Z2690,Z3919⟩⟩,⟨⟨⟨Z289,Z4020,Z289,Z289⟩,(R u55 (R u7 Z1139 7) 55),Z2070,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z544,Z4118,Z544,Z544⟩,Z1381,Z2247,Z3496⟩,⟨Z668,Z1528,Z2380,Z3799⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),Z2773,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3963,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,(R u34 Z1922 34),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z415 1),Z4044,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1247,(R Z2116 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z588,Z4139,Z588,Z588⟩,Z1421,Z2274,Z3596⟩,⟨(R Z723 u80 80),(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3868⟩⟩,⟨⟨⟨Z185,Z3982,Z185,Z185⟩,Z1038,(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨(R Z483 u2 2),Z4062,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1287,(R u98 Z2160 98),Z3327⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,Z1442,Z2331,Z3654⟩,⟨Z785,(R u98 Z1739 98),(R Z2643 u119 119),Z3904⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4008 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u103 Z2047 103),Z3004⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3458⟩,⟨Z651,Z1502,Z2364,Z3737⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2699,Z3924⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4026,(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2086,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z548,Z4122,Z548,Z548⟩,(R (R Z1393 u95 95) u123 123),Z2254,Z3525⟩,⟨Z674,Z1534,(R (R Z2456 u47 47) u64 64),Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2795,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3951,(R u65 Z24 65),(R u65 Z24 65)⟩,Z948,(R u103 Z1880 103),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,Z1187,Z2094,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z556,Z4127,Z556,Z556⟩,Z1400,Z2259,Z3572⟩,⟨Z703,Z1541,(R (R Z2482 u111 111) u128 128),Z3841⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3970,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),(R u98 Z1938 98),(R (R Z2908 u88 88) u119 119)⟩,⟨⟨(R u1 Z426 1),Z4049,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,(R u34 Z2132 34),(R u125 Z3211 125)⟩,⟨⟨Z600,(R Z4144 u117 117),Z600,Z600⟩,Z1427,(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),Z2594,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3987,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1063,Z2029,Z2968⟩,⟨⟨Z492,Z4069,Z492,Z492⟩,(R u18 Z1299 18),(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨⟨Z631,(R Z4161 u117 117),Z631,Z631⟩,(R (R Z1469 u31 31) u61 61),Z2339,Z3697⟩,⟨Z790,(R Z1769 u39 39),Z2667,Z3912⟩⟩,⟨⟨⟨Z262,Z4013,Z262,Z262⟩,(R u82 Z1119 82),Z2055,Z3016⟩,⟨⟨Z530,Z4097,Z530,Z530⟩,(R Z1362 u31 31),Z2230,Z3467⟩,⟨Z657,Z1508,Z2370,Z3759⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2710,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3956 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z960,Z1905,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),Z4035,(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z403 u71 71) u80 80) u88 88)⟩,Z1199,Z2102,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z560,Z4131,Z560,Z560⟩,Z1406,Z2266,Z3579⟩,⟨Z714,Z1547,(R (R Z2487 u80 80) u128 128),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),(R u98 Z1948 98),Z2912⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1267,(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨⟨Z611,Z4149,Z611,Z611⟩,Z1433,(R u125 Z2310 125),Z3633⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u55 Z2606 55),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3997,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1077 18),(R u103 Z2040 103),Z2990⟩,⟨⟨Z504,Z4073,Z504,Z504⟩,(R u82 Z1316 82),(R (R Z2196 u47 47) u59 59),Z3417⟩,⟨⟨Z638,Z4165,Z638,Z638⟩,(R u125 Z1480 125),Z2344,Z3718⟩,⟨Z794,Z1781,Z2680,Z3916⟩⟩,⟨⟨⟨Z281,Z4017,Z281,Z281⟩,Z1129,Z2064,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z541,Z4115,Z541,Z541⟩,(R (R Z1367 u31 31) u59 59),Z2240,Z3491⟩,⟨Z663,Z1515,Z2376,Z3764⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2753,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3960,(R u1 Z91 1),(R u1 Z91 1)⟩,Z964,(R u34 Z1916 34),(R u55 Z2863 55)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R Z2112 u97 97),Z3196⟩,⟨⟨Z564,(R Z4136 u117 117),Z564,Z564⟩,Z1413,Z2270,Z3591⟩,⟨(R Z720 u80 80),Z1617,(R u34 (R u18 Z2551 18) 34),Z3863⟩⟩,⟨⟨⟨Z175,Z3979,Z175,Z175⟩,(R u82 Z1011 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4059,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,(R u98 Z2154 98),Z3323⟩,⟨⟨Z615,(R Z4153 u117 117),Z615,Z615⟩,Z1439,(R Z2324 u111 111),Z3641⟩,⟨Z782,(R u98 Z1735 98),Z2636,Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4005,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1087 18),(R u103 Z2044 103),Z2995⟩,⟨⟨Z517,Z4077,Z517,Z517⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨Z647,(R Z1494 u95 95),Z2358,Z3730⟩,⟨Z798,Z1792,Z2691,Z3921⟩⟩,⟨⟨⟨Z293,Z4023,Z293,Z293⟩,(R u55 Z1142 55),Z2076,Z3111⟩,⟨⟨Z545,(R Z4119 u117 117),Z545,Z545⟩,(R (R Z1389 u95 95) u123 123),Z2250,Z3498⟩,⟨Z669,Z1529,Z2435,Z3813⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2776,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3964,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u34 Z1924 34),Z2872⟩,⟨⟨(R u1 Z417 1),(R Z4045 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,Z2117,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z590,Z4140,Z590,Z590⟩,Z1423,Z2275,Z3613⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3873⟩⟩,⟨⟨⟨Z186,Z3983,Z186,Z186⟩,Z1043,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R u125 Z2957 125)⟩,⟨⟨(R Z484 u2 2),Z4063,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,(R u98 Z2161 98),Z3328⟩,⟨⟨Z621,Z4157,Z621,Z621⟩,Z1444,Z2332,Z3668⟩,⟨Z786,(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4009,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),Z2051,Z3007⟩,⟨⟨Z524,Z4085,Z524,Z524⟩,(R u82 Z1334 82),Z2223,Z3460⟩,⟨Z652,Z1503,Z2365,Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u55 Z2701 55),Z3925⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4027,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R (R Z1179 u71 71) u88 88) u95 95) u119 119),Z2088,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z550,Z4123,Z550,Z550⟩,Z1394,Z2255,Z3546⟩,⟨Z678,Z1536,(R (R Z2458 u47 47) u64 64),Z3833⟩,⟨Z917,Z1850,(R Z2801 u117 117),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,Z949,(R u103 Z1882 103),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z4032,(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,Z1190,Z2096,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z557,(R Z4128 u117 117),Z557,Z557⟩,Z1401,Z2261,Z3574⟩,⟨Z704,Z1542,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u98 Z1942 98),(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4050,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1262,(R u34 Z2134 34),(R u125 Z3212 125)⟩,⟨⟨Z601,Z4145,Z601,Z601⟩,Z1429,(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R u55 Z2595 55),Z3879⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3988,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1071 u117 117),Z2031,Z2969⟩,⟨⟨Z497,Z4070,Z497,Z497⟩,(R u18 Z1302 18),(R Z2192 u47 47),Z3375⟩,⟨⟨Z632,Z4162,Z632,Z632⟩,(R (R Z1470 u31 31) u61 61),Z2341,Z3703⟩,⟨Z791,(R u103 Z1777 103),Z2670,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4014,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1120 82),Z2056,Z3017⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,(R (R Z1363 u31 31) u59 59),Z2231,Z3471⟩,⟨Z658,Z1509,Z2371,Z3760⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R u55 Z2712 55),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u34 Z1906 34),Z2859⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),Z4036,(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,Z1200,Z2103,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z561,Z4132,Z561,Z561⟩,Z1407,Z2267,Z3582⟩,⟨Z715,Z1548,Z2511,Z3859⟩⟩,⟨⟨⟨Z160,(R Z3976 u117 117),Z160,Z160⟩,(R u82 Z999 82),(R u98 Z1949 98),Z2922⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1273,(R u98 Z2148 98),Z3317⟩,⟨⟨(R Z612 u80 80),Z4150,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1436,(R u125 Z2319 125),Z3635⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),Z2623,Z3897⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3998,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R u103 Z2041 103),Z2991⟩,⟨⟨(R Z510 u66 66),(R Z4074 u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1319 82),Z2200,Z3432⟩,⟨⟨Z643,Z4166,Z643,Z643⟩,(R u125 Z1482 125),Z2345,Z3719⟩,⟨Z795,(R u103 Z1789 103),Z2681,Z3917⟩⟩,⟨⟨⟨Z287,Z4018,Z287,Z287⟩,(R u55 Z1133 55),Z2065,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z542,Z4116,Z542,Z542⟩,Z1370,Z2241,Z3493⟩,⟨Z664,Z1516,Z2378,Z3765⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2755,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,(R u34 Z1917 34),(R u55 Z2865 55)⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1236,(R Z2114 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,Z1414,Z2271,Z3593⟩,⟨(R Z721 u80 80),(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3864⟩⟩,⟨⟨⟨Z176,Z3980,Z176,Z176⟩,Z1023,(R (R u103 (R Z2007 u71 71) 103) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z455,(R Z4060 u117 117),Z455,Z455⟩,Z1283,(R u98 Z2157 98),Z3324⟩,⟨⟨(R Z616 u80 80),Z4154,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1440,Z2329,Z3642⟩,⟨Z783,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1088 18),(R u103 Z2045 103),Z3001⟩,⟨⟨Z518,Z4078,Z518,Z518⟩,(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3452⟩,⟨Z648,Z1500,Z2359,Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1796 u97 97),Z2696,Z3922⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4024,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u55 (R u7 Z1145 7) 55),Z2080,Z3113⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,(R (R Z1390 u95 95) u123 123),Z2252,Z3505⟩,⟨Z670,Z1530,Z2446,Z3816⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),Z2793,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R u98 Z1932 98),Z2897⟩,⟨⟨(R u1 Z421 1),Z4046,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,(R u34 Z2119 34),(R Z3202 u61 61)⟩,⟨⟨Z593,Z4141,Z593,Z593⟩,Z1424,Z2276,Z3614⟩,⟨Z725,(R (R (R Z1653 u80 80) u88 88) u95 95),(R u98 (R u82 Z2583 82) 98),Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3984,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1046,Z2011,(R Z2962 u123 123)⟩,⟨⟨Z486,Z4064,Z486,Z486⟩,(R u18 Z1290 18),(R u98 Z2163 98),Z3333⟩,⟨⟨Z622,(R Z4158 u117 117),Z622,Z622⟩,Z1446,Z2333,Z3670⟩,⟨Z787,(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4010,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),Z2052,Z3010⟩,⟨⟨Z525,Z4091,Z525,Z525⟩,Z1337,Z2224,Z3462⟩,⟨Z653,Z1504,Z2367,Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),(R u55 Z2703 55),Z3926⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4028,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R (R (R Z1180 u71 71) u88 88) u95 95) u119 119),Z2089,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z551,Z4124,Z551,Z551⟩,Z1395,Z2256,Z3553⟩,⟨Z694,Z1538,(R (R Z2459 u47 47) u64 64),Z3835⟩,⟨Z926,Z1852,(R Z2802 u117 117),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,(R u103 Z1893 103),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z4033,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,Z1196,Z2097,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z558,Z4129,Z558,Z558⟩,Z1403,Z2262,Z3575⟩,⟨Z705,Z1545,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),(R u98 Z1943 98),(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4051,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1264,(R u34 Z2135 34),(R u125 Z3213 125)⟩,⟨⟨Z605,Z4146,Z605,Z605⟩,Z1430,(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u55 Z2600 55),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3995,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1074 u117 117),(R Z2034 u39 39),Z2971⟩,⟨⟨Z498,Z4071,Z498,Z498⟩,(R u18 Z1303 18),(R (R Z2193 u47 47) u59 59),Z3385⟩,⟨⟨Z633,Z4163,Z633,Z633⟩,(R (R Z1471 u31 31) u61 61),Z2342,Z3706⟩,⟨Z792,(R u103 Z1778 103),Z2678,Z3914⟩⟩,⟨⟨⟨Z275,Z4015,Z275,Z275⟩,(R u82 Z1121 82),Z2057,Z3071⟩,⟨⟨Z532,Z4101,Z532,Z532⟩,(R (R Z1364 u31 31) u59 59),Z2233,Z3488⟩,⟨Z659,Z1510,Z2374,Z3762⟩,⟨(R u82 Z901 82),Z1824,(R u55 Z2713 55),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3958,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z962,(R u34 Z1910 34),(R u55 Z2860 55)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4039,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1202,Z2106,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,Z1411,Z2268,Z3585⟩,⟨(R Z718 u80 80),Z1551,(R (R Z2537 u97 97) u117 117),Z3860⟩⟩,⟨⟨⟨Z172,Z3977,Z172,Z172⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4057,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1274,(R u98 Z2151 98),Z3318⟩,⟨⟨(R Z613 u80 80),Z4151,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1437,Z2320,Z3637⟩,⟨Z780,(R u34 Z1719 34),Z2624,Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4000,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),(R u103 Z2042 103),Z2992⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,(R u82 Z1322 82),Z2205,Z3437⟩,⟨⟨Z645,Z4167,Z645,Z645⟩,(R u125 Z1491 125),Z2356,Z3722⟩,⟨Z796,(R u103 Z1790 103),Z2682,Z3918⟩⟩,⟨⟨⟨Z288,Z4019,Z288,Z288⟩,(R u7 Z1135 7),Z2067,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z543,Z4117,Z543,Z543⟩,Z1375,Z2242,Z3495⟩,⟨Z667,Z1527,Z2379,Z3794⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2762,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3962,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z967,(R u34 Z1918 34),(R u55 Z2866 55)⟩,⟨⟨(R u1 Z414 1),Z4043,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1242,(R Z2115 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z581,Z4138,Z581,Z581⟩,Z1420,Z2273,Z3595⟩,⟨Z722,(R (R Z1629 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3866⟩⟩,⟨⟨⟨Z184,Z3981,Z184,Z184⟩,Z1032,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R u125 Z2955 125)⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,Z1286,(R u98 Z2158 98),Z3325⟩,⟨⟨(R Z617 u80 80),Z4155,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1441,Z2330,Z3651⟩,⟨Z784,(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4007 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),(R u103 Z2046 103),Z3003⟩,⟨⟨Z519,Z4081,Z519,Z519⟩,(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3456⟩,⟨Z650,Z1501,Z2362,Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2697,Z3923⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4025,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u55 (R u7 Z1148 7) 55),Z2083,Z3117⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,(R (R Z1392 u95 95) u123 123),Z2253,Z3521⟩,⟨Z671,Z1532,Z2448,Z3817⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),Z2794,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3966,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4047,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1256,(R u34 Z2122 34),(R u125 Z3208 125)⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,Z1425,Z2285,Z3615⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1654 u88 88) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3985,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,Z2026,Z2965⟩,⟨⟨Z488,Z4065,Z488,Z488⟩,(R u18 Z1293 18),Z2166,Z3337⟩,⟨⟨Z628,(R Z4159 u117 117),Z628,Z628⟩,Z1447,Z2335,Z3690⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3909⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4011,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1108 82),Z2053,Z3013⟩,⟨⟨Z528,(R Z4093 u117 117),Z528,Z528⟩,Z1341,Z2228,Z3463⟩,⟨Z654,Z1506,Z2368,Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),(R u55 Z2704 55),Z3929⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4029 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2091,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,Z1398,Z2257,Z3559⟩,⟨Z695,Z1539,(R (R Z2460 u47 47) u64 64),Z3837⟩,⟨Z935,Z1872,(R Z2804 u117 117),Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2209574 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 827450) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189316623) (lf 14430126230) (lf 3457291)) (node (node (lf 43433863553039) (lf 136355146301546) (lf 43433863553039) (lf 43433863553039)) (lf 8120639541) (lf 12987084341976450596896) (lf 3293515)) (node (lf 117657878806662) (lf 127008023044231) (lf 68726792478797) (lf 3482023)) (node (lf 1859747) (lf 62128917192783) (lf 136905641320629) (lf 128653061865496))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (lf 132503030833297) (lf 66526963769369) (lf 3178789)) (node (lf 82208726765350394861289480) (lf 1548349) (lf 958565) (lf 3408215)) (node (lf 120407060603019) (lf 58829174300683) (lf 1080994218401956012) (lf 3187075)) (node (lf 127004935774343) (lf 132506252353681) (lf 13872528070710125068344) (lf 128653330300956))) (node (node (node (lf 92369178402950) (lf 131955757547606) (lf 92369178402950) (lf 92369178402950)) (lf 133052988022946) (lf 16980336853) (lf 3326257)) (node (lf 5570453523) (lf 1548473) (lf 66527500755017) (lf 3473761)) (node (lf 1288081172622131214) (lf 1679437) (lf 132506990543024) (lf 3277185)) (node (lf 15637881001) (lf 120410953392339) (lf 1711438235534458940) (lf 15033172003))) (node (node (node (lf 7453250302387237781643) (lf 133055940280416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622741) (lf 1135026967093543068) (lf 3178813)) (node (lf 117108525703317) (lf 11953940565911115726914) (lf 59930565173323) (lf 3211625)) (node (lf 123705863938201) (lf 12322848423588720623686) (lf 134156727763122) (lf 131951059927056)) (node (lf 3020251149) (lf 5973385237) (lf 3162371) (lf 13825065006)))) (node (node (node (node (lf 1204363) (lf 16241279034) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 53332287348821) (lf 3457297)) (node (node (lf 5301723143) (lf 138554572243056) (lf 5301723143) (lf 5301723143)) (lf 11511308765289616048152) (lf 1859683) (lf 3440975)) (node (lf 84628054252200188107210760) (lf 5436416071) (lf 110016382146554406048989228) (lf 3391859)) (node (lf 1417379) (lf 62128917192777) (lf 139104933028053) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 13825253454) (lf 11208351879) (lf 11208351879)) (lf 16174686353) (lf 1794139) (lf 3326245)) (node (lf 97317584773263) (lf 68723570860077) (lf 1612345848116297766) (lf 3211609)) (node (lf 1279039888305586188) (lf 99740291233316286277107722) (lf 62129722695761) (lf 3416479)) (node (lf 3825541159) (lf 1728595) (lf 136905574121656) (lf 138548935098396))) (node (node (node (lf 5033287691) (lf 123159932829786) (lf 5033287691) (lf 5033287691)) (lf 3825639475) (lf 16980336797) (lf 3473719)) (node (lf 12013723795) (lf 1515681) (lf 66528037642281) (lf 3162467)) (node (lf 157236471185422) (lf 5436448781) (lf 64329148555347) (lf 9663963152)) (node (lf 58827026571307) (lf 133604958691475) (lf 16980549821) (lf 15704342563))) (node (node (node (lf 86321394720907) (lf 15704342629) (lf 86321394720907) (lf 86321394720907)) (lf 16443154581) (lf 794719) (lf 3547567)) (node (lf 1677910023) (lf 56630151028807) (lf 1630362445917470762) (lf 3441003)) (node (lf 10805780625) (lf 114912858300615) (lf 68727597867123) (lf 85772107743256)) (node (lf 7315365933) (lf 2007253) (lf 3260675) (lf 827438)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 62125695688749) (lf 53332287348761) (lf 3490077)) (node (lf 113809185431687) (lf 16711622825) (lf 106994141370980030466244642) (lf 3178833)) (node (lf 101715094446217) (lf 7047094345) (lf 132507057873101) (lf 3309941)) (node (lf 1482925) (lf 132505178595533) (lf 1135041812513849524) (lf 10469457948))) (node (node (node (lf 13356032135) (lf 133054732320846) (lf 13356032135) (lf 13356032135)) (lf 7717953587) (lf 1558297154224275530) (lf 3359023)) (node (lf 7674566190327676371080) (lf 11658900734476825231388) (lf 127558852821190) (lf 3440987)) (node (lf 103914386186389) (lf 129207314784459) (lf 13577380161132188991536) (lf 3539325)) (node (lf 7046897705) (lf 63227623530515) (lf 2072701) (lf 1335354))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 7852204085) (lf 15101173917) (lf 3277113)) (node (lf 14161436819) (lf 103366442483872) (lf 136905372803303) (lf 3342691)) (node (lf 6509830173) (lf 1712333) (lf 1666395641519816754) (lf 9664225296)) (node (lf 58827026554891) (lf 133605361344659) (lf 25636634718) (lf 16241279011))) (node (node (node (lf 112710479093899) (lf 16912449637) (lf 112710479093899) (lf 112710479093899)) (lf 3825524759) (lf 6376054863) (lf 3260741)) (node (lf 188435) (lf 56630151012359) (lf 129758144512202) (lf 3178861)) (node (lf 1335331) (lf 114363102445710) (lf 68727329415221) (lf 10201022488)) (node (lf 12685025453) (lf 48934106587159) (lf 3416479) (lf 16241279022)))) (node (node (node (node (lf 4764917767) (lf 15704342595) (lf 4764917767) (lf 4764917767)) (lf 11215841098488869093392) (lf 53332287332377) (lf 3440927)) (node (lf 113259295359110) (lf 1414163272303001642) (lf 133056612294818) (lf 3227987)) (node (lf 828746454143238280) (lf 58829174317131) (lf 139104396091597) (lf 3408249)) (node (lf 6912548903) (lf 132505178595473) (lf 66528306077753) (lf 119857237147676))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 7718002739) (lf 15101288661) (lf 3506479)) (node (lf 7674638256168252833928) (lf 16980091053) (lf 1908841) (lf 3318163)) (node (lf 12684861589) (lf 129206509461643) (lf 132507057856689) (lf 3441023)) (node (lf 12416589993) (lf 63228026183699) (lf 68727329366077) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 15033213024) (lf 13624270987) (lf 13624270987)) (lf 12685058227) (lf 1135030266031145164) (lf 3440955)) (node (lf 46731190542357) (lf 811075) (lf 131957033582760) (lf 3457383)) (node (lf 18143888220177) (lf 15906480269) (lf 134706483716275) (lf 123154966773776)) (node (lf 94569476931722) (lf 1744981) (lf 8658034801) (lf 16912449571))) (node (node (node (lf 1171471) (lf 136354877866086) (lf 1171471) (lf 1171471)) (lf 170428060712982) (lf 53332287299617) (lf 3211591)) (node (lf 712727) (lf 98531217821732469624815622) (lf 129207784521898) (lf 3285391)) (node (lf 811043) (lf 62127843434573) (lf 112434676543674628493180980) (lf 119856968712216)) (node (lf 15906218125) (lf 12617996332616565440534) (lf 3547567) (lf 13825065018))))) (node (node (node (node (node (lf 1138823) (lf 15435874362) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 118211594469526) (lf 3244301)) (node (node (lf 3154239499) (lf 138554169589866) (lf 3154239499) (lf 3154239499)) (lf 3825541145) (lf 106390194929471083827036192) (lf 3342667)) (node (lf 1253401) (lf 117661570228358) (lf 68726792478765) (lf 3506545)) (node (lf 434217) (lf 53331750412305) (lf 139104664576213) (lf 131951596797976))) (node (node (node (lf 11208302727) (lf 117661569302606) (lf 11208302727) (lf 11208302727)) (lf 11879653521) (lf 66526426767385) (lf 3227941)) (node (lf 82209907429036952849072140) (lf 33539064504349) (lf 1892455) (lf 3424599)) (node (lf 85772310036618) (lf 58829979607051) (lf 1135037413930401964) (lf 3219847)) (node (lf 92370185240710) (lf 1008921229322190992) (lf 13872528070709319761976) (lf 131951865233436))) (node (node (node (lf 1138699) (lf 133055269191766) (lf 1138699) (lf 1138699)) (lf 1089970077883973778) (lf 14698586269) (lf 3424565)) (node (lf 10134659219) (lf 1548465) (lf 66527500754985) (lf 3490145)) (node (lf 157236471267350) (lf 5436448843) (lf 132506722107568) (lf 3309953)) (node (lf 15637749897) (lf 133605092925651) (lf 1711436585663037500) (lf 15033720928))) (node (node (node (lf 15944059559947) (lf 136354475212896) (lf 15944059559947) (lf 15944059559947)) (lf 16443187381) (lf 6510338139) (lf 3309885)) (node (lf 954862087519248530) (lf 1745101) (lf 59930564976683) (lf 3309929)) (node (lf 10805813393) (lf 12322848423588720623630) (lf 1099011914909499570) (lf 133050571571216)) (node (lf 7315234859) (lf 1745107) (lf 3187075) (lf 14362001454)))) (node (node (node (node (lf 1335435) (lf 16643981370) (lf 1335435) (lf 1335435)) (lf 1360112928808026126) (lf 48934106603545) (lf 3375385)) (node (node (lf 5301985295) (lf 136355683172466) (lf 5301985295) (lf 5301985295)) (lf 12416622745) (lf 63229100089443) (lf 3457359)) (node (lf 84122774184073) (lf 5973286983) (lf 110016824868412175078228012) (lf 3424627)) (node (lf 1482915) (lf 62128917192721) (lf 139104933028021) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 126457662455886) (lf 13355835527) (lf 13355835527)) (lf 1080961228892078224) (lf 1558297154224275530) (lf 3162411)) (node (lf 114909770817679) (lf 68723570860061) (lf 1612345848116068390) (lf 3277145)) (node (lf 1279055281669775380) (lf 120410416455883) (lf 62129722695729) (lf 3441021)) (node (lf 7046766631) (lf 50033618231379) (lf 16712106168) (lf 376867))) (node (node (node (lf 5033517067) (lf 14630559834) (lf 5033517067) (lf 5033517067)) (lf 4094074931) (lf 16980386005) (lf 3506487)) (node (lf 14161207443) (lf 1450145) (lf 108807456308923179341512744) (lf 3228003)) (node (lf 1318945) (lf 14027432139) (lf 64329148424243) (lf 10939924496)) (node (lf 58827831877675) (lf 133605361377491) (lf 16980484285) (lf 15704809578))) (node (node (node (lf 95117487743115) (lf 16107044965) (lf 95117487743115) (lf 95117487743115)) (lf 9002857885867424759956) (lf 6376087639) (lf 3178821)) (node (lf 204823) (lf 56630687899719) (lf 1630362445917274154) (lf 3457387)) (node (lf 123705863905425) (lf 114363102478534) (lf 66528306159701) (lf 10200834072)) (node (lf 11879686315) (lf 1745045) (lf 3293443) (lf 15435874350)))) (node (node (node (node (lf 1543626759) (lf 14630469699) (lf 1543626759) (lf 1543626759)) (lf 26941189333009) (lf 48934106505241) (lf 3522845)) (node (lf 79174434898054) (lf 16711622809) (lf 133606435250403) (lf 3211601)) (node (lf 6789122479188201341064) (lf 5436416009) (lf 132507057873069) (lf 3342709)) (node (lf 98967590600866) (lf 114912858316945) (lf 1135043461982617780) (lf 10469531676))) (node (node (node (lf 13745036271623) (lf 136353267253326) (lf 13745036271623) (lf 13745036271623)) (lf 63225878454323) (lf 14698569931) (lf 3408175)) (node (lf 7674638247921714299016) (lf 12685058205) (lf 127558852821158) (lf 3473755)) (node (lf 103914386186381) (lf 129206375243915) (lf 13577380161132188794928) (lf 3359103)) (node (lf 11879653543) (lf 63228026216531) (lf 70926889558125) (lf 1335363))) (node (node (node (lf 13624254603) (lf 133055537627226) (lf 13624254603) (lf 13624254603)) (lf 7852236853) (lf 16980385949) (lf 3309881)) (node (lf 1220629) (lf 581699) (lf 132506789404841) (lf 3359079)) (node (lf 2214797329) (lf 15906513101) (lf 1666395641519685682) (lf 113259361976336)) (node (lf 90067113590792198824411146) (lf 981902380739747986) (lf 8658067577) (lf 16241680498))) (node (node (node (lf 95118293082253) (lf 128658296356966) (lf 95118293082253) (lf 95118293082253)) (lf 3422871575) (lf 778327) (lf 3293509)) (node (lf 5838659603) (lf 56630687883271) (lf 129758144512170) (lf 3244397)) (node (lf 319523) (lf 113813011087502) (lf 68727597867093) (lf 10201096216)) (node (lf 11879686285) (lf 12617996333166656897094) (lf 3449251) (lf 16643981358)))) (node (node (node (node (lf 4765048839) (lf 16107044931) (lf 4765048839) (lf 4765048839)) (lf 11216124826914660876304) (lf 66526426865689) (lf 3473695)) (node (lf 1187857) (lf 172627352576050) (lf 827491) (lf 3277139)) (node (lf 828750302635278472) (lf 58829979623499) (lf 139104396091565) (lf 3424633)) (node (lf 3154436103) (lf 132506252353741) (lf 66528305946681) (lf 123155772080156))) (node (node (node (lf 92919001325703) (lf 14362124374) (lf 92919001325703) (lf 92919001325703)) (lf 7717937171) (lf 15101288653) (lf 3522863)) (node (lf 1204243) (lf 16980091037) (lf 66528037642343) (lf 3375457)) (node (lf 6936696433977169445004) (lf 129207314768011) (lf 132507057660081) (lf 3473791)) (node (lf 11879653513) (lf 102157552558725185994768402) (lf 1711438235534524524) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 126458870415456) (lf 11476885643) (lf 11476885643)) (lf 12148170901) (lf 1008926177527169180) (lf 3473723)) (node (lf 86321931657363) (lf 630857) (lf 136355080093864) (lf 3506535)) (node (lf 53328528777241) (lf 1695823) (lf 134706483585203) (lf 9664503824)) (node (lf 1417261) (lf 5973385299) (lf 8658034785) (lf 16912769148))) (node (node (node (lf 25839664226315) (lf 138553901154406) (lf 25839664226315) (lf 25839664226315)) (lf 170427658059798) (lf 12987084341976450662480) (lf 3342663)) (node (lf 118207768879251) (lf 127008023109831) (lf 1941613) (lf 3375473)) (node (lf 1368227) (lf 44535523155985) (lf 112434676557187076642734132) (lf 123155503644696)) (node (lf 8707709976289488486540) (lf 118211661586583) (lf 3383707) (lf 14362001466))))) (node (node (node (node (node (lf 1204359) (lf 15704342586) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 14430027926) (lf 3326221)) (node (node (lf 5301723147) (lf 133057014022256) (lf 5301723147) (lf 5301723147)) (lf 8120639529) (lf 15101206689) (lf 3359055)) (node (lf 84628054144109948558278664) (lf 126457663250566) (lf 68727060930637) (lf 3539313)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 139104664576181) (lf 133051108442136))) (node (node (node (lf 13355786375) (lf 119860592590926) (lf 13355786375) (lf 13355786375)) (lf 16174686377) (lf 103972048137830297584173128) (lf 3260709)) (node (lf 97316511015053) (lf 68723570860085) (lf 57731273482279) (lf 3490135)) (node (lf 119857170497674) (lf 99739700883462732043010058) (lf 1135039063399170220) (lf 3375485)) (node (lf 1384489) (lf 1080978823360118928) (lf 136905641238713) (lf 133051376877596))) (node (node (node (lf 1006739467) (lf 136353804124246) (lf 1006739467) (lf 1006739467)) (lf 133052920774802) (lf 16980336845) (lf 3408183)) (node (lf 12013707411) (lf 1548449) (lf 57731273269289) (lf 3514795)) (node (lf 157236471267342) (lf 7315497035) (lf 1085497268139327664) (lf 83572547584016)) (node (lf 1400875) (lf 118211795902611) (lf 16980549869) (lf 1335397))) (node (node (node (lf 24740957921293) (lf 138553498501216) (lf 24740957921293) (lf 24740957921293)) (lf 12685058197) (lf 6510338135) (lf 3326269)) (node (lf 1237015) (lf 1736908) (lf 58830516477995) (lf 3342697)) (node (lf 123705863938193) (lf 12322848423588720590862) (lf 133605831098546) (lf 136349106503696)) (node (lf 4094042157) (lf 16443416787) (lf 3195139) (lf 14630469678)))) (node (node (node (node (lf 1335443) (lf 16912449594) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 53332287348809) (lf 3424537)) (node (node (lf 81605370723237347941498886) (lf 138554706460786) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 16711622837) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 101715094462613) (lf 7047028807) (lf 110016824881924623227781164) (lf 3539315)) (node (lf 1417385) (lf 101553901350691461298487368) (lf 136905641074869) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 128656685744206) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 190221820584018) (lf 3309867)) (node (lf 97316510998665) (lf 68723570810909) (lf 1612345298024710182) (lf 3359067)) (node (lf 1279055281669775372) (lf 129206509478091) (lf 70926084186161) (lf 3473789)) (node (lf 3825606697) (lf 63227757764691) (lf 16712007864) (lf 1335342))) (node (node (node (lf 9814001136676590682123) (lf 126458467762266) (lf 9814001136676590682123) (lf 9814001136676590682123)) (lf 3557187605) (lf 15101239453) (lf 3522871)) (node (lf 12013756563) (lf 12685090993) (lf 108807751456828358694338600) (lf 3260771)) (node (lf 2214830105) (lf 1679563) (lf 63228563054643) (lf 9664053264)) (node (lf 32438747488267) (lf 120410953375891) (lf 139104597409980) (lf 16107044899))) (node (node (node (lf 112709673787531) (lf 16241279077) (lf 112709673787531) (lf 112709673787531)) (lf 3825623079) (lf 6376087631) (lf 3195205)) (node (lf 5838675991) (lf 56630687948871) (lf 1630361895557480490) (lf 3506539)) (node (lf 15100813465) (lf 936862535504150670) (lf 66528306159669) (lf 10939990040)) (node (lf 12684992683) (lf 1761367) (lf 3326211) (lf 15704342574)))) (node (node (node (node (lf 4764852231) (lf 15033172035) (lf 4764852231) (lf 4764852231)) (lf 62125695688745) (lf 66526426882073) (lf 3359007)) (node (lf 113259362508938) (lf 1116994424494424216) (lf 128658297348258) (lf 3244369)) (node (lf 720660063086346376) (lf 1663051) (lf 139104127639757) (lf 3252619)) (node (lf 1368103) (lf 132506252353743) (lf 2039929) (lf 113260167282716))) (node (node (node (lf 22541666230281) (lf 138552290541646) (lf 22541666230281) (lf 22541666230281)) (lf 63225475784723) (lf 14698569883) (lf 3440943)) (node (lf 7674638256168252850316) (lf 16980091061) (lf 127558852591782) (lf 3490139)) (node (lf 103914386137229) (lf 129207314800843) (lf 13577380161131920359472) (lf 3383707)) (node (lf 12416524455) (lf 50033618214931) (lf 70926889558077) (lf 13825064995))) (node (node (node (lf 10403045515) (lf 136354072559706) (lf 10403045515) (lf 10403045515)) (lf 93091568025198314593337364) (lf 16980287645) (lf 3359035)) (node (lf 15944596496403) (lf 614467) (lf 136904835915945) (lf 3408231)) (node (lf 6509830169) (lf 1941709) (lf 1666395090623021106) (lf 117657408552976)) (node (lf 90068884478223274941366282) (lf 1089988771796639890) (lf 8658067569) (lf 16643981347))) (node (node (node (lf 112710479126669) (lf 131956831289446) (lf 112710479126669) (lf 112710479126669)) (lf 170428060811302) (lf 778319) (lf 3342661)) (node (lf 188423) (lf 98530627489893313900199942) (lf 1062978719843958954) (lf 3309933)) (node (lf 352291) (lf 1712209) (lf 68727597867061) (lf 113259898847256)) (node (lf 15906250925) (lf 12617996333166656897046) (lf 3482023) (lf 16912449582)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16241279043) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879686289) (lf 66526963769417) (lf 3490079)) (node (lf 44531361882121) (lf 172627352576042) (lf 860261) (lf 3342675)) (node (lf 828750302635262088) (lf 58829979639883) (lf 132507057627309) (lf 3449251)) (node (lf 6912598055) (lf 123709085556881) (lf 13872528070710125199448) (lf 10469810204))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 133602810945683) (lf 16980386011) (lf 3178801)) (node (lf 5570207763) (lf 139100905906333) (lf 62129454243913) (lf 3408225)) (node (lf 2214780943) (lf 981897982156300426) (lf 132506990739664) (lf 3506559)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 14020102025498824900668) (lf 14630469667))) (node (node (node (lf 13624369291) (lf 128657893703776) (lf 13624369291) (lf 13624369291)) (lf 16443154611) (lf 1135030266031145116) (lf 3506491)) (node (lf 117108257235091) (lf 696393) (lf 136355549880488) (lf 3539303)) (node (lf 88521223381137) (lf 44535523139655) (lf 134156727894226) (lf 126453501706256)) (node (lf 3288703019) (lf 7852433491) (lf 8657969249) (lf 475182))) (node (node (node (lf 3154255887) (lf 131957099724906) (lf 3154255887) (lf 3154255887)) (lf 1515577) (lf 12986944728738332016672) (lf 3162443)) (node (lf 118207768879239) (lf 118211393151111) (lf 68727060930667) (lf 3408241)) (node (lf 1400995) (lf 53331750412361) (lf 139104933028083) (lf 10201374744)) (node (lf 26941189349415) (lf 14430126278) (lf 3424519) (lf 14630469690))))) (node (node (node (node (node (lf 1335431) (lf 16107044922) (lf 1335431) (lf 1335431)) (lf 1360113478899417102) (lf 118211594469526) (lf 3326223)) (node (node (lf 3154239495) (lf 136355548954736) (lf 3154239495) (lf 3154239495)) (lf 8120639513) (lf 15101198496) (lf 3408207)) (node (lf 84628054252200188107210772) (lf 126458200121478) (lf 68727060930605) (lf 3359091)) (node (lf 1384611) (lf 62128917192781) (lf 134706483601589) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 123159127523406) (lf 10134610055) (lf 10134610055)) (lf 132503030800529) (lf 103972048106303450790821912) (lf 3309861)) (node (lf 114908697059465) (lf 33539064438813) (lf 1612345848116297798) (lf 3178841)) (node (lf 1286173) (lf 99740291179273090748661770) (lf 1974385) (lf 3391869)) (node (lf 3288670247) (lf 1080987069898653840) (lf 16712106216) (lf 136349911810076))) (node (node (node (lf 2885804043) (lf 138552827412566) (lf 2885804043) (lf 2885804043)) (lf 1482805) (lf 14698520733) (lf 3424567)) (node (lf 10403111059) (lf 1515697) (lf 66528037642313) (lf 3539297)) (node (lf 1288081172622131214) (lf 7315529805) (lf 1990771) (lf 85771570872336)) (node (lf 32438747504683) (lf 133605361361107) (lf 139104664527037) (lf 15436374118))) (node (node (node (lf 9887797121271134789642) (lf 15435874405) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 16443220149) (lf 6510338127) (lf 3350935)) (node (lf 1677910035) (lf 1630279) (lf 1630362445917470794) (lf 3391851)) (node (lf 15100813469) (lf 12322848423038629232654) (lf 2007157) (lf 138548129792016)) (node (lf 7315267629) (lf 14295916693) (lf 3227907) (lf 15033172014)))) (node (node (node (node (lf 89070240874630) (lf 13825065027) (lf 89070240874630) (lf 89070240874630)) (lf 26941189365777) (lf 66526963769431) (lf 3391773)) (node (node (lf 113809185431691) (lf 138555109113976) (lf 113809185431691) (lf 113809185431691)) (lf 12416524441) (lf 106994141352965631956762658) (lf 3539279)) (node (lf 101715094462601) (lf 5973352521) (lf 139104396091627) (lf 3277173)) (node (lf 1482921) (lf 123709085573325) (lf 1135043461982863572) (lf 10469359644))) (node (node (node (lf 13355901063) (lf 131955220676686) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 190221820584010) (lf 3326251)) (node (lf 6493974569610265067656) (lf 68723570745373) (lf 128108608643271) (lf 3391835)) (node (lf 86322065875085) (lf 113813212455051) (lf 13577380161132188991568) (lf 3506557)) (node (lf 7046832169) (lf 63228026200147) (lf 136905574121656) (lf 475171))) (node (node (node (lf 10403029131) (lf 128657491050586) (lf 10403029131) (lf 10403029131)) (lf 4094107701) (lf 16980385997) (lf 3178809)) (node (lf 14161240211) (lf 12416589985) (lf 108807751488355205353373736) (lf 3309923)) (node (lf 2214830097) (lf 15906480331) (lf 1666395641519816786) (lf 9664151568)) (node (lf 58827831894059) (lf 133605092909203) (lf 1056863) (lf 16107462768))) (node (node (node (lf 95118293049483) (lf 16643981413) (lf 95118293049483) (lf 95118293049483)) (lf 3825623063) (lf 778331) (lf 3227973)) (node (lf 5838675991) (lf 47834057990151) (lf 130307900334283) (lf 3539307)) (node (lf 15100813457) (lf 114363102478478) (lf 68727329415253) (lf 10200924184)) (node (lf 15906218155) (lf 48934106587207) (lf 3350935) (lf 16107044910)))) (node (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 62125695688721) (lf 66526963769429) (lf 3408159)) (node (lf 113259362508934) (lf 33539064487979) (lf 133056343859362) (lf 3162451)) (node (lf 828750302635278484) (lf 50033081294923) (lf 139104127639725) (lf 3375481)) (node (lf 3154452519) (lf 123709085573265) (lf 66528306077785) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 119861129461846) (lf 40133852274697) (lf 40133852274697)) (lf 3959840787) (lf 120410617757850) (lf 3457327)) (node (lf 7674638256168252850312) (lf 12684992669) (lf 127008761233574) (lf 3539291)) (node (lf 10537312397) (lf 120410416439435) (lf 132507057856721) (lf 3408255)) (node (lf 15637749927) (lf 63227757748243) (lf 70926889492541) (lf 13825761358))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (lf 12416622771) (lf 16980222109) (lf 3391803)) (node (lf 29139004497941) (lf 680003) (lf 136905372803241) (lf 3424615)) (node (lf 6509830161) (lf 1679501) (lf 134706483716307) (lf 119856431841296)) (node (lf 90068884532266470469812234) (lf 1089990970819895442) (lf 8658067553) (lf 16644333688))) (node (node (node (lf 918828892453707914) (lf 133056342933606) (lf 918828892453707914) (lf 918828892453707914)) (lf 170428060811286) (lf 1843297) (lf 3162439)) (node (lf 5838659591) (lf 98531217785703672605851654) (lf 129758144315562) (lf 3342701)) (node (lf 417827) (lf 53331750412365) (lf 112434528969722038816768052) (lf 117657945423896)) (node (lf 15906349229) (lf 12617996333166656798742) (lf 3514795) (lf 548922)))) (node (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 16174686381) (lf 53332287234073) (lf 3522847)) (node (lf 44533509398537) (lf 172627285393450) (lf 893029) (lf 3359063)) (node (lf 120407060603027) (lf 50033081278475) (lf 139104127393965) (lf 3506553)) (node (lf 6912532487) (lf 132505178579089) (lf 13872528070710125199416) (lf 126454307012636))) (node (node (node (lf 92368641532038) (lf 128657222615126) (lf 92368641532038) (lf 92368641532038)) (lf 98968060313746) (lf 15101288605) (lf 3244337)) (node (lf 5570224147) (lf 1135011022027194524) (lf 62129454243881) (lf 3440993)) (node (lf 157232310435854) (lf 1053962173263995018) (lf 132506990739632) (lf 3539327)) (node (lf 12416524425) (lf 102158438020455122562727954) (lf 1711438235534524476) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 131956428636256) (lf 13624500363) (lf 13624500363)) (lf 12685090997) (lf 1135030266031079580) (lf 3522875)) (node (lf 99516339658901) (lf 696397) (lf 1925227) (lf 3178857)) (node (lf 10805813401) (lf 44535523139599) (lf 134156727894194) (lf 128652524994576)) (node (lf 4094009387) (lf 7852466261) (lf 14167680481138641338464) (lf 548910))) (node (node (node (lf 5301739535) (lf 133056611369066) (lf 5301739535) (lf 5301739535)) (lf 3825639449) (lf 12987084341976450662432) (lf 3244363)) (node (lf 83573018345606) (lf 127007486173319) (lf 62129722712109) (lf 3457393)) (node (lf 1466531) (lf 44535523123217) (lf 136905641320661) (lf 126454038577176)) (node (lf 26941189349391) (lf 118211594469526) (lf 3391755) (lf 15033172026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a448c3cb07f9 0x142a449c759042e 0x119c1b0450b893e 0xb6425348958702) (w 0x5e4254489785a6 0x1f4103489982e6 0x227639a86d29137 0x18d244fc7350c29)) (q (w 0x228e36b88a18e3a 0x229642d84bb10c5 0xdba453c0570125 0x1c7438d48a98726) (w 0x22b624984b09157 0x1672318c7350c61 0x227c35d48af8976 0x1742459c1471163))) (q (q (w 0x1cca45ac5fb0e66 0x22e635d88b78e6a 0x120e24188bb8ba2 0x195245ec89d0e2d) (w 0x17d436c46558e6a 0x1c5a460c4ad117f 0x230e2e888b7916e 0xdc2462c1b709b9)) (q (w 0x1cd437d48c7804e 0x232e1c982e49193 0x187a466c32f05c9 0x67410248cf8bf2) (w 0x234e2ab84f091a3 0x1742318c6310df5 0x17e439f48d58e7a 0x186a30fc61f0ba2)))) (q (q (q (w 0x212246bc6370e02 0x81a46cc46908de 0xbec3ae48db839e 0x98c2c948dd8eaa) (w 0x14bc46486d291bf 0x23861c882e49193 0x235c0a248e3860a 0x554075814691cb)) (q (w 0x23a612b823e91cf 0x23ae0f681ef0b99 0x1582476c50f0a79 0x143c27848ef8afa) (w 0x23ce15d880c91e3 0x23d639387290d79 0x47247bc395090d 0x17ec39248f9851e))) (q (q (w 0x23ee36286c28bf7 0x1cec47ec7010d15 0x1a36362868c91ff 0x18522f9c5f30c8d) (w 0x22c424046158bf6 0x47c090800e9203 0x241639a86ac9207 0x195a483c5f70cb9)) (q (w 0x242e30b89098e52 0x3a483c9070d69 0x241439247bf8f7e 0x243e3ed800e921b) (w 0x3a488c7c3001d 0x17bc33a47b18f62 0xb92489c62905c2 0xdaa48ac44f0896))))) (q (q (q (q (w 0x10ec172491785f6 0x246e39c85d09233 0x9e248ec5f50c6d 0xe3c172491f84fa) (w 0x11d423988229243 0x2496116829a9247 0x9e4493c5f70c95 0x1c7435149298c3a)) (q (w 0xfdc496c6191257 0x24c639a869e925f 0x9ea499c5f30c31 0x402493c61d124e) (w 0x1c0439d4935818e 0x18de2e88637126f 0x17e431d49398412 0xb9249dc2090c77))) (q (q (w 0x1ca43934445888a 0x18762fb861c927b 0x17de2fb86c30901 0x64a0a0c92f0281) (w 0x19ac17047bb8f76 0x1f6e3ed8192927f 0x17be0c285ef0c51 0x157a314c57d0b55)) (q (w 0x124c27949418afa 0x17c4357842c9287 0x251623284808be3 0x1a1635d87350d09) (w 0x1a844a3c7290d5d 0x4fe499813e9293 0x252e41a83951111 0xd944a6c8fd0c35)))) (q (q (q (w 0x2104268883c929f 0x175c2e9886292a3 0x17642ee886292a7 0x2286450864692ab) (w 0x255e3c485d50f05 0x9941f5813901c5 0xdac02c809284cb 0x1c74344495986e2)) (q (w 0x256e23a87e08d13 0x2576239846f106d 0x12aa4afc46f10a9 0x1eb400749618976) (w 0x1ede3db800e92c7 0x259623984691071 0x21724b3c46910b5 0x25a623488610916))) (q (q (w 0x21e23e1c4690f85 0x51a4b5c85b0bb6 0x150a4b6c20911ae 0xf1420048e391c6) (w 0x25c626d853e92df 0x51a39ec6c50e79 0x176c44349738c3e 0x1bfa4aac95510be)) (q (w 0x103c3f949758bea 0x7dc27b49778fc6 0xd4c292497983da 0x25f617183a692f7) (w 0xa724bfc2ff06e1 0x260e1558981839e 0x26160c681910529 0x2ba385c71d0e15)))))) (q (q (q (q (q (w 0x1c1a4c3c05100ae 0x13ec29f49898e6a 0x263639486449317 0x17ec383498f8e12) (w 0x1c1e17e83728bf7 0x167c2dd893d0e31 0x264645082748e33 0x228410549938416)) (q (w 0x265e39085e0932b 0x26660c280010c42 0x167a0e4c1c903a2 0x1ca438441d18972) (w 0x15444c782769337 0x26762a0885e931f 0x24cfc20d0a81 0x1b522f0c5e30bc2))) (q (q (w 0x24f437e45e39212 0x268601783708dfb 0x154a4d1c5670b79 0xc1c1b949a58ad2) (w 0x26a63948632934f 0x73c3f946578cae 0x15c0ec49ab9016 0x9c063800e935b)) (q (w 0x26c60ce820a935f 0x1e622fcc5f90cbd 0xaac2df49b38556 0x26de0ce84ac936b) (w 0x1c9224bc181092d 0x26ee14d89b98caa 0x16fa2fac5f50c91 0xcd41b949bb9376)))) (q (q (q (w 0x15c02c84f8937b 0x270628784f2937f 0x270e2348475104d 0x15524e2c8d9066a) (w 0x110422249c78472 0x1f0e3e1800e9393 0x3ac09fc13f04ed 0x18824e6c2871397)) (q (w 0x273e0c286970e42 0x1f9a384c9a90e11 0x11a442e49d188d2 0x275638086ea93a7) (w 0x9d42fac5f50db1 0x8e414d49d7895a 0x276e0e784ea93b3 0x19144eec7290dcd))) (q (q (w 0x278611180ae93bf 0xa624f1c53b0a41 0x18c410349e58bf2 0x1b9e4d486e68c63) (w 0x26424d4c4fb0a79 0x1c8434b4991833a 0x19f24f3c66b0d2f 0x10e448c467d8e42)) (q (w 0x27ae27e85c093d3 0x10da4f6c3e305c9 0x13f429949ef8796 0x27ce38e86d693e3) (w 0xb924fac2fb06e5 0x6f426d49f78656 0x101a4fcc53d0a82 0x228410249fb85fa))))) (q (q (q (q (w 0x27fe1ca854093fb 0x16424c6c98d0d5d 0x28062d385ad04c6 0x17d625585f504f1) (w 0x12e4501c5670b4d 0x281e25c85ac940b 0x169c2d581c109b1 0x282e1ca836a9413)) (q (w 0x9e23b6c76d001d 0x265c33548a19142 0xcc335c2e10002 0x42406c80d5006e) (w 0x26624cbc159020e 0x164a506c22f046e 0x4ea507c5c904ce 0x1002508c06f056e))) (q (q (w 0x61c0074a1387c6 0x28561a88486830f 0x1f8a489c9130309 0x9ea50bc7e108e2) (w 0x11ac3f249fd93fa 0xb8c22f4a198fc6 0x1b14381445d88ba 0x286e1e5840088bf)) (q (w 0xf1c50ec3e90ab9 0x288619a836a943f 0x288e2d381c10b55 0x48a512c34d086d) (w 0x3b40a14a27819a 0x1ca430b4a2988e6 0x173c0a981429457 0x174445b85a0945b)))) (q (q (q (w 0x11fa517c569116f 0x251c39b4a319176 0x28d62e8842b1467 0x9da51bc4630bae) (w 0xecc11c842d131a 0xc5c18f866a931b 0x28ee249855c9473 0x28a451ec90b0539)) (q (w 0x9dc4998146947f 0x290e1aa85229483 0x11ea522c2250a7d 0x13f427346858d0a) (w 0x29260128040948f 0x13442a14a4b837e 0x28ae51586ae949b 0x19aa527c42f0286))) (q (q (w 0xb92528c3b50756 0xc742174a538736 0x14f40fa8a4294ab 0x1c043594a578a86) (w 0x53c3b446eb8dd6 0x7c0204a598e8a 0xdba52dc0b9016a 0xfa52ec05d00aa)) (q (w 0x199c3414a5f837e 0x1a0e00083270bda 0xcb4530c51509e1 0x117e22f86c294c7) (w 0x299625e83890a5d 0x1582533c3cb0fc9 0x24cc13b4a69845a 0x29ae28787f49267))))))) (q (q (q (q (q (q (w 0x282412b85130325 0x1fba536c5ab1446 0x29ae2ec85d314d6 0x50a537c3810a5d) (w 0x134c259492f925e 0x29ce0a8878e94e3 0x1a9253ac1550edd 0xfdc39ec5d10e7a)) (q (w 0x29e630f814294ef 0x1cda53dc7370ba1 0x1744393c7270e52 0xb8253fc5bb14fb) (w 0xe408946758cea 0x11bc0aa8a789503 0x174449b86d89507 0x1fbc25d8937894e))) (q (q (w 0x2a1e47485aa950b 0x1584544c4010192 0x32407f4a8b8afe 0xdbc1cc8524951b) (w 0x1d343c7808f08aa 0x8fc0ab81510322 0x118c17187ad14f2 0x3c20080c901ca)) (q (w 0xfa42b084010192 0x1742547c7e50f5a 0x2a4e3808a918e76 0x121a542ca850fd5) (w 0x2a141ca8a9582da 0x129a54bc0ff08de 0x2a5a464c4bb1192 0x10041fe80c905ce)))) (q (q (q (w 0x15842448a8f0fce 0x2a2c3f983e90aba 0x169a545c7e50f5a 0x15fc5048a8f8a6e) (w 0x16ea54bc30706d6 0x160c3fa847b11ea 0x192413b48f58ace 0x1bfc07c827d0e02)) (q (w 0x2ac053852f0226 0x1fac3f783a70976 0x55c51840a786ea 0x13ec05383990e9a) (w 0x402053c22d08ee 0x29c3b740ab8192 0x1eb400780c51506 0x55c24140a781f2))) (q (q (w 0xdd4053808f0e9a 0x25dc3f987e30156 0x25dc47a82e30ac2 0xdac1b984fb06ea) (w 0x522053ca97060e 0x186c3f1807901f2 0x12ec29786ff0e02 0x29c3f38a0b0fde)) (q (w 0xdac1ba8a970fe6 0x2a2c50c830706e6 0x29e3f287eb09f6 0x169a055ca8d0ac1) (w 0x1c7436b84a70972 0x11b447ac5d10e72 0x12242bf87eb05da 0x1a92541c57f0aba))))) (q (q (q (q (w 0x3e453b46a58d8a 0x2a2e176846d14ef 0x1c9e2e887270b81 0x2a363f189771515) (w 0x1fac545ca8b0fc1 0xc141fe87e3152f 0x121a54cc7e5014e 0xdd41c2874d02d6)) (q (w 0x1b4c39a86fb0a5e 0x16ea369c4bb094e 0x1b5c2538a9b8b2e 0x1ce439a871d0e4a) (w 0x1fd454ec5d10e66 0x122436987ef0a1e 0x10543b783e90aba 0xbb423684fb1532))) (q (q (w 0x2a0c54687e70fe6 0x1f8418283fd0fc6 0x29e3f587e5014e 0x1cfa369c37506c1) (w 0x174414f8a838bf2 0xa6c4dc85c0951b 0x8b43ee8a998556 0x15843d689030f1e)) (q (w 0x10dc22083e90fea 0x22ba053c4fb014e 0x2a7e3f789039186 0x2872550c7ad047d) (w 0x1932053c0a709de 0x9dc39f864d8cd2 0xaac3c74aa38ba2 0x2a9e1558726954b)))) (q (q (q (w 0x2aa61fe802f0801 0x2aae1b7802b06d5 0xdd4556c8bb08f5 0x29da558caab155f) (w 0x2ac655887e105da 0xe542928191047d 0x2ace00287ad1556 0x1f9c1f48561152e)) (q (w 0x28642d882e31562 0x29c3f28aa90fc6 0x1eb45434a978fd6 0x25dc2bf85610afe) (w 0x2ac60538aa9000a 0xbb45438a9d0fe5 0x15842448ab30fc2 0x13ec3d683e90aba))) (q (q (w 0x1f8c2d8800505c6 0x1f9c3f580a71552 0x9f42cf4a9d9562 0x286454e8a969563) (w 0xdca54bc0a71552 0x27ee4fd82fd004e 0x1fca54ec50f1411 0xdcc1738a9d1192)) (q (w 0x2aac1ba83a70122 0x1fbc3f582e309f6 0x1f8c3f58a8b0a1e 0x160c2ae84891552) (w 0x28244bb43a7814e 0x2aa448a87e7074e 0x1fd4053850f0b06 0x2a821d3c7e5152e)))))) (q (q (q (q (q (w 0x13bc2ae85650b0e 0x29c00283a71193 0x140018122874f 0x2a2e155829a8247) (w 0x29c21b84430245 0x29c00288c9074e 0x14bc22f847a814f 0x1c6c38e86b0874f)) (q (w 0x1c6e326827a8d63 0x29e05384931439 0x15742b0849314d9 0x29c53587f30afe) (w 0xc141fe40a78f5a 0xb9c1fe48c99552 0xdac555830694d7 0x22c6458814494db))) (q (q (w 0x1d341c581570902 0x2aac03c800f011e 0x2a5e23187ad06de 0xb9254ec4010fc5) (w 0x27cc2534aa186aa 0x29e0538aa09567 0x2ad617283e51411 0x14bc37fca930dfd)) (q (w 0x2ade07c83f49527 0x1aec34fc7350d3e 0x1d3255cc37508f6 0x3e40a14abb82ae) (w 0x1cf639e83f2957b 0x29e053835513d9 0x16b255fc4bb094d 0x2b0626a84b3036a)))) (q (q (q (w 0x2ab2337c66f05c1 0x1bf42dd4ac38702 0xc41814ac58a5e 0x231425b4ac78966) (w 0x13442d348c58962 0x13c419688c89593 0xd441b74acb814e 0x2b3619684f700ae)) (q (w 0x14a4501ca030b75 0xdac17384a70972 0x1c9436b847b06ea 0x1ce439a871d0d76) (w 0x1fbc3f585d10e66 0x23ac0ec4acf88c6 0x2b3456787f50afa 0x23ae19684f70f5a))) (q (q (w 0x11e41b7807912e5 0x3ec53a4acf86ea 0x2aea568c7ad001e 0x2b440048a970726) (w 0x1cd435d8acf0902 0xcb423185d10e66 0x27ec475840101ca 0x12243f780a7065a)) (q (w 0xc5427b48eb9596 0x2322565c1c5152f 0x1002475c2e511d6 0x1eb41b78a5d135e) (w 0x289419883511192 0x23ae17288eb0fca 0x52c3f2846f12e5 0xdbc24380790876))))) (q (q (q (q (w 0x23240728921065a 0xb9447587e70802 0x26be48a87e691d7 0x2b3e2ea85dd0fea) (w 0x28e4569c0f307f1 0x1244256819f14a2 0xb8433986b90d9e 0x22542068409063e)) (q (w 0x1a8c36b868b08f6 0x1cd438e87010d76 0x119439987390e76 0x251256ac38105da) (w 0x29b41ba83931576 0x1cd43f086bb065a 0x1f7c2e8873315aa 0xd0426f87e90f56))) (q (q (w 0x11943f587ef05ca 0x5444a24ad78fc6 0x174439987350d76 0x1e3c53687e10702) (w 0x1f94198844706a2 0x1fbc172846515ae 0xcb453644658fc6 0x2b5e1728921128b)) (q (w 0x14a42dd85671411 0xd342788489094e 0x1ccc39a872505da 0x174439c871d0dae) (w 0x29c3f78acf0fd6 0x2b6e07c83f895b3 0x12b425e819f14a2 0xc7c2788489094e)))) (q (q (q (w 0x1a2c56c8361062a 0x1c7438086a30dae 0x1f7c2e887390e76 0xb941a087e90f56) (w 0x2b5c3f082ed142e 0x1f8c2a384650fce 0x29c3f78acf11d6 0x10ec3f24ad98fd6)) (q (w 0x11943f38ad915bb 0x2b3c47582e50a8e 0x2b542e844658fde 0x1f9450c87e70fc2) (w 0xd444e4844f14da 0x1f7c23287f5069a 0x137c2a387e90f56 0x23ac3f182e50682))) (q (q (w 0x11963f587ef159e 0xeac07b8a39085d 0x1abc1f983f7076a 0x1c7435187370e52) (w 0x159c2dd46a38e72 0x2b5624484a691d7 0x1c7436b8a6b094d 0x13c424485d10e72)) (q (w 0x118c05382e5065a 0x1fcc25d85d915b3 0x6442c94adf8fce 0x3c06681d90ac2) (w 0x2b7c3f28a2500b6 0x1eb419689fb09ee 0x2b7e2d882e5014e 0xba4570c67305c1)))))))) (q (q (q (q (q (q (q (w 0x122431384a70d72 0x15d40d6855d030a 0x168c29a85670ae6 0x1c7c36d8703115e) (w 0x11ec28386c30d8a 0xe0425d85d9074e 0x1fac56f88c88e07 0x174238fc4650fde)) (q (w 0x1cec56e8adf88de 0xb9c25386d90e02 0xe3c278836b0912 0x1fbc25d85d9065a) (w 0x12242ae46d98fd6 0x129c572c56715c7 0x1c7438b86d7115e 0x176439987390e6a))) (q (q (w 0x9742c94ae78976 0x1742574c55d0aca 0x2322573c5d915ce 0xb94053871f0db2) (w 0x29b236cc4650fe6 0x1c0c3f0832d155e 0x1fa43d587df12ee 0x1fac3f985d90682)) (q (w 0x24da38fc7e308d6 0x2b5c49bc7e105da 0xb94235871f0fce 0x1fbc3f984bb0bb2) (w 0x16c457484890fd6 0x1c7e36c87e308ca 0x1f8450b89770e05 0xd4421d8a6d0fce)))) (q (q (q (w 0x1b6438f87e50662 0x1fac3f487ab0fbe 0x1fcc3f782e50682 0x2b643f346d988ca) (w 0x118c57387ea8e07 0x1c0c464471f8fde 0x11943f984bb0bb2 0x1fd448a87eb0fde)) (q (w 0xd4453647038db2 0xbb438f4ad7865a 0x1fac4bb8ad70fc2 0x27243f187e50fe6) (w 0x1f9438189af0fea 0xb9436c87f51392 0x7ac4d6446588ca 0xe4427b836f0a82))) (q (q (w 0xdf435146d9865a 0x1fa43d587df08f6 0x1cd435d85d708da 0x6ac26746a38e66) (w 0x12440d5c4a7095a 0x19cc35c86cf0dc6 0x1a8c206840905c2 0x174439c871d0dae)) (q (w 0x175c46487e305da 0x151c3f487ab0fbe 0x1654293834109be 0x1b643f0846d0fd6) (w 0x1eb405382e508ca 0x1a8e16584868ce7 0x1f9c36cc39b0a82 0x119417280a70ce6))))) (q (q (q (q (w 0x100407d876e8ce7 0xe444fc47038842 0x19cc23282e5014e 0x25dc55789f88e3f) (w 0x1f9c231871f1192 0x1fcc2e98465014e 0xe6c4fc471f8ce6 0x29c339871f0e67)) (q (w 0x64a339c46505ca 0x9644bc853d09ae 0x15842e6834d06a2 0xd444fc471f8afa) (w 0x1eb433987f50e3e 0x19ce23282e5014e 0xd440ec81eb0a81 0x13dc3d68a2500b6))) (q (q (w 0x279c170471f8662 0x19cc38f87e4935f 0x119605382e508ca 0x2822339c7ad1511) (w 0x8a43a6471f8afe 0x16aa56bc15713cf 0x1c7c2bf8541058e 0xa7c3ee4ad9814e)) (q (w 0x10ba573c22d038a 0x2b9c27b8aeb862a 0x1cd432e86ad15db 0x120436186bb0d8a) (w 0xdd41cc874d02ae 0x10a450c871f15b2 0x1b4c29e46ad814e 0x129c27b84b9062a)))) (q (q (q (w 0x197c36b868b15ce 0x1cec334871d0e02 0xbb42e8873f0e72 0x1f8c38f86ad0fc2) (w 0x29c2148a190fd6 0x1ab636286b48d17 0xc5414d8907085d 0x288c0c987dd12f2)) (q (w 0x1eb42e682a104b2 0x1a2a35ac22d0afe 0x29c35a87f50bae 0x1a2e3f384291432) (w 0x24dc1ca82c70a81 0x1c7430c8a2c8d6b 0x9dc1d086470e9a 0xa4c07c85410ede))) (q (q (w 0x12e413e86b5058e 0x1a2c2d38a090b56 0x10a433987e31432 0x157424487eb014e) (w 0x11942bf8561045a 0x10dc0668a868c8f 0x175c21c87e68ce7 0x1f841768a1711ea)) (q (w 0x2a243f18673066a 0x1742339c7eb0f5a 0x2a343ee468b9506 0x1ad611684f7038a) (w 0x1f9422086730fe9 0x157424485610c8e 0x9da323c4650afe 0x2a7c3f5467381f2)))))) (q (q (q (q (q (w 0x1cd623787e48d87 0x2bb239cc3e908c9 0x19a4394865f0d5e 0x15842e8873f0e6e) (w 0xa6a32fc0a70e72 0x1a141b0468b8d16 0xc5454289f906ea 0x1fac3f982ed0d6a)) (q (w 0x10e43f389770fc6 0x10dc02d8a268d0b 0x1abe19a844309ee 0x1abc3f088c90d09) (w 0x1194053865f0fca 0x157424485610c8e 0x232450b465f8e72 0x1a1435787348d0b))) (q (q (w 0x29c39c85610cbe 0x17c19e465f88ca 0x1b5a19ec4f309e2 0x112c3f346858d12) (w 0x1a262e985db0fea 0x1abe244831509e1 0x1ad656f88b90901 0x191c3f986890cbd)) (q (w 0x28cc216446588ca 0xbb41b046478ba2 0x1a261a682e48cbf 0x119424984f1143a) (w 0xbec1fe4465814e 0x1cde47f85d08daf 0x51239cc16f0e99 0x253c0a2473b80fe)))) (q (q (q (w 0x60424a47ad80fe 0x90e0bf8242892b 0x12620d1c17b0345 0x5f40ec44998302) (w 0x9160bf824483b3 0x8fa120c17f0481 0x5fc474423f82fe 0x23a61f48a0e9173)) (q (w 0x22ba0eac17503a9 0x127426548af8bb2 0x15e625085788997 0xca217cc2d305f1) (w 0xb54193432985aa 0xc9616a8324864f 0x13320ebc17503ad 0x127426744cd893a))) (q (q (w 0x15ee250857a899f 0x14322bbc4a10aed 0x127c284450d893e 0xefe16b83be8a13) (w 0xef21ddc2d70775 0x5d40e943bd85ae 0xbde16982f683a7 0x123a17ac2d305e9)) (q (w 0x5e4246448f82f2 0x12460bc8490891b 0x25ba473c46911cd 0x11bc0a148f581f6) (w 0x24de231842e91ff 0x1a0a4a7c17d1359 0x5d40e4468385aa 0x25be16a8a388393))))) (q (q (q (q (w 0x29424d6c4631461 0x17741d34a0f85ae 0x1eb623a87ac874f 0x235ac4690d69) (w 0x17b400045eb8bd6 0x17962f280008bdb 0x22f3c5e70001 0x17f400e40018bd2)) (q (w 0x17a6300804c803b 0x612026c5ff0099 0x188c0c245fd8c42 0x180631281848bff) (w 0x9520c2c6270309 0x19b417042558c86 0xb8633882e08c43 0x177a2e8c73f0ba1))) (q (q (w 0x1d0c2ef46238e82 0x183e394860e8bbf 0x1832026c7290099 0x1c7400e460d8e3a) (w 0x95638e8254803b 0x17a2304c7010c11 0x1b1430845e98e02 0x184e33486128c23)) (q (w 0x19da312c7210d91 0x1c8431546278e42 0x179639185e48c57 0x1b2a310c7230c41) (w 0x1c5434c46438e2a 0x179e38a85e68cd3 0x19ba2ffc7150bfd 0x1be4366466d8e2a)))) (q (q (q (w 0x637c80008cdf 0xb82300c6f90c01 0x1ae434042e18df2 0x17ae35c85ea8ce3) (w 0x181233bc6b915c1 0x199c30346058cce 0x18be333862e8c0f 0x1992320c6670c81)) (q (w 0x199c2f646658cce 0x5ee0bd800e8bdb 0x3a0c5c18b001d 0x5c400741818302) (w 0x5f60be800e82e3 0x3a0bfc17f001d 0x1ecc00741898312 0x1a063e2800e8ccf))) (q (q (w 0x3a34cc7c7001d 0x1f3c00746b98fa6 0x1b263c6800e8d8b 0x3a365c7d7001d) (w 0x1d2c00746cd8f96 0x1e0038192801f 0x64a005c00b0325 0xb64247400d801a)) (q (w 0x123616c848c8327 0x64a247c2d90921 0x126c24641938936 0x123e24d848e891b) (w 0x2af2248c35313c5 0x11bc52746f988e6 0x1c560a68a3e8e03 0x29da38ec5d71359))))))) (q (q (q (q (q (q (w 0x11ac4c6472188e6 0x1ad62eb86b48e47 0x13c2394c9ed08c9 0x251c53d473f869a) (w 0x1d0e1d486468e83 0x15c4b1474b88ca 0xb9c1b5478d86de 0x1f16237874a8f67)) (q (w 0x1f1456786d90fdd 0x10ec3f28729014e 0x22e42d546d98e52 0x1f1616585408e53) (w 0x197a3e3c34d13d9 0x24543fa465f863a 0x1a1e4a386868f97 0xdd41ca865f0fc1))) (q (q (w 0x63426d85428cbf 0x27e43e7c52303ea 0x1b6424a855c8fa7 0xf8c17283e90faf) (w 0x1c0bf498d85ca 0x11bc32349ad8016 0x1f9450bc3a913c7 0x3442af47d78fae)) (q (w 0xd542a04a2787a6 0x28542d582cf145b 0x174c3e54a338736 0x1f2c51987f28f97) (w 0x1f5c3e587f31412 0x113c57447cb931a 0xc3c489444f85c6 0x16741f081e1035a)))) (q (q (q (w 0xa7429785310b3e 0x25d4455812b025a 0x1cb439586130bf2 0x12ec27e85bf0e62) (w 0x295c3c787ef0556 0x1f7c3f4845106a2 0x1fd43f683410f56 0x263424a844e8c27)) (q (w 0x2a2c3ee444f8db2 0x1fd439885f90e57 0x12542b2822d0afa 0x1cb636c87cb089e) (w 0x1cb42df82ab0fb9 0x1fd42b384510f1e 0x26343e5844f0afa 0x114455285be889f))) (q (q (w 0x136c30987dc8e5b 0x24542c9818f048e 0x1fcc2b386d905c6 0x28540a587cb0fd6) (w 0x11bc21644db931a 0x1cb439289050c27 0x1fd41d487e50fba 0x159c4c684db0afa)) (q (w 0x1cca227c7cb089e 0x17643fa87ef0a32 0x263426dc7f30ba6 0x28a40728a9c8e5b) (w 0x170a399c5cf0286 0x24f414e842f09c6 0x1dba3ebc909128e 0x28540a5816d0e66))))) (q (q (q (q (w 0x1e3c15587d70c2e 0x173c2b387ed08a2 0x1cb42be87dd0fea 0x512396c98d0db2) (w 0x3ac38047339456 0x52c0b6876f0faf 0xa742e184e3142a 0x241415585f90e4a)) (q (w 0x1144216878f0d6e 0xea42b387ed0fca 0x136c2be87dd0fea 0x1f2c22785cf0e5a) (w 0x113e3f2898d0db2 0x113a26dc32b14d9 0x1fba227c98d0876 0x2872396c39b159e))) (q (q (w 0xf942b247cb87c6 0x25340a2498d8abe 0x23543568a54943b 0x29ec484872a9467) (w 0x28e602c833e8e57 0x1fd251fc37106d6 0x1cae2b0822d0e56 0x11b450c86d70fc1)) (q (w 0x1f943c7872b1433 0x112c22683e307d2 0x7d4291472b8872 0x2a42527c53d0a86) (w 0x1fbc5238a5193aa 0x96411f4a778fda 0xb94395844e9507 0x1704486842e8e57)))) (q (q (q (w 0x15fc564490d8556 0x2a261e186d6950f 0x1ce254ec3a915c5 0x1ce6467814500fe) (w 0x28540a58a550d6e 0x2a7e36c87ed0e56 0xdbc03c861f0289 0xe3c50a814b069a)) (q (w 0xe3e3958a9f0fc2 0x2a7e0c985ed0da1 0x29e237ec6fd0b79 0x17b434e4aa5829e) (w 0x3400389628d3b 0xea42b04ad98016 0xd8a570c22d15bf 0x287603f8385143a))) (q (q (w 0x1fb43f784fd0e4d 0x2b8e4dc829c8e4f 0x1fba573c4d114ad 0x12c1924aed89fa) (w 0xb2c2a14aef89d2 0xe3c56e4af189a2 0x10ec39a438f8e56 0x1fca1c7c72b071e)) (q (w 0x17542e987ef150e 0xe3c172844b0fea 0x2b9c3f9472b889e 0x2b3c3fa87ef0ba6) (w 0x1cb422786d9122a 0x191a1c7c38f0e56 0x2a943a646d98766 0x2324200839701ca)))))) (q (q (q (q (q (w 0x1e3c1f186d90fc6 0xb9421c87e5089a 0x1f94237838f0fe2 0x25ba396c2e50872) (w 0x10b421783b98772 0x1a1c2154aa588da 0xc7423683b30cbe 0x22ba32fc3950fc2)) (q (w 0xecc20a842d0d62 0x2b3e0728a788d63 0x1dbc35887e30802 0x10e43f283e302da) (w 0x1fd41c787f10ad2 0x1fbc3f582e50896 0x16ea358c4870296 0x11bc3584add89f6))) (q (q (w 0x1ac617284390fca 0x3b4216894907e9 0x16ea579c3b3082a 0x27e427d81430c2a) (w 0x2bcc3f1840101ca 0x15a41f1816d0ede 0x121c0a5838f0fe2 0x10e43f2844b0fea)) (q (w 0x1cb417287f30d62 0xb9421c87e508de 0x1f7439289b48c2b 0x1ac63c787f5116a) (w 0x1fc43f98569089a 0xb9422587f5071e 0x26d650c87e48e5b 0x10e41f186150e5a)))) (q (q (q (w 0x1c8c3ee461585ca 0x9f4149876f01de 0x29ec2a585f08e5b 0x10040728aa30d62) (w 0x17c613e872d0fc6 0x16aa358c2c9090d 0xfa41f1844b0be2 0xb9421c87e5089a)) (q (w 0x112e30a838f0fe2 0x10e422589b51411 0x185417283e907c6 0x1f8c32f87ec8897) (w 0x2a3c2f8c8c9067a 0x1f941f187f1072a 0x2b2424b87eb0872 0x1ac417283e9071e))) (q (q (w 0xb941f4844b0b56 0xa4456c444b8c2a 0xc1c1b84615851a 0x10b232fc0590006) (w 0x251c2df8a8b0a96 0x22d453d87251212 0x144c2a046b18556 0x152e2a585be8e5b)) (q (w 0x14924dac4fb1589 0x2bce27c8a1983de 0x1b5c1b4849709e2 0x19dc3714af587fa) (w 0x142433b86f495ef 0x2bee02c896295f3 0x2bf6176807f0281 0x244a57fc2390fb9))))) (q (q (q (q (w 0x14ba580c5070a0a 0x1ac43ee4b0389fa 0x2c1e16485ac960b 0xb242d54b0989a2) (w 0x1002586c3e51617 0x159c5624b0f8752 0x59c358878e958b 0x2c464858a8a8d63)) (q (w 0x2c4e07582390286 0x174258aca150895 0x2c543f0814b0e72 0xb9c1d483fc8e73) (w 0x139c0f1850c962b 0x1cfc19e4b1789da 0x2c6615a8ad88e7f 0x28d258dc9af0779))) (q (q (w 0x5417c4a35863a 0x2c76044866a85f3 0x22dc2ce81b10995 0x22ac24585490997) (w 0x1b843798b171236 0x28d41d786210cda 0x152653d89dd063a 0x150258bc2290a81)) (q (w 0x279e1ba838313ce 0x115c1724b1f88f6 0x5443c78b2188aa 0xe04592c4811647) (w 0x1fb2593c8d511f6 0x1202594c50f14aa 0x2ca45918b2b93ce 0x251c3f08b270fde)))) (q (q (q (w 0x1f9446a88fb14f6 0x29ec4a3842e9653 0x235447d8b24965b 0x13c418a842a964b) (w 0x119424983a9165f 0x2ca659487f49663 0x1f9a599c1c30235 0x17bc37b4b359652)) (q (w 0x235447d8b1e966f 0x2ce659889f8963f 0x152259dc22115b1 0x152623d837d06ee) (w 0x29fa59ec93d0b75 0x13ec05387f10ad2 0x14d40d6859e967f 0x12ec2464b418992))) (q (q (w 0x92c12785510b3e 0x19dc3678b41030a 0x16ec2df85070a0a 0x24f44ba841d082e) (w 0x2a44561870b1156 0xe042b4891b14f6 0x2d0c3a587f09687 0x1fa43ef87ab0fde)) (q (w 0x16ea3a5c7f30fda 0x15a45a18b4589fa 0x2cd25a3ca7b127a 0x2cd6214847706b6) (w 0x1f7c3d587f3168e 0x32c1eb4b478fd2 0x2ac25a4c40507fa 0x2b5c29f82d10972))))))))) (q (q (q (q (q (q (q (q (w 0x16fc27d82a11563 0x22ac59485690b76 0x1fcc53d893d1236 0x2d2e2878b2a9653) (w 0x16ec2df81e90a11 0x2d2c3fa85690a13 0x12041bb866d0de6 0xd6c3ef87e91652)) (q (w 0x107453d893d0fde 0x2ca63f687f3082e 0x29e40a280131549 0x2a963d587e90296) (w 0x105c5528a331651 0x18745a38429083a 0x1fcc46a88fb0d5a 0x1fd42878b1e954b))) (q (q (w 0x16ec25c89a8963f 0x2c7c2b48b298b3a 0x29ec49e891b1156 0x235447d847b06ea) (w 0x6c42818184963f 0x16742dd85bf049e 0xebc2b48a2f0cee 0x2c7c3f68a350a92)) (q (w 0x2a9423d837d06ee 0x29ec47d88ab127a 0x1f7c3f488d51236 0x2d1c3f787f30f56) (w 0x2a9657f85508a93 0x10b257fc02d0345 0x28cc3a54b1f8752 0x29c3f6474b966a)))) (q (q (q (w 0x2aea59ac7f11466 0x2ce41e182e5073e 0x251c47d8b2b08ca 0x1fb43f88a7b11aa) (w 0x25dc3a58b351466 0x7ac0ec474b8a92 0xd8c17c83609657 0x1d2c56142f993ce)) (q (w 0x2d1e114854293cf 0x2ce25a5ca330fd9 0x251c47d847b06ea 0x1d2c59a8a7b11aa) (w 0x279c3f785490fe2 0x124c57445499696 0xfdc00983668e97 0x124c27849e785de))) (q (q (w 0x168c1288578966b 0x160c1e1855c9673 0x2ce659c859c969b 0xfda5a7c5850abd) (w 0x2fc1df4b5181f2 0x1fb25a9c3f307ee 0x2d4c1ae80a709ce 0x24fc36786970326)) (q (w 0x1f7c3f4837d0cee 0x132a5aac7f109f6 0x2d4a265c91b1156 0xea42324b53935e) (w 0x2d663f883f316af 0x2d6e17283c708c9 0xeea5aec3a90ab9 0xeee2a8854f0182))))) (q (q (q (q (w 0x13c25afc3cb08c9 0x2a5b0c5110662 0x1241944b638566 0x29d25b2c36506c2) (w 0x258a53acad101fa 0x3940a14ad1879a 0x2da6173840496cf 0xa845b5c22905a1)) (q (w 0x15a45b6c5bf04fa 0x11245394b6f945e 0x2dbc5b8c7f514e7 0x52c23d83830e9a) (w 0x2354518893d11f6 0x15243f287f314f6 0x2d6a5b7cac30fde 0x2dce0538b350662))) (q (q (w 0x1f925acc2e716b1 0x2dd63f587f116e6 0x1b94281824f0bdd 0x16ec2df859d0362) (w 0x246c45588b70996 0x2c5a265ca7b127a 0x1fb4265857316aa 0x1fcc3d587e916ea)) (q (w 0x2b0c3f787e30a92 0x277448d892b16de 0xddc1be837514f6 0x23ec23d83830e9a) (w 0x2db445b44cb91aa 0x140e0a58a7b127a 0xbb4281857316a5 0x1fcc3ef87e90996)))) (q (q (q (w 0x2b0c3f787e30a92 0x246c4958a3116de 0xe0c3a6837706fa 0x2dc446a88fb08f6) (w 0x132e2a487e51462 0x295c5a9c4af07f9 0x12525aac3cb16be 0xf2c2ae8b5508ca)) (q (w 0x140c2b385690fe2 0x11ec1ba8a310b62 0x1d345b888d511f6 0x28c447d847b0706) (w 0x1fcc56187ef11aa 0x132e2a487e50996 0x1f7415582391375 0xcec21b81210f1e))) (q (q (w 0x15a43818aa912c6 0x14242fd83ba8677 0x1b3c37a8697091a 0xb92281c677127e) (w 0xcec1e085030682 0x10743ef87e909be 0x149c3f28417081e 0x1002281c4a30ad2)) (q (w 0x138417c450996ce 0x24fc33c86970776 0x16ec27d85010c42 0x2354385893d0d1a) (w 0x140c3f6891b14f6 0x10743ef87e90946 0x1fc42b48417081e 0x13c4219833a85f3)))))) (q (q (q (q (q (w 0xcee2b485bb09f6 0x122c28089af0775 0x24f42dd833b0fda 0x125c48d8a7b0e16) (w 0x1fc42b482f90fd6 0x10743f287df0fd2 0x2ac217cc417081e 0x13ec15085090296)) (q (w 0x174446785bb0b7e 0x29ec49e891b1156 0x14061168aa28677 0x140e2b3859b0ac2) (w 0xcea37ac7cb15d1 0xf2c20080e50a06 0x15243f2897705f2 0x1a7217cc7f30996))) (q (q (w 0x153c2a883bb0182 0x12b40218597033e 0x2aa41738963094e 0x1eac3ef870307fa) (w 0x1f9219dc417081e 0x1fd42a485039392 0x2dc217cc2f90d3b 0x1f7c3f484df1686)) (q (w 0x1fcc2a487e50f56 0xe0446a88fb0902 0x26be3f882f90fde 0x1a744ddc5691689) (w 0x24f43f889af0fda 0x1fcc17c87ef14f6 0x1e3c09089ee8d3b 0xb9c44a8151062a)))) (q (q (q (w 0xf2c20083fd14ea 0x1a3447d84810d3a 0xbe43f7838111aa 0x132c2a487e512ee) (w 0x132e0538b3485f3 0x157a2a4c25d047d 0x214335469d8ace 0x2cd41a6833c912b)) (q (w 0xc0420249af8926 0x2d0e48081429563 0x2d1607e80fb12c5 0x167a5aaca7d0b7d) (w 0x18940c94b678a56 0x2dbe45687ea96db 0xde45b8c5050a5d 0x2dd60728b0e86f3))) (q (q (w 0x2ca25bbc3a90aa5 0x1ce2594c93d1156 0xbe43f3873986b6 0x191e32387e485f3) (w 0x46c08e80c301c5 0x2dee5ba842c96f3 0x2df6223844305c9 0x13c427c83551431)) (q (w 0x2d9433e893e9433 0x17de2fb88d496ff 0x12cc25880310345 0xe0457387ee8063) (w 0xa4c3b74b8186ea 0x2e1656080309707 0x14f40dc8b3b0745 0xedc5694b878a7e))))) (q (q (q (q (w 0x1f8c1768ada95a7 0x13c256dc3a90fd6 0xddc44a4b898a22 0xd841b383ad06fa) (w 0xbb44f38ad307e6 0x279e02d81d8912b 0x2c725c5c40908f5 0x22541b38409010a)) (q (w 0xddc1be82ed15a6 0x2b4e1f48a00912b 0xbe458ec4d11592 0x10dc28989e6971b) (w 0x225418a84f109f2 0x1f7c3f487e315b6 0x125c3f587f10f56 0x2e3e4f688c895b7))) (q (q (w 0x125c5b0835b15b6 0x2a4447e891b1256 0x4e408e4adb971a 0x5445be878e971b) (w 0x2b6c5c9c4811723 0x16aa56dc8d511f6 0x23ec5c94b958b22 0x2b6c3f7838111aa)) (q (w 0x2b6256dc7e50fce 0xa4c2d64b978372 0x6e410f8ad89733 0x1f944e48ada9737) (w 0x2e762688b8495b7 0x1dbc5cfc4b91731 0x17dc37d81550a5e 0x2b441fe4ba1916a)))) (q (q (q (w 0x2e8e27e8ba095a3 0x74c2b882330aa1 0x1eac3f4862f0bde 0x19d42b785ba83a7) (w 0x14cc0ee84bf03a6 0xc6453284e90a5e 0x29dc1c084fd0642 0x122c3ef87e90fde)) (q (w 0x1c2c45a87250df6 0x1fb453d89dd1236 0x1a3444a836083a7 0x1c82190c2ed0d4a) (w 0x2e8c3f7456f85da 0x126417c8b81173a 0x6aa2b8c7f50fda 0x103420486770dc6))) (q (q (w 0xbb4190856f0632 0x122c3d587df0fd2 0xb9c56784048633 0x54450084b9094e) (w 0x2df4464878f07c6 0x149c4f983190fc6 0x122c0e988d51236 0x16541ad85710fd6)) (q (w 0x1fd43f687f105f2 0x1f9c3f28adb1392 0xc661988a6083a7 0x1f94190c43b0895) (w 0x1c2c2a741d383a6 0x1b640e9443b9236 0x2b745c3456f8fe2 0x16b42b3858d05c6))))))) (q (q (q (q (q (q (w 0x1fd42688ac91402 0x24dc35785508ae3 0x1f742d582390ace 0x55427d876f0526) (w 0x1fbc1c084811742 0x1c9435d835b0ae2 0x1c2c46a86ad116a 0x74c3f887e71236)) (q (w 0x2c7c464457185f2 0x74c46a86ad06b6 0x15be2b787e30ae2 0x12aa2b8cb7b0285) (w 0x281429746af8972 0x24f436089750b76 0x99c2c846c18d7a 0x28160f58a96912b))) (q (q (w 0x14fc2d6858b1735 0xbe428784d11592 0x2b3e30a85ac952f 0x2a5c56dcb270fdd) (w 0x16b254bc7e70ade 0xf408d4add8522 0x2c9e2c58ad8963f 0x2b6c39fc50f0e7d)) (q (w 0x74c1ad8429092e 0x15be3f3856f152e 0x1f7254bc2e30895 0x28543fa87f10d62) (w 0x112e2b781d30896 0x1ac626c818f0b21 0x112e2b789150895 0xc7446a86ad126d)))) (q (q (q (w 0x74c2258b4a8adf 0x112e11c855083a7 0x2b6e3ee85a70ace 0x2c5a1dcc3af0771) (w 0xdd42a04b4b8a22 0x2dee23f847b15ae 0xe0c2a082210e99 0x124c5c24b8786ea)) (q (w 0x2e8628e8ad89737 0x2b625d1c4fb0b99 0x13325d2c25f0572 0x50a266c57705ba) (w 0x13f45624ba781d6 0x134425787ef0aba 0xd6c25c88c91702 0x2b161fe87f50fda))) (q (q (w 0x2b9c5c0c35105c9 0x2c0e1c08b029753 0x11ec2dd83751351 0x2cc24d4c6bb0e4a) (w 0x2c0c29787ed09f6 0x1fbc37d86ad0702 0x12e426888b511aa 0x2eae3f381d305f2)) (q (w 0x2eb63f6831d126d 0x159c2dd84fb1662 0x235439286ad0b4e 0x1f9c17c81d3116a) (w 0x2d7451a4baf9756 0x13625d8c7ed092a 0xbe451187f5175e 0x7ac1a885409767))))) (q (q (q (q (w 0xb9418a84f70c2a 0x29c1d483c30856 0x16ac5d98bb108ca 0x1ab43f182f903a6) (w 0x2ec63fa8baf11aa 0x11941d48557165d 0x2ece1d488c8965f 0x13ec59787ed146a)) (q (w 0xd6c5d885670b76 0x22d439287e303a6 0x1fd45d788d50d5a 0x2ec659781d2975f) (w 0x15143a681b91675 0x2eb259dc3750706 0x159c2dd84fb1762 0x1c943568baf0b4e))) (q (q (w 0x1fd417c88b511aa 0xc5c33b4bad8fce 0xfcc215840d0812 0x123c2ae86cf0752) (w 0x2ebe244854709be 0x159c2dd84fb165d 0x129c2b787ed175e 0x1a9435689f305da)) (q (w 0x235448d87eb0e4a 0x1fa425c8bab116a 0x15be3f381d30fbe 0x2e0a597c5a705f1) (w 0x13ec5d84b838822 0x15bc59785670b76 0x235435688b50e4a 0x14f41f786d29757)))) (q (q (q (w 0x1c942dd84fb1352 0xc7451a84fd0fde 0x159c2dd8bab0fda 0x2354392868d165e) (w 0x2eb42b787e7116a 0x2d7c562456f8fea 0x2d7c3f246d38796 0x2b160e9856f1353)) (q (w 0x2ea424a85010ac9 0x2b143f684fd0fde 0x159c2bf827d0b76 0x39436985a70b5a) (w 0x1f9c17c83cb0802 0x74c2b787e50fea 0x2d82280c8b50e4a 0x1fac5ad82ed15aa))) (q (q (w 0x1faa369c4b909a2 0x19fc5b282ed16e6 0xde45c5840d0cda 0x1b4c3f783811586) (w 0xbe43ef87e909be 0x15bc3f287f50fce 0x22d437d86bb03a6 0x246c4f988d50d1a)) (q (w 0x1b4e25c85010fc6 0x15741d48b8307e5 0x74c3f382f90b56 0x2e1c1b04ac585da) (w 0x16ec56c84fb09c2 0x129c56285670b02 0x135c3f5849505da 0x1fb458187ef09a2)))))) (q (q (q (q (q (w 0x74c17c84b90da6 0x1c9437d87f50fce 0x2354352868d116a 0x14043f1891b13e6) (w 0xb9c1768b6e8da7 0x16ec2828b7e958b 0x2e2c20685a70ace 0x1f7c3f483811586)) (q (w 0x15bc3fa87e705f2 0x1a3445a87250d76 0x1b4c56284df11aa 0x15be0e985010fc6) (w 0xdd41b08a050c29 0x16ec27d853d0a7e 0x1fbc2d385ad0ace 0x1fd417c8ac50ade))) (q (q (w 0x1a3445a872503a6 0x1b4c28087e311aa 0xbe427e8a028adf 0x1b4c45a87250fea) (w 0x11ea2b7c56f0fda 0x16ec27d8b3b1706 0x169c2d685670b02 0x1f8c369856f0fde)) (q (w 0x22d435d87250a02 0x1fd43f382f903a6 0x15be03980ae8a03 0x14f42a18513172d) (w 0x14bc5d28ba28da7 0x1f9c1c088b50df6 0x169c25c85ab1446 0xbe428081d30afa)))) (q (q (q (w 0x281628d85cc9407 0x1fbc561c615174a 0x15f42d58a231406 0x74e17c81d30a02) (w 0x121a17cca270ab9 0x1ce40e9450182de 0x1ce618a87b283a7 0x10aa3d9c0790289)) (q (w 0x24c448283f30e72 0x13442578a189407 0x289e19a8a6d06d6 0x16a2562c51105c9) (w 0xb9c5a84ad58ace 0x2cbe46781449607 0x22c603c88b108fd 0x1ce259dc2fb0961))) (q (q (w 0x11ec1f9842b06ea 0x235435d86a50d5a 0x1ce60e987e1116a 0xcb41724b658766) (w 0xb6e16d82f696df 0x2dce35d89050859 0x1ecc1b74b7f88f6 0x1ecc18a89368f67)) (q (w 0x1b1c35d88cf120a 0x2e1e0e987e108fe 0x15c5c5c1ef03b1 0x245c24b84f909e2) (w 0x29d45874b9786de 0x2e5c18a8339146e 0x1fac24584a69747 0xdac48b8ba985ce))))) (q (q (q (q (w 0x1b5c5d483fc9757 0xc5451b8ba98752 0x2e8c2b84bad9756 0x74c3f08bad0fda) (w 0x2354356861d0972 0x2eb63f8891b13e6 0x2b645d7c58d0b55 0x10125d8c21f0c2a)) (q (w 0x1fd2463c2fd118e 0x15342534bad975a 0xc542948a371546 0x1fb42788ba30d6a) (w 0x9f429e87ef09fa 0x1b5c24b87eb0b5a 0xff417381d30fc2 0x28041f2840101ca))) (q (q (w 0x16ec27d891b13e6 0x159c3f888b50e4a 0x15363fa8bad0b4e 0xb945d1c5891411) (w 0x125c27885150a1e 0x11541724bad922e 0x2eb65758bac976b 0x2eac18a8ba90855)) (q (w 0x1fac2458aa49753 0x12e42d38b3b0ace 0x2eb43f684991752 0x1ab42a681d30fc2) (w 0x246c38589f311aa 0x23c1b9454d8fe2 0x25f451b8b45062a 0x13441d48b49080a)))) (q (q (q (w 0x10a43f386d705f6 0xe4c55a8af492fb 0x1f840ab874d0732 0x22d435d848103a6) (w 0x25f45cc4aa586ea 0x12040aa876f154a 0x15341ba88b50d76 0x1fd40e987e10fce)) (q (w 0x189c3538426954b 0xc2c5a482f507b2 0x12a4253801b05ce 0x25f43f5848b0d4f) (w 0x16543f887e10972 0x1fb43b783ed0852 0x11ec48d89f3154a 0x5543b787f51732))) (q (q (w 0x15341ba86bb0902 0x25f63f381d3116a 0x1b5c17d83e31691 0xb941b48a60954b) (w 0x288c5614a619692 0x16245d18ab58b56 0x2986552849714c2 0x13542028aff096d)) (q (w 0x1a9a561c2fb1676 0x1fac2458b9f07da 0x29843f684991586 0x5543b785950fe2) (w 0x11ec240897d0fc2 0x22d448d86bb13e6 0x74c214854d06ea 0x23c4b1454d8fce)))))))) (q (q (q (q (q (q (q (w 0x9c45346a78122 0x10ac18a837309ea 0x25f61fe84050752 0x25f64be836909e1) (w 0x1f8424086bb120a 0x2cf2530c37503a6 0x120453086bd09f6 0xa4c2d54a6186ea)) (q (w 0x16ec59ec56715eb 0x1b6636c87f0975b 0x173259ecb3d0a9d 0x18545d28bb78a2e) (w 0x153436c87e2974b 0x55c45984808a9b 0xdd403c86a70e9a 0x1f8419a836b06e6))) (q (q (w 0x2b0a36cc0e503a6 0xf3420286d90932 0x1f843f186d705f6 0x2b4c2d34ac383a6) (w 0x289e4e48a2715a7 0x1b1c5dcc8cf0df1 0x1f943f38ac31722 0x289c1ba8b930a9a)) (q (w 0x2b0c1f681d30fc2 0x289e3f3854d0fca 0x13443f784fd1759 0x10445c2c76f170a) (w 0x2e4e3f688b50e4a 0x2e4c51881551709 0x1fd43f688b50e4a 0x2b0c51384991392)))) (q (q (q (w 0x289e2a687e50fce 0xb924a7c94f06dd 0x25ec5478ac387d2 0x253c547c9c906a6) (w 0xcd427884f903de 0x16ec5278aec970b 0x169c500856705c6 0x2b42576c7f50fda)) (q (w 0x2eac253833705ce 0x2bb2568c8c70916 0x1fb456884b91392 0x8ec2f64b938fe2) (w 0x29d433d85550086 0xff420282f50752 0x12a4173830b0036 0x1f8c3d587df094e))) (q (q (w 0xc2c25c8ada8617 0x28c256dc48108f6 0xdd45c94bab94ea 0x1c944f9870b15b6) (w 0x122c45a891b0d76 0x1f843f18b850fda 0x2b6e3f887e503a6 0x2a3c5c2c33514d9)) (q (w 0xcd427884f903de 0x2ec42a04a8f892e 0x135c27d8b9385ca 0xc541958a7709ce) (w 0x12e425382e706d6 0x74c3f087f515da 0x27cc45a87250916 0x1fb453d89dd1236))))) (q (q (q (q (w 0xfb454789c90fe2 0x1f943f5849715b6 0x129a576c1d30fc2 0x1dbc59e83ef173e) (w 0xdd4240847b02aa 0x1aec4f9870b15da 0x1fb424588b51236 0x125c56d83ed151e)) (q (w 0x15343f28a270fd6 0x1fc43f381d30fc2 0x231c57d83708a9b 0xf34513c2fb122e) (w 0x3940a34a8f8dae 0x289c065840495b7 0x2d92513c6d705f6 0x289c576c7e312ee))) (q (q (w 0x74c3f0854d0fce 0x1e456d4afb8fe2 0x25dc1d98b7e95b7 0x2bec1ba8aa50fc6) (w 0x15343f381d30fc2 0x1f8257dc7f10fca 0x2eaa59ec1d3172e 0x258c1d484010e06)) (q (w 0x2cf418a83390856 0x1ab40e987e1118e 0x29d42024b3d91aa 0x13c41b4833916cb) (w 0xdd4240852f09f6 0x23ec0e987e1167a 0x2bb4548897511aa 0x2bec3f584970976)))) (q (q (q (w 0x15343f987e70fde 0x1f8257dc7e50fe2 0x1afa552c1d3154a 0xdba35ec6bd1652) (w 0xce427c8b2980ae 0x1c0c53a8b86967b 0x2cf44b183c50802 0x231c4fc851105ca)) (q (w 0x125c0e987e10fe6 0x1c0e2b48a60878b 0x1c0c3fa850f12f9 0x55c24086bb120a) (w 0xf141ba83990e9a 0x1f843f98aa5092e 0x2bb43f887e503a6 0x15343f387e515f6))) (q (q (w 0x2cfc27843c58fe2 0x1f8419a8a8f092e 0xf3436c470383a6 0x1f8417d86d7080a) (w 0x26d427846d983a6 0x1b643f584970976 0x1fc42b4870306ea 0x74c3f083350fe6)) (q (w 0x27243fa47038fde 0x2e4445847038e06 0x2abc0e987e106de 0x74c3f0833512ee) (w 0x1c0c3f3854d12fb 0x1c0e1e2854d0fce 0x253a36cc6d90fcd 0x2aec240494f866a)))))) (q (q (q (q (q (w 0x23ec4a783750732 0x1fd42b485bb0e5e 0x13e427d85130a1e 0x1f9c36c849709e2) (w 0xcd43f8854d0fe6 0x1c0c0e987e1078a 0x15343f383c512fa 0x10145a2876e878b)) (q (w 0xcb45c446d98842 0xdc401481a28e07 0x12dc4a7c1b70e5f 0xf1424c8b3b05f6) (w 0x15c24bec1d30fc2 0x1aec467890502ae 0x1f943f3847b0d8e 0x23141cc874d06ea))) (q (q (w 0x12644be854d05f6 0x15c60e987e1078a 0x25f636c80030345 0x1cbe0db82fb0e5d) (w 0xe4417283c10dad 0x25f42b8872f118a 0xbec59d84b7036e 0x12642a687f30fce)) (q (w 0x15c60e987e1078a 0x1cbe25b894f0961 0x1f8446a86a51606 0x13ec5bd494f83a6) (w 0x12644a787e292fb 0x26d62b485be929f 0x15c44bb8aaf129d 0x15c61e2854d0fce)))) (q (q (q (w 0x188400d867905e9 0xe241c3856b0952 0x1fbc54286c30976 0x1fac0e987df0fd2) (w 0x101a00dc91b13e6 0x1642158a750752 0x101e1b58371062a 0x129c25c8ad70a85)) (q (w 0x1fac203894f85ce 0x28c423d801b14c3 0x1aec24581d30fc2 0x27cc46a86ad116a) (w 0xfb43f987eb1236 0x1fbc25d8ba8951f 0x235435681d30fc2 0x1fc43f5891b13e6))) (q (q (w 0xea42844aa58fca 0x29845d485970a9e 0x1f843f28a8f154a 0x1ab430e848b03a6) (w 0x246c38589f311aa 0x14263f887f30fd6 0x253c1b5833716c9 0x1f84518847b0036)) (q (w 0x22d435d848b03a6 0x1fcc3f5891b13e6 0x165c568401b87da 0x6c19d83a90a9e) (w 0x74c3f085090852 0x246c38589f30916 0x6e3f887f30fd6 0x12ec3f783991575))))) (q (q (q (q (w 0xdd423d84810616 0x74c3f083ed0036 0x27cc45a86bb0916 0x1fcc3f5891b0e16) (w 0x774274401b8fe2 0x6a40c284ff0a62 0x15b42d184a90cee 0x12ec1c483870ad6)) (q (w 0x1f7c3f487ef0d86 0x1c5c37d848b0f56 0x277448d89f3116a 0x139a0eec7eb14f6) (w 0x1fb41b5831512fa 0x19aa185c47b06ea 0x139c27483430096 0x12e4260853d09f6))) (q (q (w 0x129c1d683b7002e 0xb9c25683f307ee 0x11ec1ba81dd0616 0x1fa400d87e312ee) (w 0x74c3f087ab0fbe 0x1a9445a86bb0916 0x277448d89f311aa 0x1fb43f987eb14f6)) (q (w 0x188433c401b8fe2 0xf142b8801a83bb 0x2c6200dc54d0fce 0x664254430b8572) (w 0x3e40a341998986 0xeb60538b308677 0x1a9c1e2c31506dd 0xea41e78a370a13)))) (q (q (q (w 0x6c4d4854d88ca 0xdd40e987e10fea 0x22ec23d838b0e9a 0xb922b5c7ef0fce) (w 0x258c2b8c4650792 0x15c435342ff85fe 0x2cf419682ff06e2 0x1ce22b8c4930996)) (q (w 0x2e143f2494f96ae 0x15c42b587e3129e 0xdd43f7838b0e9a 0x6c3f388bb08f6) (w 0x10aa2b5c1d30fc2 0x13322b8ca47153a 0x7942f786e50e26 0x94c2978533035e))) (q (q (w 0x19dc3888576899b 0x1a9c1e2857092fb 0x15741e583cf0fca 0x1ab44ee85bb0ace) (w 0x22d446a8a7b0e4a 0x74c3f08a27092a 0xf163f787ed09fa 0x94c4be83dd156d)) (q (w 0x235439286a50b76 0x1f7c3f48727116a 0x1f8c3f787ed09fa 0xe1c1c4874d078a) (w 0x22ec23d83750716 0x151c3f387f50ad6 0x2e921e2c7ef0036 0x15ae2be85ab1446))))))) (q (q (q (q (q (w 0x1b5c1d48b7314cd 0xe4c54482e49353 0x29860ab8a270e9a 0x11ec1ba8a271411) (w 0x15f40e987e11176 0x1f9c00d87f3078a 0x52400a82f694cf 0x235430e80f90e42)) (q (w 0x1ce41d586210cf2 0xe241c387df0fd2 0x74c3f7847b0946 0x29cc3f242f79176) (w 0xbde45d847f05ee 0x1f841b882e70e79 0xea406886a703a6 0xbdc24a855d0abe))) (q (q (w 0x11ec1ba838b0e9a 0x15ac53387e31176 0x1f843f983c50afa 0x1fbc00d87e703a6) (w 0x11ec1ba8a2685ef 0x1f9c0e987e11176 0x15ae4a787e2878b 0x3de17380f707ed)) (q (w 0xc54191836b0bda 0xe242b386750ae2 0x11ec2dd8375070e 0x1c9435286ad13ba) (w 0x29ec1d583b50d76 0x13f439c88b511aa 0x1f7c3f4856b0fda 0x1f843fa87ef0f56)))) (q (q (q (w 0x132a2b5c7e303a6 0x2bbc53b4571866a 0x24fc312867d0326 0x16ec1c383890ae6) (w 0x1aec39289dd08f6 0x1fb427e88b514f6 0xf142b587e50ae2 0x1f843ef87e90946)) (q (w 0x1fd43f7854703a6 0x15ae3f3801b05ee 0x14c40f281ad0431 0x19043f6872709fa) (w 0xe243a686750a9a 0x168c1ba838b070e 0x1aec37d871708f6 0x1fa436188b50ae6))) (q (q (w 0x12ec0e987e10fbe 0x1b0a10cc7ef0fd6 0x2d7c24a855d0ace 0x1fd410c87e50796) (w 0x15ac3f3801b05ee 0x17040f285308433 0x19dc0d48b01030a 0x12241c383890952)) (q (w 0x27cc2ae847b0b46 0x1aec37d87170e4a 0xea41d585670aea 0x1ce436188b51236) (w 0x12ec3d587df0fd2 0xdaa320c7ef0fd6 0x1a9423d837516b2 0xcd445a88d50d76))))) (q (q (q (w 0x151c0e987e10fca 0x7940d685ee8e7b 0xe2433a85310b46 0x15cc37d8717070e) (w 0x22d439383a70aea 0x1cf43f684fd0d86 0x12ec10c87e30c82 0x1fa43fa856b0fd6)) (q (w 0x6c3f387ab0fbe 0xeb210cc2f70fde 0x13c21d3c6bb120a 0x1cbc17f80a7065a) (w 0xe9c23d8375167a 0xe9e0e987e10926 0xc8c1b580f7141d 0x2ce429484e7062a))) (q (w 0xb84312870f0326 0xdd41c38389127e 0x1c5c35289dd08f6 0x235453d83ab0d76) (w 0xe9c3f68739116a 0x151c3d587df0fd2 0x1f8425185b10fde 0x7bc7e303a6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,1089994263716675630),(14,127242025229758921382625287),(24,127558852821160),(38,15384917846936875270155),(83,133606569500718),(85,9003105598138634920070),(123,2821375061956296619633701389509977507801792558),(145,10470252679),(159,252229069071106062),(160,28413003779752411122548750),(184,80273610948643),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(201,194621209362531),(204,1612355193965133865),(209,11275657350),(213,7302553858654636807934968194465862),(228,2170465435547780508135207559380998),(232,13873000952519625441336),(233,70375053058094),(234,10994736874783114616842),(235,10994736881380184383498),(236,11544125578),(238,12064621030353373036610),(268,76171182081753710175387694),(287,12081062034),(288,16241819827),(289,133052988022930),(290,16241811602),(298,127243722429311588778786836),(306,12684796050),(365,12027736546106740891654),(368,14794739153262386675778),(378,12027664488512367419398),(379,72543813894749501671538734),(380,9003105606939157643476),(383,601709892007925292405208727598),(389,139100905865262),(396,1139539913509396685),(400,123709756014638),(402,12175256455500821782538),(403,12175328513094859710474),(404,12175328519691929477130),(413,1288081176313200654),(414,8707921672962785788108),(444,111225898334040836526432333),(455,16309297198),(476,2332724719933924086383570313297926),(477,916177787583101432530488442964),(478,12470512451469814947858),(479,12470512453668838203410),(482,69823731192434151656194094),(515,57493472050808022171461609469969285153),(541,4722888963654916227154),(546,16980336852),(549,1666395641519816763),(551,133606099656750),(558,138553499271324),(559,3023201),(562,133606435078190),(577,4722803383716452892704),(582,194620672491619),(583,194621209395299),(584,1067481768574460076),(586,15705358563),(587,16242229475),(588,16242262243),(613,1094503917571096622),(614,4103511361042291439517715845389969330421604386),(615,13282196226605859799080),(621,8486488679886492393677),(640,15101198481),(641,16979279918),(644,7674777860060119392302),(645,13429788191944845393964),(646,13429788193594314162220),(676,16443138194),(677,114852675792885822152736819),(678,40380067270600766454941383171485949998),(695,53199119357155448965939336),(696,8966176092743565697070),(699,13724918087124272185396),(700,13724936101522781667380),(701,13724936103172250435636),(744,28992077918),(751,14905550244087023403104),(752,14351864145614343323654),(753,2941243),(754,14499438098204019736582),(755,14647012050793696149510),(756,15680065752116228096011),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,180359169747578754180710239619734116019534469324824622),(761,3449143),(762,3837386676579871277078),(763,576514084926259232),(764,3547451),(765,3121523),(766,14315123789751604543522),(767,14647165183078376472610),(768,14794739135668052885538),(770,3350797),(771,3350799),(772,3481873),(774,3449113),(775,3416349),(776,3514653),(777,23220412498),(778,136901614207022),(782,3514655),(783,19261292638),(784,14499591248083033849922),(785,14757976291497346990176),(786,3187043),(787,3187015),(788,139104933011640),(789,3186987),(791,3350827),(792,1661854653933240334),(795,20335034462),(797,3547439),(801,3252579),(803,981855093819850798),(806,3547447),(810,3383611),(811,2580783),(815,8486466158589753516171),(818,3350845),(819,80273610948675),(820,3252563),(821,2028448957264014187361744988487686),(822,14647165200672710262850),(823,3285347),(824,3318091),(825,170430141235250),(826,15052993570294320398402),(827,14942313105852063088706),(830,3187019),(832,80273610948709),(833,262466865186225991416331452422),(834,2941263),(835,2842959),(836,1736907),(837,576512433376944178),(838,3514703),(843,3187027),(844,1035908187906162790),(846,133605830836341),(847,1860038329056813138),(849,15101198513),(850,3514711),(851,932325396946477102),(854,3514715),(855,1612416766616059942),(856,76171366630320822544023764),(858,563003285842821152),(860,1089951383434608754),(862,874058513190532319629632503896),(864,106696890636069211388870736),(865,594280736814521855331665641518),(866,1080944184179867760),(868,702641815480746012),(869,1116972981198831736),(870,1053922586415644778),(873,72846451646445526441164846),(875,127008023134415),(876,64987068336502782663794734),(883,2973999),(885,2974043),(890,1135043461848514770),(892,19193847840),(894,13614273655877214765116),(895,24764219486),(896,50032745381910),(897,1085496717980852429),(899,968387732895285383),(900,3039535),(901,3449203),(906,3210003717241516040217),(908,38690238458685894813351992),(909,238047623168022),(910,563003285842886688),(911,1121529913986040021),(912,70374650470470),(913,4243161012352003276822),(915,72544182829633724641411118),(916,136905573687442),(917,133605763940398),(918,1085496716772638893),(921,190771575914510),(922,14630510638),(923,22482518110),(924,316941969976580766939499610158),(925,1288081175776329745),(927,9335137998015014060238),(928,23287824478),(929,116007067435099),(933,76171477315286115515269330),(950,684627416971264024),(966,62871780481828375611097134),(982,360331405596819473),(984,80273610948666),(985,10552474472697366822944),(987,927821796849270862),(989,963869287847886934),(991,981864992377716826),(993,1008886590141939807),(994,132506990543009),(995,1728715),(997,16309305557),(999,623996742093045890855978270924),(1001,76171477306278366437572812),(1003,50032745381913),(1005,1135006073687965820),(1096,133605361377478),(1097,1008885488952279089),(1098,1135041812513849533),(1099,196819561537603),(1100,196819561537571),(1101,1360113478899417105),(1102,3383655),(1103,3383583),(1104,166579770015766),(1105,2941231),(1106,9150621011627119288416),(1107,94017909022854),(1108,932357836364718222),(1109,3449209),(1110,1094503917638443206),(1111,13872496542763753201752),(1112,5276345319165858086944),(1113,1589822347655954446),(1114,27717009502),(1115,4722911482202540408888),(1116,12416606354),(1117,23690477662),(1118,3088743),(1119,3481959),(1120,1914086473058533414),(1121,25301090398),(1122,1117024664487215302),(1123,118211460325511),(1124,126458267320526),(1125,116562259992721),(1126,116562125742219),(1127,3547423),(1128,1360143715536330794),(1129,9039999100585275711690),(1130,28723642462),(1131,2482463),(1132,15034171487),(1133,11142315338119512449038),(1134,7637848342013284106256),(1135,1135043461982617785),(1136,132505379938511),(1137,72846340956976084891861126),(1138,166582320103438),(1139,157236672536590),(1140,16645005501),(1141,1711502557166149740),(1142,1139543212648366288),(1143,1139547611231568050),(1144,1139543212648317130),(1145,103914385932346),(1146,118211795427475),(1147,132506252337312),(1148,761196308224704648),(1149,3514721),(1150,3481935),(1151,157236269940758),(1152,10589007612394208886816),(1153,38690090862213657397018712),(1154,3383643),(1155,2842939),(1156,3416379),(1157,2580767),(1158,316950432973840415854866948125),(1159,1134987379708313724),(1160,1008886590141939808),(1161,2028448957264014187371642338213922),(1162,2072801),(1163,1040449725382910154),(1164,15101288660),(1165,28186771550),(1166,3481903),(1167,170436717756438),(1168,123709286916303),(1169,14362984543),(1170,172635338539067),(1171,157783274340374),(1172,157783676993558),(1173,3449175),(1174,2810143),(1175,3468384250458057998358),(1176,3383639),(1177,157783677091862),(1178,117658147283078),(1179,190222021910602),(1180,4722789847626051534862),(1181,1950085030084919310),(1182,3416445),(1183,14315123807345938333762),(1184,1139547611231699122),(1185,1094504467595583658),(1186,8671005660219488985293),(1187,3416411),(1188,2842967),(1189,9298172437973059895374),(1190,2744607),(1192,9187528005075795230806),(1193,136354475286653),(1194,136355549806721),(1195,1135039057694302232),(1196,936862535235272838),(1197,13825204270),(1198,14631485535),(1199,136354072559711),(1200,13208413754460270542886),(1201,80273610948654),(1202,15034138719),(1203,126458870415455),(1204,8929278097140443013215),(1205,1117019166458519654),(1206,28411527860064937077555214),(1207,2028466290842674116885172300431366),(1208,9150670557827942449320),(1209,576512431497592846),(1210,3481969),(1211,1117010361842343982),(1212,129206173802669),(1213,1135039063399211180),(1214,2434178864865468816033824912195636),(1215,1040445877024571527),(1216,1414189110893436975),(1217,11585118287070851620893),(1218,136351858401432),(1219,6494024117452704669832),(1220,3383667),(1221,132506721845357),(1222,133605831123122),(1223,4280162592937591848982),(1224,1364647315700596783),(1225,2066260542078180442126),(1226,1400645325454360590),(1227,3122240455364105195389349438561857214248787978),(1228,2028404384168011861222355525255174),(1229,3416435),(1230,8707872123468460720224),(1231,132506990542897),(1232,936862532081139847),(1233,14020628948305098670140),(1234,13651153631026661179442),(1235,8486466158039661658246),(1236,106696669739060572824780846),(1237,136347495784491),(1238,810746350761476242),(1239,8966180598543021719758),(1240,1360143715469180942),(1241,8043483046404751335483),(1242,14020102025499160502332),(1243,1612345298024710191),(1244,3121467),(1245,114852675792889122835538027),(1246,1058466322848465038),(1247,129207784038539),(1248,1139543212648317098),(1249,15034073183),(1250,129207650312287),(1251,1666395090623021115),(1252,2072795),(1253,252229069071130638),(1254,544963044850212878),(1255,12507342870528068485154),(1256,15033163822),(1257,128657893703775),(1258,3481963),(1259,3800470670434315419686),(1260,172631043571771),(1261,13355929156954310008879),(1262,3416427),(1263,2974007),(1264,6235720152578331345032),(1265,8590680146),(1266,1950091627960090666),(1267,11544125595),(1268,1843419),(1269,14020102025498623565884),(1270,1728716),(1271,1094495120404332698),(1272,111225898334040836727767088),(1273,3449191),(1274,1040449725315760270),(1275,120410752016587),(1276,1117025214578606288),(1277,968389382498762887),(1278,1844890605994411081750),(1279,1085497267669557424),(1280,1135044011537268948),(1281,1022601344229719502698173882450),(1282,1139544862318100653),(1283,16711614569),(1284,136905574187238),(1285,1085491219147604166),(1286,2028404386283890317982686632820742),(1287,2028466291749516060052333485178886),(1288,6383294111765882896523),(1289,14430150806),(1290,15101173920),(1291,14161018971),(1292,1135039063265132746),(1293,133605361377430),(1294,4169387542459007107089),(1295,133605831172309),(1296,1058466322915647686),(1297,16712106153),(1298,120410617782426),(1299,1040449725382909998),(1300,157236001505305),(1301,2842911),(1302,132505111470256),(1303,38690238458685344117882936),(1304,576514084926324768),(1305,576519582484488271),(1306,4722848419712927940687),(1307,563003285842837578),(1308,1053962173263995023),(1309,1099011915513651410),(1310,157783945601066),(1311,8634058125577939419334),(1312,3468240114926466809870),(1313,138554371817644),(1314,132506990739625),(1315,13356005721448725102666),(1316,109412682498185),(1317,109413823348873),(1318,1121528813870252208),(1319,9298244509318241714380),(1320,24361566302),(1321,132506252378321),(1322,1558304301251256399),(1323,1135039612953886928),(1324,702645114417455128),(1325,62870636630567371377090700),(1326,114363102093451),(1327,101714490368134),(1328,73450766905738502024314913),(1329,1139539913509298381),(1330,111225898279994892151955529),(1332,134156727762995),(1333,14430126151),(1334,1035945575999725770),(1335,111225898279994892219064399),(1336,1085494518957285542),(1337,1139531108757913633),(1338,7932780071111652392993),(1340,70375052673046),(1341,27918336094),(1342,25569525854),(1343,576529479565672542),(1344,55616491349509745386070151),(1345,12685041810),(1346,594280736814521845436060844078),(1347,1121529914053157077),(1348,1094501717474189519),(1349,1414199006430904349),(1350,576512433309761578),(1352,28455207006),(1353,4722875449008146071632),(1354,15101198489),(1355,123709353361454),(1356,4722929492200654258205),(1357,114852675792889122365710425),(1358,134156726853715),(1359,282281160218219458583758716934),(1360,1941716),(1361,576512433108434966),(1363,4722929492203003142173),(1364,14430126215),(1365,114363102478471),(1366,576514084926324816),(1367,941322697374941272),(1368,127008022642823),(1369,1896072624640639046),(1370,1139547611298930734),(1371,1540282755513507922),(1372,63171096878248090831347794),(1373,79171347136545),(1374,157236471717920),(1375,13208413754460270772294),(1376,136904701657257),(1377,2007244),(1378,132507057873108),(1379,8560329705974331457735),(1380,136905574195431),(1381,129758143275051),(1382,1062978718568915083),(1383,136904768323630),(1385,138555177189608),(1386,136904768422005),(1388,98967590600750),(1389,1288112516153196576),(1390,16712007849),(1391,134156727500883),(1392,134156726722611),(1393,209460992106538),(1394,133604756594787),(1395,9298280541963685781712),(1396,9298276039463033012434),(1397,190229135474779),(1400,1121528813870252193),(1401,76171182140359338062610634),(1402,16712106137),(1403,13318999627365622546498),(1404,2271899778577775247328590166507564),(1406,255044061096568093988144463889),(1407,11275657367),(1408,20771479616325677961960456857401491490),(1410,38690238431652201279897629),(1411,16712007841),(1412,136905372786849),(1413,16712106145),(1414,136903493574817),(1415,14429634643),(1416,1292601816491900957),(1417,37783175037464917620006937),(1418,14429085767),(1419,132506990542993),(1421,2312442308819152052944432278290450),(1422,1135044011537342695),(1423,6789163015433339715729),(1424,2072733),(1425,139094730850337),(1426,9334629015381959376942),(1427,9335174032305966874670),(1428,936862535503929483),(1429,11879669898),(1430,70375053156426),(1431,238050575908878),(1433,8597011493599558443158),(1434,1094504467595583690),(1435,13466573562360965169186),(1437,1044962122311327951),(1438,1058470171206344843),(1440,931042135440921994812029796393),(1441,4722803383715915628566),(1442,968358042658750510),(1443,132506722107537),(1444,1089990971021230278),(1445,1085496716772876433),(1446,1139544311555875029),(1447,1139544311555596466),(1448,1540282755513507910),(1449,1049465722005807314),(1450,576529479565557820),(1453,1094503916765806638),(1454,134156727894099),(1455,1094503916765896750),(1456,1085496717980950733),(1457,851274898848587915),(1459,930969599633468180381940777009),(1460,14429634631),(1461,1085470876638642321),(1462,213862662848611),(1463,129206845038795),(1464,111225898334040836526440525),(1466,14429085719),(1467,1666447868389384242),(1468,64079857652130375701569672),(1469,871582634144979211812594188334),(1470,1794205),(1472,1736913),(1473,9187311767970707595310),(1477,15906201738),(1478,6973698010165114249352),(1479,126458267287756),(1481,75264524664618069089648686),(1482,9298280542511964815540),(1484,16712007833),(1485,1121529913650512103),(1486,136905372786914),(1488,8892398109351713505326),(1489,1139547611030405333),(1491,157236471267353),(1495,136903493353653),(1497,126458267287635),(1498,16980213917),(1499,1139544861915447469),(1500,29058850848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209574,get4 s2209574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9445d8a7308fd 0x1f9c1e280f70647 0x3de00d821905ee 0x2a142448b5d0859) (w 0x159c356840705ce 0x11ec1ba86c311aa 0x74c3f088bb08fe 0xc5459643a78a06)) (q (w 0xeae0e987e106d6 0xea43618ae51509 0xdd41d582e70e72 0xe9c3f188bb08f6) (w 0xbdc10c80f70646 0x25f207bc01b0fce 0x16ec2668253070e 0xdd453084808433))) (q (q (w 0xea451b42f7944e 0x15c418a87e508ca 0x862191c7f50996 0x1c9c45a86fb0e4a) (w 0x1fa419187ed09fa 0x1fbc2a387ab0fbe 0x1f8c204840d0946 0x1f843fa88bb05ee)) (q (w 0xf7c4be421983a6 0xce41b7432384a6 0x231c3a686a712c6 0x15721d3c3750716) (w 0x16ea1d5c3c30afe 0x1532191c5c10646 0xe9c2408abb1196 0x1f9423283cf0786)))) (q (q (q (w 0x74c3f087e316be 0x1fd43f7801b0fce 0xeb651b87e4874f 0xfbc1b58315066a) (w 0x1b3c24784a705ce 0xe1c19186770a52 0x137c3ef87e906ea 0xf4a1e2c409081a)) (q (w 0xfbe21484650e3e 0xb9418a839314d9 0x11941d483c9146e 0x1f840ab874d07de) (w 0xe4c5ad43ef83a6 0x101e19a86a706de 0x1f9420383d108c9 0x12040ab874d07de))) (q (q (w 0x246c39289f3078a 0x1fcc3f78547116a 0xfb40e987e10fd6 0x1fd410c88bb074e) (w 0xf163f3801b01ee 0x1c3c25f81e50c01 0xe1c2bb852f0a66 0x16ec19183df04a6)) (q (w 0x1c9c37d872514ca 0xf143f684fd116a 0x1fa43fa82190fd6 0x151c3f387ab0fbe) (w 0x86607b87ef0036 0x74c3f089a905ed 0x16aa17bc01b0fce 0x1f9c17b87e31706))))) (q (q (q (q (w 0x6c10c857d01ee 0x8642be8a090fe6 0x14ba10cc01b0fe6 0x22d42dd86fb0b2e) (w 0x191a17bc4fd14fa 0xbec36b88910752 0x74c3f0859512ee 0x103c45d83a6878b)) (q (w 0xe9e3f380f70432 0xbd400c8015028d 0x61433c81a70956 0x7942ba86770c42) (w 0x14c42dd8479070e 0x1c9430e89f30a5e 0x235448d87270df6 0xe9c3f684fd116a))) (q (q (w 0x1eac3ef87e90fea 0x74c20b840f083a 0x3dc1e287eb0976 0x8643f787e70036) (w 0xf4619688a8874f 0x2321f7c6a705ca 0x10c2558147033e 0xff40728b4505ce)) (q (w 0x1424215408d8802 0x181c04683a9079e 0xe2c1c3874d0cea 0x1fa4592837508f2) (w 0x105c3f584bb0fbe 0x1ab430e87ef083a 0x1dbc48d89f311aa 0x1f842ca89770842)))) (q (q (q (w 0x27243f283c503a6 0x1f9c07b8219074e 0xe645a3408d8036 0x67e196836a81ef) (w 0x2b2436b85571675 0x231c3c6421989a2 0x29c17284f70722 0xe9e23283cf0786)) (q (w 0x1aec482842b062a 0xfbc3a6815708fe 0x1f941d483c3079e 0xf163f38b5f08ca) (w 0x29d41f7c3cf0801 0x258a203c08f0d4e 0xdbc1978a7507de 0x1d3417284cb880e))) (q (q (w 0xdd446381570756 0x28c445a86bb08f6 0x1f9c10c83c5092a 0x74c3f0808d0036) (w 0x13362688b9a878b 0x169c2d685810da5 0x135c0538b9289cf 0x139e266894509ce)) (q (w 0x119435d83a90d3d 0x1f84273837508f6 0x2e82281c7e303a6 0x150c52785810372) (w 0x134456485ad0a7a 0x29b41a78b7a8373 0xcfc1e3855c8a13 0xb942bf8a6d0cbe)))))) (q (q (q (q (q (w 0x22d435d85090a9b 0x1f8428181b9092a 0x1f9c1e28aaf03a6 0xe9a1e2c08d0036) (w 0xf3c46389630672 0x11941e188e108ca 0xea41e583ac874f 0x2b6c253840109c2)) (q (w 0xeb61b5836f05ce 0x10ac05d83db1635 0xcac19787e512c6 0x14f425c83ad062a) (w 0x1204187832309f6 0xfb42a387df0fd2 0x22d439286bb118e 0x27cc46a86ad0c3a))) (q (q (w 0x1fb410c87eb1236 0x74c3f087f3074e 0x132c3a640bb8682 0x1f8446380bb02ae) (w 0xeac17240bb83a6 0x12543fa80bb0757 0x1f843f98219074e 0xe441d540bb83a6)) (q (w 0x8641d384950176 0x2ee3f981d30fc2 0x8660e984e70fc1 0x136c5368aeb0fc9) (w 0x125446a86ad0a9a 0x1fcc05d82190372 0x2bd20dcc1d30fc2 0x6e41c882e50afe)))) (q (q (q (w 0x2ec3f184110ede 0x1f8400d87e7078a 0x2ee04687f303a6 0x1fcc05d857d1569) (w 0x12da05dc08d0036 0xdc20dcc9630052 0x86617d89171472 0xeae17283c308c9)) (q (w 0x1b5c51383c311c1 0x10c1a0866a875b 0x258c172801701e2 0x3441e1827504ee) (w 0x166c2af855d045a 0x27e427d85bb0ace 0x16543d587df0fd2 0x29ec49e891b0be6))) (q (q (w 0x107420b8375118e 0x1aec24a847f0902 0x1f841d683a7116a 0xd3c3e7401783a6) (w 0x132e4fc836f078b 0x55c3a68399080e 0xe9c1d68595002e 0x5e3fa81d30fc2)) (q (w 0xbfc1e481b906e1 0x124c3818b3d05ca 0x2ae405389f908ca 0x74c3f084650752) (w 0x6e62ca89770fc6 0x1e436388cf0675 0x11fc0e987e106e2 0x15742578a5685ff))))) (q (q (q (q (w 0x11fc3fa86bd0ace 0x27dc3d942ff85fe 0xea450187e5078e 0x1b1c35d88cf05fe) (w 0xbfe0e987e108fe 0x1e3c1a78b7d147d 0xdac11481510a82 0x1aec4988b50874f)) (q (w 0x24f447543ad85ce 0x12bc27d86a10aba 0x3e45a38b7b07ee 0x1d343fa83ad05ce) (w 0xa8416843ad82ae 0x13ec2d185c104fa 0x2d1c1148b7b0972 0x24c449e86bf0e2e))) (q (q (w 0xea41f986a11256 0x1d341d382e7075a 0x1f8417f814b02ae 0x16544bb87e303a6) (w 0x27e217fc7f50372 0x1f8417f8a6d078a 0x6e60dc859503a6 0x2af217fc4d31489)) (q (w 0x11ec1d3c6c7119e 0xe643a6815706ea 0x1f8c0e987e10372 0x5220dcc59512ee) (w 0x6e21d6c42f1456 0x23400d87e7002e 0x1b6445840178176 0x1f841b8836b00b2)))) (q (q (q (w 0x2d3417241b983a6 0x27e40538519092a 0x74c3f081b905f6 0x1b5c24a40a78b2a) (w 0xb941d583c3169a 0x74c3f080a70722 0x25dc1d3847e814f 0x2c8c2ca80a70fc6)) (q (w 0x1f9c04680bb002e 0x134401840178036 0x101406586d68037 0x6dc57f408d85f6) (w 0xbec25b84b1080a 0x2ee38b859c814f 0xdaa0dcc35305c9 0x117c29a43a7869e))) (q (q (w 0xf161d983f48757 0x1f8454b8921090d 0xacc09d41d383a6 0x59c0e980168793) (w 0x2c143f241d3802e 0x74e0e9878f0fea 0x229a1f9c9070539 0xc840e940a98152)) (q (w 0xe3c3f841d3802e 0x74e00b81d30643 0x5e0e98915002d 0x16aa0e9c8c30b45) (w 0x162c2d744078b16 0x146c112861515b2 0x2c9a22fc53d0a86 0xc2c2a085cd043e))))))) (q (q (q (q (q (q (w 0x146c30a85aa88cb 0x135c23284db8b8a 0x176c3f9845f88be 0x175c3fa85dd0fde) (w 0xd4456185cc88cb 0x14dc26b830b09cf 0x2b642c585cc8a07 0x14fc522821f0616)) (q (w 0xc2c28d8ace8617 0x176c3f984650a06 0x175c3fa85dd0fde 0x23243f145098fce) (w 0x185c4a3842d0766 0xb943a683e30e76 0x121c1aa814b02de 0x113c3f886a30a82))) (q (q (w 0x17543f787e109a2 0x113e00b85d30fe6 0xd540b3858d08c1 0x185456c84870b5e) (w 0x14f42a1821f044a 0x1fbc28487e5089e 0x1fd42e987f30baa 0xf8c2f8444f802e)) (q (w 0x14dc26887eb092e 0x174c3f98a530fca 0x113c1cd872b0fe2 0x1fd42ea87ef0a12) (w 0xfa42d3454d802e 0x5c2e987f30ad7 0x1fbc2278a530a9a 0x5c28487f50baa)))) (q (q (q (w 0x113c48a8508889f 0x16142e6444f802e 0x153634686ec8a13 0xa722b8c73314a9) (w 0x146c30a45778bf2 0x1624281830b0b5e 0x1fd422f839105ca 0x17742eb87f30fde)) (q (w 0xc2e22780170bb6 0x1dbc0a58b130fb9 0x121c0b3878f02da 0x113c2ea87ef072a) (w 0xc2c3f380170fea 0x245418587e70642 0x1f9a185c30b0fce 0xc2c00b846513d2))) (q (q (w 0xe4621c8a528643 0x175c2ea87e70fde 0xc8418580170fea 0x173200bc30b1392) (w 0x1224254430b83ea 0x15d42b98b008643 0xb4065817a889f 0x17f431581d688bf)) (q (w 0x119624984f883af 0x1012281c2ab0b81 0x1324580458d85fa 0xe641b74597898e) (w 0x114422682e48b37 0x292c0e185ac8b5f 0x3b40a045f19492 0x168c45e84aa8283))))) (q (q (q (q (w 0x2e40e18a5a8c0f 0x2cd42498af28c2b 0x190654e8a468c57 0x2b8a323c46f0289) (w 0x159c27b85bf038a 0x31c200465f892a 0x19ae4b288d9079a 0xdba34fc1cf13a1)) (q (w 0x31c3e146a18126 0x260c4dc89ea8d47 0xff44b246a78556 0x28043588a088d7b) (w 0xb941a98b3c8d63 0x13c44b282fd0f86 0x2882361c9c51386 0x125c27886c30372))) (q (q (w 0x25941e683cb0782 0x1b0e4e288d91386 0x1012369c9c911b1 0x259236cc3fd08be) (w 0x197a393c9c30dae 0x1ffc2b285610556 0x29743cd87c3019a 0x2724432835116fa)) (q (w 0x173c1958a2506aa 0x1af417e872708d2 0x197e46c89651386 0x13dc3ff84fb1531) (w 0x31c11687c300b6 0x110c20085610f36 0x1b4c1f489ef10ca 0x236417e85cf138a)))) (q (q (q (w 0x270c35e865f05ca 0x1f2a369c46912ca 0xb94369872b892a 0x1e6a32fc7270cbe) (w 0x1b4e22185bf0556 0x17e427485b90539 0x1a7c36a89dd0dba 0x1a7e4b384b9094e)) (q (w 0x23644e4865f15a5 0x1b5449e86d28e5f 0x1cbc25c869f094e 0x25a44e982e70b9e) (w 0x219439389670cbe 0x11a446c86bd1392 0x8cc26189ce8d3f 0xa6c25383bb0396))) (q (q (w 0x17e444e8989053a 0x1e6c39887250556 0x11cc2e784430da6 0x1f0442c88d90852) (w 0x218c2b483d908d2 0x272443287ff0d3e 0x259c46c89d312d2 0x218435e82e70e4e)) (q (w 0x1a8a0e5c4690cbe 0x13e421b840100b6 0xbf446c81cb138a 0x125c4e189650d7a) (w 0x1f0a0e5c7270cbe 0x10dc1a88a5d0cd6 0x72c172832b05fa 0x270c46c89650d7a)))))) (q (q (q (q (q (w 0x27c40e786308397 0x834449899c8777 0x12b436e863b0412 0xb944e88355033a) (w 0x1f0c1738079011e 0x11a4555836b06de 0x245c4b383c1079a 0x23640e584331386)) (q (w 0xf2c361896912ca 0x10cc4e1891712ce 0xf364b288d90396 0x25940e583c11701) (w 0x5fa0e5c3cd11b2 0xf8c5c043cd8192 0x15242ae4631886e 0xf2c2b2465f8aca))) (q (q (w 0x157412e85648cd7 0x77c4cc469f8796 0x1a7c11f85648d47 0x6dc0d1469f8796) (w 0xa720dbc4b1096e 0x73c42e46bd8cae 0x195c14c46c38ffe 0x13c2369c2070caf)) (q (w 0x1ec2393c4f91716 0xbec25b472f8472 0x1ce617384ac8e67 0x6da39ec63106dd) (w 0xd5422d474d85f6 0x122c2a7476f8b9a 0x1e3e10b874e8f1b 0x12e42b386fd0a61)))) (q (q (q (w 0xbd237ec5ad0b56 0x154a0eec2d303ba 0x18ec10247ab9336 0x1f0e11c82748f67) (w 0x26623e7c2fb0809 0x12d23eec2d90936 0x67424647e185f6 0x1fae4ee86d48fd3)) (q (w 0x12da32bc6570415 0xf523f6c0290056 0x67442d43d587c6 0xdd425c85428fe7) (w 0x8bc15282988feb 0x121c22689209123 0x1884349838c9153 0x18c03289988d27))) (q (q (w 0x22ee24585509163 0x157c2ae80d10e51 0x13e245ec57d0e53 0x1d4a461c4f3069e) (w 0x5a46cc08b00fa 0x22c4b948eb92b6 0x24c628984f2920f 0xd8a4a2c0f91481)) (q (w 0x1774537494f8702 0x258e4f285d092b7 0x259600580070d71 0x3400580070f61) (w 0x10d41f183d692cf 0x157c4c688de92d3 0x150c1a9852292ef 0x124c25b45238a7e))))) (q (q (q (q (w 0x26a624984b2933b 0xf4a4e1c2e7096d 0x144c4b849c587c6 0x21542108778939f) (w 0x274e529854293a3 0x64a4f2c50f0a7d 0xc741b049f18da2 0xa34148800686c3)) (q (w 0x289650a84609407 0x1482513c57d0b99 0x159c56f4a3786aa 0x28de51b85cc9473) (w 0x12021cec39d05c9 0x12ec2984a418702 0x6d40d982d0948f 0x2986268853e949f))) (q (q (w 0x17da532c21f0a81 0x135c56e4a6786ea 0x29ce28785cc94df 0x16a253ac28d0b55) (w 0x1a142534a778522 0x2d2400283048d0b 0x13f45494a8587ae 0x124c3944a8f8baa)) (q (w 0x2a5e0e784e89527 0x2a660c684dd0061 0x8fa54ec05f03b1 0x34411f4aa58012) (w 0x2ad624988bc955f 0xde01b80351225 0x223a55cc33506dd 0x2aee4a988650bb6)))) (q (q (q (w 0x230624588c11521 0x105620784150ef5 0x10543c3841110c5 0x20e421087768823) (w 0x108650a82e4882b 0x9742ad80d10485 0x104420a88448487 0x105618e88828823)) (q (w 0x23622adc5fb0b79 0x15222fdc3950742 0xf0c200855d0192 0x135c2914549931a) (w 0x2b260a68ba6957b 0x280c005800d0d99 0x2ab2501c291051a 0x2ab61c084670bba))) (q (q (w 0x472567c021007d 0x2aac3504ad181be 0x2b5e1f485aa9557 0x25a2248c1f50921) (w 0x11bc2174969819e 0x26b600689ac95b7 0x27aa4dac5d31369 0x11cc55b49eb8baa)) (q (w 0xf1623583c4956f 0x1cea52ac46d14a9 0x11cc19d473b88ea 0x1f760bc87dc8677) (w 0x2c6a520c5dd1481 0x12844be4add85ae 0x1a9e2ea86a692fb 0x2af24e7c18d139d)))))))) (q (q (q (q (q (q (q (w 0x17644814abd831a 0x28be2e98a2e9207 0x2d0250ec4751439 0x127c5804adf8bb2) (w 0x165e24e859695cb 0x502227c49f089d 0x11c457e414188e6 0x1b062ea86c095d7)) (q (w 0x25a37ec5d50df9 0xde204ac0950006 0x119c4a740978baa 0x253e2338a4086f3) (w 0xeb24ddc5d91375 0x11b451a43ad88de 0xeee2ea83ba946b 0x290643281510f51))) (q (q (w 0x2bb64c685930abd 0x22b64568493158d 0x1cf2563c48b0951 0xe0c3b34aef866a) (w 0xc744864af3906a 0x2bee17684aa921b 0x12ca57ec6d1091d 0x2a742784aff89ba)) (q (w 0x17c5954a9d89e6 0x13a2580c943166a 0x283a581c5fd16da 0xaac4da42eb85d6) (w 0x13cc4618524960b 0x21dc25d888a9627 0x2c00686ca9633 0xc0c25b46cb800e)))) (q (q (q (w 0xc19c89a68607 0x210c2b488469637 0x1bae37584ec9647 0x6022a7c3b30a9d) (w 0x2c96003800b001a 0x16420bdc00d02f5 0x3b41e24b2787ca 0x1ac61f486b09657)) (q (w 0x2aa2598c4bb0b3d 0x18c0964b398796 0x2d062c485aa967f 0x2d1658981f509e5) (w 0x2d462e98a7d1369 0x28e62168a390b7d 0x235445a86ad0e4a 0xa4426a85ac96af))) (q (q (w 0x2d6e11c827696b3 0x2c922adc55b0aa1 0x29de2d48a77051a 0x2d7646a868d06cd) (w 0x1de25afc9e90395 0x2db65af8b6588de 0x1c005800d0ed9 0x2c00386cc8edb)) (q (w 0x1c0be4b73801a 0x1c3db4b7b801a 0x20aa5bfc00d0016 0xf740ee4b83833a) (w 0x16a42e3853e970b 0x2e1e26b85ac8b8f 0x14645c4c4e70a81 0x2e462c482e51717))))) (q (q (q (q (w 0x173428c8b4105c9 0x8225c8cb911683 0x1c241024b939146 0x122c0ce87098aa2) (w 0x83411c801b0d32 0x87c56c81cf164a 0x5f44e08b730f62 0x34005800712ca)) (q (w 0x159c2be858b164a 0x2e4410f8b871682 0x154425c8ad49683 0x22fc38584a91723) (w 0x196c32c848b033a 0x73c00d82990d32 0x27045b98ad90472 0x25940be89670542))) (q (q (w 0x1c59289ad1282 0xad415c800d0016 0x1c2c30c4b979682 0xa6a5cfc5511737) (w 0x2e860a286171212 0x21225d2c57d0b51 0x171a5d3c827063a 0x2d045cb822509ae)) (q (w 0x2d062d285cc8b8f 0x67454b89df04e9 0x2e5e18e870093bf 0x23245bf87bb01f2) (w 0xa4414986151556 0x1b240ad82c9051a 0xf8c3df833f00ee 0x14dc17289c91642)))) (q (q (q (w 0x1db428c853909a2 0x2dcc48a89110526 0x2c00680070a1e 0x171c14682910a36) (w 0x8e424589de82b7 0xc434c896713bf 0x250435c815b09b6 0x26b4006800716e6)) (q (w 0x143c28d8b250016 0xa44146827d09f6 0xf7457b415b8b8e 0xc340d784cf068a) (w 0x12b427685550aa2 0x73c4ef82050952 0x275445f891d0916 0x9d4322899b0c92))) (q (q (w 0x280a26dc19d0472 0x25944b384db1382 0x1a0433386991282 0x1654293817f02fa) (w 0xa341488b2504fa 0xa4414680070b8e 0xa34148800b0b8e 0xa44146800d0b8e)) (q (w 0xa44592801b0b8e 0xa3456c85c7051a 0x2aa20bfc5c70522 0x169450244db93da) (w 0xae410f85c70a7e 0x1dda0adc15b02fe 0x17d20bfc0f901d6 0x39420045c7833a)))))) (q (q (q (q (q (w 0x3400389108beb 0x5543ac46678016 0x235c32349df82a6 0x2c0074a03840e) (w 0x340038698940b 0x344b24ad98016 0x280e03e8a0292cb 0x6743d9c7b30ba1)) (q (w 0x73c0ab8a0295ef 0x2ea61cc85429407 0x22ce4a7808b1165 0x9e25d5c5d51521) (w 0x11c3514bad81f2 0xb42351c209040a 0x52c13a8bb184fa 0xa8448d81450be6))) (q (q (w 0xf361e684009777 0x14925dec23704f5 0x22c413435986b2 0x2f065158612977f) (w 0x2f0e09d807508b1 0x1f0a5e2c1970411 0x1c5c326859f094a 0x21ca252c8b50ba2)) (q (w 0x2f1e10488db033a 0xd925e4c4fd152d 0xfcc2174bcb85da 0x182e44f860a87e7) (w 0x121a5e6c07d0289 0x16e42cf4bcf82ce 0x2dc61c38b708b73 0x142a5e8c26715d9)))) (q (q (q (w 0x14d4298838703c6 0x142e54d847a83c7 0x2a6e14282810bdd 0x2f4e25d819d0951) (w 0x2f564218b230895 0x13a24bfc09112fd 0x2a6c33a4bd793aa 0x20f42498a7097b3)) (q (w 0xdba538c195033a 0x16a25edc08f066e 0x2f5c5d54bdd89a2 0xe842a04bdf89fa) (w 0x15de2bb85d097c3 0xc5419a8937106d 0x29b61ca8a6c97c7 0x13da4c5c4b91315))) (q (q (w 0x13da5f2c511065a 0x25725f3c5110662 0x121a5f4c923066a 0x159c2df4beb872e) (w 0x2fb645a87250abe 0x2fbe243844d0739 0x2fc62b2898d07a5 0x2fce2e084e3085d)) (q (w 0x28e649e89471471 0x1e5a5fac2b70f75 0xacc5fa4bf7887e 0xa74485814897eb) (w 0x29d62c08a7497f3 0x17825fdc39d090d 0x11a45a14bfd81ea 0x7425ffc5d71687))))) (q (q (q (q (w 0xbc08041d18ace 0x300e0d7859e9803 0x2dda2bdc3dd0af5 0x1142f04b778ace) (w 0x50c0a280f101ea 0x30162ec8b30808b 0x1eea603c8cf0e75 0xc3c49f4c098572)) (q (w 0x12041f080450692 0x23ec095812d08fe 0x16b2022c6110c3a 0x2a1c4e9434992a2) (w 0xf8641e884112a2 0x250c39484fb1345 0x12b418684ce8c23 0x8dc34544cf8952))) (q (q (w 0x274e25c8ba89347 0x124c38187cb05c9 0x1b3c24781989817 0x30362f085eb0bfa) (w 0x1972308c4930c21 0x1e5c2eb829d008a 0x20ec408814b02be 0x11641c81cb0f72)) (q (w 0xc24e9c22913a5 0x124c5808c0f8a72 0x304e14289989823 0x170260ac0f101ea) (w 0x71427b8c1789f6 0x30662eb8be3053a 0x25dc576826705a1 0x67441e84930abe)))) (q (q (q (w 0x82c022822d041a 0x1164238299040e 0x8bc0a480f51819 0x3d41408c12981b) (w 0x268c606827b04ea 0x193446a861d033a 0x73448d89f30ba2 0x305c4a14c0d838e)) (q (w 0x1140e28c0d107a 0x208c04588e70eee 0x1ee441d88111832 0x1ab430e88450fc6) (w 0x17442fc863b11aa 0x175c0e588b50e4a 0x137c2a388471072 0x122455f8840808b))) (q (q (w 0xdcc393839905ce 0x1f43aa8b1b06de 0x20f40ce820b00f2 0x1f2c1e94c138fc6) (w 0x26fc02d865f0e7a 0x124c23287270012 0x9ec60a8274982f 0x304c0ce81cd052e)) (q (w 0x20445f18c17107a 0xaa43f187b91076 0x304e3fd8847054a 0xc0c57680051171) (w 0xb4441e828b0926 0x82c1068195033a 0x30560af87e3040e 0x3066142819704e9))))))) (q (q (q (q (q (q (w 0x3d42f08c1b8bfa 0x73414b814901e2 0x22c4738777182a 0xa943cb8c131046) (w 0x11415082ab0552 0x1f8c3dc883b1022 0x2354356861d108a 0x27cc2e8864d0c76)) (q (w 0x20e42eb81cb1236 0xb92022c7fb108e 0x260441f4c13931a 0x9d41168976982b) (w 0x1d540b182d104fa 0x814105820d00fa 0x307641e8495033a 0x13ec0ab8a670a81))) (q (q (w 0x2f2454b88410436 0x17fc368863f0326 0x82c10681970bde 0x18ec3dc883b11b6) (w 0x73c4488a7b13ba 0xaa42eb85d10bf2 0x2a5c0d785b894cf 0x25dc2f084890bfa)) (q (w 0x9f413a822d046e 0x73c102820d05a2 0x2a322dcc2a90542 0x65c2dc4c1f846e) (w 0x1d542fe81630b73 0x20c043807d0bc2 0x30742518c1f14ce 0xa8415582a90f2e)))) (q (q (q (w 0x20fc0e78891182a 0x20ec4088547008a 0x18ec42287e30f72 0x1c5c2e885f90c9a) (w 0x175c53d89dd116a 0x1fec0e588471072 0x3c407a87dc808b 0x674252827b050a)) (q (w 0x129611c85d10c9a 0x2a6c2f781970f85 0xa94252848d0da2 0x1ee441d84df16a2) (w 0x71c0e685d10c9a 0x20fa252c239151a 0x8e454684a5039e 0x1144218b2317aa))) (q (q (w 0x1f8c422891b0e16 0x20e42eb81cb0ff6 0x6bc2544045908e 0x178436885fd091e) (w 0x82c04180870bda 0x305a533c19d040a 0x9cc0a44c1597c6 0x5fa60ec20b182f)) (q (w 0x6b416882790526 0x17843aa85fd02c6 0x834041808700fa 0x20ec40882050416) (w 0x305c5464c218f72 0x65c2fe85e10106 0xaa43cb8c210336 0x224414e82a10556))))) (q (q (q (q (w 0x187431d864d0bf2 0x204446a85d1183e 0x1fec3f187b91076 0x2fd260bc8470bae) (w 0x28341688797034a 0x51407a814b02a2 0x1ee441d88110292 0x133a5fac8390396)) (q (w 0x123c2de84a90a56 0x1b7c2fe86cf04a2 0x3d40d685e10bd6 0xa4c5fa827b04ea) (w 0x239c1048777041a 0x16543dc883b1022 0x18740e381cd039e 0x1744326863b11aa))) (q (q (w 0x246c4f988b50e4a 0x175c0e5819d1346 0x131417a46df9072 0x283424784a9095a) (w 0x179414d86cf0cf2 0x1b7c043808b0bd6 0x184441e819d1346 0x151c3dc883b1022)) (q (w 0x20fc0e381cd038a 0x1c942e885f9039e 0x72c48d89f3116a 0x2f12262c8390bae) (w 0x178416885fd041a 0x3c407a814b0526 0x239c0a481450eee 0x1b7e3dc883b1022)))) (q (q (q (w 0x1a8c24481b10951 0x2f8c078883d09f2 0x208c13d8275182a 0x7fc043808b0406) (w 0xa8415282970dbe 0x18ec32689f3098a 0x174448d861d0d5a 0x1ee441d881111aa)) (q (w 0x7340e288470bae 0x305c0e7883f038e 0x1f8c3fd81cb1072 0x17442fc89d8898b) (w 0x13da473c5d70eef 0x8a410e83d10a4a 0x2f8c0b1827d05a2 0x80c41187550f86))) (q (q (w 0x1b7c03c808b00fa 0xa8415582a50f2e 0x7340e3883f11ce 0x193454681c5039e) (w 0x174430e86ad0c76 0x1314421823911aa 0x72c41c85d7008a 0x1163fd88470fc6)) (q (w 0x1c9c54c897b1679 0x20f42498c0b166a 0x196c48e87e31362 0x242453d892317d2) (w 0x131642388450ba6 0x1f41b783970ea9 0x1f8c5f484c500f2 0x174c4848a7b1246)))))) (q (q (q (q (q (w 0x13160228847108a 0x13ec27e89ff1081 0x174c103820d0b82 0x1954392865b123a) (w 0x5bc5f546df853a 0x1f44d8c75511cf 0x248c262883f0dbe 0x1f8c14e890914f6)) (q (w 0x21142e987fb008a 0x304429244c5908e 0x63c0c88b0108a2 0x124c4bb8aed05a2) (w 0x204426f8a67107a 0x151c3f187b91076 0x59c15282a90542 0x307c26282ab0f2e))) (q (q (w 0x246c4f985d10c76 0x21142e98a8d045a 0x14963fd8045108e 0x20c04385b91419) (w 0x2774292883f183a 0x187431d864d0e2e 0x174445a8a7b151a 0x1ee441d881111aa)) (q (w 0xaa442285d30fc6 0xaac3cb8167054a 0x1143fd8847098a 0x149421f895c8a4b) (w 0x1fec26282ab0f2e 0x2fb2262c045108e 0x2044606883d0926 0x20fc2a387b91076)))) (q (q (q (w 0x174c345822d039e 0x1f44d888228a4b 0x149629285b98116 0x9ea36fc0f117f9) (w 0x17f436f81490406 0x149415282971832 0x23542e8861d0c9a 0x174c3dc883b1022)) (q (w 0x1d52292c1c7039a 0x291c1ba82170a02 0x12a444e86fb0a5e 0x67453688410976) (w 0x13dc41e848909f6 0x248c5f4846509f2 0x7140e7883f0a4a 0x1f8c42285d3098a))) (q (q (w 0x13163fd8045108e 0x82c106819d07c1 0x17542dc8525840e 0x196c484891d14f6) (w 0x187431d8c1c9363 0x1eea4ffc8d50ba2 0xb442c081bd043e 0x5fc14985ab1732)) (q (w 0x149431c861d0292 0x27fe4ff85d51082 0x1f44118beb0ea9 0x1e5c0b389ff0116) (w 0xa7c14e82a10556 0x85c29249b19362 0xaac35e4525840e 0x10fc03e87970a4a))))) (q (q (q (q (w 0x248c4ae88e70eaa 0x123c25445259362 0x12e44ffc6cf1363 0x9cc41e8b990bd6) (w 0x524308817f01ea 0x246c30e872513e6 0x1ee440888d5116a 0x133a308c83f0a8e)) (q (w 0x1b443728a67891e 0x83410983e10bde 0x151c3dc883b0412 0x65c5064a998b2a) (w 0x2f160e381cd0336 0x17f446786df0291 0x204454c82130dba 0x2a6610487b91076))) (q (q (w 0x1d545f1c3a10a01 0x17544208bc51532 0x204411782370c22 0x7340e287b91076) (w 0x1cb254cc1cf038e 0x135c3dd8a53043e 0x16ac5cc85810afe 0x18740a4817f0526)) (q (w 0xa6c2ea865d1082 0x27fc4a8472d8d16 0x3d45cc85eb0972 0x27cc30e814902fe) (w 0x184431a86390baa 0x1cb411b8bc51532 0x151c3dc883b1022 0x73c41f81cd038a)))) (q (q (q (w 0x16ac2bf84208c23 0x3042210c17f0526 0x210441e83e114e2 0x235413d85d5033a) (w 0x52430c861d0be6 0xa5c3cb81670842 0x73c41f86110556 0x211c02284c50a4a)) (q (w 0x22821f0c7e30ff6 0x82413e82c90842 0x29b442082170dfa 0x20f427d82ab033a) (w 0x119427b87550f2e 0x25745f488e7087e 0x20fc2dc83e11246 0x131429281c5039e))) (q (q (w 0x1fec02288470fc6 0x195439289b487c3 0x131611c82990843 0x1314292c2ab17ed) (w 0x211c2e98a8d12ba 0x2d6a262c8430472 0xd2413e829302fe 0x24742f9820b033a)) (q (w 0xa7c2dc865b0cb2 0x85c36943498472 0x1e5c3aa82ab00fa 0x248c4ae843f11ce) (w 0x21141a485d5151a 0x210c11c8847098a 0x12943858bd48693 0x211c2e988431236))))))))) (q (q (q (q (q (q (q (q (w 0x14942ad44a59646 0x13dc27c84fb0912 0x2c8c252895d17d2 0x210c11c88470ba6) (w 0x37c0708b94894b 0x3940bf8293022e 0xaac3cb814902ce 0x211c46a861d0d16)) (q (w 0x294a262c8430472 0xa4c08b848707d6 0x3940bf814b0a4b 0x5fa308c149028a) (w 0x20f2292c0e50a4a 0x149413d819d173a 0x59c24482390fc6 0xaac2da87970aa2))) (q (q (w 0x24244cd85f30536 0x210430886170c32 0x8e442384c50baa 0x129442285b91086) (w 0xd240e7883f038a 0x85c29844c58fc6 0x169c4ba84b912a2 0x128c4ec85670cb6)) (q (w 0x122424b82ab0ab6 0x13e43cb875509f6 0x2fa421f88e709ee 0x13142e7892312ba) (w 0x73c41f84a5108a 0x210c11c8349038a 0x1f8c3fd804507c2 0x107423d4045908e)))) (q (q (q (w 0xf860e789628693 0x662252c215089d 0x8dc50685ed15fa 0x17f4312848c8333) (w 0x12a424488bc898b 0x6742be85a90972 0x2102292c91b13e6 0x15ec2aa455b93ca)) (q (w 0x15ee389848d0aa2 0x16d62fe85ef0c4a 0x124c2af81d10965 0x17ac0e68a8c83a3) (w 0x29ec4cd8555017e 0x12e425d855a8b73 0x6410484ab041a 0x8344f240198026))) (q (q (w 0x12ec00a88410412 0x123c25484ad0972 0x6413c8a9b0da2 0xa740e681c70332) (w 0x1ee441d8811107e 0x644cc4199833a 0x9ec0e681c70502 0x204414c8c1904ea)) (q (w 0x660ce87b91076 0x20fc00c82390331 0x18ec32689f31302 0x174448d89a31212) (w 0xad4604401994f6 0x156e46182e48333 0x8b44c6829d038a 0x24244c0883f0926))))) (q (q (q (q (w 0x176c00c883d14f6 0xa0436f85fc8c23 0x9d413d81cd038e 0x204430882991832) (w 0x29ec48487b91076 0x18462ed85d10c9a 0x20ec4088bc50539 0x14c442046d38f72)) (q (w 0x12cc4e084fb0972 0x7f437ec4931286 0xf8414c883f038a 0x20f430881950da6) (w 0x1bec53d89090032 0x154200cc5db116a 0x1b3c0c2848d0ada 0x18464ec884287c3))) (q (q (w 0x1fec53d89090032 0x176c0e580450fc6 0x279200cc839108a 0x12e425d8841044a) (w 0x1eec28785088da7 0x12ec36988410332 0x19bc38785788da7 0x167c2d1848f082e)) (q (w 0x2792337c5db0952 0x12ec3698841043e 0x27cc33746d38972 0x8b4609466f9156) (w 0x1c3e24980450632 0x289c4a085170929 0x9d40cc87bb045a 0x149413e828d0522)))) (q (q (q (w 0x1744326819d0946 0x177453d89090c22 0x29da292c15b1082 0xae40cc84d589aa) (w 0x2a5c27d8a268333 0x6662be84890332 0x6643e589c905f1 0x8b414c865b13aa)) (q (w 0x2ad441f81cf0afa 0xbe63f187fb008a 0xbe44a08a510331 0x21042ee8ab5107e) (w 0x20e4292883d02b6 0x1fec3f180450396 0x1ddc42142f98032 0x17740e587fb05f2))) (q (q (w 0x11400c815b1082 0x20c2f540199072 0x14960c282f9810e 0x19bc10281e51535) (w 0x123c368822f052e 0x18464f9819d0952 0x19be0f281c70409 0x20ec26f86d30c21)) (q (w 0x18462a385b10f72 0x21142ed869d0b3d 0x1ec10d469d9072 0x130c2ff8a0d0c7e) (w 0x9e4009869d0976 0x6743dc883b1022 0x1ee117822d108a 0x20ec40882850a49)))))) (q (q (q (q (q (w 0x125403d84c38f72 0xa5c10582050c22 0x2114251822f046e 0x67433788ab1072) (w 0x137c36989b080f7 0x73c54645258a8e 0x2a6c3688525107e 0x27cc337807b04ea)) (q (w 0x174448d863b0c9a 0x1ee441d88450bb6 0x1ee0ce88390396 0x2e9414682910f75) (w 0x145c24484a90972 0x6445574517917a 0x148629089410aba 0x246c4f98517092a))) (q (q (w 0x289c42083550bba 0x1fec03d815b0afa 0xa8441c81cb008a 0x1f8c0ce84a30032) (w 0x2a340e686de80f7 0x9ec60c82810bfa 0x193433787c30a2f 0x21142ed85d10c76)) (q (w 0x8e43dc883b1022 0x1bc431382f48a4b 0x14d40f183810712 0xa22308c5dd0956) (w 0x1804351865101ce 0x8240098611097e 0x2eea073c24f033a 0x73c073820d03fe)))) (q (q (q (w 0x19bc3e1827b151a 0x18ec32689f30df6 0x174448d88b50c3a 0x56c42085dd11aa) (w 0x210c11c85250b2a 0x20ec408819d00f6 0x16c43f187fb0f72 0x6441c81cb008a)) (q (w 0x20dc024843080f7 0x167c0d7870f141a 0x157c2b285670752 0x1ee441d88110926) (w 0x246c45588d50d5a 0x9e40098205045a 0x18ec3f1820b0c9a 0x300a073c7fb0ba2))) (q (q (w 0x1242e68a0d0ace 0x10c654b84ed09f6 0x18060c982f90d9d 0x4c073883f0862) (w 0x82c10284c304f2 0x20441178237052e 0x277415087b91076 0x246c455864d14f6)) (q (w 0x176c2e8863b0cde 0x20f42928843108a 0x72c41c801900f6 0x39e02287fb0fc6) (w 0x19bc073851704e9 0x1f8c3dc883b1022 0x1744326863b0032 0x72c41c88450bb6))))) (q (q (q (q (w 0x12454f40e78ff6 0x7a446d84eb152e 0x159c5b341e983ca 0x1242e6850d11b6) (w 0x2a5c27684fb068a 0x17bc31286f70326 0x20fc0f48a0d0bfa 0x8dc14b826d03a2)) (q (w 0x20ec408822d045e 0x20f415085b10f72 0x151c0cb819b032a 0x7f437e883e83a3) (w 0x74454681c5039e 0x18ec53d89dd107a 0x1bec48d88ab0ba2 0x2a320e8c195116a))) (q (q (w 0x7a642182390bb6 0x154c368856d0bdd 0xf842dc80bf091a 0x17ac0a48a7b1336) (w 0x7340e3820307c2 0x210c11c81e9039e 0x39c0cd819703a2 0x235453d861d1336)) (q (w 0x20ec40888450bb6 0x1143f187fb0f72 0x1ec00c88390396 0x25040cc883e81cf) (w 0x8b411c8843156a 0xd540cc852083a3 0x2ad42be8a27107e 0x6415087e30ff6)))) (q (q (q (w 0x20f4073804502b6 0x1b442bd419980f6 0x78c36f86f083d3 0x7a42f781ad0362) (w 0x93c54681cf039a 0x2044337827504f6 0x29ec4cd87b91076 0x1bec2e8864d0c76)) (q (w 0x2a320f1c5dd116a 0x20f453d89dd03a2 0x93c05f8b5a83d3 0x154c24686d10bda) (w 0x71c2da82530aa2 0x65c0f481cf039a 0x66442181e30336 0x27744cd864d03a2))) (q (q (w 0x20ec4088a7b0ba2 0x72c2d887fb0f72 0x1ec2ca883d0032 0x56c42085dd0fc6) (w 0x6641c804501ce 0xb9203dc50f0a81 0x245402240e78b06 0x126425940198032)) (q (w 0x66646b8206808b 0x13e44df805b0e79 0x78e4928a3883a3 0x7a631086a9084d) (w 0x7d60f581f509ed 0x9d62a0851d05c9 0x9d414bc39f05c9 0x10c603980b4884f))))))) (q (q (q (q (q (q (w 0x167c2d183df0af1 0x130e59b850c87bf 0xdb228bc3450a19 0x22c323451d862a) (w 0x149618e89da8a43 0x15e60e786bd11b5 0x82a2bdc5690f51 0xfe22d1c14711ae)) (q (w 0x26da2dcc2d305ae 0x7c4530461185da 0x175442f462783ee 0x135c11385428ca3) (w 0xfb40bf42278732 0x1a7604581468cdf 0x10b2354c00b16f5 0x14d21f8c6ad07e2))) (q (q (w 0x67449c46d38dfe 0x23541f88a788def 0xeac4a743f19462 0xd441d143ab8702) (w 0x1bfe18284028dfb 0xb5c4098a351031 0x1c4e46786468e1f 0x1cb60ce8b930955)) (q (w 0x16b23aac22d0d15 0x1874323479789a2 0x10c611084308f73 0x17dc4a38343085d) (w 0xf405747bb94f6 0x1c0068a048fc7 0x20e612e89ac906f 0x211e00180050249)))) (q (q (q (w 0x1162218c3990861 0x37c08948a187d2 0x239e4d5888091af 0x9ea491c0df022d) (w 0x1a40584925932a 0x24e65d3885c8163 0xc0a4a8c03d0225 0x71457b4303832a)) (q (w 0xd261be834892c7 0xee621783b90859 0x2bea4bac5810b55 0xfac08a4981833a) (w 0x20b427e882e932b 0x1c00686c89333 0x3436246c98016 0x1552362c00b000e))) (q (q (w 0x244a4d1c2390766 0x244e3e6886b1036 0x26ae29f81f70a45 0xfda4d8c5810b51) (w 0xa7a175c3f505d6 0x1bac56d43f5839e 0x7ac35446eb839e 0x276e0a88790936b)) (q (w 0x1ada4f2c19d158d 0x1c4e52a81510e26 0x220c43e815b1101 0x281618e8a1c93ff) (w 0x1d4a50ecbcd0ebd 0x5440a24a51979a 0x29b641287990116 0x2c92538c21f1649))))) (q (q (q (q (w 0x191a53bc2b9056a 0x55c3a34a999202 0xad451b4a9f82a2 0x68c57f4aaf8322) (w 0x2bee4d68bf095ef 0x202c44789830f4d 0x2c8e0ab874e95fb 0x2cde2ee85d71111)) (q (w 0x2d9e40381cf10f9 0x8aa5bdc23f0ac1 0x1fe25c9c18f0322 0x73c32b4b958116) (w 0x1e3e3c788068caf 0xef25cec1510285 0x53c3cd46978d2e 0x2eee0ca84b4974b))) (q (q (w 0x2bea5e6c15717fd 0x1efa57dc00d164a 0x2f56006800b000e 0x2fa60aa81510ed1) (w 0x2cd25f6c50f05fd 0x1d3a5f8c46503de 0x8a43624bf580fa 0x5543a24bf7843a)) (q (w 0x26642e04bfd82ae 0x8741684c03906a 0xacc4b24c0982c6 0x303619a87269817) (w 0x304615b82b317a9 0x2a72609c9ad1281 0x26fc58d4c158a1e 0xe2c10b83ba937f)))) (q (q (q (w 0x25ec27b4c1780fa 0x307e1a68060983b 0x2b72604c2b71811 0x11fc0608419083e) (w 0x251c35d83f5085a 0x185c44f83431212 0x55447f870117fe 0x107e1a884588833)) (q (w 0x1e52380ca4b0809 0xadc5b14a4b8d4e 0x2bf657e888096c7 0x308640681cf1105) (w 0x24ea462c2fb1189 0x1c0bd493b841a 0xc2c51b417b8016 0x2ede15c8bb68617))) (q (q (w 0x894611c4d30a45 0x2d8c1684c25831a 0xafc1684c2782be 0x30ae10682d09853) (w 0x29fa369c4bb0da5 0x23941034c2d89fa 0x1d94040883291cb 0x1060e18040985f)) (q (w 0x2fda1acc1f906b1 0x11c45e54bf78446 0xd86236836088e3 0x2e725e5c4630859) (w 0x17545b8446988d2 0x291e2ec8a4696e3 0x2be21a4c5db0691 0x11cc4a24af9893e)))))) (q (q (q (q (q (w 0x25160ae8bea88e7 0x2fba5cec1771789 0x53c5024bc582ba 0x130e24f84c2940b) (w 0x2832459c4671165 0x11d44834a0d82ee 0x2a662318a98920f 0x142a5aec46d16b9)) (q (w 0x11ac175450b8bb6 0x118e23181e285d7 0x16fa1a4c4670691 0x17741d544678bae) (w 0x88611084268757 0xee2213c1511531 0x175c23143b988da 0x11ae1c1836288c7))) (q (q (w 0x11aa0f7c1ef0d51 0x11ae3a787f90102 0x2172236c9690801 0x28ac2164a9989fa) (w 0x2d9c10b875e9457 0x85c2bc4c31839e 0x54c3a34c3380fa 0x1f40a786468e8f)) (q (w 0x30d63b388570f52 0x1e8a61bc14d0f51 0xacc3334c39829a 0x30f615982d09877) (w 0x1d1e52c814d0e8d 0x2c4a2dcc5b91021 0x103c3ff4a5983ee 0x2e943ac47fb8ff6)))) (q (q (q (w 0xfc08e4a9f953e 0x2e9661c87829627 0xbd261cc14d0f35 0x1cec3b0467b8cf6) (w 0x14d4252852e987f 0x12ec44b88990b3e 0xa6c570842c894b 0x30fa297c655120a)) (q (w 0x2a2a32ac14b02de 0x5343d24897845a 0x284c1ce48998f0a 0x20244c1887e9427) (w 0x17ec2434ae18f4a 0x1d3c03e8646987f 0x8b41fa4c418ffa 0x1fee3fd880a9887))) (q (q (w 0xb42622c27d1855 0x2d141684c478446 0x31261c08470968b 0x312e06d815d0225) (w 0x4ea626c3c30ac1 0x2c3c2164c4f82ba 0x29e407288d50d5a 0x2ca602f8b2898a3)) (q (w 0x3052629c3090955 0x237a4e0c9c103da 0x23841b54c5587d2 0x17402a89a698af) (w 0x316e3e5845898b3 0x20925edc39917b5 0x213223ac46f08ea 0x11bc42b4c5d88de))))) (q (q (q (q (w 0x3186237885098bf 0x1f943fe8c330ead 0x31323f2c46f109e 0x26cc3fe4c338b06) (w 0x59c0b7846f0fca 0xf0c20047e58396 0x1e32626c9211367 0x22744c48abf162a)) (q (w 0x213a3c6c48b0e4a 0x11bc3ab489d88de 0x15a43c689ba9313 0x26ee23788528f1b) (w 0x262663082171311 0x1f4e4fc83550fa5 0xdbc054c0a90a81 0x140c3fc4b1597ca))) (q (q (w 0x6043994be58f2a 0x23617d808d0db2 0x1fe236cc99917c9 0x2325f2c7951516) (w 0x318e48b8339118e 0x1ff2632c19d0e69 0x5b45b2446f88de 0x9da5b2c1cb050e)) (q (w 0x1bbc00c864d0cde 0x864197808c8cdf 0x125c50c4c67922e 0x31ae10f86a898d3) (w 0x1f4c48b834d0431 0x11d44ae81cb072a 0x1e3462e47d396be 0x12643e98c61118a)))) (q (q (q (w 0x317c4dd895f113a 0x72c4ae8475122a 0x245c4fc478d96be 0x11ba462c34d06aa) (w 0x16ec398864d16b6 0x2d944fc80e509f6 0xf8c2438c630802 0x173c1ca88c505ca)) (q (w 0x245462f856912ba 0x2d7c23a895f0396 0x24541a68a1898db 0x171c39a4c6f8396) (w 0x2d7c0e5848716ca 0x10041fe80e505ce 0x12ec63782e507c6 0x257c6318c5d092e))) (q (q (w 0x11d43c68c6d18c2 0x31be5af89bb12ba 0xff436b836918d1 0x31b4637892107c6) (w 0x25740e589150f1a 0xda65af89bb08ea 0x1e360e589150fa5 0x245462f8b5f0fc9)) (q (w 0x2d7c3c68c610396 0x1caa3c6c1cb090e 0x1e3449083c30dae 0x25741b484750396) (w 0x31944eb472b96be 0x158424482e7045a 0xf0c1f487cb07fa 0x257c5b288c505ca)))))))) (q (q (q (q (q (q (w 0xda43958c6318ba 0x1e365af895d08ea 0x1f2c57487c71431 0x5b40758b6c8fa7) (w 0x12a436e864d04f2 0x12ec5b281cb033a 0x122439a8b5f18c2 0x318c62e878d0fa6)) (q (w 0x1cac4ae836912be 0x2d7c0e5891508ea 0x9ea3c6c1cb090e 0x2afc36e864d18ca) (w 0x158462e82e7045a 0x394244849307fa 0x31843e983c307d2 0xe544908c4d122a))) (q (q (w 0x257c1b4872b0f1a 0x2d7c23a895d0396 0x22ec11c846e86d3 0xb9c25386d51336) (w 0x16ac2b383e91692 0x12e44dd848b04fa 0x24544ae836915a6 0x822237c1cb16be)) (q (w 0xb9403c8355133e 0x10043e383e306de 0x18ec326827901ca 0x11d40ce84a90dba) (w 0x11bc39a8b5f12ba 0x227462e89bb0916 0x319c48a8ad30972 0x11d41b481cb118e)))) (q (q (q (w 0x2822237cb5f12ba 0x245423786b18d62 0xda40e588c718ce 0x11be5af895d08ea) (w 0x1e4106872d0e69 0x282c1b7854105ce 0x12e462e834d06aa 0x231c633891514ae)) (q (w 0x2d7c4ae84750396 0x8240b789888dab 0x1cd45af81cb033a 0x159c2dd87310c76) (w 0x3184504807909fa 0xb941a686d506de 0x317424a846f0f96 0x11d42e788c718ce))) (q (q (w 0x317c4ae8369090e 0x2d7c44e81cb122a 0x13d459481d888df 0xb940c8834d06aa) (w 0x13d22c8c3e90b22 0xd341aa836f0152 0x39417385c68153 0xb941f1840107fa)) (q (w 0x16442d5827d0152 0x317446384870e6a 0x11d42378c63092e 0x25741b48ad30972) (w 0x2a60e58b5f122a 0x173e1a683551629 0xb9c13e822d13ad 0xff42d585610912))))) (q (q (q (q (w 0xb941e183e90f96 0x121c39a819d0b9e 0xda46318c5d118e 0x2d7c4ae84750396) (w 0x229a054c46f0152 0xd541b784f702de 0x28241f482e5069a 0x11bc63188c70152)) (q (w 0x2d7c4ae848708ea 0x2822054c1cb06d2 0x24841f183e90dae 0x2a42e7c39508df) (w 0x2d7c4ae847506d2 0x35c01b40a98396 0x2af201bc1070212 0x6c26884b30366))) (q (q (w 0x2a1c1e188c88037 0x72e1ac84f68367 0xd662ec85d31111 0x220c41a8a5510ad) (w 0xac013840486d3 0x1e6452a87a088eb 0x251c14e82ab0f2a 0x2a40a186171212)) (q (w 0x174c2ea88868dab 0x1b642ea882e8e57 0x1de427e890c8db3 0x5345d287810eea) (w 0x29f436c472d8152 0x29e236cc0a90e56 0x1fc3b347358152 0x294c5e7478d86c6)))) (q (q (q (w 0x1f5a44ec44d0fcb 0x1f5e42e877b174e 0x20b44128a030ea5 0x277c3bd48bb904e) (w 0x2ffc42e48c597fa 0xc741f9490d972e 0xaac1f9495d8152 0x257e18e83f38152)) (q (w 0x21443cc84fd154d 0x28ca4c4c0a90e56 0x21424cfc0a90baa 0x1d545ab49bb94aa) (w 0x1f2c23047558152 0x275e4d7849306aa 0x280e24383a10ead 0x1b545fc814b187d))) (q (q (w 0x10b41d4840101ca 0x260c0e7865d0d5a 0x1e5441682ab11d6 0x1b560548835104a) (w 0x5124aec1cf12b9 0x2a404589831216 0x1e9c2e98a7a9417 0x29540e7894707e6)) (q (w 0x1d521f9c0a9063a 0x1e8444082ab0ba6 0x233c29043f387e6 0x23241d4842d0d6e) (w 0x294c5128ae70296 0x23ac36a83f30366 0x53c50143f38152 0x213c3cc8a0b0296)))))) (q (q (q (q (q (w 0xfce36a88eb07e6 0x233c4758be31869 0x220c42b8a550d6e 0x1f121f9c6d507e6) (w 0x2894230848506aa 0xfcc4eb88c907c6 0x185c48481e287e7 0xfce44e83f283c7)) (q (w 0x100425780fb0cbd 0x18dc10546d587fa 0x316a31bc0a9033a 0x1f164d7849306aa) (w 0x29ec4a38bb30c25 0x28b253ec7c51407 0x2a1c20f4a2d86a2 0x28cc42e441f95ce))) (q (q (w 0x2a46284aa7904e 0x2a9e0548aa6957f 0x2a454681cf002d 0xf8c1f48561045a) (w 0x1d4c1148a2d08b2 0x22e42b04ad3905a 0xb4422c88f507d2 0x1d7c3c08229145a)) (q (w 0xa843098a550752 0x2a453d8755128e 0x2a9c0aa815715a6 0x27e2569cabf0296) (w 0x23aa574c35106aa 0x22ee10682291176 0x236a569c3f315a5 0x8a43ac88eb00fe)))) (q (q (q (w 0x11645168827041a 0x125435b87cb0c76 0x21745d3841f15b6 0xfcc56985d712a6) (w 0x2b4e1f188c892a7 0x2c563e28ae908b2 0x2a41f98a7d12a5 0xd340fa8a2c96af)) (q (w 0xb3c4ba8b2483eb 0x28b42788225043e 0x24ec51642cf86aa 0x67430984590d6e) (w 0x23ac1d483e30116 0x175c413885b1192 0xfcc4a987c516ae 0x1406486fe91d7))) (q (q (w 0x11641f186d48dff 0x295c3ab8229145a 0x28c41ba838313a2 0x1b5605488490bee) (w 0xf8c1f488f516f5 0x28b416884590516 0x55c3bc87570452 0x304436a814b02aa)) (q (w 0x2094424845d184a 0x1f2c57484588dab 0x28b236ac6d5092a 0x55c2fb493b8452) (w 0x116449d87570706 0x1b5420f84950f96 0x2c5405488251092 0xfcc47588490bae))))) (q (q (q (q (w 0x1d5c27d8b168dab 0xddc1be83830646 0x204c2fb8a3106ea 0x175c53d893d1096) (w 0x22842d543238152 0x1de43ab82931276 0x1654191815502ae 0x23ac42488250daa)) (q (w 0xda2191c3f30a8e 0xdf60548abb0e82 0xdf21c1c6ff1171 0xdf61f98323162a) (w 0x116449d8af30f19 0x1acc24a88fd0f96 0x220c1b4841f063a 0x2a442b883510ca))) (q (q (w 0x28c0fe84ce8dab 0xac403381d50306 0x123c14f829b03be 0x199431286e30182) (w 0x19dc4b786050c5e 0xc5c1ed8675127e 0x2b6c309847d063e 0x251c4f986090d76)) (q (w 0x186430d889f1212 0x1cec17882e90c2e 0x2bcc3b387ad00fe 0x20d443888210fb2) (w 0xe0c2d541838152 0x77e1f183e90ac2 0x24ec3b381570305 0x1f1443d81df08b2)))) (q (q (q (w 0xdf42ca86d509be 0x49c191886510ae 0x151c29383f308ba 0x1e8c4cf87a0824f) (w 0xba62d786d88307 0x184a178c2ab0ea9 0xe741d243238752 0x11342288167090e)) (q (w 0x1cac17482f10306 0x2a5c00b4183824e 0x184c1d4855d0912 0x26644168a7f0ace) (w 0x1cac53d89dd128e 0x267c4dd42e98152 0x52404581d486fb 0x30405f862f151a))) (q (w 0xc5c1548add0cea 0x184c2318417063e 0x2204556834915b6 0xdf442e886910fa) (w 0x251c47d82e90e1e 0x29ec46a88cf0bf2 0x1cac2a383ed0ba2 0x2e98152))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,770094),(12,1753174),(13,9298280541963685781730),(14,127242025229758921382625287),(24,127558852821160),(27,209530010094338696736556621852831749666599765115322385),(32,128103306305670),(34,1089999768255258790),(38,15384917846936875270155),(61,1139543212648169648),(70,1040449725315235974),(74,13825605775),(75,13577366650333038239821),(83,127008761372879),(84,95),(85,9003105598138634920070),(88,62870046285209169762017416),(93,15200693644017212915800),(115,139104664576204),(123,132506722099345),(145,10470252679),(147,76171292838828832242384955),(159,252229069071106062),(160,3247018808625516978190),(173,16980582641),(184,80273610948643),(189,98967590600871),(190,94018043199622),(191,14362542103),(192,124804368777350),(193,343045836853380261199004195424132313866299),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(201,194621209362531),(204,1292559484488859662),(207,1058460275534569670),(209,11275657350),(213,7302553858654636807934968194465862),(217,9187573055922389033166),(219,127008761233542),(220,15906537681),(228,2170465435547780508135207559380998),(229,9298240006266356580493),(232,8670987648569691422859),(233,4722911475605470642232),(234,10994736874783114616842),(235,2150183023526277184971203076702218),(236,11544125578),(238,247614002861602096447494873094),(239,9187573049875075080398),(241,710651029516279351020681134139),(244,2434136767347830231678982132613144),(247,130304208887976),(250,132506923409581),(268,70730683825120790760251596),(272,132505379643537),(275,1121528812259319953),(287,12081062034),(288,16241819827),(289,16443400371),(290,16241811602),(298,127243722429311588778786836),(306,12684796050),(314,1085484072388919469),(331,132505379938449),(359,75264598474127205539070113),(365,12027736546106740891654),(368,14794739153262386675778),(372,337600488154300651097983170650312299733051),(373,465523393786755840861655188370248951742470),(376,8965694149300729634845),(378,12027664488512367419398),(379,316950433453541338961670774864),(380,14942159963120948363279),(383,132506990731433),(385,8523413693231168274471),(389,9335151511563211866289),(396,1139539913509396685),(400,1612413468148555814),(401,23221395547),(402,12175256455500821782538),(403,12175328513094859710474),(404,12175328519691929477130),(413,157236001505294),(414,8707921672962785788108),(420,1585333595798102089),(428,138554572284025),(432,12322906976431257542726),(436,12766281934770598953084),(444,12322934001327489499150),(455,16309297198),(456,132506252435665),(467,1067467474789310662),(469,4169432588351221137440),(470,50032745299982),(476,856689267492555756562509217798),(477,309519165923712734181814820878),(478,12470512451469814947858),(479,12470512453668838203410),(482,12618090910408166268950),(484,6678442016945235722380),(486,968389380619190406),(488,1058459725644046478),(490,133055269986450),(495,7627107077052457967525339045756980),(496,549957784193497929607120731413282958934050),(503,133605092409491),(504,4722803383716654276640),(506,1414189110826254383),(515,139104932528309),(520,1117015867252736089),(522,9298212923638247186507),(524,11693407050408671278448536379124075963422142046230),(527,623997044398305785206686875866),(528,1418702610219556924),(531,4722803382066648162318),(536,72845418363038630533013646),(541,4722888963654916227154),(546,16980336852),(549,1666395641519816763),(551,2535600817311215543840439949131810),(558,138553499271324),(559,116009685147786),(561,1032536902406527520764768780347),(562,1094503917571096746),(563,1711436585662947388),(564,157236672569366),(565,827006211235443371109331189807),(566,133055336636566),(567,9187559536327413866703),(568,12322888959833724805134),(569,391843957262516238),(570,14429577351),(577,4722803383716452892704),(582,194620672491619),(583,194621209395299),(584,130307833077937),(586,15705358563),(587,16242229475),(588,16242262243),(594,4193041052453414041352769845756149384232763439),(609,307042983687456028022492430370),(610,262474119626695491017844785186),(613,623996742093032377856596500622),(614,1121529914053189863),(615,891425031574052344718489354278),(618,9187577554025263235241),(621,14430077063),(627,139104060317884),(640,15101198481),(641,14020102025498287628317),(644,1139544312226742453),(645,7708187196958688130282974520000592),(646,13429788193594314162220),(651,13429788193594314154028),(654,936862535235256395),(656,1288079526509010976),(657,9298244509318241452204),(658,109411771653779054783848495),(663,124830593980744825154535483),(676,133605831139541),(677,114852675792885822152736819),(678,2974031),(679,13651113095330339184727),(685,129207784603818),(693,16712007893),(695,53199119357155448965939336),(696,3948026620171897798670),(699,576512433376944170),(700,3947873480190300905486),(701,9297861641219789971484),(710,118211392749703),(712,76171366630318073295012047),(715,2535600816102142132265419658395682),(717,1085481323206942862),(721,28411490944058791521599502),(727,1843357),(730,4125806661722910743014263376384913609589063714),(732,1540348726613663766),(739,3837386676579871350806),(743,1121520016703496399),(744,28992077918),(751,14905550244087023403104),(752,14351864145614343323654),(753,2941243),(754,14499438098204019736582),(755,14647012050793696149510),(756,15680065752116228096011),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,136902553567369),(761,3449143),(762,14430126103),(763,576514084926259232),(764,3547451),(765,1085491219280551951),(766,14315123789751604543522),(767,14647165183078376472610),(768,282281160218219465731658104847),(771,316949223900487379383126261798),(772,3481873),(773,2351385),(774,3449113),(775,3416349),(776,13208332681419566997551),(777,23220412498),(778,70427603630808318149271692),(782,3514655),(783,19261292638),(784,14499591248083033849922),(785,14757976291497346990176),(786,3187043),(787,1121528813870096557),(788,139104933011640),(789,76171292834334579537576138),(792,120410550648986),(795,576517380306714638),(797,3547439),(800,896342341883292443312474710090),(801,3252579),(803,157236269940750),(806,3547447),(808,1080987064529297504),(810,10552618597778296012879),(811,32340979549720044529565710),(815,133605831098514),(819,1008905284121591904),(820,3252563),(821,1094498968963571890),(822,14647165200672710262850),(823,1634924322680668210),(824,3318091),(825,170430141235250),(826,15052993570294320398402),(827,14942313105852063088706),(829,15052930516600733884422),(830,3187019),(832,80273610948709),(833,262466865186225991416331452422),(834,1508763056686776390),(835,2842959),(836,1736907),(837,576512433376944178),(838,3514703),(841,2271877492634163252127011237855298),(843,14352080346988189212690),(844,1035908187906162790),(846,10551960991960700026902),(847,1094498968963571858),(848,7674777890846378377350),(849,3367548648892260790728930442054176270729756678),(850,3514711),(851,4612194984013112664093),(852,98967590625448),(854,3514715),(855,1612416766616059942),(856,1135044011537334502),(858,563003285842821152),(860,1089951383434608754),(862,166580038623274),(864,13024522781073219616848),(865,1053965464549842987),(866,1080962878159519856),(868,810742502202245148),(869,1116991675178483832),(870,1053922586415644778),(873,38690090848697360352673840),(875,127008023134415),(879,1751936541212729354),(883,2973999),(885,3948044634570071957551),(890,1135043461848514770),(891,4722830405311532490766),(892,19193847840),(894,123159329751184),(896,968375634912002185),(897,1085496717980852429),(899,968387732895285383),(900,287236849347309189185243791398),(901,3449203),(905,3948040130970779885582),(906,3210003717241516040217),(908,38690238458685894813351992),(909,238047623168022),(910,563003285842886688),(911,1121529913986040021),(912,70374650470470),(913,4243161012352003276822),(915,129207784521866),(916,136905574211810),(917,136355549028477),(918,326709956585053005760087140283191159693341),(919,657601420891938867),(921,1040455773166624934),(922,8590196758),(923,22482518110),(924,1612398074918617126),(925,157235464634385),(926,986402131404865678),(927,9335137998015014060238),(928,23287824478),(929,116007067435099),(931,85772108693537),(933,76171477315286115515269330),(934,1040455773166624902),(950,810742502202212376),(951,76473561110659443088392348),(955,576523980530745403),(967,1080943079298834479),(971,136905372786872),(981,1878064824006098994),(982,360331405596819473),(984,80273610948666),(985,4722789847626051567654),(987,927821796849270862),(988,235851351326734),(989,4722803383716654194720),(991,981864992377716826),(993,1396179110363332646),(994,76171292811814381907820750),(995,1728715),(997,16309305557),(999,127008023109782),(1001,9298276039463972724962),(1003,579423646275164629116503416864),(1005,1135006073687965820),(1006,29922832695026112912244742),(1008,1044962121573064870),(1009,53198971783200660266270860),(1010,132506252378269),(1012,1594332548849590311),(1013,2974055),(1014,127008760782983),(1017,1035951066040360999),(1018,132502963167313),(1021,1117015867252219962),(1051,810742502202146832),(1052,134702188298408),(1059,14631002247),(1096,1414199006430928938),(1097,1008885488952279089),(1098,1135041812513849533),(1099,1414228697674113053),(1100,1089956881932107809),(1101,1360113478899417105),(1102,16175079581),(1103,3383583),(1105,2941231),(1106,9150621011627119288416),(1107,94017909022854),(1108,123708950970525),(1109,3449209),(1110,8966176093294126874830),(1111,13872496542763753201752),(1112,16616688715103144019930474951534026758),(1113,4169401053256077279254),(1114,27717009502),(1115,4722911482202540408888),(1116,12416606354),(1117,596757829361123991310320648251),(1118,139104933011682),(1119,3481959),(1120,38689869460746878073749542),(1121,129207784546474),(1122,123155504037921),(1123,118211460325511),(1124,126458267320526),(1125,116562259992721),(1126,116562125742219),(1127,3547423),(1128,1360143715536330794),(1129,9039999100585275711690),(1130,28723642462),(1131,55617266144289887205113992),(1132,113259361722383),(1133,11142315338119512449038),(1134,7637848342013284106256),(1135,1135043461982617785),(1136,132505379938511),(1137,72846340956976084891861126),(1138,3468204084480851574798),(1139,136355146301483),(1140,16645005501),(1142,1139543212648366288),(1143,1139547611231568050),(1144,1139543212648317130),(1145,103914385932346),(1146,118211795427475),(1147,132506252337312),(1148,761196308224704648),(1149,3514721),(1150,3481935),(1151,157236269940758),(1152,10589007612394208886816),(1153,4464634545523806421080),(1154,3383643),(1155,576504186167099414),(1156,3416379),(1157,2580767),(1158,579423642843552277865819275286),(1159,1134987379708313724),(1160,1008886590141939808),(1161,594245071879327059109264850984),(1162,2072801),(1163,1040449725382910154),(1164,15101288660),(1165,28186771550),(1166,3481903),(1167,170436717756438),(1168,123709286916303),(1169,6789217058629136621718),(1170,1844886099645736075278),(1171,157783274340374),(1172,157783676993558),(1173,3449175),(1174,2810143),(1175,3468384250458057998358),(1176,1085496717980573866),(1177,157783677091862),(1178,117658147283078),(1179,190222021910602),(1180,8634085152673193787467),(1181,16174915729),(1182,3416445),(1183,14315123807345938333762),(1184,1139547611231699122),(1185,1094504467595583658),(1186,1013423726149181585),(1187,3416411),(1188,2842967),(1189,9298172437973059895374),(1190,2744607),(1191,1585329197751590944),(1192,55616823422429918951276689),(1194,136355549806721),(1195,1135039057694302232),(1196,936862535235272838),(1197,13577312604388730871887),(1198,3948013102774671073327),(1199,37782879876059936313393181),(1200,13208413754460270542886),(1201,6309362990592127533103),(1202,1089970077414260850),(1203,98967590600762),(1204,16242073755),(1205,1117019166458519654),(1206,28411527860064937077555214),(1208,9150670557827942449320),(1209,576512431497592846),(1211,9298276039463032791218),(1212,129206173802669),(1213,1135039063399211180),(1214,297140974714950986839901093940),(1215,1040445877024596103),(1216,13208337187767973437487),(1217,11585118287070851620893),(1218,136351858401432),(1219,6494024117452704669832),(1220,614090803078208540506340409403),(1221,132502963200105),(1222,133605831123122),(1223,4280162592937591848982),(1224,1364647315700596783),(1225,2066260542078180442126),(1226,959354691829022856),(1227,3122240455364105195389349438561857214248787978),(1228,8855491110951476633678),(1229,3416435),(1230,1094503917571063974),(1232,936862532081139847),(1233,13651108582384393183291),(1234,13651153631026661179442),(1235,8486466158039661658246),(1236,1094503917638443174),(1237,9298244509318241558704),(1238,98968060395688),(1239,8966180598543021719758),(1240,1121529913448792245),(1241,133605092925590),(1242,98967926169768),(1243,1612345298024710191),(1244,3121467),(1246,1058466322848465038),(1247,8671005666816961405067),(1248,1139543212648317117),(1249,127008760971335),(1250,119861130453138),(1251,1666395090623021115),(1252,2072795),(1253,252229069071130638),(1254,544963044850212878),(1255,9150670557278186635437),(1257,132505043869801),(1258,3481963),(1259,76171292811814381505069212),(1260,172631043571771),(1261,85768417001505),(1262,3416427),(1263,123154966257689),(1264,6235720152578331345032),(1265,8590680146),(1266,13208386729564038815791),(1267,11544125595),(1268,1843419),(1269,1711436585461702716),(1270,1728716),(1271,1094495120404332698),(1272,224308023312483),(1273,3449191),(1274,1040449725315760270),(1275,120410752016587),(1276,1117025214578606288),(1277,968389382498762887),(1278,1844890605994411081750),(1279,1053910490579599466),(1280,1135044011537268948),(1281,8486470661084566765659),(1282,4169446095851568209937),(1283,16711614569),(1284,136905574187238),(1285,37782879822005744863281181),(1286,247607957310045204831870730246),(1287,2028466291749516060052333485178886),(1288,6383294111765882896523),(1289,1013428127685329041),(1290,15101173920),(1291,14161018971),(1292,1135039063265132746),(1293,133605361377430),(1294,86446829827249108827889696),(1295,133605831172309),(1296,1058466322915647686),(1297,16712106153),(1298,9298172442926768193692),(1299,1139547611231781052),(1300,157236001505305),(1301,157786227564626),(1302,16174915760),(1303,4612231017210527285304),(1304,576514084926324768),(1305,576519582484488271),(1306,576519582283087951),(1307,9335151511563211866284),(1308,1032515441575166157706922516540),(1309,1099011915513651410),(1310,157783945601066),(1311,8634058125577939419334),(1312,1135030261869674529),(1313,138554371817644),(1314,132506990739625),(1315,13577348635934797389872),(1316,109412682498185),(1317,510078448904736627810640551983),(1318,1121528813870252208),(1319,103365435777184),(1320,86445796809574382949490720),(1321,132506252378321),(1322,190222692999247),(1324,76171182140359338062487722),(1325,62870636630567371377090700),(1326,114363102093451),(1327,101714490368134),(1328,1121528814205984944),(1329,1139539913509298381),(1330,132506990543021),(1331,59822521789457141373682874577469112358),(1332,134156727762995),(1333,14430126151),(1334,708167596529167687775148523567),(1335,16712081577),(1336,1085492316847087784),(1337,1139544862318485692),(1338,16712097973),(1339,139103456174248),(1340,70375052673046),(1341,27918336094),(1342,41875611074658063706158893332802814043),(1343,576529479565672542),(1344,55616491349509745386070151),(1345,12685041810),(1346,73148498570861901959028942),(1347,1121529914053157077),(1348,1094501717474189519),(1349,1414199006430904349),(1350,576512433309761578),(1351,4612194984016132948048),(1352,28455207006),(1353,1121530463943221479),(1354,15101198489),(1355,13355929156955920621615),(1356,8634085101539662078048),(1357,15089981642828732006434),(1358,129758144512172),(1359,123155772473377),(1360,1941716),(1361,576512433108434966),(1362,12081062027),(1363,8634085146070889529435),(1364,14430126215),(1365,936862535503708298),(1366,62128917250127),(1367,1139544862251368629),(1368,127008022642823),(1369,1896072624640639046),(1370,1139547611231772903),(1371,188022394642514),(1372,1058466322915647630),(1373,138555109933185),(1374,9298280541963685331113),(1375,118206090666016),(1376,136904701657257),(1377,2007244),(1378,132507057873108),(1379,13208386729564038815782),(1380,157236471242777),(1381,129758143275051),(1382,1062978718568915083),(1383,92369111351433),(1384,6789217058629136621704),(1385,126458267345102),(1386,136904768422005),(1387,16711852216),(1388,1035926881885814886),(1389,23220412490),(1390,282280555275775397087943393298),(1391,113652604392412726822567977),(1392,94909606117808148738621487),(1393,209460992106538),(1394,2535581007851665260734022372622370),(1395,9298280541963685781712),(1396,136355616964813),(1397,31133086873890274567962641),(1398,9298276039463032750258),(1399,1058466322848104590),(1400,1121528813870252193),(1402,16712106137),(1403,9150666051479267508358),(1404,277331515939597768003812868140),(1405,8966099522201434030248),(1406,94909975115782900746747951),(1407,9150666051479267508390),(1408,1094504467595583665),(1409,492747810991224017340240771176099479879714),(1410,14020088512500852023325),(1411,16712007841),(1412,136905372786849),(1413,16712106145),(1414,136903493574817),(1415,14429634643),(1416,1292601816491900957),(1417,55616786528941771397922950),(1420,9150675058121249792105),(1421,8671005660219421343883),(1422,1135044011537342695),(1423,6789163015433339715729),(1424,2072733),(1425,79171347234849),(1426,124806650757288),(1427,1135041812513841332),(1428,114363102224523),(1429,12618090910408166268953),(1430,70375053156426),(1431,238050575908878),(1432,113643749955257346237980728),(1433,8597011493599558443158),(1434,1094504467595583690),(1435,138554572284001),(1436,133605361377415),(1437,1044962122311327951),(1438,1058470171206344843),(1439,10478020867438799888395),(1440,9335174027362258354361),(1441,576514083986341910),(1442,623994324019996167825358405792),(1443,132506722107537),(1444,1089990971021230278),(1445,1085496716772876433),(1446,1139544311555875029),(1447,1139544311555596466),(1448,563016481593081916),(1449,1049465722005807314),(1450,576529479565557820),(1452,16711999657),(1453,1396179110363332630),(1454,4722776353871411855374),(1456,1085496717980950733),(1457,103915124400267),(1459,1080992560945946667),(1460,14429634631),(1461,1085470876638642321),(1463,129206845038795),(1464,13577366650333038387277),(1465,1053941280395296874),(1466,14429085719),(1467,1666466566462398514),(1468,64079857652130375701569672),(1470,1794205),(1471,927840490828922958),(1472,1736913),(1473,1035941169227751463),(1474,2373289537630070148210128476233734),(1475,136905372401833),(1476,1139543212715114672),(1477,1139543210634739888),(1478,6973698010165114249352),(1479,126458267287756),(1480,111834825621627466419028018),(1481,131953543487632),(1482,113253590360079),(1484,16712007833),(1485,3039519),(1486,30225580726323877744304167),(1487,1292596872448065586),(1488,3468258134273986658318),(1489,1139547611030405333),(1490,1080949682677350433),(1491,8265123242997524987979),(1492,1085495067438088337),(1493,233104854622302),(1494,170430141235238),(1495,136903493353653),(1496,103365905481785),(1498,16980213917),(1499,139104597401773),(1500,29058850848),(1501,127558852591655),(1502,1396148322628190227),(1503,1008919572671488015),(1504,19260989522),(1505,41875225666782005104206695762565955729),(1506,123705595469969),(1507,91282533492991351870316558),(1508,109412398870107956040917039),(1509,190222021910610),(1510,563003285104148497),(1511,15101198493),(1512,76171477324297712480788658),(1513,13208413754460270772271),(1514,981883686357368922),(1515,1914089222441812010),(1516,2454419175439955638654474631086114),(1517,1085487920612253835),(1518,1121530463808970936),(1519,4612194984015730294826),(1520,1085497267669303441),(1521,16175079569),(1522,11585483105583132950578),(1523,1085496717511073962),(1524,85772108308513),(1525,123708950970513),(1526,1139543212648358057),(1527,123705796829329),(1528,1094503917571096749),(1529,7708172342585058639873589943697451),(1530,79168729899023),(1531,98967925956720),(1532,3468258134273449705486),(1533,123709286514833),(1536,117661100073106),(1537,940910601039015841513018605628),(1538,13872496542763753201720),(1539,238049569275921),(1540,101166680875153),(1541,8929075406574271570034),(1542,1058470171944542346),(1543,8892398123648451748008),(1544,981888633891168346),(1545,76473745663672969002844328),(1546,1139543212648317100),(1547,37783101309056310470631441),(1548,1396182408294162473),(1549,7870342485614900686633916969615394),(1550,76171182131337843545833642),(1551,7563930766829495091339),(1552,1135035757279698987),(1553,76171219020334484220641449),(1554,1135039612953878697),(1555,6789194545029046280331),(1556,76169115848285464615452828),(1557,103366442352689),(1558,4722929496602325114974),(1559,9150512881256066572303),(1560,72544182901655031775617067),(1561,1139544310817661106),(1562,86447494243329625943932975),(1563,1134992876326101017),(1564,1008892084880678937),(1565,8264992619920727711840),(1566,828761849050955933),(1568,10552519474049360191520),(1569,1414228696466153519),(1570,103364830896177),(1571,846777896358117521),(1572,100949475365906288218857486),(1573,55616380669045303061651592),(1574,8966131047950527881366),(1575,56825306493165181198278796),(1577,13208337187767570735142),(1578,138555110105273),(1579,1085484072322023622),(1580,8486466158036507517062),(1585,1058472920455184591),(1589,1085466478122459304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba218bc9d50a49 0x26220c1c1270306 0x2ab2174c84f0b5e 0x2124054838105ee) (w 0x214442a884f05d2 0x49c3958183104a 0x1cac4eb8a028307 0xba60548183024e)) (q (w 0x8fa17bc4930fa5 0x16bc174437d879e 0x49c395818314fa 0x5b451242e98152) (w 0x232456483e30ef2 0xbdc2d780a90f32 0x2a409385d1119e 0x16fc127859e8707))) (q (q (w 0x12a40d3844f15ca 0x105c49f8625091e 0x2ab44ad83490a6a 0x25c1c188490702) (w 0x23ec37d871713e6 0x235445a891b127a 0x204c26f854714f6 0x12ec41287bd1096)) (q (w 0x1cac0c182f7109a 0xba442a812710a2 0x292c41640978152 0x2d9c4af4183905e) (w 0x22e20d3c87d0f46 0x77c51242e98192 0x2e841f18a6885ef 0x2bd4164872d144a)))) (q (q (q (w 0x2cba1c1c0a90b56 0x16fc51287310296 0x1e841c1856707d2 0x5c0c1895d0116) (w 0xc5c35943838152 0x69c3d08a5509fa 0x275c1c181830556 0x2a404b8017024e)) (q (w 0x78c32341838b5e 0x2a40a5816311b2 0x300c0e78ae283c7 0x24242314317905a) (w 0x14843eb86170707 0xd5c30a439d918a 0x2d4c3e543f386a2 0xe741f9845907c6))) (q (q (w 0x16ac2d38293058e 0x2d521cec0a9002e 0x11740f1839d0ace 0x78e0548017062e) (w 0xc5e2d384af0ab9 0x243443e838110b9 0x159c2dd899914aa 0x10041fe80e5062e)) (q (w 0x251c49e86130752 0x58c46c86470c2e 0xe7605480170296 0x20b43ba80eb0831) (w 0xfce05488271052 0x12242fc8c430abd 0xc7452a86eb0d6e 0x554075890c8833))))) (q (q (q (q (w 0x21f442e87810702 0x16ac14983f30832 0x30243a944518a8e 0x2dfc1f98c170526) (w 0xfce413882f105a 0x22ca231c0a91465 0xeaa23ec15501d6 0x12e4106875f02ae)) (q (w 0xa4c5cc82d11812 0x21745b9847d0f02 0x16041f9846310fa 0x78c150839d08a2) (w 0x2d642a383ed002e 0x60c3e280a908ba 0xdf20c1c097024e 0x16ac2ae855f051a))) (q (q (w 0xdf6045801683c7 0x60e0c18a171191 0x5c2d789d7034d 0x175c2ea885f105e) (w 0x69e05481270306 0x232432a83a91455 0x2a4093882f05ee 0x175442f81a70b5e)) (q (w 0x25c09381830bae 0xfa418b83fc8307 0x52c50541a787c6 0x275c5128017109e) (w 0x20942d781a70f32 0xc5e05480970306 0x16fc3ab8c070e61 0xbdc155814b02de)))) (q (q (q (w 0x159c2d788250f32 0x21442ea83171412 0xbde04b81270306 0x1de41dd82931855) (w 0xe0400b81550116 0x2a40a58b591822 0x213c27e86c1129e 0xe0422e80970f8a)) (q (w 0x214441282f71092 0x213a18bc1270306 0x23242ab8a19185a 0x159c0c188510baa) (w 0x11641a681271412 0xbdc04b831703be 0x5bc61a40978152 0x13b424487cb144a))) (q (q (w 0x1adc35988cf13aa 0x220c1b48c21063a 0x5c42b883513ae 0x60e04b85af0152) (w 0x1acc47e837d06f1 0x1f14441831d15b6 0x222442b818310ca 0x2a404b8835024e)) (q (w 0x233c39d87668307 0x289435b814b02de 0x23241d483e3085a 0x77e0548857106a) (w 0x77a17bc359111d 0x77e0c180970b5e 0x21944648b370e85 0x49c42b818303be)))))) (q (q (q (q (q (w 0x217a04bc0a9012e 0x20400741279532 0x77e05488b48307 0xc5e4138bcb1049) (w 0xd6642e8ba715b5 0x100432f80c90ac9 0x2b7405f814286fb 0x5121cec0a91052)) (q (w 0xc3c1ed839d06be 0x10bc240847f0f76 0x187447d83590c26 0x2a453d88d5128e) (w 0x2a4494814286b3 0xd545a6845a86bf 0x116a1cec9af0926 0x24544648ae907c6))) (q (q (w 0x212420c88268757 0x176c30f43bb90ba 0xfce054885514da 0xeec1f9854706b1) (w 0x20cc20c89fe86b3 0xad416844198bb6 0x30cc47a88b9047e 0x2fa41148a2d08b6)) (q (w 0x10641ac814b153e 0x16c41f683bb07e6 0x245405480170a4e 0x242c14f4419812e) (w 0x10be4aa8aa6885b 0x10042b080fb047d 0x29dc01e88f888a3 0x8fc071876f0abe)))) (q (q (q (w 0x2fa422883cf07c6 0xeec1ac814b153e 0x24544aa801707da 0x2a404b8419155e) (w 0x20ca071c0971642 0x1b2a1acc8270bb6 0x87c1ddc6670bb6 0x1c4c3334419844a)) (q (w 0x23643648bd516e6 0x28b411488bb043e 0x139c48a89f905fe 0x23a42e2858305ca) (w 0x25c00b80e30b0a 0x1d0418b40e38152 0x54453c43178152 0x1e82228c0a90f2a))) (q (q (w 0x2354231861d08d2 0x255421784510152 0x10bc1f98848885f 0x2a420080e5002e) (w 0x10be4aa89e287e7 0x1e644288151129d 0x77c35d842f1092 0x25541f983a9062e)) (q (w 0x38e0718097122a 0x73c47385db10b9 0x212218bc0a9002e 0x38a1f9c8550bb6) (w 0x1512071c0971642 0x26bc1d54451843e 0x176443a43ab8a1e 0x27cc4db446390f2))))) (q (q (q (q (w 0x11fe48a809688fb 0xe0453681511201 0x2094424879910a2 0x255446483a9085e) (w 0x5c1d5847f073a 0x38e054809701c6 0x2b421d5c6ad0c25 0x38a217c23f1172)) (q (w 0xff2071c0971642 0xd5425782e507c6 0x29dc5db8a27092a 0x288c0f1828d164a) (w 0x38c2be86290b4e 0xe745744097812e 0x78e28d845081c7 0x14ba228c4d50929))) (q (q (w 0x159c320447f8152 0x29ec6168a3513ba 0x2ba45c74521863a 0x1fe451987fc8a5f) (w 0x16ee0548097100a 0x16ea290c0a90a41 0x25c406880b0ba6 0xbde39582f68b77)) (q (w 0x18163ca814d0ee9 0x14bc05482f71405 0x25c3fe85bb13ae 0x1ff45e08c408a5f) (w 0x23241d4816f071e 0x294c5128ae70296 0x14bc22e80970366 0x69e0d3871e8367)))) (q (q (q (w 0x1e444038a050e9d 0x21f22ddc7f9100a 0x1c122b8c0a90ae2 0xe1410b8533165e) (w 0x21443ab84fd0baa 0x16ec4128857109e 0x5bc0a5838f11b2 0x1fc2b8438f8152)) (q (w 0x69c1c78a248b77 0x117429780970366 0x23243e382ce834f 0x275c5698a2508c2) (w 0x6ce22e852f034e 0x2822167c19d0eb9 0x11841aa81b311a6 0x275c4648ad30f8e))) (q (q (w 0x308a0d3c52f034e 0x28cc40241b3831a 0x25c40685d30ff2 0xe3e04b880b0152) (w 0x11aa20fc5af083d 0x11642eb893b0e6e 0x5c18e87e50ffe 0x2a43fc8805101a)) (q (w 0x209c2eb883488bb 0x12543e5845c88d7 0x69c04b838f083e 0x21921c7c0970ffa) (w 0x1754290441f824e 0x1fe4402880d100e 0x25c3fe838f012e 0x69e2d781a6871f))))))) (q (q (q (q (q (q (w 0x129420b821117b1 0x201c1c08aad0da6 0xd041a8835513f2 0x27cc1a48ad308b2) (w 0x246c47d86fb0e2e 0x1ffc40188d5116a 0x174c00b81a70f8a 0x20043fb880d1016)) (q (w 0xe3c04b87af0ff2 0x67443a445d8152 0x23242ab8a08894b 0x5c10689628a43) (w 0xd341aa8a2d09ee 0x148450c452f8152 0x200c3ff85d70a5e 0x11641a68097101a))) (q (q (w 0x11740d387c515a6 0x194443241a7871e 0x24540d3438f966e 0x1fe45ca871288b3) (w 0x1ffc40287fd002e 0x116404b80a90f22 0x14860aa877088bb 0x11760d38b2108b9)) (q (w 0x201c1c08b95084d 0x2b4c22d801701c6 0x202c2ed87f90ffa 0x69c1ce87910ffe) (w 0x116422e80a9012e 0x38e086813a812f 0x25e0d38b21012d 0x2ad40ad857d1411)))) (q (q (q (w 0x25e0d3845d012e 0x69e05489290d39 0x304a1cec22518d5 0x2b4c5424427964a) (w 0x2a2a22cc0971192 0xa6a22dcb051372 0x2a40a144218842 0x51e05481468287)) (q (w 0x5220a2c0a90289 0x2a421541498152 0x117605484808857 0xfda23dc0a908f5) (w 0x2a41fc43f78152 0xd8e054836287f3 0xd9a1b2c0a906c9 0x2a44b943678152))) (q (q (w 0x14be054896c8903 0x28ba2abc0a91461 0x2a455146158152 0x18be05488b68c3f) (w 0x246a2e8c0a90ba1 0x2a453d46418152 0x194605488d48c8f 0x2a3232ac0a91521)) (q (w 0x2a400b46658152 0x120e0548482802f 0x2a3a359c0a91659 0x2a446046c18152) (w 0x10ee054843a8dab 0x240a2fbc0a90bed 0x2a456446d98152 0x1bae0548a7e8dc7))))) (q (q (q (q (w 0x1a2a37fc0a916a1 0x2a45d5468b8152 0x1c3e0548ba08e0b 0x2fca389c0a917bd) (w 0x2a451c471f8152 0x1cb60548bf88e57 0x1eca285c0a90a15 0x2a41f847318152)) (q (w 0x1bde05486f687e3 0x15da39bc0a90f75 0x2a43bb45778152 0x1d0e0548a1c8e83) (w 0x30b23aac0a911c9 0x2a4528476f8152 0x168e05485a28eef 0x16e20e9c0a903a5))) (q (q (w 0x2a436945b98152 0x1e36054892e8da7 0x1942054c0a90d39 0x56c446469d8f72) (w 0x1ece2ee85d7110a 0x2c2a3dcc19d0a5d 0x1eee47b82e507d2 0x23dc3dd82cb1459)) (q (w 0x1e36076878c8f77 0x1d8c5758af110ed 0x3b43dd883102de 0x21da3dec16d0f0a) (w 0x170a3e2c2ed163a 0x9340f0897d15f2 0xefc52a812b025a 0xdec06082e10d36)))) (q (q (q (w 0x102c3e287ad07f2 0xaac38a87bd0826 0x21b42ca85271516 0x251c484860f103a) (w 0x18644958617127a 0x5b43c280ed028e 0x20c40b7876300fe 0x20240ad888d0f76)) (q (w 0x7864f484588183 0x302126c843163a 0x1eec0ad824d0296 0x2f3c3d240c1890e) (w 0xa345d740c18182 0xd8c2898aca849b 0x242447e8ae1053a 0x53c0a286170c36))) (q (q (w 0x1fc440489650556 0x20c43d28a6f049a 0xe843b183750f76 0x223406085af14a6) (w 0x20400b437b82b6 0x3041d0876306f6 0x1cea060c7bb1062 0x24921bdc65d0c3a)) (q (w 0x87c13a4413833a 0x1c5649683f884eb 0x20f239dc4731045 0xaac40147bd88e6) (w 0x28b417247c58f3e 0x25c3e588f70596 0x12523e9cafb164a 0x13443e587d78a26)))))) (q (q (q (q (q (w 0x121458384610a82 0x87c516891502ce 0x11c417686848fcb 0x5c2fd873b0f7a) (w 0x15041ba83a10e8e 0x12e413e822d0a26 0x158424484950032 0x1f2c57a85a70b56)) (q (w 0x15fc543844d07c6 0x1f9447b8097043e 0x3045378a750fa6 0x1f4c10f8a2d05ca) (w 0x27a40608a7514de 0x1a1644a85aa8183 0x1f14401857910e5 0xe6c29b833c8af3))) (q (q (w 0x1cee1d986128737 0xaac30b890913b1 0x1e6442b87791452 0x59c0b680c102b6) (w 0x1cea3dec9e90296 0x3040a18617128e 0x1ef43fe473b8296 0x5fc39d47bd93d2)) (q (w 0x1cee0b683ed0f7a 0x1f1c35047bd8032 0x294c002800908b2 0x16ac26883e507ae) (w 0x1004164816f0b5a 0x3042a389e90f7a 0x32c58683d687cb 0xf94060854713d2)))) (q (q (q (w 0xff4584830488b3 0x116439d80191552 0xcfc2c88b0a860b 0x24049836f069a) (w 0x5bc0b68aa901fe 0x125c4f4845907ca 0x56c1828395163a 0x1cec00c80c10a8e)) (q (w 0xf9603f8146860b 0x1d8441785bb10a1 0x11d404644598baa 0x16ee5ba842a8b23) (w 0x1172350c9150d61 0x1ef61c3873b8d76 0xd921bbc37708b9 0x6640a34365929a))) (q (q (w 0x7ea3e2c07d0333 0x144c53047d380d6 0x11ec0ef86ba8fcb 0x2592411c5db081e) (w 0xadc159813313c2 0xa240d787308267 0xbd445781cf0956 0xb741ed83dd0d06)) (q (w 0x19e434d83bd05be 0xbe42f280010ca6 0x9ec13c8237045e 0x20c44fa8877033a) (w 0x52456d808b010e 0x1ab43268717117e 0x77c32a83ed0c3a 0x24d44f186510ba2))))) (q (q (q (q (w 0x177407287d1103a 0x3024111896485bf 0x42c08680df015e 0x8a416f888485eb) (w 0xf40878c2685bf 0x214c3f882df015e 0x154090805d1012 0x1e14001804300d2)) (q (w 0xa2c4b242df8ec6 0x2256111811d107b 0x228617a80af043a 0x1e9409780731129) (w 0x20f6147883c912b 0x2284039889505a2 0x1ae401380210266 0x1d8c3c280c705be))) (q (q (w 0xf408e41338f4a 0xb44159813512ca 0x91216fc073107a 0x2b444b248958192) (w 0x20f416f8223015a 0x1f8a16fc7a500e6 0xadc15989650446 0x1e9416f82f50276)) (q (w 0x474061826485bf 0x52430e86508187 0x259401e80c285eb 0x30e41e82d10566) (w 0x88c4b280df0791 0x3022052c0c3014a 0x29403982b701c6 0x1d8c3d2813305be)))) (q (q (q (w 0x5540ab81510f0a 0x2e0405c40a58296 0x302409d83eb0222 0x30e10e8073056e) (w 0x20f406f8b1f12c9 0xf460540e38186 0x20f407181130276 0x311c4b240e38186)) (q (w 0x4ce41e80df026a 0xf40568c3d12c9 0x20f407181330226 0x5443b187a50186) (w 0x30e052814b02ae 0x2c64176819d0c0d 0x20c425a840f10ee 0xac01487f11086))) (q (q (w 0x137435c84750122 0x44406d80af00aa 0xa6445888504fa 0x24ac1b582e707ed) (w 0xeb404c8619062a 0x2d403c80550292 0xac1ba88228057 0x214c42180f9081e)) (q (w 0x45401c8b7d0802 0xa5c05c402b92d2 0xac08880e10052 0x3024149888b0bb6) (w 0xa60c6821d00e6 0xacc098895112c9 0x248c4b2402b907a 0x20f401582d10446)))))))) (q (q (q (q (q (q (q (w 0x5443b187a50052 0x30c052814b02ae 0xa40aa87848053 0x21840a58bee8053) (w 0x54c3b1402b8052 0xae44c87850056 0x121a052cb9d0411 0x30e01488610296)) (q (w 0x1d8c2d7814f0f49 0x218406183a101c7 0x2b2c35940c38052 0x140c429857709f6) (w 0x1e9457089e90556 0x38c099c809178a 0x17440ef85f90e4a 0xa4430888d0baa))) (q (q (w 0x30c44287f10056 0xa60148861122a 0x1372015c08f0161 0x73c33240b1831e) (w 0x38e10b889a8187 0xb7e2ed87b31115 0x278a1d6c68706c5 0x1c540a443c98766)) (q (w 0x1a1e1d9842a8c0f 0xd9603f836507c9 0xf960ce82390e11 0x9ea359c94d06c5) (w 0x3b41b247098472 0x1f8e24583e48f67 0x272a3d9c2ed0f65 0x1f40a247f18472)))) (q (q (q (w 0x2f1c37b8802907b 0x226e1d983f89133 0xcf2450c50f09cd 0x20d219ec4f10696) (w 0x1a941fc48b38baa 0x1eae3d58646916b 0x22de0ba817909d9 0x150245dc08b0291)) (q (w 0x9c08a48c18732 0xe405c80b7025e 0x234e2698542825f 0x235603a839f0171) (w 0x1952472c28d1361 0x27dc1b748eb93aa 0x162c51b48f99196 0x1a3432849018322))) (q (q (w 0x10d406783d29207 0xfa446543d387c6 0x60406680930ac2 0xdcc3188435036e) (w 0x2df4091443586d6 0xdac31884350247 0x82c618878e886b 0x154318490d8412)) (q (w 0xdae1b9836b086a 0x19d221ac3430649 0x41a204c409081a 0x2fc05e81430c16) (w 0x15a437540bd877a 0x1d8403e87ee820f 0xef61ba848702de 0x103642f8375090d))))) (q (q (q (q (w 0xc3c20d83431225 0x27c50681090bd2 0x1cb40cc860d054e 0x2e7430c861b1162) (w 0x50c1178237032e 0x3ac4e6835f0336 0x206c3f78807050e 0x221c3d1886b0f9a)) (q (w 0x1d840b3814b077a 0x10340b6878302de 0x364094409f90be 0xd40d680a08213) (w 0xabc06c8913006e 0x206c0968129055a 0x201a01ac86b0f9a 0xc240a040378556))) (q (q (w 0x102c08240a1861e 0xdc095412d81da 0x27a4428403781b2 0x185c4a38adb0257) (w 0xef4206814b028a 0x364096414190be 0x1a542f0866d0066 0xabc2fe412d8d22)) (q (w 0x27a422c41ad855a 0x1b3c0d5848f09be 0x188433b86230dc2 0x206c3c6840b05c2) (w 0x2102156c85f10d6 0x217c2a382ad03c2 0x6aa156c8750b2a 0x188419486e10916)))) (q (q (q (w 0x1e34303840b0766 0x22140f0884101da 0xd6c1bf835d055a 0x5bc3b0886b1036) (w 0x27c2ca816d0f06 0x18644f981410686 0x10341de814b028a 0x184a0d5c87510be)) (q (w 0x2841c6812d076a 0xf6c04e8104825b 0x6b204ec0d90212 0x6a406a85c30d2e) (w 0x129c4cb810509c2 0xc4418783130956 0xb9c072809d0d26 0xea42a383fd0802))) (q (q (w 0x159c30988890d62 0x4b44208a09122a 0x21d40d58435064e 0x1d8443587cd1036) (w 0x1e0c0b387a302de 0x5041a1809f02da 0x185c49e89470c1e 0x51430c89f30c1a)) (q (w 0x217c20683bd0296 0x20bc48b8840813b 0x3561ba837f0142 0x10d448b812d1081) (w 0x21ac3e6881b105e 0x1e8c0b7876106ea 0xc540b6878302ce 0x185c4a381410686)))))) (q (q (q (q (q (w 0x52c0a286190c1a 0x27442f840d077a 0x221424983028213 0x15c40088033003a) (w 0x21ac3e68a0f0766 0x4ac42080ed06b6 0x217c42080ed0c0e 0x244a076c1450c32)) (q (w 0x41403281a901ae 0x1aac2128035132e 0x3a4019801d05c2 0x184c44283b9075e) (w 0x245442880971112 0xd7407683ed13d2 0x27406a810906b6 0x1d8443587cd1036))) (q (q (w 0x1e0c0b387a302de 0xc5404f859502da 0x251c30781410686 0x182430c860d0c2e) (w 0xef40a581450c36 0x19b201ac85f081a 0x206c06a8037806e 0x1e8c0b7876110d6)) (q (w 0xc540b6878302ce 0x185c30781410686 0x10341de814b028a 0x19c42ef867f10be) (w 0xda032c09f0b2a 0x1e8c435881b06fe 0xef40a286170c1e 0x170c0d481ac806f)))) (q (q (q (w 0x123c30984e1017a 0x27a42b3854710a2 0x12ac2538a090d62 0xc4418783090142) (w 0x21d401b838d05ba 0x177c34885b100ca 0x19c433e86430cd2 0x1d8443587cd0cfe)) (q (w 0x1e0c0b387a302de 0xd0c04f859502da 0x185c49e89470282 0x52c0a2861913e6) (w 0xde42f840d077a 0xd40218aab105d 0x10340b78375006e 0x1960a0831510be))) (q (q (w 0xabc3aa82131225 0x22243f780d701b2 0x214421e8b3f0252 0x1e0c032837f063e) (w 0x185c307834302da 0x12c1de814b028a 0xdc01a80630282 0x5bc3b081670f46)) (q (w 0x130a01ac85f081a 0x23ac2764037868a 0x7dc2e58a4280cb 0x27e38d85d0813b) (w 0x51a050c2390cc9 0x2f0437140bd919e 0x8e458886e281ab 0x2a2c485814881af))))) (q (q (q (q (w 0x232c5d186b081b3 0x3b62dd88fe81d3 0x2cc05a81690081 0x14c11481059752) (w 0x4261b882fd06de 0x58c47a8041016d 0xd3c0fc807705ca 0x8a42a188c1020a)) (q (w 0xdc417e836f0d72 0x177455f40418212 0x1de014816f10c2 0x218410685dd0e61) (w 0x67403b8487016a 0x14c43f8853039e 0x125c1b78b3d066e 0xbec43b80171012))) (q (q (w 0x1de020888506e2 0x2c1c2f882c7016d 0x41617288f50b5a 0x41419580ed10a5) (w 0x2584255888b0972 0x17444a389f3119e 0xb9c18a86470c82 0x67417e80770d72)) (q (w 0xa41b78041110a 0xdc417d8877002e 0x222c350886080ef 0x221403b85d90bba) (w 0x1061b882fb0082 0x5c03e82170ded 0x1a8443085dd00ef 0x21dc02087630a4e)))) (q (q (q (w 0x1da076c37105f6 0x21dc076888b0bb2 0xdc402082fb0ec6 0x3b65dc85d080ef) (w 0x1de03b88430052 0xfdc1fc83db077d 0x4260148734820b 0x174c094c9151119)) (q (w 0xb7c43080c11116 0xfc442141098212 0x210a095c029157e 0x4b607280f90f9e) (w 0x174c44280c11115 0x233c0a241418baa 0x218416f81ab8ba2 0x5c0458029122a))) (q (q (w 0xa42eb81aa835b 0x6b444680170116 0x21840a081aa83f3 0x22c0d6888d03f2) (w 0x1e120d6c0170052 0x1f40758763128a 0x7e601481450286 0x1e1403e81330ec5)) (q (w 0x5c01486e3028a 0x17e446781df0e4a 0x7e43d241338ba2 0x5c2e888cf0266) (w 0x4ce09481ad1062 0x4a609981410251 0x223409589c910a5 0x4ae094886105be))))))) (q (q (q (q (q (q (w 0x174446780290289 0x1b04247413385be 0x1b3c0ce84a906ea 0x21dc03b80e91632) (w 0x1cd4078812d05f2 0x4cc03c807d0ec6 0x221432089f30256 0x5c01487d1103a)) (q (w 0x218416f81ad1062 0x3e408440778252 0x1d8c1cc80411086 0x20c400b807900fa) (w 0xb7c0d58077035a 0xa6014812910c2 0x1cd2020c33503a1 0x1f43aa407781d6))) (q (q (w 0x426045836681d3 0xcea094c07d0a5d 0x1dfa095c0f90e2a 0x226a096c85b02aa) (w 0x6c43ee413385da 0xc5c2ed87fe8283 0x56c23541ad91ce 0x294c29e41d186b2)) (q (w 0xab60018c5883f3 0xabe1b9834b06e1 0xb7642f88930a5d 0x50a16fc57d0615) (w 0x22cc41742e19622 0x1b2c2e987da8607 0x1d642ed87648613 0xc4e2e988328623)))) (q (q (q (w 0xc5e2c183c70ac1 0xb4218fc8cf0291 0x1572194c223051e 0x5a4194432b8afa) (w 0xd0e2ee87bc8653 0x4ba1acc1530f65 0x17543b7412f82ba 0xd7e2ec86d286bb)) (q (w 0xe6a083c5d3020d 0xa2c003437f872a 0xd54513438d851e 0xef60dc836e8737) (w 0xefe27586e70415 0xfc63b285d90ec1 0x2202205c1c50b45 0x215a206c85514aa))) (q (q (w 0x1d92212c8550ba6 0x203221ac7670ba6 0x2b6a22cc80b0ba6 0x17643d143ad875a) (w 0x176440544a78f4e 0x17543d144e1900e 0x16431845718f52 0xba42b0458380aa)) (q (w 0x2fa461c877a8b77 0x172e07587788b87 0x218c14380eb0c3d 0x5a401f45df8ef6) (w 0x76208cc119022e 0x3ac2d145e9954a 0x49602a81248be3 0x24e220ac41510ad))))) (q (q (q (q (w 0xe3c0e884150bae 0x146414b83a2882b 0xd8a303c53f0a86 0x3ec625454d8a9a) (w 0x69e07581a68c17 0x10da306c08b105d 0x7bc27c43d587aa 0xb9c25541ef89e2)) (q (w 0x2cc0ae8a488c1f 0x67400b40b3816a 0x18861c0880682bb 0x188e2498ac103dd) (w 0x116a318c5810e51 0x13ec38c445b8472 0x190e2a185410972 0xfe2334c8f703c1))) (q (q (w 0x19c61d986131292 0x45233ec31d06c5 0x1e82348c11b04c2 0x15da349c75f029e) (w 0xc142b84695839e 0x10ac27289a28d2f 0x24244a3899b053e 0x1e640a183b30c2e)) (q (w 0x13963c882390f42 0x245c1b880590119 0x3cc5de4059918e 0x6c40d484a8811b) (w 0x29841a98a4c81e7 0xf0c1e6898c8353 0x86610c809686a7 0xa5a1e6cc2514e1)))) (q (q (q (w 0x2342350cae7150e 0x12ec4f246ab839e 0x1a2c5ce85768d63 0x1b060e1803e8d73) (w 0x20ea365c8a111d9 0x126c425886d0a9e 0x1f43b0454f8942 0x215459587868da7)) (q (w 0x1c9a370c8451116 0x9c4d04715865a 0x176c2eb89fe8e33 0x1b459480608e53) (w 0x1b60478a5d065e 0x4ae17380790255 0x41a26ec1c309b9 0x77c35d847b0a52))) (q (q (w 0x1e441548a9a8a53 0xf82154c78b0f3a 0x2cc426485970496 0x141c2b485d90b3e) (w 0x141433a86770552 0x190437f81070e16 0x17643c9878b0f3a 0x1c5c154c56906ba)) (q (w 0x176420b841d03be 0x2ea264c79b0f4e 0x1e6c26481df0a52 0x2ee3d385690bb2) (w 0x10ec1d789190f31 0x17bc1ec86d1091a 0x41c12785070b2e 0x1e4c3c5879d0dfe)))))) (q (q (q (q (q (w 0x6c42b4835d0bb2 0x1b642ec85a10b3a 0x77c38b41b18ad2 0x1e9c05d85d90362) (w 0x8340b682d08363 0x1da42cf853504fa 0x176421184c7061e 0x311429a43af8542)) (q (w 0x189424684bb1662 0x121c1ba8adf0bfa 0x5b42ec878b0f3a 0x1da43d5843b0496) (w 0xebc154841b07b6 0x1bec38b82a10a0e 0x6c40ef86ff020e 0x1e9c2b485d906ba))) (q (q (w 0x296427940bb8176 0x236c4688600820f 0x18dc0c941b1839e 0x17f40c2862505f2) (w 0x2f240d88211042a 0x23a42b041b1839e 0x2a1c17242a99506 0x272410c41a98352)) (q (w 0xb9210cc3550922 0xbec02c43af855e 0x238220dc09700b3 0x108e04b841b1512) (w 0x15fc20085bb0b55 0x131e172848d8786 0x321d7c2fb075d 0xdf2264c2b3056e)))) (q (q (q (w 0x2892279c3fd095e 0x5945f745058ad6 0x141e14381a682cb 0x1f12294c391090d) (w 0xa1c499453581d6 0x20f22b5c0eb0dc6 0x2940744597829e 0x2960a2861b123a)) (q (w 0x2a22ddc0411819 0x2fc21540a981d6 0x2fe32886ad0e6a 0x18060a2889f0e75) (w 0x19d6545890b0289 0x155203dc8a100f5 0x178433682350762 0x143426186f10de6))) (q (q (w 0x540f381af0a56 0x82c398830d0092 0x22fc2e8863b158e 0xd14323899b0caa) (w 0x1dc2024c48b00ca 0x1da20f3c6ff0556 0x1c942df82ab113a 0x1e1c3c485d303be)) (q (w 0x2ce405542358ee2 0x1c92055c3cb1436 0x1da4155850308fe 0x174c4fc85af09f6) (w 0x25c1ca87790ee2 0x15a401485670156 0x2ae3c38789046a 0x8d61f483e30ac1))))) (q (q (q (q (w 0x2ae05587bb03c1 0x1a7202cc39500b1 0x52c0b7874500fe 0x106c58e87870ba6) (w 0x1e2424389e90ef2 0xec605580590eea 0x1da21b0c90306c1 0x294c3c3844d03ce)) (q (w 0x2c743c480290762 0xd843bc41e78156 0x174c3ba878113d2 0xd84249854886c3) (w 0xf0c3c383fd05ce 0xdd452981e7150e 0x1e2405580590762 0x8e401440ab922a))) (q (q (w 0x1de40728a1a83cf 0xec64f4809686c3 0x1d0220dc3510749 0x1da43c485d50556) (w 0xa420d8165122a 0x2ac3c187710762 0x1e242ea82f48837 0xea43098779087a)) (q (w 0x251c20283fd01ca 0x5143d6861705ce 0x5bc3a2838500fe 0x1dd420d84870296) (w 0x1a2a03fc0ab0f06 0x1e221c2c5d50556 0xa411c8385122a 0x2f3c3b480ab0f06)))) (q (q (q (w 0xd8439a43858ee2 0x24543c485d505e2 0x2f3c0a58769070a 0x2ac3c18361890e) (w 0x2ac03f846f0ee2 0x1e2444b876880ff 0x248448a85af046a 0x1dc42e885f90762)) (q (w 0x1e0c03f87870bb2 0x116c3b443858156 0x1dc448a85af0f12 0xe14014807f0f0e) (w 0x1fc1b0877080ff 0xa203fc0ab0f06 0x8dc0d840ab933a 0x18ec4ea8239045e))) (q (q (w 0x6c62e886550186 0x1e0a1b0c66b0051 0x176c2ee878702b6 0x106e5be85c2870b) (w 0xe162eb83850f11 0x1dea1c1c3830051 0x55c4314385870a 0xa34135443d8eca)) (q (w 0x21442ee8848889b 0x11fe3e2875888df 0x1d6407c807d05b9 0x177436142dd8fe6) (w 0x5c0d6815b16ce 0x130e3148028835b 0x19d2286c5dd0e51 0x16bc1d087a10d26))))))))) (q (q (q (q (q (q (q (q (w 0x23dc416808b090e 0x8e4286885d060a 0x21742ca80c113fe 0x2172295c87d0a1a) (w 0x30822dfc50d122a 0x239c2e985d9922a 0x143442e88050a56 0x175448a88828cdb)) (q (w 0x19b6286885d0cda 0x285429485af08c1 0x1754149880715ae 0x73c48a8c2108b2) (w 0x175c61046758cda 0x19b40e781ad0ffe 0x3541d98018835b 0x151c3c88b1d0cd2))) (q (q (w 0x14a406087fd0b5e 0x308422c85d5100e 0x73c0d686750ee2 0x24540d640d58cda) (w 0xc4c41a40d581aa 0x1d9c2ea87608627 0x199c2eb87da8cd3 0x21ac2ea88708ceb)) (q (w 0x21ec10b87b88d3b 0x1762361c07d1112 0x17660d68b670baa 0x6b4182891508b1) (w 0x176406a866d039e 0x216c2eb887a81ab 0x1e242e98786835b 0x19b655d816d0bb3)))) (q (q (q (w 0x1b663b385d70eb1 0x2792286c50d10b9 0x16a2378c8d11146 0x16aa394c6f10972) (w 0x2aec33a828d04ba 0xe1239dc21f044a 0x39416580eb022e 0x56c1dd825704b6)) (q (w 0x1d56112821f0e76 0x3543b2843d0f89 0x8f4600476382b6 0x12d44628499022e) (w 0x173429c847f0966 0x96c12e82570596 0x27f40ce896b032a 0x1d543b185db045a))) (q (q (w 0x89410f815b0776 0x83411480d50e76 0x14e410c804488ff 0x6744b5847f0b9a) (w 0x9743aa89fd032a 0x35439d815b0776 0x87c112820d045a 0x17342488486808b)) (q (w 0x89416589ad04ba 0x2342022c045043e 0xc2400d8ad91322 0x35413e8257164a) (w 0x87c112820d045a 0x19b429a84348433 0xa7a23fc14b060a 0x124610386331212))))) (q (q (q (q (w 0x35421a845900fa 0x20e402282190b56 0x8b41128229043e 0x16bc2b84045841a) (w 0x187400c833b029e 0x32406886390802 0x2e4c03e823f040e 0x8661c7820d0cd2)) (q (w 0x5345d285d50f11 0x2fec10c44b38ae2 0xe3c16582c715ae 0x3ac03f421985ee) (w 0x17cc33982770032 0xb2e03e82070c6a 0x86602280d50431 0x2bfa074c14f01d1))) (q (q (w 0x65423183f10446 0x187410288d10b2e 0xa7c32d865d123a 0x25542708453094e) (w 0x97412082df0ab2 0x83402282190616 0x512022c22d01aa 0x19bc2744219885a)) (q (w 0x18a4244827d0526 0x34427d84010aba 0x8fc2be8a270192 0x8b44aa89010482) (w 0x52c0a142df8a1a 0x193413b827d05a2 0x13a407c86ef119e 0x13ec20084890032)))) (q (q (q (w 0x32411685cd0aba 0x114073823f01a2 0x39e48a80d50a1a 0x108c3778bb90031) (w 0x1f2c244849509d2 0x52c27d82e51392 0x95c12e82d10b9a 0x14340228b8b01ce)) (q (w 0x39e48a80d505be 0x18642b5892b0dc1 0x50c27283850822 0x3e44e48b210232) (w 0xb44200814b0032 0x95c12d800501a2 0x9041228895031e 0xb7c0ad80e70052))) (q (q (w 0x11411680d5122a 0x85c4e5878281cf 0x272a08cc2cb00fa 0x52c21a866d00fa) (w 0x464334425b82de 0x5b40b7825b060a 0xb9c28e41198296 0x13ec0d685c709d6)) (q (w 0x23044ea8a4d0972 0x1b64324839901ee 0x22c03e827708d6 0xe3c4e580eb00f2) (w 0x1a844ef42cb9576 0xe140ce82cb035a 0x95c14989930482 0x143411680d504fa)))))) (q (q (q (q (q (w 0x114073838f1576 0x2f742ac84988597 0x90c20042df8036 0x39407c80190b56) (w 0xb2c16f81ad0826 0x2aec1c7822d01aa 0x1fac275424381ce 0xb9c18a819d0956)) (q (w 0xdbc27d84b9035a 0x230407b8a4d06e2 0x1f423586d90732 0x2aec12180790116) (w 0x11406a838f0a1a 0xc14243424381ce 0x22c26583128597 0xb2e03c85fb0596))) (q (q (w 0xdc40df82931491 0x5bc1cb80b705a2 0x22c03e83030cd2 0x23da1f8c07905ee) (w 0x1f4189843502de 0x17ec1658a4d0116 0x1d1c10c42cb87e2 0x116411685af152a)) (q (w 0xc7434943f18a02 0x16bc2128219075a 0xe841ba84590722 0x8b41f883950626) (w 0x151c12b82408723 0xe4418280c105a2 0x1e3c06c88888723 0x5fa06cc199042e)))) (q (q (q (w 0x3641f8c0eb00fe 0x59c0b786970cd2 0x114e17b814b02da 0x6423985af0965) (w 0xba414980d10802 0x114c168827d1172 0x90c165839105ee 0x8b406a804501ce)) (q (w 0x19a40a780d8808b 0x15c45fd866900fa 0x100400c80f90b5e 0xb0416282f715ae) (w 0x2a0c06480d1122a 0x366022822d01aa 0x39e43d85d510e9 0x96406085470481))) (q (q (w 0x512121c0d9008a 0x1d1c0a242c58296 0x1b042fd82c5022a 0x18744d58be10a82) (w 0x32406282990cba 0xadc5418459000a 0x8b406a830903ee 0x36402282590542)) (q (w 0x34437a40058486 0x11461284951506 0x90412180d9000a 0x2b62002c04504b2) (w 0x20e406082df0e52 0x7c4112830916e6 0x354002820d059a 0x1606c804504b2))))) (q (q (q (q (w 0x1206cc2250019 0x2742a04005922a 0x96415c8a8301b2 0x7dc33a40d9808a) (w 0x1b6411482271182 0x2aec045807d08d6 0x7441cc831083e3 0x56c06c808b00fa)) (q (w 0x14022825903e2 0x1ffc2ed880a81b3 0x114150870e844f 0xa3c4a84243845a) (w 0x90c0a585c3153e 0xeec06480c5044e 0xaec15c815b1506 0x364002804504b2))) (q (q (w 0x67431381ac818b 0x2aec1508657057e 0x1ffc2eb880c8487 0x6b46128674859b) (w 0x195c121819d056e 0x8b406c80c5059a 0x143402282590542 0x135459240c5800a)) (q (w 0x3442be832b092a 0xe3c15c8a830482 0x14062825912aa 0x239424c4005808a) (w 0xa7a022c4d10036 0x262c27440c58bf2 0x31436e86ef158e 0xa424582cd0472)))) (q (q (q (w 0x3460ce850d01aa 0xd8c00c866b0829 0x238403e846b08e2 0x88413a86d906ea) (w 0x263455e85810cea 0x125455d80050abe 0x1f436c40d98946 0x18ec33a820b0442)) (q (w 0x263455e868f0b02 0x1406a80d90abe 0x128c24a819d1576 0x175c3cd40d181a2) (w 0x3ac29742418f52 0xa2121c385118a 0x11342b385810fc6 0x3a4120824301be))) (q (q (w 0x1b6433a807d059a 0x8341128229043e 0x1406a819d01a2 0x1262068cabb0a1a) (w 0x6c02283cd0352 0xadc55e8674808b 0x6740f885a30b86 0x2aec02281ad01a2)) (q (w 0x6a61c280eb01aa 0xb341208a3d0dc5 0x2312120c2a10566 0x7c40d485a30452) (w 0x6741c280eb0482 0x2aec02281ad01a2 0x99c2d541a981aa 0x6b406881a90526))))))) (q (q (q (q (q (q (w 0x2b1a0d4cabb008a 0x3644d580290972 0x1a3431a89f30586 0x6a40f8820b0c72) (w 0x1140d6819d01a2 0x11606a850d1576 0x10d40ce807d0be1 0x3460a583050cda)) (q (w 0x8e40148bd10abd 0x82c31989090532 0x10d422c819d00fa 0x1254150800501aa) (w 0x151c34240d98946 0xb0406c80c115ae 0x174c43c40d9808a 0x97c2d541a990f6))) (q (q (w 0x135c56c41f184ce 0x13ec1ba82b70a8a 0x257c292867d0f3e 0x7c447b882b0102) (w 0xa6432d88fd13aa 0x21cc2948239109a 0x6c43d875d1006 0xc1406085470932)) (q (w 0x11406c82a101aa 0x2bf40a7837a83e3 0x90618482b30f4e 0x294c4af84390849) (w 0x7dc15b85410f4e 0x10d406a83130482 0x6a40228c2508b2 0x7c42e9888101b2)))) (q (q (q (w 0x1cb2120c04511ee 0x90e336807d01d6 0x10d415080d50482 0x512120c1f108b2) (w 0x97e03e814f147a 0xc2216fc4590f52 0x90416f82b3056e 0x7c421a81a9184a)) (q (w 0x36615080d501b2 0x11406c809d17c1 0x21c4581888281b3 0x116457e82390ba6) (w 0x1320f8c17701aa 0x92c03181f1006e 0x90c3d48119141a 0x174c14388711042))) (q (q (w 0x185c48489dd15fa 0x168c0a381730336 0x1164107821301d6 0x19b423f843501a2) (w 0x52c0b3816f060a 0x114165852701aa 0x145c026403781b2 0x277403186f303e2)) (q (w 0xa7c30b8a0d0bfe 0x53c0a281e50546 0x20843d482df01d2 0x35457e85d310e2) (w 0x36402282cb0a4e 0x65c0cd817308b2 0x30d42e9840c809b 0x1141ca831313d2))))) (q (q (q (q (w 0x13432e861d0d5a 0x10d40228037090e 0x62026c0450b5e 0xa45d689e90846) (w 0x264c31a82390be6 0x3540d4804d0416 0x364168827d0596 0xdc24383a108b2)) (q (w 0x25dc0f3404d808a 0x128c0ce84951326 0x1406a8459009a 0xb4413e80450596) (w 0x1dc2026c0d9006e 0x17cc3e1827901d6 0x30406a820b0c6a 0x35c2d7879e80c7))) (q (q (w 0x674401877f10f6 0x151c24c801b00c6 0x9f402680c10526 0x364165803705a2) (w 0x1f42bc4037808a 0x21ec01b820d0b5e 0x3042a384990036 0xe541b7404d808a)) (q (w 0x6c02682ce80c7 0x11406085470932 0x3660ce80370452 0x7e2074c52b1009) (w 0xf9208cc28d15ae 0x4643ed89670b66 0x1bc427484b909f6 0x18cc4ee80c10916)))) (q (q (q (w 0x1343ae4119840a 0x6c06c80e90232 0x149c06085470932 0x114106821f044a) (w 0x6e06a80370452 0x13644185d31101 0x109206cc5650051 0x18cc4a389e914aa)) (q (w 0x3541068081040e 0x13401b8229086a 0xc4a026c0450036 0x11fc00d804d11ee) (w 0x11401b820d0452 0xde48a801b81aa 0x8e456385e30531 0xae415a83ba808b))) (q (q (w 0xc444e989e4809b 0x104c062807d0dba 0xecc1d540e98472 0x6208cc3f50cba) (w 0x27241f98119014e 0x2e12053c15b0472 0x155424e830d068a 0x12b427484ed0aa2)) (q (w 0x1b74377870d13ca 0x3a406280f901ea 0x29c4b5819d0916 0x89c0e8815b0472) (w 0x143406a85470932 0x29e01b801b02b6 0x27b2062ca650775 0x3a62e685610a32)))))) (q (q (q (q (q (w 0xfa42c288e10189 0x29c01480e90b8a 0xdc0e88005009a 0x3a2053c01b02b6) (w 0x31617f809d0b8a 0x157c47085c50a81 0x8940628495046a 0xa840228226818b)) (q (w 0x12e44b584e7033a 0x56c52282ff0a82 0x19c41f94045844a 0x6417389c901f2) (w 0x56c2698b3b0962 0x3dc03e831081d3 0x27cc10589e50972 0x13a437786e90c76))) (q (q (w 0x3a44b5819d0916 0xa40ad850d09f6 0x74405380c50932 0x354002801b006e) (w 0x29c0628029008a 0x35401b850d03a2 0x2e2201bc01b000a 0x1af410540a7844a)) (q (w 0x67414b83110102 0x15040228029131a 0x25ac05382a1044e 0x1406a82ff092a) (w 0x143401b801b02b6 0x1fd42384045844a 0xfcc33580191302 0x18e418e89f30d1a)))) (q (q (q (w 0x22c10583bf0c6a 0x143401b800501aa 0x67402284fb044a 0x128c24a801b02b6) (w 0x3162a684ea814f 0xc741f9831705c9 0x1406a808b018a 0x146427d850d006e)) (q (w 0x25ac4698375008a 0x89400d815b014e 0xd6c2208606814f 0x1b9c27440e9844a) (w 0x4660ce848b0416 0x31418e80e907e5 0x134c469837502b6 0xa4045811912d6))) (q (q (w 0x89402284fb014e 0x56c286803701aa 0x27241f940458036 0xdd4062831d014f) (w 0x56c286803701aa 0x3e41fc40c58036 0xeec2c285630752 0xbb44c084b903c6)) (q (w 0x27cc1f9866b0032 0xa431a831d1256 0x67408c820b077e 0x1406a849512d6) (w 0x56c022850d006e 0xd9a062c0c50036 0x1bb40ca868d1386 0x29c18e84eb077e))))) (q (q (q (q (w 0xdc06a85470932 0x31400d815b0a1a 0xeec10f8b8a814f 0x1344c68b4f05ca) (w 0x8d417240c582b6 0x18ec103820d1716 0x31424484e90dde 0x1406a80a70052)) (q (w 0x56c022804d0a1a 0x29541f940a78036 0x251c286815b1392 0x35410682070c66) (w 0x2e2400d80370116 0x13404580a709f6 0xdc00d815b008a 0x2f8200dc01b122a))) (q (q (w 0x17743ff40378452 0x17743cd4045900e 0x175443e40a78f46 0x187416240c59106) (w 0x3a606a820b0c72 0x46636285dd0ccd 0x24020f1c07d0cd1 0x177436941e7856a)) (q (w 0x4620f8c07d0eb2 0x21d20fcc21d0446 0x1b8a102c85b0bba 0x35459080a7085a) (w 0x6c02280290472 0x5a40f882188483 0x3540a58241070a 0x6c02280290472)))) (q (q (q (w 0x7e40f884908433 0x8e40f380d5041a 0x79e00d80450052 0xfd20fcc44908dd) (w 0x3ac5ad86451212 0xb4413e8293070a 0xa411c821903ce 0x27b20f3c01b008a)) (q (w 0x140f388ef0736 0x109a0f3c5bf122a 0x8664a0857d08a2 0x8142458b9113c9) (w 0x196445f870b1582 0x126411c82990cb6 0x46414882190052 0x1406a850d008a))) (q (q (w 0xad415c82a10036 0x2552002c91503ce 0x16002801b122a 0x97a0f3c585155d) (w 0x38c3c788890556 0x186c139891d0f8a 0x52c06a82c508a6 0x3a40b385710cd2)) (q (w 0x6c1c7816f03c6 0x242c37140e9800a 0x222440387831306 0x9060a985348433) (w 0xb1c121cad717f5 0x6c002838f05ee 0x674581424b81d2 0x81c2d1852d042a)))))))) (q (q (q (q (q (q (w 0x8bc15082a70596 0x247414f829d0472 0x185c30d890913ba 0x17543ec880d0dc6) (w 0x12cc4ab821901d6 0x15c4062869d01aa 0x6c1c780e917de 0x90a10cc24b000a)) (q (w 0xe3c17b82190526 0x866074801b000a 0xa4c50a8ad705c9 0x8e40c984e88497) (w 0x1b44396829f0b6e 0x67448488910bde 0x1f3444486170dde 0x1e3c0a380bd0b46))) (q (q (w 0x54c1098217041e 0x92c4ab824101d6 0x3a410c866903c6 0xbdc34e838f018a) (w 0x1606a801b000a 0xa454985a51351 0xa8411c801b85a2 0x654252872d053e)) (q (w 0x185c48480050b46 0x133c07340bd828e 0x1b94083848f0926 0xa42f782d10da2) (w 0x9e411c822f04fa 0x2f40e281fd04f6 0x85c107878f0f9a 0x1426f820d0426)))) (q (q (q (w 0x17cc334869d0b2a 0x78c0a3861913e6 0xe941a08066817b 0x2b5c2ff89210c06) (w 0x4fc13e827f090e 0xd45ce80a31516 0x1a7423b85d51036 0x5d430486171212)) (q (w 0x186c48e8209032e 0x7340e381e3028e 0x3ac0a980bd0482 0xa845a240358cd2) (w 0x16d4014829b0926 0x19e09f827d04fe 0x71c01a8821173a 0x1a742ca800509be))) (q (q (w 0x5d430b899b1212 0x39c0cb8241038a 0x247405e8209033a 0x3ac0f181470c36) (w 0x203201ac66902a6 0x822051c8070baa 0x61431f82f90436 0x71c13c82830bfe)) (q (w 0xa7411b822f173a 0xaac17087cd1036 0x185c48480eb0baa 0x186c48e86190be6) (w 0x9f412140bd8dc6 0x19c07340c584f2 0x137c062819d173a 0x266c48480eb0b2a))))) (q (q (q (q (w 0x1b8c30c85f30c2e 0x15c405e88210fb2 0xd404d800517de 0x28c0e381c50d3a) (w 0x65c141827880cf 0x8e400d80e6817b 0x8340ca819d0542 0x6642d1872d053e)) (q (w 0x2f430b890900ce 0x15c437186190be6 0x28c002803517de 0x2fac181401b81d6) (w 0x2fbc259801b0116 0x24544ab80a3006a 0x121c1bf85048037 0x16bc2a38b1d092e))) (q (q (w 0x6c0ad80c113d2 0xe845a3401b800a 0xa412785b4806b 0x71c55a82770536) (w 0x24244cd85f3014a 0x185c30c87710efe 0xcec2ea8197033a 0x1f410b81990a5e)) (q (w 0x1e0c4ab801902fe 0x1df403f876b0e8a 0x165400284df0ee6 0x6c182816f0296) (w 0x1224225802880cf 0xd541a684f1166a 0x28c2d585671586 0x185c4cd83050592)))) (q (q (q (w 0x24540f180eb028e 0xc140b7814b000a 0x28a052c0670036 0x1b94267848f0472) (w 0x9e412485ef0da2 0x83c2f989f304f6 0x14bc30c87cd0426 0x1b0c0ce81470baa)) (q (w 0x19a40f180e701d6 0x245400284df0d3a 0x52c0b7830500ce 0x6e05285950036) (w 0x19e15182330535 0x28e07581530251 0xbdc1068229086a 0x15841e18018814b))) (q (q (w 0x8e4506802905de 0xb4413d825904ce 0xb4c0e6886f0be6 0x168c283861904fa) (w 0x83c05481a706ca 0x10d405181530426 0xe8452985fb0626 0x2942438375072a)) (q (w 0xbdc2ec845901d6 0xb9c4ce40bd8036 0x12a40d1801d0352 0xa424780110066) (w 0x11640e68239141a 0x1b4424285430972 0xa1c40f886f0bde 0x17cc4f9827b04f2)))))) (q (q (w 0x83c2d1861902ea 0x3ac05281470426 0x5bc21a80a300fa 0xbdc2ec80bd0296) (w 0x91c00d800509be 0x1fc422c4011922a 0xce3d48159003b 0x72052c9af0051)) (w 0x176414380bd82a6 0x30600d8037086a 0xc58052 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(2,15704530991),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,68008755831365882874290214),(11,46),(12,1753174),(13,1121520012474982447),(14,623996737960425681320675581966),(20,1982578),(21,62871780292669494613074056),(24,127558852821160),(25,41875712291082840300766753901680664590),(26,132506722246801),(27,132506990682257),(32,1058470171944542347),(34,131956428775482),(36,11693395901397533929811390012770551132068507861026),(38,9335169517162608263297),(44,1085494518890553551),(49,1085491219147604110),(50,576519582752784426),(51,1414193508872790045),(54,936862535705043083),(59,8590196761),(61,1139543212648005808),(63,123709487775768),(70,1396163717200396307),(74,13825605775),(75,133605294268622),(78,15906717885),(79,70372099932182),(80,70376462180394),(81,216198623187378193),(82,8707921675711564857458),(83,1080987066341269532),(84,1288072927291637785),(85,1058472919313989746),(88,136355549880501),(89,515043206896254627164032450700),(93,9150287690829002579996),(94,623996737960425681320205754382),(95,576510785048805395),(96,41875570512315036277486135617660510222),(97,576519580135342127),(98,41875590807107367561342524495606702094),(104,5111763975227174353631106008735786),(107,563013179299569689),(108,124258908258418),(113,1360149213027319825),(118,8590647328),(121,1612345298024603689),(123,132506722099345),(130,846853145309220564801958363154),(131,9298240006267967348906),(132,1504245711217672239),(140,8855446060664706367617),(145,14698111111),(146,119857170497679),(147,8855491120847081283680),(149,896294946767257632),(150,1035951069798907937),(151,62870636581025026764054663),(153,103367400792108542871592982),(160,259997331267128355574866067462),(161,19193397270),(162,19193397262),(163,157232310435854),(164,19193315342),(173,16980582641),(174,843815),(178,15100780689),(184,80273610948643),(189,98967590600871),(190,94018043199622),(192,124804368777350),(193,44131105699797614385815567),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(201,194621209362531),(207,1058460275534569670),(209,11275657350),(211,2914837791066315554841),(212,1135043460975304806),(213,8590196750),(214,1135033564968001638),(216,2596457948433337617075271555735586),(217,9298244509318174343337),(219,127008761233542),(220,15906537681),(228,2170465435547780508135207559380998),(229,9298240006266356580493),(232,1085490669324083278),(233,576527279736946744),(234,10994736874783114616842),(235,2150183023526277184971203076702218),(236,11544125578),(238,247614002861602096447494873094),(239,3383424),(240,126458938450126),(243,1139544312495554741),(244,2434136767347830231678982132613144),(247,1058470170803470504),(248,8855446040870610395151),(250,132506923409581),(252,9335133488363441496154),(258,1080990369439555686),(272,132505379643537),(275,136354475286586),(282,16309199026),(287,12081062034),(290,16241811602),(293,136904298463385),(294,16711852213),(298,127243722429311588778786836),(301,623996741502407749189553766447),(306,12684796050),(314,132505379930285),(331,132505379938449),(340,1117026312345067666),(342,1035945575932190859),(343,113813212414094),(358,138553498542138),(359,1035907082286850064),(365,12027736546106740891654),(366,594280740356400289279742697504),(368,4611951758295341178902),(372,12416606359),(373,465523393786755840861655188370248951742470),(376,8965694149300729634845),(378,8590114830),(379,138555110064257),(380,14942159963120948363279),(383,132506990731433),(388,9298276004824792498305),(389,9335151511563211866289),(392,1117015862554927120),(393,1135043459364692046),(395,1139544311086096562),(396,1139539913509396685),(399,29058318350),(400,1612413468148555814),(401,23221395547),(402,12175256455500821782538),(403,12175328513094859710474),(404,103365435662481),(413,157236001505294),(414,8707921672962785812686),(417,1855545175393804320),(420,1585333595798102089),(425,8966135551550423122054),(428,3800421136337515782161),(430,68727262290027),(431,544997684231667760),(432,1017933926738837618),(433,1504246261309063182),(434,2951834874649145163793),(436,12766281934770598953084),(437,8966158071747181101254),(443,12987084341975443939360),(444,12322934001327489499150),(446,133605831139538),(449,126035128894307208792604731),(450,123155503915032),(454,101716369547399),(455,138554573062273),(462,132503232192683),(467,1067467474789310662),(470,409871551858032654),(471,1040449725651345550),(472,133605764030670),(476,856689267492555756562509217798),(478,1067469673812541582),(482,12618090910408166268950),(484,70376462442583),(486,76171219020334487643259057),(488,1058459725644046478),(489,14363025563),(490,8929210537655118545042),(495,7627107077052457967525339045756980),(496,549957784193497929607120731413282958934050),(503,133605092409491),(504,15100739607),(505,1117015867520983130),(506,1414189110826254383),(507,1540279456911376406),(515,139104932528309),(516,123314123386405015691821122),(517,6308998163284021657614),(520,1117015867252736089),(521,3800254485006878162958),(524,9150670551227517247617),(525,123160000397345),(527,9298240005718076661856),(528,4612231017208245346354),(530,1135043460169998426),(533,190221619183690),(535,6604655040650330390664),(536,72845418363038630533013646),(538,1135043455203942416),(541,576524531696156754),(542,1117015862554853409),(546,16980336852),(551,2535600817311215543840439949131810),(556,138555109154874),(557,563016481592795165),(558,1585337444088807456),(559,116009685147786),(562,1094503917571096746),(563,1711436585662947388),(564,157236672569366),(566,133055336636566),(567,1080987070502019162),(568,12322888959833724805134),(570,14429577351),(573,1585337444088873040),(574,1896072074549051439),(575,5111763975227174353631102317748266),(576,70370891841550),(577,576514084523606048),(582,136905506873557),(583,194621209395299),(586,15705358563),(587,16242229475),(588,16242262243),(594,1080990361922691111),(609,139104932528242),(610,262474119626695491017844785186),(611,136905506873548),(612,103915124400275),(614,1121529914053189863),(621,14430077063),(622,136355549880457),(627,139104060317884),(633,1094502818059575506),(641,14020102025498287628317),(643,4464467876049347411993),(644,1139544312226742453),(645,940940819941246109653683413072),(654,936862535235256395),(656,83569393745953),(657,9298244509318241452204),(660,132506252435616),(676,133605831139541),(677,114852675792885822152736819),(679,1666464917665529957),(683,70375254458400),(685,129207784603818),(695,53199119357155448965939336),(699,70372771192874),(701,9297861641219789971484),(705,120410550165643),(710,118211392749703),(712,1040449725315276938),(717,1085481323206942862),(721,1734183115005916004366),(727,1843357),(732,188030850195478),(733,129207784661199),(737,123155772538913),(741,119856968712215),(743,1121520016703496399),(744,3539072),(748,1135043455740813336),(751,9150593950447943024690),(752,14351864145614343323654),(754,14499438098204019736582),(755,14647012050793696149510),(756,98968060395691),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(761,3449143),(762,14430126103),(763,70375254392864),(764,3547451),(765,1085491219280551951),(766,14315123789751604543522),(768,576514083986341902),(770,927827295346475041),(773,64986551913254707258335368),(774,1080977167783157775),(775,1612398074985766950),(776,13208332681419566997551),(777,23220412498),(778,563016481593032760),(782,3514655),(783,70372502683670),(784,1080917242319331386),(785,9187573052624927801524),(786,3187043),(788,139104933011640),(789,76171292834334579537576138),(791,576527280542253112),(792,136905506963637),(795,576517380306714638),(797,3547439),(800,3440768),(801,596749969572003696644126048312),(803,3408000),(806,3547447),(808,3506304),(810,3473536),(815,133605831098514),(818,70372704010282),(819,1008905284121591904),(826,9298167918433735606401),(827,14942313105852063088706),(829,15052930516600733884422),(830,12322906976431257542670),(832,80273610948709),(833,262466865186225991416331452422),(835,1558308699096408138),(836,1736907),(837,70372771192882),(838,3514703),(840,815239503753166984),(841,1053928084376207393),(842,576519580202524719),(844,1035908187906162790),(847,1094498968963571858),(849,3367548648892260790728930442054176270729756678),(850,3514711),(851,4612194984013112664093),(852,98967590625448),(853,11142315362309506465839),(854,3514715),(855,1612416766616059942),(856,108203325485551235583762479),(857,1292577078822649870),(858,563003285842821152),(860,38689315873753440216014887),(864,128102769434758),(866,1080962878159519856),(868,810742502202245148),(869,1139543212648366268),(870,1053922586415644778),(873,1080943082922696719),(874,4722884455657577693222),(875,127008023134415),(876,1135030261064409104),(879,1751936541212729354),(881,19193372697),(885,70377133736044),(891,576517380373864462),(892,19193847840),(894,123159329751184),(895,68727597850684),(896,968375634912002185),(897,1085496717980852429),(898,28455182449),(899,968387732895285383),(900,1396179110363185174),(901,3449203),(905,563012083009732650),(906,1058470171139219594),(908,114363102060679),(909,238047623168022),(910,563003285842886688),(911,940939006663215165999992504363),(912,70374650470470),(913,4243161012352003276822),(915,129207784521866),(917,126039482614156025110683708),(919,657601420891938867),(920,576487143736950822),(921,1040455773166624934),(922,8590196758),(923,576514084724908064),(924,1612398074918617126),(926,986402131404865678),(927,9335137998015014060238),(928,70376462188603),(929,10552591531646619344928),(931,85772108693537),(933,76171477315286115515269330),(934,1040455773166624902),(950,810742502202212376),(955,10552465430855173922848),(971,136905372786872),(981,576524531696025650),(984,80273610948666),(987,927821796849270862),(988,3800245477806952333326),(991,981864992377716826),(993,1396179110363332646),(994,1771099123350495215633),(995,1728715),(997,16309305557),(999,127008023109782),(1001,71333560125763489681776779),(1003,1085497817761079469),(1005,1135006073687965820),(1006,29922832695026112912244742),(1008,1044962121573064870),(1010,9187564045425672847533),(1012,1594332548849590311),(1014,127008760782983),(1017,1035951066040360999),(1021,1117015867252219962),(1041,66526963753040),(1051,810742502202146832),(1054,157233317150737),(1059,14631002247),(1097,1008885488952279089),(1100,91282533493029285021474830),(1103,3383583),(1106,9150621011627119288416),(1107,94017909022854),(1108,123708950970525),(1109,3449209),(1110,8966176093294126874830),(1111,13872496542763753201752),(1114,1932092074401251350),(1115,199018785882147),(1116,12416606354),(1117,157235464757270),(1118,139104933011682),(1119,3481959),(1120,1085497266461343889),(1121,129207784546474),(1122,123155504037921),(1124,126458267320526),(1125,116562259992721),(1126,116562125742219),(1127,3547423),(1129,1085494517749383337),(1130,72845344589573134576918664),(1131,55617266144289887205113992),(1132,113259361722383),(1133,11142315338119512449038),(1134,7637848342013284106256),(1135,1135043461982617785),(1136,132505379938511),(1137,72846340956976084891861126),(1144,1139543212648317130),(1145,103914385932346),(1146,118211795427475),(1147,132506252337312),(1148,986404880519405710),(1149,3514721),(1150,3481935),(1154,3383643),(1155,576504186167099414),(1156,3416379),(1158,91282754871981364071415822),(1159,1134987379708313724),(1160,1008886590141939808),(1162,2072801),(1166,3481903),(1167,170436717756438),(1168,123709286916303),(1169,6789217058629136621718),(1171,157783274340374),(1173,3449175),(1176,1085496717980573866),(1178,117658147283078),(1179,190222021910602),(1182,3416445),(1183,14315123807345938333762),(1184,1139547611231699122),(1185,1094504467595583658),(1187,3416411),(1188,2842967),(1189,9298172437973059895374),(1194,136355549806721),(1196,936862535235272838),(1200,13208413754460270542886),(1203,98967590600762),(1205,1117019166458519654),(1208,9150670557827942449320),(1211,9298276039463032791218),(1212,129206173802669),(1213,1135039063399211180),(1215,1040445877024596103),(1218,136351858401432),(1219,6494024117452704669832),(1222,133605831123122),(1223,4280162592937591848982),(1226,959354691829022856),(1229,3416435),(1233,13651108582384393183291),(1234,13651153631026661179442),(1235,8486466158039661658246),(1236,1094503917638443174),(1237,9298244509318241558704),(1238,98968060395688),(1239,8966180598543021719758),(1241,133605092925590),(1242,98967926169768),(1246,1058466322848465038),(1247,8671005666816961405067),(1248,1139543212648317117),(1250,119861130453138),(1251,1666395090623021115),(1252,2072795),(1253,252229069071130638),(1255,9150670557278186635437),(1257,132505043869801),(1260,172631043571771),(1261,85768417001505),(1262,3416427),(1263,123154966257689),(1265,8590680146),(1266,13208386729564038815791),(1267,11544125595),(1268,1843419),(1269,1711436585461702716),(1271,1094495120404332698),(1272,224308023312483),(1273,3449191),(1274,1040449725315760270),(1277,968389382498762887),(1280,1135044011537268948),(1283,16711614569),(1284,136905574187238),(1286,247607957310045204831870730246),(1288,6383294111765882896523),(1289,1013428127685329041),(1290,15101173920),(1292,1135039063265132746),(1293,133605361377430),(1295,133605831172309),(1296,1058466322915647686),(1297,16712106153),(1298,9298172442926768193692),(1302,16174915760),(1309,1099011915513651410),(1311,8634058125577939419334),(1312,1135030261869674529),(1314,132506990739625),(1315,13577348635934797389872),(1319,103365435777184),(1321,132506252378321),(1325,62870636630567371377090700),(1326,114363102093451),(1327,101714490368134),(1328,1121528814205984944),(1329,1139539913509298381),(1331,59822521789457141373682874577469112358),(1333,14430126151),(1335,16712081577),(1337,1139544862318485692),(1338,16712097973),(1339,139103456174248),(1344,55616491349509745386070151),(1345,12685041810),(1354,15101198489),(1355,13355929156955920621615),(1358,129758144512172),(1359,123155772473377),(1360,1941716),(1364,14430126215),(1366,62128917250127),(1368,127008022642823),(1369,1896072624640639046),(1370,1139547611231772903),(1371,188022394642514),(1372,1058466322915647630),(1373,138555109933185),(1374,9298280541963685331113),(1378,132507057873108),(1379,13208386729564038815782),(1381,129758143275051),(1382,1062978718568915083),(1383,92369111351433),(1384,6789217058629136621704),(1386,136904768422005),(1388,1035926881885814886),(1389,23220412490),(1396,136355616964813),(1398,9298276039463032750258),(1399,1058466322848104590),(1403,9150666051479267508358),(1405,8966099522201434030248),(1408,1094504467595583665),(1415,14429634643),(1417,55616786528941771397922950),(1421,8671005660219421343883),(1424,2072733),(1425,79171347234849),(1426,124806650757288),(1427,1135041812513841332),(1428,114363102224523),(1433,8597011493599558443158),(1434,1094504467595583690),(1440,9335174027362258354361),(1441,576514083986341910),(1444,1089990971021230278),(1445,1085496716772876433),(1446,1139544311555875029),(1452,16711999657),(1453,1396179110363332630),(1454,4722776353871411855374),(1456,1085496717980950733),(1457,103915124400267),(1460,14429634631),(1461,1085470876638642321),(1463,129206845038795),(1464,13577366650333038387277),(1465,1053941280395296874),(1466,14429085719),(1467,1666466566462398514),(1468,64079857652130375701569672),(1470,1794205),(1471,927840490828922958),(1473,1035941169227751463),(1475,136905372401833),(1476,1139543212715114672),(1478,6973698010165114249352),(1482,113253590360079),(1484,16712007833),(1485,3039519),(1487,1292596872448065586),(1489,1139547611030405333),(1494,170430141235238),(1496,103365905481785),(1498,16980213917),(1499,139104597401773),(1501,127558852591655),(1503,1008919572671488015),(1505,41875225666782005104206695762565955729),(1508,109412398870107956040917039),(1509,190222021910610),(1510,563003285104148497),(1513,13208413754460270772271),(1514,981883686357368922),(1515,1914089222441812010),(1517,1085487920612253835),(1521,16175079569),(1522,11585483105583132950578),(1523,1085496717511073962),(1524,85772108308513),(1525,123708950970513),(1526,1139543212648358057),(1528,1094503917571096749),(1530,79168729899023),(1531,98967925956720),(1538,13872496542763753201720),(1540,101166680875153),(1543,8892398123648451748008),(1544,981888633891168346),(1546,1139543212648317100),(1548,1396182408294162473),(1549,7870342485614900686633916969615394),(1550,76171182131337843545833642),(1551,7563930766829495091339),(1555,6789194545029046280331),(1556,76169115848285464615452828),(1559,9150512881256066572303),(1561,1139544310817661106),(1563,1134992876326101017),(1565,8264992619920727711840),(1572,100949475365906288218857486),(1574,8966131047950527881366),(1575,56825306493165181198278796),(1577,13208337187767570735142),(1578,138555110105273),(1579,1085484072322023622),(1585,1058472920455184591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31406ac4931539 0x64400d819d0352 0x11fc24340c5800a 0x20410182011296) (w 0x6c01b8435018a 0x121a062c5d30a4e 0xe8424340e79296 0x39c040843501d3)) (q (w 0x11fa073c5270036 0x80c10080e702de 0x124c4c68ac481cf 0x96c116801d0052) (w 0x6740d480050296 0x124c3e58ac48253 0x5be29b8486827f 0xe842d780330869))) (q (q (w 0x4a409f8029090e 0x174c14380c501ce 0x6740d485d9000a 0xce48a801b0022) (w 0x121c1d080bd0869 0x5641708458817b 0x16bc1d087a7086a 0x2f4138826d090e)) (q (w 0xcc44780110bb2 0x116205ec01b122a 0x3160b387a701ae 0x245444785d9017a) (w 0x30ba05ec01b0066 0xc42778063006a 0x6a400280bd00f2 0x245400d8011033a)))) (q (q (q (w 0x3140b740358066 0xcc44785d9006a 0xa201ac01b122a 0x6a40028035027e) (w 0x245400d8011033a 0x1e9c13882e0806b 0x223c0a5816704b6 0x35c2d787a6817b)) (q (w 0x6c44785d90036 0x6a406a802908b2 0x6c0028191033a 0xcc01a8011122a) (w 0xce48a82f68023 0x82a008c01b0022 0x71411c80c1017a 0xc545f884f70052))) (q (q (w 0x186c48e88fd06c6 0x1764168814b0152 0xdd414a8459139e 0x15041ca83130102) (w 0x144c01b8435043e 0xbdc00280110612 0x2a201ac01b122a 0x25e43a383150d66)) (q (w 0x87c2a083750bb2 0x20417b80050a26 0xc4c01a82b7086a 0x144c01b8541072a) (w 0x245417b8309043e 0x4600d80050022 0x83c025823903ad 0x9ec13f886f0faa))))) (q (q (q (q (w 0x69c28380a30b46 0x18642f9800509be 0x21ba01ac0eb028e 0xafa025c8710ba6) (w 0x440c6818f0b5e 0x6a424989768153 0x272c1ac8029045a 0xe5413e8313003a)) (q (w 0x54c24382d106ea 0x7617b8be3086a 0xa41738bbb0069 0xc4c456836506c6) (w 0x234c2698375072a 0x51c30d88fd034a 0x10d403e815301d6 0x4417b822517c6))) (q (q (w 0xd6002801b0bb2 0x189437280d714cd 0x17bc44787a708b2 0x83c13f82870bfa) (w 0x344051827902ea 0x59c01a81a9033a 0x69426f8019003a 0x27cc2f9804b0a4e)) (q (w 0x1f407581470c32 0x10d42ec80a902a6 0xbdc008822517c6 0x299a00ec01b000a) (w 0x116431286e50472 0x9fc14385fd0bde 0x9e413d820f02ea 0x137c0ce80a30b46)))) (q (q (q (w 0x12c17b8527000a 0x51c30c89f30be6 0xd60a9807d01d6 0x12d406581a101fd) (w 0xd94173840507fa 0x134c02c83750626 0x7401a81a911a6 0x2f8c21a80eb02a6)) (q (w 0x6c17b85d9044a 0x4648a8011034a 0x3e44d18b9b0291 0x136c1f58b128037) (w 0x6c00c8a15144a 0x354244802900fa 0xc241458a9d0b5e 0xbfc22c8037086a))) (q (q (w 0x440b68529084a 0x7648a80050066 0x12bc00d83fd0031 0xa418a84f10912) (w 0x26bc1f18081075a 0xdd41ca8a530626 0x7410f85410a7e 0x10d40b68529084a)) (q (w 0xcc22c8005006e 0x2c4a00dc9150022 0xa2c08b811d0042 0x30a200ec16d0612) (w 0xfac00e818f051e 0x2a5417283a10a76 0x6c28985110b5e 0x14008816d122a)))))) (q (q (q (q (q (w 0xc7c347401b8066 0xc4c00c847101f2 0x23dc0f083750bf6 0x5b448a8a950352) (w 0x92c00d80330022 0x13da008c01102da 0xb440de89b50d12 0xe3c2c585c50b92)) (q (w 0x16ac1f480050022 0x19d453a84968037 0x14441a681f509e2 0x56c537879705ca) (w 0x1400883e90036 0x125c54e401b8b56 0xb9200ec19114ea 0xce33a8021849a))) (q (q (w 0xd6149801b1731 0x15440e284890ab5 0x8e4484899b053e 0x16240a280290c2e) (w 0xe3c02281f10c52 0x5a40a580050022 0xa4c2d58567006a 0x230c4988032806f)) (q (w 0x12a41058489038a 0x186430d89f3123a 0x6b403e8145033a 0x56c53787970db2) (w 0x5a45cc84b9006e 0x4414980350296 0xe640e84033800a 0x4403e808b0db2)))) (q (q (q (w 0x22fc1908930806b 0x9ec2098649038a 0xa201bc19d000a 0x8b411c804b846a) (w 0x6b425c8035006e 0x29842a0853f05ca 0x8433a821f0a26 0x3ac1668a6f000a)) (q (w 0x44019838502b6 0x277c20584f68043 0x9d4110834b006a 0x128c0ce801d0cea) (w 0xe140ad80eb14de 0x144417180110066 0x280201ac0050042 0x6b401bc4cd09a2))) (q (q (w 0x56c01082e3006a 0x263a010c011000a 0xc42b3827d0912 0xd65ac85a70b5a) (w 0x2e7a02cc2c11681 0x52c27881430912 0x16ac2b3801b069a 0x8e401a851500b2)) (q (w 0x1455a8029008a 0xcc1c280eb071e 0x46200dc0110042 0xb942c4824d176e) (w 0xe3c0028b590036 0x46200dc0110042 0x2edc2d58a23051a 0xd6008838f000a))))) (q (q (q (q (w 0xff400c83b303f1 0x22f401485530752 0x1b8c24482e7014e 0x18744cd84a90956) (w 0x19243258645117e 0xcc1c280eb04f6 0x159c00d8205033a 0x44010838f006a)) (q (w 0x2b6c23740598972 0x7bc05383150892 0x187435682910dc6 0x9ec02c864b0b5a) (w 0x15f401484970472 0x8140ce80350b16 0xe3c02280eb0036 0xcc1c280050042))) (q (q (w 0x2dac462401b8022 0x101400c40218296 0x2a7c3e280e501f2 0x1ec1148311041a) (w 0x1b2c47884af1642 0xb941a684f7038a 0x2fb40268a7307d2 0x6c55d89550a1e)) (q (w 0x2a72019c0050022 0x2554287807b043e 0x14008801b1576 0x2aec4aa80051382) (w 0x2b6a01ac0110036 0x27241f9829d1596 0x1b742fc82a1044e 0x12e425486db0d5a)))) (q (q (q (w 0x142878a77148a 0xd4244819d12aa 0x6c55d803312d6 0x142420c40458022) (w 0xd424b804500f6 0x255455d850f0066 0x5c00280110036 0x461f78028800b)) (q (w 0x152a00dcbeb0761 0x77c34589e30e4a 0x22c0d54033800a 0x144834035800a) (w 0x37c5678116808b 0x28ea026c18f15a2 0x1eda02cc74b0b0e 0x80c04f40818306))) (q (q (w 0x27e00280a10472 0x1dd2051c9430051 0x27c07280eb1246 0x29e5ca828d0116) (w 0x8e45f284071069 0x17e4053808b172a 0x29e002828d0ba2 0x5a404580770ee9)) (q (w 0x1401480a70296 0xf2c01440a791b2 0x2f611e80288153 0xa2060c5810051) (w 0x157c01440c58b0a 0x35e2ae802881a3 0xa2073c5610051 0x151c2c741198926))))))) (q (q (q (q (q (q (w 0x4fe2a384988253 0x16820acc54707ad 0x142ce416f800a 0x60e002859e82ff) (w 0xa20ccc3c30051 0xf3c01441a1878e 0x6a60028532834f 0x14c20d5c0050b81)) (q (w 0x142de41ad800a 0x746002845c837b 0x9120ebc00508f5 0x15fc01441e18a8e) (w 0x7be002848083c7 0x125a0f8c9ef0051 0x142ab41f58a8e 0x80650f802883f3))) (q (q (w 0x1c82102c0050c3d 0x1d2c014420b800a 0x84e2a38b48841f 0x77a10ccb4d0051) (w 0x1431741df800a 0x89e00285d08443 0x191a119c0050c81 0x143284235800a)) (q (w 0x9060028654847b 0xa2121c0050cc9 0x263401442458f96 0x92e0028734848f) (w 0xa212dcb350051 0x14241425f8d3e 0x9c6315802884db 0x10ea13ac0050da9)))) (q (q (q (w 0x25040144277800a 0xa0e576802884ff 0x2d0a14ac0050bed 0x15240144299800a) (w 0xb1600286ea853f 0x1a2a164c65f0051 0x286c01442cb800a 0xb7e0028b5c859b)) (q (w 0xa2170c0050e3d 0x1cac01442ef9602 0x141ef42f7800a 0xc1623280288607) (w 0x1bda184c0050e61 0x1439b430d800a 0xc4e00285768623 0xa218fc0050e81))) (q (q (w 0x140e943219476 0xcae002850283a7 0xa21accc330051 0x25c0144365989a) (w 0xd9e0028636812f 0x278a1bdc37d0051 0x14178437d800a 0x141bb42f18052)) (q (w 0xdfe00283c886ef 0x22621c2cafb0051 0x29d4014438f800a 0xe562a38b268723) (w 0x1da050c0050141 0x26a40144077800a 0x19600280648737 0xbd21b5c36b0051))))) (q (q (q (q (w 0x143d542f5800a 0xc5e18b80288743 0xf521d5c54708d9 0x1407643ad8a8e) (w 0xeee311802881db 0x190a1dfc6310051 0x1406143c3800a 0xf1e00285de8187)) (q (w 0x1ae21e4c0050d29 0xaa401443cb800a 0xf3e26380288553 0xa21eac5470a9d) (w 0xd4c01443d7891a 0xf7e4d9802886a7 0x18021f2c4f30051 0x1405f43ef800a))) (q (q (w 0x1260028048817f 0x6c21d8c3b10051 0x14240144005800a 0x79e0f380288363) (w 0xa206ac0d50051 0x164014401b8036 0x1662a380a68053 0x29e15582e10539)) (q (w 0xa76120848b17ad 0xb8640282751005 0x5221f9cbcb10c5 0x5b41f843f9924e) (w 0x102e25d8ac6880f 0x103640289e51005 0x1e82209c2390409 0x8e4061441582a2)))) (q (q (q (w 0x39c2b382208833 0x23ec1a483b88847 0x8ca1a4c23d0d5a 0x45a1dcc3c51256) (w 0xe0c11a43c587d6 0x109e11680e6884b 0x22a2216c07903dd 0x584454443582ce)) (q (w 0x146c10f8b8882c3 0xc32225c2b90877 0xfcc42a444d80fa 0x74635d81d087e7) (w 0xfac08b8a5f1329 0x114e1c381d688a3 0x11661c680390239 0x1176145828f0015))) (q (q (w 0x3a231c1c30239 0x68a007c91102ae 0x27c17a4465949e 0xee411c87fc88d7) (w 0x544424446d840a 0x854104446f8f32 0x4f436f85fd032e 0xa8c0e6846b08e3)) (q (w 0xc7c050863b054e 0x217c3ff87e7044e 0x5443e08859102a 0x1f0c3f485508547) (w 0x11c4367824f04a6 0x2840e381cd0bd6 0x3d407880c3063e 0x18ec326870b08d6)))))) (q (q (q (q (q (w 0x94e11c82270466 0x1e4c3c887a3002e 0xa8e151878b0f3a 0x97c1b080c90599) (w 0x11ce06382cc84bf 0x902213c567084d 0x5b4294447b91fa 0x2154143861488ff)) (q (w 0x3be07783b910ae 0x15a430a826f0741 0x1e243c383b30772 0x1c2c11944818ef2) (w 0xee01d81128907 0x27ac089c93d0469 0x123627e829c890b 0x315a226c2170899))) (q (q (w 0x232c1b64491919a 0x22d411e436d811e 0x1d744f2875e8927 0xbc2198372892f) (w 0x27140658101004e 0x67c17244338196 0x10cc0cc83fb1196 0xce40dc84f6833f)) (q (w 0x6640498959114e 0x10cc07e819f07f6 0xce4007824a8373 0x39407e81b906e6) (w 0x67c21983fb0196 0x394462824a8373 0x84a0cfc1b9033e 0xfec0cf81b987c6)))) (q (q (q (w 0x160c4de419f8866 0x60427c44999442 0xcd4013849902fa 0xfec065819f137a) (w 0x1cbc2aa419f8866 0x9c36686990916 0xdcc24cc0cb0752 0x117c39982330e16)) (q (w 0xfec0cf80a9027e 0x2b543b244a78866 0x122c20584b904ee 0x27cc226875f092e) (w 0x51a13bc19d0466 0x1d8442f86d302ae 0x67448f82768917 0x7ba13bc2270c9a))) (q (q (w 0x1d7442d815700fa 0x9de2458277092f 0x5c3a6823d0c3a 0x315c253800306da) (w 0xf041fd83a901ca 0x67c21980a9027e 0x39413b8016894f 0x1ccc11e861d0752)) (q (w 0x4fc253833708be 0x9de21980a9033e 0x1c641b8800f0859 0x32c072827711c2) (w 0x129c19b83c107f6 0x12641b842778866 0x9dc46582330e16 0x117c39983c107f6))))) (q (q (q (q (w 0x67c09f84a7066e 0xeba13bc4330152 0xfec0dc43af8b22 0xdb20dcc43304ee) (w 0x394125436d8f8e 0x1d7c0028766885b 0x1d3c3a8875b0e92 0x1266309875688bf)) (q (w 0x85c42e88db0ffd 0x122c24c815700fa 0x89c30e86ad0c76 0x3941b68017047a) (w 0x12440cf82770752 0x10cc1fd81b90332 0x3f44624277885a 0x10cc13b842d001e))) (q (q (w 0x238438c436d8196 0x232c1fd8370885b 0x10cc0dc819906da 0xd9c0e787b086db) (w 0x1e401386cd0d32 0x67c065801706da 0x6e40cc8277075e 0x5ac049419f8866)) (q (w 0x67c01380ff090e 0xe5c049416b8196 0x24e0cf802702d6 0xfec04987c706e5) (w 0xf8c49040938866 0x3fc0b5c16d090e 0x67c06580930006 0x217c10b86aa8127)))) (q (q (q (w 0x21743ac885b0ffe 0x32e11382950c76 0xff20b6c38b0949 0x1e417a419f8126) (w 0x57c154813a8373 0x1d745e6887a842f 0x11f4119427790b6 0x115424482770553)) (q (w 0x1ffa1b3c01706f6 0x67413d82391646 0x8f430e84970286 0xd9c1b6c2330be6) (w 0xdbc1ba88e10732 0x1b5c00b84350372 0x11ac401436785ce 0x201c4b0880a8717))) (q (q (w 0x9ec25c82391732 0x17cc1c5819d0956 0x5c072823313e6 0x3fc04986d705ce) (w 0x39a1c5c0030202 0x42c06f8593085e 0x85a085c13b07d6 0xaec159859301c2)) (q (w 0x18210bca8301ce 0x2acc11941b98372 0x2ca44c3837504ee 0x2e6425c81c30372) (w 0x25e4005815f042e 0x72a0dcc2bb0566 0x16c60e405180a2 0xaec02881b914ba)))))))) (q (q (q (q (q (q (q (w 0x12a0dcc9790586 0xef44bd8191047e 0x15452e805b09ee 0xf3c1aa8acc8397) (w 0x125402881cb0216 0x2c8404986d706f6 0xdec24484950372 0x57c07283670716)) (q (w 0xb9c04986d7086a 0xc08080ff033e 0xdec1c583fc80a3 0x1b5c0288339092a) (w 0x42e00181010126 0x117400584631489 0x4ec15982b7013a 0x14c08582e501c2))) (q (q (w 0x14419c805d065e 0x14600180ff02be 0x5c029c8d905e9 0x27608e803d00bb) (w 0x144085c0e500b9 0xc07f803d033f 0x5660ac80968373 0x4ec03780690455)) (q (w 0x43c0dc8c2716c6 0x1a600180ff02be 0x1a408e8a1108b9 0x1a600180ff02be) (w 0x302404a868900c1 0x57c168806f03d6 0xb940388c1e80c3 0x89c31d8207038a)))) (q (q (q (w 0xca400b809511b2 0xb4410680610016 0x37c086805102be 0xc07f806901c2) (w 0x12940fe80e280c3 0x1a409c806080e3 0x4c422e809c80c3 0x1a60af82b716c6)) (q (w 0xbd204ac32900b9 0x38e46c809d81ca 0x4c608782c7015d 0x4a400b805905e9) (w 0x25c0f0826b07d2 0x302400580df1642 0x1540af819f0262 0x4840348095009e))) (q (q (w 0x40407f805100c2 0xe8a027c0e50006 0x150c2888b8d007a 0xaec2d78a451356) (w 0x57c147822505a2 0x23241f3811c80c3 0x134c0e18a2d05ca 0x57c147822500c2)) (q (w 0xc01f8ad080c3 0x309c114821f0016 0x2bc071406982be 0x87c037813b00aa) (w 0x1a4086810f08ba 0x13c00b806116c6 0x40407f815f00a2 0xd8404b404f8006))))) (q (q (q (q (w 0x9f445c87b10826 0x13c07280fd0302 0xe342b7805280a3 0x5c0288101004e) (w 0xb1c087815f01ca 0x1ccc3dc8ad880a3 0x2c94007807d0202 0x5c41b800702f6)) (q (w 0x3941068229043e 0x9e4326822680c3 0x1ccc56c819d00d3 0x1c0bd8b250202) (w 0x1be145827d01ca 0xdb204ac0fd0311 0x25c2071c2c9096e 0x1fec23640ff8fae))) (q (q (w 0x6405589bd0826 0x434221833e821b 0xdcc47b80e301fe 0x9c2168431055e) (w 0x254080802d005e 0x23dc030801700de 0xa4c14580510126 0x9f402780e502be)) (q (w 0x58c11488d4805f 0xb8c223815880a3 0x1044077848080c3 0x38e0b38a1480df) (w 0x2ba427b801d0739 0x76288834d145a 0x8a400b808105bd 0xcb41a58b7f0a82)))) (q (q (q (w 0x12dc27a82e7062a 0x2c940038be70f7e 0x1aa4005817b001a 0x28b2040c51105fe) (w 0x20600e8081043e 0xb8c109806f0031 0x12bc4f384f480df 0xa2c130813b00de)) (q (w 0x248a077c2b30322 0x7640378009009e 0x3bc54e84f7095e 0x115c2238357069a) (w 0x64406a83510a7a 0x144400e80e30102 0x1bc0ad803680df 0x28b200ec2e3003a))) (q (q (w 0xde24a8457079a 0xb5400b81cf00c9 0x1f3a037c7f705b2 0x271a040c6d70126) (w 0x16e206ac2d705b2 0x204407c842b1292 0xb542dd80811026 0x1bc40c811905ae)) (q (w 0x203c23d810880df 0x1f7c16a82d300de 0x38e2258c1480df 0x1fdc037848301a9) (w 0x1004072829880df 0x3be45f824081ab 0xb6416982a90fbd 0x16ea037c06f102e)))))) (q (q (q (q (q (w 0xdd406a40ff8232 0x42608c824481ab 0x292086c1190591 0x464122825b16de) (w 0x4640c78030814b 0x2a840524031847e 0x2140a240a58212 0x4a619a81f0810b)) (q (w 0xb9c17d820b0031 0x21940b287668263 0x4e661b815502a6 0x145412d832d012d) (w 0x46410c82cd05ca 0x69c1a9820e82b7 0xc20b1c1190012 0x2bda018c23f0162))) (q (q (w 0x4640188283031e 0xb92018cab102c6 0x144401840b187be 0x5f402f825b0162) (w 0x2c44618ab102c6 0xefc1dd40318232 0xc408c80b10666 0x6342f4403182b6)) (q (w 0x3641cd80bd0346 0xc40be81a707ca 0x46405888c31562 0x2b6c1ba851c8063) (w 0xa4062832080bf 0x2f62b380d08053 0x2aa077c0ef0951 0x56e558802d0602)))) (q (q (q (w 0x1e8c0a889e910bd 0x2bbc0958a2082c7 0x59e30682f48257 0x5ee1f48b210b25) (w 0x7220bec0fb0801 0x1bc2f3419f80de 0x603780008373 0x17b20e1c06f0bd5)) (q (w 0x1bc33b41c580de 0x72e037893e8393 0x17920ecc06f0bc1 0x1bc22741e180de) (w 0x7f603786a283d7 0x1b7a107c06f05f1 0x1bc506421380de 0x7a603781e8842f))) (q (q (w 0xf2a10cc06f0811 0x1bc002422b80de 0x1260378048800b 0x94a122c06f08e1) (w 0x109c102406f80de 0x2402742538442 0x5660ac89c4809f 0x98603c808f1219)) (q (w 0x1d82135c3370e79 0xb7400b427788be 0x1e6c19587fe8533 0x2a7a154c41f10ca) (w 0x9ac04782af96fa 0x5b413b42c393d2 0x23c06582610552 0x18ec4f482c304d6))))) (q (q (q (q (w 0x1040ef8725044e 0xcdc0f8801703ea 0xe3c1068a2c8197 0xb9406582270c76) (w 0x7d4020844516fa 0x9ac03c80170102 0x32e1e0833703e2 0x23c1308071059d)) (q (w 0xcdc065843680e3 0x6407c84928197 0x241d6836b05ce 0xcdc21b83a90196) (w 0x1c41838c5682db 0xc113863b071e 0x32c1358079002e 0x5b419b843707c6))) (q (q (w 0x5b6470812a80e3 0xcec1ba889f03a1 0xea403880190256 0x1e416180cb086e) (w 0xa62095c33704d6 0x1c4182812b02da 0x10dc1d683a907c6 0xb0c4f480cb0032)) (q (w 0x24135808f00ae 0x1f41fc4057866e 0x2a7c06a87590fe6 0x3940c8897b17b6) (w 0x12c200822d047e 0xef405484390882 0x13dc55c8b1b03ea 0x5c19b80090082)))) (q (q (q (w 0x15c02a812100b6 0xb3c13a875c8083 0x8f430e883d0ebe 0x2a7c4d382e704be) (w 0xc5ed837300c6 0x15c02a8121066e 0x16e00b8041092a 0x20f43af84190e9d)) (q (w 0x18e00b823d0c3a 0x18c038c25f0559 0x23e020849500ae 0x15c020849500e1) (w 0x12f433d827480e3 0x1ebc206819d038a 0x32e20c88071006 0x306426c85ad1101))) (q (q (w 0x9f415081fd0652 0x8e418f806703fe 0x1e040ce80a10f86 0x21a443988050f42) (w 0x3c407580cb0f92 0x27cc0a2801301f2 0x187431d864d0bf2 0x8f411382330496)) (q (w 0x10c1ad808f00e2 0x10402d80170242 0xab402b401380ae 0x32c11d827a811f) (w 0x200c4028087033a 0x89c326846b05ea 0x91206ac23313e6 0x20143d0821100ce))))))) (q (q (q (q (q (q (w 0x32c1c787c910d2 0x35407880f5027a 0x17e44f9808f07da 0x1c411382330c76) (w 0x10402d801302c6 0x48400b804306b6 0xe5c3ff401380ae 0x1f43c8874f02a2)) (q (w 0x4841b782f5013e 0x27d400c80f9002e 0x15c02a83370026 0xf1445c80e68083) (w 0x170c47c81a107d2 0x24d40908009153e 0x52c001805513ea 0x27a40098057066e))) (q (q (w 0x3b400c40418082 0xcdc00989f50087 0x4e020805700aa 0x1fb2020c4c118a5) (w 0xe3446b4057827e 0x2bc111821d0fb6 0x55c3b3803900ea 0x28540a588651482)) (q (w 0xf7c0a5890f05ca 0x16e00881390f12 0x16c0088475121d 0x1c6037880c80b7) (w 0x2d2a047c7d910e2 0x23c444409f873e 0x21940ab8767013e 0x2852047c14b142a)))) (q (q (q (w 0x23c00b409f8296 0xd4405a408f80b6 0x55c3b380750296 0x2222065ca4110ca) (w 0x15c028887b0d62 0x32c00b8099003e 0x220c0ab87671482 0x2194047823313e6)) (q (w 0x7e02d888f013e 0xd8c0d484e3040d 0x222400b83810116 0x23f400f820d0452) (w 0x77c120863b0df6 0x20d40478883044e 0x27c43281570ece 0x22240388016803f))) (q (q (w 0x1463ec88710452 0x36c26483ab0275 0x2e4048803d121e 0x52c46580510196) (w 0x290403a82e300b6 0x55c3b381550f12 0xe52028c09f10ca 0x10042d5811704d2)) (q (w 0x1e24028801f0526 0x52c04f886502aa 0x384172401f80b6 0x9447a890e80a3) (w 0x1014028811505ca 0x7e00f814b1482 0x1e2400f8a131529 0x16bc432401f8272))))) (q (q (q (q (w 0x1d9c0a781570f52 0x2da44b0401f803e 0x15e0ab876080a3 0x16e08c8c0f05dd) (w 0x7e2024c0490539 0x21410981cb082e 0x1a42038c23d0c3a 0x25a047c0fd0072)) (q (w 0xcf42a0409196fa 0x1f9428981f51182 0x10643c0806f0f06 0x1df410e80170ee2) (w 0xacc01040998ed6 0x27e537876d051a 0x32e111829105a1 0x1e0c00b806f0ee1))) (q (q (w 0x1dac3be8099013e 0x2fa41c88099918a 0x27e23b81550836 0xaec3b884250f11) (w 0x1db406580d58542 0x23143bc814b013e 0x55420d8be90132 0x274380409f88ee)) (q (w 0x232c05a80b900f2 0x87460483d70122 0x52c04c809f00e6 0x2fa423b88c50836) (w 0x2614604409982aa 0x88c06a82d0813b 0xf741be409f8ef2 0xe1c00a81dd115e)))) (q (q (q (w 0xc3402084790702 0x67425d835f0956 0x8cc4f981df0e2e 0x13ec12d8780802b) (w 0xde40d4867d062a 0x2043ba808b0702 0x1bec34680150efe 0x1df41f681df047a)) (q (w 0xb4400b820d0ef2 0x1db415980210f06 0x52c20d8787013e 0x2fa44628099013a) (w 0xbd200ac15508ee 0x61c03c81a70bea 0x232c0df802b016e 0x1061d4837c8057))) (q (q (w 0x27e131825701cd 0x1dfc065c48917a5 0x3dc3f0829f0f06 0x27c3b681c10056) (w 0xc541d489fb08ca 0x27456d8613058e 0x1de400a88c517d2 0x1ab400b84770836)) (q (w 0x52c11989f3047a 0x25c0aa80990f0e 0x5416084770836 0x1e2411c8420802b) (w 0xae15082bb0ee2 0x1df41a480f50825 0x5a06ac7870ed6 0x1bc290412180de)))))) (q (q (q (q (q (w 0x1df40108783002e 0x2fa401584770ed6 0x1dac3be81208043 0x1dd2090c155002a) (w 0x15a406a83c30732 0x10643c0807b0f12 0x4843c18229002e 0x9f45f4802b118a)) (q (w 0x2643c380150042 0x55423b841b0ef2 0x1fc3bd40158a42 0x76425085fc8043) (w 0x8e40e381cd0aa2 0x1ee3ee802b82ea 0xc4c0e381cd042d 0x1fe11385f90536))) (q (q (w 0x212204cc7f304f1 0x1ab41d480a90c26 0x1ffc209823d013e 0x26608c8098813f) (w 0x199c159809f05a1 0x3ac431809d050e 0x302461d409d8042 0x232c52d409f85a2)) (q (w 0x1cc209809107ae 0x27c13e828d0cce 0x3ac0a587ff013a 0x209a048c0150042) (w 0x9e43f987e11176 0x8f4113861d0c9a 0x6d400b802101d6 0x125204ec27d0382)))) (q (q (q (w 0x8b442f82830366 0x21643e083c7000a 0x27e432885d031e 0x1f0455e800510bd) (w 0x356432885d10b2 0x3541e38239013d 0x27416887ff0576 0x24400b80150296)) (q (w 0x193404c8282813b 0x89c143822d0472 0x2660758863078e 0x34427d85670379) (w 0x281c254409f953a 0x122408c885b0fe6 0x8cc39289f3013e 0x8b411c886503be))) (q (q (w 0x1c6c11340d5831a 0x3545ac81218fe6 0x8407580170132 0xaec150818f002a) (w 0x543ff814b05a2 0x1a204cc09d0122 0x104c1cd80698fe6 0x9f40e081b50ffe)) (q (w 0x3ac048809d0132 0x59400b80150042 0x1a603480168123 0x21740f3800510c9) (w 0x1f04034815b0133 0x217c3ff841310b2 0x88c3338229002e 0x1bc1c8409d843a))))) (q (q (q (q (w 0x27406ac28710c6 0x3ac42f88590f82 0x8740b287ff0cce 0x5c04882290446) (w 0x8204ec0150042 0x217c42c87c101aa 0x35600a87ff002e 0x217c42c87c10131)) (q (w 0xfec05540998ffe 0x1a404c80290062 0x68c06a84130722 0x199c07587ff013a) (w 0x8a4111821d02ca 0x5c00a80210122 0x1e5404582f48063 0x534075801717d6))) (q (q (w 0x8401885c30296 0x16bc3a34015802a 0x1e8a00ac015118a 0x1d3a010c7a90176) (w 0x53c3b2876708b6 0x28541d285cf0042 0x52c2d78915090e 0xf8c08584008063)) (q (w 0x121c01888f714a6 0x63c58940318296 0xfac02588b9047e 0xd9449080fb01fa) (w 0xc4025c4870762 0xbd2018c14b002a 0x5c034c46b172a 0x121c5f58a1301ca)))) (q (q (q (w 0x52c018801b8036 0x3f402781868063 0x26610982f48123 0xa3c30580910235) (w 0x2760a58015007a 0x2ae15982b70fb5 0x1cc62780cf0801 0x2ee07d80db001a)) (q (w 0x1d45e181250165 0x5641728b211196 0x1d6200840507c6 0x4dc0ac88cb0171) (w 0x1d407081110802 0x1d6168828b0176 0x5c037804106f5 0x60434081710d8a))) (q (q (w 0xbc3df81890f62 0x2ec03a80fd009e 0x5401882d10516 0xbe5be809d0296) (w 0x22c16480930f6d 0xbdc30b80170292 0x1c59280e50066 0x2f4233403392ce)) (q (w 0x24142fc872513b2 0x259c59286130d6e 0x2ac3338033161e 0x2d8c2648c111506) (w 0xa8415d82b3056e 0x2740188b7d005e 0xce07e8a80805f 0x1d606f80fb022d))))))))) (q (q (q (q (q (q (q (q (w 0x1d40c5804f022d 0xce14580df0066 0x2c944b3806f04bd 0x3400581710d02) (w 0x10406c4075800e 0x2f5403789ad164a 0x34340817100ea 0x259c5fb800b000e)) (q (w 0x2740a580150066 0x360178017043a 0xbe36481510ccd 0x8b411c81a701cd) (w 0x16c415585930596 0x112c15180108067 0x23d407d803310ca 0x52c10e82d10526))) (q (q (w 0x460a887ff002a 0x261c0fd851f05c9 0x10040c4810f00d6 0xdf423740339552) (w 0xcc020c3a90152 0x5422582a306b2 0x52c10e82d11172 0x2a462a80e680d7)) (q (w 0xb2c11c82f11092 0x22e40358a410556 0xa4c0a887ff0022 0xca4017821d05a2) (w 0x540a58031001a 0x13ec4c387d28023 0x11e4285810f012a 0x237c110818307be)))) (q (q (q (w 0x9f40a580e70ace 0x1c9438b86bb0b62 0x17d45ad406b83be 0x5f445c806a80eb) (w 0xb44149827d00ea 0x193400a814b043a 0x8e41d0406b844e 0x184c23740758af6)) (q (w 0xea403a80938152 0x16c411e86ad00d6 0xb4414987a70f36 0xbc0a58791043a) (w 0x3401880150652 0xd64019406b8022 0x10420080fb05d2 0x1ac3d4844b0546))) (q (q (w 0xbc0a5821d05a2 0x3401880150652 0x39413c40118022 0x2a0a019c19d00a2) (w 0x2de408e835901ba 0x14615f803d0083 0x1ffa035c41510b9 0xc7c4ed4075863e)) (q (w 0x3401882a100ea 0x14401740758022 0x52c00a800d00ea 0x14600880310582) (w 0x217c3cd86a700d5 0xf3c452409d9482 0x22fc42484a90662 0x216c3f9870505e2))))) (q (q (q (q (w 0x25e408380a30912 0x7b40fb8a41013a 0x1ffc00b80510572 0xc4006879b10be) (w 0x12b2028c0750022 0x97c054848914d6 0x67445f838308de 0x1e7c00b8705046a)) (q (w 0x28e0a887a30146 0x2904051848500d5 0xc415c81ed03ee 0x5443d189db0542) (w 0xf414780408147 0x28c017c02f057e 0x3400a814b00a2 0x10603a80110062))) (q (q (w 0xa7c1fe84af1191 0x14fc2a082970332 0x1d400881f71182 0x1d401780410452) (w 0x3400a814b0022 0x44c0d540118062 0x66414b854109f6 0x5443d3402f81ce)) (q (w 0x16ac01786ff10c6 0xad413382591482 0x52c11482d10542 0x441458031001a) (w 0xe0c237402f802a 0x8407382350152 0x106520815113b6 0xbdc07380a91091)))) (q (q (q (w 0x1043ff8235063e 0x1060188a410542 0x102028c1510f45 0xad413382590b56) (w 0x340a582d10083 0xbc00a80110516 0x146028885e80eb 0x54008828b0081)) (q (w 0x24a020c00d005e 0x32c3cf40938752 0x24c01480d70147 0x1435689f3082a) (w 0x843d3823d0466 0x5c01780510b56 0x5443ce878b13b6 0x290400a80110516))) (q (q (w 0x362054c00d0062 0x105404980290146 0x8cc00286ad13e6 0x14401087a7047a) (w 0x5443ce878b13b6 0x1bc06040219482 0x144054825d0042 0x276c00b8031005e)) (q (w 0x340a8879d0f16 0x318c3ca40218022 0x291c1ba83810f3e 0x1e9c0ef86fb0352) (w 0x6c40f385ab09f6 0x10401082a3018a 0x54008828b02a2 0x340178051041a)))))) (q (q (q (q (q (w 0x2292010c0750062 0x1bec0d684b90736 0x13ec04781df08ca 0x3140d881e70b56) (w 0xa2c0a582b50546 0x11cc0c54029802a 0x4c19a81290e0e 0x8244248079177e)) (q (w 0x89c11582f10c76 0x2904155831f013a 0x21643cd87ff0052 0x14410680110042) (w 0x5c018800d005e 0x2642fe400d80ea 0x8240e681c7032e 0x46113863b040e))) (q (q (w 0x3454f828b0099 0x4e0a580150062 0x3f41c6803b000d 0x3ec027800e8043) (w 0xc40068a9f002a 0xbe14781168053 0x1fc03e80f505e9 0xaba01dc7ff0eb2)) (q (w 0xfa020c031001a 0x3400a814b005e 0xa40a581150052 0x211c09d402f802a) (w 0x8415b804103e6 0x3454f814b0026 0x13600a802f0062 0x1c5c5588c0510b5)))) (q (q (q (w 0x217c04b856903be 0x23e07e858c80eb 0x2ac460281570eb9 0x1d402b81df0e2e) (w 0x23c04b856904fa 0xc590801f0082 0xb44149843d01fa 0xbc01082b7009a)) (q (w 0x540a58a9f0026 0xf0a03ac031001a 0x25c2b480750dfa 0x9f4149843d011e) (w 0x2c8400f804d05a2 0xc07e8021056e 0x540a58041005e 0x4c018800d153e))) (q (q (w 0xf0c47086fc8007 0x2a7c00a800301c2 0x199a00fc031001a 0x89410f883702ae) (w 0x1c005800e8043 0x4c010801e800f 0xda005c031001a 0x38414182e5003a)) (q (w 0xc06d814b047e 0xc40068a9f002a 0x15a42d885950026 0x994168400b8016) (w 0xc06d800b04fa 0x2a7c00980210296 0x2e00a8031001a 0x112c168828f000d))))) (q (q (q (q (w 0x8454f814b0576 0x21940ab8766801f 0xb4415b8006803b 0x2c21e8293170e) (w 0x52c010800f003a 0x5400180db0026 0x2e018800d153e 0x2e6414980911665)) (q (w 0x101401286c0801f 0x13c04a401f8236 0x2e640078007003e 0x36c009814b0526) (w 0x3454f80150006 0x3f401440078062 0x55c24c400f802a 0x7e11e86ad0027))) (q (q (w 0x7c42c803b002d 0x6ec16882a116fa 0x10041d4803f034a 0x540a5800f0236) (w 0x7e018800d153e 0x46c00f80250809 0x7e00780150296 0x8bc2ba82a504a9)) (q (w 0x1ffc00882330502 0x1d6403e87c110b2 0x1840ab88dc8023 0x8cc32689f30066) (w 0x2a7c1f682e5044e 0x10042028057087a 0x9f4007800701c2 0x36c00f80170016)))) (q (q (q (w 0x3454f80150006 0x224c008400f8062 0x1c21e80d3002e 0x34005800f10be) (w 0x72001c0030062 0x3454f80031642 0x232c1b740038062 0x6140f281aa800f)) (q (w 0x2dc40f581c9035a 0xe24411400b8ae6 0xa14140817f0016 0x74c49e86fb0e2e) (w 0x2e207823503be 0x402006c0db0239 0x2bc006811b004e 0xa3c111803d0006))) (q (q (w 0x52c15b82b316e6 0x3409a811c801b 0xadc5b9828f007a 0x2b42006c14b0566) (w 0x2dcc14582d1015a 0x34194814b00e6 0x11640808116801f 0x30245b980df1812)) (q (w 0x3419480030296 0x4bc02a86cc8023 0x2d6c0734015816a 0x9f440288b901f2) (w 0x1934455816f0ace 0xdd40eb86c70d7e 0x52c62783d3002a 0x2204207827d001e))))))) (q (q (q (q (q (q (w 0x87400180190526 0xca4008828b16e6 0x2ab443e4015801a 0x2e44658297105a) (w 0x87400a80e10222 0xa2c4408b73081e 0x640a580110526 0x3c00683290006)) (q (w 0x1c8c0bd80e68023 0xf4c13e82930516 0x213c07c8117189e 0x201408f80cd018e) (w 0x3c00880db189e 0xc00c814b001a 0x340aa8780801b 0x340ab875e801b))) (q (q (w 0xa4c3cb400d882a 0x5c04583ee801f 0x20b443e8381001a 0x4614980810f2e) (w 0x1ab40f483db0c25 0x8f4162830f068e 0x34434871d0d6a 0x125412f884f0206)) (q (w 0xfb426188830022 0xa4c2d585670b2a 0x92c5ba837c8023 0x10040728142802b) (w 0x201411c83a10752 0x159c008823d0c3a 0x4600682930b56 0x2aa407d804f0d99)))) (q (q (q (w 0x8a43a1401d8802 0xaec168830b002e 0x26941d088830ace 0x233c0af801d0752) (w 0x8e411a899b044e 0x30640ea401f900a 0x84c0e185fd0c5a 0xc7c0338047054e)) (q (w 0x51407a80f10142 0x1312010c23908d2 0x21f400b8c190066 0x15b40ed82bd0876) (w 0xe842aa8b731106 0x9f4147828b134a 0x1e8400e801f0752 0x1f2440282390042))) (q (q (w 0x1934467800d10d2 0x4444082270bf2 0x8cc4f982351336 0x7e00681f8803b) (w 0x97c1bd8323109d 0x125411e86ad003a 0x92c1bb8070803b 0x20441681df0d76)) (q (w 0x21a43e4801f083a 0x740088881001a 0x3e4006824a8023 0x1da008c011107e) (w 0x21740088781001a 0x7607c87088023 0x1b4200fc38904d9 0x62010c48f038a))))) (q (q (q (q (w 0xb9c08240278102 0xe4c03687148053 0xc608c8200805f 0x62019c0f5028d) (w 0xde07280f9059a 0x1d7401dc3d10161 0x17c411403d81ca 0x10631087f8807f)) (q (w 0xa52019c0890065 0x8641fb40478082 0x25c00c82ed01f2 0xddc0428033038a) (w 0x1aec30e86a5017e 0x20140ef823d063a 0x20043d788030ff2 0x1f2438987d88067))) (q (q (w 0x1182026c17502f2 0x100450a85af07c6 0x18740a180e5080e 0x1be400c404f847a) (w 0x20b4053879480ab 0x17e04b804280af 0x16ac14980150b95 0x10041d485530ace)) (q (w 0x8e407282330e16 0x19e01a801680c3 0x3e400c8015104a 0x83c1f0406d8496) (w 0x2840a28419038e 0x3064385823d0c3a 0x5c11c82330be6 0x20a441984a301e2)))) (q (q (q (w 0x92c03387b50ff2 0x1c6125806d006e 0xa4c2d58b770801 0x3e407580190eea) (w 0x1d63fc823901ca 0x8cc38580670496 0x49c54b407180e2 0x92a03bc7ff10ca)) (q (w 0x1b40388037806e 0x1b407c802680db 0x78c2d540278496 0x1940e289f080db) (w 0x8d44ee81cf116e 0xc45b082e480cb 0x242402b40718232 0x12da02bc93d128e))) (q (q (w 0x1ff2040c01d032a 0xac050408586fe 0x66c0cb83b704a2 0x1c2c00e85550aa2) (w 0x8e411982050be6 0x17cc040402b81f2 0x9c00180190466 0x1be03788508103)) (q (w 0x5cc04084891346 0x1c2c1ea85f3003a 0x9c00180190466 0x22620c80108103) (w 0x2242dd84890055 0x5c01380030032 0xb4011811a8057 0x276a011c4b7036e)))))) (q (q (q (q (q (w 0xac016c7ff16fa 0x1ba015c9e9004e 0xb9c0b984930766 0x5c07c8081003a) (w 0x8cc38583d50be6 0x9c00180190056 0x9c0018019010a 0x5843c8401d8056)) (q (w 0x1d3c0a9814f0ee2 0x6407c80688057 0x5c00e80270006 0x3e42358016803b) (w 0x9c034c0030032 0x206013802d00df 0x1ff2007c00f0ff5 0x6407c80810772))) (q (q (w 0x1bc3ff8521001e 0x2060138003003a 0x1e42047c14b11ed 0x11fc3b8814d087e) (w 0x1bc00e8081010a 0x7601380030032 0x2902006c00d10b9 0x91c18b84891792)) (q (w 0x30c03c822d11f2 0x2df4028806b05ea 0x8d44ee801701f2 0xc00c801d01fe) (w 0x112413b4051804e 0x14454f82f500fa 0x6407c801701fe 0x14600e80270006)))) (q (q (q (w 0x4c424f83450431 0x64c1b98077152e 0x71403286cf062a 0x30c0bb8237041e) (w 0x1e411a89dd0946 0x3e417a8083010e 0x2a5c27d84e680d7 0x1b3c18a819306de)) (q (w 0x21c041820f00ca 0x5dc11b82a100f2 0xfd418982f500d6 0x3e4251800d039e) (w 0x89c2fc801d002e 0xc00c823513ba 0xbc172406b804e 0x7403581190212))) (q (q (w 0x1a0c1a08270805f 0x4c49b83b5062a 0x4e26f80030032 0x1d640098a631769) (w 0x20c03e87570e92 0x8f435682f5010e 0xd6c001801901f2 0x4640138a9f002e)) (q (w 0x144017806b003a 0x20a400288348027 0x3e40b388bb009a 0x8f430e800d005f) (w 0x2dfa026c0030032 0x198419482b103b6 0x5440aa81d90eea 0x1ed4150822f046e))))) (q (q (q (q (w 0x30c5df80870106 0x17417a88bb0792 0x3e402685b103ce 0x3400b8013003a) (w 0xc00c823d0c3a 0x1874017404d804e 0xbe0018019047a 0x14650c833105c9)) (q (w 0x2efc0a88b7d0f29 0x142035c2f51176 0xc6417240518232 0x134018811900a2) (w 0x240864031803a 0xdf418a83a90e4e 0x8f43568119126e 0xbd445d8bbf104a))) (q (q (w 0x3e411e861d0013 0x4c01380030032 0xc400e804d002e 0x1a6c01483728027) (w 0x8dc0328001062a 0x1e4043808302ee 0x1a9407c82f50186 0x8643ac4029847a)) (q (w 0xdcc1cc81310eb6 0x71418a831b06de 0x1f40bb823700ca 0xa403c80870106) (w 0x3e425182f50186 0x4c00e80030032 0xa6013800d002e 0x187400b80f900d5)))) (q (q (q (w 0x9c0018019047a 0xea421140318052 0xa4c10c8833156e 0xb443ba831b04fa) (w 0x5541148065038a 0x8b411b8829104a 0x21c04182a102ee 0x30c45d8bbf11b2)) (q (w 0xa401882f50792 0x3411e861d0d4a 0x6407c814b0946 0x4c00e80270006) (w 0xa84165400d802e 0xe6c269805b05a2 0x81413d827d032a 0x1c0c1728247045a))) (q (q (w 0x8cc2f980f90296 0x34009801d0232 0x2401380030032 0x34038823d0c3a) (w 0xc00c80f9002e 0x26009801d004e 0x94a006c027005a 0x2c55b85990752)) (q (w 0x200407c880b0ff6 0x8f435287ff0f5e 0x6b2005c0030032 0x16a416884b9041a) (w 0x159c150800b0526 0x52c27e82c50356 0x243ff8521003a 0x9c0ef87250df6)))))))) (q (q (q (q (q (w 0x137409884b48017 0x232c4bf80b908ca 0x202c3fd88230082 0x302410e80730526) (w 0x79c1948455070a 0x34005880d11e6 0xc00c814b100e 0x14840ab874f003a)) (q (w 0x2440287ff13b6 0xe9c51f400b804e 0x1fe2006c3991182 0xb9c00680139176) (w 0x2df411e820b0c3a 0x3e4005800f0452 0x14844ed80030032 0x9c3ff81570e9e))) (q (q (w 0x812005c0170012 0x324116811704fa 0x46408680d901b6 0x1fec1498022801b) (w 0xea42498ab705ce 0x52c11e86a5001a 0x464001801901f2 0x9c3ff89db0a42)) (q (w 0x2600e800b0012 0xbd403e8beb04ed 0xc00c80f90296 0x240138915002e) (w 0xbc45d882c8017 0x6411e861d01f2 0x2454004400d8006 0x8e45d8604801f)))) (q (q (q (w 0x5c005800f0019 0x27a4052400b804e 0x2e004801d0016 0xda445d80571049) (w 0x8d407c85af122a 0x5c11e86ad0c3a 0x2c04789e90032 0x3e01380030012)) (q (w 0x2c00780710149 0x2fac015400b803a 0x2c00ec14b001f 0x5c0098009004e) (w 0x8f430e800b01f2 0x2601380030032 0x16433800510f5 0x2e10a8211042d))) (q (q (w 0x5c044825f00a9 0x2424a823d0c3a 0x9e00288748027 0x6741068bb104f1) (w 0xa8401380298d56 0x17cc06183c902ee 0x52c113863b0466 0x41416d8324804f)) (q (w 0x1a6c33f867900ca 0x40dc81e10052 0x20c0bb82370542 0xbd406183c9010e) (w 0x4c0a580f91176 0x187435285f30c76 0x6411e8233044e 0x2424a842904be))))) (q (q (q (q (w 0x600b80890022 0x2c24e849b0951 0x5dc11989f3000a 0x2142002c1cf0612) (w 0x9cc0418005002a 0x30c0a2801901ea 0x8f430e86f90496 0x12740d78216800b)) (q (w 0xea40f283f30606 0x9fc06c83090e22 0x9cc1378083041e 0x3d40bb822d045e) (w 0x30c1e4814501e2 0x1ab400285b10496 0x77c11e87170c3a 0x440e78009092a))) (q (q (w 0x600080170112 0x54454b84ff0561 0x198c42d88750326 0x16c410780290d9e) (w 0xa842f9863b13ba 0xbd40bb822f046e 0x8cc1138235004e 0x6407c80c30792)) (q (w 0x224000814b0006 0x60088009002e 0x9ea002c0151099 0x20ca009c0451706) (w 0x87460c8b7f00b2 0x9f412782d10bfa 0x84c3e181690652 0x1d4c04182a1038e)))) (q (q (q (w 0x1ed44148b830eea 0x20f40a2831f0142 0x16ec00980eb006a 0x8f430e80170002) (w 0x240fa82330be6 0x13642d640138472 0x242ca8289034a 0x20ca016c27d01d6)) (q (w 0x24da017c8291836 0x221c42a8343064e 0xc460c807a8063 0x193c33f824f005a) (w 0x80c0ec81b90f86 0x3d40418175038e 0x51418f80a101e2 0x8e400980350496))) (q (w 0x77c00b800109be 0x17cc11e86ad0c3a 0x2092009c2330e16 0x5e40104031802a) (w 0x43 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131957100642363),(1,1761313),(2,1035947775491883040),(3,954876934013198478),(4,231),(5,279804674200931819076481794054),(6,76171182126832585053429793),(7,1013423726349729825),(8,15705309290),(9,8855446024925544407072),(10,14429151264),(11,46),(12,1753174),(13,123709487841425),(14,123708950134817),(15,508960090112991264),(16,4206335084793312657414),(17,86445796863649462234652694),(19,623994323834992727804910772246),(20,6288294749741163163042634174685206),(21,1013423725275988001),(22,11511889830247196426263),(23,64473845956626073896851125994216849442),(24,981902930091819040),(25,4746653365566619895149458696388640),(26,5301985312),(27,14697775136),(29,71032324934638755090907250),(30,4766935774263614220460717638869008),(31,856717076402198438153017843799),(33,1753120),(35,1080977166776614944),(36,20605366676720917908702815054700265506),(37,8302003195060381941874),(39,1135030815786983456),(41,113259361722390),(46,13825605654),(47,119860592787488),(48,75263676019763949252902935),(49,128652525068320),(50,2312459644815036283742985773989894),(51,647200),(52,7718002721),(54,136903493353586),(58,13651712124109699268631),(63,3689619063158300016646),(70,1396163717200396307),(79,940905462587521425004127207484),(80,7718002730),(97,58827831918639),(104,134155586650226),(113,139104396075234),(116,132506251952273),(118,712736),(119,57181517660198),(121,1612345298024603689),(123,132506722099345),(144,8486511133002838695958),(145,14698111111),(150,1035951069798907937),(153,103367400792108542871592982),(160,259997331267128355574866067462),(162,19193397262),(174,843815),(176,123708950945945),(178,15100780689),(179,1080977167783157782),(181,123709219791001),(194,14905419600110310195234),(207,264949393471234821048244518918),(222,1711436585663037500),(229,1747451636638908488),(239,413),(243,1139542662825025650),(247,2147663886),(250,15436898419),(254,411077715827796721407849408258558233034758),(261,5906292806),(263,1823983689890152463),(265,213857293492234),(267,30225322435874200030887942),(275,432),(281,420),(286,428),(289,3959832618),(293,262166),(294,16711852213),(303,124259512541298),(321,9298276030114096889970),(358,120410952876146),(359,1035907082286850064),(368,8634112117636982063142),(373,465523393786755840861655188370248951742470),(378,180238),(388,26391433527334),(392,53332421484576),(393,4027015210),(399,7718010939),(404,103365435662481),(430,68727262290027),(431,544997684231667760),(455,11142887389280432676878),(458,1135041810433212531),(484,58827899101231),(488,1058459725644046478),(495,118211795402866),(504,15100739607),(515,15100813335),(517,108203325485551235583762470),(518,108207494967626950399967279),(524,63229099728943),(538,15101190301),(550,62129319567377),(552,7859033635463355302022),(553,1585329197751664717),(582,4612203994514123972650),(586,15705358563),(656,83569393745953),(657,9298244509318241452204),(710,118211392749703),(717,1085481323206942862),(727,1843357),(733,129207784661199),(743,1121520016703496399),(761,3449143),(766,14315123789751604543522),(775,1612398074985766950),(776,13208332681419566997551),(782,3514655),(797,3547439),(806,3547447),(833,262466865186225991416331452422),(835,1558308699096408138),(836,1736907),(838,3514703),(841,1053928084376207393),(850,3514711),(854,3514715),(855,1612416766616059942),(873,1080943082922696719),(892,19193847840),(901,3449203),(915,129207784521866),(924,1612398074918617126),(927,9335137998015014060238),(955,10552465430855173922848),(993,1396179110363332646),(1017,1035951066040360999),(1021,1117015867252219962),(1054,157233317150737),(1117,157235464757270),(1132,113259361722383),(1136,132505379938511),(1137,72846340956976084891861126),(1145,103914385932346),(1147,132506252337312),(1162,2072801),(1179,190222021910602),(1203,98967590600762),(1226,959354691829022856),(1235,8486466158039661658246),(1246,1058466322848465038),(1247,8671005666816961405067),(1257,132505043869801),(1261,85768417001505),(1268,1843419),(1273,3449191),(1284,136905574187238),(1298,9298172442926768193692),(1335,16712081577),(1358,129758144512172),(1374,9298280541963685331113),(1399,1058466322848104590),(1460,14429634631),(1473,1035941169227751463),(1482,113253590360079),(1484,16712007833),(1489,1139547611030405333),(1494,170430141235238),(1503,1008919572671488015),(1525,123708950970513),(1530,79168729899023),(1540,101166680875153),(1548,1396182408294162473),(1572,100949475365906288218857486),(1579,1085484072322023622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209574 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ce2018c0350061 0xf4020c405033a 0x20c00c80210062 0x39407880f500f2) (w 0x20f412581450df2 0x426f8013006e 0x27cc11e861d002e 0x218a009c0090466)) (q (w 0x194c01685fd1832 0x83c12781c70426 0x51418f80a10106 0x8e43e1812101e2) (w 0x8cc2f9823d0c3a 0x4c3f987c110b2 0x62016c009002e 0x209c07280790076))) (q (q (w 0xd412581450df2 0x217c2268759005a 0x8f430e801310b6 0x4e00480170002) (w 0x10045d183951411 0x107400f402d849a 0x2bbc09189a6803f 0x12ec1444031866a)) (q (w 0x8432984a901e6 0x9e4046822f041e 0x20ac3da8b8304f6 0x8cc4f985f302ce) (w 0x21c11e861d1176 0xde07c82f50106 0x5c17a80790062 0x426f815500d2)))) (q (q (q (w 0xc00c80f90012 0x1ce44de403b8026 0x21c0418bbf0042 0x1fcc11b82f500f2) (w 0x27cc03480170242 0x137c01d885b0466 0x6407c80090002 0x4a01dc0130006)) (q (w 0x1b4172403d80d2 0xb9c01f40458526 0x11443c840f0416 0x4b4426875d07a2) (w 0x1e411e86ad02ae 0xc00c80f905ea 0x1360f281fc807f 0x3cc24e807f042e))) (q (q (w 0x5dc117802101de 0x67413d8279011a 0xdc0438083007e 0x18ec01e82f5002e) (w 0x8cc11385f313e6 0x3e4004800109be 0x55401d80030032 0x3cc10b403b8026)) (q (w 0x9e41848021038e 0x21c041800b046e 0x27cc00b81210fe6 0x8cc01e82f50be6) (w 0xec42c885b10be 0x3e4004800109be 0x600980030032 0xf7c17386af11c5))))) (q (q (q (q (w 0xc24202858d041a 0x1d743a980e50032 0x20f412586f904e6 0x18740e780c3006a) (w 0x2411989f3047a 0x12aa009c0170832 0x6bc00a884d16d2 0x97c31e81e50436)) (q (w 0x6404182130612 0x5140bb827301ca 0x30c1e4824b0df2 0x27cc20c80130136) (w 0x149c11e82330c3a 0x5c0e78009092a 0x1d2009c0010022 0x8cc030870b0b76))) (q (q (w 0x7d407c8019006a 0x560048013002e 0xb9c25581410959 0xbc2dd8405000a) (w 0x84c10187c3049e 0x5d40e681c7028a 0xc7c30e85f313e6 0x7d411e82330142)) (q (w 0x39400b80350472 0x3e400c80f501e2 0x92c0048013002a 0x27cc0208004802b) (w 0x6407282cd0466 0x514041802101f2 0x5c004823d0c3a 0x1626f80f101ea)))) (q (q (q (w 0x4e00980150496 0xc542cd401580d2 0xa4032875d1056 0xa8403c80870106) (w 0xf2417a88bb046e 0x18742f9863b0186 0x5c11e8233044e 0x240a580010022)) (q (w 0x55c001801901f2 0x1fa017c0150026 0x9f407982d10542 0x8a404682790042) (w 0x236441588291706 0xee11989f30be6 0xdc405b8039060d 0x4b43ae82290732))) (q (q (w 0x1fa01cc0030296 0x83c24e8185009a 0x5dc11780f301de 0x23413d82790042) (w 0x20c01d8039033a 0x18ec03c808b010e 0x89c17a85f313e6 0x6407c814b0466)) (q (w 0x137c00b80398006 0x240ab8015005e 0xc4a00ac0130002 0x18ec0e780290542) (w 0x8cc11380170be6 0x6407c814b0022 0xe2008c85b0006 0x48417a823900fa)))))) (q (q (q (q (q (w 0x5400884df002e 0x4c001801901f2 0x122000c0010012 0x8c40cf4011891a) (w 0x7bc13d80870476 0x1dc2009c2330be6 0x4400980eb1732 0x102c25c84bf1016)) (q (w 0x1ebc400840d05c2 0x67411989f3100a 0x1a009c0091006 0x11c0a280790d12) (w 0x39407c801907be 0x1d3c11e861d0ffe 0x4c0048803089a 0x92c0008807002e))) (q (q (w 0x79c1948966800f 0xd72009c80d11e6 0x302400980d10ace 0x2eb413d827d045a) (w 0x8cc2f98805092a 0x6407c88070012 0x1d3c29089db0006 0x43ff800702ae)) (q (w 0x4004880302ba 0x44179819e8027 0xb8425f823b0462 0x20040ce840d04f6) (w 0x17cc40288030f5e 0x4c00b823313e6 0x1c001801901f2 0x1e0048001100e)))) (q (q (q (w 0xd3c25582e718ad 0x150c2a082e50972 0xcc3fe401191c2 0x125407c801904be) (w 0x8a45fa838e8027 0x24113863b041a 0x641ef8010802b 0x1ffc07280f90026)) (q (w 0x200c0ce823313e6 0x400380150012 0x18a008c0170496 0x27cc20684b901ee) (w 0x1fe2009c0090466 0x440038013006a 0xa0a008c0170002 0x148c55e84b9081a))) (q (q (w 0xb4415982bb12ce 0x9e4116827d1812 0x5c114819d04f6 0x55c4ed80f90e9e) (w 0x440a580030032 0x8cc2f989f3000e 0x1ffc0048803092a 0x92c00280078002)) (q (w 0x1ff422982ea800b 0xf4402280310ff6 0x1e40418087172a 0x200c3d7880105ea) (w 0x6407c8521000e 0x140ab874f0006 0x77c35d88070ffe 0x24000823d0d4a))))) (q (q (q (q (w 0x274c3fc4011802e 0x27c24486110952 0x302416882a111e6 0x9ec13c822d04fa) (w 0x8cc39285f313e6 0x8a400b819d03be 0x276c07c874f0022 0x52c001801902ae)) (q (w 0x1ffc0048803000a 0x72a002c0070002 0xb4188880b003e 0x16ec17287fd07b2) (w 0x20c5ca83d10426 0x11343a7814500f2 0x1ffc40187af1002 0x201c00281f5000e))) (q (q (w 0x394004823d0c3a 0x5c00080f90032 0x2e5400b40118496 0x1ff418a86868027) (w 0x1c4df85bb0e4e 0x8f4356800503ea 0x4400180190012 0x4c62440158002)) (q (w 0xc00c80150ff2 0x201c11e868d0022 0x43ff80091006 0x24dc04186828023) (w 0x16ec3fe81450622 0x1ffc3d7835b002e 0x140fa800709be 0x2411e86ad0c3a)))) (q (q (q (w 0x4e00080f101ea 0x4c00ac0670ff1 0x183c1b840138002 0x1d3c07b83990972) (w 0x5c0ce8b9500fa 0x27cc00981ef00f2 0x400488030466 0x29bc40540138022)) (q (w 0x13ec0de89670ad2 0xb4454e82a10566 0x17cc13c827d1812 0x20340ef82330e4a) (w 0x5c0718229033a 0x55c4ed80f90e9e 0x4c0a580030032 0x1c00281f50022))) (q (q (w 0x43ff80091006 0x100c17e84508003 0x6c4f48a2502d6 0x101c00c891502c2) (w 0x407280f907e2 0x1e00a80058496 0x1d843b2835f0eb9 0x5140ff83750b9e)) (q (w 0x642438beb107a 0x8e407c84070486 0x187400b80070002 0x1e1258009047a) (w 0x12a008c9e90001 0xfc4203801917d6 0x92c003800101f2 0xd400d8776800f))))))) (q (q (q (q (w 0x3e42038019002e 0x1c11e861d0002 0x13c00040078496 0x4400481f50e7e) (w 0x4e0218007000a 0x4c002801100bd 0x4c00e80690027 0x4cc3fc40158002)) (q (w 0x4403488030ffa 0x2400a823d0d4a 0x4c001801901f2 0x52c0078000802b) (w 0x52c5f5400f8026 0x3cc0fe807e8037 0x9ec01082490016 0x1d24167808d04f2))) (q (q (w 0x1f4369875d0eb6 0x6c17a8083010e 0x18ec32689f3002e 0x3e426f82270466) (w 0x5400780030032 0x23dc00480010026 0x2e009814b0002 0x40c17a80371729)) (q (w 0x6407c84df0046 0x2c11e861d002a 0x3e00480130006 0x4007816500a5) (w 0xc005801901f2 0x172007c0170026 0x2c007801581d2 0x6407c814b0002)))) (q (q (q (w 0x2005c0130006 0x6c000400f886a 0x245401380168027 0x3e400986930056) (w 0x3c00280030032 0x1600580090002 0x92a004c5af0001 0x2e52007c001080e)) (q (w 0x3e417a8017001a 0x245400580030032 0x160008007000a 0x1e00280e90001) (w 0x2654228802507fd 0x6448a8a2507c6 0x92c07680e507e2 0x1c00080110012))) (q (w 0x6407c8014800f 0x447b80070006 0x52c0074001800a 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  intro h13 h15 h27 h55 h59 h61 h95 h96 h97 h100 h108 h110 h114
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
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
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2209574 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4057 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1135,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3366⟩,⟨⟨Z310,Z4160,Z310,Z310⟩,(R u27 Z1398 27),(R Z2459 u46 46),Z3668⟩,⟨(R (R Z564 u79 79) u91 91),Z1792,Z2761,Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),Z2019,Z2995,Z3935⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4101,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1224,Z2242,Z3488⟩,⟨Z374,Z1500,(R u34 (R u18 Z2561 18) 34),Z3718⟩,⟨Z653,Z1868,(R Z2802 u114 114),Z3866⟩,⟨Z953,Z2057,(R Z3094 u59 59),Z3956⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4120,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R (R Z1283 u91 91) u93 93),(R u110 Z2361 110),Z3551⟩,⟨(R u1 Z426 1),(R u96 (R u95 Z1633 95) 96),Z2655,Z3761⟩,⟨(R u15 (R Z746 u13 13) 15),Z1905,(R (R Z2909 u119 119) u128 128),Z3890⟩,⟨(R u82 Z1011 82),Z2091,(R (R Z3201 u46 46) u61 61),Z3999⟩⟩,⟨⟨⟨Z244,Z4138,Z244,Z244⟩,(R u82 Z1328 82),(R u110 Z2380 110),Z3598⟩,⟨Z498,(R u34 (R Z1729 u2 2) 34),Z2706,Z3794⟩,⟨Z816,(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125),Z3914⟩,⟨(R u18 Z1082 18),(R u34 Z2132 34),Z3317,(R Z4022 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4062 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),Z2224,Z3395⟩,⟨⟨(R u15 Z318 15),Z4164,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1420 u32 32),Z2488,Z3683⟩,⟨Z590,(R u34 Z1800 34),Z2776,Z3835⟩,⟨(R u82 Z902 82),Z2028,Z3003,Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4106,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1228 96),Z2276,Z3496⟩,⟨Z387,Z1509,(R (R Z2616 u55 55) u59 59),Z3726⟩,⟨(R (R Z693 u13 13) u46 46),Z1877,Z2871,Z3875⟩,⟨(R u18 Z972 18),Z2064,(R (R Z3119 u123 123) u128 128),Z3960⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4124,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1290 18),(R u110 Z2365 110),Z3577⟩,⟨(R u65 Z446 65),(R u96 (R u95 Z1638 95) 96),Z2665,Z3765⟩,⟨(R (R u15 (R Z750 u13 13) 15) u31 31),(R u34 Z1918 34),Z2920,Z3898⟩,⟨Z1027,Z2100,(R u110 Z3222 110),Z4007⟩⟩,⟨⟨⟨Z275,Z4143,Z275,Z275⟩,(R u82 Z1334 82),(R u63 (R u15 Z2392 15) 63),Z3620⟩,⟨(R u15 Z517 15),Z1752,(R (R Z2722 u55 55) u61 61),Z3805⟩,⟨(R u96 Z820 96),Z1985,Z2966,Z3918⟩,⟨(R u18 Z1094 18),(R u110 (R u98 Z2160 98) 110),Z3323,(R Z4026 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4081,Z88,Z88⟩,Z1186,Z2230,Z3456⟩,⟨Z333,(R u96 Z1438 96),Z2513,Z3689⟩,⟨Z605,(R u34 Z1811 34),Z2782,Z3848⟩,⟨(R u82 Z910 82),Z2040,(R Z3016 u114 114),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4111,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1239 27),(R (R Z2302 u13 13) u61 61),Z3536⟩,⟨Z401,(R Z1526 u32 32),(R (R Z2641 u119 119) u123 123),Z3737⟩,⟨Z703,Z1886,(R Z2881 u55 55),Z3879⟩,⟨(R u18 Z985 18),Z2074,Z3177,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1303 18),(R u110 Z2370 110),Z3585⟩,⟨(R u65 Z452 65),(R (R u96 Z1658 96) u128 128),Z2678,Z3774⟩,⟨(R u15 Z781 15),(R u110 (R u98 Z1942 98) 110),(R (R Z2934 u59 59) u61 61),Z3904⟩,⟨Z1039,Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4011⟩⟩,⟨⟨⟨Z282,Z4151,Z282,Z282⟩,(R u27 Z1349 27),(R u63 Z2399 63),Z3637⟩,⟨(R u27 (R u15 Z524 15) 27),Z1765,(R (R Z2747 u119 119) u125 125),Z3810⟩,⟨Z830,(R (R Z2009 u111 111) u119 119),Z2972,(R Z3924 u93 93)⟩,⟨(R u82 Z1113 82),Z2174,Z3331,(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1203 u32 32),Z2236,Z3463⟩,⟨(R (R Z352 u79 79) u87 87),(R (R Z1469 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3701⟩,⟨(R Z615 u108 108),Z1855,Z2793,Z3859⟩,⟨(R u27 Z926 27),Z2047,Z3086,Z3951⟩⟩,⟨⟨⟨Z172,Z4115,Z172,Z172⟩,(R u27 Z1248 27),(R u110 Z2356 110),Z3542⟩,⟨Z405,(R u96 Z1541 96),Z2647,Z3756⟩,⟨(R u110 Z716 110),Z1894,Z2898,Z3883⟩,⟨(R u82 Z1007 82),Z2083,Z3195,Z3995⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4133,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1319 82),(R u110 Z2376 110),Z3593⟩,⟨Z472,(R u34 (R u1 Z1669 1) 34),(R (R Z2696 u100 100) u114 114),Z3789⟩,⟨Z788,(R u98 Z1950 98),Z2947,Z3909⟩,⟨(R (R Z1070 u87 87) u93 93),Z2117,(R u63 Z3269 63),Z4015⟩⟩,⟨⟨⟨Z300,Z4156,Z300,Z300⟩,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2453,Z3644⟩,⟨(R u27 (R u15 Z531 15) 27),Z1770,(R (R Z2752 u119 119) u125 125),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z2014,Z2990,Z3930⟩,⟨(R u82 Z1121 82),(R Z2196 u59 59),Z3339,(R Z4053 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4059 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,(R (R Z2220 u108 108) u123 123),Z3375⟩,⟨⟨(R u15 Z314 15),Z4161,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u27 Z1402 27),Z2460,Z3670⟩,⟨Z565,(R (R Z1794 u97 97) u100 100),Z2762,Z3831⟩,⟨(R u18 Z891 18),Z2020,Z2997,Z3936⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1225 96),Z2243,Z3491⟩,⟨Z377,Z1506,Z2594,Z3719⟩,⟨(R (R Z665 u79 79) u93 93),Z1872,(R Z2804 u114 114),Z3868⟩,⟨(R (R Z964 u87 87) u91 91),(R Z2059 u100 100),(R Z3096 u59 59),Z3957⟩⟩,⟨⟨⟨Z194,Z4121,Z194,Z194⟩,(R Z1286 u93 93),(R u110 Z2362 110),Z3566⟩,⟨(R u65 Z434 65),(R u96 (R u95 Z1634 95) 96),Z2656,Z3762⟩,⟨(R (R u15 (R Z747 u13 13) 15) u31 31),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z3891⟩,⟨(R u82 Z1012 82),Z2093,(R (R Z3202 u46 46) u61 61),Z4000⟩⟩,⟨⟨⟨Z249,Z4139,Z249,Z249⟩,(R u82 Z1329 82),(R u63 Z2385 63),Z3603⟩,⟨(R Z510 u66 66),(R u98 Z1739 98),Z2710,Z3799⟩,⟨(R u96 Z817 96),(R Z1982 u55 55),(R Z2963 u125 125),Z3915⟩,⟨(R u18 Z1083 18),(R u110 (R u98 Z2148 98) 110),Z3318,(R Z4023 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4063 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1155 u31 31) u55 55),Z2227,Z3432⟩,⟨⟨(R u15 Z320 15),Z4165,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u96 Z1432 96),Z2499,Z3684⟩,⟨Z593,(R u34 Z1801 34),Z2778,Z3837⟩,⟨(R u82 Z903 82),Z2031,Z3004,Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1231 u87 87),(R (R Z2297 u46 46) u61 61),Z3517⟩,⟨Z388,Z1510,(R (R Z2619 u55 55) u59 59),Z3729⟩,⟨(R (R Z694 u13 13) u46 46),Z1880,Z2872,Z3876⟩,⟨(R u18 Z974 18),Z2065,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4125,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1293 18),(R u110 Z2367 110),Z3578⟩,⟨(R u65 Z447 65),(R u96 (R u95 Z1640 95) 96),Z2670,Z3769⟩,⟨Z777,(R u98 Z1932 98),Z2922,Z3899⟩,⟨Z1032,Z2102,(R u110 Z3223 110),Z4008⟩⟩,⟨⟨⟨Z276,Z4145,Z276,Z276⟩,Z1337,(R u63 Z2394 63),Z3632⟩,⟨(R u27 (R u15 Z518 15) 27),Z1754,(R (R Z2724 u55 55) u61 61),Z3806⟩,⟨Z821,(R (R Z2005 u111 111) u119 119),Z2968,Z3920⟩,⟨(R u82 Z1103 82),(R u110 (R u98 Z2161 98) 110),Z3325,(R Z4028 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1188,Z2232,Z3458⟩,⟨(R (R Z347 u79 79) u87 87),(R u96 Z1439 96),Z2525,Z3690⟩,⟨Z612,(R u34 Z1812 34),Z2783,Z3849⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2041,(R Z3017 u114 114),Z3947⟩⟩,⟨⟨⟨Z146,Z4112,Z146,Z146⟩,Z1242,(R u110 Z2307 110),Z3538⟩,⟨Z402,(R u96 Z1538 96),(R (R Z2642 u119 119) u123 123),Z3738⟩,⟨Z705,Z1888,(R Z2883 u55 55),Z3880⟩,⟨(R u82 Z997 82),Z2076,Z3188,Z3991⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1306 18),(R u110 Z2371 110),Z3586⟩,⟨Z459,(R u34 (R u1 Z1663 1) 34),Z2680,Z3784⟩,⟨(R u15 Z782 15),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3906⟩,⟨Z1044,(R Z2112 u97 97),(R u63 Z3265 63),Z4012⟩⟩,⟨⟨⟨Z287,Z4153,Z287,Z287⟩,(R u27 Z1355 27),(R u63 (R u15 Z2401 15) 63),Z3639⟩,⟨(R u27 Z528 27),Z1766,(R (R Z2748 u119 119) u125 125),Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),Z2977,Z3926⟩,⟨(R u82 Z1114 82),(R Z2191 u59 59),Z3333,(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1208 u32 32),Z2239,Z3464⟩,⟨Z353,(R (R (R Z1470 u13 13) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3703⟩,⟨(R Z616 u108 108),Z1860,Z2794,Z3860⟩,⟨(R u27 Z934 27),Z2051,Z3087,Z3952⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,(R u27 Z1251 27),(R u110 Z2357 110),Z3543⟩,⟨Z406,(R u96 Z1542 96),Z2652,Z3758⟩,⟨Z718,Z1898,Z2901,Z3884⟩,⟨(R u82 Z1008 82),Z2086,(R (R Z3198 u46 46) u61 61),Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4135,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1322 82),(R u110 Z2377 110),Z3594⟩,⟨Z486,(R u34 Z1719 34),(R (R Z2697 u100 100) u114 114),Z3791⟩,⟨Z790,Z1958,Z2948,Z3910⟩,⟨Z1076,(R u34 Z2119 34),(R u63 Z3270 63),Z4016⟩⟩,⟨⟨⟨Z303,Z4157,Z303,Z303⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2456 u46 46),Z3651⟩,⟨Z542,Z1789,Z2753,Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),Z2015,Z2991,Z3931⟩,⟨Z1126,Z2211,Z3341,(R Z4054 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3380⟩,⟨⟨(R u15 Z315 15),Z4162,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u27 Z1403 27),(R u110 Z2476 110),Z3680⟩,⟨Z587,(R (R Z1795 u97 97) u100 100),Z2767,Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,Z2998,Z3937⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1226 96),Z2244,Z3493⟩,⟨Z382,Z1507,Z2598,Z3722⟩,⟨(R (R Z670 u79 79) u93 93),Z1874,(R Z2805 u114 114),Z3873⟩,⟨Z970,(R Z2060 u100 100),Z3112,Z3958⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4122,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1287 u91 91) u93 93),(R u110 Z2363 110),Z3574⟩,⟨(R u65 Z440 65),(R u96 (R u95 Z1635 95) 96),Z2657,Z3763⟩,⟨(R (R u15 (R Z748 u13 13) 15) u31 31),(R u34 Z1911 34),(R Z2911 u128 128),Z3895⟩,⟨Z1023,Z2094,(R u110 Z3220 110),Z4003⟩⟩,⟨⟨⟨Z261,Z4140,Z261,Z261⟩,(R u82 Z1331 82),(R u63 Z2388 63),Z3604⟩,⟨Z512,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2719,Z3800⟩,⟨Z818,(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),Z3916⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3319,(R Z4024 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4064 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2228,Z3434⟩,⟨⟨Z323,Z4166,Z323,Z323⟩,(R u96 Z1433 96),Z2511,Z3686⟩,⟨Z594,(R u34 Z1802 34),Z2779,Z3841⟩,⟨(R u82 Z906 82),Z2032,Z3007,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R (R (R Z2299 u13 13) u46 46) u61 61),Z3524⟩,⟨Z391,Z1519,(R (R Z2620 u55 55) u59 59),Z3733⟩,⟨(R (R Z695 u13 13) u46 46),Z1881,Z2874,Z3877⟩,⟨(R u18 Z981 18),Z2067,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R Z218 u13 13),Z4127,(R Z218 u13 13),(R Z218 u13 13)⟩,(R u18 Z1296 18),(R u110 Z2368 110),Z3579⟩,⟨(R u65 Z449 65),(R u96 Z1643 96),Z2671,Z3771⟩,⟨(R u15 Z778 15),(R u110 (R u98 Z1936 98) 110),Z2932,(R Z3900 u87 87)⟩,⟨Z1037,Z2103,(R (R Z3225 u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨Z277,Z4147,Z277,Z277⟩,(R u27 Z1343 27),(R u63 Z2396 63),Z3633⟩,⟨(R u15 Z519 15),Z1763,(R (R Z2726 u55 55) u61 61),Z3808⟩,⟨(R u96 Z822 96),(R Z2006 u111 111),Z2969,Z3921⟩,⟨(R u82 Z1107 82),Z2170,Z3327,(R Z4029 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4085,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1189,Z2233,Z3460⟩,⟨(R (R Z350 u79 79) u87 87),(R Z1444 u91 91),(R (R Z2537 u97 97) u114 114),Z3691⟩,⟨(R Z613 u108 108),Z1852,Z2787,Z3854⟩,⟨Z917,Z2045,Z3071,Z3949⟩⟩,⟨⟨⟨Z158,Z4113,Z158,Z158⟩,Z1245,(R u110 Z2309 110),Z3539⟩,⟨Z403,(R u96 Z1539 96),(R (R Z2645 u119 119) u123 123),Z3739⟩,⟨Z714,Z1892,(R Z2884 u55 55),Z3881⟩,⟨(R u82 Z998 82),Z2077,Z3190,Z3993⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4131,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1311,(R u110 Z2374 110),Z3589⟩,⟨Z460,(R u34 (R u1 Z1666 1) 34),Z2682,Z3786⟩,⟨(R u15 Z784 15),(R u110 (R u98 Z1948 98) 110),(R (R Z2938 u59 59) u61 61),Z3907⟩,⟨Z1046,(R Z2114 u97 97),(R u63 Z3266 63),Z4013⟩⟩,⟨⟨⟨Z288,Z4154,Z288,Z288⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3641⟩,⟨(R u27 (R u15 Z529 15) 27),Z1768,(R Z2749 u119 119),Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,Z2978,Z3928⟩,⟨(R u82 Z1115 82),(R Z2193 u59 59),Z3335,(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4097,Z113,Z113⟩,(R u96 Z1222 96),Z2240,Z3465⟩,⟨Z366,(R (R (R Z1471 u13 13) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3706⟩,⟨(R Z617 u108 108),Z1866,Z2795,Z3861⟩,⟨(R u27 Z935 27),Z2052,(R Z3092 u59 59),Z3953⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,Z1271,(R u110 Z2358 110),Z3545⟩,⟨(R u1 Z415 1),Z1546,Z2653,Z3759⟩,⟨(R u15 Z729 15),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128),Z3885⟩,⟨(R u82 Z1009 82),Z2088,(R Z3199 u61 61),Z3997⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4136,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1323 82),(R u110 Z2378 110),Z3595⟩,⟨Z489,(R u34 Z1720 34),(R (R Z2699 u100 100) u114 114),Z3792⟩,⟨Z814,Z1959,(R (R Z2959 u123 123) u125 125),Z3912⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),(R u63 Z3272 63),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4158,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1394,(R Z2457 u46 46),Z3661⟩,⟨Z547,Z1790,Z2755,Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),Z2016,Z2992,Z3932⟩,⟨Z1130,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3343,(R Z4055 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4061 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3390⟩,⟨⟨(R u15 Z317 15),Z4163,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u27 Z1404 27),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3682⟩,⟨Z588,(R (R Z1796 u97 97) u100 100),Z2768,Z3833⟩,⟨(R u82 Z901 82),Z2025,Z3001,Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4105,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1227,Z2247,Z3495⟩,⟨Z386,Z1508,(R (R Z2615 u55 55) u59 59),Z3725⟩,⟨Z671,Z1875,Z2859,Z3874⟩,⟨(R u18 Z971 18),(R Z2063 u100 100),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3959⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4123,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1288,(R u110 Z2364 110),Z3575⟩,⟨(R u65 Z443 65),(R u96 (R u95 Z1637 95) 96),Z2664,Z3764⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1917 34),Z2912,Z3896⟩,⟨Z1025,Z2096,Z3221,Z4006⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4141,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1332 82),(R u63 Z2390 63),Z3613⟩,⟨(R u27 Z515 27),Z1746,(R (R Z2721 u55 55) u61 61),Z3803⟩,⟨(R u96 Z819 96),(R Z1984 u55 55),Z2965,Z3917⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),Z3321,(R Z4025 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4079,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1185,Z2229,Z3452⟩,⟨⟨Z330,Z4167,Z330,Z330⟩,(R u96 Z1437 96),Z2512,Z3688⟩,⟨Z599,(R u34 Z1810 34),Z2781,Z3847⟩,⟨(R u82 Z907 82),Z2039,(R Z3012 u114 114),(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1236 27),(R (R (R Z2300 u13 13) u46 46) u61 61),Z3525⟩,⟨Z400,Z1520,Z2623,Z3735⟩,⟨Z702,Z1882,(R Z2880 u55 55),Z3878⟩,⟨(R u18 Z983 18),Z2070,(R (R Z3123 u108 108) u128 128),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1299 18),(R u110 Z2369 110),Z3581⟩,⟨(R u65 Z450 65),(R u96 Z1649 96),Z2673,Z3773⟩,⟨(R u15 Z779 15),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),(R Z3902 u93 93)⟩,⟨Z1038,Z2106,(R u63 Z3235 63),Z4010⟩⟩,⟨⟨⟨Z281,Z4149,Z281,Z281⟩,(R u27 Z1344 27),(R u63 (R u15 Z2398 15) 63),Z3635⟩,⟨(R u27 Z522 27),Z1764,Z2732,Z3809⟩,⟨(R u96 Z823 96),(R (R Z2008 u111 111) u119 119),Z2971,(R Z3922 u87 87)⟩,⟨(R u82 Z1109 82),Z2172,Z3328,(R Z4030 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1192,Z2235,Z3462⟩,⟨(R (R Z351 u79 79) u87 87),Z1452,(R (R Z2538 u97 97) u114 114),Z3697⟩,⟨(R Z614 u108 108),Z1854,Z2788,Z3858⟩,⟨(R u27 Z922 27),Z2046,Z3085,Z3950⟩⟩,⟨⟨⟨Z159,Z4114,Z159,Z159⟩,(R u27 Z1247 27),(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨Z404,(R u96 Z1540 96),(R (R Z2646 u119 119) u123 123),Z3741⟩,⟨(R u110 Z715 110),Z1893,Z2897,Z3882⟩,⟨(R u82 Z1000 82),Z2080,Z3192,Z3994⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1316 82),(R u110 Z2375 110),Z3591⟩,⟨Z471,(R u34 (R u1 Z1668 1) 34),Z2691,Z3787⟩,⟨(R u15 Z786 15),(R u110 (R u98 Z1949 98) 110),Z2946,Z3908⟩,⟨Z1048,(R Z2115 u97 97),(R u63 Z3267 63),Z4014⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4155,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2435,Z3642⟩,⟨(R u15 Z530 15),Z1769,(R (R Z2750 u119 119) u125 125),Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),Z2013,Z2989,Z3929⟩,⟨(R u82 Z1120 82),(R Z2195 u59 59),Z3337,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1223 96),Z2241,Z3467⟩,⟨Z372,(R (R (R Z1473 u13 13) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3716⟩,⟨Z651,Z1867,Z2799,Z3863⟩,⟨(R u27 Z937 27),Z2053,(R Z3093 u59 59),Z3955⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4119,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R (R Z1282 u91 91) u93 93),(R u110 Z2359 110),Z3547⟩,⟨(R u1 Z421 1),(R Z1551 u93 93),Z2654,Z3760⟩,⟨(R (R u15 (R Z745 u13 13) 15) u31 31),(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128),Z3886⟩,⟨(R u82 Z1010 82),Z2089,(R (R Z3200 u46 46) u61 61),Z3998⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4137,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1325 82),(R u110 Z2379 110),Z3596⟩,⟨Z497,(R u34 Z1723 34),Z2700,Z3793⟩,⟨(R u96 Z815 96),Z1962,(R (R Z2960 u123 123) u125 125),Z3913⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),(R Z3290 u32 32),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4159,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u27 Z1397 27),(R Z2458 u46 46),Z3665⟩,⟨(R (R Z559 u79 79) u91 91),Z1791,Z2757,Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),Z2018,Z2994,Z3934⟩,⟨Z1132,(R (R Z2218 u108 108) u111 111),Z3363,(R Z4056 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

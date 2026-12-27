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
private def s2209577 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 66526963769431) (lf 3457327)) (node (lf 3154255887) (lf 4094107701) (lf 128108608643271) (lf 3473761)) (node (lf 118207768879239) (lf 1450145) (lf 70926084153393) (lf 3506559)) (node (lf 6509830173) (lf 114912858300559) (lf 70926889492541) (lf 15033720928))) (node (node (node (lf 79187223900077411688054791) (lf 136354475212896) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11611234445) (lf 14698504347) (lf 3277113)) (node (lf 113259295359110) (lf 3825623063) (lf 16175145191) (lf 3309929)) (node (lf 6789122479188201341064) (lf 12027736546106338197510) (lf 1666395641519816786) (lf 131951059927056)) (node (lf 319523) (lf 15101206735) (lf 8658034801) (lf 14362001454))) (node (node (node (lf 10268844169) (lf 138554169589866) (lf 10268844169) (lf 10268844169)) (lf 62125695688749) (lf 778331) (lf 3260741)) (node (lf 3422773267) (lf 12416524441) (lf 1630361895557480490) (lf 3457393)) (node (lf 6107389979) (lf 1908873) (lf 68727329415253) (lf 128653061865496)) (node (lf 98967590600866) (lf 63228026216531) (lf 3424519) (lf 15435874362))) (node (node (lf 10403045515) (lf 7717953587) (lf 106994141370980030466244642) (lf 3293523)) (node (lf 99516339658901) (lf 33539064438813) (lf 68727060930605) (lf 3424633)) (node (lf 12684861581) (lf 129206509461643) (lf 70926621122617) (lf 128653330300956)) (node (lf 3825606697) (lf 7852466261) (lf 3473695) (lf 117661569302606)))) (node (node (node (node (lf 1204363) (lf 14630559834) (lf 1204363) (lf 1204363)) (lf 90068884478223274941366282) (lf 53332287332377) (lf 3211569)) (node (lf 5301723147) (lf 12416622771) (lf 1044962122311188646) (lf 3162467)) (node (lf 117657878806662) (lf 581699) (lf 13577380161132188794928) (lf 9663963152)) (node (lf 18143888220177) (lf 936862535504150670) (lf 1711438235534524476) (lf 15704809578))) (node (node (node (lf 10134610055) (lf 16107044965) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 15101288605) (lf 3440955)) (node (lf 97316511015053) (lf 170428060811286) (lf 15638257833) (lf 3441003)) (node (lf 828750302635262088) (lf 13893165191) (lf 134706483716307) (lf 85772107743256)) (node (lf 1368227) (lf 123709085573265) (lf 3187075) (lf 15435874350))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 62125695639569) (lf 1843297) (lf 3211591)) (node (lf 12013707411) (lf 1116994424494424216) (lf 129758144512170) (lf 3359091)) (node (lf 120407060603019) (lf 58829174317131) (lf 112434528969722038816768052) (lf 138548666662936)) (node (lf 6912548903) (lf 102157552558725185994768402) (lf 3326223) (lf 16643981370))) (node (node (lf 13624500363) (lf 7718002739) (lf 133056612294818) (lf 3424599)) (node (lf 1677910035) (lf 11658900734476825231388) (lf 110016824881924623227781164) (lf 3219847)) (node (lf 2214780943) (lf 128657491845258) (lf 13872528070710125199448) (lf 138548935098396)) (node (lf 11879653543) (lf 47834326425623) (lf 3195173) (lf 126457662455886)))) (node (node (node (node (lf 1105927) (lf 133055537627226) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 1794139) (lf 3424565)) (node (lf 43433863536647) (lf 12685090997) (lf 66528037642343) (lf 3359079)) (node (lf 48932092846089) (lf 696397) (lf 132506990739664) (lf 9664225296)) (node (lf 10805813393) (lf 1712209) (lf 16980549821) (lf 16241680498))) (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 26941189316623) (lf 15034171548) (lf 3178813)) (node (lf 114910844559497) (lf 3825639449) (lf 16712016041) (lf 3178861)) (node (lf 6107144219) (lf 118211393151111) (lf 134156727894194) (lf 10201022488)) (node (lf 368681) (lf 16174948497) (lf 3293443) (lf 16643981358))) (node (node (lf 5033287691) (lf 132503030833297) (lf 12987084341976450596896) (lf 3342667)) (node (lf 14161207443) (lf 32439015923739) (lf 1941613) (lf 3506547)) (node (lf 10478020867438799962132) (lf 50033081278475) (lf 136905641320629) (lf 10469457948)) (node (lf 88859811084653856798556166) (lf 120410953375891) (lf 3522833) (lf 14630469699))) (node (node (lf 86321394720907) (lf 98968060313746) (lf 958565) (lf 3391835)) (node (lf 5838675991) (lf 16980091053) (lf 139104396091565) (lf 3441021)) (node (lf 1288047087359016974) (lf 5436448781) (lf 136905641238713) (lf 1335354)) (node (lf 15637815465) (lf 12617996332616565440534) (lf 3326245) (lf 136353267253326)))) (node (node (node (node (lf 4764852231) (lf 126458870415456) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 1558297154224209946) (lf 3506487)) (node (lf 113809185431687) (lf 16443220149) (lf 13282160193960349040680) (lf 3539303)) (node (lf 101715631349911) (lf 47834057990151) (lf 1085497268139327664) (lf 123154966773776)) (node (lf 123705863905425) (lf 53331750412305) (lf 25636634718) (lf 16912769148))) (node (node (node (lf 84122371432583) (lf 138553901154406) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899384334) (lf 6510338127) (lf 3547567)) (node (lf 7674638256168252850312) (lf 8120639513) (lf 59930564976683) (lf 3285391)) (node (lf 3959644179) (lf 1908935) (lf 2007157) (lf 119856968712216)) (node (lf 1482915) (lf 50033618231379) (lf 3482023) (lf 14362001466))) (node (node (lf 80396297311661228071944203) (lf 16174686353) (lf 1859683) (lf 3490127)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 68726792478797) (lf 3342709)) (node (lf 103914386186381) (lf 99740291179273090748661770) (lf 136355885498548) (lf 119857237147676)) (node (lf 3288670247) (lf 133055269986450) (lf 3490077) (lf 16107044931))) (node (node (lf 94567664820362) (lf 1482805) (lf 1612345848116297798) (lf 3539291)) (node (lf 188423) (lf 1548465) (lf 1974385) (lf 3383707)) (node (lf 1288081172219478030) (lf 12322848423588720623686) (lf 136905574121656) (lf 14362632278)) (node (lf 1400875) (lf 14430126230) (lf 3326251) (lf 14362124374))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 53332287348761) (lf 3506479)) (node (lf 5301739535) (lf 7852204085) (lf 127558852821190) (lf 3490145)) (node (lf 83573018345606) (lf 12685090993) (lf 62129454063665) (lf 3539327)) (node (lf 2214797329) (lf 114912858267791) (lf 68727329366077) (lf 1335397))) (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 120410684874907) (lf 3309881)) (node (lf 1187857) (lf 3825524759) (lf 132506789404841) (lf 3342697)) (node (lf 720660063086346376) (lf 12027736550504384708614) (lf 1666395641519816754) (lf 133050571571216)) (node (lf 352291) (lf 16174948559) (lf 8658034785) (lf 14630469678))) (node (node (node (lf 11342585993) (lf 133057014022256) (lf 11342585993) (lf 11342585993)) (lf 26941189333009) (lf 6376054863) (lf 3293509)) (node (lf 5570256915) (lf 16711622825) (lf 130307900334283) (lf 3482023)) (node (lf 50031738707979) (lf 127557309087880) (lf 68727329415221) (lf 131951596797976)) (node (lf 1368103) (lf 50033618214931) (lf 3178761) (lf 15704342586))) (node (node (lf 11476787339) (lf 63225878454323) (lf 133606435250403) (lf 3342675)) (node (lf 98966248267922) (lf 68723570860077) (lf 68726792233005) (lf 3449251)) (node (lf 6936696433977169445004) (lf 129207314768011) (lf 66528306077785) (lf 131951865233436)) (node (lf 7046832169) (lf 5973385237) (lf 3490079) (lf 119860592590926)))) (node (node (node (node (lf 1335435) (lf 126458467762266) (lf 1335435) (lf 1335435)) (lf 90068884532266470469812234) (lf 66526426865689) (lf 3244337)) (node (lf 43433863536651) (lf 12685058227) (lf 127558852591782) (lf 3260771)) (node (lf 1253401) (lf 614467) (lf 13577380161131920359472) (lf 10939924496)) (node (lf 88521223381137) (lf 114363102478478) (lf 1711438235534458940) (lf 16107044899))) (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 16980336797) (lf 3473723)) (node (lf 88520417992841) (lf 170428060712982) (lf 16712081641) (lf 3457387)) (node (lf 1269787) (lf 15503909063) (lf 134706483716275) (lf 10200834072)) (node (lf 1400995) (lf 132505178595473) (lf 3195139) (lf 15704342574))) (node (node (node (lf 1006739467) (lf 138554706460786) (lf 1006739467) (lf 1006739467)) (lf 11216124826914660876304) (lf 53332287299617) (lf 3342663)) (node (lf 14161191059) (lf 33539064487979) (lf 129758144315562) (lf 3391859)) (node (lf 119857170497674) (lf 58829979623499) (lf 112434676543674628493180980) (lf 10469269532)) (node (lf 3154436103) (lf 102158438002440724053245970) (lf 3375377) (lf 16912449594))) (node (node (lf 7453250302387237781643) (lf 7717937171) (lf 827491) (lf 3490135)) (node (lf 1677910023) (lf 12685058205) (lf 139104396091627) (lf 3375485)) (node (lf 1812127759) (lf 5436448843) (lf 13872528070710125199416) (lf 376867)) (node (lf 12416524455) (lf 12617996333166656897094) (lf 3227941) (lf 128656685744206)))) (node (node (node (node (lf 2617319431) (lf 136354072559706) (lf 2617319431) (lf 2617319431)) (lf 4094009387) (lf 50033349713947) (lf 3408183)) (node (lf 5301985295) (lf 12416622741) (lf 62129454243881) (lf 3408231)) (node (lf 84628054252200188107210760) (lf 1459221260487196738) (lf 132506990739632) (lf 113259361976336)) (node (lf 123705863938193) (lf 53331750412365) (lf 16980484285) (lf 16643981347))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 25841409253391) (lf 16913219740) (lf 3277117)) (node (lf 6493974569610265067656) (lf 8120639541) (lf 1117024664621465768) (lf 3244397)) (node (lf 32437539397651) (lf 127007486173319) (lf 134156727763122) (lf 10201096216)) (node (lf 10773348927599370633250) (lf 132506252353681) (lf 3326211) (lf 16912449582))) (node (node (lf 2885902347) (lf 11879653521) (lf 106390194929471083827036192) (lf 3359055)) (node (lf 12013756563) (lf 1414163272303001642) (lf 68727060930667) (lf 3539315)) (node (lf 10478020867438799962124) (lf 58829174300683) (lf 139104664576181) (lf 10469531676)) (node (lf 127004935774343) (lf 133605092909203) (lf 3424537) (lf 15033172035))) (node (node (lf 95117487743115) (lf 133052988022946) (lf 1892455) (lf 3440987)) (node (lf 188435) (lf 16980091037) (lf 131957302050988) (lf 3506557)) (node (lf 1288081172622163990) (lf 1695823) (lf 16712106216) (lf 13825064995)) (node (lf 12416524425) (lf 118211661586583) (lf 3211559) (lf 138552290541646)))) (node (node (node (node (lf 2617434119) (lf 128657893703776) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 12765570287405265141786) (lf 3522871)) (node (lf 79174434898054) (lf 16443154581) (lf 13282196222757368004648) (lf 3178857)) (node (lf 101715094462601) (lf 56630151012359) (lf 1990771) (lf 9664503824)) (node (lf 15100813465) (lf 62127843434513) (lf 8658067577) (lf 475182))) (node (node (node (lf 9731907719) (lf 131957099724906) (lf 9731907719) (lf 9731907719)) (lf 1360112928808026126) (lf 794719) (lf 3178821)) (node (lf 7674638256168252833928) (lf 11511308765289616048152) (lf 1630362445917470794) (lf 3375473)) (node (lf 6107127827) (lf 1630345) (lf 68727597867123) (lf 123155503644696)) (node (lf 1417385) (lf 63227757764691) (lf 3514795) (lf 14630469690))) (node (node (lf 9597722763) (lf 1080961228892078224) (lf 63229100089443) (lf 3539279)) (node (lf 1220629) (lf 1548349) (lf 68726792478765) (lf 3252619)) (node (lf 103914386137229) (lf 99740291233316286277107722) (lf 138554908754100) (lf 123155772080156)) (node (lf 3825541159) (lf 133055538421906) (lf 3359007) (lf 16241279043))) (node (node (lf 94568470126730) (lf 3825639475) (lf 1612345848116297766) (lf 3318163)) (node (lf 5838659591) (lf 1548449) (lf 62129722695761) (lf 3408255)) (node (lf 1318945) (lf 12322848423588720623630) (lf 16712007864) (lf 14630469667)) (node (lf 32438747504683) (lf 14430027926) (lf 3359023) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 66526426882073) (lf 3522863)) (node (lf 43433863553039) (lf 7852236853) (lf 127558852821158) (lf 3514795)) (node (lf 117657945956498) (lf 12685025441) (lf 13577380161132188991568) (lf 83572547584016)) (node (lf 6509830169) (lf 113813078204559) (lf 1711438235534524524) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 15435874405) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 120410617757850) (lf 3359035)) (node (lf 44533509398537) (lf 3422871575) (lf 16712016103) (lf 3359083)) (node (lf 828750302635278484) (lf 14430101703) (lf 1666395641519685682) (lf 136349106503696)) (node (lf 417827) (lf 14027448465) (lf 8657969249) (lf 15033172014))) (node (node (node (lf 11342651529) (lf 136355548954736) (lf 11342651529) (lf 11342651529)) (lf 62125695688745) (lf 778327) (lf 3342661)) (node (lf 5570453523) (lf 16711622809) (lf 130307900137643) (lf 3506545)) (node (lf 85232590957988797898440714) (lf 1663051) (lf 68727597867093) (lf 133051108442136)) (node (lf 3154452519) (lf 63227757748243) (lf 3391755) (lf 16107044922))) (node (node (lf 13624270987) (lf 63225475784723) (lf 128658297348258) (lf 3359063)) (node (lf 98966516703378) (lf 68723570860061) (lf 110016382146554406048989228) (lf 3539321)) (node (lf 2214813719) (lf 119860593516682) (lf 66528306077753) (lf 133051376877596)) (node (lf 7046897705) (lf 1761367) (lf 3522847) (lf 123159127523406)))) (node (node (node (node (lf 1335443) (lf 128657491050586) (lf 1335443) (lf 1335443)) (lf 94569476931722) (lf 66526963769369) (lf 3162419)) (node (lf 3154239495) (lf 12148170901) (lf 127008761233574) (lf 3309923)) (node (lf 31338296188951) (lf 680003) (lf 132507057856689) (lf 9664053264)) (node (lf 10805813401) (lf 114363102445710) (lf 16980549869) (lf 16107462768))) (node (node (node (lf 13355835527) (lf 16643981413) (lf 13355835527) (lf 13355835527)) (lf 26941189349415) (lf 16980385949) (lf 3506491)) (node (lf 97317584773263) (lf 170427658059798) (lf 136905372803241) (lf 3506539)) (node (lf 1946378259) (lf 14430036103) (lf 134706483585203) (lf 10939990040)) (node (lf 1466531) (lf 16175079633) (lf 3227907) (lf 16107044910))) (node (node (node (lf 1812062219) (lf 138555109113976) (lf 1812062219) (lf 1812062219)) (lf 11879686289) (lf 12987084341976450662480) (lf 3162443)) (node (lf 10403111059) (lf 33539064487963) (lf 1062978719843958954) (lf 3424627)) (node (lf 1286173) (lf 58829040082955) (lf 112434676557187076642734132) (lf 10940022812)) (node (lf 6912598055) (lf 102158438020455122562727954) (lf 3457297) (lf 13825065027))) (node (node (lf 15944059559947) (lf 92487031319405306755432466) (lf 860261) (lf 3211609)) (node (lf 204823) (lf 16980091061) (lf 132507057873069) (lf 3391869)) (node (lf 6375563279) (lf 7315497035) (lf 13872528070710125068344) (lf 1335342)) (node (lf 15637749927) (lf 12617996333166656897046) (lf 3260709) (lf 131955220676686)))) (node (node (node (node (lf 1543626759) (lf 138553095848026) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 1558297154224275530) (lf 3424567)) (node (lf 81605370723237347941498886) (lf 16443187381) (lf 66527500754985) (lf 3424615)) (node (lf 84122774184073) (lf 1630279) (lf 132506990543024) (lf 117657408552976)) (node (lf 15100813469) (lf 62127843434573) (lf 139104597409980) (lf 16644333688))) (node (node (node (lf 13745036271623) (lf 133056342933606) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899417126) (lf 16913268892) (lf 3309885)) (node (lf 7674566190327676371080) (lf 3825541145) (lf 1925227) (lf 3309933)) (node (lf 32437539397643) (lf 127008023044231) (lf 1099011914909499570) (lf 113259898847256)) (node (lf 1384611) (lf 1080987069898670224) (lf 3350935) (lf 548922))) (node (node (lf 5033385995) (lf 16174686377) (lf 15101206689) (lf 3440975)) (node (lf 14161240211) (lf 1414163272303001626) (lf 62129722712141) (lf 3277173)) (node (lf 86322065875085) (lf 58829979607051) (lf 139104933028021) (lf 113260167282716)) (node (lf 92370185240710) (lf 133605361344659) (lf 3244315) (lf 15435874371))) (node (node (lf 95118293049483) (lf 1089970077883973778) (lf 57731273482311) (lf 3473755)) (node (lf 5838659603) (lf 1135011022027194524) (lf 138554371817644) (lf 3539325)) (node (lf 1288081172622163982) (lf 44535523139655) (lf 136905574121656) (lf 13825761358)) (node (lf 15637881001) (lf 14430126278) (lf 3309863) (lf 119861129461846)))) (node (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 14698569931) (lf 3178809)) (node (lf 113259362508938) (lf 9002857885867424759956) (lf 13282196226605860028456) (lf 3211625)) (node (lf 101715094446217) (lf 56630687883271) (lf 64329148555347) (lf 126453501706256)) (node (lf 15100813457) (lf 62128917192781) (lf 8658067569) (lf 548910))) (node (node (node (lf 10268778631) (lf 133056611369066) (lf 10268778631) (lf 10268778631)) (lf 1450033) (lf 6376087639) (lf 3195205)) (node (lf 1812127763) (lf 12416622745) (lf 1630362445917470762) (lf 3408241)) (node (lf 3959644171) (lf 1908945) (lf 66528306159701) (lf 10201374744)) (node (lf 1482921) (lf 63228026200147) (lf 3547567) (lf 15033172026))) (node (node (lf 10403029131) (lf 1466419) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 15944596496403) (lf 33539064504349) (lf 59930564993069) (lf 3375481)) (node (lf 10537312397) (lf 129207314800843) (lf 138555110105268) (lf 10469810204)) (node (lf 2751782921) (lf 5973385299) (lf 3408159) (lf 16643981379))) (node (node (lf 1171471) (lf 4094074931) (lf 1612345848116068390) (lf 3375457)) (node (lf 712727) (lf 1515697) (lf 62129722695729) (lf 3441023)) (node (lf 2214830105) (lf 12322848423588720590862) (lf 136905574121656) (lf 14631067738)) (node (lf 58827026571307) (lf 118211594469526) (lf 3408175) (lf 128657222615126))))) (node (node (node (node (node (lf 1335431) (lf 123159932829786) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 66526963769429) (lf 3178801)) (node (lf 3154239499) (lf 93091568025198314593337364) (lf 1044962122311188646) (lf 3539297)) (node (lf 117657945956486) (lf 103366442483872) (lf 13577380161132188991536) (lf 85771570872336)) (node (lf 6509830161) (lf 114363102478534) (lf 14020102025498824900668) (lf 15704342563))) (node (node (node (lf 11208302727) (lf 15704342629) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 16980386011) (lf 3391803)) (node (lf 82209907429036952849072136) (lf 170428060811302) (lf 136904835915945) (lf 3391851)) (node (lf 828750302635278472) (lf 15503843527) (lf 1666395090623021106) (lf 138548129792016)) (node (lf 811043) (lf 132506252353743) (lf 3162371) (lf 827438))) (node (node (node (lf 756688309946753158) (lf 138554572243056) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695688721) (lf 778319) (lf 3162439)) (node (lf 10134659219) (lf 136901614182553) (lf 129758144512202) (lf 3539313)) (node (lf 120407060603027) (lf 50033081294923) (lf 68727597867061) (lf 136349643374616)) (node (lf 56628003282983) (lf 63228026183699) (lf 3457291) (lf 16241279034))) (node (node (lf 13624369291) (lf 3959840787) (lf 133056343859362) (lf 3408215)) (node (lf 1237015) (lf 11658900734477227950124) (lf 110016824868412175078228012) (lf 3187075)) (node (lf 2214813711) (lf 128656686538890) (lf 66528305946681) (lf 136349911810076)) (node (lf 7046766601) (lf 48934106587207) (lf 3178789) (lf 13825253454)))) (node (node (node (node (lf 89070240874630) (lf 131956025983066) (lf 89070240874630) (lf 89070240874630)) (lf 1417261) (lf 12691900403601495457816) (lf 3309875)) (node (lf 5301723143) (lf 16443154611) (lf 1908841) (lf 3342691)) (node (lf 48932092911641) (lf 811075) (lf 132507057660081) (lf 9664151568)) (node (lf 123705863938201) (lf 113813011087502) (lf 139104664527037) (lf 16241279011))) (node (node (node (lf 11208417415) (lf 16912449637) (lf 11208417415) (lf 11208417415)) (lf 26941189349391) (lf 16913268954) (lf 3522875)) (node (lf 97316510998665) (lf 1515577) (lf 16175145129) (lf 3539307)) (node (lf 3959660571) (lf 127008023109831) (lf 134156727894226) (lf 10200924184)) (node (lf 1859747) (lf 15101206673) (lf 3260675) (lf 16241279022))) (node (node (lf 2885804043) (lf 16174686381) (lf 12987084341976450662432) (lf 3244363)) (node (lf 12013723795) (lf 33539064422427) (lf 129207784521898) (lf 3473779)) (node (lf 33537319477275) (lf 58829979639883) (lf 139104933028083) (lf 10469359644)) (node (lf 6912532487) (lf 133605361377491) (lf 3490065) (lf 14362001475))) (node (node (lf 24740957921293) (lf 133602810945683) (lf 893029) (lf 3359067)) (node (lf 5838675991) (lf 12684992669) (lf 139104127639725) (lf 3416479)) (node (lf 6375530511) (lf 7315529805) (lf 13872528070709319761976) (lf 475171)) (node (lf 12416589993) (lf 12617996333166656798742) (lf 3309861) (lf 133054732320846)))) (node (node (node (node (lf 2617368583) (lf 15033213024) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 1558297154224275482) (lf 3473719)) (node (lf 113809185431691) (lf 12685058197) (lf 66528037642281) (lf 3457383)) (node (lf 101715094462613) (lf 56630687948871) (lf 132506722107568) (lf 119856431841296)) (node (lf 10805780625) (lf 62128917192783) (lf 1056863) (lf 16912449571))) (node (node (node (lf 1188972293469052934) (lf 136354877866086) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 1360113478899417102) (lf 6510338139) (lf 3350935)) (node (lf 7674638256168252850316) (lf 8120639529) (lf 59930565173323) (lf 3342701)) (node (lf 50031738724379) (lf 1712327) (lf 133605831098546) (lf 117657945423896)) (node (lf 1417379) (lf 1728595) (lf 3449251) (lf 13825065018))) (node (node (lf 5033517067) (lf 132503030800529) (lf 15101198496) (lf 3457359)) (node (lf 14161436819) (lf 1414163272302936090) (lf 62129722712109) (lf 3309941)) (node (lf 103914386186389) (lf 99739700883462732043010058) (lf 138555110105330) (lf 117658213859356)) (node (lf 1384489) (lf 119861130453138) (lf 3391773) (lf 15704342595))) (node (node (lf 95118293082253) (lf 133052920774802) (lf 57731273482279) (lf 3490139)) (node (lf 5838659603) (lf 1548473) (lf 138554573168812) (lf 3359103)) (node (lf 1288081172622131214) (lf 44535523106831) (lf 16712106168) (lf 14362001443)) (node (lf 15637749897) (lf 118211594469526) (lf 3309867) (lf 123159664394326)))) (node (node (node (node (lf 4765048839) (lf 133055940280416) (lf 4765048839) (lf 4765048839)) (lf 12684992683) (lf 14698569883) (lf 3211577)) (node (lf 113259362508934) (lf 3825623079) (lf 136905372803303) (lf 3228009)) (node (lf 101715631349897) (lf 12027664488512300269574) (lf 64329148424243) (lf 128652524994576)) (node (lf 1335331) (lf 62128917192721) (lf 8658067553) (lf 13825065006))) (node (node (node (lf 92919001391241) (lf 136355146301546) (lf 92919001391241) (lf 92919001391241)) (lf 26941189365777) (lf 6376087631) (lf 3227973)) (node (lf 5570224147) (lf 16711622837) (lf 1630362445917274154) (lf 3441009)) (node (lf 6107127819) (lf 1712265) (lf 66528306159669) (lf 126454038577176)) (node (lf 1482925) (lf 63227623530515) (lf 3383707) (lf 827450))) (node (node (lf 13624254603) (lf 3959857203) (lf 106994141352965631956762658) (lf 3277139)) (node (lf 86321931657363) (lf 68723570860085) (lf 68727060930637) (lf 3408249)) (node (lf 12684861589) (lf 120410416439435) (lf 2039929) (lf 126454307012636)) (node (lf 7046766631) (lf 7852433491) (lf 3440927) (lf 16912449603))) (node (node (lf 25839664226315) (lf 7852171315) (lf 1612345298024710182) (lf 3440993)) (node (lf 118207768879251) (lf 1515681) (lf 70926084186193) (lf 3473791)) (node (lf 2214830097) (lf 12322848423038629232654) (lf 2072701) (lf 15033172003)) (node (lf 58827831877675) (lf 53332287348821) (lf 3440943) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e92427c3cf07e9 0x139a428c719048e 0x10e41bc44e788de 0xc3c23c4853872e) (w 0x69c23d48558612 0xcdc1c548578342 0x20411b4859871e 0x1a4637c869090b7)) (q (w 0x17fa2edc6f90bb5 0x217e34a885d8dc6 0x218640c84911041 0x1b82431c0630135) (w 0x5043de46e18dc6 0x219e231848290cb 0x15a22fdc6f90bf5 0x5043e048698922))) (q (q (w 0x176c33e486b9016 0x1bdc2cc486d82ee 0x1be437b486f8b7e 0x1664438c67d0def) (w 0x1b72229c45310e7 0x1be431248758d22 0x21de2dc86968c4b 0x1bdc36e487988fe)) (q (w 0xe3243dc5990def 0x1be435d487d8052 0x22062de85e490ff 0x1a142e7488382ea) (w 0x22160e682348b9f 0x1662443c5fb0d75 0x16f438148898e02 0x17822f2c5e50b32)))) (q (q (q (w 0xe32445c6010d86 0x4041fd488d862a 0x22460a08174911f 0x224e21d8441100d) (w 0xe3244ac203046d 0x1b9c30648978752 0x226614a855c8c1b 0x166c2a382df0b0d)) (q (w 0x227619b83fa9137 0x5da44fc88b02e9 0x9c2450c18501da 0x13ac28848a38512) (w 0x1d541ae8760914b 0xbcc3e548a78eb2 0x22ae1d384569153 0x1baa456c779001d))) (q (q (w 0x1a1434145bf8b7e 0x22c63618656915f 0x1962459c3ad08ad 0x22d630186598d0a) (w 0x19ba2dbc5b70c29 0x16ec316466f8df2 0x22e63778626916f 0x22dc33b48bb8bba)) (q (w 0x1df63be800e916f 0x3a45ec799001d 0x1dc400748bf8f02 0xc4c2da86448ee3) (w 0xe8422b48c18be2 0x231619783869187 0x180237ec6fd0b31 0xabc15548c78b72))))) (q (q (q (q (w 0x111c22287e09193 0x233612e82d49197 0xaac467c5bb0c31 0x1b8c33448d18bc6) (w 0xfbc469c5df0cd3 0x199637c866491ab 0x1b1a46bc5b70bbd 0x42246cc50b0b7a)) (q (w 0x1b0c37f48db819a 0x18062cc860111bb 0x16f430248df8472 0x1bb2471c23911c3) (w 0xb1409448e58dde 0x178e2dd85e291cf 0x6cc30f86e90bd1 0x16ec34184508c3f))) (q (q (w 0x1de63bc81c08b77 0x702474c63b0625 0x16d42f847998f32 0x153c2bb45b58366) (w 0x23ae45c86128be3 0x14c2476c2ad05aa 0x118c26448ef8a9e 0x23ce37c865291e3)) (q (w 0x1bbc33848f58cfa 0x5c2333c66711ef 0xc941c648f991ae 0x1fcc1d3884691f7) (w 0x23fe2a7857291fb 0xdf4480c8b10bc1 0x1ffc24f87fa9207 0x167c2cd8820920b)))) (q (q (q (w 0x16842d28820920f 0x185642e86149213 0x16743a1485d8472 0x57c072490b8e92) (w 0x11143d04297852e 0xe1c032809a921b 0x23540bb490f871a 0x1b8c32a48d58f42)) (q (w 0x244e223879e9223 0x245622284410fe9 0x1fc248bc49108f9 0x1db40074919888e) (w 0x1dd63ba800e9237 0x2476222843b0fed 0x206a48fc43b1031 0x248621d881f08b6))) (q (q (w 0x20da3c0c43b0f01 0x5da491c8190b46 0x145a492c2391116 0x7b428b4927866e) (w 0xcf4289492983d2 0x4bc3af492b8a2a 0x1a14380492d8f82 0x24be2f281768e03)) (q (w 0x242440e85a31089 0x24c62dc86c09213 0x24ce3d084010f61 0x24d61d184a10685) (w 0x24de10f82290995 0xe32352c6f90d49 0x80c16b49398666 0x6fc164493b85ca)))))) (q (q (q (q (q (w 0x1b8c366493d8376 0x1be637c86c88d9b 0xe3249fc4d10a25 0x73440549418662) (w 0x1b2c37786129287 0x16fe2df86c8928b 0xe32364c331071d 0x239436f49478722)) (q (w 0xa9a36fc56b0b0a 0x8ea4a4c23b0c2a 0x1b9c2d3494b8c2a 0x6cc00085e7129b) (w 0x8160fe8205129f 0x15b24a8c48f0ad5 0x1bbc3654953881a 0x255e4a282a892ab))) (q (q (w 0x80c11d49598a46 0x16a42d3800092b7 0x16a647286bc8b4f 0x161a35ec0310719) (w 0x14ec292495d8a72 0x258637785fc92bf 0x80c3d846278c4e 0x18c10649638f92)) (q (w 0x259e13482d892cb 0x254a2dec5bd0c5d 0x73423f462f8572 0x119e0d7846692a7) (w 0xb544b4c6250dd5 0x16e62dc861692d7 0xe3a4b5c96b0b11 0x194267496d86ba)))) (q (q (q (w 0x221c11c496f80c6 0xe7c123850a92e3 0x25d627584c892e7 0x194a4bbc5390a45) (w 0x111c3f2465390fe 0x224c1ae887f8876 0x25ee47582a692f3 0x3a4bec2690a4d)) (q (w 0x23e415447818f02 0xfda47cc2b901da 0x123c1a1497f81fe 0x197437385e69303) (w 0x258436549838366 0x261621d87a48d97 0x1aaa4c3c43b1035 0x262e31589898d86))) (q (q (w 0xb522dcc5b90d2d 0x80c25f498d84d2 0x264637786a6931f 0x94c05949938c26) (w 0x143e28784f2932b 0x14424cbc5bd05a5 0x70c24349998942 0x1a9e4b086a69337)) (q (w 0x19724b0c4d10a21 0x267631d865d8dce 0x1fca326c6e70c99 0xd74212499f8a76) (w 0x268e269858a9343 0xfea4d2c3270719 0xf3c21249a7864a 0x26ae37186949353))))) (q (q (q (q (w 0xe1a4d6c32f071d 0xcc41fe49af864a 0x26ce30a82349363 0xfda4dac3a70a29) (w 0xa542ad49b7883a 0xaaa4dcc5730af6 0x15ca4ddc47d0b72 0x123c2bd49bd8a72)) (q (w 0x27061d38386937f 0x3a302c8d90c09 0x1854155472d8e5a 0x44a6863a8c2b) (w 0x99c4a7463b8626 0xbbc0b148d984be 0x6d4007494d80ea 0x259e3138966836b))) (q (q (w 0xab2460c8c10365 0x1a1436249b39366 0x270e1e783f88d8b 0xe844e2c35d070d) (w 0x118c3d483170f3e 0x12c42b949c7862a 0x111407781729393 0x273637785dc9397)) (q (w 0x1bde2cc86f70ad9 0x21cc22749cf8a76 0x274e47b86fa93a3 0x167c4eac599082a) (w 0xd4431d49d7886e 0xcdc24549d9868e 0x118c29749db867a 0x277e45d82d693bb)))) (q (q (q (w 0x278615488d702ed 0x12ea4f1c2550a25 0x127c28b49e589a6 0x27a60a0817293cf) (w 0x27a4338c9cd0ce1 0x18ea4e6c1410832 0x10624f5c3c30772 0x13d24f6c34f0262)) (q (w 0x27be28b8511044e 0x1aae35586c30ce9 0x1ca24f8c12f02e5 0x243a4f9c70502fe) (w 0x1b424fac38d0056 0x27de33b85210d0a 0xd642d986370ca1 0x1b1434149f98002))) (q (q (w 0x1b161e787a28d07 0x19aa4fdc25d0a65 0x14e44fd48cf919e 0x27f646b82a893f7) (w 0x13ac3d949ff82e6 0x28062d0859b0f5a 0x1212501c3970a09 0x6043a74a058946)) (q (w 0x28260c2872e940f 0xfbc2cc87010cd5 0x282e2f289e88e03 0x1bea506c6fb0b31) (w 0x1664376c6ed0dde 0xc4a507c5850df7 0xe409046458c8a 0x166446e86969423))))))) (q (q (q (q (q (q (w 0x1a5e3d6849108f2 0x230a46ec0cf0205 0x1bfc2cc4a138336 0x1ea250bc6c3142b) (w 0x66c22b46978d2e 0x286e0a0879a9433 0x19aa50ec8dd0a65 0x3f4380466b8d0a)) (q (w 0x1664376858a8e03 0x287e0cc84568ddb 0xb64510c5bd0e05 0x21ec4344a238b32) (w 0x186a513c7ad144b 0xaa4381861b8c72 0x3c415c8a298b32 0x28b617286ec9457))) (q (q (w 0x28be1fa803107f1 0xe1a518c391070d 0x1132519c38b005a 0x28de1c88a3590e6) (w 0xe3a51cc2af0ad5 0x26c64d883310052 0x113251dc2e505a9 0x28ca341c5050d06)) (q (w 0x186c1564a3d874e 0x290618a83f4947f 0x1414360ca170d81 0x290e07e83ec942f) (w 0x5ca522c1870e19 0x124423c4a4781fa 0x12140f5857a9493 0x18fc1894a4b894e)))) (q (q (q (w 0x29361cb8a348c7f 0x1cba527c49f0ae5 0xb62528c2b90336 0x26f42c24a538282) (w 0x3c07f8a08937b 0xd14265476d8eda 0xfc252bc1f914ab 0x50420c4a5981ee)) (q (w 0x190e321831294b7 0x14ba52ec4410b31 0x298629c8a5f88b2 0x14bc29b828f0ab9) (w 0x11fc0ef849c94c7 0xc0422b41df88f2 0x1cba533c51514cb 0x29a620683f901fe))) (q (q (w 0x1c324cec99d0625 0x29b60c38a6b84b2 0x166233bc6850ced 0x3f41544a219442) (w 0x289e51387a894df 0xb52538c1370f35 0x1a41b24a219442 0x1eb2539c4c9098e)) (q (w 0x1a5253ac7a91492 0x21c422846959222 0x274c20b487194ba 0xcbc1fa49118b32) (w 0x29760ce870c93a7 0xdf253bc08302e9 0xfec32b8a79862a 0x24bc37f80e70d86))))) (q (q (q (q (w 0x5d232bc0830b32 0x1d3a37fc0831206 0x1192481c41714e2 0x6b413a4465835e) (w 0x7560d481d484eb 0x832234c1af08d1 0x6b413b420d8356 0x9ce0d6827284ef)) (q (w 0x228a138c1ad04e1 0x68c10448a3835a 0x21a62d088688413 0x152a24cc46d0931) (w 0xc24191454b88e2 0xd6e185835a8647 0xd5a1acc30b06b1 0x68c10543578616))) (q (q (w 0x126e236849a8417 0x153224ec46d0939 0x11c42a4454d88e2 0x9b60d2826c8a93) (w 0x1392274c46f09d1 0xc341e644e588de 0xf2618683c8879b 0x7421e5c30d0795)) (q (w 0xc2419041d18342 0xc7e184831e8643 0x117222fc1a708bd 0x69c230445d834e) (w 0x228621d88a088c3 0x18ba49ac3271269 0x11044f4462f8b46 0x29ee21b841893d3)))) (q (q (q (w 0x27e24b2c1ab12c9 0x68c10249f98616 0x276618589d8840b 0x27aa53ec43713a1) (w 0x169434149eb861a 0x1bfe22386fe8d07 0x2352438c43b10e1 0x16c400048d5921a)) (q (w 0x16ce2d980008b63 0x22d5c5ab0001 0x16bc00045ad8b5a 0x862e080208003) (w 0x1622d7c5c700b1 0x179c0d940598b8a 0x17162f481b28b83 0x6ca2e3c5eb0365))) (q (q (w 0x17bc0d945e78bda 0xa1e30882868367 0xc4a2f4c63d0625 0x1c0c2cc43138c82) (w 0x175e37785d68b33 0x174a02cc6ef00b1 0x1b8c01045d38dc6 0xa1e37182868043)) (q (w 0x16ba2e6c6c30b99 0x1a142ec45af8d86 0x174631c85d08bb3 0x191a2f5c6e70d11) (w 0x1ba42d545ed8dce 0x171637485c48b57 0x1a7a2f4c6e90bd1 0x1b6c2d645ef8db6)))))) (q (q (q (q (q (w 0x171e36d85c68b5b 0x1a2a308c6db0c7d 0x1ae400046398d72 0x179e35c85e68003) (w 0x1982189c6b90625 0x19ec2d8463d8cf6 0x18fe33d86428b63 0x17e22e4c6370b91)) (q (w 0x18dc2d945f98c6e 0x6a60d4800e8b67 0x3a0dcc1b9001d 0x67c00741af835e) (w 0x6ae0d5800e833f 0x3a0d6c1ad001d 0x1e0c00741b7836e 0x19063c2800e8c6f))) (q (q (w 0x3a321c791001d 0x1d3400746478f1a 0x19ee3ca800e8cc3 0x3a342c789001d) (w 0x1c0e0400f8e16 0x2e00581c0800f 0x117a006c00d0381 0xc3c22e41c1861e)) (q (w 0x117e187846088bb 0x11720e0c46b0381 0x11ac22f445d88d6 0x11862228a4688bf) (w 0x29f2344c4411399 0x1114380468b8b3e 0x1ae62cf88708d3f 0x1c32361ca711221)))) (q (q (q (w 0xe1a36dc17b0cae 0x228c2bb46e3862a 0x1ba609b8a3a8dcf 0x1bbe00580070359) (w 0x1c061eb80d70a61 0x1422381c2e50f35 0xb3c25f470b8d82 0x1e0e33881748e9b)) (q (w 0x27b2307c5b10c1d 0xda23c2c8890cee 0x1e261c6838700ca 0x27943c6c9891429) (w 0x9c23c8c7ab0f5a 0x3d42d947958516 0x297a07ac17701f6 0x27d42454871876e))) (q (q (w 0x273622c89e4921b 0x28ee0e085b30d1d 0x5ca2d4c5a90b0d 0x16cc3314a478bca) (w 0x34003891a94bf 0xedc2994a7d8016 0x2a0615c86f694ff 0x272a541c07d02e9)) (q (w 0x654397874f0262 0x1bb2542c17b0336 0x1bb63d587ad09a6 0x1c2a543c49f13dd) (w 0x15c1ab470b89a6 0xc0428b4a89897a 0x1b0e1e086c29517 0x2762546c17f0dfd))))) (q (q (q (q (w 0x105c20c8a8f878e 0x13445394a91887e 0x19e44408a849527 0x2a5653883c1082e) (w 0x2a5e15f82c314f9 0x4c44e58671082d 0x272e0bd819b0e5e 0x1624374851f082d)) (q (w 0x283437588b911ee 0x1ba609b82e510de 0x162254cc4ed0a29 0x272c3a7451f8a3e) (w 0x131a4e5c3c1032a 0x9a44ff4a9b89a2 0x1cbc528879b01da 0x27fe538817b0336))) (q (q (w 0x2946267822309ed 0x178c5424a71898e 0x39c1fd4a9d9112 0x2a8618c89d8953f) (w 0x2a8e22c85390a41 0x1d3a350c63f0d41 0x12624ffc19513fe 0x246a2e2c5c50d3a)) (q (w 0x1f44464aa580ca 0x9a43cd488d87de 0x2a0629d8a80954f 0x25fe4bf81011235) (w 0x1c343a7812f14ed 0x2aa60bd819d032a 0x2aae27084df1181 0x1e6a556c4d30a09)))) (q (q (q (w 0xbfc2bd46e98dd2 0x16cc3258320955f 0x2204554879a9563 0xbfc2bb4ab38b32) (w 0x2ade1ae8a70956b 0x244255cc3b707f1 0x27dc20a4abb8262 0x2af601683fc93ef)) (q (w 0xc8a55fc48f0a21 0xedc1fa4ac18c92 0x1054562c3151587 0x12ec10a84e8958f) (w 0xbb453e4ac98982 0x2b364ce83ca9597 0x2752567c55314f9 0xdd422649d5869e))) (q (q (w 0x23dc45783eb082a 0x1bf450688890cd2 0xc8e00c832295a3 0x2b4e1cb837b10a6) (w 0x15a424cc1e50931 0x116c28e8ad58dee 0x1acc56486fd0dc2 0xef42f486110d3a)) (q (w 0x28344c8834f13aa 0x1a7612c85148a3b 0xe441cc8a6b0a29 0x105a56bc44d1593) (w 0xf045684a1b9436 0x642d9864a95b3 0x2b4c1e3805315b7 0x12fc20c885306f6)))))))) (q (q (q (q (q (q (q (w 0x264447b834f13aa 0xe5c4448659141a 0xf1c0268ada95bb 0x1064429837b15a6) (w 0x5e2569c397082a 0x2764047837d003a 0x117429083c70826 0x2b4c1a3863f0d1a)) (q (w 0x14142b1849115ba 0x10043b5879d0f4e 0x1b342cc8881080e 0x196450688f70dfa) (w 0xe5c43786bb1112 0x2b76564845095b7 0x10641bd816708a1 0x222447b8659115e))) (q (q (w 0x105256fc34f141a 0x7dc0934ae1876e 0x2b962da86b695c7 0x2b5e44488af15ad) (w 0x1472573c25114f9 0x15aa28ec44d0726 0x2ba624b850b03c2 0x148c2b5849108b9)) (q (w 0x2ba40d9827d0502 0x138426f863f0d1a 0x24c420385850b12 0x293436686e111ca) (w 0x14ec37e8a0d142a 0x134c2c24aeb872e 0x239429d8aeb15db 0x2b0c2904aef941a)))) (q (q (q (w 0x158c3d4845d0656 0x139c10c850b0922 0x184431f86b30d1a 0x214a578c79d0f4e) (w 0xe5c5788347158e 0x2b7c3d88933080e 0x1bf436686770cb2 0x1e9c3ce876b15de)) (q (w 0x293456d83971112 0x2b1e3d88a151262 0xfec1fa80d107b5 0x119c577c32b15b7) (w 0x24cc3d984eb14e6 0xc1c2478a3895e3 0x134416d8a6d0a26 0x2bc429d85850b12))) (q (q (w 0x239437e86e10a36 0x2b7251cc7b1141a 0x86c2724af189d6 0x14ec272c5850b12) (w 0x18443598af10f66 0x1e9c51c84510726 0x23943d683730f3a 0x1eac3d88407141a)) (q (w 0x5d400a8a909473 0x62c3a78131148e 0x5ec22883990e1a 0x120a548c76b0f4e) (w 0x16ca578c32b0942 0xc5409f837f011e 0x19643b5879d07ea 0x222433b834f0832))))) (q (q (q (q (w 0x19144ea83c7076e 0x2a4451c8adf0726 0x24cc203840d0e5e 0x2b1c208879d0f4e) (w 0x222445786770bc6 0x13ac56b4a398f62 0x123c4b04a918f66 0x2a4429d85690b0a)) (q (w 0x283447286fd0dc2 0x2224457844d0722 0x79426d81b292c3 0x15a42c285890502) (w 0xef429d89cf0c7e 0x25843d589d50a3a 0x239451c844d0726 0x1bf450688af0dc2))) (q (q (w 0x1dac3ce87a71112 0x147656387ad0f62 0x148a4b0c02f03a9 0xcac2414a3988ba) (w 0x12443d484631523 0x24c43d58505091e 0x13441cb8a1515be 0xfd41db8a1a958f)) (q (w 0x11642318697062a 0x2b7c3d58a0d11ee 0x1eac53987ad072e 0xe5c208837315be) (w 0x1ebc49987ad158e 0x29ca563c7b10a3a 0x197c1e54af388c6 0xe4c20c83130276)))) (q (q (q (w 0x27545068adf11ee 0x2b7e3ce87a7069e 0x29f257ac46315e1 0x29b418382c1057a) (w 0x30c1e54af782f6 0xdd44eb8a7b15f3 0x197c346845f08f2 0x11441c983130c7e)) (q (w 0x162c2b182db15ee 0x23dc47288af0b0a 0x1bf450688891356 0x13b4268879d0f4e) (w 0x2bd43d484eb0f66 0x10343978adf0f56 0x2b7e3d78401080e 0x2bde19c83370a21))) (q (q (w 0x22bc56e8a6d1255 0x24cc5638adf1112 0x832563c7b10a3a 0x2be420a4add843a) (w 0xc8c1bc4adf94f6 0x2932191cac906f6 0x96428b4ac9958e 0x11e457dc48f15f3)) (q (w 0x1a3456f845f06ea 0xc4c31f870d0cbe 0x15141c883930732 0x23944578585089a) (w 0x283444489ab11ee 0x2bd43d987a90dfa 0x1e743d384b509d6 0x2b7e26883e50f5e)))))) (q (q (q (q (q (w 0x1ea423a816706fd 0x2b341ef856915e2 0x113406184590726 0x196445784190976) (w 0x274437088f71322 0x275437e8a0d1112 0x134456f87ab069e 0x2b5c1f2879d0f4e)) (q (w 0x14745638ac90f5a 0x118c53144758f62 0x1064026837e95af 0x11fc00d89d90b4e) (w 0x23a4346845f07de 0x22bc22683930c7e 0x19a44d588f70cb2 0xf0c37e8a0d1112))) (q (q (w 0x2b7e18b8ad10772 0x12d42758ad70f52 0x1ebc3b5879d0f4e 0xedc56487ad0a3a) (w 0x2b1c23a87a115a2 0xfbc00a837e9593 0xe4c4f58afd8632 0x106425f844d00a6)) (q (w 0x23dc4c88659115e 0x1bf450688890cd2 0x134456487ab069e 0x1e84568876b0f4e) (w 0x1ea2564cac708ea 0x12d45398adf08c6 0xdcc3b5879d0f4e 0x70256fc7af0822)))) (q (q (q (w 0x14c1bf84c1062e 0x1a3457e85a7009a 0x11341c9863f11d2 0x264432c88af0832) (w 0x2834444866911ee 0x2b7c3d5834f0dfa 0x2b441e183b91592 0x1e743d384750f42)) (q (w 0x11d6563851d0ed6 0x152a28ec463098d 0x2b1e2b4856f0506 0xfba564c5530a61) (w 0x542d94ad181fa 0x2b7e1be837900a2 0xfac1f780bf0799 0x2bfe250886695fb))) (q (q (w 0xdd457f84bb0f55 0x19740e08afd062a 0x1e9c31f88e90d1a 0x1ebc26887a90f3a) (w 0x1bf43708ad486eb 0x2bf64ce8afc95ab 0x15b2580c79d0f4e 0x246a24cc5690932)) (q (w 0xedc2974b03828e 0x148406283c8960b 0xbac0054b078a46 0xde4028835a9613) (w 0x96428c4b0b86fa 0x1db40808a08961b 0x28261e8891a8edb 0x1aca587c31507f5))))) (q (q (q (q (w 0x96418345ef8bde 0x162415782db1623 0x273e4e7853b1627 0x1ecc503c42b140d) (w 0xe6438689cf162b 0x2394457817b089a 0x1ec4506888913a2 0x29343d684750f46)) (q (w 0xa040f285c4939f 0x16242b4856d0436 0x1ec43b587a70b0a 0xc542a28b008b8b) (w 0x1e843d88aff0b8a 0x17163d687a90f5e 0x1a8c26d82810b69 0x16142c4856903ca))) (q (q (w 0x1bf437086f715aa 0x1a7256aca0d11ca 0x1eac56a854506ea 0x1ec43b587a70b8a) (w 0x29343d687a108ea 0x1bf43708669139e 0xe4450688e51322 0x11341cc870d0726)) (q (w 0x1bda1bac889115e 0x5ec50688e51626 0x17142a28afc8b8b 0x1e743d38375062e) (w 0x1eb43d084750f62 0x19a44e889cf149a 0xe6438683930dfa 0xdd644488af089a)))) (q (q (q (w 0x2c5234ecafb0ad1 0x11d43d189d106ea 0x27bc24083f486eb 0x10d2240c3cf15ea) (w 0x273e1b189a90292 0x120423283f90eda 0x14ec3d783cf0a5e 0x11242bf85c50a72)) (q (w 0x22bc226839113a2 0xcac1fa44819112 0x1c342408b148b8b 0x2744457844d0732) (w 0x1ec452687ad1112 0xdd623a87a306ea 0x1e6c172826912d5 0x109409581490e9e))) (q (q (w 0x29a4517891b06c6 0x16fc58344818a76 0x1ad432e845d09ca 0x139631f88e90d1a) (w 0xd0c22883b11489 0x7543688045115e 0x1164447848b0a42 0xe4c578832b0942)) (q (w 0x12d424083b709ca 0x101c200879d0f4e 0x13e4206872f0f46 0xc8a272c4730a76) (w 0x192432e8b07096e 0x134426c85e911d2 0x1b3447286590b0a 0x1eac37e8a0d1112))))))) (q (q (q (q (q (q (w 0x1e743d3847309ca 0x1ebc29d84070802 0x131c20e84808647 0x120629d858509a2) (w 0x116c26c899d160d 0x23942c284810f56 0x119c37e8a0d0d9a 0x1ebc29d83230f52)) (q (w 0x10043d1879d0f4e 0x9745144323880e 0x13662328a628903 0x28bc48d89cf0b8a) (w 0x15fc19183cf14d2 0x11d43d189330892 0x752191c7b106ea 0x223c24584e583d2))) (q (q (w 0x13ac19584a11256 0x2bdc4bf83f68cbb 0x119c2638363083a 0x297a32ec4eb0cba) (w 0x14842918b07018a 0x11fc0248563039e 0x28bc18a891b08f2 0x1dac3ce8a6907ea)) (q (w 0x12ea4b5c4070802 0x19142e0834909ba 0x72402485b30b4e 0xfec080891b04d6) (w 0x11e423d83150636 0x148429385630a7e 0x1e9c4b583b707a2 0x1e8c203876b0f3a)))) (q (q (q (w 0x1ea422d840d0e5e 0x1b344c88af10637 0x11a437e8a0d1356 0x24cc3d7865d0f56) (w 0x1ec41ba840d0e5e 0xc8c3d984750f46 0x20c535851889bb 0x604297892f0b1a)) (q (w 0xcac3a788a508ca 0x10ac07383370672 0x13741e783f907ea 0x1e8c49983230f66) (w 0x2c52191c37508ea 0x1e743d384b515d6 0x1ec423a87a30ed6 0xe5c44488af08a2))) (q (q (w 0x13763d783230f5a 0x149232ec53b15d9 0x39c5538a290ace 0x17141db832b07f6) (w 0x1bf436683751266 0x1eac18d87b10f5e 0x11d449987af09ba 0x1b344d587b106ea)) (q (w 0xc6e50689910dfa 0x1d3c26ec1491351 0xc544298181068a 0xf3c1fc83f50eda) (w 0x196445784510636 0xc8c3d683971112 0xdd423a87a31266 0x118c528851c8637))))) (q (q (q (q (w 0xdd614782708647 0x121223ac5390a61 0xfea429c48d0672 0x2bdc1fa497f866a) (w 0x139c1888ac6933b 0xa0c2da86b70db2 0x21a42b7821903c2 0x19fc49886e10a16)) (q (w 0x124422686830d02 0x2676275899c8d03 0x246a526c5290b29 0x29ca528c10101fe) (w 0x1bec2c44a4d949a 0x14ec214874f05ca 0x1ebc18d87a50f62 0xf04134852494d3))) (q (q (w 0x1b3453487a314d7 0x1ebc29d87a10dfa 0x29a63cd87b10f66 0x115a553c4fd0ad5) (w 0xeb42cc88811552 0x2aa63cd831b0f4a 0x5e416b80890411 0x1a5a56ac0fd025e)) (q (w 0x2b52575c7a9062e 0x137c2a286450bf2 0x23942c5858909c2 0x166450688810b7a) (w 0x2aa43d686ed096a 0x1e9c214874f05ca 0x1e843d987b10f3a 0x2b5618d87a50f36)))) (q (q (q (w 0xc8c56b834515c1 0x83c0ec85b495c3 0x134427b889b0a0e 0x117c23e868f14e6) (w 0x2bac18b849108b2 0x1e9c25a8ae10f52 0x1ecc3d883730ed6 0x29a428d879b0f42)) (q (w 0x1bf44d58ad50f46 0x24c450688e511ee 0x226e55487ad142a 0xd3c269874d0831) (w 0x1ecc44d87ab0dda 0x23dc56a87a30f36 0x2aa43d68a0d1322 0x226e07d89d88e9b))) (q (q (w 0x105c1f884150276 0x1cbc2028a8094d3 0x2a063d984570336 0x1ea2554c5eb0381) (w 0xc5c3d58ad590ce 0x20c1bd837d069e 0xebc19e83370e1a 0x198c1e64ae18722)) (q (w 0xc8c20e8ad695db 0x2bde26f850495eb 0xcdc56d4395872a 0x2bf625089ee95f7) (w 0x149257fc0e71571 0x27fc3d14b07876e 0xfec494896093ff 0x2c4e250832b0916)))))) (q (q (q (q (q (w 0x2c5621487030e9d 0x23942c4831b0f4a 0x1ebc3d8853b141a 0x2bec22b4b178f66) (w 0x2c5c21981951633 0x2c5e18d87a50e9a 0x1e8c50688f71435 0xfd41db83cf1637)) (q (w 0x1d3458b8457066e 0x24ba58ec31b0f4a 0xf3c1fc8b1f81ce 0x67438680830866) (w 0x2c5c58e817b032a 0x1d3618d87a50e9a 0x1e8c3618b190f41 0x1d3421684270e9e))) (q (q (w 0x1b0e3d7831b0f4a 0x229453984a108cd 0x3ac4ec4b1789d6 0x10640b983bd078e) (w 0x6643978131082e 0x3ae0bd876b0f4e 0x1d34361842713fd 0x1ec43d7831b0f4a)) (q (w 0xc6c45987a4878f 0xd1c35884e68d87 0xc5c22f83790bd6 0x1d342bf87b115d6) (w 0x27fe3d483c70a36 0x27fc3d08ac31635 0x1244282850b0432 0x1e143d588670f52)))) (q (q (q (w 0x115c1c8833d066e 0x1e8c216874f0f62 0xc6c3d283c7084e 0x285449888b10e9a) (w 0x16521e3c6c30f5a 0x31c07246c3959e 0x1e8a3c2c1270252 0x2a743d049ff953a)) (q (w 0x291c44d8418953b 0x2aec09883b90786 0x1dac3d38a0d11ee 0x1e8c216874f02f6) (w 0xc6c3d283c7084e 0x2bfc20b489b8e9a 0x283447b8131148e 0x1e8c216874f02f6))) (q (q (w 0xc6c3d283c7084e 0xc6e44d87a10e9a 0xf1e585864d11d1 0x126a2ddc5bb1111) (w 0xcc0ea46a18d42 0x1cba019c4850906 0xcac1fd474d858a 0x2aee15785769137)) (q (w 0x12ac2b9858d1619 0xe5c1cc87ad0e1a 0x22bc18d84510722 0x292c0194acf9112) (w 0x2c3612c851295d7 0x26e252cc3c514b1 0x12942414b1d8956 0x2a462528a909643))))) (q (q (q (q (w 0xc6a591c3ff0899 0x57c0944b25963a 0x2ca625289b8964f 0x2cae070855b0aed) (w 0x1cbc02082c50252 0x61c0c2874f0e1a 0x22bc228817b0302 0x2c943d683971112)) (q (w 0x29f2596c7a50636 0x2a8c2b94b2f83de 0x2cc6162857a9547 0x10ac3a78181159d) (w 0x2b3e3d287a3165a 0xfd2596c48f1661 0x78c3504a099412 0x169a350c5050a12))) (q (q (w 0x24bc52380c10112 0x2cd60f581d49667 0x2cde1fd8489005e 0x123c25585050f59) (w 0x2cee19e89b89673 0x194252ec39b14b9 0x2c2c044808f0b66 0x296618b8a5906fa)) (q (w 0xfec07389f10f35 0xe5452e8a590f42 0x123c19c87ad02f6 0x2cec4dc8b1d08ae) (w 0x1d3c3d9876b0f3a 0x178c43786bb0852 0x1ebc444866b0cb2 0x2b3c3d18b290f52)))) (q (q (q (w 0x2ce252cc4b50636 0x115c3d68a5d09a6 0x1eac59d89b9163a 0x2b3c43786bb0f66) (w 0x148252cca590636 0x296252ec6fd0d9a 0x29663d18acf084e 0x2762567c48f0905)) (q (w 0x29a420b83190276 0x22244eb866b0cee 0xffc1e0876b0f4e 0x1ebc52c87b315b2) (w 0x2bbc3d04a698f4a 0x29642088a691673 0x14141a28a9a94d3 0x15ec0a0848f14f6))) (q (q (w 0x61439782c50f36 0x2c943d6839708a2 0x1aec33b8a6908ce 0x1e9443788890cfa) (w 0xfc2534c31b14b2 0x1eb418c839715be 0x14e40608a4f13b2 0x11cc22e85210a4e)) (q (w 0x1a3432283c10ed6 0x1e743d383470c7e 0x2c96247847c95bf 0x29522adc2990ab5) (w 0x29f44fb8a55843a 0x14e42aa81ef08b2 0x293c289857b15d6 0x27de1e084eb093e))))))))) (q (q (q (q (q (q (q (q (w 0x105c20a83ff15bd 0x19ac33b86cd15b2 0xf0444486fd0cb2 0x12d43d78a590636) (w 0x2a5c2bd4ad98f4a 0x1e842088aee95bf 0x15ea56cca5915b2 0xfc0934b3d8586)) (q (w 0x2d062aa8a7c967f 0x2b7a5a1c4eb14e5 0x13442778505091e 0x1eb41cb8a73168b) (w 0xdcc20884671686 0x2b6452c886f0d76 0x29a618d87a514d2 0x276256ccb290635))) (q (q (w 0x6c54d85850a82 0xc5c1f8847d017a 0xd1456c87a908ce 0x19dc4d58417082a) (w 0x222437e86eb0cd6 0x1e9c4dc848f10de 0xf043d9831b0ed6 0x131a4ecca590f5e)) (q (w 0xce456d4a9b88ce 0x26e45a3ca590822 0x276618d89d90f42 0x19dc1e0842d1205) (w 0x29a43d78a591112 0x2d1c3d0490393b2 0xeb44524b479206 0x1c341cd86569693)))) (q (q (q (w 0x10b40bd874f01d6 0x178c33b8afb08ae 0x1ebc52c84111112 0x2d243d689030f42) (w 0x3ae53489d9168e 0x1eb44ea83c115a5 0x1dac3ce8473093e 0x19643d2834f0636)) (q (w 0x3ac3d588890cee 0x275232bc7af14b2 0xc5418b87a11586 0x195c3d4845b08f2) (w 0x1eac3d786fd1356 0x195e2478a5901d6 0x14e4481c2690a45 0x2ce24ecc79b0ae6))) (q (q (w 0x1ebc20889d50782 0x29a652c80eb0f56 0x14e429182d10f35 0x264420c84c10ae6) (w 0x1bf450686770d9a 0x29a43d4845b1112 0xd3c3d7831b0cae 0x195e52c80eb0f56)) (q (w 0xc5418b8adb0f41 0x2b0c55f84789587 0x26441d684bb09a2 0x1bf450687911356) (w 0x1ecc56c87a908b6 0x1eac1a787af0822 0x195e32b8a5901d6 0x8540ef85ef09d1))))) (q (q (q (q (w 0x12ec260836f09f6 0x26ac4c8837908f2 0x222437e8a0d0cb2 0x29a43d4845b1586) (w 0x1eac1a786570afe 0xc6c2af87a701d6 0x3ae3d78a590822 0x113a0efc3bd151d)) (q (w 0xe4428a43bd830a 0x17be227844d14da 0x1c3232bc33907e9 0xe441cc851504a2) (w 0x29a61e7865694b3 0x29f2547c4d10b29 0x5ca148c29105e2 0xe5c5564ac381da))) (q (q (w 0x2b66208842e95a7 0x146438681ef15cd 0x1d320f7c3910732 0x2ccc474474d8806) (w 0xaac1c98409039e 0x113c228872f0552 0x17143b68a510f52 0x1dac3ce87a7139e)) (q (w 0xfe407386fd0b6e 0x29a42bd82af079e 0x21bc33e8ad90f46 0x102618d80eb0f4a) (w 0xcac23284810a6d 0x29a42bd82af0812 0xf3c1fa83f901ce 0x3ac56c87a30636)))) (q (q (q (w 0xc5c25287a88813 0x2c8c308864f1616 0x12ac3d68397072a 0xc6c3ce87a7096a) (w 0x19f456c87b30f4a 0x222432c886f0d76 0x120624784090f42 0x14bc1db874d07d5)) (q (w 0x3ac3d2831b0aee 0x29641bc4ae7862e 0x161453e84d1096e 0x11e457385390aa2) (w 0x12b43d48465062e 0x1eac56987ad093e 0x3ac18d848f0902 0x1bac35d87b30f4a))) (q (q (w 0x2224335865910de 0x10243d086fd1356 0xc5418b8ad48903 0x161426f83c694b3) (w 0xe5c59185730a72 0x1e9418d879d0f4e 0x1bac33e8ad90f66 0x12d4444865910de)) (q (w 0x10243d0848114b2 0x295454b43c781d6 0x1444289839106f2 0x15ec29c858509a2) (w 0x29641e387ad0ae6 0x1bac07587b30636 0x1e84444865910de 0x26f21bcc4810812)))))) (q (q (q (q (q (w 0x1bac3d9831b09a6 0xde43d5848110de 0x7bc3a6844c86f3 0x14e42a8858509a2) (w 0xde43d685730af6 0x1bac20487a10902 0xc6c075886f0cfa 0x2ca0f7c7b30f4a)) (q (w 0x13b4597437980ee 0x2a3a1e3c5110a2e 0x102635d85050522 0x27243d2839710de) (w 0x153c2b9848f0aee 0x120618d81ef01d6 0xa444dec4f10b29 0x12043d68a55952e))) (q (q (w 0x7bc2a785771392 0x14ba0f7c31b01d6 0x2acc22b44818e02 0x10ca380c1ef067a) (w 0x115a52cc4570326 0xe6c3868a8f833a 0x2a462318a909567 0xdcc1fa852914e5)) (q (w 0x21bc375858509a2 0x115a569c0eb0a72 0x2b4c19b8a590db6 0x1bac2c284d30f56) (w 0x1c042b9853910de 0x1b6e3d9831b03de 0x1e845428ae108ad 0x22242f186590db6)))) (q (q (q (w 0x1b6e07581ef0f46 0x21bc3758b150b11 0x15cc29c87b30db6 0x1b6e18d81ef0e02) (w 0x7bc36d83911565 0x15441e389ee8db7 0xeb425585730af6 0x7bc07586db0f5a)) (q (w 0x2ad422b46db8636 0x153c380c573067a 0x1b6c0f7831b01d6 0x7be1a286e281d7) (w 0x2b4218dc5390ae9 0x4ac0ba46db862a 0x19941f583b7084a 0x113c343867d1102))) (q (q (w 0xcbc24146e380fa 0x10541c881ee94b3 0x19ac33b844d07d6 0x1e7c43788890cfa) (w 0x2b461e08ab381d6 0x832569c14114f5 0x116c23c4ad58446 0xe1c46283150f52)) (q (w 0xcc443e83fa95b3 0x2b8619283f490fb 0xd1420a8ae7876e 0x19dc075879f135e) (w 0x2c2e2088afb1112 0x29562bb89c914a9 0x2c5604c80971235 0x2c8e474864d06b1))))) (q (q (q (q (w 0xe1c18a816507e1 0x2cce1628576965f 0x1ecc2c28b398a72 0x131c2478aa2968f) (w 0x2a6a551cb450a0a 0x2a8c3d689f709d6 0x2c8c1b6836b168e 0xf043ce87a7096a)) (q (w 0x27de02a83450f5e 0xe2c597807d01e9 0x3ac3cf876b0f3a 0x127c55687ac81eb) (w 0x11e254dcaeb091e 0x15cc2d3848f063a 0x148429385390182 0x9fc2a64aa388b6))) (q (q (w 0x1eb2556c5210a4e 0x2ab425b86a10746 0xe4455187a91536 0x191418986d501ea) (w 0x1eac234834b11d2 0x1dac3ce87a713ee 0xffc2af80eb0f3e 0x178c43786eb0d76)) (q (w 0x1bf436689ab0cd6 0xd1456884030e5e 0x19dc20a841700aa 0x3d63d783c11112) (w 0xef2350cb390a41 0x13bc2ca43bd8806 0xa4654b829113ef 0x1e8254dc4a51661)))) (q (q (q (w 0x3d63d28b0b01ea 0x1c340c3886d08a1 0xe3c1c8807d162a 0x3ac3cf835d070e) (w 0xc9c1c34aa381ce 0x2cd2585c35d155b 0x12941c7857b0056 0xd74585832713b6)) (q (w 0x3d43d180eb0f3e 0x11a42528aea9617 0x25941c54b0b9616 0x163419e857292cb) (w 0x88c4b28b2f9676 0x2cd61ae84c7099e 0x11e41af83151411 0x282643e845b15b2))) (q (q (w 0x15cc29c8ae70a41 0x1eac22d8a09091e 0x9ac2d94ad98f5e 0x1db432585270092) (w 0xfd41fd831f076e 0x11e423d8315003e 0x192e3d0876b0f3a 0x1144325848f13b1)) (q (w 0x27641c88ad893b3 0x1bf433e89ab0d9a 0x2cd43d5845b10de 0x1e8c075879f0f42) (w 0x16344dc49d98f5e 0x131c1c383390ae6 0x131c597846706ba 0x5e256cc46706ba))))))) (q (q (q (q (q (q (w 0xfa432285b300a6 0x14e429083bb078a 0x12ac3d684d51666 0xd1403e84bb0982) (w 0xc5418e8387071a 0x1e743d3848f08f2 0x116c075879f0ed6 0x1b344d588890bc6)) (q (w 0x1cbc50689910dfa 0x2cc4437867d077a 0x21bc33e83bd0e5e 0x276456c87af0f56) (w 0x1e7c3d187a908ce 0x2cb423c43bd81d6 0x61439786a107ce 0xef41c88451089a))) (q (q (w 0x1bf433e89ab0d9a 0x2b643d5845b10de 0x2c2c3d4846713b2 0x3ac3cf80f50f46) (w 0xe3207ac7af0f4a 0xcbc462887d154a 0x1a8602a8b22877b 0x5da4ecc12b1505)) (q (w 0x3441fd4a8381ce 0xef64e9832f077a 0x2b463d0893315a1 0xfea541c07d1505) (w 0xc9456d4ad98eda 0x133c031838a95cf 0x2b9c3cf4b0b86c2 0x1e8c5688b2f81d6)))) (q (q (q (w 0x2b463d780f50f4a 0x2a8a599c35d135d 0xcbc4e983fb07a2 0x2a8a59ac0eb0f3e) (w 0xc9444e83f501a2 0x2a8e075879f1666 0x2ab60758aad0f3d 0x14ec5138b33946e)) (q (w 0xfa40bb4b398f5e 0x61c3718a4300fa 0xc9c1d2838f0e1a 0x1a1c33e88810cca) (w 0x1e845568391089a 0x3ac3cf835d1266 0x1b8a1f4c7a501ea 0xe1c1c583150302))) (q (q (w 0x10ac341874f0722 0x119c24884c709a2 0x2ce43d983e90f52 0x1eb455187a11266) (w 0xd7407a87b10f4a 0xfa6075879f15a2 0x2592371cb350f49 0x2914228496586ba)) (q (w 0x22bc4b283910756 0x1ecc29d85850de6 0x133c26884ed09d6 0x1e943718467098e) (w 0xd743d780f50f62 0xfa4075879f15a2 0x1e7c1ae8b328dc7 0x1a74386496581d6))))) (q (q (q (q (w 0x11342278391030e 0x1bcc37888af0dc2 0x13ac3d9853b0b0a 0x259423384c709a2) (w 0xd741f486e31266 0x3d43d887a515a2 0xfa6075879f0f5e 0x10341fd8a510e5d)) (q (w 0x1b8e01581d48d3b 0x1234379c1ed071a 0xfa42348a59065e 0x296419e80eb0f3e) (w 0x3ac3cf83e908d2 0x1234379848292cb 0x222433586db0de7 0x17ba36dc0eb0f3e))) (q (q (w 0x1b6c3d045ef89a2 0x14ec2c446db88d2 0x24cc51b86da94b3 0xfa407a87a512ca) (w 0x7c324831e8db7 0xe7429e847b0bd2 0x1eb434b8a270922 0x1ea4075879d0f4e)) (q (w 0xff24b2c6fd1356 0x19420a876d076e 0x1db61c3838d068a 0x11e42478a6d0a2d) (w 0xd7c56c4a37862a 0x259451b8aa3870e 0x3ac3cf89d1089a 0x26ac437867d08b6)))) (q (q (q (w 0xf943d887a90dfa 0x14842b18a0892cb 0x10444b2896b076e 0x116c075879f165e) (w 0x1ea437e86cd1356 0x29124b2c7af0f62 0x192c24887ad0756 0xf944b2839108a2)) (q (w 0x19f422d80eb0f3e 0x1bf436689ab10de 0x192e3d787b10f52 0x135c28382110979) (w 0x11ec31f81db0366 0xe7429e853f0ade 0x1e9c3d68a270922 0x1aec22d876b0f3a))) (q (q (w 0x1bf44d5886f0dba 0x25963d48a0d1322 0xe1c1a285ef0975 0x17be22683910f56) (w 0x12f41b580570c75 0x123c28884d10976 0x11e41dd83c50036 0xc5423f83eb07de)) (q (w 0x11341c889650bde 0x1e9c32587a11266 0x3ac3cf876b0f3a 0x19ac437867d08b6) (w 0x264437e89ab1112 0x1eac3d887a9141a 0x17a4324401b8f5e 0xfa436d801a80af)))))) (q (q (q (q (q (w 0x2b2a00dc0f50f4a 0x72423d40f585e2 0x3f40bb41c9892a 0x17be1a2838a87d3) (w 0xc943b6463b962a 0x1b6e1928aa28c97 0x259619384a510cd 0x1d3c06f8b150719)) (q (w 0x2cc40c081290672 0x25ae020817b058a 0x1c3422781850e5e 0x11341c887ad073e) (w 0x3ac3cf87a510e6 0x279443884149413 0x16d4351849a946f 0x141428481e3042e))) (q (q (w 0x1b5c2a44aa3850a 0x28243d84aad8c7e 0x25ae1d2896a9413 0x153c2bb89c90521) (w 0x19f43378a1a8523 0x1b164e983b70d8a 0x61c1de83a50e19 0x11341c883bc9437)) (q (w 0x1e94075879f10e6 0x2b5c1db8ab29597 0x3ec1f74ad18f42 0xe1c2d980fb862a) (w 0x191451b834506aa 0x16141c8839d0a72 0x19ac33b8991089a 0xee41e1867d0dd6)))) (q (q (q (w 0x2acc4378889141a 0x1e9c56887ab09a6 0x1ecc3d6876b0f3a 0xf0e3d080eb0f3e) (w 0x1e4251bc35d0645 0x17ac32681c11512 0x16141ce854511d2 0x19f43758991089a)) (q (w 0x1eac269886f141a 0x2b2c1e187a3146e 0x1e7c3ce87a708e6 0x157c3d6851b01d6) (w 0x1e9400d8a090f66 0x11341c8864a8787 0x21bc444867d0cee 0x1936075879f0d16))) (q (q (w 0x10944e78b030869 0x10d61e7835d1362 0x11942978539144d 0x19343d183cf086a) (w 0x28243d980eb0f3e 0x19361e187a50036 0x6cc2c582170a0d 0x11ec31f81db1556)) (q (w 0x11342b78459073a 0x1b7437589ab0a5e 0x14e42a3867d0d76 0x21bc37e83b70772) (w 0x1e743d38ab3144e 0x1eb43d484910ed6 0xe1c18a8b008f23 0x19ac2268391073a))))) (q (q (q (q (w 0x21bc44485450cfa 0x1e8c1ae87ad144e 0x2c524e7c0eb0f3e 0x146c4e74a3787aa) (w 0x85c0f085b4939f 0xe7432285070ade 0x151c2a286bb0dba 0x289c43786ed0d06)) (q (w 0x1e444e787ab09a6 0x1ea4248864d0f42 0x1e743d387b30786 0x1eb400d87a50ed6) (w 0xc9c43343c39412 0x120429c8569091e 0x3ac3cf867f0dc2 0x1bca326c4630822))) (q (q (w 0x19342268391064e 0x1936075879f08c6 0xd541c380fb13d5 0x2b1c27d84bb068a) (w 0xc4c2f586d50382 0x11341c8839d11d2 0x19f436e866b1322 0x21bc4448a0d0772)) (q (w 0x1e9c32687ab1566 0x1eb428d876b0f3a 0x3ac3cf84730afe 0x123c24540fb8f42) (w 0x21cc503844e8773 0x2b2c07d84bb8f46 0x6c1e18a090f4a 0x1164582841681f7)))) (q (q (q (w 0x1db418a86970282 0x289c44485390cee 0x113c22683910f36 0x1936075879f10e6) (w 0xd7418a8a310d01 0x11642328a75096a 0x1b8443485390a5e 0x1e9c33e867f0d22)) (q (w 0x1ea43d6851b0ed6 0x11341c886da8d03 0xf3c2bf8681089e 0x3ac3cf864d0f46) (w 0x222433b84188c9b 0xe1c1a2879b0282 0x1a5a340c0eb0f3e 0x2acc1db8a2714c2))) (q (q (w 0x11341c88681062a 0x12ec32687a110e6 0x1e9450483c301f6 0xe7455640fb8036) (w 0xf0e2c28aa3050a 0xef41c88a1b08a1 0x1aec37583c2877b 0x1eac26986ed10de)) (q (w 0x1dac3ce87a712ca 0xffc23987ad0a36 0x1ecc43983bd0f42 0xf0e075879f0f62) (w 0x12ee14283e11559 0x246c326c3610715 0x21f43868681962a 0x1612341c391073e)))))))) (q (q (q (q (q (q (q (w 0x192a25dc58b0976 0x1a0c2288a45074a 0x222433b8ae107a6 0x1e7c3d084350f46) (w 0x1eb400d87a501d6 0xd744eb87a2886b 0xc541f38387068a 0x13ec346845f08f2)) (q (w 0xe441ce84bb0c7e 0xffc25a879d0f4e 0x61c4b5870c8c97 0x1bac4d5864b08a2) (w 0x1eb428d886f0dfa 0x3ac3cf87a90f62 0x21cc21a84030e5e 0x6c07d87b30786))) (q (q (w 0x85c2f344358f4a 0x141428486d50926 0xf84142839d0a92 0x1aec37585850976) (w 0x1eac269886f0dda 0x1ecc1e187a9086a 0x1e943b5879d0f4e 0x3ec3d6801b0a36)) (q (w 0x1ec400d82910787 0x1e7c36283bc8523 0xef600d87a501d6 0xef43d0874d0aed) (w 0xf0c2a780fb0f4a 0x1e8a1dec7b10036 0xe241a2841d082a 0x19dc1cf870d162a)))) (q (q (q (w 0x1e7c43788890812 0xedc2a787ad01d6 0xcf4297853101ae 0xa441de84650672) (w 0x15dc2b989c9091e 0x1e943d883c30a9e 0x158c28242918036 0x1bec43785850d76)) (q (w 0xedc58d43bd89a6 0x24cc19789d3109e 0xf0e075879f0abe 0x105c20a836d0d41) (w 0x222435d86770a0a 0xf4c3d1868310de 0x12d457083b7079e 0x3ac3cf879d0f4e))) (q (q (w 0x7c18f44098922 0x105425b869708f6 0x17a43248ae1076e 0x1e743d3850509aa) (w 0x1aec3d687a90922 0x26ac444867710de 0x10d6075879f0dfa 0x11f40bb81cf0129)) (q (w 0x39c52883150092 0x105204ac3f907ea 0x2541db83d30c76 0xe7438686450b92) (w 0x10d41c8844b073e 0x1244200879d0f4e 0x101c3d484090f56 0x222433b85e30f5a))))) (q (q (q (q (w 0x103439786fd1356 0x3ac3cf855f1266 0xc9442740958786 0x73c04a87a2839f) (w 0x3ec148855f1266 0x6c3d280eb0f3e 0x3ee1d58af8812b 0xa461d184ab13dd)) (q (w 0xfe21e1c3a3135d 0x15441e3440987a6 0xf1e25585730af6 0xa44075879f0746) (w 0x25400d80eb0f3e 0xa461e38290886b 0x29521e3c4350f61 0x6c3d883c70a9e))) (q (q (w 0x3f44f443c7812a 0x12ee1928788886b 0x21f41c68aa5070d 0x2b841e983a3064a) (w 0x278a2a4c0eb0f3e 0x22340bb45638946 0x1e7c1d185c981fa 0x1994343888101d6)) (q (w 0x24cc3d0844f0cfa 0x5e231dc5490abe 0x50420c864b8ce2 0xd743d180fd0f36) (w 0xe341c3807d068a 0xce453689268d07 0x1e22341c3a30d06 0xce4531838d146e)))) (q (q (q (w 0x24d434189ef08ca 0x614386872f0082 0x1e8431d83a3030e 0x25400d87a50a92) (w 0xf1c2af80eb0f3e 0x220454183fa8037 0x19434e844f0d0e 0xe8c192838d070e)) (q (w 0x17222a4c0eb0f3e 0x1a1c33e88810cca 0x15243d08933089e 0x3ac3cf83a30abe) (w 0x1726275892a8a93 0xe8c503878904b2 0x18ec19c8af88c77 0xe8c2a481870e1a))) (q (q (w 0x1e7c04a83c70036 0x15ca00dc7a501d6 0x123c4f74095894a 0x152624f8032878f) (w 0x274a103c2070981 0x18ee19783fb01a2 0x19963408b151281 0x120c1fd81ed12c1)) (q (w 0x1b742b44681891a 0x1a7633586d08d07 0x129c163c2c70af5 0x1b161938b208d43) (w 0xfb2194c3290719 0x230c3cf46d18782 0xf4c1fa46db81d6 0xbac0b146f3864a)))))) (q (q (q (q (q (w 0x1b6e36d801a8e9b 0x1dae192887d121d 0x1b6e00d81950db5 0x1d3c3d986e90f45) (w 0x22dc16b46e98db6 0x1e4654087b08edb 0xc941c3841d07e9 0x3ac3cf83a10f4f)) (q (w 0x1c0c37648738036 0x1d3c2338ab70ddb 0x3ac3cf851b0db6 0x1e42381c7b30dd2) (w 0x21cc3d087031652 0x3ac3cf83a10a36 0x2c7a381c01b0dd2 0xe341c389b700fa))) (q (q (w 0x3ac3cf83a1064a 0x2c723c8c01b02f6 0x2b4431488d8a36 0xce42338517099e) (w 0x28cc1c3838b064e 0x2b628d83a106ba 0x11e429083e70ad1 0x1bf44d586cd0dc2)) (q (w 0x27bc3d4848f08b6 0x14ec05687ab15fa 0x1e443d0888d0f62 0xe8437484570e06) (w 0x1ecc075879f0036 0x11e636d8432815b 0x276421246e990e6 0x16642b988810a52)))) (q (q (q (w 0x2adc1c3838b0672 0xe8422b817b06ba 0x3ac3cf801b08f2 0x1ecc37680ad0f5e) (w 0x1a5a381c6db0e9e 0x2bd455b8459138e 0x1e7c05687af08f2 0x1ba43d0801b01d6)) (q (w 0x1ecc37687030f62 0x235234bc6db0e9e 0x66c397840501de 0xc5403e87a102f6) (w 0x1b6e1d083870716 0xd7420e8afd09b1 0x1a5c14887b10db6 0x2b43d784790dd2))) (q (q (w 0x3ac3cf83a108ae 0x2a5400d40ad8036 0x115c3d18ae70f42 0xe84216874f0f5e) (w 0x2b400d80eb0f3e 0x13662c6857288f3 0x1daa34bc87b0add 0x115a332c6f30cca)) (q (w 0x11e433287a113fe 0x3ac3cf801b0742 0x1e241928a9c88f3 0xe8422b87a308f2) (w 0x109c00d80eb0f3e 0x15da00dc01b015a 0x15542be40ad8aaa 0x13c412a8a9714fa))))) (q (q (q (q (w 0x2d02075c5110a2e 0x3d428a8595049e 0x13c454b857688f3 0x3ac25684790b1a) (w 0x1eb42d187b101d7 0x11e62cf87b30b4a 0x3d453e85550b29 0x3d628989e3049e)) (q (w 0xcf407a84f115bd 0x1eb42d187b108f2 0x1e942cf87b30b4a 0x115c0ca843281eb) (w 0x1eb41d6801b01ea 0x6c07a87b30b3a 0xc5c32b87a08a23 0x105c25283b70f52))) (q (q (w 0x23dc557879f0f46 0xe6c53b86ff0bba 0x6743a7870d0262 0x1e8c22b817b032a) (w 0x16843d880f50f3e 0x3b44f0457d8036 0x153c3d782690ccb 0x5fc3cd82af0e5e)) (q (w 0x15ec59885730106 0x1c34216874f0db7 0x1ec42be833d075e 0x3d43cf87ad0b42) (w 0x16522bec5110036 0xc1436146e98aa6 0x2c5c28a84af043a 0x1eac5008b490996)))) (q (q (q (w 0x23dc20c89ed068a 0x1c340988a770bba 0x5ec0ca819d0e9e 0x1e8c07587b108ae) (w 0x144400d80f50f3e 0x196435643058afa 0x15f41d683048d5b 0xb5a07ac01b01ea)) (q (w 0xe8c07543058b7a 0x167c3d887ad0f66 0x6c075c5a30b4a 0x272c3d0457d81ea) (w 0x230c3d187af15ce 0x1b0e2be87a501ea 0x230c361854f1569 0x14442be87a501ea))) (q (q (w 0x10640f783ee8d87 0x17742ef88f70cd2 0x1e842028a8501de 0x67439781310ed6) (w 0x1d3c36187b10336 0x144446187a3085a 0xe842be87a501ea 0x3be2be87a501ea)) (q (w 0x1eb43d884ab155d 0x109c3d9859d0b36 0x6c23c87a508ae 0xeb43d640f581de) (w 0x1ecc2cf859d0f4a 0x1e7a0f7c0f50036 0x10ac3a7833d0db6 0x3bc0f783b10e1a))))))) (q (q (q (q (w 0x6c2d287ad01ea 0x109c0f740f58f4a 0x1eca07ac0f501de 0x168c2cd87a5084e) (w 0x6c07a81ef8f62 0xa4458e40f581de 0x109c3d9859d0f5a 0x1e941d080eb0f4a)) (q (w 0x3bc07a81ef01d6 0x89c2ca401b8036 0x151c2a28aaa81d7 0x3d609b841681df) (w 0x7be01780d10351 0xa464798a7907f5 0x162a23cc463099d 0x125c555451185ca))) (q (q (w 0x1b0e1d5838a8afb 0x1b6e09c813d0b65 0x1bb609d813f0b61 0x11f2272c02b09c9) (w 0x2ea381c56f10ea 0x21c44f2470d8682 0x4c422081748e9f 0x1e4644e89c48ed7)) (q (w 0xb9449d89691345 0xcc404c838c8f37 0x1e7e1fa891c8663 0x24723d1c3a3070d) (w 0x1e023d4c87f064a 0x1e441c7802900c6 0xf3c23384cf0f52 0x24744bc8ae107a2)))) (q (q (q (w 0x193a3c8c89310fe 0x135c1ab827f0b8e 0x148429381c709aa 0x1be411a84bd0982) (w 0x1b1c35d88e10d4a 0xd5e2688508838f 0x135629089450555 0x15cc2bd8539055e)) (q (w 0x132c35d83568d4b 0x7bc1fd43578bf6 0xd5c11c45fb87ea 0xaac2dc847e86af) (w 0x1ea629c85768b73 0x21fc48e83250f3d 0x181630282388f3f 0x21fa3d5c2030f79))) (q (q (w 0x224c3cf841d135e 0x70c1ab47b1923a 0xe4424189db08d2 0x1eac0e34357867a) (w 0x1dfc40b841106e6 0x1e04024881f076e 0x1e44490898707a2 0xa44318357123e)) (q (w 0x214438c8081113a 0xe8c40e8985074a 0x10743d8887f064a 0x2474449879f079e) (w 0xe3c5970876 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,770094),(16,127242025229758921382625287),(25,127558852821160),(43,1472732059369308226),(44,126033247002113479417102347),(74,16712106215),(86,139104932528309),(117,1139544858761240749),(119,2535600817311215543855833111920674),(122,12765570287405265018909),(125,132506722099345),(207,80273610948643),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(227,202874928881759),(228,1612355193965133865),(231,133605361377487),(232,10847144907794660253702),(234,11275657350),(239,284756435538809092576119111686),(247,116009685147786),(258,2170465435547780508135207559380998),(259,13355924648406880313355),(260,10994736874783114616842),(261,10994736881380184383498),(262,11544125578),(310,11289920815357093109778),(312,12081062034),(313,16241819827),(314,133052988022930),(315,16241811602),(323,127243722429311588778786836),(328,124829523650753783917043726),(331,12684796050),(355,136904768299161),(386,1950091627960025114),(393,1805998431794724930),(397,136904768422005),(399,1468220762757849094),(400,1468229558850871302),(401,9298253519816232853706),(404,114363101986951),(408,968388282986668167),(427,329431716877370516865547670090935316111374),(428,12175328513094859710474),(429,12175328519691929477130),(442,16443138194),(444,53199119357155448965939336),(458,111225898334040836526432333),(476,127006881923177),(478,316950433453541338961670774864),(481,132505581248714),(483,1135039612953690217),(484,12470404365078758055954),(485,12470512451469814947858),(486,12470512453668838203410),(500,1288081176313200654),(516,133605092409491),(538,1288079527045980192),(553,4722803383716452892704),(558,194620672491619),(559,194621209395299),(560,157236001505306),(562,15705358563),(563,16242229475),(564,16242262243),(570,133605830836341),(572,1094503917571096746),(576,1099011914909565142),(588,931039717589282765553613455448),(589,1621361843598311464),(590,1621361844068098088),(605,1053962174002233551),(618,35063091961359046480805910),(620,139104932962536),(622,8966104026352293486731),(626,11879637135),(627,13429788191944845393964),(628,13429788193594314162220),(647,1067481768574460076),(648,14020102025498287628317),(654,1094504467595583690),(655,114852675792885822152736819),(676,1121528813870399656),(677,13724936101522781667380),(678,13724936103172250435636),(685,138554908754109),(689,132506990731433),(702,20771641885508748347590385332159676450),(716,28992077918),(723,14351864145614343323654),(724,13614273655877214765116),(725,14499438098204019736582),(726,14647012050793696149510),(727,128451098641342737766514699),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,3449143),(732,3800470670434315321366),(733,576514084926259232),(734,3547451),(735,3121523),(736,14315123789751604543522),(738,15503909074),(739,14647165183078376472610),(740,139104396075184),(742,3481873),(743,3514641),(744,3547409),(745,3449113),(747,3416349),(748,3514653),(749,3383583),(753,3514655),(754,19261292638),(755,14794739135668052885538),(756,1769969634775760962),(757,3187043),(758,3187015),(759,114363101986891),(760,139104933011640),(764,3350827),(765,118210788909194),(768,20335034462),(770,316946806048744545341571121166),(774,3186995),(775,11326598117525976858630),(776,1787984033285242946),(778,166579770015766),(781,3547447),(783,11548112178695171801122),(786,3383611),(787,2580783),(791,1693419988130209817),(795,80273610948709),(796,3285347),(797,127008023109779),(798,3318099),(799,1824012830304206914),(800,1035908187906162790),(801,1089951383434608754),(802,1837523629186318402),(803,1080944184179867760),(805,1562800749489078286),(806,1058460275534053515),(809,3023183),(811,15638126802),(812,3514703),(814,114852675792889122835538027),(816,702641815480746012),(818,3468240114926466834446),(819,2842967),(820,3449175),(821,3514711),(823,3383643),(824,2842911),(827,3514715),(829,1116972981198831736),(832,127008761372870),(833,15200693644017212915800),(834,1053922586415644778),(836,409868251980627990),(837,563003285842886688),(840,3383655),(842,2941263),(843,4722911475605470642232),(846,3039575),(847,70374650470470),(848,136904701190297),(850,75264192078228706078015510),(851,2973999),(853,2974043),(854,2974031),(860,563003285842821152),(862,936862532081139847),(864,24764219486),(865,1085481323206942862),(866,136904701657295),(868,968387732895285383),(869,3039535),(870,3449203),(872,103367400751576146292432918),(877,15089733922307694616582),(879,38690238458685894813351992),(880,3449209),(881,11275657359),(883,136905573687442),(884,1139544312226742453),(886,14942272563556993163270),(887,810746350761476242),(889,133605092876435),(891,4722911482202540408888),(892,3383667),(893,25569525854),(894,28186771550),(895,2951834874649145196561),(896,16712106209),(897,316949223900487379383126261798),(901,38690238422652149052342320),(902,8597119583838905966732),(918,684627416971264024),(934,6678442016945235722380),(935,896342341883292443312474710090),(949,1288079523354746894),(950,1562782060006162458),(952,80273610948666),(954,927821796849270862),(956,963869287847886934),(958,981864992377716826),(961,1562800749891764238),(962,6789212555029442142344),(964,1053962173532463302),(966,24361566302),(968,129208053137503),(970,12685041810),(972,1135006073687965820),(973,316950433158366385793120051226),(975,15034105951),(977,132505044336838),(979,120410953351375),(980,16711614581),(984,15034089567),(1063,133605361377478),(1064,1008885488952279089),(1065,15503999142),(1066,196819561537603),(1067,196819561537571),(1068,13893189774),(1069,1360113478899417105),(1070,1400645875545718798),(1071,2941231),(1072,9150621011627119288416),(1073,94017909022854),(1074,123151745507355),(1075,1094503917638443206),(1076,13872496542763753201752),(1077,126458467762203),(1078,1589822347655954446),(1079,27717009502),(1083,3481959),(1084,1914086473058533414),(1086,118211460325511),(1087,15034073183),(1088,3547423),(1089,1950110317845626894),(1090,1360143715536330794),(1091,3023151),(1092,28723642462),(1093,2482463),(1095,118210788794503),(1096,10551960998558575099918),(1097,15034171487),(1098,11142315338119512449038),(1099,1013423728900579470),(1100,138555110105273),(1101,15503909014),(1102,14430118038),(1103,1364642366287462414),(1104,157236672536590),(1105,12416606354),(1106,1139543212648366288),(1107,7490080713748104462364),(1108,103914385932346),(1109,132506252337312),(1110,963850593868234838),(1111,3514721),(1112,3481935),(1113,16175079584),(1114,2744623),(1115,2842939),(1116,3416379),(1117,2580767),(1118,1134987379708313724),(1119,1008886590141939808),(1120,247613398103490327562007412770),(1121,15101190304),(1122,1040449725382910154),(1123,3481903),(1124,170436717756438),(1125,14362984543),(1126,1414228693312036890),(1127,2810167),(1128,157783676993558),(1129,2810143),(1131,2547999),(1132,2028404386283890317982686632820742),(1133,117658147283078),(1134,98416492470406),(1135,4722789847626051534862),(1136,3547439),(1137,1950085030084919310),(1138,3416445),(1139,1121484278414344328),(1140,1747451636638908482),(1141,2580791),(1142,2213875028713502097430),(1143,1139547611231699122),(1144,1094504467595583658),(1145,3383631),(1146,2892111),(1147,3416411),(1148,4464337263413011095566),(1149,118211460325518),(1150,9298172437973059895374),(1151,139104933011688),(1152,2744607),(1153,1666395641519816763),(1154,9187528005075795230806),(1155,136354475286653),(1156,136355549806721),(1157,1135039057694302232),(1158,8560329696078256980112),(1159,936862535235272838),(1160,576512435457507354),(1161,13825204270),(1162,14631485535),(1163,13208413754460270542886),(1164,136353267253343),(1166,15034138719),(1167,126458870415455),(1168,8929278097140443013215),(1169,1117019166458519654),(1170,28411527860064937077555214),(1171,132506722033840),(1172,132505111175335),(1173,16175169712),(1174,126454307012635),(1175,576512431497592846),(1176,3481969),(1179,129206173802669),(1180,1040445877024571527),(1181,94905289007684416478355482),(1182,136351858401432),(1183,132506721845357),(1185,1035947767102824487),(1187,113812742193233),(1188,2066260542078180442126),(1189,1400645325454360590),(1190,6383294111765882896523),(1191,2028404384168011861222355525255174),(1192,13873000952519625441336),(1193,1612345298024710191),(1194,3416435),(1195,203963165458454),(1196,4280162592937591848982),(1197,11142315338119445266446),(1198,14020628948305098670140),(1199,13651153631026661179442),(1200,11275657367),(1201,136347495784491),(1203,1364653912971624474),(1206,1058466322848465038),(1207,129207784038539),(1208,1661854653933207566),(1209,111225898279992692725637137),(1210,1139543212648317098),(1211,1666466560019808306),(1213,173176839880742),(1214,1666395090623021115),(1215,127008022642823),(1216,114362497957993),(1217,12507342870528068485154),(1218,15033163822),(1220,3481963),(1221,2974011),(1222,1414193508939948058),(1223,13355929156954310008879),(1224,3416427),(1225,2974007),(1226,6235720152578331345032),(1227,1950091627960090666),(1228,132506990731472),(1229,1044962122311188519),(1230,1139543212648227026),(1231,9298086821201158496334),(1232,1058466323049865370),(1233,14020102025498623565884),(1234,127007553347726),(1235,14430101654),(1236,1094495120404332698),(1237,3449191),(1238,1040449725315760270),(1239,118211460325578),(1240,968389382498762887),(1241,1844890605994411081750),(1242,1085497267669557424),(1244,138555177189608),(1245,3837386676579871277078),(1246,1139544862318100653),(1247,16711614569),(1248,1085491219147604166),(1249,133605361377430),(1250,1058466322915647686),(1252,16712106153),(1254,13356465095208189386826),(1256,576514084926324768),(1257,127008023134415),(1258,4722848419712927940687),(1259,563003285842837578),(1261,15503859878),(1262,1099011915513651410),(1263,1292566082363932698),(1264,3468240114926466809870),(1266,13356005721448725102666),(1267,1121528813870252208),(1268,1288079525166710806),(1269,247615514129579597171806781446),(1270,12765628835850292420637),(1271,1135039612953886928),(1272,10551960980964577091606),(1273,702645114417455128),(1274,936862535235461264),(1275,1139544861915447469),(1276,262466865186225991416331452422),(1277,133604756594739),(1278,157783677091862),(1281,111225898279994892219064399),(1282,1085494518957285542),(1285,4722789871266356789270),(1286,27918336094),(1287,576529479565672542),(1288,55616491349509745386070151),(1289,15101190297),(1290,28455207006),(1291,4722875449008146071632),(1292,15101198489),(1294,9003105598138634920070),(1295,123709018022033),(1296,4722789854223926706202),(1297,4722789853673566847002),(1298,38690090862213657397018712),(1300,576512433108434966),(1301,4722911470107442429977),(1302,4722929492203003142173),(1303,14430126215),(1306,576514084926324816),(1308,111838699131638170830815282),(1309,282281160218219458583758716934),(1310,1085491219147604103),(1311,238047623168022),(1312,14430126151),(1313,1540282755513507922),(1315,576512431497625622),(1316,13208413754460270772294),(1317,136904701657257),(1318,626471110829865676385589772476),(1319,136905574195431),(1321,1414180314733232170),(1323,129758143275051),(1324,14020102025499160502332),(1325,1558297154224209979),(1326,4722888963654916227154),(1327,12507189738243388162054),(1329,1135043461848514770),(1330,15101198513),(1331,132506990682320),(1332,133606300934359),(1333,13651113095329869389883),(1335,170430141235250),(1336,1135039063265132746),(1337,1062978719844090062),(1339,10551960991959693344785),(1341,1558298803491651610),(1343,134156727500883),(1347,9298280541963685781712),(1349,132506722107553),(1350,2951834874648943869969),(1351,15101198481),(1352,1121529913650503895),(1353,1058470171877425261),(1356,1085496716772638893),(1357,16711999641),(1359,14430027799),(1360,2028466291749552967052931537059858),(1363,930969599633468180381940777009),(1364,213862662848611),(1365,2535581007852255610587576606720034),(1367,16712007841),(1368,252563344687434976083396608006),(1370,16712106145),(1372,14429634643),(1373,16712106041),(1374,968389378673074311),(1375,132506990542953),(1376,1765467134794194950),(1377,1288081172622163993),(1378,14429085767),(1380,1139544311555596466),(1382,282280555275775397087943344146),(1383,127008761233513),(1385,1558298803491651643),(1386,15906201738),(1387,9298276039463637147858),(1389,133055538454726),(1390,11879669898),(1392,14430126287),(1393,8597011493599558443158),(1394,13466573562360965169186),(1395,133055538454735),(1396,931042135440921994812029796393),(1397,136904768807138),(1398,15053056623988175429650),(1399,133056410894551),(1400,132506655146199),(1401,8966180598543021719758),(1403,111225898334040836526440525),(1404,132506722107537),(1405,133055538454737),(1406,1135039612953878736),(1407,14429085719),(1411,1666447868389384242),(1412,851274898848587915),(1413,1058470171206344843),(1414,132506990739601),(1415,14429634631),(1416,1085470876638642321),(1417,132506655056080),(1419,76473487400253688167137486),(1420,1089994819513278624),(1422,138555177189617),(1425,262473514573395310948597121034),(1426,1612416766616059942),(1427,6973698010165114249352),(1429,76171514204242620793954453),(1430,16711360617),(1432,16712007833),(1435,8560329705974398501049),(1437,138555177189585),(1438,16712007849),(1439,6789163015433339715729),(1441,9335137998015014060238),(1444,1139543212648366305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209577,get4 s2209577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c43081cd0d49 0x247c3c88921038e 0x165c014886306ae 0x10741e7881f076e) (w 0x39c19e83250722 0xe8c40e8851113a 0xe9438c89850102 0x1ec4449891d0f3e)) (q (w 0x10741c7843b10fe 0x224c48e879f064a 0xdd429741c790fe 0xf3c29b43578a6e) (w 0x14bc147853686eb 0x84c4a746a5879e 0x1a9413885368427 0x7b40ea46a5879e))) (q (q (w 0xb5a3c0c483091a 0x80c40d47918c4e 0x25ec16a479f8f7a 0x189e31382d28f57) (w 0x259c11b47b1846e 0x133c56a84c68f67 0x21c635384be90c7 0x9a43b84873846e)) (q (w 0x21ee197848c90eb 0x1e0243fc31508fd 0x116c290488d865e 0x2356123870e9127) (w 0x123c29c85a90a0d 0xc7a2d4c57b0aee 0x149202bc30900ae 0x238411a491b92aa)))) (q (q (q (w 0x247e13482a6923b 0x253a490c32f07f5 0x122a499c30f08d6 0xce41fd4935865e) (w 0x25160e6845c9283 0x156a349c9910d25 0x189c11d49658b22 0x259e24785068c4f)) (q (w 0x206225dc89d0975 0xce41c64969839a 0x25e61d189ef12d7 0x25ee1c8848f0a2d) (w 0x261612f82df05a5 0x1be036806f129d 0x14c429780d70dcd 0x1c4a4c3c54f0dcf))) (q (q (w 0x6a4dbc0930102 0xe6c28549139226 0x272e049892e938f 0x273e3db812f0ea9) (w 0x27663e2812f0ec5 0xdea4f1c0fd13c1 0x169450149ff872e 0x280e19e85789403)) (q (w 0x190a4cbc9970b31 0x1dc2503c00b000e 0x19f2504c00b000e 0x3450442918522) (w 0x286e44c85309413 0xfda513c4f50a25 0x118c24643f787a2 0x28ce23184849463))))) (q (q (q (q (w 0x1fb201ec03d0245 0x24aa51bc399073e 0x103439c4a4589da 0xeb428b4a519026) (w 0x2986275851294ab 0x16d4536c68f0381 0xd9e1b3842494eb 0x29e615f82c3000d)) (q (w 0x16524cfc99f0fdd 0xd1c4f54a7d8a9e 0x14e453f4a8186a2 0x2a0e279859494ff) (w 0x2a161fc8a2f0205 0x1142544c013006d 0xa242984a95872e 0x12442834a97852a))) (q (q (w 0x120c19b8928953b 0x48a551c4af090a 0x2ab60cb8aa58082 0xc1a559c3ad15f9) (w 0x144a55bc1eb03d2 0x93c28a4ac7893e 0x2b4636685269597 0x2cf256ac3910b75)) (q (w 0x13ac2ca4ad9895a 0x2bd615f857695bf 0x12f2580c2c30ae9 0x2c0e1018a0d1322) (w 0x285a582c34f0831 0x1b9a50bc59d09a6 0x80c25e4b1588c6 0x836034820c9637)))) (q (q (q (w 0xca58fc8b50471 0x35c1384b2183d2 0x2cbe23189869653 0x1702599c0030f01) (w 0xd741c5460d8c1a 0x208c2d1884c966b 0x21e450a4907920e 0x1014398487988b6)) (q (w 0x101439d4b398f92 0x100c4104b3d8802 0x1cda59ecb3d0e8e 0x9d2206c7f7081a) (w 0x9d6147852d01ae 0x103659e840d1005 0x1f82296c34f1081 0x161a59ec7350806))) (q (q (w 0x100c3a04b418b7e 0xcfc22b4b459036 0xacc12f8a28968f 0x2d362568a269697) (w 0x15ea561c17d1585 0x28d25a7c3f50672 0x28d61cb84390b4a 0x2d461d683af04b5)) (q (w 0x5e25a9c0e10251 0x89c2874b558bca 0x7760ee8a888a1f 0x1bba52dc44114b5) (w 0x166c52c46ef801a 0x268e2ce89a294b3 0x1b42521c4451485 0x10fc4f646d1887a)))))) (q (q (q (q (q (w 0x29de2238a7693db 0xfa2448c4411121 0x69c49943e9888a 0x2a262d28a949267) (w 0x2c8a54ac30d1599 0x16743cd4acd8616 0x2c8e0dd8b4c8f37 0x2ba2512c5a11449)) (q (w 0x11bc5554ae98b42 0x15f6236857c9557 0x16a2077c46f01dd 0xc04f45a98b3a) (w 0x14083409d813a 0x16741ca409f820a 0x41e21c89fe820b 0x19721cac4391511))) (q (q (w 0x10fc4ea465d8b42 0x19c210836893ab 0x208c0c087688843 0x2a262ae853093ff) (w 0x11ea55ec0291579 0xd7442c4b4d88b6 0x2d6618b847c96af 0xdf25adc68f08bd)) (q (w 0x83426346958d2a 0x1a456e420d8992 0x12f2034c8f10a3a 0x1f92554c5c11552) (w 0x132256ec7190736 0x12444244b5d89ee 0x3433d4b5f906a 0x216233dc0070016)))) (q (q (q (w 0x14ec4024b6186c2 0xd3c2604b639002 0x1aae35584c096cb 0x26f25b3c3c10a41) (w 0x340d74b698ab2 0x6a25b5c0070016 0xe6c3f741a9801a 0x12442b54b6d8e46)) (q (w 0x2dc61e78a2e96df 0x14925b9c33d0af5 0x89c264469d8d3a 0x1bec52c4b7596ba) (w 0x29fc2c44b778b36 0x19dc3758a7f882e 0x15ea5bcc88910de 0xaa25bdc2c3094e))) (q (q (w 0x2d042914b7d84d2 0x2dfe15f8b6a9683 0x1cda580c5751602 0x1ce25c0c7a7088a) (w 0x71c1d08b810882 0x2e0e22387349703 0x343964b819702 0x1a125c2c0070016)) (q (w 0x2e1e006800b000e 0x2e2600680070355 0x3400580070ee9 0x2e360e687e89717) (w 0x15ea5c7c3df00ad 0x12ac2bd4b91895a 0x2e5609787589727 0x22525cbc1751122))))) (q (q (q (q (w 0x8d2438c20310e2 0xc6a365c5230d96 0x177a5ccc523091e 0x4bc3b04b9b8d9a) (w 0x22e416982d50406 0x15d25cecb970bba 0xd3c4034b9f8a9e 0x5045ca4ba18fca)) (q (w 0xc0c2558512972b 0x15c42ca43039726 0x2e8c17e85129747 0x12ac26c8b930606) (w 0x2c6c4c982a68607 0xd3c34444d9839a 0x9a422d84d89327 0x3f4076873689b3))) (q (q (w 0x26ee0e689ba9747 0x2e9615488eb05b1 0x22fa5d3c0e707f1 0x2ea6005800d000e) (w 0x1c625d5c1310ea1 0x3a5d6c183030a 0x1c3204baf8016 0x281a5d8c00b001a)) (q (w 0x7344924a07801a 0x1c3c3e080ed0102 0x22d41bd4bb38e62 0x24742cc4bb5846e) (w 0x2ede1d58516923b 0x21b25dcc337109d 0x2852436c3950126 0x3f41554bbb8b3a)))) (q (q (q (w 0x8d40278212977b 0xabc18342138472 0x16dc0bd82a7177f 0xb6c16786fd02ea) (w 0x2f0e0978ac29783 0x2f45e2c2670559 0x76c14181b2978f 0x24c3f24bc988e2)) (q (w 0x2f360e282389797 0x186c2b58477123d 0x11de43785990dba 0x22962ab83a31149) (w 0xdec18b834f1061 0x7344184bcf86fa 0x2c6a5e8c239112a 0xc5c1be4bd389a6))) (q (q (w 0x1db63b6841897ab 0x2f5e0a0808102e9 0x145a5ecc19508ad 0xeb44e0833914ca) (w 0x29961ae87e09383 0x2bda2c1c5830ad5 0xa645444af7873a 0x14ec2a38a7497b7)) (q (w 0xe7410a84e694eb 0x16d2273c50b0a0e 0x22b25eec2b70566 0x73423d48ad86c6) (w 0x2d8c4814bdf8922 0x26449c49039002 0x17be03e85ee97c3 0xf225f1c9890979))))))) (q (q (q (q (q (q (w 0x118c50249839306 0x28160e181cd0ff6 0x28f25f2c13d0b4d 0x127c2ba4a3d86ba) (w 0x134c5f18bba97cf 0x2fae1d9851497d3 0x1fd2182c3050b31 0x2b4e1a2835d15a6)) (q (w 0x245249fc48f127d 0x115a5f6c8cb06ba 0x14e42c44bef8752 0x2fc643786eb0a62) (w 0x28825f9c3af08ad 0x2fd63fa89150282 0x29fa5fbc3d70a6d 0x1de253fc8e511ee))) (q (q (w 0x10a43ab4bf985de 0x2fe25fec12f17f7 0x22ec0bc4bf985d6 0x2ff43fa4bff85ae) (w 0x154457a4bfd8282 0x300607c85a695eb 0x2542601c4a314c1 0xc408449518a72)) (q (w 0x27b633889ec980b 0x15aa603c2cd1451 0xf7c2a64c0983c6 0x2c1e29c8b068a9b) (w 0x3cc07c804b0b4d 0x12e09789f102ea 0x302e0e384271229 0x29da606c1431445)))) (q (q (q (w 0xbc43bc45e58bca 0x12c1b888e8981f 0x54c227845107c6 0x17642f188af02a2) (w 0x24142bd404b825e 0x1ffc4828a5482a7 0x1b9c268895c86e3 0x127423d43e391e2)) (q (w 0x99c5e38a20893b 0x2eda2ecc5990c36 0x134458d48af891e 0x1a3422f81c892bb) (w 0x2f1e2d385b10b82 0x148a1f1c46307c5 0x1a3c0d9845d0a86 0x71405e85b30b62))) (q (q (w 0x9a448f8b7d0396 0xb5c025862c8a87 0x6343ab859f025e 0x1ddc3fc87cf02f6) (w 0x22ba025c7f7038e 0x143401948af84b2 0x253a608c46300d2 0x3cc07c8c13856e)) (q (w 0x71410c894e982b 0x8dc11d858b0396 0x99c09e885900fa 0x1f3c169898505ae) (w 0x162a60bc7770ff2 0x7e42658c1989a2 0x306e2cf8ad3182e 0x286c5448299060d))))) (q (q (q (q (w 0x7343fd84630a62 0x8ec025825d047a 0x12e40282d3046e 0xb440bc80f9178d) (w 0xacc6094bc784be 0x2f1c15682a701f2 0x22242f181cd0bb2 0x1bf44d585990c36)) (q (w 0x23c25e3c1fb0402 0x7e45e387fb1832 0x24c45087370096 0x1fe43e78c1b0fc2) (w 0x178c40187a10eee 0x16f447088890cee 0x71c43786eb0b32 0x146c40287f70b3e))) (q (q (w 0x29243ff404b896a 0x218c1d5831508b2 0x1c545b0838b071e 0x73411d807d0102) (w 0x2162609c7a10ff6 0x118c4318c1992de 0xab460a82a69837 0x304c0e682010596)) (q (w 0x1f3c5698c1b0ff6 0xb8c3d087770ff2 0x304e3dc880505be 0x1fec60ac46310a5) (w 0x8ec60ec1c3039a 0x7141534c1f8f42 0x308e2e08c21856e 0x5e407980f90b4e)))) (q (q (q (w 0x307c10082cf0596 0xb7c60987e10126 0x1fe43e7804b05c6 0x178c40187a10eee) (w 0x186c47088890cee 0x71c37e89ab0b32 0x1ee440287f70b3e 0xc1c1758a888097)) (q (w 0x1c541558191055e 0x8ec11e808102d6 0x1fec23281cd046a 0x1ffc1d18afc9827) (w 0x305c1a284bf09a6 0x2bf63fe8203100a 0x17040e082191635 0x71436d85a70d1e))) (q (q (w 0x24c44a823b0396 0x304c2398afd0fc2 0x4bc09e825d0eae 0x1f3c16b82d30272) (w 0x261428d87770ff2 0x304e40287fd0406 0xabc153825d1435 0x20438a8191060e)) (q (w 0x73411a823b047a 0x145260bc7fb08ca 0x92c268818715aa 0x7045e98b1b0ffe) (w 0x16d42e3868f0c16 0x225411d823d038a 0x264447087770ff2 0x16f41018985141a)))))) (q (q (q (q (q (w 0x2b56171859f0b32 0x170458d81e30b05 0x99c50d85a708b2 0xc1c15782a704ba) (w 0xb6c1018235047a 0x99c511458385c6 0x7142c14c258272 0x1c542e081910b07)) (q (w 0x21c04680810b4e 0x305c2398c2515aa 0xb6c17282e30eae 0x1ff410189851826) (w 0x1fe43e7851b0096 0x238440187a10eee 0x1b742cc85bd0c36 0x28344c8886f0dd6))) (q (q (w 0x71c40287f70b3e 0x5ac156404b8f72 0x7144994ad58476 0x4f41718ad50396) (w 0x26146128a2305a6 0x16642de861b11c2 0x3cc07c89329827 0x73423b82ad056e)) (q (w 0x11de13485990c36 0x2f742da81c5123d 0xb7c23b845d0d1e 0x1ddc3fc84b516ee) (w 0x7ec10085990c36 0x1ff223bc2691826 0x9a460984770406 0x12c4008b631206)))) (q (q (q (w 0x1e8440186fd0d9a 0x1fdc2cf81c70f72 0x2b4c42c404b900a 0x304e03e80930fc2) (w 0x169c2e0824102a5 0x305e0e581c5058a 0x8dc11d8737039a 0x1f3c09e8c131142)) (q (w 0x11ea613c7770ff2 0x1a3c2e0845f03c6 0x21c04685b30b4e 0x30a60e682350476) (w 0x306e3dc8ad31835 0x8ec615c2a502f1 0x306c3f08093185b 0xb5c1718c290ff6))) (q (q (w 0x1f3c25a8c271446 0x146c3d087770ff2 0x222433b85e3184a 0x261437e89ab11c2) (w 0x20142cf85990b7a 0x136c1254c278f72 0x161c30481e109a6 0x5ac29c85ab0556)) (q (w 0x8ec298808d0102 0x11cc0e68465046a 0x8ec60b87368c13 0x1f8404988951142) (w 0x97430487fb15fa 0x1f3c16b82d3027a 0x26142cf87770ff2 0x2e8a304c7fd100a))))) (q (q (q (q (w 0x78418382ab058a 0x169c38a85c10322 0x8f4043808d0102 0x1fe43e782350476) (w 0x30ac5114afd8eee 0x17042d3813d010e 0x1d5c57e81cb038a 0x182416d82e505c6)) (q (w 0x1bac4c88985184e 0x178c470861b0b7a 0x16644378a0d184a 0x1ddc3fc87cf1112) (w 0x20142cf87b90f42 0x2bf609c8be48c13 0xc1c3ab81d717f1 0x3e40bd818111b2))) (q (q (w 0x1f3c168817902ea 0x1fdc0e387770ff2 0x11ec27e849c97cb 0x1a34141845f0b0e) (w 0x169c2d8869b0b82 0xab415380f903c2 0x1cdc11e82c517ca 0x1fe43e788a10472)) (q (w 0x804101855f0eee 0x238444485e303f6 0x21bc37585990c36 0x7342ec86fd1356) (w 0x2f963fb859f038e 0x192422f831f08fd 0x24c2d885ab0d1a 0x7342ec8be5011a)))) (q (q (q (w 0x1ddc3e783e30ff6 0x1ff410081f90a36 0x26ac43786eb0406 0x1fdc2cf81c70dfa) (w 0x170411e8bcc97cb 0x5ec16285a7060e 0x5d439b80f301f2 0x1fe43e788a102f2)) (q (w 0x79423d4bcd8eee 0x1fec267821308b2 0xa9c60d8ad301e6 0x24c11987e1055a) (w 0xb2c5e6822f011a 0x2f9416d82df059e 0x19dc470861b1356 0x22242cc86fd0bc6))) (q (q (w 0x167c3bb87f90f9e 0x7ec10081f9100a 0x1fdc30482030ffa 0x18263d087b9038e) (w 0x72c0e28afd0b81 0xb4c4c28ad505c6 0x16f430d88e11446 0xa0c2c44be58b32)) (q (w 0x78407c8afd0b82 0x238448f82ad0472 0x7ec43786eb0c36 0x1fe43bb826917ca) (w 0x16642de898d0f9e 0x1a3c5e48a3897f3 0x72c2a186db0b62 0x4e46098bf9039a)))))))) (q (q (q (q (q (q (q (w 0x186c4448677131a 0x1bf436685990b7a 0x80c3fe81fb0402 0x1ddc2cf826917ca) (w 0x132a2a1c7cf0ff2 0xc1c12c824d09ee 0x247c5698191055e 0x20411987e10e2a)) (q (w 0xb3c3ab8bcd0126 0x150c16d82e505be 0x80c10081fb0ffa 0x238430d8be503f2) (w 0x22242cc85e30cee 0x12c304880104d2 0x1f3c0e387f70b3e 0x20143d087770ff2))) (q (q (w 0x231c60f404b8f72 0xea438a45438c56 0x150c03e80810716 0x283446587a117da) (w 0x2014401859b1172 0x26d43ff45438096 0x8f42c584d109a6 0x18ac463859b046e)) (q (w 0x182616b86250dd6 0x1c544dac19d17dd 0x1ff430480811473 0x22e450688cb0a86) (w 0x12c5fe87a105ae 0x2014401859b0f72 0x1a460884f68a87 0x2a2418381bd037e)))) (q (q (q (w 0x30a43fd84631436 0x1ddc3fc87cf096a 0xb8c16d851b0f42 0xb943ab819505be) (w 0x16644708c250a86 0x288c12e86fd1356 0x2ff440288030b36 0x2362304c7b90096)) (q (w 0x30b4043808d0b06 0x1b744c886090ffa 0x288c2f188e10c36 0x22242cc886f141a) (w 0x1e843bb87f90f9e 0xb8c401859b17fa 0xb943ab819505be 0x12c3dc88050a86))) (q (q (w 0x160c21489148b07 0x1ee42a182e50eae 0x2fc22a1c04b100a 0x1f3c5e387fb08c6) (w 0x1ff428d87770ff2 0x166c510825d0406 0x20451c87e08b07 0x2ff42c186098126)) (q (w 0x2b4e0798c008b07 0x2b4c0bc82330559 0xb7c1658c210b82 0x16642f1861b0b06) (w 0x1ddc3fc87cf1112 0x7ec100859b17fa 0x91c54787148b07 0x1aec2828a9d0722))))) (q (q (q (q (w 0x1ffc248847b0d22 0x116426881cd1382 0x11e426784cb0ff6 0x1ff42c188cb17da) (w 0x166c2a181f90406 0x12c40287a11006 0x7341b845438f72 0x160e11b823b047a)) (q (w 0x231c506859d0c12 0x30b25e3c62b1172 0x22242cc85e311c2 0x7c41278778979b) (w 0x15dc59883070aa2 0x178c0bc8ba3058a 0x16743ff85830c06 0x2fbc38a4bcd979a))) (q (q (w 0x2f3404980810fc2 0xb6c1728757032a 0x2ff45e382d905ae 0x8dc1238582978f) (w 0x160c17287908b07 0x1c5421480810eae 0x2f1c4658915136a 0x117c23d458397fa)) (q (w 0x123c5e3c68d0f23 0xa943fd8b310b62 0x5e41f18ba301f2 0x1bf42f186eb1356) (w 0x1ddc3e7888910de 0x12721f1c7fd0a36 0x16d434786a308be 0x8e411e824306e2)))) (q (q (q (w 0x157c28d87770ff2 0x72c0e288d8979b 0x5e25f8c1fb0402 0x1a642e0888115a6) (w 0x1fe43e78bcd0486 0x2a3a5e6c2390eee 0x2fc45e687150766 0x99c1f1859d0ffe)) (q (w 0x1ddc3fc87cf04be 0x7ec10081f917fa 0x93c54c4a8f8406 0x15442568779075a) (w 0x2e8c16285771662 0x18b43ff85e302f2 0x2ff451082d50b3a 0x123c5e389049533))) (q (q (w 0x2e8c07c8b310b62 0x16744d585e302f2 0x2a3c1f185ff0c06 0x1f3c54c826717e2) (w 0x2ff428d87770ff2 0x80c3fe820103f2 0x2a3e1a0812687c7 0x39c5d182c51662)) (q (w 0xdc45028c109533 0x16740e687ff0ff6 0x178c2db8889055a 0x65454c81790bbe) (w 0xf8c17282cb0eae 0x160c10187fd17fa 0x1ee4402804b0a86 0x2a6430a43718f42)))))) (q (q (q (q (q (w 0x16a411c82af05fe 0x7344e087ff048e 0x1d5c3fd84d105ca 0x10a423c84cb0e2a) (w 0x232c48a8bed136a 0x80c3fe860906e2 0x1e842a1858303f2 0xdc63dc804b100a)) (q (w 0xf8e31286eb14b1 0x2fea2a1c26905a6 0x24542a1858385ca 0x1fe43e7859b17ca) (w 0x200413488050eee 0xb145d18b7c8a87 0x8ec0e68153055e 0x18ac31488c70b6e))) (q (q (w 0x9a45fe82d90c12 0x20412387b082a7 0x26d43ab871505ca 0x2f9446589150852) (w 0x150c40181530b3a 0x20143bb87f90f9e 0x240a0a9c80104d2 0x200437e84770d9a)) (q (w 0x11de5b188050b36 0x134422c85831681 0x24545f684cb099e 0x20142cd8b6308ee) (w 0x288223bc80104d2 0x2cac092454397fa 0x6540738ba3058a 0xb94167875702f2)))) (q (q (q (w 0x201444485e30a86 0x22ca2c1c80104d2 0x18560ba85a982f6 0x1d5c312c1951165) (w 0x177445c82d505ca 0x16743ff8bfd0c2a 0x200413488050b06 0x7e423b88030c12)) (q (w 0x1e840a982030ffa 0x241412385068b07 0x18ac2b98931091e 0x2d04239898d0a72) (w 0x134422c846705ca 0x2ff426787570e2a 0x2fb421489b50996 0x160c2cb88cb122a))) (q (q (w 0x80c3fe84771006 0x2004134815303f2 0x1e843dc804b06e2 0x80c4cb404b900a) (w 0xdc612280ee82a7 0x23642d98b5b0391 0x17ac22e41c984ce 0x11644c344778b82)) (q (w 0x153c2ba848f08f6 0x160e37e89ab039a 0x149a30aca610ffd 0x11742a6c5230a9a) (w 0x16d42f587b18db2 0x254424248058b82 0x3032481c4630a62 0x2fc1e485b10402))))) (q (q (q (q (w 0x255429185270a7a 0x1fd2482c63d141a 0x50e0a189318856 0xbcc4a8c12f0ead) (w 0xc1c0c68950932f 0xae439b89971383 0x8f40b582ab055e 0x281616b82350476)) (q (w 0x124430a4a99839a 0x8e423e823d091e 0x298200ec015003a 0x643ff8239047a) (w 0x11ec23f848f0922 0xaac5ee868f08be 0x8040fd81c9003a 0x1fe43e787fd1532))) (q (q (w 0x28120e4c1cd0eee 0x744a746158406 0xab410081fb0566 0x1f3c1698c21054e) (w 0x760e687770ff2 0x1ff400e82690391 0x238430d89ab0c2a 0x166437e85d91172)) (q (w 0x303a00ec1cd141a 0xabc4e041c985da 0x5ac11e82ab132e 0x253e16b823b046a) (w 0x1fd40e983d51159 0xd143bc841b10a6 0xb44478847909de 0x18bc39b894f03f2)))) (q (q (q (w 0x14dc29883b70a72 0x222433b825d1592 0x1ff423186fd0dc2 0x283445c88e10c2a) (w 0x743fd85990c36 0x2b4c2e041d38b46 0x7ec317c2b30c2b 0x308415382ad0402)) (q (w 0x1fe43e781d305a6 0x186c50688b90eee 0x26620e9c5a30b32 0x134426b87ff13b6) (w 0x236434681c11636 0x1ff44a881430b62 0xa7c5f8890305ae 0x1fe43e7825d04ce))) (q (q (w 0x70c3fd851b0eee 0x1ffa456c1c50396 0x25d4268848f0a0e 0x253e23188f1090a) (w 0xb4c3fe81f9045a 0x74c0e188ad02a6 0x264445c801d0ff6 0x1aec37e86e1141a)) (q (w 0xab20e9c5a310de 0x1fe43e7891f0c5e 0x18be1348c210eee 0x6cc22e853f0a45) (w 0x4e42d849518d1a 0x7ec31781cb12a2 0x54c1698c210402 0x74c4008269131a))))))) (q (q (q (q (q (q (w 0x166445c89550c36 0x1fe43e7801d141a 0x12c3d087b90eee 0x1fdc40185a3038e) (w 0x9042e487fe83a7 0x954530462f847a 0x265e24784910ffe 0x7243bc84eb0dd1)) (q (w 0x265e24889970ffe 0x101c31c86d50a95 0x11ec2b5856f08be 0x93c53046398b46) (w 0x123c24889970ffe 0x1b844d586388dab 0x1e0419387e08c73 0x265e3d080110122))) (q (q (w 0x1240458a6510c5 0x8d4317899711b2 0x1ddc3fc87cf0476 0x118c02587a10f72) (w 0x23bc27784648117 0x7243bc825d14fa 0xabc15f82c3054e 0x186c0e684730b06)) (q (w 0x41c3f045838b32 0x133c317c34506ba 0x5ac3fe81f917ea 0x26340a982d3055a) (w 0x160c400846704d2 0x166432c88b90c36 0x11cc0e68889141a 0x160e18187ff0b4a)))) (q (q (q (w 0x724253c4a71601 0x134453e499785e2 0x153c22c89971636 0x228c2528b9e9383) (w 0x26244e0852f01ae 0x153c12e82d30c56 0x12c59787fd0406 0x2702502c7a10f72)) (q (w 0x1ff450288ef0f1a 0xc0c3ff85a5165e 0x71c3fb85830ff6 0x74c3dc87a10096) (w 0xa0c1ef89828f1b 0x133c22c85230a4e 0x9145fa84110c5e 0x1764156816b0472))) (q (q (w 0x28843bb87f9123e 0x23844aa88890cb2 0x54c3fe85990c36 0x22e416981fb03f2) (w 0x176613485a5141a 0x13bc273848f1601 0x265c2d885950d6a 0x148c29385390186)) (q (w 0x15fc3bb87cf08b2 0x1ff418187ff0b4a 0x121426889668c5f 0x72c116862f0992) (w 0x7e410085d90386 0x255435d87fd05a6 0x21bc0a98a211172 0x1e344008269141a))))) (q (q (q (q (w 0x71c3dc85830ff6 0xc0c3ff85a50f42 0x74e3fb804b03a6 0x160e04680870b61) (w 0x18be12285d98366 0x18e411a821717b9 0x117c347825f0596 0x18e64d581cd08f6)) (q (w 0x1ad610b81fb0469 0x1fe425a86d50c71 0x18e628d857f0eee 0x200c2d184750ad5) (w 0x1fc12544758fee 0x12542e388d90c16 0xaac00a84750922 0x7343bb87f90f9e))) (q (q (w 0x1fe12f825d1006 0x1fe43e782b70bb1 0x119403f84758eee 0xb2c11d82350c72) (w 0x200c239825f04ce 0x73435a86e10fee 0x12d436a879080ff 0x5ac11d44958a36)) (q (w 0x1ff410185c79446 0xab45ee868f092a 0x26ac35a807f054e 0x166437e88e10c36) (w 0x1ddc3fc88030b46 0x1fe0e687f7038e 0x2e7c15f82c30ef1 0x13bc22c847b091e)))) (q (q (q (w 0x6fc5944495930e 0x13ce27988ef0a5e 0x1bf44d5849508ca 0x153c53e87ff0b4a) (w 0x12c3dc807f0606 0x74c16d87f7038e 0x1fe3d081cd08e6 0x12562cc88e10b8d)) (q (w 0x170424a820115a5 0x171e1568c210566 0x238430d86b5123e 0x1f3c40185a30b32) (w 0x176613487770ff2 0xe5c35885ed063d 0x169423e850b09ce 0x188407482ba8bdb))) (q (q (w 0x17b424985e70426 0xa040e68239002a 0x8f41178bc081d3 0xab424a820301d2) (w 0x26ac35d86b5123e 0x21bc2f188e10c36 0x169444485990dfa 0x17642af83030ffe)) (q (w 0x73403f880104d2 0x1ee43bb87f90f9e 0x71c025857f0f42 0x106a03fc1d30fee) (w 0x22c46c87f500a2 0x14e41db856b03c6 0x1f3c23185310a6e 0x222433b87770ff2)))))) (q (q (q (q (q (w 0x8d412e86fd0dc2 0x8ec30d82ab002a 0x1ee42cc88e10f42 0x236429c8c088117) (w 0x130426880510b2a 0x160c34640e99636 0x1ff4074822f8382 0x11d415580150116)) (q (w 0xb34165823b046a 0x1fe43e7825f04ce 0x28344c882db0eee 0x1ad437e86e10c36) (w 0x200c2d1859911c2 0x1fc3fd85d91002 0x1e840e387f703a6 0xa9a00ac04b0f72))) (q (q (w 0x1f3c35a80150b8e 0x74c3d087770ff2 0x168c2cc861b11c2 0x1ee40e387f71006) (w 0x2c6c0288a3a802b 0x85c10d8895097e 0x225429c8aa68117 0xdb4028859509d2)) (q (w 0x70458d84c109a2 0x17042da85eb0d6e 0x240c3fe808b11b2 0x97c13382cb053e) (w 0x1ddc3fc87cf04ba 0x70c3fd82db0afe 0x3a628d81c50396 0x1adc2b584fd09d1)))) (q (q (q (w 0x1542ca85b30a72 0x2c6c26084d106da 0x50c3ab44758afe 0x29b423a4135826a) (w 0x2f444a808b0b66 0x1ddc3e782a902d6 0x22a0a1c2db026a 0x22e3bb87cf0272)) (q (w 0x11d6319813305d1 0x22c2e085e70b4e 0x1ff409a81430566 0x1fe43e78a23182a) (w 0x26443fd857f0eee 0x166430d88e1141a 0x22e28d86fd0dc2 0x80c116894f0ff9))) (q (q (w 0x1fec074808b03f2 0x16644708a0d1322 0x21bc35d86fd0dc2 0x22e0e281cb0386) (w 0x85c4a8813d0b61 0x1f3c0b580bd046e 0x28344aa87770ff2 0x9a4511859911c2)) (q (w 0x50449840bd8b46 0xf22074c2e10eae 0x149c09b81330a7a 0x18cc22e82e90a46) (w 0x2f742f3863d0d1e 0x301c5a580e912a2 0x1ddc3fc84b5017a 0x288c50689550afe))))) (q (q (q (q (w 0x214a05ec5a304d2 0x20043fd80bd08d2 0x1a3c29f85b4817b 0x241405f845d0a4a) (w 0x5e4506895512a2 0xb3c11989510b62 0x2f4101820103f6 0x714045880104d2)) (q (w 0x255400a81c30396 0x168c4448a0d0bc6 0x1ddc3fc87cf1006 0x71c02587a10f72) (w 0x5603f81d30fee 0x2cbc47789c10ff9 0x2f612e82691002 0x29f43fe89c109e5))) (q (q (w 0x1e843dc8b2f0a9e 0x12c18181d305b6 0x3a603f87fb002a 0x1ac2099c68f0f61) (w 0x7840f284e715a6 0x80c10081330b6a 0xa9c1568281092a 0x1ddc3fc87cf0d6a)) (q (w 0x186c4708a0d12aa 0x169443786bb0b32 0xb140cb83068267 0x8f412387151746) (w 0x1b6a0a1c16b046e 0x141a24ac7770f9e 0x126e10b821b0936 0x126c2f384751265)))) (q (q (q (w 0x1a8c36c854d026a 0x50c6038281092a 0x15fc3bb87f91446 0xc0c3ff855f05b6) (w 0x1aec2cc88e112aa 0x28344c880bd10de 0x2fc5be41358ff6 0x117434785b30502)) (q (w 0x201414285230a4a 0x4d4101820103f6 0x200409981cb038a 0x255430d80bd01d2) (w 0x1f3c50685991322 0x15fc3dc87770ff2 0x157c3fd81d3038e 0x1ffc2d287a100fe))) (q (q (w 0x1fdc02580150606 0x1fe2758514802b 0x2f63bb87cf0b05 0x17f445c8bfd05ad) (w 0xb5c0b582aa81d3 0x28342cc88b90c36 0x1fe1d6807e8267 0x90412280bd0365)) (q (w 0x8d411e807f0ffe 0x1ddc3fc80e90476 0x200205ec26704be 0x66c5d14135983a) (w 0x163c3bc8ab70287 0x23c4564853109de 0x1fec15584631206 0x1bf400e861b0dc2))))))))) (q (q (q (q (q (q (q (q (w 0x7609a88010b32 0x9540e486e90ef1 0x74e275807f049e 0x20043fd8bed08f1) (w 0x7e4605801c88eb 0x9743fe8135017a 0x23ac155401d84d2 0x4cc0b6816f05ae)) (q (w 0x2f610180e90476 0x22e44c886e11159 0x9a44008a0d0dfa 0x7405e8c0b039a) (w 0x3a4304823a803b 0x18245ff40bd8406 0x24c5ff40e997fa 0xa94074413397fa))) (q (q (w 0x74c3fe8203017a 0x742cb85a10ffe 0x8d200ec2691002 0x238435a823b0c5e) (w 0x2f63bb87f90f9e 0x3a64658a131745 0x2f40b6cc0b0b31 0x74c3ff85a1026a)) (q (w 0x284c3f041359002 0x8ec15580931746 0x5be0b688e10c36 0x5bc0e68c0b0115) (w 0x9a400e82cb1002 0x12560cd88b282df 0x2b0c2c1863505d1 0x231c2f186b50476)))) (q (q (q (w 0x2e8c15586170c32 0x15fc3bb87cf0e6e 0xd5434444e7892a 0x1fd4170817d11b2) (w 0x1f3c21684270eae 0x71415287770ff2 0x125439b84e70396 0x5bc2cb85a10ffe)) (q (w 0xb3416581350ffa 0x99c12f8803003a 0x232c099401d84d2 0x1cdc50981338fc2) (w 0x232c5aa41358572 0xb4446c809102df 0x1f3c09a820103f6 0xa8415b87770ff2))) (q (q (w 0xae439b8a130fc2 0x1ff410181328123 0x2442d087ff03a6 0x284c15082691002) (w 0x1662048c2b90e6e 0x1ffc46585a1017a 0x284c04882cb092a 0x7415c829f0e6e)) (q (w 0x1e843dc825f04ce 0x7640180150096 0x16843ff84951745 0x16dc15480e9141a) (w 0x24616986291172 0x2ff423a81cd0f55 0x1ffc2d0851b0a86 0x7e410187fd03a6))))) (q (q (q (q (w 0x232c2a140918122 0x2f615c87371426 0x4cc04982a30475 0x80c169862b118e) (w 0x16843ff81d30ffa 0x1cdc50987e1017a 0x5b2048c0910572 0x3a404540bd8c36)) (q (w 0x24415382a9039a 0x2e8c5d2408b817a 0x12543fe820317fa 0x22c2d087ff03a6) (w 0x166415188e28117 0x24c11e85a102de 0x232c18387ff17fa 0x284c0cd84950fc2))) (q (q (w 0x22c15782b90e6e 0x1e843dc809105b6 0x7440180150096 0x16c40e689508117) (w 0x8040fd8c21054e 0x186c07c80f30406 0x16645148a2312aa 0x11a42424091941a)) (q (w 0x1de205ecc030946 0x72418382bd16d2 0x185205ec19b017a 0x1de410081fb04f2) (w 0x8f412a824f046e 0x284c3f08093017a 0x1fec1548ba301d3 0x7340e288c70b6e)))) (q (q (q (w 0x1eac31586290386 0x2442d087ff131a 0x1ddc4008bfd1816 0x4ce40187cf0ff2) (w 0x25d42ca845912ed 0x7e410187fd09d6 0x4d645c895505b2 0x7345d180e90ff5)) (q (w 0x308415382a90386 0xb6c09a85fd0c26 0x2442d087ff0266 0x1fe43e78bfd1816) (w 0x1e8440088030eee 0x8040fd86148123 0x1fe43e78a2302de 0x1f8404988cb0eee))) (q (q (w 0x8040fd893281d3 0x231c366823b0a46 0x18ac31480f901e6 0x8e2099c2d511da) (w 0xc1c09a823d0bfa 0x4d2099c13305b6 0x5e405e85dd05f2 0x70c0e682a30ff6)) (q (w 0x16842b087ff0266 0x232c5fe809301d2 0xadc15982af1002 0x1cdc50987e10336) (w 0x22c04888030572 0x12c3d087b9003a 0x254232401d802a 0x109c27784810117)))))) (q (q (q (q (q (w 0xb0c0e4877914fa 0x12c2f8854f057e 0x115a048c01d002a 0x4ce16280bd96e6) (w 0x302c51441358336 0x5b613481351746 0x5be134842717e9 0x7ec15681cd1009)) (q (w 0x1ecc4aa85b70406 0x91c0b885dd0bbe 0x28e413480810306 0x1cdc5d182b501d2) (w 0x5b40b78281026a 0x157c2bf87770ff2 0x2ff413483030ffe 0x2b0c216875681d3))) (q (q (w 0x18b42f181350e6e 0x3a42cb8bfd131a 0x178c304817882db 0x2254402416f8c32) (w 0x91c1708955118e 0x1d5c2ee85e10102 0x6740ca81730e2a 0x2f43bb87f902f6)) (q (w 0xabc14082b5039a 0x2e8c0b78b7d055a 0x165c0b681350e6e 0x157c2bf8bfd01d2) (w 0x200413483030ffe 0x1e843dc801d0122 0x8da00ac0150096 0x50453f401d9116)))) (q (q (q (w 0x296a025c141119a 0x19b42074091869e 0x12ac28b40e98bd2 0xb4a0b7c3b102db) (w 0x1dc05b41718406 0x15bc1f0854a8393 0x2b9427441d38ad6 0x12841d885168547)) (q (w 0xd561a283888597 0x263a1f0c0931121 0x17bc25f440f869e 0x139e29d876888eb) (w 0x122a279c60f04d9 0x128c5db453d862a 0x16b42ea81448a87 0x5dc445823a828b))) (q (q (w 0xc2418683f08a97 0x69406084f28a9b 0x3f44fe846089e7 0x15be18b89528ac3) (w 0x171e1148225158d 0x1c1a2eac7a90a49 0xe5c39045d98102 0x20722f4ca370e26)) (q (w 0x95c28b45ed8b3a 0x2e8a2f7c3ab095a 0x24c0bb460987ca 0x183e0058b888c17) (w 0x237a30ac6c10a15 0x13ac41f462f839a 0x27b43b54639908a 0x1f444ea87d68c7b))))) (q (q (q (q (w 0x2c7c5ea466d861a 0x9745104689839a 0x1ade24f857a8d6b 0x10620e4c2510391) (w 0x28342dd88f706d6 0x1b5601f80b28d83 0x1b66003800d175d 0x52a39bc28f0ddd)) (q (w 0x20fa3bbc003000a 0x384092477992c6 0x95e12b85428f1b 0xab22a1c02f024d) (w 0x1c405a47919296 0x1ea61348a208f43 0x4823d5cba11035 0x77c20b47b1807e))) (q (q (w 0x7345ac47b38832 0x1fac26987ec8fc3 0x1c00686608fef 0x3432346618016) (w 0x149a323c00b000e 0x23023fdc2690782 0x1ffe404877b0fa2 0x1e2c41487d91181)) (q (w 0x144c1148a269007 0x23061c880b6915b 0x15d230fc61f0575 0x27ac1f648cb8aa2) (w 0x237e1018a52919b 0x1aae10186ab14b5 0xf043688165082d 0x23ae10e860e91c7)))) (q (q (q (w 0x2d32476c1810ea1 0xbc45b44903839a 0x20ec181883e920b 0x2f5c38f49319082) (w 0x2f5c389494b8f86 0x258e1278b6a929f 0x259e17882ed16d5 0x25de0c081870e0d)) (q (w 0x260e0df82ed1505 0x24ea4c7c6ef17ed 0x1f244268767025e 0x265e0c3870e9277) (w 0x27062d2859f108d 0x27ae3e282031075 0x27b60de81bf04b5 0x189a502c0930f6d))) (q (q (w 0x23543e246278406 0x1fb4123871291ab 0x28e60c089f0946f 0x1d6a51dc1870e25) (w 0x4bc3834a5382fe 0x29864ec82470e1e 0x299624781c30915 0x203254cc3630369)) (q (w 0x100c4e8494b9296 0x345b5898e954f 0x2c003877c931f 0x6043944ae5801a) (w 0x13ac2b14b01830a 0x204c0a087c88ac7 0x2ca6040870e963f 0x2cae12682590c8d))))))) (q (q (q (q (q (q (w 0x2d060c381850e09 0x2d2e3f180850e2d 0x1c5c5a582470471 0x1fdc2c54b4b901e) (w 0x38c0b14b598fe6 0x644126830681c7 0x2d8e1758a0696b7 0x2b925c4c35d10c5)) (q (w 0x23ba5cfc2ef05d6 0x273c5234ba18dde 0x6fc4824ba59396 0x2ebe275820c920b) (w 0x13325b0c96f16c1 0x886110822b06ca 0x2052266c2ef16b5 0xfea5adc7cb0282))) (q (q (w 0x5043874bb78676 0x5dc0b980810e2e 0x2c261778b089783 0x1c8a49dc93b107d) (w 0x1f8a5e3c7ef0732 0x21024a7c7b7129e 0x6a25e6c7cb0406 0x1f8a0d4c00b000e)) (q (w 0x5cc0498a050282 0x3ac5414bed82ee 0x27de17889f681d7 0x128c51345598ab2) (w 0x2fde0dd825517eb 0xc1a113c22704b5 0x1eea5fcc18d1612 0x2da5fdc7510262)))) (q (q (q (w 0x8f41834bfd8142 0x25ce24889729803 0x1d6230ac4910c29 0x283a601c9f113d2) (w 0x227c11b4c0789a6 0x30264d1880e913f 0x1ee25a2cb450ff9 0x2f22605c7310806)) (q (w 0x94c5954bc98342 0x110e2218bd49657 0x28e25eac43701e9 0xc0c482443b8876) (w 0x15660df8558920b 0x2a7251cc59d15ed 0x16844b94a9d8b42 0x2bde0df8b6892e7))) (q (q (w 0x278a53ac1a714e9 0x62c5f749e3888a 0x2fc60d28bf096d3 0x2f3a151c46f0545) (w 0x10e44364bcf887a 0x6c60d8849a8873 0x272a24dc1a511b1 0x111c2f2486d888e)) (q (w 0x236621e88e28bcb 0x12a21ec43d1199 0x167c2c4404b886e 0x233621f8b04886f) (w 0x2f5a471c47114e9 0x167438549cb8882 0x5be128816e8e17 0x12a128c43f0f65))))) (q (q (q (q (w 0x88c307404b8b3e 0x10fe2c785308447 0x1c5c4098973101d 0x134c40d458f9016) (w 0x1c9420287048c1f 0x27ac123871e8f67 0x60c39c49738406 0x60c3834a758e2e)) (q (w 0x2c160be87628e0f 0xc1a5ebc2eb1751 0x5f43834c0d85d6 0x178c5cb470793e6) (w 0xe6c22149f39112 0x15362a687ce981f 0x1ef2608c22916b9 0x1c623dcc7b90802))) (q (q (w 0x1d0a4bbc97714a6 0x214440e4a53960a 0x304e0be875a960b 0x29c2b581110ad1) (w 0x1b1c35f85d10dc2 0x1c72088c39b138e 0x4422e8c833048e 0xc5454f41118922)) (q (w 0x276453b87208d7f 0x142c1b885048d8f 0x124442a88570ad6 0x10cc5dc845686e3) (w 0x5ec0ce86c690ab 0xb9409782d48d8f 0x1c3c040876a90af 0x237a3b5c7bb0ea2)))) (q (q (q (w 0x4443db4a9f84ba 0x235438787c90f8a 0x1c72088c9f30e62 0x4443f4892d0bca) (w 0x1ee43e44111936e 0x1ee61578c008bcb 0xc1a600c253060d 0xe5c2214c1796ea)) (q (w 0x1edc50587e29837 0x193604b864c983b 0x307e06f818b0241 0x2d2612c18b02c5) (w 0x69c2934c278082 0x87c57b4c29834a 0x2a2257bcbaf12ea 0x6ac0dc81ad12ea))) (q (q (w 0x164c49541ad835e 0x110422387e29857 0x218c1998466985b 0xcce001835d12da) (w 0x1fb2617c4470fd1 0x111c3f94c31888e 0x1106220877c9867 0xe3261ac3a1070d)) (q (w 0xfcc61a4c3780ca 0xe841f98c37038e 0x2b144494c35838e 0x1bac34886f91492) (w 0x1092562c65d08b6 0x111c3f74c3987e6 0x30f622387ea9877 0x224a562c53b1589)))))) (q (q (q (q (q (w 0x16fe2cb85850b7e 0x11061fa8c350881 0x14463aa85110f6d 0x18ec2fd81af10f5) (w 0x111c3db45fb865e 0x14463fb8510888f 0x18ee3aa88570f6d 0x111a4cdc48f1335)) (q (w 0x30d637c895f04d2 0x71c15c819b1705 0x111622280149707 0x23141b0887d0bf5) (w 0x186c30482a8987f 0x30ba304c6af002a 0x14e425284d30b7e 0x15dc2bd8c31076e))) (q (q (w 0x2e0c48c8b1d169e 0x30cc61d81c708ae 0x266c2b54c41855e 0x1bc430d86e10556) (w 0xfec32e80e70dea 0x165c559832b1862 0x30cc29d8c3d038e 0x109c32b89ee8cbb)) (q (w 0xf1c2b546f1838e 0xedc44986f90dba 0x165c5628c310de2 0x71c2138c330a76) (w 0x109c32e8c3d185e 0x14e455a43c7838e 0x134c61783b70b7e 0x26e461884a50cae)))) (q (q (q (w 0x115c1e38919163a 0x31042348c331876 0xf1e0e38427187a 0x1074252846714e1) (w 0x246458e8b4f0af6 0x71c21384571706 0x7522dfc2af078e 0x122c1a18929004e)) (q (w 0x29942b546f18942 0x1be430d86dd0556 0x29c422c85210da6 0xedc20e80e70de2) (w 0x165c19583f507f6 0x249a290c1c7084e 0xfd432b86f18602 0x161461a86ea8deb))) (q (q (w 0xedc20e84c709a2 0x14ec22b85970dea 0x16160e384271866 0xfe40738b7d088d) (w 0x71c2138a71083a 0x12442b586e50c36 0x30bc23385851862 0x16fc1e385970a42)) (q (w 0x71c2138c330a76 0x107453844479876 0x26e4252865708ce 0x109c2238919163a) (w 0xf1e3d383c7038e 0x33c5a781191509 0x21541fc837514c6 0x71c21483cf084e))))) (q (q (q (q (w 0x21545348a8a8233 0xf1c0e38429084e 0xaa44fd856a888f 0x1a64348861b0dba) (w 0x165c5c184911492 0x16e40e689128a43 0x148448c8b4f055e 0x46422c84471862)) (q (w 0xfe4073842910aa 0xcac6178315084e 0xf1c1e781c7109e 0xc1a08cc3c7039e) (w 0x6f40df829716a2 0xae45c087850252 0xcfc22a8429055e 0x11a432e43c7838e))) (q (q (w 0x116426a44479876 0x111c2458a710386 0x30cc29d83f5076e 0x29c461e44479876) (w 0x111c6178467158a 0x24641e8841d078e 0x227459d83f501ce 0x30c42138c331876)) (q (w 0x71c19b833d075a 0xe840e343c78232 0x4645dc8119078e 0xce43784119888a) (w 0x111620e8388878f 0x4646168ae71229 0x269c43e8440888f 0x245422383250de6)))) (q (q (q (w 0x71c1d08119185a 0x213a08cc119185a 0x11141fa41c78656 0x12140f48b228883) (w 0xfd2222c549093e 0xa4c0724447866e 0x211a072c123024e 0x203226ac5a10b36)) (q (w 0xa41fd45219812 0x16744224549805a 0x16743f645858b36 0x4642c286fb0a22) (w 0x24bc04187168a23 0x46460e81191416 0x4640a084168b2f 0x16fe4f486710b73))) (q (q (w 0x195e5a08bad0e75 0x203c3ac84d31459 0x268a32ec1190b0a 0x1bac25f88cd059e) (w 0x222443789890cee 0x464269859d1776 0x246048880e8dcb 0x1ad608c86b516f1)) (q (w 0x275237ac6250865 0x19c446646f9876e 0x734300823a8df7 0x24c10186018232) (w 0x1bd637a842e8f4f 0x1d84372c34f0dc9 0xb3420b48558ec6 0xfd42b28a29076e)))))))) (q (q (q (q (q (q (w 0x227419b8a1701ce 0x283c0ca84570722 0x1fac3f88b590a22 0x239447b87f70fda) (w 0x144608c8585141a 0x1ad617281370d69 0xfd4449c3b70b71 0x65422b8913866e)) (q (w 0x23dc28886b510aa 0x46437a8585141a 0x116458d801a8a23 0x14e42dc83b70a5e) (w 0x23dc3fb87eb141e 0x4642c28a0d1322 0x246372809090ab 0x288c0bc80930411))) (q (q (w 0x191406280bf0bf2 0xd441a382e3152a 0x296c2dc804b080e 0x20ec41f8a350282) (w 0x19b4048881b104e 0x22042de88f710aa 0x146c1f28599141a 0x1bd428881190b0a)) (q (w 0x238c1a489e48123 0x1c2c12484910ffe 0xe4438b82e3142e 0x151422b83af0a42) (w 0x6544c888e50a8e 0x161432e8a0d180e 0x4644068813101e 0xe5c1de8a34818b)))) (q (q (q (w 0x203406288070232 0x2443f1880f1026 0x16e2048c6f50b0a 0xedc062ca0d11ee) (w 0x226c0dd89608493 0x2bcc23184f710a6 0x283447b8912868f 0xf4c13843518232)) (q (w 0x6541a88456877b 0x10bc37a85850866 0x142c123801a86a3 0x115c1d783910e2e) (w 0x202c2488433032a 0x21bc35d8813068e 0x144608c86f5101e 0x2aac2c482810ad5))) (q (q (w 0x117c23d81d901de 0x142c20388e90bd6 0x201c1cb8a351402 0x1b744d581050a22) (w 0x21bc37e88e50d76 0x1f4425a851b141a 0x12443f1877b1012 0x161404883471016)) (q (w 0xd4440986f5101e 0x33c45140918232 0xfe45a78537020b 0x39c44e845686a3) (w 0x2cda288c17902f6 0x12941958b730a52 0x65404a85c508ae 0x17e604884330a43))))) (q (q (q (q (w 0x14c2025c8b90095 0x19e422c85bd153e 0x5041a788cd0d56 0x61407684388cbb) (w 0x17e62fc842e8cdb 0x14bc29882bf0779 0x24c00d43bd8aee 0x119412483508d57)) (q (w 0x92608c85f90122 0x15cc219833d17b1 0x88417780e286a3 0x40c001877714f2) (w 0xb141fa83d30a52 0x115c5b98337113a 0xd442a88433032a 0x312071c0910492))) (q (q (w 0x38c21742218232 0xedc0c185be81c7 0x1c841fa80e70e86 0xebc19b889d058a) (w 0x10cc0ca845716e6 0x38c2cf859d103a 0x2032071c0910dea 0x14a46038a0f1526)) (q (w 0x65422b833707ea 0x16741a885390866 0x24437a80e3101e 0x2132048c42f0232) (w 0x192c2dc40e389aa 0x39c1db81410106 0xcdc44e872707ea 0x10cc0ca8457075e)))) (q (q (q (w 0x46404888150fe6 0x183c40e4091885e 0x1f8c1cb880e8493 0x1356042862e86a3) (w 0x4644ea80f50ec1 0x3d608c8a0d11ee 0xedc1fc80e71805 0x46444485e301ea)) (q (w 0x1c5c5ca8a7681eb 0x46444480f50bc6 0x16fe1d78a1e81eb 0x21ba196c32d111d) (w 0x33c29b45f98232 0x1194307c3f906ae 0x1b961db864b8b8a 0x46450688f70b72))) (q (q (w 0x46446881728e17 0x37c07f81228eef 0x201c32e87e48fff 0x197441d48559036) (w 0x24c2437c80f0fda 0x23462d187f10cba 0x238e21883ad1625 0x21542d188d11025)) (q (w 0x252c10182d890ab 0x105c33c88810b7a 0xb62468c1190282 0x2e545cb89139176) (w 0x26dc468880d0406 0x10c4459817b033a 0x14c4297825d076e 0x46400d88e308ca)))))) (q (q (q (q (q (w 0x14cc07f827091a3 0x16843f648e387f2 0x168441d49158fe2 0x16844074919907e) (w 0x238c46e49299026 0x23761fc8a2f0a66 0x1f8c5ca809316a9 0x204a471c1190442)) (q (w 0x168448a89190cba 0xcac1fd80e711c6 0xf4c138853108ca 0x6c43788dd076e) (w 0x119232ec1191306 0x1972437c52f0b8a 0x2ada32ec09111a2 0xbc08181d5031a))) (q (q (w 0x1194589889d13b6 0x1e9c40548d185e6 0x19dc2dc87e3101a 0x2bc43d3c1191112) (w 0x13e400d885511a2 0xf4c1db842d0afe 0x46432e809110de 0x10b4484870a90ab)) (q (w 0x1c2e04888550cba 0x11643858b031019 0x2424138801b0a62 0x21bc1e988551306) (w 0x10b4179859509a2 0x197608c80910cba 0x1c2e3f285a30fe1 0x21565d485a30cf5)))) (q (q (q (w 0x105a437c255049e 0x4644db81410f06 0x734076854a8f07 0x203440587390406) (w 0x26dc30783b70f06 0x5ec0ce819b08ca 0x10c41d688b31626 0x1c5a3c1c1190036)) (q (w 0x1ce42df80f502fe 0x1d6444485e31786 0x3d608c82210fc6 0x67436385a10e49) (w 0x29dc073889d08ae 0x1aac1bd45bf9326 0x16fc0bd84570722 0x19e433a88811162))) (q (q (w 0x24a42dc834f0282 0xedc07a89151232 0x1e0c21881190c96 0x1de42d1881a81eb) (w 0x16fe08c801b0406 0x1aae40985a3100d 0x8ec2fe88f70b72 0x1c2c04981cd0b7e)) (q (w 0x2bc400d87a71246 0x3143f146c78232 0x242406247838232 0x223c3c040c58232) (w 0x294400d87a70656 0x314403880f146a 0x14a436389090f06 0x3d4216864b076e))))) (q (q (q (q (w 0x3d608c865d0122 0x172228cc24f0a31 0x10c432ec8b30602 0x14e406785328d8f) (w 0x6740cd8111150a 0x171419b845702f6 0x44608c83f907ea 0x1a06231832b0d01)) (q (w 0x1d6438b817f13e5 0x1e0e08c87e30126 0x1e0a3d3c19d17e5 0x1e9c08883b70442) (w 0x20dc2d088328223 0x1e0e4d589528443 0xc5422c81790bbe 0xfe41fa860f01ce))) (q (q (w 0x1444448488f8232 0xedc2dc86791102 0x24a40a08221111e 0x1a043d389b70222) (w 0x24407a86c70036 0x221c5a541118232 0x44421845118b1e 0x13ac526899c8223)) (q (w 0x1fb452487e88b1f 0x5040bc80930fe2 0x222437e85e31356 0x1a5452448878232) (w 0x203c4058093072e 0x221c3f18813100e 0x183c073831508b2 0x242400d83f907ea)))) (q (q (w 0xbcc340842d0b1e 0x46407a80910222 0x134435d8a008d2b 0x14a423d85950d22) (w 0x228c5a9469188b2 0x1634526488784e2 0x10434888870a62 0x124439c8511031a)) (q (w 0x203c405866d039a 0x3143f18813100e 0x1a0434a83b707a6 0x44421682f30b1e) (w 0x46404880f50036 0x18b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,1753174),(13,770094),(14,1292559484488859662),(16,127242025229758921382625287),(25,127558852821160),(30,720660063086346375),(37,126039482375448200147861563),(43,30226318708691662163992582),(44,126033247002113479417102347),(52,1094504467595583665),(55,16616688715103144019930474951534026758),(63,1139543212648308912),(69,136905574138083),(72,9298253507720262565947),(74,16712106215),(78,13825605775),(79,14362542231),(86,139104932528309),(94,136904298660000),(98,9150679555130586153019),(113,1135043461646393468),(114,5903660749251633365128),(116,297135835857889432578000699416),(117,9335151511563211866289),(119,309521584144435491191057088546),(125,132506722099345),(130,12416606359),(131,12322934001327489499150),(140,95),(153,136904298463385),(154,16711950489),(161,123709420740631),(162,1825580289944514897476308764278790),(169,38689574254271261716135983),(182,136905372598448),(183,136905372311697),(184,11585037196439035723823),(207,80273610948643),(212,98967590600871),(213,94018043199622),(214,74962367019223544285446278),(215,124804368777350),(216,911232676960712175905661231149),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(227,133606166716631),(228,72845455256526777952116878),(231,133605361377487),(232,10847144907794660253702),(233,7627107077052457967525339045756980),(234,11275657350),(238,145138152308745),(239,284756435538809092576119111686),(247,116009685147786),(258,2170465435547780508135207559380998),(259,13355924648406880313355),(260,10994736874783114616842),(261,10994736881380184383498),(262,129758144512172),(265,3367548648892260790728930442054176270729756678),(272,1117024664419311718),(273,130304208887976),(275,1080994214576455824),(279,282281160218219465731658104847),(292,8855491120847081283680),(296,856689267492555756559959015430),(299,1085494517682217105),(310,11289920815357093109778),(312,12081062034),(313,16241819827),(314,16443400371),(315,16241811602),(323,127243722429311588778786836),(328,106695636356534346296451086),(331,12684796050),(337,307042983687456028022492430370),(355,136904768299161),(357,132506654736529),(385,16980582641),(386,4722789854223926640666),(393,1805998431794724930),(397,136904768422005),(399,1468220762757849094),(400,1468229558850871302),(401,9298253519816232853706),(404,114363101986951),(406,14429659271),(408,968388282986668167),(409,8929282597998270988423),(419,623995230898868875572763353294),(424,8855419053355559501905),(426,936862535235256395),(427,133605831098514),(428,12175328513094859710474),(429,12175328519691929477130),(435,8634062630277010899082),(440,511845831598317143719820537812029953998895),(442,1094498968963571890),(444,53199119357155448965939336),(458,1585329197751590944),(476,127006881923177),(478,1121530463943147735),(481,132505581248714),(483,16174866593),(484,12470404365078758055954),(485,12470512451469814947858),(486,12470512453668838203410),(496,10551947481162623344672),(497,1418702610219556924),(500,157236001505294),(507,986406529182908563),(516,133605092409491),(518,1117015867252736089),(519,109411771653779054783848495),(528,15705137307),(538,1288079527045980192),(539,1711436585662947388),(540,4169401053256077279254),(541,1288082823701569558),(542,56826525286097205461726639515913764870),(543,9335147006313780191410),(544,8080642292567770710158),(545,12322888959833724805134),(546,9298280541963685781730),(547,14430126289),(553,4722803383716452892704),(558,194620672491619),(559,194621209395299),(560,157236001505306),(562,15705358563),(563,16242229475),(564,16242262243),(570,109415461452963107158966287),(571,262474119626695491017844785186),(572,1094503917571096746),(576,1099011914909565142),(586,16175079577),(588,931039717589282765553613455448),(589,247607957310045204831870730246),(590,891425031574052344718489354278),(595,9187577554025263235241),(605,1053962174002225302),(614,101166680875153),(618,38689426680329116661964817),(620,34760602292582298973306927),(622,8966104026352293486731),(626,11879637135),(627,9297861641219789971484),(628,13429788193594314162220),(633,282270278373146871828672757766),(647,130307833077937),(652,1085497268139327661),(654,1094504467595583690),(655,114852675792885822152736819),(656,9187573050425501999261),(662,9298212923638247186507),(670,127558852329543),(673,6789154008234084860039),(676,14429577351),(677,28411490944058791521599502),(678,1540348726613663766),(684,1139547061408850093),(685,138554908754109),(688,391843957262516250),(689,1139543212648358057),(695,13208332681419566997551),(702,2535600816102142132265419658395682),(705,14942159963120948363279),(706,136355549028477),(711,626471111014333117122953724092),(715,65894057876144377401966614),(716,28992077918),(723,14351864145614343323654),(724,16175079457),(725,14499438098204019736582),(726,14647012050793696149510),(727,128451098641342737766514699),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,3449143),(732,190221619183675),(733,576514084926259232),(734,3547451),(735,9150639026026702135339),(736,14315123789751604543522),(738,15503909074),(739,1121528813870096557),(740,139104396075184),(742,3481873),(743,3514641),(744,8855473062466562695215),(745,3449113),(746,13651712112015071395890),(747,3416349),(748,702640709861343247),(749,3383583),(753,3514655),(754,1117015867252219962),(755,14794739135668052885538),(756,1080977169931051089),(757,3187043),(758,1080987064529297504),(759,1121528812259319953),(760,139104933011640),(764,3383424),(765,1040449725315235974),(768,576517380306714638),(770,316946806048744545341571121166),(772,1634924322680668210),(773,10551960991960700026902),(774,11326751249810657181730),(775,133605831139538),(776,1787984033285242946),(778,38690090848697360352673840),(781,3547447),(783,297135834677144667480610062360),(786,16175079581),(787,32340979549720044529565710),(791,4722830405311532490766),(795,80273610948709),(796,9335169524304802873450),(797,11585483105583132950578),(798,3948013102772791779342),(799,1824012830304206914),(800,1035908187906162790),(801,1089951383434608754),(802,1837523629186318402),(803,1080962878159519856),(805,133606368010450),(806,1058460275534078091),(809,3023183),(811,123155504037921),(812,3514703),(814,139104396075233),(816,810742502202245148),(818,3468240114926466834446),(819,2842967),(820,3449175),(821,3514711),(822,508960089508798489),(823,3383643),(824,2842911),(827,3514715),(829,1116991675178483832),(832,133606435250391),(833,15200693644017212915800),(834,1053922586415644778),(836,255044061059643080644407713806),(837,563003285842886688),(841,2974055),(843,4722911475605470642232),(846,1544798451580682290),(847,70374650470470),(848,136904701190297),(850,1094498968963571858),(851,2973999),(853,1117015867520983130),(854,2974031),(858,8965694149300729634845),(859,136905372786872),(860,563003285842821152),(862,936862532081139847),(863,14428987415),(864,38689205319406831163146266),(865,1085481323206942862),(866,136904701657295),(867,1139543212648251548),(868,968387732895285383),(869,287236849347309189185243791398),(870,3449203),(872,12618090910408166268950),(874,53198971783200660266270860),(876,810742502202146832),(877,15089733922307694616582),(879,38690238458685894813351992),(880,3449209),(881,11275657359),(882,133606368010323),(883,136905574211810),(884,1139544312226742453),(886,14942272563556993163270),(887,98968060395688),(888,132506722033825),(889,133605092876435),(890,16913408218),(891,4722911482202540408888),(892,950329897300746319),(893,1292591923034972186),(894,28186771550),(895,2951834874649145196561),(896,16712106209),(897,316949223900487379383126261798),(899,85772108693537),(901,1117015866715676750),(902,8597119583838905966732),(918,684627416971264024),(923,134702188298408),(934,6678442016945235722380),(935,896342341883292443312474710090),(949,86446239585502833955692576),(950,28413114401664562478006298),(952,80273610948666),(954,927821796849270862),(955,252222472001372182),(956,136355146301483),(958,981864992377716826),(960,127008761233542),(961,1896072074549051439),(962,6789212555029442142344),(964,1053962173532463302),(966,6789217058629136621718),(968,1844886099645736075278),(970,12685041810),(972,1135006073687965820),(973,37783101309035418944249882),(975,1053965464549842987),(976,62870046285209169762017416),(977,132505044336838),(979,1843345),(980,4722884448507866341402),(981,8634085152673193787467),(984,55616823422429918951276689),(985,9150269686874108518416),(988,103364830896177),(1008,13208337187767973437487),(1019,8855491110951476633678),(1021,13651108582384393183291),(1023,7932820613957418115208),(1025,72539681625894415052931112),(1026,4125806661722910743014263376384913609589063714),(1063,133605361377478),(1064,1008885488952279089),(1065,15503999142),(1066,9150593965844059193473),(1067,1414199006430904349),(1068,13893189774),(1069,1360113478899417105),(1070,1400645875545718798),(1071,2941231),(1072,9150621011627119288416),(1073,129207784521866),(1074,123151745507355),(1075,1094503917638443206),(1076,13872496542763753201752),(1077,126458467762203),(1078,576504186167099414),(1079,9150670551227517247617),(1080,32644945066125572801159182),(1081,32644945066119525420056590),(1082,657601420891938867),(1083,3481959),(1084,38689869460746878073749542),(1085,1040455773166624934),(1086,118211460325511),(1087,1612398074918617126),(1088,3547423),(1089,1950110317845626894),(1090,1360143715536330794),(1091,6604655040650330390664),(1092,28723642462),(1093,2482463),(1094,1040455773166624902),(1096,1288079525166710798),(1097,190229672321083),(1098,11142315338119512449038),(1099,1013423728900579470),(1100,138555110105273),(1101,15503909014),(1102,14430118038),(1103,28411527860067136100843534),(1104,157236672536590),(1105,12416606354),(1106,74962440810706743259365583),(1107,7490080713748104462364),(1108,103914385932346),(1109,132506252337312),(1110,9298244509318241558704),(1111,132505043869801),(1112,3481935),(1113,16175079584),(1114,2744623),(1115,2842939),(1116,3416379),(1117,2580767),(1118,1134987379708313724),(1119,1008886590141939808),(1120,6493974569610265067601),(1121,15101190304),(1122,1040449725382910154),(1123,3481903),(1124,170436717756438),(1125,1121529913448792245),(1126,1558304301049831450),(1127,2810167),(1129,2810143),(1130,1080943079298834479),(1131,2547999),(1132,104584701487575831778353185),(1133,117658147283078),(1135,11585037213481465954351),(1136,3547439),(1138,3416445),(1139,1121484278414344328),(1140,1747451636638908482),(1141,98967926169768),(1142,85768417001505),(1143,1139547611231699122),(1144,1094504467595583658),(1145,3383631),(1146,2892111),(1147,3416411),(1148,4464337263413011095566),(1149,118211460325518),(1150,9298172437973059895374),(1151,139104933011688),(1152,2744607),(1153,13208386729564038815791),(1154,139104463233197),(1155,138555109933185),(1156,136355549806721),(1157,1135039057694302232),(1158,8560329696078256980112),(1159,936862535235272838),(1160,576512435457507354),(1161,1292565532004139034),(1162,1117024662808698958),(1163,13208413754460270542886),(1164,1117024664687747178),(1165,1878064824006098994),(1166,4722789847626051567654),(1167,1396179110363332646),(1168,127008023109782),(1169,1117019166458519654),(1170,28411527860064937077555214),(1171,132506722033840),(1172,1117024663614005338),(1173,16175169712),(1174,126454307012635),(1175,576512431497592846),(1176,1053910490579599466),(1177,29922832695026112912244742),(1178,1044962121573064870),(1179,129206173802669),(1180,1040445877024571527),(1181,94909975115782900746747951),(1182,136351858401432),(1183,132502963200105),(1184,15638126742),(1185,1035947767102824487),(1186,1594332548849590311),(1187,113812742193233),(1188,2066260542078180442126),(1189,708172432675113965813150113824),(1190,6383294111765882896523),(1191,708167596529113642929278541856),(1192,549957784193497929607120731413282958934050),(1194,3416435),(1195,203963165458454),(1196,4280162592937591848982),(1197,11142315338119445266446),(1198,13356510121307851415599),(1199,13651153631026661179442),(1201,1085492316847087784),(1202,16443654333),(1203,139103456174248),(1204,1035951066040360999),(1205,128107064975502),(1206,1058466322848465038),(1207,129207784038539),(1208,1661854653933207566),(1209,72544182901655031775617067),(1210,1139543212648317098),(1211,123155772473377),(1212,1135039612953682062),(1213,132502963167313),(1214,1666395090623021115),(1215,127008022642823),(1216,114362497957993),(1217,1139544862251368629),(1218,1414199006430928938),(1219,139104933011682),(1220,3481963),(1221,2974011),(1222,1414193508939948058),(1223,8966099522201434030248),(1224,3416427),(1226,6235720152578331345032),(1227,79171347234849),(1228,132506990731472),(1231,9298248997517256466510),(1232,1058466323049865370),(1233,1711436585461702716),(1234,127007553347726),(1236,1094495120404332698),(1237,3449191),(1238,1040449725315760270),(1239,118211460325578),(1240,968389382498762887),(1241,1844890605994411081750),(1242,15101190289),(1243,113259361722383),(1245,3837386676579871350806),(1246,1139544862318100653),(1247,16711614569),(1248,138554572284001),(1249,133605361377430),(1250,1058466322915647686),(1251,111225898279992691517685777),(1252,16712106153),(1253,10551947470166701637649),(1254,13356465095208189386826),(1255,113260167282715),(1256,576514084926324768),(1257,127008023134415),(1258,576519582283087951),(1259,563003285842837578),(1260,131951865233435),(1261,15503859878),(1262,1099011915513651410),(1263,1292566082363932698),(1264,3468240114926466809870),(1265,391843957262516238),(1267,1121528813870252208),(1268,1288079525166710806),(1269,1080992560945946667),(1270,131953543487632),(1271,1135039612953886928),(1272,10551960980964577091606),(1274,936862535235461264),(1275,139104597401773),(1276,262466865186225991416331452422),(1278,157783677091862),(1279,1135030261869674529),(1281,136905573933240),(1282,113253590360079),(1283,1089970077414260850),(1284,98967590600762),(1285,4722789871266356789270),(1286,27918336094),(1287,576529479565672542),(1288,55616491349509745386070151),(1289,15101190297),(1290,28455207006),(1292,15101198489),(1293,9298276039463032791218),(1294,9003105598138634920070),(1296,4722789854223926706202),(1297,4722789853673566847002),(1298,4464634545523806421080),(1299,9298244509318241452204),(1300,576512433108434966),(1301,4722911470107442429977),(1303,14430126215),(1304,1094503917571063974),(1305,1094503917638443174),(1306,62128917250127),(1307,8855364976073895190575),(1308,13577366650333038387277),(1309,927820694585720865),(1310,8892389113150192607367),(1311,238047623168022),(1312,14430126151),(1313,188022394642514),(1314,132506923172013),(1315,576512431497625622),(1317,136904701657257),(1319,136905574195431),(1321,1080949682677350433),(1322,132506722246832),(1323,129758143275051),(1324,1711436585998639164),(1325,190221619118139),(1326,4722888963654916227154),(1327,12507189738243388162054),(1328,8855139796090580492315),(1329,1135043461848514770),(1331,132506990682320),(1332,133606300934359),(1333,13651113095329869389883),(1334,224308023312483),(1335,170430141235250),(1336,1135039063265132746),(1337,1062978719844090062),(1338,981868291314892833),(1339,1288072926284955665),(1340,136901614207111),(1341,1558298803491651610),(1342,1139547611231781052),(1343,8458366497383761163935109255495706),(1344,247615514129579598823825883142),(1345,9335151511563211866284),(1346,118211594092690),(1347,9298280541963685781712),(1348,9298276039463032750258),(1350,2951834874648943869969),(1351,1049439878985752726),(1352,1121529913650503895),(1355,133605830893749),(1356,8670956114573656211590),(1357,16711999641),(1358,13577348635934797389872),(1360,2028466291749552967052931537059858),(1361,132506655146153),(1362,720660063086346385),(1363,4722803383716385390617),(1364,492747810991224017340240771176099479879714),(1366,84122707067025),(1367,16712007841),(1368,252563344687434976083396608006),(1369,1135039612953878753),(1371,103365435777184),(1372,14429634643),(1373,16712106041),(1374,118211594018951),(1375,132506990542953),(1376,1765467134794194950),(1377,1288081172420837401),(1379,1121528814205984944),(1380,1139544311555596466),(1381,132506990543021),(1382,32040223946947669793529866),(1383,127008761233513),(1384,1896078671618916402),(1385,1751936541212729354),(1386,93702893078760104319565851),(1387,9298276039463637147858),(1388,16712081577),(1389,133055538454726),(1390,8265069165717538734161),(1391,1139544862318485692),(1392,14430126287),(1393,8597011493599558443158),(1394,981883686357368922),(1395,133055538454735),(1396,113652604392412726822567977),(1397,136904768807138),(1398,15053056623988175429650),(1399,133056410894551),(1400,132506655146199),(1401,8966180598543021719758),(1402,16712097973),(1403,9335169527061703123170),(1404,132506722107537),(1405,133055538454737),(1406,14351864159359312551942),(1407,14429085719),(1408,85772108308513),(1410,1080987065535692849),(1411,1666466566462398514),(1412,103915124400267),(1413,1058470171206344843),(1414,132506990739601),(1415,14429634631),(1416,1085470876638642321),(1418,1121530463943221479),(1419,76473487400253688167137486),(1420,1089994819513278624),(1421,13355929156955920621615),(1422,138555177189617),(1423,136354072559643),(1424,1044962122311016615),(1425,9298280541963685331113),(1426,1612416766616059942),(1427,6973698010165114249352),(1428,79168729899023),(1429,98967925956720),(1430,16711360617),(1431,1139547611231772903),(1432,16712007833),(1433,127008761233547),(1434,1058466322915647630),(1436,1116976276444995642),(1437,138555177189585),(1438,7896134288640320413774),(1439,6789163015433339715729),(1441,9335137998015014060238),(1442,8634085150470546735193),(1443,15100805257),(1444,1139543212648366305),(1446,13208386729564038815782),(1447,136903627784376),(1449,6789217058629136621704),(1451,129207314800782),(1453,138553095847963),(1454,9298240006267967209642),(1455,9150675058121249792105),(1456,129207784562827),(1457,8929075406574271570034),(1458,13355924648408021327914),(1459,13651113095330339184727),(1460,1013423726149181585),(1461,124806650757288),(1462,8929151952371149840465),(1463,113643749955257346237980728),(1464,133605361377415),(1465,16711819448),(1466,9298240006267967250602),(1467,563016481593081916),(1469,16711999657),(1470,1396179110363332630),(1471,1121521114201555112),(1474,810742502202212376),(1475,1053941280395296874),(1476,1058470171944542346),(1477,927840490828922958),(1478,1035941169227751463),(1479,289708195511483172388931690502),(1480,136905372401833),(1481,16712081592),(1482,119857236893723),(1483,86446239585475346231984142),(1484,111834825621627466419028018),(1485,3039519),(1486,38884340828268089574263395282218909710),(1487,981888633891168346),(1488,76473745663672969002844328),(1489,14362542103),(1490,62265435670816832381779990),(1491,14430126103),(1492,1008905284121591904),(1493,85768014348315),(1494,123154966257689),(1495,1139543212648317100),(1496,1035926881885814886),(1497,569498362565505945844618485792),(1498,232756908816962640674497576974),(1499,14429634697),(1500,133605361377489),(1501,233104854622302),(1502,170430141235238),(1503,103365905481785),(1504,86446239531432149898231830),(1505,1288081174434127897),(1506,1396148322628190227),(1507,8929151952371149709393),(1508,1819518574713471015),(1509,1008919572671488015),(1510,1135035757279698987),(1511,827014676888993628745944915982),(1512,91282533492991351870316558),(1513,109412398870107956040917039),(1514,12765583798204147130397),(1515,8264992619920727711840),(1516,15101198493),(1517,76171477324297712480788658),(1518,15089981642828732006434),(1519,13208413754460270772271),(1520,1040445877024596103),(1521,1914089222441812010),(1522,21270183481375530474336862734947532834),(1523,1121530463808970936),(1524,4612194984015730294826),(1525,1085497267669303441),(1526,86446239810655326795202582),(1527,123708950970513),(1528,30225580726323877744304167),(1529,15100805265),(1530,76171219020334484220641449),(1531,1135039612953878697),(1532,6789194545029046280331),(1533,119857236885531),(1534,515045322516402917370663878790),(1535,28411970635968100255842318),(1536,846777896358117521),(1537,86446239585475346231984150),(1538,117661100073106),(1539,4722929496602325114974),(1541,963853889651286074),(1542,828761849050955933),(1543,100949475365900790123339790),(1544,76171182140359338062487722),(1545,1008892084880678937),(1546,133606435250342),(1547,623994324019996167825358405792),(1548,1058470171139195019),(1549,100949475365906288218857486),(1551,55616380669045303061651592),(1552,1396182408294162473),(1553,7870342485614900686633916969615394),(1554,56825306493165181198278796),(1555,7674566194725924225164),(1556,203417369329699),(1557,139104395698352),(1563,936862535571259531),(1564,8080642289268698595479),(1567,1058472920455184591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209577 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d62d0839b0e49 0x1192088c14105a9 0xafc5b589f7094a 0x17c42b989c9077a) (w 0x24604880c50a9e 0x1192062c4f10a31 0x14e43a743bd894e 0x283460389d51322)) (q (w 0x38a288c119069e 0x5f439a40e38b0a 0x73438e45198eaa 0x1a560dd8bf48d23) (w 0x1bee08c86fb02e9 0x1d3e3f2859f0fe5 0x1fcc3f587f70979 0x1f142ce85108fef))) (q (q (w 0x2443db87c30f96 0x144604887bb0dea 0x1f0237ac45910c5 0xd1c38788d509aa) (w 0x10cc0ca87a71166 0x1f242cd87b70a22 0x46400d80910f96 0x235426a4347885e)) (q (w 0x1c3c3e2859d0036 0x1f2c3e087a70c4a 0x10cc29080910f6e 0x20ca1a3c3470232) (w 0xd1c21744d5839a 0x27042f68822868f 0x115c0bd876a8a23 0x6c042837b0722)))) (q (q (q (w 0x22c43d381190e1e 0x105433c86751102 0x192c3e183b7069e 0x148608c842d0f76) (w 0x271a2f6c0830e1d 0x23542d0849112e2 0x2143e486c70f8a 0x6c04887b70e1e)) (q (w 0x2dfa325c119068e 0x261c2f889c913ee 0x73432586c78a9e 0x1e9c00d86810f82) (w 0x1edc1a3842d0a42 0x14ba290c1190122 0x192e3e184650df2 0x275237cc1850e61))) (q (q (w 0x1f242d187c30dca 0x1edc3dd85210f7a 0x25432546e58122 0x153c18187c50b4a) (w 0x1edc3dd83470dca 0x25604885210f7a 0xa42325c5210861 0xe5c21c839501ce)) (q (w 0x45c0b142918232 0x2cc44e80610873 0x181411e83070176 0x1043ff877100e2) (w 0xcb414881870e1e 0x28143368731031a 0x1a043e081cd0922 0x163c00d87c5072e))))) (q (q (q (q (w 0x1f242d180950f6e 0xbcc04885210f7a 0x1b1c08c83470c96 0x2442048c347012a) (w 0x2dac5d040958232 0xd1e4cf87f08523 0x5ca1f1c3e305a9 0x4640bb41738232)) (q (w 0xfae08c83ea82ef 0x5d2227c119089d 0x4640bc41758232 0x106608c841882f3) (w 0x105220bc119082d 0x46422844158232 0x113608c844c88a3 0xfc21f7c11907dd))) (q (q (w 0x4641f643f18232 0x106e08c841a87db 0xdf21bdc11906f5 0x4641bf437d8232) (w 0x148608c892e86ff 0x27822c7c1191249 0x4644e8464b8232 0x1a0608c89f08cdb)) (q (w 0x28aa363c1191451 0x46437b46e58232 0x166608c85988def 0x283237ec1190df9) (w 0x464444476b8232 0x222608c8a148fff 0x291a447c1191445 0x46400d48d18232)))) (q (q (q (w 0x114e08c84528037 0x297243cc11910f1 0x4642dd48dd8232 0x238e08c8a248b77) (w 0x2ed2488c1191585 0x46450749258232 0x254e08c8b96925f 0x2dda4b0c1191765)) (q (w 0x46451049718232 0x1db608c876c9327 0x2eea4cdc1191785 0x4645ce499d8232) (w 0x269e08c8be8933f 0x29fa0a9c11902a5 0x4645f249b98232 0x274608c8bfe9383))) (q (q (w 0x18ba48ec1191239 0x464344462f8232 0x1b0608c86c08d13 0x220a182c1190609) (w 0x46455348838232 0x199608c866493ab 0x252a3d4c1190f51 0x46444f494b8232)) (q (w 0x278608c8c06913f 0x152a4a7c119129d 0x464601454b8232 0x27c608c8bc093cb) (w 0x2e9234bc1190d2d 0x4645f649f38232 0x153608c854c93f7 0x282a30ac1190c29)))))) (q (q (q (q (q (w 0x4643054a018232 0x210c181884a8233 0x163a305c5a50b3e 0x178c53b4a0b839a) (w 0x28fc34c4a0d8c5a 0x285633583ee941f 0x5b250bc1cd0f21 0x234c1f8416d849e)) (q (w 0x12ac55788b291a7 0x28862768464943f 0x1edc3e1863d0ea1 0x156c2bb463d8f76) (w 0x288e1818b1c8ab7 0x28961a78bcf0ff9 0x27a60b989e91755 0x5da38ac0810e29))) (q (q (w 0x1afc1be4a298106 0x28ae2138afa8d7f 0x1106192844115cd 0x1142516c0970719) (w 0x29261ce8a478cfa 0x1142526c09306f9 0xe7c0534a518726 0x2406480837c94bb)) (q (w 0x5da532c12f02e9 0x29de040801d803a 0x2b1a47ac8f508a1 0x17e433e4a7f89da) (w 0x2a2e2d18401089a 0xbac0ac8995140d 0x78c48e415985de 0x21a4101847d0576)))) (q (q (q (w 0xf741ef89f9063e 0x192432f83cb0622 0x160c2d580010c46 0xab4155826704be) (w 0x1fbc4d68835039a 0x5e420c8093011a 0x19dc30d86dd10ee 0x17e444483e50bc6)) (q (w 0x236c04a87ff0b32 0x4ac073878f0fb6 0x94c50343118b4a 0x45c07080b3099a) (w 0xc4442143cb822a 0x46c5fc431184b2 0x1ebc18880b3007e 0x52403387c71022))) (q (q (w 0xc024807100c2 0x281a024c7230e8a 0x94c0948067857a 0xf2c059824d0623) (w 0x55403b831091b7 0xb0403343118eca 0x1dc188830700cf 0xa4012815911b6)) (q (w 0x1d1406680490c86 0x4a2012c7650e46 0xbac0ad8a07007e 0x12603b8067060e) (w 0x281a0acc0cf04ed 0x12412980af16a6 0x1263b2807700ce 0xbac50382530da9))))) (q (q (q (q (w 0x1241e5816305de 0x31c14b40498eca 0x178c3ff43118252 0xc4236ac1790797) (w 0xc1c1758a07007e 0x3843a6431180ce 0xc440548253140e 0xbbc21c84cc8153)) (q (w 0x9402480a900ee 0x6043a287230eca 0x960bd8185030e 0xe4444e8a8b1001) (w 0xb1408e88490176 0x1dc17784cd02c6 0x2cfc5034049849a 0x2a6024806701c2))) (q (q (w 0x4840b1803f16c5 0x2a602480670152 0x3840ad8c01140d 0x3034503431180ce) (w 0xc44090803f015e 0x12602480670152 0x61c0c087230eca 0x1c0a054c02502f6)) (q (w 0x20d45af8317039a 0x20043f7848b0802 0x264016802b0f5e 0x18419e86430a92) (w 0x47406f80b30176 0xb64248843055e 0x47401683b10175 0xb1442485a3154a)))) (q (q (q (w 0xb61268077099a 0xbac0ab87b1140d 0x1e34503412180ce 0x19c090830704a6) (w 0x6043918765005a 0x2a4012817b030e 0x940c28744804b 0xb65f882aa804b)) (q (w 0x207a033cbf10471 0x115a054c0250b52 0x8e441a81c313b6 0x1c8c12380810c5e) (w 0x16744ce88c70f4e 0x9440f817b1096 0x2a605488430f5e 0x1d943d3817f0e45))) (q (q (w 0x9440f80a9085a 0x2a604b87a0804b 0x2752090c203111d 0x91c42d43118b4a) (w 0x168c30588488873 0x1c0e1e080948c17 0x1d36134812f0ac1 0x2a323d0c4af1691)) (q (w 0x240451447af8736 0x9a4365485b8106 0x22d411d46cb839a 0x86c10a82d6916b) (w 0x86e13482ac842b 0x2c5a365c45b0d95 0xb1a46dc42708aa 0x9a433242c7895a))))))) (q (q (q (q (q (q (w 0x24060408174895b 0x26565e8862f0f81 0xfc24d6c3c1082d 0x108406c49d58782) (w 0x27a43dd40d9883a 0x16743f9442193ca 0x27a633583f093cb 0x1daa503ca2506f5)) (q (w 0x69c260491b9236 0x24c0bc4a258346 0x2a4e1d58514951b 0x2e40aa80290245) (w 0x145a0aac0390176 0xafc46544a38946 0x2a564c488889197 0x297430281e7006d))) (q (q (w 0x8e430185cf073e 0x269201bc5a5048e 0x77452e41e7874a 0x6fc2aa8a8283bb) (w 0x173e2508a54873f 0xe324d2c18f1165 0xf5a243c48709ca 0xdea20fc41f01aa)) (q (w 0x159c53544e5868a 0x186c07e8a4316fa 0x19cc36686690cf2 0xe9404d45678782) (w 0x276a339c387071e 0xe1c1c786730056 0x19ce46388888057 0x8e411d897311a9)))) (q (q (q (w 0x15e4484867314bb 0x276c0e181d503d6 0x14a400d83a3067a 0x1e041d08479084a) (w 0xc031809700c2 0xe3c03e83870056 0x15e61ff86448057 0x285618b8a150ffd)) (q (w 0x1eb254fc53b125d 0x115c0ce87210102 0xe4422b4aa78722 0x200a55ac81d1557) (w 0x44c2d7840b06d6 0x174c17080a50936 0x178403789d1003a 0x99c0e28bf10bbe))) (q (q (w 0x1ddc0e5868104be 0x276415c80ed11f2 0x1e2c3ec87ad0f8a 0x2a9c42287631052) (w 0x674390819502f6 0x207455a819b0e86 0x8c08f804680df 0x122c1c681eb0156)) (q (w 0xc9c22b857b0686 0xdb41514023894a 0x29654a84c0808f 0x1f12055c02507d1) (w 0x13d2089c80f0282 0x166208fc2290b26 0x9a4447436b947e 0x174e44081768b5f))))) (q (q (q (q (w 0x9a44cd88bb10ad 0x200e45d81788f5b 0x2bb242bc857025e 0x4e41f885b307ba) (w 0x10d407e808d010e 0x6c05584610d3e 0x1bf42cc86691102 0x1f1c012878f0fb6)) (q (w 0x1104400838d062a 0xfc41ee83cc8157 0x125440f443587de 0x212420284010e8a) (w 0x70c42944419446 0x238441a823b111f 0x80c04985990c02 0x212245dc4b508d2))) (q (q (w 0x16742cd8843143e 0x4bc37d88109447 0x212c2168765084e 0x22ec305881f1446) (w 0x1bee00d8093004a 0x200245dc8db1165 0x8e40098adb1502 0x1ebc12380a7062a)) (q (w 0x210c3d3872316da 0x204452d85b91176 0xdcc3c7882b084e 0x231c2e685dd11ee) (w 0x1d9409781750bc2 0x9400d8093085a 0x1d92009c6fb107a 0x5d4408812f0856)))) (q (q (q (w 0x182c2cc888107c2 0x24c0128013103e 0x2f1c22840138036 0x4bc3b2818d0092) (w 0x22043a281750256 0x166407380ed0cfa 0x942cf886d0bf2 0x212c00d809306e6)) (q (w 0x10a43b240a78026 0xf840ba8811025e 0x207c51185991102 0x24c009884b014e) (w 0x2042009c01b004a 0x1d12053c1410852 0x204076872316d2 0x94053817502e6))) (q (q (w 0x2043d38722814f 0x1f1c012812f02ea 0xf862cc88810036 0x22041f080a70ec9) (w 0x4c3f7801b0b32 0x257441e40a78f8e 0x227c11e807f0a2a 0x126c2f580870382)) (q (w 0x2fc416b82e10b82 0x97c0e681c50396 0x212415c82a90556 0x20ac3ed8303074e) (w 0x3b400d80250f1e 0x17744c888b9025e 0x1d144cd85df0b6e 0x1d9400987ef1426)))))) (q (q (q (q (q (w 0x8c41a42d7885a 0x204123858f039a 0x9422b819d0e46 0x284c3a280ed0036) (w 0x210c2d088490742 0x29c511884b05ae 0x8e3e380130fde 0x1c8c12381dd006d)) (q (w 0x1d942e1818d0092 0x4ac0978afd0e8a 0x5d445080e701f2 0x943c787db0a42) (w 0x166444085f90b96 0x2aa01bc60b0036 0x1f40408723074a 0x1fbc00d8843006e))) (q (q (w 0x207c30587c70026 0x110434f40378046 0x23ec1c68801062a 0x1f404087230756) (w 0x1f1c00987ef0036 0xdc011881f0c16 0x29e19387a28093 0xf0c1af887d0c85)) (q (w 0x20041fc83d10746 0x204429080e701fa 0x5d2055c0250282 0x12405581dd8796) (w 0x8c40f860b006e 0x1f1c01280130fde 0x2ec02d807a8027 0xd7460c40238172)))) (q (q (q (w 0xde0768a00804b 0x227a024c18b1549 0x104094405b8102 0xb5e049837e8157) (w 0x2d21e5c0810b1d 0x65c05d403b8076 0x3f446983e887c3 0x170e34e83ec8883)) (q (w 0x172e40c81850e7d 0xda22e6c31713a9 0x2b7440e4369884e 0x79449945e98bd2) (w 0x1f2c53287688c17 0x214432b83ca8c87 0x168c3de469d8e32 0x1d3a2dfc7790b7e))) (q (q (w 0xdf237dc70b0606 0x21442c7470b8736 0x153c0754723903a 0x191c2d0867a8e8b) (w 0x1e3e4f287ec8ecb 0x1ebe33d859b0f31 0x1c5604087b30e29 0x1ece38c85a30e49)) (q (w 0x1fc202dc12f00b5 0x12bc52a47c78b36 0x1fbe200844e8fb7 0xc1a400ca2d121d) (w 0x14ba408c2530582 0x65c408481f8a9e 0x20d62d28a489023 0x20020aac18b02a9))))) (q (q (q (q (w 0x16744f048018006 0x18562d08614907b 0x2a7a1b8c59b06e1 0x61418848438b36) (w 0xb0415e80068623 0xcc61d283309093 0x8ea425c52907e9 0x1ba450c4bf0d4e)) (q (w 0x4bc3e4406f81ea 0x3d64ec85a10ece 0x22ee39285a10e41 0x234e393859b0e49) (w 0x236e3e4859b0f95 0x1c5c4078c0f1015 0x16843b147f58fea 0x16843e4495d8ece))) (q (q (w 0x200c08849d58f8a 0x16743b141118282 0x24424048038ed2 0x2c04609873a93c3) (w 0x105c338817493cb 0x288e07687388ce3 0x208415c80ed0d8d 0xae437b4a498e76)) (q (w 0x1f8c0a087b69503 0x2e544ef8952952b 0x1cec01b87bc953f 0x2fec0ba4aa5900e) (w 0x3b42a5495392a6 0x14b62968814954f 0x1bec296859f0f55 0x3b4468452d8a22)))) (q (q (q (w 0xe642dd47ab8e76 0x1ab41bd4815830e 0x1edc01b87348d5b 0x3fc60f4ac38fc6) (w 0x2b1e04987ec958b 0x133a1ecc3d90849 0x11f2111c4c70446 0x22dc16c44c7862a)) (q (w 0x22de1e082690836 0x233e15688cf07e1 0x6a56ec0450f09 0xd8c26e4aed839a) (w 0x2c0e1cb87c489bb 0xc941d18c370785 0x123c26886de8787 0x142a36fc5170a2a))) (q (q (w 0x194e24884430ca6 0xc1a589c17f0cc1 0x2cde1768b17857a 0x2c4e383825b1626) (w 0x10b40de82c115b9 0x2c4c59b86d895bb 0x1e12589c70704b6 0x24458c4b37968e)) (q (w 0x1a243894b19884e 0x194c3b34b418e3a 0x5fc3b1875f12ba 0x194c0bf87548ca7) (w 0x5e2329c9b71682 0x196c530888101fa 0x194c51b85d10886 0xb1458c80151556)))))))) (q (q (q (q (q (q (q (w 0x2b7458981bf166e 0x1c1c461801b136e 0x91c34445d1885a 0x255c5354653810a) (w 0x1ca43ac80f104d2 0xd3c1bd49578e9a 0x49c1498122946f 0x4c40a087508527)) (q (w 0x29ae5ca8bfa8263 0x2c4e38f817f0ec1 0x8e12980430045 0xc1259bc54f1391) (w 0x9542514b418406 0x2d2618a8a4c968f 0x211259bcb370521 0x238c3af4b4b848e))) (q (q (w 0x115a5a8c7630ece 0x287c4014b55867a 0xe3403285fa96b3 0x2f12032c87d118a) (w 0x76c23d40f781ee 0x2fdc4b145fb83ca 0x258e1d88a86918b 0x1f02543c59f125d)) (q (w 0x22125afc7c308b6 0x19641bf4b638406 0x82e2fb820a96d3 0xc125b6c3cf1579) (w 0x28c25bbc99317e2 0xe84193878913ea 0xf042b385b893eb 0x20ac5b387f88acf)))) (q (q (q (w 0x1fe6238846b1012 0x1af2415c0810e41 0xe8c3c446bd8052 0x168c2cf893096cf) (w 0xc5403e84409263 0x113427d88428883 0x2f7227dc5f90cfa 0x1d2c3ae875105c6)) (q (w 0x15f413e895096f3 0x16842b58b6f092e 0x18fc5bc84e10a76 0x210c36684df0c8a) (w 0x1d2c3ae86fd12e2 0x14ec41e85a10ea6 0x101c2fc86dd092f 0x137e3ad87670b42))) (q (q (w 0x137c2fc84fb0d05 0x1d9c29d85a10eb6 0xeec2e2875689bf 0x1a3c22e88dd076e) (w 0xa04270857d0b6a 0x1d2c3ae89711086 0x14ec41e85a10ea6 0x16842b6856903ca)) (q (w 0x1b720f2c53b11c6 0x13e45a881e50bf2 0x7963b3853b0b42 0x12445b787b90a15) (w 0x2ba42e085eb08ba 0x1d2c3ae84570722 0x237413e819b0b42 0x102c1ee87291236))))) (q (q (q (q (w 0x1b7416d84e1092e 0x17e44b888430d76 0x14ec2d0883d03ca 0x13220f2c4df0ece) (w 0x2214117440b9822 0x702117c203112a 0x6cc2f585830c02 0x8bc12082450b82)) (q (w 0x2bc2117c20317a6 0x2a444f783371096 0x125e24f8a4f11fe 0x137e286832b0915) (w 0x32270c32f00c9 0x2fca27dc2eb05de 0x3b453b41938326 0x244415c89fc8ad7))) (q (q (w 0x5fc480457d81da 0x1a0e1238a768b8b 0x1784463806700b5 0x945c4406794ca) (w 0x1ee61ef83cc8eaf 0x2224290898908e9 0x210e076811888eb 0x4ec46880bf0835)) (q (w 0x152a05fc7ff0cee 0x23d41bd484b81fa 0x291a471c425068a 0x238c09581750bb6) (w 0x23d615c82aa91c7 0x149a488c14102f1 0x169c3088265077e 0x13a415186b10d66)))) (q (q (q (w 0x6410c81e309fa 0x2d3411d891d00a2 0x222443b859911c2 0x2941b6876b12aa) (w 0xb944b8405188b6 0xb94312872884cb 0x166c2fc86eb0b12 0xefe39887470e92)) (q (w 0xf3c4e18b711439 0x1bcc1e1872c89d3 0x2441d384fd90fa 0x14e429d801309d2) (w 0x287c3a38749077e 0x115427e8090877f 0x13a61df88b3084e 0x2b6c19c86f11165))) (q (q (w 0xefe1df842709d2 0x4a274c4a511fd 0x39c4e144fd84d2 0x2ee404846118e72) (w 0x20c35f8a288c4b 0x18945158b3a8d63 0x1d242ce86d48d67 0xedc2dc8739084e)) (q (w 0x23dc1fd83f501ce 0x299437f85dd062a 0x1c141cd8083025e 0x2f640bd819d0e52) (w 0x1d0c39a86b308ae 0x264a359c731077e 0x2b9a35fc59d05ca 0x9a435f8749084e)))))) (q (q (q (q (q (w 0x1acc1df87430026 0x1cc45ec8729025e 0x1b9c4fb84648d7f 0x2bd4274854f166e) (w 0x1ad430888d089d3 0x13a43a4859d025e 0x2f640bd87290d7e 0x1cc41df874308ae)) (q (w 0x1892308c6b30742 0x257c3a446b38742 0x111c57d83b7084e 0x1b34398801304d2) (w 0x1d1c2d086b30dfa 0x111e1df87430c22 0x166444089010035 0x5ec30887470b42))) (q (q (w 0x1ca4097819d0e0a 0x111c3988457032a 0x103a1dfc3bf0e86 0x28c4009444789a2) (w 0x262422385948c23 0x23343b6867505b6 0x2702223c203069e 0x7e44e046758406)) (q (w 0x19d43a0836300d6 0x1ace39587330e7a 0x25bc22c8ad10df9 0x167c33a87410d66) (w 0xedc134842b0e92 0x40c4e183f90026 0xc00480710292 0x1cbc39e87330e56)))) (q (q (q (w 0xf444d046b38e62 0x1afe2a4872d0142 0x58c1bd82f91181 0xfe421280c7068a) (w 0x2cec01d40c787a2 0x2a141db895f0e8e 0x1cd404980c70e5a 0x1cc413486bf16ae)) (q (w 0xee39787490026 0x116453c8b9316b9 0xedc4af85270e8e 0x31e39882690e92) (w 0x1b9e0838af90e85 0x31e00280c71509 0x41c1578b110e85 0x39c1a281610d8e))) (q (q (w 0x1cb41e883f9084a 0x24c01d8077018e 0x1acc35f8b570e6a 0x1bf436687ff0cb2) (w 0x4c13489c103f2 0x1ccc398872f0e7a 0xee3a4859f0e56 0x1cd40498ba70da9)) (q (w 0x31e3978abd0666 0xedc21186f50a4d 0x4ac0a3872d018e 0x9a437e86cd0076) (w 0x167c35987310026 0xb44300403b8e92 0x39c04982ad0daa 0xc544b683fd0e6a))))) (q (q (q (q (w 0x118c39f81cd08fe 0x145b686a508b2 0x166430d83cf0e62 0x1b9a063c88910ee) (w 0xd1439a8bb90126 0x51c4d48a691342 0x1ffc32c80c70e5a 0xec1e787490b3e)) (q (w 0x119201dc6b30e5e 0x9a400983750596 0x31e12c867504ba 0x9a412f8267045d) (w 0x222433a88e11312 0x8be3a181478b32 0x8ba199c3750025 0xec2cf8741018e))) (q (q (w 0x1cf4399872b0e92 0x1d0a01dc7310e5e 0x168c2d287470606 0x195c215803a818f) (w 0xee0bd873b13ca 0x31e2cf80c70e91 0x4a117c2810b81 0x25a434e404b8096)) (q (w 0x1e421e8c01b0b4a 0x6c1e8882b09aa 0x31e063873a87a3 0xff640786830e2d) (w 0x108e39281871041 0x201a341c2bf0539 0x1c6234ec80f0b4a 0x20439146b394ee)))) (q (q (q (w 0x1afe4b4871901fa 0x2344290812f1651 0x1e7a2ecc5210bb2 0x16fc18189eb0b4a) (w 0x10b43b045bf8036 0x1c7a373c179025e 0x24c04087eb136a 0xae4016857c8de3)) (q (w 0x17c4009402d825e 0x157c5e688050de7 0x5e42ee8955039a 0x7142e08afd0466) (w 0x2fc40e581a303f6 0x6c10187d7104e 0x206c50f89ea8deb 0x80c37a859f0b3a))) (q (q (w 0x169449846f58036 0x1bfc50f881a8dff 0x5042be472d9076 0x1bfc40d81950ec2) (w 0x2df446b86e68e5f 0x1bfc40d86f101da 0x206c39788b28edb 0x1db2397c2690dfe)) (q (w 0x16dc016476d8572 0x1d844cd80ed0bbe 0x206c3eb8827032a 0x1bfc40d88b30dfe) (w 0xb424a8740805b 0x206c3e1872d0ef2 0x1bd2016c83b0dfe 0x199437ac2af0562))))))) (q (q (q (q (q (q (w 0x1bc407680670b1e 0x1d043b0871f12e6 0x5ec0cd8195033a 0x24643e187d7104e) (w 0x1bfc40d802d09f2 0x2fc41d78a5c8e5b 0x115c3e187d7104e 0x206c01684f90e5a)) (q (w 0x1bd4154479f8dfe 0x16dc463879f055a 0x3b437385df0bc2 0x167442087c30de2) (w 0x206c01684f91232 0x2dca373c7410dfe 0x1cb422b86e7058a 0x206c01684f91232))) (q (q (w 0x22cc4ea402d8dfe 0x1b9e01682030266 0x16fc3de859f1799 0x1f122dfc02d0406) (w 0x2f3446d859d143e 0x1bc601682030b7e 0x18f437ac17d0ea1 0x230c5028427085a)) (q (w 0x80c2df86e70e62 0x1fca373c6f1005a 0x167439046f18f8e 0x984102472d8e4e) (w 0xaa40e281cb04d6 0x167c3cc479f8556 0x167441747c79752 0x91c50548c19052)))) (q (q (q (w 0x233604088471072 0x37409682e702a1 0xac42f382050c66 0x7f410181a30cca) (w 0x163c0e581c50b3a 0x3b40bb85dd0bae 0x13a400940dd8102 0x16dc06e829f0f3e)) (q (w 0x2040bb858f0bbe 0x1c3c46a8bcd01da 0x6742ce87310ea2 0x27ac4ea819b032a) (w 0x80c3df87b50b7e 0x376373817b005a 0x7343e083010b9d 0x5dc2ef85b70556))) (q (q (w 0x1c3c3bc80810572 0x66c0ce8a1f0e62 0x5ec01682030b7e 0x20e206ec0dd0dce) (w 0x1d1a096c8190b3e 0x66c0a8c7490b36 0x167c38c429f920e 0x66c39842e78e4e)) (q (w 0x1b9c06e80ed0b7e 0x206a016c02d0406 0x217c48140dd8dfe 0xa3c2bb45bf910a) (w 0x95448387c7057e 0x49406345d7849e 0xa34073830101da 0x175c18188550512))))) (q (q (q (q (w 0x29da2f3c255049e 0xc0c01687250846 0x4941378c048c67 0x1214245865708d2) (w 0xc042ca850d0d66 0x70c146828f0512 0x9744d981cd1246 0x21542f386330b46)) (q (w 0x175c12a824f0606 0x9be11e8259005a 0x248c13784df0b29 0x179c4d981c3039a) (w 0x175c1818855051e 0x95411e825d005a 0x143c22b426f849e 0xc04377828f0b2a))) (q (q (w 0xa36137824f04aa 0x137e03e838d136d 0x287c14f856b11a5 0x175e459850d82f6) (w 0x964137828d005a 0x2f4288426f847a 0xa3607182fd0602 0x5f4529859d0e91)) (q (w 0x3b41df45e79006 0x16dc53782a9002a 0x18ce04082370bfe 0x22ea146c26f0519) (w 0x6540ce895d00b6 0x5fc02d46b382f6 0x1b9e429822080b7 0x231c11a88850386)))) (q (q (q (w 0x10b407a82d90c56 0x1d14295890913aa 0xa34075828f04e6 0x974016823d04de) (w 0x70c0e686e684df 0xb6431485b7054e 0xc1c21682af01ea 0x23e4422428d93aa)) (q (w 0x22ec12380810e86 0x6540ce86b301ea 0x2754146817b0336 0x13c43ed8736851b) (w 0x14ac14683ad0a2a 0x262c46f46e784ba 0x275448c8929097a 0x116423284d10b9e))) (q (q (w 0x1b9c213852f0b2a 0xb4139827101ae 0x2782373c26f04ba 0x173c19c84650f12) (w 0x29ac48989528dff 0x1e8c26f863d0e8b 0x9dc00483690672 0x67422a85170dfe)) (q (w 0xc1c213842d02f6 0x6fc144828f1506 0x9bc12e802d0dce 0xe7c274827286d3) (w 0x12f21b4c3690606 0x116415782c50c12 0x13441fc852f0be2 0x153c53e80cf01ae)))))) (q (q (q (q (q (w 0x24241cf827304e2 0x276a26fc0dd04ba 0x186c15686098386 0x2d1c25e80fd0d5e) (w 0x1bbc22c8465002a 0x26f429784d107f2 0x35c067825d0b2a 0xec44db463d84e2)) (q (w 0x248c28b8a170746 0x1cdc07e8aa3095e 0x24ac1fc84f1002a 0x9bc12e863d0a56) (w 0xb426f830301ba 0x9c406b80cf06d2 0x70c4ed8922895f 0x5231ec791142e))) (q (q (w 0x18f407380fd113a 0x18f61d883a3136e 0x1b9e42787890121 0x107418b83870df5) (w 0x5424080fd119e 0x14bc0e683b70dce 0x128419c84651246 0x12bc147863d0a2e)) (q (w 0x137c181826f04ba 0x240a147c369005a 0x248c24781cd141e 0x3f431e88530a2e) (w 0x35c0ea83f9002a 0x9dc0ac81bd000a 0xa3c009846904e6 0xda406e84df0606)))) (q (q (q (w 0x566137825d005a 0x20412386650e85 0x204332428f8c66 0x6740bd88d3053e) (w 0x287c147872c86d3 0x5ec0cd819d06d2 0x12fc18a8354851f 0x123c268812d1376)) (q (w 0x3ec549898913ce 0x1d3c17386170756 0x1f404980810552 0x241c288866501da) (w 0x4b44b18bac86d3 0x252406381cd06d2 0x97401682af058a 0x564288890701ba))) (q (q (w 0x14ac234436984de 0xfe2257c44517ce 0x3f400a857704ea 0x12bc0968a1701ce) (w 0x144412e802d06d2 0x12fa13ac159120e 0xd140e6847d0d26 0x1344247812d062a)) (q (w 0x3ec4f3838d0716 0x1d3c17383ab1526 0x9d403e80930102 0xb428880dd120e) (w 0x1bc213ac15904de 0x1f450f809312f2 0x2e419d838c86d3 0x1e3c396819d0752))))) (q (q (q (q (w 0xda403e80930102 0x12be06b8a6286d3 0x13d40df827304e2 0xeb428a8ab308ca) (w 0x215c42344df943e 0x14ae00e824711aa 0x18ce07683bf1745 0x6745ac872d0a56)) (q (w 0x38c0bd819b032a 0x276c503878e8a57 0x22c41c888c314ea 0x185c5f984570852) (w 0x544f18a6f0bce 0x252406b81c307f2 0xabc4518105058a 0x137c071852b060e))) (q (q (w 0x9bc0ac827506d2 0x38a082c25d005a 0x56617b82fb017a 0x26dc011c3af0045) (w 0x5fc54f426f9186 0x17c445d895d13aa 0x9bc01188c306ce 0x56417982f10dde)) (q (w 0x9cc00480d301ae 0xb417d82f70f2a 0x34e082828b05b6 0x56641c859d1065) (w 0x24aa13aca1f01a5 0xa2c3d783678452 0xebe13a80d3020a 0x2fdc23284af0f29)))) (q (q (q (w 0x9d406983af020a 0x9d6082828b04e6 0x89412a8a1f0f5d 0x34c082828b04ea) (w 0x9d612a800c844b 0xebe040817f113d 0x128c23285910a5d 0x35c13a86ef075a)) (q (w 0xbc406982730f2a 0x34e082828b044a 0x1e5413a811f0a29 0x896082828b05e2) (w 0x17bc54982290f8d 0x2043a782e704b2 0x1eca13ac9070126 0x24c04086fb0756))) (q (q (w 0xa2c13a8303044a 0x1f22112c0d3020a 0x52257c7bd0b46 0x178c4cf89c307d2) (w 0xb6c01682d30c5a 0x1ec226fc25d020a 0x5ec4f289770582 0x33c06484af09be)) (q (w 0xc0c3ca827310aa 0x41414582f305e2 0x4b2064c22501a6 0x189c17a81cd0b8e) (w 0x1f2a26fc90705b6 0x1f1a2d1c7bd0b3e 0x734177812d17ee 0x3242d1862709be))))))))) (q (q (q (q (q (q (q (q (w 0xa2c16d825d044a 0x32606980dd020a 0x207c23284a716d5 0x1e5413980d70a9e) (w 0xa2c484851105e2 0x32608280d30192 0x127c22288cb08d1 0x16f456a82d881a7)) (q (w 0x12f206bc8e10c36 0x1a643578b4d127e 0x116c2d1826901ae 0x73406e802d0026) (w 0x541ba852c820b 0x2043a7844306f6 0x5b417383910746 0x2c8c2a887c702de))) (q (q (w 0x119448380c90a62 0x204173416d88e6 0x23843e3823b02de 0x14c4591865b0aa2) (w 0x241c064802d02da 0x4142398465039a 0x1da42cf875a820b 0x195c076858e82df)) (q (w 0x1b2c0094225818e 0x38434185390aa2 0x168c02d816f044a 0x93c17387c70102) (w 0x41411e825504b2 0x374064802d039a 0x18245de4105920e 0x1adc35782af0c36)))) (q (q (q (w 0x134424b84bd002a 0x144c28b845908d2 0x127c22280d3118a 0xbbc59187c681a7) (w 0x73413a854b13ca 0x241c069812d020a 0x31c076802d01ba 0x4bc4ef899a844b)) (q (w 0xb6c17585a302de 0x152c12c865682df 0x3b40b78275044a 0x4b408281cd018e) (w 0xb406e890701a6 0xb1414c857682df 0x34c096810502de 0x5be01680dd120e))) (q (q (w 0x22b4009848f1699 0x17fc4d582f902da 0x9d411d86030cb2 0x4b40e6810502de) (w 0xb406e890701a6 0x7340408aa681a7 0x5ec50f829f11a6 0x4c5ed8530820b)) (q (w 0x17f445c82d304d2 0x236c0e680810476 0xb6c064802d11a6 0x156a096c47308ca) (w 0x287c096416d8a36 0x166c41b412d81a6 0x287c069416f9072 0x4bc0bf8a0c844b))))) (q (q (q (q (w 0x1ebc17587671276 0xeb428a427391b6 0x234c37882730452 0x4b40b780d317ee) (w 0x34c45582250b36 0x4bc07689d084e7 0xa7c3b382758102 0xb42cd8273032a)) (q (w 0x89446d88d305b6 0x9d43b4427381a6 0x299213ac195053e 0x204097817f13be) (w 0xbe646d876905cf 0xbe417582ef0f5d 0x234c0b78bf704e6 0xb6c016812d044a))) (q (q (w 0x4b408f8bea825b 0x2aa4420412d81a6 0x24ec134859b105e 0x8960d2802d11b6) (w 0x1b4112804700b1 0xa3c24d82cd04fa 0x20bc3ef82750ed2 0x264449d859b0572)) (q (w 0x6840e585dd1172 0x90c076854b02ee 0x234c08288db047e 0x67450f829f0a1a) (w 0x13e4016817b032a 0x5ba02cc0d306d2 0x13f2036c0d31566 0x73423289491436)))) (q (q (q (w 0xb446d806d08e6 0xabc06983690192 0x287c0968059060e 0x8f42eb405981a6) (w 0x2e2c5b28ae480db 0x4c0488014820b 0x89629b8012825b 0x964016806d01a5)) (q (w 0xf1c3c4405980b2 0x1b602c84271186 0x152c11e85cf1719 0x5ec4db80ed003a) (w 0x286439a88b30f4e 0xeb4016806d075a 0x34e19c8b6680db 0x9ce17882ed10a9))) (q (q (w 0x1a643d988af1205 0x73450b80d70102 0x121c28b427584d2 0x9f61d184a1064e) (w 0x149c236836d171d 0x11fc25e84c10a46 0x1a6435786d31206 0x9d406b80fd01f2)) (q (w 0x9f449181cd08b6 0x12bc37d830304d2 0x374016851b08d2 0x35e03680590606) (w 0xe8c2c68acb10a9 0x9d618185311592 0x128419380fb1219 0x9d4232827d8746)))))) (q (q (q (q (q (w 0x1bec06480d70026 0x145206bc05900da 0x119429883a30b1a 0x24aa13ac25504fa) (w 0xe8c251427d84aa 0x2043d9428f84aa 0x8ec481848f01f6 0x1abc35488e11356)) (q (w 0x248c0e6845b097a 0xc0c06e84d1051e 0x1bec06b82750026 0xb4064805900da) (w 0x110a036c0d704fa 0xdd400a87e112f6 0xd3c4d586590d56 0x8ec45085ff0c06))) (q (q (w 0x1b4064802d0126 0x9f4268825501ba 0x119402c8303039a 0x47c13e40d788e6) (w 0x9d635684be823f 0x5407e817b0a95 0x276c5dc81c3156e 0x24c13a834f0d56)) (q (w 0x134406e806d005a 0x248c251839104fa 0x95402c830301ae 0x1a9c25e40d7823e) (w 0x47e0e6845b0476 0x24c08f8aa31245 0x134406b801308d2 0x374036802d04fa)))) (q (q (q (w 0x248a06bc0590606 0x146c08f84690066 0x35c18180dd005a 0x25dc425427d80b2) (w 0x2ee400a89db0386 0x73445a8442851f 0x2ee400a828f1246 0xec4215827d0026)) (q (w 0xe4413a834f0d56 0xc0c06e806d005a 0xfc213ac33d00b2 0x154c29a83b701fa) (w 0x1f8424780c510aa 0x1aac1ba8015062e 0x17fc1a786691356 0x47c11d88a10026))) (q (q (w 0xb42328923039a 0x35c06e806d0192 0x31613a80590606 0x264425e84590065) (w 0x145c11e82370bfa 0x35c06e802d0942 0x16fa062c0c504ea 0x3744cc8923157e)) (q (w 0x1ba4009802d047a 0x314268824f10aa 0x35c139806d0126 0x12ba13ac0590606) (w 0x9f629c852304d2 0xe4449284b70b2a 0x2554374801304ea 0x93c11b88550bfa))))) (q (q (q (q (w 0x134406e802d047a 0x35c1398093018a 0x24ac02c830300da 0x1b404980c509a2) (w 0x198402d8a08818b 0x8f412c824f0db2 0x16e374842d1256 0x21c41a7842715c9)) (q (w 0x2e1c36c8a09010a 0x32c17e829c81af 0x109c048853307ae 0x8f412c80d70aa6) (w 0x16c27884d10192 0xb40368373018a 0x2a5c14e40d780b2 0xf5c2e780cb08ca))) (q (q (w 0x154c21380910a66 0x31403683730192 0x163429840cb80b2 0x13c406b80cb16d6) (w 0x314064802d00b6 0x1cbc3a0405b80b2 0x13e40a084470c72 0x32e03680590606)) (q (w 0x202c39c82b909b1 0xc0c065880d1026 0x47a065c4d100b2 0x32c3e187c1140a) (w 0x16341d685cf1432 0x1b41b9802d084e 0x4c062805909a2 0x1db43a040cb80b6)))) (q (q (q (w 0x16418184f90c72 0x1ce453a884281af 0x178c50c80d7081e 0x8dc2fe86031322) (w 0x1b41b9802d136e 0x16c2688013018a 0x32c12c823d0a1e 0xd3c042887280b7)) (q (w 0x16c3e187bb0e1e 0x32c11e8259084e 0x1b402c802d09a2 0xeb4062405b818a) (w 0x16e062805b14ce 0x282417387a70db1 0xbcc17882ed0cc2 0x164016805b05b6))) (q (q (w 0x9543ed4059818a 0x166062805900b7 0x2c6c260834d0545 0x7340e581c10b62) (w 0x9a43a2406d84ce 0xb4535889f11aa 0x16943de40c580b2 0x16943ad40cb8f8a)) (q (w 0x16743e240d78ec6 0x654401864314ca 0x20ea08fc51102f6 0x2ad213ac8410b3a) (w 0xa3e1bd84bf09fe 0x8ec30185e3023d 0xb4a14fc059005a 0x16945d442a38936))))))) (q (q (q (q (q (q (w 0x91c26a42f98c8e 0xb411d82370d22 0xb9c45d434d80b2 0x2424016819d06d3) (w 0x109c494437580b2 0x26da09bc909026e 0x20439643c79186 0xe7e176839e881f)) (q (w 0x20438c85a51055 0x93412982f88887 0x20642d28832888b 0xf44447854a888f) (w 0x16401681910886 0x4bc48943d182f6 0x3b41e880d71336 0x9a4234802d0216))) (q (q (w 0xf4602c80cb0026 0x110c097891314c9 0x31c0c6819701ae 0x9a4016817b07a2) (w 0xf4602c80cb0026 0x121e34e842b01ad 0x22e416c88df025e 0x111422182370bfa)) (q (w 0x9a41cf802d047a 0xe7e02c80cb0026 0x121a222c42b0d39 0x178c45c899b11be) (w 0x3b45be86190c26 0xc1c15782c5018e 0x4c13483d1073e 0x22a1cfc0590196)))) (q (q (q (w 0x3241cf88ef0a9e 0x5ec4db80c48117 0xcf419c84570f12 0xe7e3d3842d084e) (w 0x2bac1e385d10189 0x109c02c839f155e 0x4c23487a7085a 0x22e04580c589d2)) (q (w 0x22e04580c501b9 0x23bc2a783bd0521 0x116c5cc8902873f 0x21dc3668a4b088e) (w 0x9a4169862b0c52 0xb0c1cf801308d2 0xb406e80cb05f2 0xbc416d80590192))) (q (q (w 0x22e062808b05da 0x257407a85c51175 0x180c21680230bc6 0x275401688850d66) (w 0x31604580591212 0x3261a6888b0b89 0x8c137895d1176 0x22c02c8909085a)) (q (w 0x257404080c881bb 0x3740ce81951176 0x31411e828d059a 0x2754016847308ca) (w 0x31604580591212 0x11e26080470979 0x17044c885eb0382 0xb743c588290bba))))) (q (q (q (q (w 0x29844ae82470b8a 0xb40ce81951176 0x75c4ea89190afe 0x85c04580591212) (w 0x17744c880468193 0x91c2e284590f16 0x3d445d885305ba 0x10b455b802312ba)) (q (w 0x15fc01682170192 0x24240eb89d51232 0x16404580c50442 0x3d41d788ba808f) (w 0x1acc216802312ba 0x16448489d5005a 0xda44ae40c58116 0xb421680c98046))) (q (q (w 0x22c02c890913aa 0x6541ba895c81bb 0x2424062804701ba 0x11e045805913aa) (w 0xb6c17982fb0191 0x2754484802d008e 0x260a023c08b00b2 0xd4c14740c58aa6)) (q (w 0x284c0e589150936 0x22c416482d90476 0xc1c45c8991118e 0x20a43ec85dd0bc2) (w 0x91c2e2823d0486 0x24640168081075e 0x22ec178820f0892 0x242406287650f4e)))) (q (q (q (w 0x16404589d5026e 0x376216895c8193 0x16404589090192 0x8ec2f5806c8193) (w 0x6cc2e082b90cca 0x21143a18991118e 0x17843c588290fb2 0xb7412182470bba)) (q (w 0x3d404083af0b8a 0x65445d895d06ea 0x3240bd819b033a 0x15fc0168765041e) (w 0x22c4ea89191212 0x1b602c8013018a 0x11e03681bb008d 0x16404587a71211))) (q (q (w 0x18b42f185c51176 0x9a401680f505b2 0x22c4ae804713aa 0x10b4484404780b2) (w 0xbc4176876480db 0x22c03680468193 0xb94173404780b2 0x29dc21c88d5108e)) (q (w 0x14ac2f082a5118e 0x1cb40bd802d023e 0x103c14f81951006 0x11c02c8511033a) (w 0x22e0c1856a80db 0x1640238bf30a21 0x70425e411f80da 0x274416c858104d2)))))) (q (q (q (q (q (w 0x16d42e0868f15fa 0x7340e588b9130a 0x1f6442385dd0d5e 0x5dc2e9854b0f16) (w 0x90c123823f11aa 0x242c04580ed0306 0x47c396840f0266 0x2304288827500da)) (q (w 0xb402c804701c6 0x2c542b88a32805b 0xb6c13483070026 0x170457e89d105b2) (w 0x26140e181cb09aa 0x177445c802d0a96 0x11e3ec878b02ee 0x117c231849d02b1))) (q (q (w 0xc1c34786a30816 0x97c15780130b6a 0x8b415682ab04d2 0x1e2c423804703f2) (w 0x90c123823f11aa 0x157c01684b5047a 0x26ac2db872d1182 0x11e20781770bbe)) (q (w 0x2fc432582af0179 0x8e4460859d0fb2 0x103c0bb85e1118e 0x3b40c180470116) (w 0xb6c60b40598e5a 0x2bf400982d508c6 0xabc15885c1100a 0x1643ef8bf10c96)))) (q (q (q (w 0x157c01684b503f6 0x17744aa88b91182 0x71404581f90346 0x8e40e681590396) (w 0x5dc2f088c7008e 0x1cb40c180ed081e 0x1f142ce87ca808f 0x1645f9804680b3)) (q (w 0x71415a82aa808f 0x11e023890a80db 0x2b6c00989570029 0xcdc2748539055e) (w 0x22e213870116e6 0x18242c740bd88ae 0x2f446a896101da 0x10b422b87a7078e))) (q (q (w 0x22c39840bd808e 0x1e9c2168707017a 0x11e50f804708ae 0xb5400982811009) (w 0x19c0fd8b2f0552 0x22e44aa85b7025e 0x17742ef87310e7e 0xfa42ce81c5039a)) (q (w 0x204123801d0b1e 0x1d0c48580151746 0xefc39587050e52 0xb425a87330e7a) (w 0x6540ce817b0abe 0x1b4a00ec047143e 0xb425a88051106 0x148c5cd899a80cf))))) (q (q (q (q (w 0x22e134847108d6 0x19c0e2885d00d9 0x11c2528aae80cf 0x117c134805880db) (w 0x16d434786a3093a 0x26ac15682ab04f6 0x1e2c121823f0b6e 0x5dc2ce858f0bbe)) (q (w 0x56407688cd039a 0x12d4460872d081e 0x23544b04059805a 0x7e445b83fc817b) (w 0x163400a8ba30992 0x218c1a2857715ce 0xe843ab8b0b172a 0x4c17f80bd032a))) (q (q (w 0x16401684e908ce 0x5ec0ce8a1f003a 0x47e036855f008e 0xf0444186d30ba9) (w 0x26dc05e8269002a 0x2b6c19c8aae82b3 0x196c3fa87e284df 0x2e54137888302b2)) (q (w 0x4c17f80bd032a 0x74036805909d2 0x26dc2af817b143e 0x109c023819d023e) (w 0x5ec2af806d00b2 0x740238a1f033a 0xb7413182d4803b 0x3b40c183ca808f)))) (q (q (q (w 0x8f412c88d300b3 0x22cc071406d81c6 0xc54518411f803a 0x11ec0ea802102de) (w 0x4c22f8011006a 0x236c10082690936 0x1a3c22a8517091e 0xae43ee882d0b6a)) (q (w 0x16dc4d582ad0556 0x8fc2a585df0346 0x3b403681770486 0x67446980590102) (w 0x38c0a8811f02f6 0x9e400e802d096a 0x16415c8b4a8043 0x3d445d80ed0eee))) (q (q (w 0x5ec0ce81950b92 0x1dda01ac02d060e 0x3b40a0895d02fa 0x2b7c2138929085a) (w 0xb401a82af052a 0x1fc4ea406d85da 0x1d0a036c02d00da 0x1d1c03f811f8b42)) (q (w 0x1b600e802d00da 0x1ba423383ad1331 0x16843a18baf09d6 0xb40df801d0e8e) (w 0xc04459407f85da 0x27b20acc02100da 0x8403681590f4e 0x1b632e802c8043)))))))) (q (q (q (q (q (q (w 0x4a0acc4ad11b5 0x23f422b423f95e6 0x98e1d984568487 0x74121808511a6) (w 0x674286424389f2 0x8c611982310486 0x90e00984a11465 0x70c016817b02b2)) (q (w 0x8c445981cd02de 0x840a8859b0572 0x236a0acc06d003a 0x22cc0ca87670f5a) (w 0x564036884d02a2 0x70c0168243003a 0x7401081cd02de 0x15f4402406d80da))) (q (q (w 0x255416c81fb0116 0x5f434085dd1172 0x9a4216895d01ea 0x214c23180ed0026) (w 0x7140e6822113aa 0x1b4071858500fe 0x9e401081c30342 0x86016801d096a)) (q (w 0x1b657987a713e9 0x231c52d8a570475 0x272c44185e10cf2 0xb445d87070102) (w 0x1b43d38221039a 0x10b42ac89d5172a 0x1d9427784271252 0x1b600e802d0042)))) (q (q (q (w 0x1fe0168b6b175d 0x1b403f824f0b91 0x2912036c021005a 0x843d7807f849e) (w 0x7403680e3005a 0x8402d80e28043 0x12a4245405b803a 0x70c0f5803480db)) (q (w 0xd600e802100b6 0xcbc48a806f10b5 0x112403680a3062a 0x74010805b0ac6) (w 0xf04338406d805a 0x4c21389290282 0xd40368015182a 0x158c4ea80ed0306))) (q (q (w 0x74010805b0102 0x47c3a34035805a 0x674216802280db 0x1b40dd80351176) (w 0xb4010805b0ac6 0xb740334035803a 0x22c08881a103f6 0x16453b808111f2)) (q (w 0x5044ae870701da 0x1b4239857f085a 0x4c13488bb047a 0x28cc213892913aa) (w 0xd412981e903e2 0x8402d8563003a 0x10fc4784035805a 0xb54009825d08c6))))) (q (q (q (q (w 0x17740fc88b9131a 0x3b4040817705ce 0x275445d8189026e 0xbcc4ae82db00da) (w 0x16c2b1801d006a 0x8a02cc02d0042 0xd41798059033a 0x8e02d80210376)) (q (w 0x163c22f850108f5 0x126c2e0808d0bd6 0xb425a820103f6 0x126a01ac269039a) (w 0x221404680870482 0x20b43c980350476 0xae415688450fba 0x16dc4d588c70562))) (q (q (w 0x4bc2ef85e10eee 0x27540e6899b02fa 0x840eb80dd01da 0x8c00e822100b6) (w 0x8402d87a100da 0x2b7200ec02d003a 0x8600e80e30336 0x1ddc58c80fd0029)) (q (w 0x10b407a895d02fe 0x284c0cd8307055e 0x38c06487a71176 0x1a2458c80148047) (w 0x7340108023047a 0x22ec042819b0442 0x1e9c509891500de 0x86224801d01c6)))) (q (q (q (w 0x70c3b28a330ab1 0x2d541838023057a 0x8e07180c90336 0x96c11380690ab1) (w 0x8400e87a70046 0x38c56e802d01c6 0x72010c01d0336 0x24aa010c021092a)) (q (w 0x4cc0104023849e 0x119a00ec01d0336 0x7c447584c9094a 0x17c42c68591060e) (w 0xb400e85110aaa 0xb1459884ab0aee 0x13bc25882f88043 0x148c0fc84590992))) (q (q (w 0x9a445c895505b2 0x4bc53280130bba 0x110c06b80ad0be2 0xb400e85110196) (w 0x840c6819702f6 0xb142bb85391662 0x2c72010cb310956 0x1f1a01ac30315ea)) (q (w 0x2b64016803500fe 0x256202cc01d0606 0xcc29c82af08b2 0x12945bd85730af6) (w 0xb4597801304d2 0x16407680cb0a22 0x16e00e8021018e 0x15dc4e482bf05f1)))))) (q (q (q (w 0x74288802d13ee 0x541e0844480cf 0x4c29283b707ea 0x116418a80d7130e) (w 0x255423d847d1336 0x186430988770bc6 0x3b406582ad0c2e 0x111c0e68021018e)) (q (w 0x1444033853900b6 0x1a6247801d00b2 0xd142158a5b0d39 0xb0c4cd822301ae) (w 0x18642bd85e30cee 0x119c13482ad00d2 0x19c2aa854f0026 0x3b402d8447039a))) (q (q (w 0xb402c85110196 0x8600e8021018e 0x1660bd8b110cad 0x22c411b8a5706f5) (w 0x8f436986cf11c2 0x1bec04989990722 0x215437484a1114a 0x2b7c27585c9049e)) (w 0x241c016856304e6 0x16e00e80211212 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1982578),(10,1753174),(13,46),(14,15100551215),(16,16711163951),(17,16175169709),(18,1058470171944542347),(21,8966158071747181101254),(22,15704530991),(25,127558852821160),(26,16712081589),(27,576510784042172441),(29,8265127751547974066200),(30,720660063086346375),(35,11585073224685896048666),(36,707149264204234897),(37,126035128894307208792604731),(40,11693395901397533929811390012770551132068507861026),(43,30226318708691662163992582),(44,8892339553210977157153),(45,203974910156847),(50,1040449725382910150),(72,133605294268622),(74,70374851756058),(78,13825605775),(79,14362542231),(82,576519582752784426),(83,132506654990538),(84,62871780292669494613074056),(85,828750302635262097),(86,139104932528309),(94,72544035363777968966328352),(95,576510785048805395),(98,1139544312495554741),(105,1085496168694890703),(108,70730241035688682462544019),(114,5903660749251633365128),(116,297135835857889432578000699416),(117,9335151511563211866289),(119,309521584144435491191057088546),(123,1396163717200396307),(125,132506722099345),(130,7342772080645354432000200985559082),(131,12322934001327489499150),(137,131956025983003),(140,1288072927291637782),(144,4722848400468722704410),(150,119860592787542),(152,10469728283),(154,16711950489),(161,123709420740631),(162,1825580289944514897476308764278790),(163,2596457948433337617075271555735586),(169,4722848401019082522671),(170,62870636581025026764054663),(182,1135044007980105843),(184,11585037196439035723823),(185,157232310468630),(186,157232310468622),(187,157232310435854),(188,157231907782670),(201,15100780689),(207,80273610948643),(212,98967590600871),(213,94018043199622),(214,74962367019223544285446278),(215,124804368777350),(216,911232676960712175905661231149),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(227,133606166716631),(228,72845455256526777952116878),(231,133605361377487),(232,10847144907794660253702),(233,7627107077052457967525339045756980),(234,11275657350),(238,70370891874318),(239,284756435538809092576119111686),(242,9150287690829002579996),(243,127007485730958),(247,116009685147786),(258,2170465435547780508135207559380998),(259,13355924648406880313355),(260,10994736874783114616842),(261,14905446625006609326090),(262,129758144512172),(265,3367548648892260790728930442054176270729756678),(266,1414190210337841178),(269,1396179110363185174),(274,124258908258418),(279,117269494126184688160931874),(287,8707921675711564857458),(292,8855491120847081283680),(296,856689267492555756559959015430),(299,1085494517682217105),(305,132506251952273),(306,563016481592795165),(310,11289920815357093109778),(312,12081062034),(313,9335169517162608263297),(315,16241811602),(318,111834789002918821263990882),(323,127243722429311588778786836),(328,9335174031206992150696),(329,815239503753166984),(331,12684796050),(337,52174227238944534428395219739197128710),(355,136905372278937),(357,132506654736529),(363,1504245711217672239),(386,576493741612023834),(392,62128917241881),(393,1805998431794724930),(397,136904768422005),(399,1468220762757849094),(400,1468229558850871302),(401,9298253519816232853706),(404,114363101986951),(406,14429659271),(408,118211392708743),(409,1017933926738837618),(419,9298276038911934242894),(424,8855419053355559501905),(426,936862535235256395),(427,133605831098514),(428,12175328513094859710474),(429,12175328519691929477130),(435,132503836164269),(437,70372099932182),(440,62481180615028041366011207636954316847),(444,53199119357155448965939336),(445,1504246261309063182),(446,1504246261309030414),(447,1504245711217672206),(458,1585329197751590944),(476,127006881923177),(479,123709487775768),(481,132505581248651),(484,12470404365078758055954),(485,1771099121151471960081),(486,12470512453668838203410),(492,8929210537655118545042),(496,7674638252319962136712),(497,37783396492969945877331994),(500,157236001505294),(501,1540279456911474758),(502,1540279456911474710),(503,1540279456911376406),(504,1540278906820018198),(507,986406529182908563),(516,133605092409491),(517,9298240006267967348906),(518,1117015867252736089),(522,190221619183690),(523,190221619183642),(524,190221619118106),(525,1558295504352788506),(527,14363025563),(528,1288149350664634390),(529,1117015862554853409),(538,846853145309220564801958363154),(539,1711436585662947388),(540,1360149213027319825),(541,1288082823701569558),(542,56826525286097205461726639515913764870),(544,896294946767257632),(550,1585337444088873040),(551,1585337444088872992),(552,1585337444088807456),(553,576514084523606048),(558,194620672491619),(559,194621209395299),(560,157236001505306),(562,15705358563),(563,16242229475),(564,16242262243),(570,515045622976736181873918869526),(571,262474119626695491017844785186),(572,1094503917571096746),(576,1099011914909565142),(586,16175079577),(588,931039717589282765553613455448),(589,247607957310045204831870730246),(590,891425031574052344718489354278),(605,1053962174002225302),(611,1612398074985766950),(614,101166680875153),(618,1080990361922691111),(622,8966176086146227085451),(624,127008023118031),(626,1504313881341321230),(627,9297861641219789971484),(633,282270278373146871828672757766),(637,103915124400275),(652,927827295346475041),(654,1094504467595583690),(655,114852675792885822152736819),(656,70370891841550),(670,127558852329543),(673,6789154008234084860039),(676,14429577351),(678,188030850195478),(684,1139547061408850093),(688,391843957262516250),(689,1139543212648358057),(691,544998782938046523),(695,13208332681419566997551),(700,123314123386405015691821122),(705,14942159963120948363279),(715,65894057876144377401966614),(716,3539072),(723,14351864145614343323654),(724,16175079457),(725,14499438098204019736582),(726,14647012050793696149510),(727,576523978181787674),(728,14942159955973048975366),(729,15089733908562725388294),(731,3449143),(732,190221619183675),(733,70375254392864),(734,3547451),(736,14315123789751604543522),(737,35063091916325800731099158),(740,139104396075184),(741,1035951069798907937),(742,103367400792108542871592982),(744,76473413563732295976878113),(745,238046415077390),(748,5756032739715620012054),(749,3383583),(753,3514655),(754,1117015867252219962),(756,1080987069696835665),(758,79170139275279),(764,3383424),(765,1612345298024603689),(768,576517380306714638),(770,316946806048744545341571121166),(773,259997331267128355574866067462),(774,11326751249810657181730),(775,133605831139538),(776,1058472919313989746),(778,544997684231667760),(781,3547447),(783,297135834677144667480610062360),(786,133605092892878),(791,576517380373864462),(793,15100739607),(795,80273610948709),(797,11585483105583132950578),(799,1824012830304206914),(800,1035908187906162790),(802,1837523629186318402),(803,1080962878159519856),(806,1058460275534078091),(809,34155954825249611701411857),(811,123155504037921),(812,3514703),(816,810742502202245148),(819,2842967),(820,3449175),(821,3514711),(822,70375254458400),(823,3383643),(825,2482304),(826,2596457946619690480110059634679842),(827,3514715),(829,1116991675178483832),(832,1288061931168702486),(834,1053922586415644778),(837,563003285842886688),(840,1035907082286850064),(842,9298244509318174343337),(843,576527279736946744),(847,70374650470470),(848,136904701190297),(850,1094498968963571858),(856,100955858443749603603120145),(858,8965694149300729634845),(859,136905372786872),(860,563003285842821152),(862,114363102060679),(863,594280740356400289279742697504),(864,4722803382066446860314),(865,1085481323206942862),(866,136904701657295),(867,70372502683670),(868,968387732895285383),(870,3449203),(872,12618090910408166268950),(874,70370489188366),(876,810742502202146832),(877,15089733922307694616582),(879,596749969572003696644126048312),(880,3449209),(881,11275657359),(882,576527278595784729),(884,1139544312226742453),(886,14942272563556993163270),(887,98968060395688),(889,139104932528242),(890,85765799551001),(891,576527280542253112),(892,83569393745953),(894,3440768),(897,576523980329639962),(899,85772108693537),(901,12322933991431280402446),(902,8597119583838905966732),(906,74961296707196870690463759),(913,4868332945538872244789372994633742),(934,4243142982560129482781),(939,129207784661199),(949,3408000),(952,80273610948666),(954,927821796849270862),(958,981864992377716826),(960,127008761233542),(961,1896072074549051439),(962,6789212555029442142344),(966,6789217058629136621718),(968,1844886099645736075278),(970,12685041810),(972,1135006073687965820),(973,37783101309035418944249882),(977,132505044336838),(979,1843345),(980,576523978249035802),(981,8264825962540426330138),(988,12470525977662262501394),(1015,12987084355170791514144),(1018,6774919088359793276237139554197518),(1019,896344759624742151614636867626),(1020,1666464917665529957),(1021,13651108582384393183291),(1023,3506304),(1024,114363102445707),(1032,103365435662481),(1034,70375254384657),(1045,1080943082922696719),(1050,1855545175393804320),(1054,68727262290027),(1060,101716369547399),(1063,133605361377478),(1064,1008885488952279089),(1065,15503999142),(1066,9150593965844059193473),(1068,13893189774),(1072,9150621011627119288416),(1073,129207784521866),(1074,123151745507355),(1075,1094503917638443206),(1076,13872496542763753201752),(1077,126458467762203),(1078,576504186167099414),(1079,9150670551227517247617),(1082,657601420891938867),(1083,3481959),(1084,4722884455657577693222),(1085,1040455773166624934),(1086,118211460325511),(1087,1612398074918617126),(1088,3547423),(1090,1360143715536330794),(1091,6604655040650330390664),(1092,3473536),(1094,1040455773166624902),(1095,15503999015),(1096,1288079525166710798),(1097,190229672321083),(1098,11142315338119512449038),(1099,1013423728900579470),(1100,138555110105273),(1101,15503909014),(1102,14430118038),(1105,12416606354),(1107,7490080713748104462364),(1108,103914385932346),(1109,132506252337312),(1111,132505043869801),(1112,3481935),(1113,16175079584),(1116,3416379),(1118,1134987379708313724),(1119,1008886590141939808),(1121,15101190304),(1124,170436717756438),(1128,70370891874326),(1130,1080943079298834479),(1132,104584701487575831778353185),(1134,576524531696156754),(1135,11585037213481465954351),(1136,3547439),(1137,542281210535329704456755609614),(1138,3416445),(1139,1121484278414344328),(1140,1747451636638908482),(1141,98967926169768),(1142,85768417001505),(1143,1139547611231699122),(1144,1094504467595583658),(1145,3383631),(1146,1396182407488675862),(1149,118211460325518),(1151,139104933011688),(1152,1288055334098911249),(1153,13208386729564038815791),(1154,139104463233197),(1155,138555109933185),(1156,136355549806721),(1159,936862535235272838),(1160,1288079525166628878),(1163,13208413754460270542886),(1165,576524531696025650),(1166,576487143736950822),(1167,1396179110363332646),(1168,127008023109782),(1171,132506722033840),(1173,16175169712),(1174,126454307012635),(1175,70377133736044),(1177,29922832695026112912244742),(1178,1044962121573064870),(1179,129206173802669),(1180,1040445877024571527),(1182,136351858401432),(1184,15638126742),(1185,1035947767102824487),(1186,1594332548849590311),(1187,113812742193233),(1189,86446830160536372779540512),(1190,6383294111765882896523),(1191,86446239810682816666394656),(1192,549957784193497929607120731413282958934050),(1194,3416435),(1197,11142315338119445266446),(1199,13651153631026661179442),(1202,16443654333),(1203,139103456174248),(1204,1035951066040360999),(1205,128107064975502),(1206,1058466322848465038),(1207,129207784038539),(1208,68727597850684),(1210,1139543212648317098),(1211,123155772473377),(1212,1135039612953682062),(1214,1666395090623021115),(1215,127008022642823),(1216,114362497957993),(1218,1414199006430928938),(1220,3481963),(1222,1414193508939948058),(1223,8966099522201434030248),(1224,3416427),(1225,576493741612089370),(1226,91282533493029285021474830),(1227,79171347234849),(1230,28455182449),(1232,1058466323049865370),(1233,1711436585461702716),(1234,132506251927705),(1235,563012083009732650),(1236,1094495120404332698),(1237,3449191),(1238,1558308699096408090),(1239,118211460325578),(1240,968389382498762887),(1243,113259361722383),(1244,1032515441575166157706720935962),(1247,16711614569),(1248,2596457944502815885657300934148130),(1249,133605361377430),(1250,1058466322915647686),(1251,111225898279992691517685777),(1254,13356465095208189386826),(1255,113260167282715),(1257,127008023134415),(1259,563003285842837578),(1260,131951865233435),(1261,15503859878),(1262,1099011915513651410),(1266,123155772538913),(1268,1932092074401251350),(1270,131953543487632),(1272,10552519474048621871126),(1273,7600761190282103619606),(1276,262466865186225991416331452422),(1277,10552519508133482332182),(1279,1135030261869674529),(1280,576510784042172438),(1281,136905573933240),(1282,113253590360079),(1284,98967590600762),(1288,55616491349509745386070151),(1289,15101190297),(1290,4722830402015615115286),(1292,15101198489),(1296,1085497817761079469),(1297,119856968712215),(1298,199018785882147),(1299,9298244509318241452204),(1300,1288072926284922897),(1302,936862535235281035),(1303,14430126215),(1305,1094503917638443174),(1306,62128917250127),(1307,12322906976431257542670),(1308,13577366650333038387277),(1309,927820694585720865),(1310,8892389113150192607367),(1311,238047623168022),(1312,14430126151),(1313,188022394642514),(1316,9150593950447943024690),(1318,1504246261309030447),(1320,12987084341975443939360),(1322,132506722246832),(1324,1711436585998639164),(1325,190221619118139),(1326,91282754871981364071415822),(1327,12507189738243388162054),(1330,1288061931168702478),(1332,133606300934359),(1333,14631010331),(1334,224308023312483),(1335,170430141235250),(1336,1135039063265132746),(1337,1062978719844090062),(1338,981868291314892833),(1341,1558298803491651610),(1343,9187564045425672847533),(1344,576527280542253081),(1347,68727262249057),(1348,9298276039463032750258),(1349,66526963753040),(1350,1288072927291588630),(1351,1049439878985752726),(1353,1085497266461343889),(1354,119860592492571),(1356,8670956114573656211590),(1357,16711999641),(1358,13577348635934797389872),(1360,2028466291749552967052931537059858),(1361,132506655146153),(1362,8265123213312120324128),(1365,15100805201),(1366,84122707067025),(1368,252563344687434976083396608006),(1371,103365435777184),(1372,14429634643),(1373,16712106041),(1376,1765467134794194950),(1377,8043708241232077111328),(1378,64986551913254707258335368),(1379,1080977167783157775),(1382,32040223946947669793529866),(1383,127008761233513),(1385,1751936541212729354),(1386,93702893078760104319565851),(1387,9298276039463637147858),(1388,16712081577),(1389,133055538454726),(1390,1139534412125569177),(1391,1139544862318485692),(1392,14430126287),(1393,8597011493599558443158),(1394,981883686357368922),(1398,843815),(1399,133056410894551),(1402,16712097973),(1403,9335169527061703123170),(1404,132506722107537),(1405,133055538454737),(1406,14351864159359312551942),(1407,14429085719),(1408,85772108308513),(1409,1080917242319331386),(1410,1080987065535692849),(1411,1666466566462398514),(1412,103915124400267),(1414,132506990739601),(1415,14429634631),(1417,1053928084376207393),(1419,846776247560437913),(1421,13355929156955920621615),(1423,136354072559643),(1424,1044962122311016615),(1425,9298280541963685331113),(1426,1612416766616059942),(1427,6973698010165114249352),(1429,98967925956720),(1430,16711360617),(1431,1139547611231772903),(1432,16712007833),(1433,127008761233547),(1434,1058466322915647630),(1436,1116976276444995642),(1437,138555177189585),(1438,7896134288640320413774),(1439,6789163015433339715729),(1440,4722848401019082498074),(1441,9335137998015014060238),(1442,8634085150470546735193),(1444,1504311682318065711),(1446,13208386729564038815782),(1447,136903627784376),(1449,6789217058629136621704),(1451,129207314800782),(1453,138553095847963),(1455,1053968764360220730),(1456,129207784562827),(1457,11142315362309506465839),(1460,1932087675817869326),(1461,124806650757288),(1464,133605361377415),(1465,16711819448),(1466,9298240006267967250602),(1467,316942875637788182249593954330),(1469,16711999657),(1470,1396179110363332630),(1474,810742502202212376),(1475,1053941280395296874),(1477,927840490828922958),(1478,1035941169227751463),(1480,136905372401833),(1481,16712081592),(1487,981888633891168346),(1489,14362542103),(1491,14430126103),(1492,1008905284121591904),(1496,1035926881885814886),(1499,14429634697),(1500,133605361377489),(1502,170430141235238),(1503,103365905481785),(1508,1819518574713471015),(1509,1008919572671488015),(1514,12765583798204147130397),(1515,8264992619920727711840),(1516,15101198493),(1519,13208413754460270772271),(1520,1040445877024596103),(1521,1914089222441812010),(1527,123708950970513),(1532,6789194545029046280331),(1534,515045322516402917370663878790),(1541,963853889651286074),(1543,100949475365900790123339790),(1549,100949475365906288218857486),(1552,1396182408294162473),(1553,7870342485614900686633916969615394),(1554,56825306493165181198278796),(1555,7674566194725924225164),(1556,203417369329699),(1557,139104395698352),(1564,8080642289268698595479),(1567,1058472920455184591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209577 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba4009827d15bd 0x9cc2e4824f10aa 0xb448384eb0ac6 0x16c00e80211212) (w 0x16c22c8af680b7 0x172412788550dd2 0x241c275856304e6 0x740108909005a)) (q (w 0x1724127820c80b7 0x241c484806789d6 0x1a6016801d0042 0x24244b382551855) (w 0x74010890700d2 0x1724374886e80db 0x16c034846700da 0x84484890709d6))) (q (q (w 0x303a00ec02d003a 0x7400d40218106 0xb61cd8652803b 0x147a02dc4090025) (w 0x17e44c980950dd6 0x24c0ee4069803a 0x74436406d803a 0x1fe19f8b5280df)) (q (w 0x68c0d281a10f21 0x216550837a8107 0x16bc134823306d5 0x23c4009408b803a) (w 0x3b43c68734818f 0x6c416940c981ce 0x73411986a30b82 0xab436d8afd03b6)))) (q (q (q (w 0x1fb4064808b16fa 0x2343e687e70ee6 0xafc2af82790126 0x28142fc86bb04d2) (w 0x16642de86fd0b6e 0x2b43f940c9803a 0x24c50282690c76 0xafc2cc85bd0192)) (q (w 0x3b44f940ad803a 0x6440cb80930e6a 0x4c12c80ad02f6 0x4a056c9b7003a) (w 0x154c00940c9879e 0x35e29880128197 0x4a06ec52f0025 0x118c00940e38a66))) (q (q (w 0x44628d855681eb 0x4a08fc51b08d1 0x146c1ed41338a52 0x54600e844e826f) (w 0x15a20acc01d0ad9 0xf54009416f803a 0x6c61e980128313 0x14120eec01d0a11)) (q (w 0x742c541e9803a 0x88e00e85068443 0x1142113c01d0b0d 0x742264231803a) (w 0x9be00e85888487 0x142a139c51b04ed 0x742904275803a 0x9f64d4801284ef))))) (q (q (q (q (w 0x19b2146c51b08cd 0x74363428f803a 0xaa600e86e4853f 0x4a158c01d0d3d) (w 0x146c56d42c995ae 0xb9e433801285b3 0x1bda17cc01d0bf1 0x7424c42fb803a)) (q (w 0xc0600e859885ff 0x1daa181c01d0df9 0x743ff434d803a 0xdae00e888886d3) (w 0x4a1bac01d11a1 0x146c577437b8a3a 0xe7e42780128737 0x2bea1d7c51b1675))) (q (q (w 0x120400943b38a36 0x73e0e78012877b 0x114a1e3c6a50025 0xc8c00943cf803a) (w 0xf4628d89648647 0x23721e9c01d10f1 0x744e343d5803a 0xff6477801287b7)) (q (w 0x4a204ca890025 0x742dd440f96e2 0x110e00e892e887f 0x264a1abc3570025) (w 0x29a40094445803a 0x11365dc8012888f 0x54a227c9c30025 0x26e40094153803a)))) (q (q (q (w 0x2cbc0094451803a 0x74e00e81d288a7 0x4a22ac01d1381 0x7448e446388f2) (w 0x11a600e862e88cf 0xc1223cc01d0d81 0x743d44305803a 0x121e28d85588903)) (q (w 0x241224bc9dd0025 0x7434b44998a36 0x128e00e89f2893f 0x4a253c01d1401) (w 0x24400941ad835a 0x12ae00e86008123 0x4a256c60f0025 0x7404a41c7838e))) (q (q (w 0x4c00e86b4812b 0x12c600e8596895f 0x18121a3c51b068d 0x7452844b7803a) (w 0x130600e8702897f 0x265226cc98f0025 0x23fc00944df803a 0x13ae57a801289d3)) (q (w 0x16ba277c01d0ce5 0x7401b44fd803a 0x13fe5198012806f 0x292280c01d1429) (w 0xac00940a5803a 0x141600e87ee8057 0x246a283c01d0da9 0x146c1ec4509803a)))))) (q (q (q (q (q (w 0xa46148801287b3 0x482285c01d0dbd 0x745404121803a 0x143e00e8a488a1b) (w 0x4a288c01d1585 0x7455244dd89ba 0x147e00e87aa8a3b 0x2dda290c01d1681)) (q (w 0x7440a4529803a 0x14b628d87f88a57 0x238a23ac01d08e9 0x7405f452f803a) (w 0x14600e8050817f 0x19d2298c6250025 0x740a34533803a 0x7600e85d8828f))) (q (q (w 0x4a29ac6e90025 0x146c0564013818a 0xdac22d8be2815b 0x201c2008812818b) (w 0x1f0c1e987c08a37 0x20845ea876687a7 0x152e0cd86328a6f 0x251a2a7c4911699)) (q (w 0x240c3e0455180fa 0x9a414f45538f86 0x155e0c087608aab 0xbea2acc2690241) (w 0x9422adc0e30a72 0xc0a128c3690cee 0x15a636885638cd2 0x38a2b5c04b0699)))) (q (q (q (w 0x1f413b456d84ba 0x15ce0ca88c28ae3 0x2422bec8810601 0x63c46145818852) (w 0x8e2788022831f 0x204a278c08108d1 0x19f411845378a6e 0x138e27182208b0b)) (q (w 0x2e22c3c39d0485 0x2be41a080d30142 0x1412c85c90762 0xb0400640a18012) (w 0x58c0668125057a 0x28432b807901be 0x5ec21582f30046 0x1041f040a18012))) (q (q (w 0x1ee03d82590762 0x8c4bb89e50012 0xe409440a18142 0xb0400540d39092) (w 0x7dc09443e1857a 0xa5c17685130016 0x7de1f083070b26 0x96401189e500f6)) (q (w 0x1ee050817b12ee 0x24ac2ac858d01ad 0x1dc43be86850282 0x6c42488a3035e) (w 0x144e12c85c9060e 0x3e45f8187001d 0x21240038255060d 0x1e40b180e1001e))))) (q (q (q (q (w 0x2840bd814b0a26 0x8c03d82f30856 0x24419d82d880f3 0x49408483c30252) (w 0x7dc12a800b01c2 0x5ec03c800307c2 0x8c03d842b0142 0x186c5de801480f3)) (q (w 0x35c18081cd05b2 0x163423285cb0672 0xec449582cb15f2 0x284451801b055e) (w 0x10ac12c85c900b2 0x1e403d82f30cae 0x1ee55b81d480f3 0x286001832b0f01))) (q (q (w 0x7b4371833d0651 0xc9c42984830f02 0x214a0a5c86306ca 0x5ec0a5800300f6) (w 0x121c149800a8297 0x7b625283410952 0xcec24383e1024d 0x7b60f6848b1662)) (q (w 0x7de39c87fb0e61 0xe6c00a810903da 0x5ec001800900f6 0x116418186cd030a) (w 0x7b621582f30296 0x2df438b82af0155 0x239c2f243298ff6 0x1eec38788d90082)))) (q (q (q (w 0x3f40fb80df0652 0x6bc1cd817b002a 0x7de22c8187030a 0x4419881df0e69) (w 0x19dc36681f714b6 0x7b404a861b0cd6 0x50418083690606 0x279401d873b0e72)) (q (w 0x1cac39e87310cae 0x141a0efc11f077e 0x50400d81ed8116 0x10b421588070f7a) (w 0xca63d3870683ef 0x6140fb448393ca 0x52a252c48301da 0x9a446f874103be))) (q (q (w 0xc0439887390b7a 0x120c179801b0856 0xa34267414b894a 0xd143a081f90296) (w 0x50452d88df09fa 0x16f433b873104d2 0x129439c830106d2 0x52e241801b0856)) (q (w 0x1cc41e081410129 0x2e8c0fb81850e72 0x120c215814b002a 0x70c08f84888297) (w 0xb1430d8bbd090e 0x1e1400a8301055e 0xcf419b833f0736 0x6fc24c8a190ba2))))))) (q (q (q (q (q (q (w 0x25dc213814b02f6 0x2b942b38a08837f 0x77e16282bd0cf6 0x1e1417689ed060d) (w 0x17441cd801503be 0x2b742138495067e 0x25dc0df814b02f6 0x1e9c0a589771432)) (q (w 0x1d640c088068297 0x7141228238837f 0x5a60b48ad30b82 0xb8416e820103da) (w 0xc0424084fd11c2 0x20743de812f0f4a 0x6043bf88170fa6 0xba410b823683bf))) (q (q (w 0x148a0fbc2cf0502 0x7ec16ec45d1792 0x18d40fb82d302a6 0x7340e585b10d1a) (w 0xab409e81670272 0x238413481ed053e 0x1b3418085bd0c36 0x251429141f78606)) (q (w 0x1a341408285123e 0x7ec10085b102d2 0x594090848109fa 0x1b340fb80f901e6) (w 0xc0418188e10c36 0x1d8c00d816584d2 0x1d2c3ae87530ea2 0x1e40efc57f03be)))) (q (q (q (w 0x33c22740798296 0x113a0fbc3c70666 0x14e42b64285819a 0x121e458836a8907) (w 0x1f92244c6cd0605 0x23941a64499967a 0x312254c9a3094b 0x91c278451389a6)) (q (w 0x25c1d2838889e3 0x159e4f483688713 0x15b638e89030e3d 0xa4018841d071d) (w 0xf2a018c0d10212 0xc41eb43cb848e 0xa44259403181a2 0x1041a188bd12ea))) (q (q (w 0x6dc0dc834513ae 0x1df40d581b5035e 0x28b41c38103117e 0xedc1d2833109c2) (w 0xa4601883f301a2 0x133c25983810685 0x6ac0da81af035a 0xcc648888d4835b)) (q (w 0xe0611c81dd09a9 0x9dc270c1870e2d 0x178c47083810662 0xbe41b483010d76) (w 0xf2a198c4cb09a2 0x1c5c4078943030e 0x6c1c883308797 0xd841e18063070e))))) (q (q (q (q (w 0x1e020d6c07d035a 0xcfc487433181ea 0x25a442884b68b13 0xe440d6881d10c2) (w 0x26c48785890786 0xa4406880e70036 0xc41f981010662 0xb1450141ad80fa)) (q (w 0x26c487896f0266 0x40414883f3035a 0x129c3b841338062 0xe3c1b0877d001e) (w 0x34407381010266 0x4ce148803107e6 0x2f428e84a70795 0xa44073801b0cae))) (q (q (w 0xfcc1d1802f0c22 0x344099810310fa 0x29ac20b40bd8062 0x6b62b8838c8267) (w 0xc41f982d90179 0xa460c28738817b 0x1c8c11885d30d0d 0x6ec27b842b12ee)) (q (w 0x132c4ed81c303aa 0x94031828d0036 0xe444b6807d06ba 0x6bc2674231938a) (w 0x1e8c1d282310356 0x25b41ae89c50052 0x34407380bd0192 0x149a05ec03107e6)))) (q (q (q (w 0x1a14320845b10ea 0x6ae06883b70052 0x21ec18186cd071e 0x2f4064811f03de) (w 0x1c92118c03107e6 0x153c24783d50636 0x13c438f856d08b6 0xb660e683031356)) (q (w 0x2074415818702ed 0x232416c431b8e42 0xb66180861b039a 0x20640c3808104ed) (w 0xc6c16c83618e3a 0x22341b485e305b3 0x8c400183890036 0xfcc1db80e70f46))) (q (q (w 0x2f401880c9023e 0x39c16c801a8463 0x21ec1b485e3076e 0x47c118835f03de) (w 0xb6601880c9017a 0x1af41c6800f0ae1 0x34407382d90746 0xc4118835f07e6)) (q (w 0x1b340d5838c85b3 0xfcc16c83a50606 0x8c41af81ef10f6 0xc406480bd023e) (w 0x1940f789da8357 0x62c613406587e6 0x8c61d2809700e2 0x6b216cc9f10035)))))) (q (q (q (q (q (w 0x15f44f841ad81ce 0x6b41d283898036 0xc41f981ab01ce 0x1c7c0a38726835b) (w 0x1c3c388871b0e12 0x8c611884308797 0xf5638785b90e2d 0x91c40d88950f79)) (q (w 0xc6c1ea81870102 0xc042f1867711c2 0x39c118801b06d2 0xf0c05e81ab076e) (w 0x34400181030062 0x40432b41ad835a 0x39c1c44231801e 0xc40d682310356))) (q (q (w 0xe8c35e41ab81a2 0xe941f9838c8463 0x1dc20d5c0310356 0x1a1432084ab0406) (w 0x6c0d5807d0052 0x6b403280bd01a2 0x66404d40658062 0x194014810308ae)) (q (w 0xea404d40bd81a2 0x2f60328029017a 0x2f40ccc3a10719 0xc6032803107e6) (w 0xc40018a130205 0xf5a018c06501a2 0x14dc3e44065883a 0x20741238b62817b)))) (q (q (q (w 0x206c38c88190f7a 0x6ae180843f11c2 0xc0a0d6c03115c1 0x265c3de42478f06) (w 0x27c40e682ad04d2 0x16dc1b485e306c2 0x5040f6431b8606 0x38a1b0c80b0f82)) (q (w 0x454070855d110e 0x6b4084438982c6 0x26dc28341ad8006 0xc02281028753) (w 0x10ac088829c87ab 0x242088c39f04e6 0x1c412d4137826e 0x2fe4584816300ea))) (q (q (w 0x40c0c6811b07aa 0x25341f040718006 0x40c0c680710252 0x11a41b040718006) (w 0x26dc048825b8736 0x28427784de84e7 0x1192050c01b023e 0xd8c05083c7038e)) (q (w 0x2744db806b04e6 0x1d410e84cd0036 0x1ae0c68307047a 0x10ac02f8b310711) (w 0x17e0c680c904fa 0x2760018a990141 0x10a41da8c390685 0x8f408a805f013a))))) (q (q (q (q (w 0x38400581f11022 0x17e0c68117060e 0x17c04880e704b5 0x2c408801b136e) (w 0x39c183823d00d6 0x45c0d6818d0212 0xc081807101c2 0x1354116843880bf)) (q (w 0x1c40af805e80d7 0x1c61d4801a80bf 0x55c1f08129007e 0x4ac0c682ef1612) (w 0x4ac4088070813b 0x45607385068143 0x4ac28341578256 0x26dc0ab805e82bf))) (q (q (w 0x2a0abc1ad0036 0xc1c26680b116a6 0xbf405940b1831a 0x2c461341f18236) (w 0x1840c6815703e2 0x17c04e80a100ba 0x39c0018103035a 0xc1c0228b2680bb)) (q (w 0x1160c682c104aa 0x4da02fc34116a5 0x4a419d83f50222 0x2c070805f0af6) (w 0x2c240c68bf9049e 0x2cc4db811480bf 0x1d40b1812b00c2 0x45c08d83e1049e)))) (q (q (q (w 0x6c0228b0900be 0x40c0c681ad00ba 0x242022c0030212 0x228c3b885550666) (w 0x39c08081af055e 0x8ac495405d808a 0x17c0af816280bf 0x21241778379136e)) (q (w 0x6c02e81090052 0x46c08b818d01ce 0x186c180405d85fa 0x73403ac2ab00bf) (w 0x2dac084887b1762 0xabc07380070352 0x4040db409d857a 0x2c6510892a8143))) (q (q (w 0x27405082310211 0x176022805d0036 0x120204ec0f111e9 0x4bc28f40f1825e) (w 0x5ec0c881970eb6 0x30c52f83cc8207 0xc5c280856707ba 0x9dc1ba804d011e)) (q (w 0x216042837c8187 0x6c088c2030149 0x45e3da830f0616 0x55e4e980311241) (w 0x57e186830f12f9 0x3f420d86670a99 0x55c3e887cf0282 0x3d4186830b0eae)))))))) (q (q (q (q (q (q (q (w 0xb5a08bc1170fae 0xc2408b87cd090e 0x57a08bc79d0616 0x45e3da81170912) (w 0x1e720afc87706d5 0x1f541878309048e 0x3d43ab4117822e 0x3d400283568353)) (q (w 0xf5c0ab8090835b 0x161988005035a 0xd9400483d706ad 0x3d423183270656) (w 0x3d41ab41ad800a 0x163404883bc83e3 0x87600280f5064e 0x874115c327047d))) (q (q (w 0x8ac002421d800a 0xc8c5908a548457 0x1407a88530672 0x6b411584c5043a) (w 0x22409f8174800b 0xa7c29c8aba8113 0x128424541ad8a12 0x8ae1ae827c843b)) (q (w 0xc5419782b10029 0x1b40298ad28463 0xe441aa423f822e 0x6455842478832) (w 0xdd42b3804d0276 0x96e08b83c104ee 0x9ce16480cb092d 0x11ea14ec53901ad)))) (q (q (q (w 0x16ac560415f82be 0x9dc32c80f906fe 0x1932184c11706d2 0xcd4308430b874a) (w 0x1c82186c97f005e 0x6040bf881d0f4e 0x11044e2430f8ec6 0x13bc44a432f96ae)) (q (w 0xcce037801a8663 0x21219ac2db05a5 0x8ea042c3690cb2 0x2b342d984b9003e) (w 0x7e08b836d0c8a 0xfe21aacac70a0d 0x45c102436181fe 0xd9608b85ac840b))) (q (q (w 0x16c2000c1170001 0x45c2d9436d822e 0xc4e08b831286ff 0x23a21c4c1170c7d) (w 0x45c2d3439f822e 0xed608b85aa8753 0x3ba1dec1170dd9 0x45c36d40ef822e)) (q (w 0x84e08b8212878f 0x160a1e6c11708a9 0x45c56943d5822e 0x106608b849a882f) (w 0x51220dc11715f9 0x45c2794145822e 0x3a608b80e8883b 0x14a2218c1170af1))))) (q (q (q (q (w 0x45c0a34439822e 0x14608b8050828f 0x14ca151c1170545 0x45c0b44441822e) (w 0x59608b816482d3 0x1d2061c1170185 0xa7a08bc01b09aa 0x11217dc2fb0906)) (q (w 0x4dc1eb40458012 0xf5e1678236826f 0x297222ac3271001 0x216222dc07d012e) (w 0xf2c390448386be 0x121e35f801a8797 0x25da244c4f11031 0x102224bc4270856))) (q (q (w 0x158c1f5449b88ca 0x122438c43eb8802 0x6c1f5881d0913 0x93c28b43eb8846) (w 0x49c16283e107d6 0x42400a817b0cae 0xcec1c18339062a 0x25c0018009076e)) (q (w 0x39438343838906 0xe0c21243e182f6 0xd7c19d83e10852 0xc0048109012e) (w 0x21441c0433b8906 0x2a2c47086bb103a 0x134400d830105f2 0xf64443849b0996)))) (q (q (q (w 0x108c25983430722 0xa4c09382c50582 0x54084806300fa 0x1e8c00480030856) (w 0x120c04b865712ee 0xd0e19d835f02f6 0xd0c1c0c33f1001 0xd0e214833b8676)) (q (w 0xd0c1c1ca130e0d 0xcee24180970676 0x276a1a1c3a108a9 0xe0409382c10dc6) (w 0xd0c32b8327070e 0x2400181090676 0x5ec241809706be 0x116c0c389688007))) (q (q (w 0xc0447083c30796 0x10ac0ab828d0eae 0x120c04b801b12ee 0xe1af800304fa) (w 0x25c00184290705 0x50c13b40038906 0x120c03e800308ae 0xd7c1d089af0742)) (q (w 0xe1c1c881aa8287 0xa3401280970f46 0x50c1af827d02ae 0xc9400d84830006) (w 0x116c0358690804b 0x3f42b3406b812e 0xf640158315002a 0x10941db80250012)))))) (q (q (q (q (q (w 0xce428b402b86be 0x8f403583a30f46 0x6c18088e109be 0xac1af848300fa) (w 0x1ae1d1832e8057 0xe440d5c5db0b09 0xac00a832f07d2 0xc0128425076e)) (q (w 0xcbe1af848300fa 0x118c197806b090d 0x10941ec83b70056 0xc0a18025002a) (w 0x24241809700c6 0x184241400386be 0x156438740038006 0xda42f189010e3e))) (q (q (w 0xddc1f740258036 0x18e58789168057 0x81a035c185051d 0x14c16a409786a6) (w 0x854110414385a6 0x61c390420785c6 0xcbe1cb852e842b 0x2242028c0510189)) (q (w 0x59c26040c58356 0xc5c5b483688357 0xcee1c9843e8673 0x105c1cf8407051d) (w 0xd0e1b485e30112 0xa4a1a9c0ed00dd 0xab2149c1010072 0x186c134891f021a)))) (q (q (q (w 0x13742078bfc821b 0x7dc0e38465089a 0x8040b4435f8122 0x120427e88e105be) (w 0x5a60b281ed0602 0x13b41468a9314e5 0x1d040b4874314fe 0x6c39881410ab2)) (q (w 0x1cac39e820f049a 0x1621bbc14d0e72 0x2b645c282bf05d6 0x5a417184808703) (w 0xb0c183416982ca 0x5040b4438384a6 0x1d0c00d87310727 0x1cac39e83770702))) (q (q (w 0xdde0a686570e72 0x61401d8b0109d6 0x15ac3a443818892 0xe8e16d82f30e62) (w 0x5ec1c08b850706 0x2c041bb86570e72 0xe0622481850076 0x2ec03e8115176d)) (q (w 0x5041af83a5016e 0xe0403b824d0e62 0xec39c817b06ee 0x61458084490cae) (w 0xdde49e84cc822b 0x1ce412983a3060d 0x21a41ef80948703 0xe7400c805702ce))))) (q (q (q (q (w 0x11f4234844b072e 0x1b740e684910c2a 0x6618189ab05f2 0xd14268837b0e81) (w 0xe5c08381dd146e 0x1cfc0ab87350126 0xda435d86590032 0x1ce439e83e505f2)) (q (w 0x1d0c183801b047a 0xe045c282eb00b2 0xddc0bd803b0e8e 0x11245808657022a) (w 0x2e9c2834019830a 0x2e40da807d0362 0x15e1d281f30152 0x38a054c3b70129))) (q (q (w 0x2f7a05cc2950512 0x15c5c241f388b2 0xd141db89b10172 0x50452d85b905fa) (w 0x195c58083770e62 0x112401d87390032 0x4540bd83690cee 0x61401d8091030a)) (q (w 0x9a41f140198892 0xbcc39887490282 0x3e42aa405785b6 0x504395873d04a2) (w 0xa260b4801a84a3 0x1d0c00d83930df1 0x1124395873d00b2 0x15e5808057029a)))) (q (q (q (w 0x534395873d0511 0x1ce40a080191602 0x1660c284490076 0x94428583ab0e69) (w 0x1d042e487490a76 0x1d0c12c801b0ab2 0xabc32b814100b2 0x4543a3801900ae)) (q (w 0x614224803b0e72 0xefc39d40198df2 0xea423885c08077 0x9a40fd82010a46) (w 0x16649980578346 0xc140fd82010831 0x45618085bd05aa 0x201a128c9690555))) (q (q (w 0x19dc1db80c90b72 0x1ef42aa83690172 0x94607a82508173 0x2ea417580b9060d) (w 0x3b441083770572 0x13345eb40b98076 0x73c2174289860e 0xd7c1d2870d09d2)) (q (w 0xafc5d480770aaa 0x1ef405c8289055e 0x6401d80ed02f6 0x86416682a28173) (w 0x12f45468097046e 0x24d422c87e51796 0xaac4b481cb090a 0x238430d85bd1312))))))) (q (q (q (q (q (q (w 0xda4180836b0bc6 0x205c3de82030a1e 0x6c40d803b01da 0xabc0fa81eb0586) (w 0x1a54232409783ae 0x51c12e881d0812 0x6f440b877f0a1e 0x20720e7c8231036)) (q (w 0x205c3bf8b23028e 0x73a0ebc8231036 0xbcc0eb850f04d2 0x5ec04b83070f7a) (w 0x25e05c801b0032 0x9a430d82510811 0x143c18082b904ba 0x89a0e7c0ed1042))) (q (q (w 0x83406b84d10a72 0x25a44df847a83af 0x75c22c80f51032 0xbe418186eb1356) (w 0x6ec12e82691046 0x94651f83008377 0x6ec5bd829592d2 0xec076801b039e)) (q (w 0xbcc16d81bd0032 0x643de817b060e 0x1d20ddc0970172 0x155427f807592d2) (w 0xabc0fa81eb0f7a 0x3b405c80970376 0x64c00d80190076 0x1d603a801a812f)))) (q (q (q (w 0x206c00981471045 0x1dfc03a830d0173 0x20743de8555102e 0x94c5d482590036) (w 0x7ec2e041bb849a 0x9a40b483cd0836 0x208427581bd82ca 0x440dd82b9056a)) (q (w 0x207440b877f029a 0x1ef45d4827901da 0x964129824d0326 0x6401d801b012e) (w 0xc040e5810c8023 0xad441084eb037a 0x205c3bf803b0572 0x1ef413c801b103a))) (q (q (w 0x1dfc05c410d8032 0x2e63de881d102e 0x9cc44d83f30c21 0x155427580750172) (w 0x1ef400881d5021a 0x9340c98ba901da 0x53404b825904a6 0x4600d80190076)) (q (w 0x279200cc0f50065 0x115a008c0110f4e 0x5ec2c084290766 0x4432b87070ae6) (w 0xce1da86488023 0x115c2b983b30b01 0x1d8a04bc42900eb 0x1c3a05cc76903ca))))) (q (q (q (q (w 0x5fc392872704ca 0x52c22b83af0172 0x115c1d6817b012e 0xe84298410d82f6) (w 0x5ec086814b88ae 0x7b45028506821b 0x4363d3810c8377 0x6d608080450369)) (q (w 0x49a0e7c4170a0d 0xfc1608ac5036a 0x1e620eac17b0022 0x6da0f2c2eb05de) (w 0xb140b641eb8a92 0x5b44b8867a82db 0xbbc0f28b6b03ee 0x4416d82f305d6))) (q (q (w 0x2bfc284416d83aa 0x2824134853b053e 0x7d4215879883eb 0x7545b5867b03ee) (w 0xc1c15e82c5055e 0x7d6008817b02da 0x6dc01c81eb06f1 0x47444e80ba83d7)) (q (w 0x7ac022814902c6 0xc1c00881f500ee 0x2ab20a4c17b02da 0x440a480ff01be) (w 0x309406a83f88293 0x3fc06f800d00ee 0x4dc1d280ba81ab 0x12408e83f902ba)))) (q (q (q (w 0x4de18382bd01aa 0x6c0b480a90959 0x18dc0cf86470282 0x1df40db8771035e) (w 0x4dc080804500ba 0x53418382bd01aa 0x5240ea817b0022 0x1a60a0806881ab)) (q (w 0x24c1ab80310ee9 0x11442ee801b02f2 0x1c5b580e700d2 0x10da018ca090282) (w 0x16f4375898d053a 0x2dac2dc86790cde 0xc455c8a090282 0x2e7c3ca81e51752))) (q (q (w 0xbac1778b0909f6 0x52406a82db05e6 0x2842018c1d5021a 0x3fc09240698202) (w 0x11409240d581c2 0x38403480d50372 0x2dd43424069857a 0x7dc0b281470afe)) (q (w 0x2dac4758a09029a 0x34005819f0c6e 0x2a411240d5800e 0x5a43778b6b0282) (w 0x67c06a8ae50282 0x2c003800d0c6e 0x5340348a091656 0x9640ea817b0022)))))) (q (q (q (q (q (w 0x36018801b049a 0xc633081811751 0x97413481b101c5 0x15fc172855d088a) (w 0x77c02d40a9825e 0x3fc05488230046 0x5ec1268307058a 0x16e0c087bd0022)) (q (w 0x46c03983370175 0x28bc1fc83f5036e 0x32404a81be80e7 0x8c0ef8073076e) (w 0x6043de812f0022 0x2a60bd824d060e 0x32406ac89901c5 0x111413484af100e))) (q (q (w 0x228c05489ff05ca 0x6043de812f00b6 0xc41268307058a 0x5ec086800d1022) (w 0x15fc06a405b8022 0x3565d38b7c8153 0x3541b088a30151 0x93418382c5055e)) (q (w 0xc0430d801102f6 0x139c13485088153 0x32409981be81ab 0x2a41db80d50237) (w 0x1d9c2bf83690cee 0x1d441268307058a 0x44408803102f6 0x2a602d800d021a)))) (q (q (q (w 0x3240df8a6b0129 0x3fc03940d5876e 0x8c0ef80d507f2 0x93418380a90ed2) (w 0x44408803102f6 0x16e02d800d021a 0x73403180e70555 0x1ce01f878480c7)) (q (w 0xbd2054c5571035 0x1e602d800d00f2 0x1d7413484410035 0x3560c088ed0e96) (w 0x3c63ad80f10f79 0x24da06ac0a901aa 0xda40b3865909ca 0x60447687550902))) (q (q (w 0x35428a839101e2 0x8a412682db1526 0xbc4006810d13fe 0x15da06ac05b00f2) (w 0x60405c82c507a2 0x1e4178800d0022 0x43407880d500b6 0x1e602d82db001a)) (q (w 0x4400680730061 0x16c08682f702f6 0x1d6c3cd80a880e7 0x218206ac9ff103a) (w 0x201c23d80c9169e 0x25a44ce84af10ee 0x102c06384591032 0x87c11489ff01aa))))) (q (q (q (q (w 0x6c17b807305e2 0x1d6c40e87bd025e 0x1e402d810d001a 0x1164520847e80e7) (w 0x12c0df81f70192 0x26741a681cd10ee 0x1d8c063875f0036 0x12a405440c78302)) (q (w 0x87c11489ff018e 0x23b416d810d05e2 0x1e12063c1810ec6 0xc6018803f0582) (w 0x440bd8073018e 0x1e402d810d001a 0x9641b3805a80e7 0x440bd803100e6))) (q (q (w 0x882018c10d001a 0xec428a84d1094a 0xc1c16d82ed13fe 0x434006817b04b2) (w 0x16e0088031057a 0xd34064804b037d 0x60447680b901c6 0x324403404b93fe)) (q (w 0xd34240845101c6 0x12c3ad87bd025e 0x12e08689ff05b6 0x12a039c1810ec5) (w 0xbb414c828b0aee 0x340bd83070097 0x16c0088031057a 0x1ce039881c80f3)))) (q (q (q (w 0x4401882bd0095 0x46a025c00d00b6 0x7cc3af40c7876e 0x155c063827301ba) (w 0xc0c0a386771356 0x15dc05c876706d2 0x23b400d805b00e6 0xaf40c0875d0e96)) (q (w 0x4344ff80110062 0xa6c05540b9801a 0x4401882bd0172 0x30fc3aa40ab82f6) (w 0x2a741c883970ebe 0x1d9c17c86bb03ba 0x14d4009857709a2 0x12c05581df0196))) (q (q (w 0x4401882bd0302 0x3402d8073047a 0x2182025c079021a 0x1aec111848f09fe) (w 0x134414982f900f6 0x32c29a80130aee 0xaf40bd82ed03be 0xa140dc40ab8022)) (q (w 0xc1ae822b0d92 0x8e4403807d1796 0xc0421c84af11c2 0x27fc172848101aa) (w 0x1d6c3de812f0156 0x8f4018804b102e 0x434006805b00e6 0x73a006c0790036))))))))) (q (q (q (q (q (q (q (q (w 0x7140e585c10836 0x8dc11c820103f6 0x204018c30111c2 0x1dfc40b87bd0e32) (w 0xc1c00d823d04f2 0x25dc0bd82bd05d6 0x12e008810d001a 0x1c6c38480310e1d)) (q (w 0x6e202dc279030e 0x49443e80ff008a 0x26dc07082bd00fe 0x6c025805b0036) (w 0x25dc1758307047a 0x4415e810d001a 0x114007404b82f6 0x344bb801101fe))) (q (q (w 0x40401e405b821a 0x16c5db8122807b 0xf6008817b007a 0x4203cc1870e39) (w 0x16c44e407f865a 0x2ea203fc50b00fe 0x95412786d9030e 0x1c005800e8157)) (q (w 0x12c055807e800f 0x2c2005c10d001a 0xb0402e8b6b1136 0x134411082db060e) (w 0xbe437584091256 0x37c0bd80ab04e2 0x344bb8011007a 0x15fc2af804b021a)))) (q (q (q (w 0xc1a005c00b0a76 0x37c00582af052e 0x12c055817b007a 0x44086800d12ee) (w 0xc1c16080068017 0x25dc0bd82f30046 0x61c393400f8156 0xbbc003405d9046)) (q (w 0x108c1628b91060e 0x2ac007805d0016 0xf406f804b02f6 0x43400689770022) (w 0xb140da8ae28017 0x114050400f9662 0x2cc40078007151e 0x37c025817b058a))) (q (q (w 0x344bb8011007a 0x40402d4007821a 0x2edc093400f8022 0x12e008817b001e) (w 0x97c2a382df050d 0x1ef401883030566 0xc6040877f102e 0x1c6202dc1870795)) (q (w 0xdc403c40318062 0x23cc37089ab0d76 0x26dc51d837d0caa 0xc54192832b0bd2) (w 0x3c003842307f6 0x6c0058215055e 0x12e086800d0096 0x36c00d88510061))))) (q (q (q (q (w 0x12c40e80070846 0xf4086800d0016 0xc6007889a800f 0xf640d83310f79) (w 0x207400680310911 0xc600d810d0016 0xcb444e8325121d 0x1c3c0b284970122)) (q (w 0x6c0c3871b0e12 0x1c02e8031042a 0x25dc0a6800b001e 0x1e008810d001a) (w 0xdf413a83151301 0x2d405d807d047a 0x361d2838a8017 0x13f2007c1db0c3d))) (q (q (w 0x85c11040118256 0x3bc1c482230366 0xacc0b785451472 0x239435d86dd056e) (w 0x10041a682f9093e 0x12e06f81288063 0x12c09380290211 0x94c01f80070166)) (q (w 0xbbc1758b870582 0x56c094402982f6 0x2e1c160803f0052 0xa60bd82eb05de) (w 0xaf418380af16a5 0x20440bd8077170e 0x424092403f8052 0x2e1c07084cd01a6)))) (q (q (q (w 0x2044003817b099a 0x184342404b8052 0x38a02ec0b702aa 0x1f0c45180fd16fa) (w 0x1b840ac8539055e 0x90c343867f0c36 0x309420f805d0722 0x1004157803f02f6)) (q (w 0x1c00a82c5107e 0x12c15e8b87049a 0x20ea02ec0291022 0xe941d887eb146a) (w 0x93402e811d0176 0xaf441f8b870802 0x540bd804b058a 0xfc0148811000e))) (q (q (w 0x309406680488097 0xa401f804b01be 0xa40c287408053 0xa40c3871e8053) (w 0x32429740298aae 0x6c04980c5101a 0x20ec1cb87c30052 0xb140ab86b70fd6)) (q (w 0xf742dc87c2807f 0x110c1b7867701d2 0x209c34586b906d2 0x7dc406810b0052) (w 0x1bcc420803f08ca 0x15dc29c855f07ca 0x2bfc04a403f858a 0x1143b0404986ea)))))) (q (q (q (q (q (w 0x39c07f86810d0a 0xedc1fc804b945e 0x178c3e182690a12 0x15dc29c803f06d2) (w 0x1a1201fc029058a 0xfe451780ff008a 0x964215894a808b 0xbcc18380eb0036)) (q (w 0x257c28488410a72 0x22040c68045076e 0x9a41a689550602 0x3084104405d8f86) (w 0x105c1b685c10bee 0x1204023804f05c2 0x4bc07c80f309fa 0x13e134843b14ca))) (q (q (w 0x6c610806308ed 0x14fc10780231076 0x14242938b871082 0xabc16082bd12be) (w 0x1d84022805d076e 0x1e1c3e18269009e 0x186c4408029104e 0xfc41f83010b7a)) (q (w 0xc0c4d5834d12aa 0x13e1db8508808b 0x203202ec029051d 0x1f0c0fb84ad1126) (w 0x11941b48677008a 0x18e0a0804880c3 0x19f425384bf0685 0x12c227407985f2)))) (q (q (q (w 0x1fac03c880d0192 0x1e1c1b485e302ae 0xfc41f8029104e 0xfe3e18061008a) (w 0x3f401484a70f85 0x116406803f0ffa 0xab428282e1001d 0x16dc33e898d008e)) (q (w 0x17742ef85db1172 0x1d84097843b0e9a 0xa441387870856 0xfc3fe80fd0216) (w 0x1163e18269008a 0xab428282df001d 0x16dc33e898d040e 0x177c2ed88b911ca))) (q (q (w 0x3f423085610bba 0x138c189400f84d2 0xaec30f862105c6 0xa04141826e808f) (w 0x76c1ff8047808e 0x2df4156850502a2 0x176c47285b70cfa 0x12e13485dd0bbe)) (q (w 0xeec2a083ff0b85 0x11c0ed825080c3 0x2104030810b094a 0x3f43e18269008a) (w 0x1e1c413803f0ffa 0xab400b836c80c3 0x1a1c171861b0366 0x141415b82b314b2))))) (q (q (q (q (w 0x12c1f484a500c2 0x42c0078139027a 0x1f0c13480451082 0xa401f87fd01fa) (w 0x9a414f8787104e 0xfc3fe80fd0f86 0xf1c046801a801f 0x1ff441387870862)) (q (w 0x1ff40148461007e 0x2a1c2f1836f007e 0x1f0c1b48277087e 0x14e442080fd0052) (w 0x100441f82c50aee 0xb14379803f0ffa 0xfc3fe8401107e 0x1f0a007c05d001e))) (q (q (w 0x3c3a08029006e 0x3b41564037901a 0x186c3e181f704d2 0x20c40e680370602) (w 0x3c3a0815708ca 0x1ac3a040378036 0x11240078037168a 0x1d040148352806f)) (q (w 0x6c01b87eb001e 0xde09d8374801f 0xfe02980550149 0x1160f081db0469) (w 0xda413b866b0055 0xa3c403402b879e 0xa3c3f2404b8ad2 0xac40c405d8a02)))) (q (q (q (w 0x206a015c05d0fd2 0xdb42fa405d801e 0x2194403406183a2 0x1e6514870e80d7) (w 0x8ea03fc0fd0435 0x96a050c1a30342 0xd344aa8c2901fa 0xa3a055c0150782)) (q (w 0x30c3f840af8802 0xac2008793106e 0x2c614182268057 0x117c059c37f0d1d) (w 0x2de0a3880c816b 0x49401c80d10211 0x55c00a40398252 0x30e18a84348173))) (q (q (w 0x214a062c1570bc9 0xec40e440c781ea 0x196435840c98316 0x32e18083691102) (w 0x3d453880650591 0xc9c1d2838680cb 0x32e1cc80ca819b 0x52068c0f902ed)) (q (w 0xb4415640d3889e 0x55c057801481ab 0x128c0c989b681b7 0x3761b485e302ee) (w 0x1702070c4290945 0x38e0a0841b1012 0x3a60ff84db0979 0x3ae0ff82190979))))))) (q (q (q (q (q (q (w 0x3be07380fd01a5 0x1c74078c3a511f5 0x2114197882081ff 0x11c423782268203) (w 0xce420983f08213 0x91c545410d862e 0x47658187b68237 0x10fa047c08f01a1)) (q (w 0x10c41f740d1823a 0x24400a831701fa 0x12fc044808f06fe 0x19f42f1866b017e) (w 0x1f0c17c8369069e 0x1efc3b787c10f6e 0x1e1c4d387968113 0x10ca05fc1a3034e))) (q (q (w 0x6a03ac54b00ea 0x5407e812393f6 0x2441b485e30736 0xda42f181228253) (w 0x4a4091c01501fa 0x4ce073889a8253 0x1860ed81a100c1 0x37609980dd0035)) (q (w 0x382099c7a70e1d 0x6c06e801501fa 0x38400d40dd8252 0x24604881228293) (w 0x15dc16280631445 0xfe41db85250a72 0x9a407383030d9a 0x3f444d801480c7)))) (q (q (q (w 0x92a0a8c33301ce 0x22540e28217072a 0xc241ad815312b6 0x106c09e86510c0e) (w 0x284036833b078e 0x2ca0aac01b0126 0xf34291845d0402 0x1f9c3f983470882)) (q (w 0xc0c36682690ee6 0x7ec1ea89508167 0x178c27e81750ab2 0x16dc61086cd06d2) (w 0x273a0acc2690606 0x6c05981590856 0x4a423980f301f2 0x1dcc3db87e70fe2))) (q (q (w 0x10ac059415982a2 0x5c1da85f303a2 0x13409c89cf056e 0x9dc1ba829f055a) (w 0x9a418185b702b2 0x5443f887b70ee6 0x3bc059c12908e6 0x520a8c3330252)) (q (w 0x1fc43f280af038e 0x4a406e80b302a2 0x15dc58383f88167 0x1cec1348151858a) (w 0x9a40aa41598f7a 0xbe433e841108e6 0x178c047830111c2 0x23e00a80cb06d2))))) (q (q (q (q (w 0xfec00d811d1691 0x23c39882c50d6e 0x3cc076801502b2 0x4a406e80e701fa) (w 0xc0c36683690cb2 0x184156408f8166 0x1861348b7d0272 0x1cd2047c08f0665)) (q (w 0x3f4076801502a2 0x5463db826901ce 0xc1c1c180ad1715 0x13340c882d305b6) (w 0x5c03089b70466 0xab402689cf055e 0x54413b837516fa 0x16f404787b704d2))) (q (q (w 0xc0c18085b70d9a 0x4a2030c0b308e6 0x2c6a047c06101de 0x5563de88230492) (w 0x6c049808f04ed 0xb142668b8a811f 0x12644db84eb0d42 0x71c14782770946)) (q (w 0x6c04787e501de 0x4a406e80b300c2 0x23e07e80b880c3 0x15cc53540b380c2) (w 0x1ac200804a81bb 0x55c06e801506ea 0x2cc0308375163e 0x9dc2a883ce81bb)))) (q (q (q (w 0x5660ab80608253 0x1c62094c2310251 0x66c38a415b83ce 0xf2a0b1c7a71186) (w 0xe3444b83a7084e 0x2d5c0ad81630462 0x18413b807d0102 0x6c05980dd02b2)) (q (w 0xa0431182ba82b7 0x1e4c0a9804507aa 0x9a45be81390406 0x542f284010806) (w 0x2d5c00781290892 0xdd42db88e100fa 0x184181830104ee 0x6c05980dd02b2))) (q (q (w 0x20d4218400f82b6 0x5c35b83c7101e 0x1dec5be807f055e 0x2ac025806b0f76) (w 0x55c00a852d0ae6 0x23c13b83750842 0xbe4030837308e6 0x1b342db83690bc6)) (q (w 0x1b12025c00f0606 0x1f40258b57023e 0x18400780b304ee 0xea430e82ba801f) (w 0x54c0d081db0502 0x9a45be813900fe 0x23e0f3870e8097 0x20406d81e70e49)))))) (q (q (q (q (q (w 0x5403083e900fa 0x442055c01b0afa 0xd14347881b0382 0x23442c83c716ae) (w 0x1dfc1f4846100fa 0x184239801b0afa 0x2ce0558015001e 0x1f40b182310331)) (q (w 0x6c00a806107d2 0x2cc3de40db8afa 0x2ce0ac80ab01b6 0x3f403084010251) (w 0x70c1dc849e81b7 0x101404e82b90462 0x16dc535818f0e72 0x36c403830306ea))) (q (q (w 0x2cc03084a71026 0x107206dc01501fa 0x143404e827f002e 0x63c3988b390552) (w 0xdd42db804d0262 0x2ac3de830304ee 0x3f406d87c90f76 0x2cc0078061002a)) (q (w 0x29b200bc06102ae 0x80c51280a506fe 0x229a04ec34d1322 0x4bc04e805d0ae6) (w 0x23c1a283730272 0x234040885916ae 0x9dc1ba807d009a 0x1044030847301fa)))) (q (q (q (w 0x18405c800f0036 0xb1426682d8811f 0x2ae39c8ae5014b 0x50460580a51411) (w 0x100c2758b7b0156 0x178c2b9806b0252 0x3f41ba836914d6 0x5c0078061002a)) (q (w 0x3e0308157011e 0x3d42508aa30031 0x1861d38bd8802f 0xf644a80290079) (w 0x16dc08f888f00fd 0x23e00380150606 0x2b3c01840a5801e 0x1f143e587bd0462))) (q (q (w 0x1efc3b787c9018a 0x3c0038015014a 0x10ac47640a5823e 0x3c052808f0f7a) (w 0x2960bd88c2811f 0x23e04780ab801e 0x8c42b383c10a35 0x1232059c0fd062a)) (q (w 0x47c05cc07f0386 0x1eec062856881b7 0x3f405980db018b 0x1c00a83030b6e) (w 0x5ec04788c3001e 0x15c008408f801e 0xedc1e282831342 0x149c29181cb038a))))) (q (q (q (q (w 0xa7c2db86cd00fe 0x4607e82690606 0x1ef40c380cd0e1d 0x1c00a801106ba) (w 0x3c3ab8459014a 0x2e2047c08f0036 0x1c00a83030b6e 0x6040de40b9801e)) (q (w 0x148c40788070506 0x71405c84590ff6 0x1fc5be81a10396 0x14b42db80fd04d2) (w 0x1c00a83030d9a 0x2cc06280b9801e 0x3c003801501fa 0x23c007817b1186))) (q (q (w 0x43c025408f8036 0x12342ac8231027a 0x2df42af811f00ba 0x1fc0e581c301fa) (w 0x1c00a83030b6e 0x1d5c22c80108097 0x3c00380150096 0x9c09340118036)) (q (w 0x9e2468781005e 0x1b1408f835d0199 0x443de81870e1e 0x5ec461808f001e) (w 0x11c0b24011801e 0xf0440788070302 0x7142b383dd021e 0x2df418a82310342)))) (q (q (q (w 0x6c07e80b900fe 0x16dc17c86eb0abe 0x23c18186cd0a5a 0x3c00380150022) (w 0x7c24781e8805f 0x10542bd826b027e 0x159c0d682c50a0e 0x1be40d5844b07fe)) (q (w 0x1f143de85690782 0x14b4017876f0f76 0x1aec33b86cd11c2 0xbe41b483030602) (w 0x3c003801501fa 0x44047801b06e6 0x22c4d687ba803f 0x3f41b485070cee))) (q (q (w 0x4400f857314d6 0x3c00380150036 0x1cc40c787508023 0x7e387818302fe) (w 0x8dc44a845d00ad 0xc0447083030d9a 0x8b419a8306805f 0xa0c2914047847a)) (q (w 0x11c44a802f08ba 0x72c0e283c70d1e 0x16f4157808300fe 0x4e42db86cd11c2) (w 0xc0c180829f02ce 0x5ec23982690376 0x3c003801501fa 0x14e4284402f8022)))))))) (q (q (q (q (q (q (w 0xb140a2857704d6 0x29342f283e70632 0x19640838055146a 0x60437c81bb06d2) (w 0x1f1450287bd072e 0x3f4017876f0f6e 0x440078007002a 0x4ec1ff80848097)) (q (w 0x28143de811d0ad2 0x6ec3df876f0f6e 0x5407e802f0096 0x6c008800f000e) (w 0x70c247853c8097 0x1c3c11c83db0e16 0x23843d387c511aa 0xda418086bb0cb2))) (q (q (w 0xbc3db8a0505f2 0x4600d804b0022 0x7ec1b6868f05b9 0x50c1698139078e) (w 0x1b34134848102e2 0x68418085bd0606 0x59c1eb402f8396 0xbe023802f03da)) (q (w 0x16f4157807f0036 0xc0414f85b711c2 0x5407e817b0606 0xa42023c269000e) (w 0x1ac5728b9f162e 0x3a025c17b0282 0xb2a023c473008e 0x61c387805584b2)))) (q (q (q (w 0x3c02387bd0022 0x23840bd802e808f 0xa7c15783010b7a 0x16dc03f826901fa) (w 0xbe00380150606 0x1d4202bc17b1155 0x1254398817d0852 0x442d48046810b)) (q (w 0xaf45b54011801e 0x58403b83071022 0x1c32023c0410176 0x97424580d902ba) (w 0xabc17b829f00f6 0x58402180ba8117 0x27c045830709f6 0x2643c081af008e))) (q (q (w 0x79c06683a5138a 0x206a021c003064e 0x5ec02140298052 0x3c003801501fa) (w 0x11e03e81e68087 0x10c470823d007a 0x6a400d800f0602 0x8bc53740438022)) (q (w 0x72c20c82a30836 0x256c3ae81d90482 0x4bc09e8083046e 0xc0c2db80fd02ce) (w 0x5418085bd11c2 0x141a045c203000e 0x2a40458047808e 0x6c07e804300e6))))) (q (q (q (q (w 0x1c00a80110352 0x10ac02d4043801e 0x6c0b3803d160a 0x16e4bb830111c2) (w 0xf2a047c3450139 0x16c28380810856 0x6c0d4804312ee 0x3c003801501fa)) (q (w 0x202405b40438022 0x5040898b5b0106 0x1c00a80fd02ce 0x10641578a6e80b7) (w 0x91412081cb060e 0x256c40482f3047a 0x4f4089805b007a 0x16dc0bd81670282))) (q (q (w 0x5418088e10606 0x3204fc029000e 0x2340438267011e 0x27c283812100fa) (w 0x1c00a80fd08e6 0xa4008801b0086 0x29ac023400d801e 0x5402180fd001a)) (q (w 0x1e02006c00f000e 0x79c023c099070a 0x3407a830b10c6 0xd1442c400d8022) (w 0x2340438267013a 0x27c283812100fa 0x5407e84730052 0x4400d8043000e)))) (q (q (q (w 0x23e007800d12ee 0x2a60a084e100d5 0x2ce53d83450645 0x1ec00c833d1271) (w 0x2cc17980c7156e 0x1f404087170e32 0x5ec1b486770a0e 0x6c003801501fa)) (q (w 0x2a4008800f12ee 0x10c007800d011e 0x11bc1ff839e801b 0x55458d8a430692) (w 0x10940e083b70fee 0x106c1e383450d1e 0x20c4ad81cb013a 0x4ac0b3813d0272))) (q (q (w 0x19ac014820301fa 0x264418088e106d2 0x660038015069a 0x2fc3f381470fe5) (w 0x64021c355151a 0xda42f1802901fa 0x1ca00cc007002a 0x2e2a039c42b0116)) (q (w 0x18c440882e9041e 0x6040c283a90e6a 0x1dcc16d825f04ce 0x4845e5808d010e) (w 0x1c42838a8d0a42 0x642bf801300e6 0x3400880fd08e6 0xda42f180290036)))))) (q (q (q (q (w 0x660078007002a 0x178c07e805b0085 0x10e003801506d2 0x412047c09f14d5) (w 0x204417481c1041e 0xdfc39a86310d1e 0x99c0c081850752 0x21c3b982db04be)) (q (w 0x14840908bcb011a 0x23c0388507151a 0x64021857f0026 0xd3410185e31322) (w 0x3f4239802906d2 0x440078007002a 0x8ea00cc01b001a 0x214c0e182ad05a2))) (q (q (w 0xc0c2db80fd02ce 0x1c00a830111c2 0x8940f78126813f 0xab4155825d055e) (w 0xd8c42980410386 0x61439a832301ea 0x141c5468bcb136e 0x6c07e817b013e)) (q (w 0x16dc1b485e301ea 0x27e00380150606 0xb9c3c083410a85 0x159c5218315081a) (w 0x9741578225076e 0x214c0e182ad0556 0x19ac2db809f08a6 0x3f40bd83690606)))) (q (w 0x3c07a8007002a 0x27e0088019001a 0xd1418a8b3310c5 0x1ac1a88107149a) (w 0x59c0a08113152a 0xb38036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,1058472921126355058),(3,1761313),(5,61151262645945168537185862777825787983),(6,1080990919196008507),(7,1892384),(8,1892467),(9,1139542662825025650),(10,1753174),(11,132506923622514),(12,1080992568933351483),(13,46),(14,702640709861376022),(15,1013423725275988001),(16,12322934004626561294353),(17,16980517037),(18,1053921485359677466),(19,8523413684433599070361),(20,128657893703713),(21,41210733378200633430070590747286175766),(22,4169428079254035619857),(23,517970036200431649),(24,309521583996821001259012775970),(25,1472695771055865862),(26,16712081589),(27,50029926727699),(28,64685316704132068912824465),(29,118207701319704),(30,747786514153224225637118779406),(31,58830448975883),(33,5111761502069282085038954058735649),(34,1360118426701742121),(35,8523413689382676340879),(36,118203607154714),(37,4543799546274185100460133099773979),(39,116006262300722),(40,20605366676720917908702815054700265506),(42,16175128721),(43,132506252337185),(44,503637011892219260677503533414140478570502),(45,623994323983066579953225310235),(46,15705309290),(47,311),(48,132506252337309),(49,75263676019763949252902935),(50,623996742056143393858962735218),(51,139104396075234),(52,7932915191199128821905),(53,123159932829723),(54,43433863675930),(55,43433863675926),(56,113259361550358),(57,5132043908650655654031723598192667),(58,1135030815786983447),(60,10552186171942806749206),(61,103365301502086),(63,1396179112242405414),(65,25840872243214),(66,1085491219951730721),(68,4746653365566619895149458696388640),(69,47152276411048795048255515),(71,594281949282553149937693237275),(72,119860592787488),(74,6107578394),(75,123709487841437),(78,2312459644815036283742985773989894),(79,1080990919196106811),(80,166029410197518),(82,15101190177),(83,132506654990538),(84,8265123208909442785307),(85,15503990991),(86,75263233144817881511747599),(87,66526963752992),(88,14020088505350335438901),(89,454657123813185588132121916524800862593051),(90,34458297014635613919461382),(94,104581233990652157318070354),(95,138554169499683),(97,846853148445275145374047322130),(100,8892109852585470599310),(101,968327251500466193),(102,127007486197905),(104,1080977166776614944),(105,120406590505046),(106,11437247061719987216406),(107,134155586650226),(112,8302021234740544405526),(113,539759690702924679678257225734),(114,5903660749251633365128),(116,13356005718149585920045),(117,13355924648405873598509),(119,14697775127),(120,118211392708750),(122,129208120270962),(123,1396163717200396307),(125,132506722099345),(127,8486470661635262169104),(128,5030631860632397765816286213046286),(129,1008894836948598843),(131,12322934001327489499150),(132,208915598712892),(134,846782120068754462747490697230),(137,131956025983003),(138,30225359365392793736527878),(139,1080990361922764822),(140,1288072927291637782),(141,7018226289886809605349522176401434),(142,1080977166776803386),(144,481917599077490714),(145,119861130412064),(150,119860592787542),(153,15099969552),(154,16711950489),(155,36225824068722396351962589126143950993),(163,37783101309057959738073122),(164,1013430326506291222),(165,123709487841394),(168,13651712124109699268631),(175,57181517660198),(185,157232310468630),(186,157232310468622),(196,120410684416114),(201,15100780689),(215,124804368777350),(217,14905419600110310195234),(224,194621209362531),(233,931043344219167655751412285492),(235,940905462587521425004127207484),(243,127007485730958),(248,1058472920119132274),(251,124259512541298),(258,264949393471234821048244518918),(261,14905446625006609326090),(262,129758144512172),(265,411077715827796721407849408258558233034758),(270,132506654916774),(272,208915598770236),(273,1657386792527921200),(274,124258908258418),(275,1711436585663037500),(280,127007486173272),(287,117570950754779157617704983),(299,1085494517682217105),(305,132506251952273),(310,11289920815357093109778),(315,2147663886),(318,986406529451376754),(324,554652754681563242751472050272),(326,15436898419),(327,6510280736),(330,8486511133002838695958),(335,3758506006),(344,5906292806),(355,136905372278937),(356,9298276035065322029170),(363,1504245711217672239),(380,413),(381,7748177509190992330774),(383,113652309244507547402813528),(384,432),(385,420),(386,32989308600346),(391,131951865233441),(392,62128917241881),(397,69521499751050090746601494),(399,1468220762757849094),(400,1468229558850871302),(404,123705528352801),(409,5301862422),(413,53331616178208),(422,416),(426,8855364958479628582934),(428,12175328513094859710474),(429,12175328519691929477130),(434,1787947744971800582),(436,428),(438,1823976541990764550),(442,2147696662),(447,1841990940500246534),(474,1769933346462318598),(478,1824007879146037254),(483,1842004685469474822),(484,12470404365078758055954),(486,37782621477511772579905570),(489,8634112117636982063142),(490,1823983689890152463),(500,157236001505294),(502,1540279456911474710),(507,986406529182908563),(510,1139547610090455154),(516,9298276030114096889970),(517,9298240006267967348906),(522,190221619183690),(523,213857293492234),(524,30225322435874200030887942),(525,1751932692922064902),(526,34456525915544701768908806),(528,1288149350664634390),(536,15052993577442018517068),(538,846853145309220564801958363154),(542,56826525286097205461726639515913764870),(543,6510215200),(544,37782879916581337239511074),(545,8389558380),(546,32989308665882),(547,128107803238514),(551,120410952876146),(558,194620672491619),(559,194621209395299),(560,157236001505306),(562,15705358563),(563,26391433527334),(564,56628070440974),(570,62871780058454819286024214),(572,436899196801646618),(576,63225945612314),(586,16175079577),(588,8265105228602035347534),(590,891425031574052344718489354278),(593,927827288299667478),(597,56628003291150),(600,8043708236829399711766),(605,1053962174002225302),(611,1612398074985766950),(614,101166680875153),(620,8043744285425212391538),(632,62129319567377),(638,63225878364186),(643,1745010702),(644,63779392602162),(648,981897978665615392),(649,4612203994514123972650),(652,927827295346475041),(655,1008889885857415194),(656,481918149437284378),(661,6510206993),(677,15100813335),(679,108203325485551235583762470),(681,108207494967626950399967279),(684,517972784979501082),(685,7748434218219788238904),(689,343),(691,47834259308566),(695,13208332681419566997551),(697,15101190301),(707,1585329197751664717),(724,16175079457),(731,3449143),(734,3547451),(736,14315123789751604543522),(741,1035951069798907937),(742,103367400792108542871592982),(753,3514655),(754,1117015867252219962),(758,79170139275279),(765,1612345298024603689),(773,259997331267128355574866067462),(774,11326751249810657181730),(781,3547447),(793,15100739607),(812,3514703),(821,3514711),(827,3514715),(832,1288061931168702486),(860,563003285842821152),(865,1085481323206942862),(870,3449203),(890,85765799551001),(892,83569393745953),(899,85772108693537),(939,129207784661199),(979,1843345),(988,12470525977662262501394),(1018,6774919088359793276237139554197518),(1032,103365435662481),(1050,1855545175393804320),(1054,68727262290027),(1073,129207784521866),(1077,126458467762203),(1087,1612398074918617126),(1090,1360143715536330794),(1108,103914385932346),(1111,132505043869801),(1113,16175079584),(1121,15101190304),(1135,11585037213481465954351),(1136,3547439),(1142,85768417001505),(1152,1288055334098911249),(1167,1396179110363332646),(1171,132506722033840),(1174,126454307012635),(1177,29922832695026112912244742),(1184,15638126742),(1185,1035947767102824487),(1191,86446239810682816666394656),(1197,11142315338119445266446),(1204,1035951066040360999),(1205,128107064975502),(1206,1058466322848465038),(1212,1135039612953682062),(1218,1414199006430928938),(1224,3416427),(1232,1058466323049865370),(1233,1711436585461702716),(1234,132506251927705),(1237,3449191),(1243,113259361722383),(1254,13356465095208189386826),(1260,131951865233435),(1272,10552519474048621871126),(1276,262466865186225991416331452422),(1282,113253590360079),(1284,98967590600762),(1297,119856968712215),(1299,9298244509318241452204),(1306,62128917250127),(1307,12322906976431257542670),(1310,8892389113150192607367),(1313,188022394642514),(1333,14631010331),(1338,981868291314892833),(1341,1558298803491651610),(1349,66526963753040),(1350,1288072927291588630),(1353,1085497266461343889),(1354,119860592492571),(1357,16711999641),(1365,15100805201),(1386,93702893078760104319565851),(1388,16712081577),(1398,843815),(1414,132506990739601),(1415,14429634631),(1417,1053928084376207393),(1421,13355929156955920621615),(1423,136354072559643),(1425,9298280541963685331113),(1426,1612416766616059942),(1430,16711360617),(1432,16712007833),(1434,1058466322915647630),(1439,6789163015433339715729),(1441,9335137998015014060238),(1451,129207314800782),(1453,138553095847963),(1455,1053968764360220730),(1456,129207784562827),(1457,11142315362309506465839),(1465,16711819448),(1477,927840490828922958),(1478,1035941169227751463),(1481,16712081592),(1502,170430141235238),(1503,103365905481785),(1509,1008919572671488015),(1520,1040445877024596103),(1527,123708950970513),(1549,100949475365906288218857486),(1552,1396182408294162473),(1553,7870342485614900686633916969615394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209577 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xedc431800903e1 0x3d453d8095068a 0x2f2c3f183690cee 0x19640598507151a) (w 0x5407e83690bc6 0x6c006800f000e 0x27c008801901ea 0x2741a280a68013)) (q (w 0x4f409c895b0396 0x2384014847302ce 0x30c1c7400d8602 0x27400083450cbe) (w 0x23404381a504ce 0x3f4283812100fa 0x3400cc3690cd6 0x4400d84730822))) (q (q (w 0x1c00a80290012 0x83c20c400d801e 0x11040ec81cb0096 0xf44ad880904b2) (w 0x29ac0548b5b0106 0x3f40b38141027a 0x5418088e10052 0x10c438c4095800e)) (q (w 0xe3c1d582310e36 0xdfc1a2834b0716 0x2040d28267013a 0x6403e808d010e) (w 0x3f423985070242 0x12c01180948033 0x29ac054825904ae 0x1c00a800d0032)))) (q (q (q (w 0xa400d80090022 0xc5410e400d801e 0x72c1e38663086a 0x4e4041895b0386) (w 0x19ac01480fd02ce 0x5418088e106d2 0x26da00cc411000e 0x3f400c850700aa)) (q (w 0x5400480110036 0x66006800f000e 0x1a3c12581c101d5 0x72c20d83c70c0e) (w 0xf44ad818703b2 0x3f40b3806b0106 0x264418088e10052 0x8e0038015069a))) (q (q (w 0x1fc452183b70ab5 0xd2c15782c50862 0x2741bf83070e6a 0x1f9c3f1818504b2) (w 0xb6c0d2825d04ce 0x2f2c4db808d010e 0x141c2908121151a 0x19ac00680190046)) (q (w 0x11cc01483690bc6 0x1c00a80fd02f6 0x2427c8011001e 0x2400880170036) (w 0xd144e680468013 0x10ac0f387cb019a 0x363e1834d1322 0x1c51a8a9b0bc9))))) (q (q (q (q (w 0x3c00487bd0df2 0x1c3c476800d0f6e 0x3c00487bd030e 0x15941db82fa801b) (w 0x1f242f280311486 0x1ef43b787bf01fa 0x1c00a83690cd6 0x123c11e8222802f)) (q (w 0x5c1628575060e 0x110c110853905b6 0x1be4008817b09a6 0x1bac35d80090f7a) (w 0x122a00bc00f05f2 0x2ec03d83410462 0x2a2c08e83a517c2 0x1dc16287c90bca))) (q (q (w 0x204426c84cd049a 0x5c3e588a90026 0x540bd87c5001a 0x61c3878011000e) (w 0x1f0c3de88ed0df2 0x1c3c02a800f0012 0x2400787bd030e 0x494157829e801b)) (q (w 0x89406f80cf04ba 0x9a00bc0f503e2 0x290c18a85e5058a 0x19ac00b83b70ace) (w 0x5407e817b06d2 0x23b437c80f5000e 0x34004800f0f7a 0x3605580098022)))) (q (q (q (w 0x10a4187808b1625 0x1c00a80fd00e2 0x3c00487a70036 0x2a343f54017801a) (w 0x178c07e805b0086 0x66003801506d2 0x1e9c2168a6b00e1 0x3c003801501fa)) (q (w 0x2a3428c40238012 0x8c00c402794d6 0x3c00d800d002e 0xb240c48064802f) (w 0x660028427026a 0xca4011c4290009 0x3c00380170032 0x3a00bc0090022))) (q (q (w 0x5e00480170b52 0x7e0bd8bef003d 0x109c0a789a30f95 0x28da014c4290ea2) (w 0xa43dd80319556 0x343db8a05151a 0x1f0c07e817b0036 0x178c17c86eb002e)) (q (w 0x5400483690cb2 0x5c3e2800f000e 0x8c37a8730801b 0x3c003800d0032) (w 0x3600b80090022 0x1edc3dd8a050061 0xda432c801b0f86 0x340428057000a)))))) (q (q (q (q (q (w 0x5ec0088009002e 0x110441c4005801e 0x2b540d081cd104a 0x16dc10182690ab2) (w 0x2618088e10606 0x4bc0e6842b0ebd 0x80c134855915aa 0xc0447083030b6e)) (q (w 0x2602e80050012 0x5401781cd00fd 0x250c56a400d800e 0x24134855911be) (w 0xc042db88e10b7a 0x17410180050606 0x20940a388388013 0x1064084882e801f))) (q (q (w 0x91412082ad059a 0x2fc0078b63039a 0x100c15d4011827a 0x1144c28623002f) (w 0x211c1ea828f015e 0x443c5881d022e 0xbe4375805d0406 0x16f447083030b6e)) (q (w 0x118409c80fd0602 0xda42f183e9011a 0x90420c40118036 0xab44ec8019848a) (w 0x1d7c3ae8b63039a 0x4f404680110856 0x3f423083e90d02 0x240fb801500ba)))) (q (q (q (w 0x16dc1b485e30036 0x119418088e10606 0x3c4194011800a 0x80c25580830047) (w 0x8f45df82aa8053 0x8c017cb63039a 0x48429081a505b6 0xc0c2db802902ce)) (q (w 0x8e0bd830111c2 0x197c32483210869 0xb6c00083b5005e 0x23404381a504ce) (w 0x2a3428381210a42 0x5ec07e802300e6 0x19ac2db88e10022 0xda418183010bc6))) (q (q (w 0x119420881f7002a 0x6c004805d000a 0x1dec40481468003 0x460a0811316b6) (w 0x64236846b08f5 0x69418189ab001e 0x203a007c20308ce 0xa94043800f0092)) (q (w 0x4840ba801501f2 0x178c008846106ea 0x23400c400f86d2 0x734255880915aa) (w 0x50409e811316c6 0xc0c2db820310d6 0x1062008c30111c2 0x2f40e9846d03c6))))) (q (q (q (q (w 0xedc10b82e9029a 0x89423386350dae 0xa8404383d507fa 0x69412e825f054a) (w 0x14840ba80f301f2 0x15fc00883750242 0x1b742f18677001e 0x1423282f906d2)) (q (w 0x6c004805d0406 0x135c174400f8002 0x20cc0e081811636 0xbc34686351032) (w 0x23844c8857f07aa 0x97c13382db0b6e 0xd340118507034a 0x48429083030602))) (q (q (w 0x1c00a808f01fa 0x24000800f02f6 0x602e80050036 0x149c29183df0791) (w 0x1f45ab87e48013 0x46024880a801f 0x19441ad8b0f05ad 0x544050833b078e)) (q (w 0x1964073816b01f2 0x238418186cd06d2 0xab2011c13d0602 0x402014c06f171a) (w 0xacc14187f1009e 0x247c0fd81e11266 0x11740e684ab08d2 0x8c34786630012)))) (q (q (q (w 0x4e40b580a1078e 0x238436684b5027a 0x5407c84110602 0xa343ab802901fa) (w 0xc0c2db82690002 0x1fc2011c0050036 0x9346108b8b015a 0xabc14083070b82)) (q (w 0x105c48f81971022 0x1c4c04382db03f6 0x1dcc3f38b8d0e6a 0x24040ba848109fa) (w 0xa4076802300da 0x178c00d80010eae 0xa3418185b706d2 0x102a011c269000a))) (q (q (w 0x11a411e830705e6 0x288c0fc82af032e 0x2b5448f871702d6 0x29ac4a184f1055a) (w 0x6c0a0886b0226 0xc0447083030b6e 0xc61348005051a 0xabc07389410af5)) (q (w 0x1f9c61187f0807b 0x20d41ac8a7a8087 0x162022c8451026 0xa0401e80451842) (w 0x8cc1b2891f0c9e 0x21c00a81a303f6 0x120427e80f301f2 0x1b41ba817508c2))))))) (q (q (q (q (q (q (w 0x12d413480230062 0x178c17c801b0002 0x1b342db83690cee 0x6444240238606) (w 0x1f9c3f6804585a2 0x2345ab80290fd2 0x3bc13b806f00fa 0x238418185b7027a)) (q (w 0x39c06940478602 0x178c023837508c2 0x2cb458f404b86d2 0x38c22f82b308f6) (w 0x7ec122868f054e 0x12ac23483c705a2 0x16dc0b580f91446 0x250c43583031356))) (q (q (w 0x13e0a0877b000a 0x9dc156808d0089 0x44c4a18809009e 0x16dc0a0813d10d6) (w 0x1418088e10606 0x13e02487e2808b 0x13a02ac1a70169 0x73443f404f80da)) (q (w 0x13c07f805987f6 0x1f4043801500aa 0x118407380f301f2 0x114480837502ea) (w 0x425a80230096 0x26ac1b485e30036 0xa22011c0050606 0x1d6c234823d167e)))) (q (q (q (w 0x1c64081812f02d6 0xabc40c881d09e2 0x3b401d80e7123e 0x1fc00a8269052a) (w 0xc0c2db801b12d2 0x3084410403b800a 0x7ec20b803d0b82 0x120427e80870502)) (q (w 0xa5400a803b02ea 0x178c134807f123e 0x205c18185b706d2 0x6c01189690efe) (w 0x11c022403b800a 0x5201ec4b5000a 0x1f9403e804581e2 0xf4036817508c2))) (q (q (w 0x207427887190076 0xda42f180231032 0x8e002801b0002 0xee00d805f0019) (w 0x20dc3f484011469 0x57400540479066 0x109401c804116e6 0xb141cb8107068a)) (q (w 0x172c49687e90e3a 0x1aec0c3817b1066 0x1c1b4865905f2 0x2e0b3812b000a) (w 0xe60e680d50955 0x1c00a800b008d 0x6240d7400b800a 0xc5ab89a10132))))) (q (q (q (q (w 0xe438e800b0eae 0x5407e812b02ce 0x6c000803b030e 0x8c00383030b6e) (w 0x124415d400b800a 0x154311847b0bf6 0xaac07b825f07aa 0x1fa43b98b8d055a)) (q (w 0xc0c4d585b706aa 0x2341b485e3151a 0x10607e8507010e 0x2c283807d16ae) (w 0x12d40c2803b0036 0x5407e80050002 0x6a005c023000e 0x59c01c400d801a))) (q (q (w 0x11e003801501fa 0x2f2c02a887f12d9 0x141c03e808d010e 0xa544b48267008e) (w 0x16dc4d5803b0036 0x12d400588190606 0x5407e80050002 0x8a005c023000e)) (q (w 0xe400d404b8076 0x5407e816710d6 0x1c18185b70016 0x25aa027c0050046) (w 0x46a02dcb31074a 0x20dc20082b1062a 0x172c405871d00b6 0x1f41b48677030e)))) (q (q (q (w 0x1c00a80fd0a0e 0x1ce10b821280cb 0x17ec23681150832 0x69412f805502be) (w 0x73415682ab01ee 0x104046808700ca 0x12c02785070036 0xc042db89ab11c2)) (q (w 0x1400084b50606 0x2c003801501fa 0x1062027c023030a 0x119c02a81fb0bf6) (w 0x21c00c82670556 0x6c14a8969011a 0x12c28385b71356 0x206440e806b0606))) (q (q (w 0x12d4005804f102e 0x5407e80050002 0x2a52000c023000e 0x3bc00a87170196) (w 0x10ac41c400b81fa 0x734412892d0882 0x50456a81a11286 0x16dc101855904d2)) (q (w 0x1418088e10606 0x26dc00582768033 0x3bc255880a8017 0x1f44bc402382d6) (w 0x7413b89f10856 0x80c0a0800b0046 0x6400283690bc6 0x2c94493400b8036)))))) (q (q (q (q (q (w 0x119c1fd823d062a 0xa9438e80e7002a 0x484480837508c2 0xda42f182030016) (w 0x6c00283031356 0x2bc30e80168017 0x106c0f08015051e 0x2d8c0fb825f0556)) (q (w 0x2a540148b8d0ee6 0x238418185b70fd2 0xda42f181190602 0x5040118277011a) (w 0x5e00282030032 0xeac54984d108e9 0x80c0a08023002e 0x5e12c8019000a))) (q (q (w 0x1244058b0f08f9 0x181c10b824b03c6 0x21c20b846703ee 0x69415280e7002a) (w 0x14841ba846102ea 0x2c05180170242 0xc0c2f189ab0032 0x1423284f906d2)) (q (w 0x402e801b0406 0xf241ee828e8017 0x7840d982830a12 0x12ac234891f03f6) (w 0x24235845d039a 0xf1c1b6868f0cc6 0x9a407c816b0142 0x16dc09c813d0282)))) (q (q (q (w 0xc0447083030d9a 0xab43ab89428013 0x2200bc01b0052 0xc0c2db801701fa) (w 0xa3400d84b50282 0x1d5c0a8400984d2 0x1b418180630d9a 0xa3400480fd002a)) (q (w 0x5e002800b0036 0xc5423e860b08fd 0x10c3ab83fb0022 0x105c119891f0502) (w 0x68c10081fb02ea 0x12042f185b71356 0xa341b4830309fa 0x39c00d806d04d2))) (q (q (w 0x3f400a80f901e6 0x140058009002e 0x14005800906ea 0x6cc159849c8013) (w 0x16dc4d582a70bf6 0xb440fd869b0606 0x8c20b836d00aa 0x250c3bd880b1012)) (q (w 0x3cc0a0813d01de 0x164008401781f2 0x39c22783031356 0x21c02a80fd002a) (w 0x141b485e302ea 0x12d407980f90036 0x13e400280170023 0x26da00bc01b096a))))) (q (q (q (q (w 0x2d5c22384c3161a 0x8e03e81f704fa 0x250c38b88af08f5 0x8c014c86b152a) (w 0x26ac046808100aa 0x12d4002830304ee 0x2e2a011c12b00de 0x126416380350192)) (q (w 0xa3c4db84a30056 0x54037800516ae 0x154014827700fa 0x9dc4d5808d0102) (w 0x1bc25a80050606 0x50409e81390046 0x2c00480170036 0x2400b83750002))) (q (q (w 0x6a004c00b0002 0x2c2005c05d0032 0x78426485c109a2 0x7e416781fb123e) (w 0xf3437585b708d2 0xbe41818bcb082e 0x1d5c14a89691046 0x4f4035801b00ce)) (q (w 0xa3440c877f102e 0x240058269000a 0x204414440178002 0x1c64157818d04b2) (w 0xb94480891f0eb6 0x147c2f185b705b6 0x208c1b48303088a 0x5c00d806712d2)))) (q (q (q (w 0x414682690016 0x13d2005c0050012 0xabc11e8a93099a 0x2ef45b1842b0e32) (w 0x23845e5808112d2 0x9dc00d80150b6e 0x1740fb83030602 0x1440c800108ca)) (q (w 0x1ac077812f0eb6 0x9da00bc0090016 0x5c00d806f001e 0x2c004806b01de) (w 0x1c644a080fa8017 0x1b448080150fca 0x6c2f180e701fa 0x24000836906ea))) (q (q (w 0x1f407840098016 0x3e01d80088017 0x1a3c12581c101d1 0x106c1e388390c0e) (w 0x21ac0e281cb0856 0x20c11b895b125a 0x5407e8167008e 0x238418185b70406)) (q (w 0x1c1a689910602 0xd143614017800a 0xbc04e871d0fd2 0xb6c03e808d010e) (w 0x14842838a8d04ce 0x16dc47080170242 0xda418183010bc6 0x427c805d0036)))))))) (q (q (q (q (q (q (q (w 0x5407e800502f6 0x3c0048187000e 0x661628b92802f 0x1a6c33187b905fd) (w 0x50418c841b078e 0x26843f440238272 0xac41f683b70046 0x21ac00c88370802)) (q (w 0x19ac2db80470b96 0xda418180830dba 0x5407e84f905f2 0x5c002801b000e) (w 0x59c0958001001e 0xb6c08a40198012 0x15415785fb060e 0x2e3412c80f70556))) (q (q (w 0x16dc4db87e90fce 0x3ea011c3031356 0xa638e83ab12d6 0x11b40d980730229) (w 0x97c2fd815f07aa 0xab41558055034a 0x8c01481cd01ee 0x1f4049808d010e)) (q (w 0x141c2db89ab11c2 0x3f40bd83030602 0x64011c007002a 0x3c00b84b50036) (w 0x240008005030e 0xbc16d8304801f 0x16dc4708203008e 0x17418183010036)))) (q (q (q (w 0x1c00a80fd02f6 0x17c02340179032 0x2400788190036 0x2040114019800a) (w 0x6c14a850704d2 0x3c00b84b50032 0x24003801501fa 0xc7a000c001000a)) (q (w 0x3f407c80f30066 0x3e28980508013 0x23413582610409 0xc0c2db8277055a) (w 0x3b45988730802f 0x124c3e4800f002e 0x154c1e9854f091e 0x26ac3e1876f0f7e))) (q (q (w 0x143e081cd0606 0x140c004847c802f 0x204409b40198d72 0x11a411e80191152) (w 0x1dbc0b58a6b027e 0x73418189ab0f7a 0x3b4398819701ce 0x1eec3e084f10e1e)) (q (w 0x119407e801503ee 0x660008017000a 0xdcc00c800b02e9 0x1ef407e801501a2) (w 0x13c438783690bc6 0x1f1400d80050f82 0x9ec20e400b8002 0xaac04680870033))))) (q (q (q (q (w 0x8e1ba8277055a 0x6c0e680170016 0x1418185b70f82 0x2822005c0010f8a) (w 0x1f2c45480131022 0x35c29c883c8027 0xabc12e84cd0026 0x1f0c2328bbd055a)) (q (w 0x1f1400283030b6e 0x23b4003801501fa 0x2c0c3870f0df2 0x1f0457680010f7a) (w 0x812009c001000a 0x9ac130800f063a 0x154c15683d30926 0x1f043b787bf039a))) (q (q (w 0xc0c4d585b70f86 0x5407e80130036 0x43e2800b000e 0x2243dd400b800a) (w 0x119407e801503ee 0x540fb84ba801f 0x1ef407380fd001e 0x8c000800508ca)) (q (w 0xc0c2db87c1039a 0xaaa007c0050002 0x3c00d40138032 0x2401f8024801f) (w 0x1f0c3b7837301f6 0x7341e9848f16be 0xc0c4d585530f82 0x14ac1254009800a)))) (q (q (q (w 0x7f411f81e30c0e 0x1edc50284ab08d2 0x1f043b785530012 0xc0c4d587c30f7a) (w 0x14007800b09f2 0x1c3a004c01b0002 0x2814040848f01f6 0x9dc00d80050aa6)) (q (w 0xc0c4d5800f0012 0x1022004c00b0002 0x289c591848f0aa6 0xc1c17582f31412) (w 0xaac12e82af099a 0x6c12c81cd055a 0x61c47680fd0e1e 0x240bd8007002a))) (q (q (w 0xc0c2db89ab0016 0x1ef400287c108ca 0x4c15640098002 0x6c02681cd011a) (w 0x8441de820a8017 0x12ac23487bb00a6 0x6c008816b01de 0x143e0876f01f2)) (q (w 0x3e00484b50002 0xdd413b85b70015 0x400287c10606 0x914306400b801e) (w 0x12ac234826d0422 0x10f2007c1670182 0x2d5c2f287bb0b0e 0x21c0468a0500b6)))))) (q (q (q (q (q (w 0x9ec007850700fa 0x1efc0e682ad0556 0x1be400487c10ede 0x1c3c003801501fa) (w 0x1f143de800b030e 0xda433582f90cfa 0x1400083030b6e 0x22bc3db400f8036)) (q (w 0x75c22c856f08f6 0x133418382db1152 0xab4155825d055e 0xc0c37585b71356) (w 0x96400d81cd05f2 0x23b407e870f001e 0x5ec0038015030e 0x1ef400287c10016))) (q (q (w 0x82a005c0090002 0x11a4029821106da 0x3cc07c816b0956 0x1f40788a04801f) (w 0x13c4387800f02ea 0x2425a87c10ede 0x141b485e30f8a 0x6c00080fd002a)) (q (w 0x1a421880148023 0xa3c21f8a09073a 0x83427b82f31022 0x13340c887c50f7e) (w 0x1cc418880448027 0xaac1bf82af0026 0x6c0e6831b011a 0x2d5c3dd8421006e)))) (q (q (q (w 0x243de87c10ede 0x178c3e2800b051a 0x1f418185b706d2 0x441ba8277009a) (w 0x6a009c0050002 0x9dc0098017940a 0x1052008c0010022 0x218c3dd83450782)) (q (w 0xa340048b610eae 0x141b486770016 0x40088007002a 0x1edc00b8c1a8027) (w 0x4400380150026 0x1f043e283690cb2 0x4600087bd000a 0x11e453d808713f1))) (q (q (w 0x1d5c00787bb02ea 0x1f043b783730036 0xa3400484b50f7a 0xda433b85e30016) (w 0x407980f9000a 0x6c007806c8027 0x1dbc00987b7001f 0x12d400080050f82)) (q (w 0x131c1c640138012 0x1c3c07d83ab091e 0x6c0e68a050102 0x26ac009827700fa) (w 0x400287c10606 0x2b643e440138022 0x13441138a090a76 0xc1c10682db05d6))))) (q (q (q (q (w 0x16dc15582af099a 0x1f2c17c83030dd6 0x6c0338259039a 0x61c47680fd0e1e) (w 0x4c0bd8007002a 0x24005828d0022 0x43de80050f82 0x42a588c28003)) (q (w 0x2d5c2b984208013 0x4004827700fa 0x3a005c3690bc6 0x143e0876f096a) (w 0x3e00587b70666 0x1d5c018800906e9 0x460078005051a 0x44007803d06e9))) (q (q (w 0x52c00a40138036 0x4400080fd0a96 0xfdc07240118026 0x25c22b833f066e) (w 0x3f4319854b002a 0x253a009c0e70002 0x6c018806d0f4e 0x178c009800f0002)) (q (w 0x4b200bc01106d2 0x5c077801981fa 0x52400040178022 0x12c40c98a6a8047) (w 0x8c000802986ea 0x460078011002e 0x28f459a87a70135 0x18ca001c3a70006)))) (q (q (q (w 0x440018023092a 0x1d401440038002 0x141468b430002 0x3c008800b0006) (w 0x3e00580030246 0x3c00580030121 0xc00f803b0007 0x84099400b8002)) (q (w 0x43e087c50f6e 0x1c1b48659002a 0x186c006800f800a 0x2e001800b0602) (w 0x1f043dd85cd0f6d 0xc02b8000801b 0x401d80848023 0x3200bc00b0006))) (q (q (w 0x4400b803b0ac6 0x5407e80050016 0xa005c003000e 0x2006c001014a) (w 0x10a43af40118f4e 0x26dc283812f008e 0x5407e80010022 0x1c180861b001e)) (q (w 0xc00d800f800a 0x10a43834017801a 0x400b849504c6 0x281200bc00302f6) (w 0x29ac08585070082 0x5407e84b5004e 0xda42f180170016 0x140018007001a))))))) (q (q (q (q (w 0x2a5408687f48017 0x64c4db850710d6 0x5407e80010016 0xda43358659002e) (w 0x140018007001a 0x11c3dd400b8036 0x186c4358a95021a 0xda418085070cd6)) (q (w 0x2c131801b136e 0x5ec000800d002e 0x1c00a80fd000a 0xb438740038006) (w 0x2005c7c10f6e 0x230c000400d8ae6 0x674004801c802f 0x6c000800d002e))) (q (q (w 0x382004c001014a 0x2400d80010026 0x6c004800f001b 0x4e2148000801f) (w 0x340bd82630e0d 0x400784950026 0x3e0c98000801b 0x65407e80970029)) (q (w 0x1e454a40138002 0x3c00981730962 0xda42f18009001a 0x1f14005801a8027) (w 0x2e0038015000a 0x1c44db803910d5 0x2c180861b0036 0x1c00a80fd001e)))) (q (q (q (w 0x24002800d0026 0xdd401280188017 0x2c53580090006 0xdd2001c011001a) (w 0x1c2007c0010a96 0x1c00a80fd0022 0x240058a6b0006 0x6541314003801a)) (q (w 0x9dc25885ec8013 0x43454a400b8a22 0x1c00a816710d6 0x19ac0058a7500e2) (w 0x18cc004806106d2 0x340008005134a 0x22cc00140058006 0x5ec00740018002))) (w 0x340028a6b0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  intro h15 h27 h55 h59 h61 h95 h96 h97 h100 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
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
  have good : Claims4 f s2209577 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,Z2229,Z3540⟩,⟨(R u15 Z308 15),(R u18 Z1299 18),Z2623,Z3761⟩,⟨Z547,(R u96 (R u95 Z1640 95) 96),Z2877,Z3885⟩,⟨(R u15 Z781 15),Z1988,Z3192,Z4000⟩⟩,⟨⟨⟨Z113,Z4139,Z113,Z113⟩,(R u82 Z1108 82),(R u110 Z2311 110),Z3585⟩,⟨(R (R Z352 u79 79) u87 87),(R u27 Z1344 27),(R u100 Z2679 100),Z3799⟩,⟨Z612,(R Z1769 u36 36),(R (R Z2933 u59 59) u61 61),Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),(R u100 Z2042 100),(R u63 Z3269 63),(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4161,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1186,(R u63 (R u15 Z2398 15) 63),Z3637⟩,⟨(R u1 Z423 1),(R u96 Z1437 96),(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨(R u15 Z634 15),(R u100 (R u98 Z1841 98) 100),Z2971,Z3935⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2076,Z3343,(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z231 65),(R u27 Z1239 27),Z2513,Z3704⟩,⟨Z497,Z1508,Z2768,Z3860⟩,⟨(R u110 Z717 110),Z1894,Z3084,Z3956⟩,⟨(R u18 Z981 18),(R u34 Z2131 34),Z3464,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4125,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1046,Z2236,Z3546⟩,⟨(R u15 Z315 15),(R u82 Z1316 82),(R Z2644 u123 123),Z3765⟩,⟨(R (R Z564 u79 79) u91 91),(R u34 (R u1 Z1663 1) 34),(R Z2883 u55 55),Z3898⟩,⟨Z788,(R Z2006 u111 111),(R (R Z3200 u46 46) u61 61),Z4008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4145,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),(R u110 Z2359 110),Z3593⟩,⟨Z382,(R (R (R u27 Z1364 27) u31 31) u59 59),(R u100 Z2683 100),Z3805⟩,⟨(R Z617 u108 108),(R u100 Z1779 100),Z2946,Z3918⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,Z3318,(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1201,Z2435,Z3644⟩,⟨(R u65 Z440 65),(R Z1444 u91 91),(R (R Z2748 u119 119) u125 125),Z3833⟩,⟨Z653,Z1855,Z2989,Z3939⟩,⟨(R u27 Z926 27),Z2086,Z3390,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z239 65),(R u27 Z1248 27),(R (R Z2539 u97 97) u114 114),Z3719⟩,⟨(R u27 Z515 27),(R Z1526 u32 32),Z2779,Z3868⟩,⟨(R u15 Z729 15),(R (R Z1903 u97 97) u102 102),(R Z3092 u59 59),Z3960⟩,⟨(R u82 Z997 82),Z2185,Z3489,Z4108⟩⟩⟩,⟨⟨⟨⟨Z88,Z4130,Z88,Z88⟩,(R u18 Z1077 18),Z2276,Z3566⟩,⟨Z319,(R u82 Z1325 82),Z2652,Z3784⟩,⟨Z585,(R u34 Z1723 34),(R (R Z2906 u119 119) u128 128),Z3904⟩,⟨(R u96 Z817 96),Z2011,(R u110 Z3222 110),Z4012⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1135,(R u110 (R (R Z2377 u102 102) u106 106) 110),Z3598⟩,⟨Z398,(R u27 Z1397 27),(R u100 Z2693 100),Z3810⟩,⟨(R u15 Z622 15),Z1790,(R (R Z2960 u123 123) u125 125),(R Z3924 u93 93)⟩,⟨(R u18 Z890 18),(R u100 Z2056 100),Z3325,(R Z4032 u87 87)⟩⟩,⟨⟨(R u1 Z207 1),Z1224,(R Z2459 u46 46),Z3670⟩,⟨(R u65 Z447 65),Z1464,Z2753,Z3840⟩,⟨(R Z694 u46 46),Z1867,Z2995,(R Z3945 u93 93)⟩,⟨Z940,Z2103,Z3399,Z4083⟩⟩,⟨⟨Z275,(R (R Z1282 u91 91) u93 93),(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨(R u27 Z522 27),(R u96 Z1541 96),Z2794,Z3876⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1918 34),Z3112,(R Z3986 u93 93)⟩,⟨(R u82 Z1009 82),(R Z2196 u59 59),Z3496,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4135,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),(R (R Z2300 u46 46) u61 61),Z3578⟩,⟨Z333,(R u82 Z1332 82),(R Z2670 u36 36),Z3792⟩,⟨Z597,Z1764,(R Z2911 u128 128),Z3909⟩,⟨Z821,Z2020,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4016⟩⟩,⟨⟨⟨Z172,Z4157,Z172,Z172⟩,(R (R Z1154 u31 31) u55 55),(R u63 Z2390 63),Z3620⟩,⟨Z404,(R u27 Z1404 27),Z2710,Z3823⟩,⟨(R u15 Z630 15),(R u100 (R u98 Z1828 98) 100),Z2965,Z3930⟩,⟨(R u82 Z903 82),Z2065,Z3335,(R Z4054 u93 93)⟩⟩,⟨⟨Z218,(R u96 Z1228 96),Z2488,Z3686⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),Z2761,Z3849⟩,⟨Z705,Z1875,(R (R Z3015 u106 106) u114 114),Z3951⟩,⟨(R u18 Z971 18),(R (R Z2114 u97 97) u106 106),Z3456,Z4095⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z1288,(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨(R u27 (R u15 Z529 15) 27),(R u96 (R u95 Z1634 95) 96),Z2859,Z3881⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1979 u55 55),(R (R Z3121 u108 108) u123 123),Z3996⟩,⟨Z1023,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3525,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,Z2230,Z3542⟩,⟨(R u15 Z309 15),(R u18 Z1303 18),(R (R Z2641 u119 119) u123 123),Z3762⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 Z1643 96),Z2878,Z3886⟩,⟨(R u15 Z782 15),Z1991,Z3195,Z4003⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),Z2320,Z3586⟩,⟨Z353,(R u27 Z1349 27),Z2680,Z3800⟩,⟨(R Z613 u108 108),(R Z1770 u36 36),(R (R Z2934 u59 59) u61 61),Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),(R u100 Z2043 100),(R u63 Z3270 63),(R Z4024 u87 87)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4162,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1188,(R u63 Z2399 63),Z3639⟩,⟨(R u1 Z424 1),(R u96 Z1438 96),Z2732,Z3830⟩,⟨Z638,(R (R u100 Z1850 100) u108 108),Z2972,Z3936⟩,⟨Z917,Z2077,Z3351,(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z232 65),Z1242,Z2525,Z3706⟩,⟨(R (R Z509 u66 66) u106 106),Z1509,Z2773,Z3861⟩,⟨Z718,Z1898,Z3085,Z3957⟩,⟨(R u18 Z983 18),(R u34 Z2132 34),Z3465,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4127,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1048,Z2239,Z3547⟩,⟨Z316,(R u82 Z1319 82),(R (R Z2645 u119 119) u123 123),Z3771⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R Z2884 u55 55),Z3899⟩,⟨Z814,(R (R Z2008 u111 111) u119 119),(R (R Z3201 u46 46) u61 61),Z4009⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R u110 Z2365 110),Z3594⟩,⟨Z384,(R (R (R u27 Z1366 27) u31 31) u59 59),(R u100 Z2690 100),Z3806⟩,⟨Z618,(R u100 Z1780 100),Z2947,Z3920⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,Z3319,(R Z4029 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4166,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1208 u32 32),Z2453,Z3651⟩,⟨(R u65 Z441 65),Z1452,(R (R Z2750 u119 119) u125 125),Z3835⟩,⟨(R (R Z670 u79 79) u93 93),Z1860,Z2990,Z3941⟩,⟨(R u27 Z934 27),Z2088,Z3392,(R Z4064 u93 93)⟩⟩,⟨⟨Z244,(R u27 Z1251 27),(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨(R u15 Z517 15),(R u96 Z1538 96),Z2781,Z3873⟩,⟨(R u15 Z735 15),(R u34 Z1906 34),(R Z3093 u59 59),(R Z3981 u87 87)⟩,⟨(R u82 Z998 82),(R Z2191 u59 59),Z3491,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1081 18),Z2294,Z3574⟩,⟨(R u15 Z320 15),(R u82 Z1328 82),Z2654,Z3786⟩,⟨Z590,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2907 u119 119) u128 128),Z3906⟩,⟨Z818,Z2013,(R u110 Z3223 110),Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1141,(R u110 (R (R Z2380 u102 102) u106 106) 110),Z3602⟩,⟨Z400,(R u27 Z1398 27),(R Z2695 u114 114),Z3813⟩,⟨Z624,Z1791,(R (R Z2961 u123 123) u125 125),Z3926⟩,⟨(R u18 (R Z900 u2 2) 18),Z2057,Z3327,(R Z4033 u87 87)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1225 96),Z2460,Z3680⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),Z2755,Z3841⟩,⟨(R Z695 u46 46),Z1868,Z2998,Z3947⟩,⟨Z953,Z2106,Z3434,Z4085⟩⟩,⟨⟨Z276,(R (R Z1283 u91 91) u93 93),Z2594,Z3737⟩,⟨(R u27 (R u15 Z524 15) 27),(R u96 Z1542 96),(R (R Z2802 u102 102) u114 114),Z3878⟩,⟨(R (R u15 Z747 15) u31 31),Z1958,(R (R (R Z3118 u108 108) u123 123) u128 128),Z3993⟩,⟨(R u82 Z1010 82),Z2211,Z3500,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),(R Z2302 u61 61),Z3579⟩,⟨(R (R Z347 u79 79) u87 87),(R u82 Z1334 82),(R Z2671 u36 36),Z3793⟩,⟨Z599,Z1765,Z2912,Z3910⟩,⟨(R u96 Z822 96),Z2021,(R u63 Z3265 63),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4158,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R Z1155 u31 31) u55 55),(R u63 (R u15 Z2392 15) 63),Z3632⟩,⟨Z405,(R Z1420 u32 32),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R u15 Z631 15),(R u100 (R u98 Z1829 98) 100),Z2966,Z3931⟩,⟨(R u82 Z906 82),Z2067,Z3337,(R Z4055 u93 93)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1231 u87 87),Z2499,Z3688⟩,⟨Z459,Z1500,Z2762,Z3854⟩,⟨Z714,Z1877,(R (R Z3016 u106 106) u114 114),Z3952⟩,⟨(R u18 Z972 18),(R (R Z2115 u97 97) u106 106),Z3460,Z4097⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u18 Z1290 18),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u15 Z530 15),(R u96 (R u95 Z1635 95) 96),Z2871,Z3882⟩,⟨Z777,(R Z1982 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128),Z3997⟩,⟨Z1025,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3536,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z2233,Z3543⟩,⟨Z310,(R u18 Z1306 18),(R (R Z2642 u119 119) u123 123),Z3763⟩,⟨(R (R Z561 u79 79) u91 91),(R u96 Z1646 96),(R Z2880 u55 55),Z3895⟩,⟨(R u15 Z784 15),Z1997,(R (R Z3198 u46 46) u61 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z372,(R u27 Z1355 27),(R u100 Z2681 100),Z3801⟩,⟨(R Z614 u108 108),(R u100 Z1777 100),(R (R Z2935 u59 59) u61 61),Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),(R u100 Z2044 100),(R u63 Z3272 63),(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4163,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1189,(R u63 (R u15 Z2401 15) 63),Z3641⟩,⟨(R u1 Z426 1),(R u96 Z1439 96),Z2736,Z3831⟩,⟨Z643,Z1852,Z2977,Z3937⟩,⟨(R u27 Z922 27),Z2080,Z3363,(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z233 65),Z1245,(R (R Z2537 u97 97) u114 114),Z3716⟩,⟨(R (R Z510 u66 66) u106 106),Z1510,Z2776,Z3864⟩,⟨(R u15 Z725 15),(R (R Z1900 u97 97) u102 102),Z3086,Z3958⟩,⟨(R u18 Z985 18),Z2170,Z3467,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1070 u87 87) u93 93),Z2242,Z3553⟩,⟨(R u15 Z317 15),(R u82 Z1322 82),(R (R Z2646 u119 119) u123 123),Z3773⟩,⟨Z571,(R u34 (R u1 Z1668 1) 34),Z2898,(R Z3900 u87 87)⟩,⟨(R u96 Z815 96),(R (R Z2009 u111 111) u119 119),(R u110 Z3220 110),Z4010⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4149,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1130,(R u110 Z2371 110),Z3595⟩,⟨Z387,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2691,Z3808⟩,⟨(R u15 Z619 15),(R u100 Z1781 100),Z2948,Z3921⟩,⟨(R u82 (R u65 Z864 65) 82),(R u100 Z2054 100),Z3321,(R Z4030 u87 87)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4167,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1222 96),(R Z2456 u46 46),Z3661⟩,⟨(R u65 Z443 65),Z1453,(R Z2751 u125 125),Z3837⟩,⟨Z671,Z1862,Z2991,Z3942⟩,⟨(R u27 Z935 27),Z2089,Z3395,Z4079⟩⟩,⟨⟨Z249,Z1260,(R u34 (R u18 Z2557 18) 34),Z3726⟩,⟨(R u27 (R u15 Z518 15) 27),(R u96 Z1539 96),Z2783,Z3874⟩,⟨(R u15 Z739 15),(R u34 Z1911 34),(R Z3094 u59 59),(R Z3982 u87 87)⟩,⟨(R u82 Z1000 82),(R Z2193 u59 59),Z3493,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4132,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),(R (R Z2297 u46 46) u61 61),Z3575⟩,⟨Z323,(R u82 Z1329 82),Z2656,Z3787⟩,⟨Z593,Z1746,(R (R Z2909 u119 119) u128 128),Z3907⟩,⟨(R u96 Z819 96),Z2014,(R (R Z3225 u125 125) u128 128),Z4014⟩⟩,⟨⟨⟨Z146,Z4155,Z146,Z146⟩,(R (R Z1151 u31 31) u55 55),(R u110 (R (R Z2381 u102 102) u106 106) 110),Z3603⟩,⟨Z401,(R u27 Z1402 27),Z2700,Z3816⟩,⟨Z626,Z1792,(R Z2963 u125 125),Z3928⟩,⟨(R u82 Z901 82),(R Z2061 u102 102),Z3328,(R Z4051 u93 93)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1226 96),(R u110 Z2476 110),Z3683⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),Z2756,Z3847⟩,⟨Z702,Z1872,Z3004,Z3949⟩,⟨(R (R Z964 u87 87) u91 91),Z2109,Z3445,Z4091⟩⟩,⟨⟨Z281,(R Z1286 u93 93),Z2597,Z3738⟩,⟨(R u15 Z525 15),(R Z1551 u93 93),(R (R Z2804 u102 102) u114 114),Z3879⟩,⟨(R (R u15 Z748 15) u31 31),Z1959,(R (R Z3119 u123 123) u128 128),Z3994⟩,⟨(R u82 Z1011 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3505,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R u110 Z2307 110),Z3581⟩,⟨(R (R Z350 u79 79) u87 87),Z1337,(R Z2673 u36 36),Z3794⟩,⟨Z605,Z1766,Z2920,Z3912⟩,⟨(R u96 Z823 96),Z2025,(R u63 Z3266 63),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4159,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1182,(R u63 Z2394 63),Z3633⟩,⟨(R u1 Z417 1),(R u96 Z1432 96),(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨(R u15 Z632 15),(R u100 (R u98 Z1837 98) 100),Z2968,Z3932⟩,⟨(R u82 Z907 82),Z2070,Z3339,(R Z4056 u93 93)⟩⟩,⟨⟨(R u65 Z225 65),Z1235,Z2511,Z3697⟩,⟨Z460,Z1506,Z2763,Z3858⟩,⟨(R u110 Z715 110),Z1892,(R (R Z3017 u106 106) u114 114),Z3953⟩,⟨(R u18 Z973 18),(R u34 Z2119 34),Z3462,Z4099⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u27 (R u15 Z531 15) 27),(R u96 (R u95 Z1637 95) 96),Z2872,Z3883⟩,⟨(R u15 Z778 15),(R Z1983 u55 55),(R (R Z3123 u108 108) u128 128),Z3998⟩,⟨Z1027,(R (R Z2222 u111 111) u123 123),Z3538,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,Z2235,Z3545⟩,⟨(R u15 Z314 15),Z1311,(R Z2643 u119 119),Z3764⟩,⟨(R (R Z563 u79 79) u91 91),(R (R u96 Z1658 96) u128 128),(R Z2881 u55 55),Z3896⟩,⟨(R u15 Z786 15),(R (R Z2005 u111 111) u119 119),(R Z3199 u61 61),Z4007⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),(R u110 Z2358 110),Z3591⟩,⟨Z378,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2682,Z3803⟩,⟨(R Z616 u108 108),(R u100 Z1778 100),(R (R Z2938 u59 59) u61 61),Z3917⟩,⟨(R u18 (R u1 Z840 1) 18),Z2045,Z3317,(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4164,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1192,(R u63 (R u15 Z2402 15) 63),Z3642⟩,⟨(R u65 Z434 65),Z1440,(R (R Z2747 u119 119) u125 125),Z3832⟩,⟨Z651,Z1854,Z2978,Z3938⟩,⟨Z924,Z2083,Z3366,(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z238 65),(R u27 Z1247 27),(R (R Z2538 u97 97) u114 114),Z3718⟩,⟨Z512,(R Z1522 u32 32),Z2778,Z3866⟩,⟨(R u15 Z726 15),(R (R Z1901 u97 97) u102 102),Z3087,Z3959⟩,⟨(R u18 Z986 18),Z2172,Z3488,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4129,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1076,(R Z2247 u36 36),Z3560⟩,⟨(R u15 Z318 15),(R u82 Z1323 82),Z2647,Z3774⟩,⟨Z584,(R u34 (R u1 Z1669 1) 34),Z2901,(R Z3902 u93 93)⟩,⟨Z816,(R (R Z2010 u111 111) u119 119),Z3221,Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4151,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1132,(R u110 (R (R Z2376 u102 102) u106 106) 110),Z3596⟩,⟨Z391,Z1394,(R u100 Z2692 100),Z3809⟩,⟨(R u15 Z621 15),Z1789,(R (R Z2959 u123 123) u125 125),(R Z3922 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u100 Z2055 100),Z3323,(R Z4031 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1223 96),(R Z2458 u46 46),Z3665⟩,⟨(R u65 Z446 65),Z1455,(R (R Z2752 u119 119) u125 125),Z3839⟩,⟨Z674,Z1866,Z2992,(R Z3943 u87 87)⟩,⟨(R u27 Z937 27),Z2102,Z3397,Z4081⟩⟩,⟨⟨Z261,Z1271,(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨(R u15 Z519 15),(R u96 Z1540 96),Z2788,Z3875⟩,⟨(R u15 Z742 15),(R u34 Z1917 34),(R Z3096 u59 59),(R Z3985 u93 93)⟩,⟨(R u82 Z1007 82),(R Z2195 u59 59),Z3495,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4133,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),(R (R Z2299 u46 46) u61 61),Z3577⟩,⟨Z330,(R u82 Z1331 82),Z2665,Z3789⟩,⟨Z594,Z1763,(R (R Z2910 u119 119) u128 128),Z3908⟩,⟨(R u96 Z820 96),Z2019,(R u63 Z3235 63),Z4015⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4156,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,(R (R Z1153 u31 31) u55 55),(R u63 Z2385 63),Z3613⟩,⟨Z403,(R u27 Z1403 27),Z2706,Z3817⟩,⟨Z628,(R u100 (R u98 Z1826 98) 100),(R (R Z2964 u123 123) u125 125),Z3929⟩,⟨(R u82 Z902 82),Z2064,Z3333,(R Z4053 u93 93)⟩⟩,⟨⟨(R u1 Z213 1),Z1227,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3684⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),Z2757,Z3848⟩,⟨Z703,Z1874,(R (R Z3012 u106 106) u114 114),Z3950⟩,⟨Z970,(R (R Z2112 u97 97) u106 106),Z3452,Z4093⟩⟩,⟨⟨Z287,(R (R Z1287 u91 91) u93 93),Z2598,Z3739⟩,⟨(R u27 Z528 27),(R u96 (R u95 Z1633 95) 96),(R (R Z2805 u102 102) u114 114),Z3880⟩,⟨(R (R u15 Z749 15) u31 31),Z1965,(R (R (R Z3120 u108 108) u123 123) u128 128),Z3995⟩,⟨(R u82 Z1012 82),(R (R Z2218 u108 108) u111 111),Z3524,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1107 82),(R u110 Z2309 110),Z3582⟩,⟨(R (R Z351 u79 79) u87 87),(R u27 Z1343 27),Z2678,Z3795⟩,⟨Z608,(R Z1768 u36 36),Z2922,Z3913⟩,⟨Z830,Z2031,(R u63 Z3267 63),(R Z4022 u87 87)⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,Z1185,(R u63 Z2396 63),Z3635⟩,⟨(R u1 Z421 1),(R u96 Z1433 96),(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨(R u15 Z633 15),(R u100 (R u98 Z1838 98) 100),Z2969,Z3934⟩,⟨(R u82 Z910 82),Z2074,Z3341,(R Z4057 u93 93)⟩⟩,⟨⟨(R u65 Z227 65),(R u27 Z1236 27),Z2512,Z3703⟩,⟨Z486,Z1507,Z2767,Z3859⟩,⟨(R u110 Z716 110),Z1893,Z3071,Z3955⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3463,Z4101⟩⟩,⟨⟨Z303,(R u18 Z1297 18),(R (R Z2620 u55 55) u59 59),Z3760⟩,⟨Z542,(R u96 (R u95 Z1638 95) 96),Z2873,Z3884⟩,⟨(R u15 Z779 15),(R Z1984 u55 55),Z3177,Z3999⟩,⟨Z1032,Z2224,Z3539,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

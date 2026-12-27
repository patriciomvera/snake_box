import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2203804 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 7047028807) (lf 68727329366077) (lf 138554572243056)) (node (lf 12416393365) (lf 1089990970819895442) (lf 3350935) (lf 12416393365)) (node (lf 3825606697) (lf 778319) (lf 3383707) (lf 3825606697)) (node (lf 16443220149) (lf 129758144315562) (lf 16241680498) (lf 16443220149))) (node (node (lf 2885804043) (lf 120410416439435) (lf 8658067569) (lf 2885804043)) (node (lf 119857170497674) (lf 15101255881) (lf 3342675) (lf 119857170497674)) (node (lf 4094009387) (lf 133056343859362) (lf 9664503824) (lf 4094009387)) (node (lf 33539064487979) (lf 13577380161132188991536) (lf 16643981370) (lf 33539064487979))) (node (node (lf 86321394720907) (lf 114363102445710) (lf 3383707) (lf 86321394720907)) (node (lf 6509830161) (lf 120410684874907) (lf 3506535) (lf 6509830161)) (node (lf 1360113478899417126) (lf 1044962122311188646) (lf 1245285) (lf 1360113478899417126)) (node (lf 16980091061) (lf 134706483716307) (lf 14631485530) (lf 16980091061))) (node (node (lf 113259295359110) (lf 123709085524113) (lf 3506479) (lf 113259295359110)) (node (lf 434217) (lf 139103322218715) (lf 3359091) (lf 434217)) (node (lf 1466419) (lf 136904835915945) (lf 136349911810076) (lf 1466419)) (node (lf 811075) (lf 139104664576181) (lf 126458870415456) (lf 811075)))) (node (node (node (lf 1204363) (lf 13490512009) (lf 14020102025498824769596) (lf 1204363)) (node (lf 6107144219) (lf 14832804051) (lf 3342661) (lf 6107144219)) (node (lf 12416524455) (lf 12987084341976450695200) (lf 3506559) (lf 12416524455)) (node (lf 417831) (lf 62129722712109) (lf 548910) (lf 417831))) (node (node (lf 9597722763) (lf 128656686538890) (lf 8657969249) (lf 9597722763)) (node (lf 8117414157133615939724) (lf 14430052505) (lf 3539291) (lf 8117414157133615939724)) (node (lf 7315365933) (lf 893029) (lf 136349106503696) (lf 7315365933)) (node (lf 1414163272303001642) (lf 132507057856689) (lf 15704342595) (lf 1414163272303001642))) (node (node (lf 1171471) (lf 53331750412361) (lf 3473695) (lf 1171471)) (node (lf 10805780625) (lf 120960977551514) (lf 3391851) (lf 10805780625)) (node (lf 1450033) (lf 66528037642343) (lf 16241590386) (lf 1450033)) (node (lf 139100905971869) (lf 134156727763122) (lf 15705227370) (lf 139100905971869))) (node (node (lf 7674638256168252850312) (lf 1728595) (lf 3408183) (lf 7674638256168252850312)) (node (lf 1482921) (lf 139103053766813) (lf 3342709) (lf 1482921)) (node (lf 98968060313746) (lf 1080992019110232232) (lf 1335354) (lf 98968060313746)) (node (lf 1630279) (lf 1135043461982863540) (lf 138553498501216) (lf 1630279)))) (node (node (node (lf 13355786375) (lf 1646729) (lf 139104664395965) (lf 13355786375)) (node (lf 6107127819) (lf 2007253) (lf 3244363) (lf 6107127819)) (node (lf 15637881001) (lf 123709823778976) (lf 9663963152) (lf 15637881001)) (node (lf 8120639529) (lf 139104127639725) (lf 13825065018) (lf 8120639529))) (node (node (lf 10403045515) (lf 7315628109) (lf 3227907) (lf 10403045515)) (node (lf 2214813711) (lf 16711950537) (lf 3514795) (lf 2214813711)) (node (lf 12685025453) (lf 1612345848116297798) (lf 1335448) (lf 12685025453)) (node (lf 1548349) (lf 132506990543024) (lf 123159127523406) (lf 1548349))) (node (node (lf 43433863553039) (lf 62128917192777) (lf 3227941) (lf 43433863553039)) (node (lf 319523) (lf 53332555817037) (lf 3539307) (lf 319523)) (node (lf 62125695688721) (lf 66527500754985) (lf 10469457948) (lf 62125695688721)) (node (lf 1548449) (lf 66528306159701) (lf 16913186940) (lf 1548449))) (node (node (lf 14161191059) (lf 133605092925651) (lf 3359035) (lf 14161191059)) (node (lf 3154452519) (lf 139103053717661) (lf 3424633) (lf 3154452519)) (node (lf 7852204085) (lf 59930565173323) (lf 14630469667) (lf 7852204085)) (node (lf 127007486189767) (lf 1693423836756607080) (lf 128658296356966) (lf 127007486189767)))) (node (node (node (lf 92919001391241) (lf 50033081278475) (lf 139104597278908) (lf 92919001391241)) (node (lf 120407060603019) (lf 14430126278) (lf 3457359) (lf 120407060603019)) (node (lf 32438747488267) (lf 106994141352965631956762658) (lf 113259361976336) (lf 32438747488267)) (node (lf 12416524441) (lf 138554573168812) (lf 827450) (lf 12416524441))) (node (node (lf 13624369291) (lf 12322848423588720590862) (lf 3449251) (lf 13624369291)) (node (lf 1288081172622163982) (lf 1794139) (lf 3359079) (lf 1288081172622163982)) (node (lf 15906218125) (lf 128108608643271) (lf 13825671246) (lf 15906218125)) (node (lf 68723570860077) (lf 1666395641519816786) (lf 131955220676686) (lf 68723570860077))) (node (node (lf 5301985295) (lf 132506252353743) (lf 3359023) (lf 5301985295)) (node (lf 1368227) (lf 68725987057749) (lf 3342701) (lf 1368227)) (node (lf 11879653521) (lf 136905372803303) (lf 123155772080156) (lf 11879653521)) (node (lf 103366442483872) (lf 68727597867061) (lf 131956025983066) (lf 103366442483872))) (node (node (lf 86321931657363) (lf 133605092909203) (lf 3506491) (lf 86321931657363)) (node (lf 127004935774343) (lf 6510338127) (lf 3375485) (lf 127004935774343)) (node (lf 12148170901) (lf 130307900334283) (lf 15436374118) (lf 12148170901)) (node (lf 963883583378350214) (lf 136905641238713) (lf 131957099724906) (lf 963883583378350214))))) (node (node (node (node (lf 1138823) (lf 14027399367) (lf 68726792364093) (lf 138555109113976)) (node (lf 828750302635262088) (lf 6241820755) (lf 3547567) (lf 828750302635262088)) (node (lf 7046832169) (lf 1843297) (lf 3408255) (lf 7046832169)) (node (lf 9002857885867424759956) (lf 129207784521898) (lf 16644333688) (lf 9002857885867424759956))) (node (node (lf 5033287691) (lf 129206509461643) (lf 8658067553) (lf 5033287691)) (node (lf 1286173) (lf 16711950551) (lf 3391835) (lf 1286173)) (node (lf 7315234859) (lf 133056612294818) (lf 126453501706256) (lf 7315234859)) (node (lf 33539064487963) (lf 13577380161132188794928) (lf 16912449594) (lf 33539064487963))) (node (node (lf 95118293082253) (lf 113813011087502) (lf 3391755) (lf 95118293082253)) (node (lf 10805813401) (lf 120960977617098) (lf 3539303) (lf 10805813401)) (node (lf 1360113478899417102) (lf 127558852591782) (lf 15436284006) (lf 1360113478899417102)) (node (lf 12684992669) (lf 134706483716275) (lf 15034138720) (lf 12684992669))) (node (node (lf 1187857) (lf 132505178546321) (lf 3522863) (lf 1187857)) (node (lf 10773348927599370633250) (lf 123709890977949) (lf 3391859) (lf 10773348927599370633250)) (node (lf 3959857203) (lf 136905372803273) (lf 138548935098396) (lf 3959857203)) (node (lf 11953940565911115726914) (lf 139104933028053) (lf 128657893703776) (lf 11953940565911115726914)))) (node (node (node (lf 1335435) (lf 1712329) (lf 14020102025498287898684) (lf 1335435)) (node (lf 32437539397643) (lf 16443416787) (lf 3162439) (lf 32437539397643)) (node (lf 15637749927) (lf 106390194929471084095471648) (lf 3539327) (lf 15637749927)) (node (lf 170428060811302) (lf 110016824868412175078228012) (lf 1753134) (lf 170428060811302))) (node (node (lf 10403029131) (lf 128657491845258) (lf 3162371) (lf 10403029131)) (node (lf 8117414155484147122316) (lf 16711868569) (lf 3318163) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 958565) (lf 138548129792016) (lf 11879686315)) (node (lf 1414163272303001626) (lf 132506789224625) (lf 16912449603) (lf 1414163272303001626))) (node (node (lf 25839664226315) (lf 62128917192783) (lf 3490079) (lf 25839664226315)) (node (lf 123705863905425) (lf 120410617757850) (lf 3441003) (lf 123705863905425)) (node (lf 26941189365777) (lf 62129454243913) (lf 16644243576) (lf 26941189365777)) (node (lf 139100905906333) (lf 133605831098546) (lf 16107880560) (lf 139100905906333))) (node (node (lf 7674638256168252833928) (lf 63228026200147) (lf 3424567) (lf 7674638256168252833928)) (node (lf 1482925) (lf 139103322218709) (lf 3252619) (lf 1482925)) (node (lf 133052988022946) (lf 1117020816129196200) (lf 13825064995) (lf 133052988022946)) (node (lf 1468216364308684866) (lf 1117027414004367540) (lf 15435874405) (lf 1468216364308684866)))) (node (node (node (lf 11208351879) (lf 1663051) (lf 139104127525053) (lf 11208351879)) (node (lf 6107389979) (lf 1745045) (lf 3342667) (lf 6107389979)) (node (lf 15637749897) (lf 1859683) (lf 10939924496) (lf 15637749897)) (node (lf 1405189058262892584) (lf 139104396091565) (lf 1753146) (lf 1405189058262892584))) (node (node (lf 11476787339) (lf 1695823) (lf 3293443) (lf 11476787339)) (node (lf 270351) (lf 15101141145) (lf 3162467) (lf 270351)) (node (lf 15906250925) (lf 1612345848116297766) (lf 1245230) (lf 15906250925)) (node (lf 33539064504349) (lf 132506722107568) (lf 13825253454) (lf 33539064504349))) (node (node (lf 3154239499) (lf 123709085573321) (lf 3309861) (lf 3154239499)) (node (lf 352291) (lf 68725987057755) (lf 3178861) (lf 352291)) (node (lf 11216124826914660876304) (lf 57731273269289) (lf 113260167282716) (lf 11216124826914660876304)) (node (lf 1515697) (lf 66528306159669) (lf 123159932829786) (lf 1515697))) (node (node (lf 12013756563) (lf 133605361361107) (lf 3391803) (lf 12013756563)) (node (lf 6912548903) (lf 1135030266232520916) (lf 3449251) (lf 6912548903)) (node (lf 7852236853) (lf 1630362445917470762) (lf 14631067738) (lf 7852236853)) (node (lf 127008023109831) (lf 13872528070710125199416) (lf 131956831289446) (lf 127008023109831)))) (node (node (node (lf 110512261177481) (lf 99740291179273090748661770) (lf 139104060407996) (lf 110512261177481)) (node (lf 85772310036618) (lf 15101255893) (lf 3490127) (lf 85772310036618)) (node (lf 58827831894059) (lf 106994141370980030466244642) (lf 14362476560) (lf 58827831894059)) (node (lf 16711622825) (lf 1974385) (lf 15435874362) (lf 16711622825))) (node (node (lf 13624500363) (lf 12322848423038629232654) (lf 3482023) (lf 13624500363)) (node (lf 1318945) (lf 12765570287955625000986) (lf 3408231) (lf 1318945)) (node (lf 26941189349415) (lf 128108608413863) (lf 1753240) (lf 26941189349415)) (node (lf 68723570860061) (lf 1666395641519816754) (lf 133054732320846) (lf 68723570860061))) (node (node (lf 113809185431691) (lf 123709085573265) (lf 3408175) (lf 113809185431691)) (node (lf 1400995) (lf 68725987057741) (lf 3375473) (lf 1400995)) (node (lf 16174686377) (lf 132506789404873) (lf 126454307012636) (lf 16174686377)) (node (lf 581699) (lf 112434676557187076642734132) (lf 136354072559706) (lf 581699))) (node (node (lf 99516339658901) (lf 133605361344659) (lf 3522875) (lf 99516339658901)) (node (lf 92370185240710) (lf 794719) (lf 3391869) (lf 92370185240710)) (node (lf 16443154611) (lf 130307900137643) (lf 15704342563) (lf 16443154611)) (node (lf 1035941177416278150) (lf 16712016057) (lf 136355146301546) (lf 1035941177416278150))))) (node (node (node (node (lf 1204359) (lf 1646791) (lf 14020102025498824900700) (lf 1204359)) (node (lf 1269787) (lf 7852433491) (lf 3178821) (lf 1269787)) (node (lf 7046897705) (lf 53332555735073) (lf 3441023) (lf 7046897705)) (node (lf 3825623079) (lf 1941613) (lf 16912449571) (lf 3825623079))) (node (node (lf 5033385995) (lf 129207314768011) (lf 8658034801) (lf 5033385995)) (node (lf 8117288054694580748428) (lf 15101255833) (lf 3473755) (lf 8117288054694580748428)) (node (lf 4094042157) (lf 827491) (lf 128652524994576) (lf 4094042157)) (node (lf 33539064422427) (lf 13577380161131920359472) (lf 1753155) (lf 33539064422427))) (node (node (lf 94567664820362) (lf 1712209) (lf 3359007) (lf 94567664820362)) (node (lf 10805813393) (lf 990912328639266970) (lf 3178857) (lf 10805813393)) (node (lf 1360113478899384334) (lf 127008761233574) (lf 15704719466) (lf 1360113478899384334)) (node (lf 16980091053) (lf 134156727894226) (lf 1753189) (lf 16980091053))) (node (node (lf 7674566190327676371080) (lf 132506252353681) (lf 3178801) (lf 7674566190327676371080)) (node (lf 1384611) (lf 139103053766869) (lf 3424627) (lf 1384611)) (node (lf 63225878454323) (lf 136905372803241) (lf 1335342) (lf 63225878454323)) (node (lf 1745097) (lf 139104933028021) (lf 131956428636256) (lf 1745097)))) (node (node (node (lf 1335443) (lf 15638077641) (lf 139104664527069) (lf 1335443)) (node (lf 50031738724379) (lf 14295916693) (lf 3211591) (lf 50031738724379)) (node (lf 15637815465) (lf 12987084341976450596896) (lf 10201726992) (lf 15637815465)) (node (lf 1515577) (lf 110016824881924623227781164) (lf 16643981358) (lf 1515577))) (node (node (lf 11476770955) (lf 6241755211) (lf 3187075) (lf 11476770955)) (node (lf 8117414157133615890572) (lf 16711950549) (lf 3375457) (lf 8117414157133615890572)) (node (lf 12684992683) (lf 1892455) (lf 10470227996) (lf 12684992683)) (node (lf 1414163272302936090) (lf 132506990739664) (lf 14362984526) (lf 1414163272302936090))) (node (node (lf 3154255887) (lf 53331750412305) (lf 3522847) (lf 3154255887)) (node (lf 15100813465) (lf 1810525) (lf 3457387) (lf 15100813465)) (node (lf 62125695688749) (lf 62129454243881) (lf 16912679036) (lf 62125695688749)) (node (lf 1135011022027194524) (lf 2007157) (lf 16242098290) (lf 1135011022027194524))) (node (node (lf 10403094675) (lf 1522266157712302146) (lf 3522871) (lf 10403094675)) (node (lf 98967590600866) (lf 123709890928797) (lf 3375481) (lf 98967590600866)) (node (lf 133052920774802) (lf 1117024664621220008) (lf 1753123) (lf 133052920774802)) (node (lf 1468229558448218178) (lf 1135043461982617780) (lf 15704342629) (lf 1468229558448218178)))) (node (node (node (lf 13355835527) (lf 50033081294923) (lf 139104597410012) (lf 13355835527)) (node (lf 50031738707979) (lf 16443482325) (lf 3359055) (lf 50031738707979)) (node (lf 1400875) (lf 63229100089443) (lf 9664151568) (lf 1400875)) (node (lf 12416622745) (lf 131957302050988) (lf 14630469690) (lf 12416622745))) (node (node (lf 13624270987) (lf 44535523139599) (lf 3326211) (lf 13624270987)) (node (lf 221199) (lf 1117010369560772760) (lf 3309923) (lf 221199)) (node (lf 12684992653) (lf 1612345848116068390) (lf 1245242) (lf 12684992653)) (node (lf 68723570860085) (lf 1085497268139327664) (lf 126457662455886) (lf 68723570860085))) (node (node (lf 5301723147) (lf 132505178595529) (lf 3326245) (lf 5301723147)) (node (lf 417827) (lf 53332555816989) (lf 3244397) (lf 417827)) (node (lf 11879686289) (lf 108807456308923179341512744) (lf 14362574876) (lf 11879686289)) (node (lf 1450145) (lf 68727329415221) (lf 14630559834) (lf 1450145))) (node (node (lf 14161240211) (lf 133605361377491) (lf 3440955) (lf 14161240211)) (node (lf 6912598055) (lf 1008927827197329564) (lf 3187075) (lf 6912598055)) (node (lf 12416622771) (lf 1630362445917274154) (lf 15033172003) (lf 12416622771)) (node (lf 118211393151111) (lf 1693423836756607032) (lf 136354877866086) (lf 118211393151111)))) (node (node (node (lf 900812294652502150) (lf 99740291233316286277107722) (lf 25636634718) (lf 900812294652502150)) (node (lf 119857237680274) (lf 16711868629) (lf 3539279) (lf 119857237680274)) (node (lf 94569476931722) (lf 133606435250403) (lf 119856431841296) (lf 94569476931722)) (node (lf 16711622809) (lf 62129722695729) (lf 15704342586) (lf 16711622809))) (node (node (lf 7453250302387237781643) (lf 114363102478534) (lf 3514795) (lf 7453250302387237781643)) (node (lf 2214830097) (lf 12765570287955624935450) (lf 3424615) (lf 2214830097)) (node (lf 26941189349391) (lf 127558852821190) (lf 14630977626) (lf 26941189349391)) (node (lf 11658900734476825231388) (lf 1666395641519685682) (lf 136353267253326) (lf 11658900734476825231388))) (node (node (lf 113809185431687) (lf 132505178595473) (lf 3440943) (lf 113809185431687)) (node (lf 1466531) (lf 68725987057693) (lf 3457393) (lf 1466531)) (node (lf 132503030800529) (lf 132506789404841) (lf 128653330300956) (lf 132503030800529)) (node (lf 614467) (lf 139104933028083) (lf 138553095848026) (lf 614467))) (node (node (lf 117108525703317) (lf 981902380739747986) (lf 3178813) (lf 117108525703317)) (node (lf 1384489) (lf 6376087631) (lf 3416479) (lf 1384489)) (node (lf 12685090997) (lf 129758144512202) (lf 15704809578) (lf 12685090997)) (node (lf 1035945575462789254) (lf 136905574121656) (lf 138554169589866) (lf 1035945575462789254))))) (node (node (node (node (lf 1335431) (lf 15638012103) (lf 14020102025498824900668) (lf 1335431)) (node (lf 3959660571) (lf 1745107) (lf 3195205) (lf 3959660571)) (node (lf 11879653543) (lf 12987084341976450695248) (lf 3473791) (lf 11879653543)) (node (lf 466995) (lf 68727060930667) (lf 16912769148) (lf 466995))) (node (node (lf 80396297311661228071944203) (lf 119860593516682) (lf 8658034785) (lf 80396297311661228071944203)) (node (lf 8117414157133615939732) (lf 16711868617) (lf 3490139) (lf 8117414157133615939732)) (node (lf 7315267629) (lf 860261) (lf 131951059927056) (lf 7315267629)) (node (lf 32439015923739) (lf 132507057856721) (lf 15435874371) (lf 32439015923739))) (node (node (lf 94568470126730) (lf 53331750412365) (lf 3408159) (lf 94568470126730)) (node (lf 15100813469) (lf 120960977617050) (lf 3342697) (lf 15100813469)) (node (lf 1360112928808026126) (lf 1908841) (lf 16107372656) (lf 1360112928808026126)) (node (lf 16980091037) (lf 134156727894194) (lf 15436791910) (lf 16980091037))) (node (node (lf 7674638247921714299016) (lf 1008921229322158224) (lf 3244337) (lf 7674638247921714299016)) (node (lf 1417385) (lf 121510733455517) (lf 3539315) (lf 1417385)) (node (lf 7718002739) (lf 132506789159081) (lf 475171) (lf 7718002739)) (node (lf 1736904) (lf 139104664330421) (lf 136354475212896) (lf 1736904)))) (node (node (node (lf 89070240874630) (lf 1908937) (lf 139104664527037) (lf 89070240874630)) (node (lf 3959644171) (lf 1810645) (lf 3342663) (lf 3959644171)) (node (lf 12416524425) (lf 123709890896033) (lf 85771570872336) (lf 12416524425)) (node (lf 8120639541) (lf 139104396091627) (lf 548922) (lf 8120639541))) (node (node (lf 13624254603) (lf 7315497035) (lf 3195139) (lf 13624254603)) (node (lf 270363) (lf 15101239449) (lf 3490145) (lf 270363)) (node (lf 15906218155) (lf 57731273482279) (lf 1245219) (lf 15906218155)) (node (lf 1414162721943142426) (lf 132506990739632) (lf 119860592590926) (lf 1414162721943142426))) (node (node (lf 5301739535) (lf 62128917192781) (lf 3178789) (lf 5301739535)) (node (lf 15100813457) (lf 53332555817045) (lf 3506539) (lf 15100813457)) (node (lf 62125695688745) (lf 66527500755017) (lf 10940022812) (lf 62125695688745)) (node (lf 1548473) (lf 68727597867123) (lf 16644751480) (lf 1548473))) (node (node (lf 12013707411) (lf 120410953392339) (lf 3178809) (lf 12013707411)) (node (lf 1368103) (lf 139103322218653) (lf 3408249) (lf 1368103)) (node (lf 4094107701) (lf 1925227) (lf 1753251) (lf 4094107701)) (node (lf 118211393167559) (lf 2039929) (lf 16912449637) (lf 118211393167559)))) (node (node (node (lf 13356032135) (lf 58829979639883) (lf 139104597409980) (lf 13356032135)) (node (lf 120407060603027) (lf 14430134471) (lf 3408207) (lf 120407060603027)) (node (lf 32438747504683) (lf 106993846205060452603936802) (lf 9664225296) (lf 32438747504683)) (node (lf 16711622837) (lf 138554371817644) (lf 15033172026) (lf 16711622837))) (node (node (lf 11476885643) (lf 12322848423588720623630) (lf 3350935) (lf 11476885643)) (node (lf 778255) (lf 1117015867118911640) (lf 3342691) (lf 778255)) (node (lf 15906349229) (lf 1612345298024710182) (lf 1245251) (lf 15906349229)) (node (lf 33539064438813) (lf 1990771) (lf 128656685744206) (lf 33539064438813))) (node (node (lf 43433863536651) (lf 114912858284177) (lf 3211559) (lf 43433863536651)) (node (lf 811043) (lf 68725718605853) (lf 3309933) (lf 811043)) (node (lf 16174686381) (lf 108807751488355205353373736) (lf 119857237147676) (lf 16174686381)) (node (lf 12685090993) (lf 68727597867093) (lf 126458467762266) (lf 12685090993))) (node (node (lf 14161436819) (lf 120410953375891) (lf 3473723) (lf 14161436819)) (node (lf 10847144907794660253730) (lf 6510338139) (lf 3219847) (lf 10847144907794660253730)) (node (lf 12685058227) (lf 1630361895557480490) (lf 15033720928) (lf 12685058227)) (node (lf 127007486173319) (lf 1693423836756508728) (lf 138553901154406) (lf 127007486173319)))) (node (node (node (lf 1138699) (lf 129207314800843) (lf 8658067577) (lf 1138699)) (node (lf 119857237680266) (lf 14430150809) (lf 3162451) (lf 119857237680266)) (node (lf 1053936882281627786) (lf 128658297348258) (lf 123154966773776) (lf 1053936882281627786)) (node (lf 1116994424494424216) (lf 13577380161132188991568) (lf 16107044922) (lf 1116994424494424216))) (node (node (lf 15944059559947) (lf 114363102478478) (lf 3547567) (lf 15944059559947)) (node (lf 6509830173) (lf 12765570287405265141786) (lf 3457383) (lf 6509830173)) (node (lf 25841409253391) (lf 127558852821158) (lf 15033630816) (lf 25841409253391)) (node (lf 12685058205) (lf 1666395090623021106) (lf 138552290541646) (lf 12685058205))) (node (node (lf 79174434898054) (lf 132506252353737) (lf 3457327) (lf 79174434898054)) (node (lf 1859747) (lf 123709890978005) (lf 3482023) (lf 1859747)) (node (lf 16174686353) (lf 136904835915977) (lf 131951865233436) (lf 16174686353)) (node (lf 680003) (lf 139104664576213) (lf 15033213024) (lf 680003))) (node (node (lf 954862087250813074) (lf 1089988771796639890) (lf 3309885) (lf 954862087250813074)) (node (lf 3825541159) (lf 778331) (lf 3359103) (lf 3825541159)) (node (lf 16443187381) (lf 129758144512170) (lf 16107462768) (lf 16443187381)) (node (lf 5436416071) (lf 2072701) (lf 136355548954736) (lf 5436416071))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79a1c5c3290715 0x80c11f46058416 0x1340a146078486 0x12e628084b88c13) (w 0x1172222c5010889 0x183625e860b89e6 0x165a278c4f309e1 0x82c15b460f8126)) (q (w 0x184e18e833c8c23 0x1162154c2a903cd 0xd241f844598a02 0x175c049859a8c2b) (w 0x110427f841c8c2f 0x13fe28084fe8c33 0xc3430dc41d095a 0x11c628084708c3b))) (q (q (w 0xcdc25fc43b097d 0x13fe27f84ec8c3f 0x87c1614621883a 0x189630282408c47) (w 0x113212bc25703cd 0x502226c0b9087e 0x116426d462781ea 0x1426284841c88b3)) (q (w 0x18a622f84df0891 0x50a315c0930171 0x5fc1f6462d8236 0xf640da84068c5f) (w 0x80c0f34631883e 0x18a631480b88c67 0xeb231ac17502d1 0x71c0544637871e)))) (q (q (q (w 0xc4414386048c73 0x15bc007463b858e 0x110622084f88c7b 0x126231fc4b1095d) (w 0x12c424d449989be 0x11aa320c4610937 0x10f423c44398872 0x191627e84728c87)) (q (w 0x190c2534647888e 0x15ce2b9800e8c87 0x3a2bbc577001d 0x10dc24445698ad2) (w 0x79a324c45503c6 0x7cc11e425384a6 0x1416282841c8c97 0x193615982af03cd))) (q (q (w 0xaa2327c2eb03cd 0x10ec22f42a9853e 0x27c004809c8877 0x27e18085ac813b) (w 0x141a328c1610355 0x117e20e845f09be 0x10fc2314653828a 0x195627e84fa88c7)) (q (w 0xc2a225c43d0895 0x3b221ec43d095e 0x12140f144af8ade 0x161e2c380ec8adf) (w 0x10de071843708a9 0xdfa22ac3dd078d 0x140424a4657863a 0x97c3274495895a))))) (q (q (q (q (w 0x196627e84a28a03 0x171a32dc1ef0481 0x179a32ec5cb06b2 0x179a32fc423083e) (w 0x11aa330c4250852 0xd402f446b8c16 0x1702305c241047a 0x1594007466385fe)) (q (w 0x199617d85c28acb 0x199e2f084270be9 0x156a319c6330765 0x17fa334c59b010e) (w 0x198633085e5084e 0x19ae105820f0765 0x19b60dd811b0359 0x19be07380eb033d))) (q (q (w 0x11d4338c4f309c9 0x19d607a85d68ce7 0x13ba220c44109c1 0x10161f984050caa) (w 0x11ae0a3846b0315 0x113c270c4f50855 0xfca277c0e30002 0x13f42714677868e)) (q (w 0x19ee08d81468cf3 0x10ae216842b0001 0x12ea216c20303f9 0xf3420344bb8c8a) (w 0x19fe1e783bc8cfb 0x10b6121842d047d 0x11cc340c4fd08b5 0x168408d858c88e7)))) (q (q (q (w 0x1a0e12a81e68b1b 0x51a342c167035d 0x10fc23d468781ea 0xc8606f8320887f) (w 0x90a23dc47109f1 0xd41c14689843e 0xe3c1bf40338066 0x1a361c784148d17)) (q (w 0xefa17dc2fb0a7d 0xb940f3468f82ce 0x127c27a844e8d23 0x1a04271449f81c6) (w 0x133626f84cc89c7 0x60420a469388ee 0x59c0d546958836 0x1a6608d83748d2f))) (q (q (w 0x11a434dc4fd0991 0x6b4349837288d3 0x1a7e1c2841a8d3b 0x139627284f30995) (w 0xeb2350c43f0351 0x11640a146a386b6 0x1a96077834088b3 0x106a264c6810991)) (q (w 0xf3c2df4681852a 0x1aa616f82528d4f 0x102a355c21f0595 0x9d416546ad870e) (w 0x1ac61c383a28d5f 0x90a25ec4f30979 0xa3c0f344f383e6 0x8f235ac20b0d67)))))) (q (q (q (q (q (w 0x4341b546b783de 0x79a35cc3ad0762 0xa840f346bb8522 0x7d414c46bd8536) (w 0x1b0612c83b08d7f 0x79a158c2b103cd 0xa240f346c3840a 0x1b1e16f81e68d8b)) (q (w 0x3a364c2590479 0x138424245318a62 0x13ba242c1e30002 0x39400744e182c6) (w 0x1b2e12f81e681cb 0xc42324c64901c5 0xa4420a46cd8416 0x6e00d81e68d9f))) (q (q (w 0x8f2368c2950789 0xb8420c46d3843e 0x1b5e10282988dab 0xfd236cc4fd088d) (w 0xc2227fc41d09fe 0x196428146db8c36 0x85410c84848dbb 0x8341018342842b)) (q (w 0x1b7e32381ac890b 0x8a2370c1370829 0x1b8e16382c30072 0x72372c15b075d) (w 0xeca008c0110412 0x1b64251401d86b2 0xac615682b08413 0x128e10b80890579)))) (q (q (q (w 0xecc1d68133072d 0x19ae33581e68db3 0x1b9e28680bd0a59 0xaf2374c1f30531) (w 0x4c30546eb85a6 0x92418646ed8482 0x1bc6281841c8ddf 0x140a379c2d30db5)) (q (w 0x13ee20e84fb09fa 0x1072244c48903c5 0x137e26f85038a0e 0x6bc283c43f0a15) (w 0x120c23646f5883a 0x8fc00a823c88db 0x186e30d83068907 0x120e11e848303f9))) (q (q (w 0xcc226ec4df09b9 0x92c30d43318692 0xd14009824089bf 0x24c0d7461b83ee) (w 0x1be61ee84148def 0x1bee08a82130701 0xfb237ec0930579 0x1bfe1e283cb02f6)) (q (w 0x1072253c4b1094d 0xaa429944b18a0e 0x12c40d545078b16 0xb9617284148963) (w 0xf7c380c2eb0829 0x107436e82ba8e07 0x1c1614783108dbb 0xc7a027c04f0171))))) (q (q (q (q (w 0x36407d431f81be 0xc8e06f832281f7 0x47a08ec0db0239 0x3740b6411f81b6) (w 0x5ae06e816a82db 0x18d20b4c0dd02d1 0x109430a463581ba 0xd5619383548c2b)) (q (w 0x8720f6c1db03d9 0x77410d421d83ba 0xd5e19383568437 0xe321edc32b07b5) (w 0x77c13643298652 0x3de06880f684db 0xc620f5c1db03d5 0x35c18b431981ae))) (q (q (w 0xc6e06b831a862f 0x8521c6c2f70dd5 0xbdc379421583ba 0x10ce21980008dd7) (w 0x221ac4350001 0x10c4000442f885e 0x9e22180268003 0x38a218c44f01c5)) (q (w 0x114c071444388a2 0x78e24381e281c7 0x9a20ec50b0839 0x13d4259402789fa) (w 0x114627a848a889f 0x78a217c4f7085d 0x13ac00041e389ee 0x110e27584428003)))) (q (q (q (w 0x10d2219c4ab0865 0x36400744358902 0x37e06f800e81b3 0x3a06dc0db001d) (w 0x15e400740dd81ba 0x12062c0800e88a7 0x3a243c57f001d 0x160c007448b8a9e)) (q (w 0x12ce2be800e8957 0x3b2007c513001d 0x2c0764007800e 0x3600680ec8017) (w 0xc5a076c1e10631 0x78418d431783c2 0x3b619280ec8633 0xc6218bc325062d))) (q (q (w 0x108c3754319864a 0x13ae0f4823c8637 0x125a27ac0eb02d1 0xdac1d944978cb2) (w 0x1ae41cb813301ce 0x13f60e8841889ef 0x376005800701b9 0x142e13e8077078d)) (q (w 0x144e1a783510c91 0x1b422a7c4dd0745 0xa2c1e545798512 0xd4115457d878e) (w 0x1606120823d0aff 0x26a2c1c4cd0a05 0x5dc0b4409b818e 0x106409b83948c93))))))) (q (q (q (q (q (q (w 0x128a375c7010da3 0x1bb41a146f385ae 0x1c0621a84b68ddb 0x1c2b2470781da) (w 0xf222b2c00b001a 0xe1c2a7470984d2 0x65c0cd85648a9f 0x1c3612283108e17)) (q (w 0x1b461f186d10829 0x1fa387c1810835 0x1b605680a900da 0xeb203fc0150531) (w 0x12340f64711868e 0x1c560e3841a8e27 0x79a1aac10506a9 0xa3c367471785e2))) (q (q (w 0x1c6618b83ba8d9f 0x8361d8820d075d 0xeca095c12b0239 0xc741be471b82be) (w 0xf7c13883c48e3b 0x1c7e1f083c684e3 0x1c8604c82250591 0xd561f8835507e9)) (q (w 0x7621f8c1e90531 0x41c07d43f582be 0x1c960bd81688e47 0xcfa393c3cd078d) (w 0x18da394c345040e 0x9fa395c20b041e 0xc42396c2c900ea 0xe741f9472f8d96)))) (q (q (q (w 0x1cce10783ac8e63 0x3b2309c2050c25 0xa6c3974735889e 0x1cde1ad86d88537) (w 0x1ce616382690779 0x2403a82290591 0x79a13fc6e304fe 0x10f4284473b85ce)) (q (w 0xcf400b80fa887b 0xa740f34017867e 0x1cb4161429d854e 0x1cf604b82c68e5b) (w 0xcd239fc24b0c39 0x1b2c31b4741868e 0x85613582148e87 0xf12135c393082d))) (q (q (w 0x84c275450b8a16 0x188c143872c89d7 0x1d161e683fc8e5b 0x120a3a3c1f30679) (w 0x188a3a4c23d040a 0x4bc08e474b850e 0x1d3e1c884168e9b 0xb22368c6d103cd)) (q (w 0xa3c3a547518e76 0x1d4e00980fa8e97 0x12323aac3cf0811 0x3cc19941e383c6) (w 0x97438d40f386a2 0x1d6612a86b68eaf 0xe3c39586cf03cd 0x192c2bf82408eb7))))) (q (q (q (q (w 0xd74372457f83e6 0x1d7e1c7820c8ebb 0x1cf23b0c359002d 0xa1c140473d84f6) (w 0x189414386e88ec7 0xa0435f476583e6 0x1d9e03a86e88503 0x6b23b4c1ef03cd)) (q (w 0x1cac2c046438c86 0x18841fb476b840a 0x1db610781e68c43 0xf8420c476f851e) (w 0x1dce1f084168ee3 0x6b23bac49b099d 0xe4c3854777887e 0x79c14386e28e17))) (q (q (w 0x4ce09984168ef3 0xe0a3bdc08d0575 0xa1c312477d863a 0x10d23bfc6bf03ea) (w 0xbb40f34781811e 0x1e0e175841a85db 0xf12391c0130e45 0xc743c2c291050e)) (q (w 0x1e260bb84188f0f 0x112366c6cd0569 0x4d605280a7026a 0x2e23c5c08d0cd9) (w 0x79a3c6c08905fe 0x174120478f83e2 0x1a44163405d83ea 0x79c14782c683eb)))) (q (q (q (w 0x1e4e0b383ba8f23 0xbea3cac2210591 0x116217dc6650552 0xb2222cc6b10236) (w 0xf12332c2cb0d8a 0x7ea358c3cb0e4a 0xf2a0fdc299040a 0x5ec1e546c584ea)) (q (w 0x13ba392c275078a 0x5a41e547978242 0x3ea392c2750e4a 0x42e19e83450216) (w 0x1afa3ccc11b0bc5 0x1e642cb479b850e 0x1e7618983768f33 0x50c239c4730351))) (q (q (w 0xe0c3a6837c8f3f 0x1e8626483748e9b 0x1b5c3c847a38286 0x1e960f983448f23) (w 0x19923d3c1e9066d 0x1996121823f0406 0x14523d4c1f30215 0x78c0f547ab82a2)) (q (w 0x19e41de41e383b6 0x1ebe23181408f5b 0x18923d8c1670315 0x13ba14bc287052e) (w 0xd0a3d9c1e1064a 0x3d418b434383e6 0x11ce23981468f6b 0x4e00980150689)))))) (q (q (q (q (q (w 0x178200ac3470741 0x81c12047b781ea 0xcfa12ac2550db2 0x6d40d447b986b2) (w 0x8140fe47bb82c6 0x18d43b683fc83fb 0x1ef61e383c500ee 0x1ef23dfc78507ba)) (q (w 0x13428c47bd8f0a 0x21c2a947c180b2 0x21c2af47c38b22 0x92c11b47c58b3e) (w 0x1a86350841c8f8f 0x1f2600580070901 0x3400580070ad1 0xf1c2be862e8f97))) (q (q (w 0x1f361cb83ae8c5f 0xd120fcc72903f1 0x1a041f547cf83d2 0x83c1b543e987d2) (w 0x1a0636583b286d7 0x3b23e8c38f075d 0x1f5621b87d3896e 0xb2a0fdc27903f5)) (q (w 0x1a9c2dd47d78452 0x1a9e1ee84168b77 0x105a384c3cd0e11 0x9840f347d9872a) (w 0x193c34882f484c3 0xf1a3edc2950e2e 0x1cda3eec17f02ea 0x7623efc1e50d96)))) (q (q (q (w 0x1a32083c109020e 0x106a084c38f0e1e 0xeba387c4170fb6 0x55c1d8435986b2) (w 0x1f8633883be8fb7 0xff23f1c2450879 0x85c15e47e58336 0x1fa613181e68fcf)) (q (w 0x184a3f5c11b06e5 0xdb400b4613841e 0xec08e47ed81ce 0x1fc603b81688fdf) (w 0x180a3f9c31d0f7d 0x197e32f85e9084e 0x187e18a861f0a05 0x112220c441080d))) (q (q (w 0x11605380ad0056 0x1fd612c82650f81 0x1fde1fe82910cd5 0x79a3fcc2e30c75) (w 0x10623fdc41907ce 0x1aee10586b50d76 0x1bf2172c3df05c9 0x3406e46fd85fe)) (q (w 0x1d5620f875481bb 0x128a356c4210d59 0xc0402744a385fa 0xc0617e86f2809f) (w 0x1daa315c2ff0c55 0x35c3d946f38416 0x137e21484de8ed7 0x1f1a289c3270a25))))) (q (q (q (q (w 0xbe426f47b385f2 0x1166210845889bf 0xfb62be83ed078d 0x19923e3c3150665) (w 0x4bc08f47fd843e 0xdb208fc37b0076 0xc42097c33f0e52 0x1fbc1be436d8d66)) (q (w 0xec095437b86fe 0xdca01dc6570e3a 0xdfa095c4310e6a 0x34255437d8732) (w 0xd12255c0070016 0x88c21641f983f2 0xf3c2e842238006 0xfa413547358b9a))) (q (q (w 0x3406f426b8726 0x3623f7c0070016 0x81435947ff801a 0x1d52401c2991003) (w 0x102227dc41f09f6 0x1b02384c2bb0e12 0x11041dd480582b6 0x1f940cb87ee8883)) (q (w 0xe0c2a247e587fa 0x2c0068530900f 0x1b8420c4809800e 0x2c00384b28dc3) (w 0x3d42da44b3801a 0x203614281e29017 0x203e1fe840f075d 0xd94408c6bb0765)))) (q (q (q (w 0xf8c0f3481382b6 0x20543598418902b 0xff21b1c81106c6 0x155a40ac4170752) (w 0x2e43158817810e 0x46c3d0862c9033 0x205640a83628f43 0xc543f584e50775)) (q (w 0x138c0a044e582ce 0x114c18a80f50776 0x1fbc0a481670ec2 0x15a40ab85650236) (w 0x1f2406d868b0966 0x1fbc006800b000e 0x20541e683dd07ca 0xd8e1b181571026))) (q (q (w 0xccc1dd83470e89 0xc5407a84bf0ce2 0x6a4229847708ea 0x15940b3811b0ec2) (w 0x1f2c0d8868b0966 0x37422a87c901b6 0x3400580070fde 0x36e1b181c1038a)) (q (w 0x6ac08d80870ab9 0x206422386450352 0x15961ee83fc89c7 0x203a2b4c093102d) (w 0xd8c06d815b06ca 0x75c1fd83ae81b7 0xfe420b41d781b6 0xd8c0e983ae86c7)))))))) (q (q (q (q (q (q (q (w 0x62a0ebc0db03ae 0xd8e07a87eb08d2 0x36a1d7c3fb01b5 0xc541b143f98e16) (w 0x5c22987cb02ce 0x115424083af07f2 0x37400680070966 0xe3c1c987ef0016)) (q (w 0x66c0cb818d070a 0x15da06dc1d701b6 0x75e005800d000e 0x114a007c00b001d) (w 0xd8e005800d000e 0xebe0a18641046d 0xfe61c2821306e9 0x1e421fdc7af0839))) (q (q (w 0x1dbc163445384ea 0x843cb446984ea 0x762240c1450282 0x10e405d818b031a) (w 0x6c40d285050172 0x3fc0b880e28aef 0x1642d846418656 0x1d1607881448e17)) (q (w 0x11b41f9832f0f61 0xcbe30c841d09da 0x51431680f50be1 0x1dbe1c387ea8ec3) (w 0xaf2148c2910569 0x13405c46438c86 0x1b0c36447978126 0x1ebe10f85ac8d93)))) (q (q (q (w 0x144a200c40107e5 0x6041f6451385b6 0xb6c16c84888f93 0xb6e25a80ec85b3) (w 0xf661e783d90fa9 0xe8412781230715 0x63c21b438b874a 0x89431e47d58322)) (q (w 0xd2407a83328c7b 0x173439a8792901f 0x127e24f826c8f27 0x204e02d8221047d) (w 0x90240ac08f0855 0x205e12c83b30672 0x107240dc2650761 0x24c1c647778eee))) (q (q (w 0x2076109821f0b82 0x96424181e50d91 0x27c10f86628907 0xf1c1e684fe8d93) (w 0x198c04984b0903f 0x196438448218b82 0x70c25746558caa 0xb8c063863a8e13)) (q (w 0x18ee04280870aaa 0x1702384c1bf0e11 0x19da31dc0930c76 0x8242514677879a) (w 0x128e10686908413 0x21404982c90b81 0x209608183f29047 0xc423bdc2d50ef5))))) (q (q (q (q (w 0xa141ed46bb8d76 0x19e4042873887b7 0x1ce641086f10962 0x982156c2ad0e5d) (w 0x1062413c311055e 0x714257482987ba 0x20b631f83089057 0x19762e5865d0fed)) (q (w 0x195c3de83850cf9 0xcdc10083568cfb 0x1e143c743578666 0x3ca085c31d0216) (w 0x10cc21884b50632 0xc7433e40f38856 0xc5c1ea83ba8cfb 0x10d421984b701c6))) (q (q (w 0xf560b387b101e2 0xb740d6882d08f1 0x30c2aa8423010e 0xb762e182fb0176) (w 0xc7401d83a9002d 0x1e3e0c884ee8753 0x102c078812709dd 0x1241668143028e)) (q (w 0x23c2e086650592 0x1eec0d680850126 0x1ef62b685c50b4a 0x18c419983d70a25) (w 0xc4c07a84070816 0xe041c185c7070a 0x1ef408a81170efa 0x108c2b685a5103a)))) (q (q (q (w 0xfb40c081d887af 0x171c18e83c70c5e 0xb740b0814901ea 0x17440d48143028e) (w 0x3ce0b180f28303 0x3cc0c5818f0f1d 0x12f420e846d01ea 0xb7608b81190a0a)) (q (w 0xc1416c87810171 0x8dc11d840b03fe 0x1df432b8213070a 0x60408a82dd0b8e) (w 0xf5c2d680590a76 0x162c2b685c50b4a 0x129c24d844b0b9e 0x107421f84630a12))) (q (q (w 0x141425e861909f2 0x17442e1842305f6 0x172a0c0c36f076e 0x9740f483130662) (w 0x88c11f82430e9a 0x51c024804d0a36 0x88e2c585c701ea 0x9f414685790155)) (q (w 0xdc01686b10cca 0x1df43a680090066 0x1e3c0c5402d863a 0x88c07a81190342) (w 0x169440e802d0b8e 0x6c42c5856d0b8a 0x6ec2aa81b50372 0x18d2055c5930ba2)))))) (q (q (q (q (q (w 0xc740fc83ed000a 0x3d40ec85c7032a 0x50c0a3814901de 0x62a111c0c30b16) (w 0x10c4198c19101e2 0x144e0d0842b07af 0x16429d82230232 0x6d42aa80ab0b5a)) (q (w 0x6040d881bb0372 0x162c2b685c50b4a 0x118c28484a70b9e 0x141425e841d08da) (w 0x17442e1842305f6 0x2d40a340ab8b26 0x171c111c0f50303 0x79c34187368d63))) (q (q (w 0xe1c18985cb0afa 0x1ef4109837506ee 0x46c2e881a902c2 0x49c3f5478f8b92) (w 0x10ac25b843101da 0x18b40a380f10f02 0xcb43c785ad00b2 0x16940d6808f0d62)) (q (w 0x1eec1db856d0b8a 0x49e2e885c90236 0x6340c581610c5d 0x13428d80c503b2) (w 0x3d40a081470292 0xec2358c5c7063e 0xe1420180c10fc6 0x1dbc3f585cb02a6)))) (q (q (q (w 0x110c25b846701da 0x51c0a480f1086e 0x118c2b685c50c5a 0x46c3dd86f10d36) (w 0x6e4211841d087e 0x1fac08184008807 0x18bc21583130862 0x7640c6818b02c2)) (q (w 0x6c408d81410292 0x314200c0f10372 0x134215851b0862 0x1ac4196840300a6) (w 0x6c40dd81b90aaa 0x172408d87bb024e 0x17142d283b70156 0x118c2e7858b0ada))) (q (q (w 0x13b420e843f08da 0x1bc434d861909f2 0xbec2e885c30846 0x3c43b540ab8b26) (w 0x6a404781b90302 0x10fc23187bb0dea 0xb3439c4127883a 0x1daa27dc4fb0807)) (q (w 0x1ec2197c32f0322 0x12dc3ea843701e2 0x13ec0da832f062e 0x11b42b685c506de) (w 0x49c08b8119083a 0x46c2e4432f82ce 0x1e4c0b38127065e 0x19c405585cd0e6a))))) (q (q (q (q (w 0x164c2c585cf0a0a 0x17442e1842305f6 0x16b440e86648157 0x1704042804900b2) (w 0x53432e41278126 0x3c40ce842b0862 0x14ec0a480f509f7 0x23c0938143028e)) (q (w 0x17442b685c50b4a 0xc6408183328cbb 0x10d421584b70862 0x3d40a0814700a6) (w 0x164c40e802c8d63 0x1ce60c48146805b 0x171c01685ad00b2 0x6ec0dc85550d62))) (q (q (w 0x197437a81ad0362 0x15b42e285a506de 0x142425383b70b16 0x1eec28284bd08c6) (w 0x1744211841d087e 0x13ec29d465d8b26 0x16431681470292 0x88c2e3878f0b5a)) (q (w 0x17142d281ad011e 0x17443dd84230ada 0x67429d44fb8b92 0x13428d80c503b2) (w 0x1e3e0a081470292 0x10ac04781890de9 0x15543c780f10862 0x13ec0d881bb0372)))) (q (q (q (w 0x13e434d87bb0cba 0x18643788463087e 0x15b42e285a5083a 0x174421185930b16) (w 0x155407e870889f7 0x2ec05f84e103b2 0x17142d281a70172 0x19762e182fb0ada)) (q (w 0x101c199839d06ad 0x10c425a81710632 0x4042158433098a 0x5240ce865d0316) (w 0x17142d281450a76 0x46408d83ef0ada 0x118c284844b022e 0x186427c841d08da))) (q (q (w 0xbec07a8505097a 0x7aa32ec5c30846 0xc64199833706a6 0x6ac25a848d09c2) (w 0x1640938433085e 0x19f42e380f50cba 0xedc2b685c50b4a 0x172408b8119022a)) (q (w 0x10fc28484a70236 0x12f430c84f9083a 0x170c21182fb0a0a 0x10c40a4874486a7) (w 0x2ec0ce842b03b2 0x17142d280b90a76 0x414199448d8ada 0x171c1c184810626))))))) (q (q (q (q (q (q (w 0x16b40c5802d103a 0x123409e8059027e 0x6d40d281a10aaa 0x12f41a981b10376) (w 0x112c253846308da 0x1694284841d0a0a 0x1744211856d0b8a 0x172408b8119022a)) (q (w 0xbec2e184fb0236 0x10c2016c58b0b26 0x6040dc80f1102a 0x118c37a81a90f76) (w 0x10221a9c41d087e 0x205421881710806 0x118c3d881450202 0x45c30c84f908da))) (q (q (w 0x17142b6816706a6 0x107421f86970b4a 0x12dc32087188807 0x3d41ea87810866) (w 0x129c34b81270806 0x107421f846d0a12 0x45c08c85050ce2 0x59c1a9811b0b92)) (q (w 0x16942e2856d0846 0x5541cc8380824f 0x3140c681d902be 0x16b428d87b1103a) (w 0x123402c804d027e 0x6ec0da81a50aaa 0x45c2e481270362 0xd4c08a811b0232)))) (q (q (q (w 0x112c253846308da 0x17340b38509083a 0x170c21180ab005a 0x15b42e285a505f6) (w 0xb62c985d10b16 0x96418e861b0215 0x1ca43f683988157 0x3bc18e80ab0e3a)) (q (w 0x162c34381470b8e 0x27c36484770876 0x173c20f86450de2 0x146a055c02d0ba2) (w 0x124026823f04b6 0x27c2c586c90156 0x173c20f86450de2 0x172a055c02d0ba2))) (q (q (w 0x42e1c283870d82 0x172c28d80cf0e5d 0xf140a6814b04e6 0xc4c1e683d9059a) (w 0x42c34e84070816 0x50c0a3814901e2 0x107c2b685c50d0e 0x11c427c84770876)) (q (w 0x9542e54127835a 0xc4416686c70d5a 0x13428d80cf04b6 0x2ac2e481270092) (w 0x13e4378809f0cc6 0x162c0d684710c8a 0x107c2c9802d0c76 0xe62055c5d10b9e))))) (q (q (q (q (w 0x3a4075803b0752 0xc7431783ed03b2 0x16941b786b10b8e 0xedc2c5856d0b8a) (w 0x31c0da81b90362 0x118c05581bb0aaa 0x58428284bd083a 0x17442e7841f0dea)) (q (w 0xee2c9802d0c76 0x1ce4029840109c1 0x13b434d803b0b92 0x1bc437a846308da) (w 0x17142d2841d0c32 0x107c31d858b0ada 0x31c0da81b90b9e 0x174405581bb0aaa))) (q (q (w 0x172201dc02d0b26 0x54402680e988b2 0x94c2e5851b0e96 0xc44122825904b6) (w 0xec04f866305c6 0x2ac0dd8555018e 0xb42e8858b0b26 0x61c18e881e8077)) (q (w 0x17142d282dd0b8e 0x46c2e483b70ada 0x2ae20f84b102c2 0x2aa093c64d0a75) (w 0x6d428940ab8c76 0x169420e846d0156 0x46420f856d0b8a 0x9143a440ab822e)))) (q (q (q (w 0xccc25c84db073e 0x3d424185cb0692 0xe042e38313070a 0x27c364877d0706) (w 0x45408d85c90156 0x162c2e7841f0076 0xee2c9802d0ba2 0xcca055c7050cd5)) (q (w 0x3c4270414b8632 0xea0dac1170232 0x172201dc02d0562 0x9a416686230216) (w 0x13e41de8755080e 0x52423a84710ce2 0x107c0b3879f0352 0x1d2c0a880e88217))) (q (q (w 0x96c12985cb0a36 0xb8c188824504b2 0x42c0dd8555018e 0xd4c04f8663016e) (w 0x17142d2841f0e6a 0x17340b385d10ada 0x3a615885ce816f 0x19c43c940b7816e)) (q (w 0x107c2e68505065e 0x1cb2085c7350ba2 0x11040dd855505c6 0xe041c183850626) (w 0x42c04f86630d92 0x59c2e8841f0e6a 0x172408a80e90b9a 0xec2c580b70236)))))) (q (q (q (q (q (w 0x1a82016c593005a 0xc4c3df403b8236 0xf741fe83470666 0x27e28284bd01ea) (w 0xc5c1dd83db077d 0x10dc22780b789d2 0x19dc19f40e98862 0x1a7a085c31d078e)) (q (w 0x942e0837505d2 0x21c2aa4095812a 0xcbe0c081ac85bb 0x45c079438181ea) (w 0x17142d283810232 0x46c19740f38ada 0x45c0c784ee8703 0x6a4198818b0232))) (q (q (w 0x15b42e285a5070f 0x59c079439981ea 0x11b425e83810732 0x1074282864508c6) (w 0x20aa079c0f50de2 0x9ec31e43998382 0xafc39485c101f2 0xe4410981e7095e)) (q (w 0x4540d386570efa 0xf2c2be8269065e 0x142425381610e3e 0x118c1c085c9063a) (w 0x171c20e86f10c8a 0x16941c3842701e6 0x1bc4322856d0b8a 0x3e6213841d08da)))) (q (q (q (w 0x172c38b84850d45 0x1fac1c283890836 0x10cc27084b501da 0x172416e81c7012a) (w 0x6140da810b035a 0x15b42e285a502c2 0x3c407785c7076e 0xd1c1d085ca836b)) (q (w 0x195c19f868b070a 0x45409d827b863a 0x6d401d81a90b92 0x3cc2e380f901de) (w 0x13c4378869b0c8a 0x109c30c84db0a0a 0xc5c1e983ba81f3 0x10cc0dac4b501c6))) (q (q (w 0xcc416ec119022e 0x17340b3803b0352 0x191433c846d01f2 0x169407986f1083a) (w 0x162c2c9856d0b8a 0x173c21382fb005a 0xb940f340f38b86 0x5342e5838f041a)) (q (w 0x56c3e840f98292 0xb961a383490b96 0xe64257838f0ee5 0xb961a482e50b96) (w 0x1f42197c42707ed 0xd2417285cb02ae 0x13c419742e5868e 0x15c3d7874c865f))))) (q (q (q (q (w 0x50407c84e1003e 0x15b42e285a5028e 0xc74016858b0b26 0x11541c8831e80af) (w 0xe6425781610d4e 0x6340cb819b0316 0x11b407a832d013e 0x1ecc2d6409f883a)) (q (w 0xe0c07cc213043e 0x2d42e481151042 0x59c34b803b0352 0x191404f85cd0642) (w 0xcb428486f10936 0x27e06d85cb0852 0xe641c0c3610fc9 0xe143534387838a))) (q (q (w 0xf7418983870fd6 0x7942bc86d08713 0xd7c34884188733 0x18d40b485650382) (w 0xf141cc80770a16 0x6a423b84cd0712 0x46c1ee80db02c2 0x164c01687f30b92)) (q (w 0x160c1c4435f8b16 0x1fcc2e4835f08aa 0x171c06d85cb0852 0xb417d85c3013e) (w 0xd7e07985930b16 0xefc0b88285093d 0x3e41c183130776 0x5140a788210572)))) (q (q (q (w 0x15b42e287b1016a 0x19e4284849b0962 0x172420e846d08c6 0x6a408b81150076) (w 0x59c21486f10c8a 0xe2c1a387e481f3 0x10cc20b84d70722 0xc4c1dd83cd070e)) (q (w 0x10a41ff856d0b4a 0xe1e2e480db0b96 0xdfc19f83850029 0x3e4077813b070e) (w 0x17240d481150232 0xec322867909b6 0x17340b386f10c32 0x164c04f85c706be))) (q (q (w 0x172c214858b05f6 0x170c01680f301b6 0x27e0298432802b 0x4943ea40f381c6) (w 0x12dc0d0832f0282 0x12f407a83330632 0x49408b814081f3 0xdbc17280f8865f)) (q (w 0x3e61db856d0b8a 0x173c213872707e5 0x12c0a9435f8b86 0xd4422184e108ce) (w 0x17142d2835f0692 0x58c0b085cf0ada 0x16940c880f28097 0x12c079c56d0b8a))))))))) (q (q (q (q (q (q (q (q (w 0x51c0a080f9063e 0x173c19681630342 0x3d419784f10b86 0xdbc172814a8097) (w 0x60437a40f9876e 0x3e42e4811b0297 0x12c0c587d5096e 0x118c23684bd065e)) (q (w 0x173c213841d0a0a 0x170c17d856d0b8a 0x66c257404b81ea 0xccc1a38565032e) (w 0x3e63df83910626 0x11541e280eb0fe1 0x3e418f8197872a 0x172c2148505097a))) (q (q (w 0x12c06d83dd0d4e 0x170c17d802d0b26 0x3d419680150362 0x118c0a5404b8b16) (w 0x46421540f9883a 0xcc40c7843101f2 0x11b419787b10297 0x173c213841d08c6)) (q (w 0x59c2b685c50b4a 0x134c22881ea8337 0xe941c5824b04a2 0x1202128c429066a) (w 0x5bc07a8251069a 0x52409e857684a3 0x1ec407c811b04a2 0x118c23684bd09b6)))) (q (q (q (w 0x107428286190896 0x36c2e584290a12 0x12c2e681670336 0x15b42e285a501ea) (w 0xb41ff858b0b26 0x12e00a85c305f6 0x13842e08023057d 0x9a41f9810300ae)) (q (w 0xc741e383cb079a 0x129c2b685c50b4a 0x58428284f10a12 0x118c2c581470282) (w 0x209202bc593083a 0x8c20b84e1079a 0x9463f58377070a 0xafe076809f0969))) (q (q (w 0x3cc02b85c904a2 0x68c0d081470282 0x15b42e285a502c6 0x13c4378869b0362) (w 0x1074231832f0a0a 0x66c2e685cf084e 0x170c00a804b0b8e 0xb42c9858b05f6)) (q (w 0x15c0a5818a80af 0x15b42e285a5065e 0x11b423180150b16 0x170c2e78427083a) (w 0x1c1a02bc59305f6 0x18b41ba87eb0046 0x1cc2079c1250252 0x105c194862d079a))))) (q (q (q (q (w 0xddc1c2822f0046 0x113c26c80ed0fd6 0x3cc2708431086e 0x6840c2810b0b92) (w 0x17142d2816102c6 0x171c0d883ff0ada 0x8e1db80f101de 0x79c085c3df0831)) (q (w 0x1ca404985c10d22 0xe74194414b863a 0x10d41e684d907e6 0xe141178025082e) (w 0x961ff87eb06ee 0x22e04580950aa9 0x3cc21a87d30049 0x15b42d280b50c5a))) (q (q (w 0x3ca012c1b10116 0x63c277856d0b4a 0x52c2e4808b004a 0x15b42e285a50dea) (w 0x1bc434d85c70362 0x1414278841d08c6 0x9ec2e44025876e 0x9408a811b0276)) (q (w 0x1bc434d85c70046 0x1414278841d08c6 0x3c4077861909b6 0x6d404784328047) (w 0x169405a8143024a 0x1bc433c856d0b8a 0x59c37a841d08c6 0x13fa012c36f084e)))) (q (q (q (w 0x10ac092843102e6 0x17142d280b50c5a 0x109c20e84630ada 0x1ca438b8822812b) (w 0x6dc1ba85550426 0x2540c784ef0252 0x942e483230116 0x15b42e285a50dea)) (q (w 0x1bc434d85c70362 0x962e68167084e 0x59c012811b05b9 0x3bc07880230b9a) (w 0x109c378867900ae 0x15b42e285a50b9e 0xbec016858b0b26 0x8e02580150b86))) (q (q (w 0x1fcc22a83890b91 0x960b081670b9a 0x1a9c2e48389032d 0x162c2c987f307ba) (w 0xb406d80150362 0x15e02585c70046 0x134a045c4b7016d 0x404082838b0856)) (q (w 0x46c08c808b086e 0xcbc0c5816f01f2 0x19e42b685c50b4a 0x107423684630de2) (w 0x22e214861909b6 0x14ec0ce80c903b1 0x50c0a481510a36 0x172c0d886f5016a)))))) (q (q (q (q (q (w 0x9420e846301b6 0x2562e386f10d36 0x5cc1dd8701062d 0x46c08c811701d2) (w 0x173404580f1012a 0x1a6c33c802500ae 0x15b42e285a50de2 0x5417d83ff0b26)) (q (w 0x162c02583ef0b8e 0x8c06d85cb0852 0xec200ac5c3005a 0x15f40f34023871e) (w 0xb606780aa804b 0x52025c28f0cd5 0x9641d94015824e 0xb4c049865480af))) (q (q (w 0xcc01b86648117 0x194404540378706 0x8bc194408b8126 0xd6c13183b2812b) (w 0x3a602c862a816f 0x1a62079c36703cd 0x32c41340f9842e 0x180c16985da8197)) (q (w 0x4dc09883588277 0x61621085e48297 0x9741b2815d0765 0x65e26e83a482bb) (w 0x1e320cdc0f50ca5 0x10c05441a18412 0x1c006800e8153 0x68e0bd80dc801f)))) (q (q (q (w 0x292054c1cb0151 0x29a0dbc2e700fa 0x17ea03dc07b0392 0x10403241c98b1a) (w 0x8260b384b080cb 0xc1a00cc0190105 0x85415d42518492 0x342454215857a)) (q (w 0x121a131c00b000e 0x9ee0058007001a 0x6ba16ec38d0379 0x1bda172c3bf0ce6) (w 0x3d43e343298236 0xd360e2826a865f 0x17f42fc80db0bf5 0x7140e087ee86a3))) (q (q (w 0x143a1afc36106b3 0x1f621b0c0bf0182 0x176a1b2c0eb0382 0x17ec30185610f16) (w 0x21c33643838b42 0xe1e2d086030ac2 0xe2621484230c01 0xe2e2cf811b0bf1)) (q (w 0x16421c6c62b0b45 0x46c239439980b2 0xe7e3d5859e873b 0x15ca1d0c0bd0ab1) (w 0xe96006800b000e 0x1d721d4c0bf0a59 0x24c2d043bd871e 0x30428643d38bb6))))) (q (q (q (q (w 0x3140aa81d887ab 0xf6e10f874c87b3 0xdea1a6c0eb0699 0xe342ee43ed871e) (w 0xf660e183d8871b 0xfce2d180930bb9 0xeca1c3c3870bf5 0x46c2fe433b8676)) (q (w 0x1c3ff44018b46 0x4cc3ec44038016 0x10260e2874e8267 0x10de14c8205056d) (w 0x1022220c1f30c49 0xfa60e2839107d2 0x1f32204c0c5014d 0x39e073815b06ba))) (q (q (w 0x2262a880890b29 0x50a0cbc349032d 0x4e402344518c52 0x116617b877a8273) (w 0xfa21a6c0db0699 0xbe437743e981d6 0x946213825088cf 0x9aa238c2eb0dd5)) (q (w 0x354270426b81d6 0x22e17b808a88e7 0x94217bc42708cd 0xbf43f3425185f2) (w 0x119e1ef847085f3 0x153a17fc2ff0f2d 0xbf410a44718842 0x22e211808a842b)))) (q (q (q (w 0x99a17ec24d046d 0x1a443fd448383ca 0xe2c0a88524890b 0x1c1415a44878236) (w 0x123604685628917 0x158c02680bd0f19 0x75a24fc52b0bba 0x4dc1be44af837e)) (q (w 0x12e6170831086fb 0xd861b083a10a3d 0xb0a0f5c48f03d5 0x2643a843a184ea) (w 0x1a2c096826a89a7 0x7fc19a426b87da 0x1a2c09683ec83ff 0x128e20984a2825b))) (q (q (w 0x8f226bc17b0f11 0xc421644d98d06 0x1d41e540398072 0x974409407580e6) (w 0x1d340fb832089bb 0x7de001821f0d12 0xa0217dc6bd05f5 0x902140c0050f36)) (q (w 0xbec00a44e1806a 0x13a6137825285f7 0x94e12c846704a5 0x18ca277c0cf0f81) (w 0x1b8a278c20703aa 0x13fe36384fb84e6 0x143e212841f0c01 0x17fa246c48d0bb9))))))) (q (q (q (q (q (q (w 0xaea289c41f0842 0x14fa15dc2fb0126 0x6ec32143d587aa 0x146e10b82fb011a) (w 0xbec07a845f028d 0x14ee17d86da88bf 0x180a045c6450115 0xa3c179450f8a1e)) (q (w 0x137c2a342f38d7a 0x155607485d28a9f 0x6ba2b2c2fb0c31 0x10942fc456d8c8e) (w 0x10942ec45778bf6 0x109c2de45798bb6 0x109c25545838b62 0x56c0ab858b83ae))) (q (q (w 0x72421385e28b1b 0x174a2c9c5070236 0x17ca2d2c5db084e 0x193a2d6c5f5084a) (w 0x46c3ce42a18542 0xa3c15082f48b87 0xbbc29f45c585e6 0x171617985c50552)) (q (w 0xf5217ac28f05e9 0x184416686db0e36 0xc0c14782b7041e 0x109c2a5428f85f6) (w 0xa3e15485c5051e 0xaa4147854f0a71 0xbd2147c5c5059a 0xa9c38b828f0546)))) (q (q (q (w 0x143a147c2f3051e 0x3d429142a38a26 0x16c421185be856f 0xbd6189874c85e7) (w 0x17a2287c0f50be5 0x14d20c2c389030a 0xbec36e43898552 0x153e2dd85bc8a27)) (q (w 0x11ee0d5847b0ea9 0xc22186c2fb0619 0xbec05c430985f6 0xaf617d82bc8173) (w 0xc1a185c2fb0615 0xbec11b430785f6 0x8e617d8238846f 0x107211dc2fb0475))) (q (q (w 0xbec282441d85f6 0x16ee17d86f08a0b 0x140a284c2fb0a11 0xbec37a450385f6) (w 0x171e17d861c8b8b 0x10f22e5c2fb0c3d 0xbec1d7443d85f6 0x173e17d8818875f)) (q (w 0x190a258c2fb0961 0xbec27145d185f6 0xee17d803a89c7 0xd4a238c2fb08e1) (w 0xbec1fd435385f6 0x66e17d819a87f7 0x11322f9c2fb0eed 0xbec104444d85f6))))) (q (q (q (q (w 0x114617d84508413 0x188217ec2fb05f9 0xbec39f45f985f6 0x65e17d81968c23) (w 0x13e23c844b009d 0x16442ce81a10aa1 0x46c1d741a18b2a 0x16c12042fb842e)) (q (w 0xc2c11883a28aa3 0x8c612784ad09b6 0xda230cc0590471 0x21c05c4369841e) (w 0x187613b86e88c37 0x142230fc4950615 0xbbc35d46218896 0xace159864e8c4b))) (q (q (w 0x1712032c05b00c9 0x125411c46298236 0x1b4a24ac24b061a 0x1822102c20b040a) (w 0x125c11b460982a2 0x18ee0798742892f 0x12720bec17d0831 0xbc09c449d889a)) (q (w 0x6b2017c23f00ce 0x9fa091c1290246 0x7a4352412985c2 0x127624e823684ff) (w 0x2e231ec2130475 0x66c2cd4641809a 0xe3c38746438ec2 0xc2e166830a8c8f)))) (q (q (q (w 0x16ea328c4210b7d 0x9741d846538f5a 0x195e1ae83b28cab 0x32a32ec4cd0a05) (w 0xf943ec40cb8566 0xd6c34042b381d6 0x14221f2c64f05d6 0x1c8c12046638936)) (q (w 0x121c1cf43418682 0x1b1a1cfc145028e 0x2004120448784be 0x90440083108cdb) (w 0x19de15882a28ce7 0x167a32ec65d06ed 0xe5a33ec5d90126 0x1712209c1370826))) (q (q (w 0xb5429d45c582ce 0x9ae190826a85ab 0x15262a482a90b99 0x11a2e6c6210171) (w 0x11e034806b0052 0x1eca01bc21f006d 0x43431b406b80b2 0xba438a40238046)) (q (w 0x11460268450821b 0x20e04182110d65 0x8461fe83e30d85 0x1daa115c2e10455) (w 0x188431543e3820a 0x164c213859687fb 0x36c17941c98392 0xc01c45838b06)))))) (q (q (q (q (q (w 0x164e1ee81328073 0xdb6067825b06d9 0x9ee13d84250955 0x161a310c6510b71) (w 0x14b2255c4ab083e 0x14a2315c5350c36 0x114231bc51f084e 0x1bcc3274451810e)) (q (w 0x12e612c84b90622 0x1a02328c41f0b79 0x9bc0fa40f381e6 0x9cc1e441e583ca) (w 0x154430541f587be 0x5640cc81d884e7 0x1a1e1ee83c48aa3 0x146a2a8c0c90aa1))) (q (q (w 0x10a411842d785ae 0x9ce00182728463 0x12520cbc425032d 0x10a430844958852) (w 0x17612b805c8a37 0x11063d480130881 0x51a303c60703cd 0x1682308c3750992)) (q (w 0x1f142128561010e 0x14a421285268d13 0xa1c3ad86e28d2f 0xc042fd46998e5e) (w 0xc0630185610bb6 0x180e2ed841f0bb9 0x14a6295841f0a51 0x168a34ec1c10ee1)))) (q (q (q (w 0xaf234fc5a1083e 0x107c2b04497892e 0x1236301808d091a 0x1a862b084250abd) (w 0x1a962cf84250b41 0x14fa285c28f0a15 0x135c06e46a78752 0x27401580ac8d5b)) (q (w 0x1b7c2e7402b8142 0x22405c409d8ad2 0x80c13340a18b9e 0x1be2101c3b30fd2) (w 0x8da2e7c829026e 0x198c3d946b18eea 0x1aee16985be8cc7 0x16ba015c02b014d))) (q (q (w 0x88426940a78d76 0xc3412482d889a7 0x13843ac42d98612 0x10120f7c1ef0d06) (w 0xecc1d88347070a 0xc3610b82368613 0x1572044c5690111 0x11a202c525017a)) (q (w 0x17ca00dc1590036 0x56c32b40478236 0xe3c381863a89c3 0x5f60bf817c8be7) (w 0xcca0fdc00503f5 0x42a07fc10501fe 0x46c313410585e2 0x1d2c10281e68217))))) (q (q (q (q (w 0x1e1c30981e6840b 0x18ee341858085e3 0xd46213842306a1 0xcfe19f8111025d) (w 0xafa1bec37d06fd 0xafe08d862d0c4e 0x113c04f845f01d9 0x5340a7843101c6)) (q (w 0x3b608d876f057e 0x1a6215fc35f0fc9 0x1d4c3bf435f8972 0x1aca227c7a50f52) (w 0x1ad4147857f0c26 0xf1c13c86488c27 0x1a6641483dd0d0e 0xf6a35dc0bd0c81))) (q (q (w 0x187c11b43db806e 0xb2c1638213059a 0x12b418582c28c3f 0x2e424e84450426) (w 0x902185c61f010a 0x1d7c323433b8676 0x9643dc848a888b 0xa5414483c88917)) (q (w 0x187e0b38548893b 0x133420b838501f1 0xbe42e884a50362 0x15ba252c11b042e) (w 0x18e2167c2cf05a2 0x46c1a942d185d2 0xf408a83528adf 0x15042b78545044a)))) (q (q (q (w 0x141201ec52f0a6e 0xf401983130fc2 0x1534211856f0a8a 0x1524134816705a2) (w 0x10404c84530f22 0x14cc2a085370a5e 0xa742a540338a6a 0xf603f82690cfe)) (q (w 0x14c403082770d55 0xa9c2a5403d807a 0x9a4137867f03ce 0x18629a81670a9a) (w 0x8963d9871b0a8d 0x1cec1738605041e 0x18416582c70426 0x1ff429c853300b2))) (q (q (w 0x142424d8033007a 0x15240b385050ce2 0xf62a684230a6a 0x1cec0f4863d0585) (w 0x14e402c86d70532 0x186299807f03ee 0x9a416082f5077d 0xf404b853100c2)) (q (w 0x1424282849b0ce2 0xcc29a854902ce 0xcda01ec54d0846 0xc742a180f507e2) (w 0x9d400287250626 0x892030c503097e 0x84c29c820b00b2 0x1abc23486ab0e76)))))))) (q (q (q (q (q (q (q (w 0x18429880970e7a 0x153421185090936 0xcc299803d04ea 0x84c39d83a0807b) (w 0xc4c18f8377016e 0x5840b385490d8a 0x57c281856f099a 0x58c07640618236)) (q (w 0x15bc23184cd02ce 0xf203fc41d0a06 0x1c9418f83790e2a 0x1fc2a340978e7a) (w 0x1b642118545016f 0x82c107854d007a 0x14bc04b873b05d2 0x14d429985410a6e))) (q (q (w 0x108c2b78544812f 0x14dc297854d007a 0x3b629a85330a82 0x151c02c84290cc5) (w 0x151410f868b0a72 0xe1408f83cd09ca 0xba40e3841b0832 0x1524190816701da)) (q (w 0x150c29a8213012e 0xc5417240978a66 0x59c3a685450236 0x9a404285490642) (w 0x14cc16182c90742 0x152208fc5430a6a 0xc7c0b081670d8a 0x47c174803d01da)))) (q (q (q (w 0x25e0198535012e 0x108c2a28061016d 0x14dc297854d007a 0xf629a85330a82) (w 0xe8404285c50a91 0x13341ba82130592 0x36c2a340618a06 0x2de21384290a96)) (q (w 0x14e2030c11b00c1 0x1d341ed821300d6 0x126c33883bb0626 0x59c29985090a0a) (w 0xe3c2a382f10a92 0xf3405b80610a8a 0x71c20d8419070a 0xcc04b803d05d2))) (q (q (w 0x14cc29a86a707aa 0x1532019c0bb0a7e 0x152201ec423016e 0xf429f40618116) (w 0xe2c2148798807b 0x1ae28381c901b6 0xd42045c64d0a89 0xa8414d40978852)) (q (w 0x3b6170835e816f 0x22e04b808b0bc5 0x1ac2cb84230801 0x14d2035c08b0236) (w 0x22c08d806b0c9a 0x22e147829a80d7 0x149a08fc6510b7d 0x161a0e4c52b0842))))) (q (q (q (q (w 0x17da0ebc1d70846 0x152a0fbc5e10846 0x33410fc54d083e 0x108c28f42258cbe) (w 0x25c2f142778a56 0x189c306832e812f 0x54155803c8543 0xf2160c65f054f)) (q (w 0x56c0ea86ad0106 0x5d4160817902ae 0x55c16080db0b16 0x2dc093408382b6) (w 0x49e04181d5016f 0x5e602482410f81 0x14b2161c2b10449 0x24c301864d0ff2))) (q (q (w 0x19140d78085010e 0x1a7c026814308b6 0xac403582c30a52 0x5840af8083024e) (w 0xac40c240838292 0x1af400a41278546 0x49e041812685cb 0x33c35084510d2d)) (q (w 0x1142173c0bb018e 0x56409742f5817a 0x1aec07785ad0d2e 0x10ec22581410c4e) (w 0x1a240d7847708f2 0x198435286250d42 0x5ec0b585930786 0x20c09381d50266)))) (q (q (q (w 0x20e0b0806b0292 0x3bc07a833f0b59 0x6bc23a84390316 0x764312818d0d12) (w 0x5442a341278d4a 0x33406782e70d2e 0x68a093c6a5024e 0x1b2c1d8839301e6)) (q (w 0x5841e183df024e 0xdcc3498328824f 0xf9435285770af2 0x1064189831f070a) (w 0x49c36a83c5082e 0x1ac0b5816900ee 0x142a093c08302c2 0xf94103831f0b02))) (q (q (w 0x282097c2eb0c9e 0x684099c0890ada 0x8ac10384d902f2 0x4bc0b680090c9e) (w 0x2ec067830f0766 0x1b5416682eb05de 0x5ec26b87d903b2 0x1ac09380eb02ea)) (q (w 0x49e158808302c2 0x1dc097c8030029 0xacc0b581691052 0x4bc20c41418cc2) (w 0x52097c16900ee 0x4bc1ef81e70dae 0x135a097c16900ee 0x20c09781698096)))))) (q (q (q (q (q (w 0x5aa097c1270282 0x49c0a0812f02d2 0x4be16081278106 0x16408f825509ed) (w 0x50602487f50562 0x904087819d0021 0x33c12d806903b2 0x16402686210392)) (q (w 0x122a008c0490546 0xcec067864d089e 0x13408f8529102e 0x1cdc073801d00b2) (w 0x12400887f50282 0x3ac3c2816a8023 0x13d200ec39703ce 0xdb43058397000a))) (q (q (w 0xecc1d8801d0672 0x1b9c099401d8fbe 0x50636382ed0c9a 0x2ec06387790265) (w 0x1f7c00e81410622 0x76016869f02c2 0xecc00e820f09ed 0x125c10b8404803b)) (q (w 0xbb430181330ad2 0x91434f82cd090e 0x96408f826504be 0x1cc09a86e6805b) (w 0x18d432682930012 0x11209ac0bb03b2 0x19340ec866f0526 0x1dc0b64141818e)))) (q (q (q (w 0x50409986e309f6 0x994365802d026a 0x58434f801d04b2 0x4bc00886770562) (w 0x760358083024e 0x6a016c2530ce5 0xb43e0801b84c2 0x2f404e40838092)) (q (w 0x1a5c35086a5024f 0x17c01687d70562 0x119c06e80830036 0x1dc33b81c7038a) (w 0x5ac002800900e6 0x6c403581d10c92 0x18aa00dc01d02ee 0x1fd4326802d8dce))) (q (q (w 0x11e4225881b0762 0x4dc0e1869f0352 0x6c40b0806b0956 0xac400d801d02ee) (w 0x1dc3c286fe8107 0x74073831f0c92 0x5ac158801b0106 0x12aa041c01d02ee)) (q (w 0x20c098815b0562 0x20e00d801d02ee 0xb1a097c15b0019 0x1264186413385c2) (w 0x11242ce85950b22 0xabc373802d013a 0x964122806b0d96 0xd9c15a413584ca))))) (q (q (q (q (w 0x20141da80cd03f6 0x104420783df0622 0x4d432b831f078a 0x37409980db0362) (w 0x1dc0e38073025e 0x71400d816b0c92 0x4ce00e81770106 0x103c188880509dd)) (q (w 0xc7c1e287f50822 0x37409987f50cae 0x19240b58077025e 0x5dc00d8083038a) (w 0x7f40bc401b803a 0x4e40f3806704e2 0xecc1d883670226 0x240978657063e))) (q (q (w 0x19240b5858b000a 0x5dc0e381c501b6 0x16024801b003a 0x57432a813703ad) (w 0x134179827702be 0x18da033c65f00b2 0x164026858304ba 0x5dc03380db000a)) (q (w 0x1682002c01b003a 0x52033c597084e 0x740d884e308a6 0x66400c408382c2) (w 0x20c05d86a706c2 0x162c039806f00ce 0x71406d864902d6 0x6c00e8177038e)))) (q (q (q (w 0x52c0fb4019800a 0x6c41ce81cd01ea 0x108c2d1406f8cbe 0x39c0eb40738b2e) (w 0x1bc07a81c303ee 0x1400c8073073a 0x740bb81b102c2 0x1fba002c01b012e)) (q (w 0xf74343831f0702 0x714324816b00ee 0x140bb8661030a 0x6ba002c01d0036) (w 0x66231843f0302 0xf1a00dc29d0029 0x6a40b385490f92 0x1340a3845b0c8a))) (q (q (w 0x1ac294869f01ea 0xcb418f81b1000a 0x1be02582ac803b 0x7616082c3003a) (w 0x1ce2fb841f0be9 0x13a03bc2b10581 0x15841c38087017a 0x13e34f84ab037e)) (q (w 0xb5c30182df0ef1 0x70c1d885610d96 0x1ac08f804f026e 0x1f7c073869f0a52) (w 0x17ec00e80730582 0x2aa027c077083e 0x894160804f04b2 0x1b7c30d404f80ee))))))) (q (q (q (q (q (q (w 0x20e0268087017a 0x12aa06ec69f0ac6 0x13c06e81bf0386 0x1dc294807301ce) (w 0x760d8806b003a 0x33c18884131035 0x76160801d04ca 0x107c2f7812b0bf9)) (q (w 0x1ac34f838702ce 0xb0c160404f81aa 0x13c04a802681cf 0x110c34d803f09aa) (w 0x6cc0d7844708e6 0xbd405e861b024a 0x16ac2b180dd010e 0x1ac1c3841f0bde))) (q (q (w 0x7416080110736 0x9e07880d10d3e 0x13fc24f841f0601 0x18640f483450646) (w 0x91412c86cb023e 0x112c25382c10fbe 0x9c23b84790932 0x1cc16080e70156)) (q (w 0x502013c52901de 0x1b2c00e802705da 0x1cc3ef80e70156 0x184c14d40278582) (w 0x59c2a484ff002a 0x1cc3ef802708d6 0x7640c6801100d6 0x1b2c12c869f003a)))) (q (q (q (w 0xb0407380ab04ca 0x11ac317861e804f 0x9c19680f5063e 0x44002806b0d3e) (w 0x39c0ec818d0582 0xb04073806f003a 0x7612c823e8023 0x9e2fe841f0bf5)) (q (w 0xfe12c836b0db1 0x13e15c808b0029 0x1522037c29b0029 0xe5c39940738796) (w 0x180c03784870d8e 0xb0c0ad803f009e 0x1dc00881570582 0x180c24682f8807f))) (q (q (w 0x13e16686c705da 0x5a037c70d05f5 0x1cbc1d584ff0646 0x13c03786030622) (w 0x1440a1845b0cb2 0x524161815b0466 0x440af852900d6 0x1f7c03b869f004e)) (q (w 0x127a013c2c1007e 0x19142258383083e 0x1240a1845b08c2 0xc4436382ed0cda) (w 0x1f7c013811f04b2 0x57c1618077007e 0x1ac16080110292 0x12e427885808023))))) (q (q (q (q (w 0x4432782eb05c2 0x57c17a8518804f 0x154c2c8804b0292 0x1404177806b004e) (w 0x75402b40278022 0x14e201fc0110972 0xfc025c0b7019a 0x12c008403f8022)) (q (w 0x1af414884fc8097 0x12c25c864d041e 0x4406d8027007e 0x7041f38418804f) (w 0x36c1c9858b03ce 0x1a54098858a807f 0x12e06d841b0762 0x1a741d983230681))) (q (q (w 0xfc2c5835b03e2 0x36c270804b0726 0xdcc18a8548809f 0x12c2c583850d3a) (w 0x12e06d815b02ae 0xe1419a84eb0c21 0x12c1d983b1068e 0x116c22e869b097a)) (q (w 0x13c33380f5028e 0x4406d809700d6 0x52025c0270b06 0x1a542c5405784e2) (w 0xe141a686e500df 0xc541978373068e 0x1a6c25e80570a92 0x3d40a3845b08ba)))) (q (q (q (w 0x25c035831f0cce 0x4406d8637009a 0x1d740374057804e 0x1f4022406f81b6) (w 0x2ec1b083d5038e 0x1de3a38014808b 0xc8c1a6806f074e 0x134025868300ae)) (q (w 0x160c00880db0c6e 0x11404e4057804e 0x106437081b1038e 0x15c1ef806703ea) (w 0x14035804b0d06 0x4406d8637009a 0x1ba022c0270b06 0x13c3334057807e))) (q (q (w 0x10642a483cd09ca 0xe1412e80970d3a 0x160c0af865500ce 0x440e080db004e) (w 0x314017404f808a 0x44c025804900d2 0x9741c9804f0b16 0x1140af87570caa)) (q (w 0x9c2c1801101b6 0x1f1c25d81a8805f 0x7042c5404582ce 0x113c00a404b838a) (w 0x804117880c809f 0xddc1dd83bf064e 0x139c197833706e6 0xc5400c84c309a2)))))) (q (q (q (w 0x59c027866701ea 0xc8c033858301b6 0x36c04b806b076e 0x162a00cc0270022) (w 0x1a0c206804f8fb6 0x36c2be83c70e3e 0x7c43ab86ec80d3 0xa240f3868306b6)) (q (w 0x1a0c027406f8792 0x1bc206829507c2 0x642a48069063e 0x36c0138583000a) (w 0x1ba00cc02f0022 0xec2027c75d081a 0x12741e38683081a 0x13e0ad804f063e))) (q (q (w 0x3d40d8804500cd 0x8341a386670e1e 0x56c06d86e50eba 0x1a61ae8076808b) (w 0xd1c3ab804d0c6d 0x118c25e8147065e 0xc541b984d10996 0xe14034866701ea)) (q (w 0xc8c2a480db012e 0x160c0178019009e 0x1ac0028011004e 0x640278549008a) (w 0x9c04b8583005e 0x66008800500d6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218257487577098),(2,128654873993263),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,810742502202146832),(8,1135039612953042991),(9,127008760782983),(10,214),(11,127558852821160),(12,1085496161714421807),(13,249),(14,1085491219147604110),(17,1139543212648169641),(18,133605831016626),(21,66498963705985443386523794),(22,1288115265536655374),(25,1008926727483883553),(27,1058470171944542347),(28,1035945575932190859),(29,4722848401019082522671),(30,15033630849),(31,626470506403799818721293566081),(34,42041724011787849157333503049954877482),(35,4722848401019082498074),(37,9335169517162608263297),(43,5132046386646539385542893400031361),(46,968390482009923719),(48,126035128894307208792604731),(50,62871780292669494613074056),(51,136354475286586),(53,128651517878315),(54,544757697290793403921059741836),(57,124258908258418),(58,133605830647955),(61,76472675473257231524511897),(63,2596457948433337617075271555735586),(65,2213875027064503115793),(68,14631010331),(75,128657893892202),(77,1013398437247467658),(78,65892212823396703455674382),(79,1823994136123162639),(80,1288149350664634382),(83,9298140911124588765262),(84,76472675437228434505547921),(92,157232310468622),(101,139103321661585),(108,91819019944070),(109,16980582641),(111,124804368777350),(113,14905419600110310195234),(114,92918531571846),(116,10551947481162623344672),(118,1139543211977171104),(121,1085491219482935465),(123,1324114368627277863),(124,109411771653779054783848495),(125,11275657350),(127,1612345298024603689),(130,1139544310683238557),(131,103365435777184),(132,1139543212648267957),(133,11142315362309506465839),(134,139104060399773),(142,11544125578),(145,1414190210337841178),(147,539789007449265794708683235342),(148,626470808524578760987141374158),(150,1139543212648317117),(157,9298276025712023183453),(190,139102986379445),(192,1360112928808026139),(203,544997684231667760),(205,576517380373864462),(218,549957784193497929607120731413282958934050),(219,66196547657538609962229900),(241,3689727159996663791687),(242,1139531116678127770),(245,224305607147591),(246,179227241021511),(247,8892299034010014261387),(250,1139544311086096562),(252,8523413693231168536710),(254,126458200121478),(255,13208337187767570735142),(257,72846340929954487597588656),(258,15772377295),(260,576523978249035802),(262,132506990485680),(264,1139547610493280440),(266,7017998479299053705295269300813850),(269,12175328513094859710474),(270,12175328519691929477130),(271,138555109343361),(273,1360143715469180955),(280,15200626076826045120544),(283,1504246261309063182),(284,1504246261309030414),(285,1504245711217672206),(296,12987052816778924777545),(299,116562259992721),(305,810742502202245148),(309,9335169527061703123174),(310,185823505580115),(312,1139544311555875029),(313,114363102445707),(317,9150666023438097121409),(319,1044962122310148135),(320,1089990971021189255),(327,121510666363086),(331,118211661652110),(334,2040023),(336,34760565385583351933820970),(339,16711942273),(340,1761433),(344,2040033),(347,1035907082286850064),(349,1558296054712647739),(350,1558296054712582170),(351,76473745668179320563540140),(359,117269494288334069109948482),(360,9335038877586894831756),(362,576514084724539421),(364,8276094666767776804783862839787552),(365,222109000056931),(366,57495520299320238845096499909224529946),(370,225),(376,16309379303),(378,2176931999321182937105),(379,12987052816778052313120),(380,12765628834750780792858),(382,12322861933837510909966),(383,10551947470166701637649),(387,1585337444088905808),(388,4888575750733854282908680588066872),(389,542281210535329704456755609614),(390,12322906976431257542670),(395,194620672491619),(396,194621209395299),(397,68725987041312),(399,15705358563),(400,16242229475),(401,16242262243),(404,11585037213481465954351),(407,13208386729564038815791),(408,1396182408294162473),(417,1044962121573064870),(422,139104463233197),(425,2596457944502815885657300934148130),(426,931039717589282765553613455432),(427,891425031574052344718489354278),(428,139103456174248),(432,123155772473377),(433,1035926881885814886),(434,1139544862251368629),(436,131957033582760),(445,129758144512172),(446,9298240006267967348906),(452,1761338),(454,10552672637123050078222),(460,113253590360079),(462,32340979549720044529565710),(463,91282754871981364071415822),(464,1094495670428688586),(466,981883686357368922),(468,85772108308513),(471,24181431311148993462222862),(478,1139543212648358057),(489,136354072559643),(490,123155504037921),(491,7870342485614900686633916969615394),(492,101166680875153),(493,129207784661199),(497,3874262143181686931466),(498,9335137995815923720368),(500,1139547061408850093),(502,1139543212648317100),(505,138553095847963),(506,1085470876638642321),(508,1630433370859986986),(509,576487143736950822),(510,576510784042172430),(513,98967590600871),(514,1053928084376207393),(516,8117414155484147122321),(521,130307833176253),(526,3539072),(533,213859441065994),(534,8486466158039661658246),(535,216058464321546),(536,14315123789751604543522),(537,222655534088202),(538,224854557343754),(539,9150593985088197378200),(540,3449143),(541,3481903),(542,576514084792041504),(543,3547451),(544,1040455773166665935),(546,1139543212648005808),(549,3514655),(550,238046415110158),(553,133605361377434),(554,1139547611231699122),(556,12765583798204147130397),(559,576517380306714638),(561,3547439),(566,3547447),(568,563012083009585200),(569,30225580726323877542952970),(573,309521584070553912365539541018),(576,50180385245267462592258012921425346594),(577,1008923428546789520),(578,1139531115671290037),(580,15052993570294320398402),(586,4169401053257620783118),(588,3481935),(589,3514703),(590,133605495578802),(593,9335137990317962666160),(594,5132053776805204168304699088691226),(595,3514715),(599,8264992619920727711840),(600,576493741612089370),(601,1053941280395296874),(606,3449191),(607,3481959),(612,2973999),(614,3481963),(617,986402131270672523),(620,1085484072322023622),(622,1085487920612253835),(623,62128917282895),(624,132506654998697),(628,8302021239699354034383),(633,1040449725315760270),(641,3473536),(642,3440768),(643,46),(644,3506304),(647,1080990361922691111),(649,576511335945879578),(653,62128917176352),(669,70375254491168),(676,1982578),(679,9298276038911934242894),(680,103365435662481),(682,708169410360348741612343779360),(690,3383424),(692,119857236893723),(695,2596457946619690480110059634679842),(697,981864992377716826),(700,1117024663614005338),(702,133605831123122),(703,8634116677871190278351),(704,1053962173532463302),(709,9150593965844059193473),(710,9150670551227517247617),(722,1117015867520983130),(726,1117024664419311718),(733,3408000),(737,13356465085309967097903),(738,576523978181787674),(739,70375254392864),(741,4722884455657577693222),(742,70370891874318),(743,1139547611231649965),(761,9335147008513407721641),(764,70376865202232),(770,1736913),(771,116562125734030),(772,1360149213027319825),(775,123151745507355),(776,32644945066118975328665614),(778,1693419988130340967),(779,126458467762203),(782,1040451924875927699),(785,1058466873409683663),(788,4722848400468722704410),(790,11142315338119512449038),(792,14020088512500382261301),(793,1085495067773821104),(795,1117015862554927120),(797,8892384605701804777670),(799,3514721),(800,1288055334098911249),(801,91282533493029285021474830),(802,3416379),(805,1040449725382910154),(806,1843353),(807,139103322218696),(809,576524531696025650),(811,1085494517749383337),(812,3416411),(813,968388282987126926),(814,576519582752784426),(815,138555109933185),(816,136355549806721),(818,986402131404865678),(819,1117019166458519654),(820,126454307012635),(821,16174973104),(823,136351858401432),(824,3449203),(826,1035947767102824487),(828,3416435),(829,11142315338119445266446),(830,131956025983003),(832,1085495068646342832),(833,132505379938511),(834,1414193508872699930),(838,1139544862318485724),(839,1666395090623021115),(840,139103053766856),(843,1117024658647949328),(844,9335174031210079551703),(845,3416427),(846,139104530170037),(849,1085497268072218825),(850,136355549028410),(852,1013431426891784399),(855,1094495120404332698),(856,1634850650502807566),(857,1810632),(858,1810641),(859,968388282987135177),(860,9150670557827942711496),(862,1843415),(863,118211594543239),(866,1094498968963571890),(867,123709890977992),(869,132506252378321),(870,74961702841849758124081304),(871,16980476117),(874,1139544861244612796),(875,14430126281),(881,1053963273782313166),(882,132506990739625),(883,85772108693537),(884,127008023134415),(893,129758143275051),(894,1558296054712582203),(901,1008919572671488015),(903,139104060244156),(904,132506990542953),(905,215511124738119),(907,139103053611165),(910,1094504467595583690),(912,1058466873409249419),(914,1094498968963571858),(917,139104396075209),(925,121510733349021),(928,1612416766616059942),(933,129207314849999),(939,132506722099345),(941,16980517099),(942,132506990731433),(943,1139543212648112304),(945,133055538421906),(946,127008023109774),(947,1040449725315375251),(948,118211728761031),(949,445884953365118986),(950,1908948),(953,1139544312226742453),(960,1842008535437951003),(961,1139540463198052540),(962,16309305557),(970,990912328437547147),(976,32644945066125572801159182),(977,32644945066119525420056590),(978,1040455773166624934),(979,1612398074918617126),(980,1040455773166624902),(984,1396179110363332646),(985,12322934001327489499150),(986,1594332548849590311),(987,1035951066040360999),(992,113259361722383),(993,113260167282715),(997,98967590600762),(999,127008760971335),(1006,133605830893749),(1012,132505379938449),(1013,13355929156955920621615),(1015,124806650757288),(1027,1017924577869889642),(1028,98967590600856),(1029,1035941169227751463),(1031,13208413754460270772271),(1032,1139543212446679216),(1034,1751936542890541083),(1044,1139547611231649980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2203804,get4 s2203804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2203804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x56c013c20d0e1d 0x84c35785a4805f 0x8dc1868085002a 0x1184322849b035a) (w 0x18dc028814708b6 0x15f407a82450fd2 0x19c1d880450a92 0xc7c333802f0362)) (q (w 0x36c002806b0eba 0x56c04b80190022 0x16943628014805f 0x1643088045842e) (w 0x25c00c800500d6 0x36c07a802f070a 0x13e196831f0022 0x1812034c6b106e9))) (q (q (w 0x1a410b85a503ea 0x64002806b00b2 0x9140178385012e 0x36c02786670cae) (w 0x8e2027c15b0022 0x91402c839d04fe 0xc54333835d0cae 0x11dc24c84cd06e6)) (q (w 0x6c403381670352 0xf2037c15b01b6 0x8cc10184830aa2 0x13241b9403d82b6) (w 0x1de07a8315028e 0xd7432b803d0679 0x1bc02c80770cce 0xe1402785490646)))) (q (q (q (w 0x64035815b005e 0xbe00880db012e 0x12c3878691007d 0x85c2d2820b01b6) (w 0x64035824500d2 0x4401780db012e 0x18440228548807b 0xc7c33380f500ee)) (q (w 0x25c00c800500d6 0x5a022c01101b6 0x116c34d83730626 0xd6c1d981490286) (w 0xf4017809700d6 0x1f3c11d4017808a 0x184426780ef0936 0x15a027c21706ea))) (q (q (w 0x13c2d28691069a 0x6403583b70646 0xbc00880db012e 0x79a022c045002e) (w 0x5241d8803f093a 0xdcc26884630286 0x1142a480250626 0x14035803d002e)) (q (w 0x5e008802f012e 0xbe42ac808d00cd 0x169420d82cd0e2e 0x85c17e80db090a) (w 0x25c35184850b4a 0x55c2c5815f0c6e 0xa82012c0db0096 0x25c01286670e22))))) (q (q (q (q (w 0x118424d845b0cb2 0x152403581490286 0xe140ab858b0ee6 0x12c00c8059002e) (w 0x9600880db005e 0xf341dd816700cd 0x9141d78371082e 0x19e43b98549004a)) (q (w 0x55c0a1858b08b6 0xe1404b806b0292 0xbc0258059002e 0x9c00880db0032) (w 0x12c02c8017070a 0x6400880db005e 0x98c17a87ca802f 0x5240af8157001e))) (q (q (w 0x106c3b982ef004e 0x3b404d82c8804b 0x1e8410b83a505c2 0x3c3e5822900a2) (w 0x8cc259800d0016 0x1c40e981828017 0xbac14783c904fa 0x2c1f0869d0daa)) (q (w 0xe14002814902be 0x8cc00b80250726 0xbe008806b0032 0x1c418f87dd0305) (w 0xa3c1e4827d07ca 0xf8434e86d505d6 0x5c00c8233000a 0x1db4340403d8022)))) (q (q (q (w 0xbc01e87ef0afa 0x1403580250726 0x7e2002c011002e 0x16403b83630d7a) (w 0x1ac25980070806 0x152400b80190466 0xe4c1c280050646 0xf9c33540078022)) (q (w 0x1512012c0110832 0x640088093094a 0xe6403b402f8a7a 0x1934017859d0b36) (w 0xb34170840d07ca 0x64119806b004a 0x1c00b8011070a 0x14f2003c0050a92))) (q (q (w 0x1a6c326854501f2 0x1ac3e0814308b6 0xe1400b80190466 0x96003815f0292) (w 0x1b5435e83e70251 0x85c02887a2805f 0x942ce85950a2a 0x5240af800b005e)) (q (w 0x1ac1c28393000e 0x5c00c82330022 0x97c3874005800a 0x1e00b80050022) (w 0x106c1d6820f0c9d 0x4400b8005000e 0x3c0658808800b 0x70413187cb0106)))))) (q (q (q (q (q (w 0x140d881c7038a 0x1600b801100d6 0x193c36583670769 0x56c00b82eb0826) (w 0x166a003c011000a 0x184412280f509c2 0x16541cc821700d2 0x64119806b0b3a)) (q (w 0x2ec04e400b800a 0x101404e400f8622 0x14740938556804b 0x9940128069042e) (w 0x2c02c800f048a 0x6c400b801900d6 0x1c20a8385038e 0x1b2c1d840078022))) (q (q (w 0x14003840f02b6 0x103c36780170022 0x3b2003c011000e 0x4400b800703a2) (w 0x7640888810800f 0x1a14005400f82b6 0xf7c37185490112 0xbac32284190516)) (q (w 0x9c0798447070a 0x3340ad8233005a 0x1c00780cf018e 0x6400b8059000a) (w 0xa9a002c06b0022 0xf841b240078562 0x764065819e8017 0x1982007c1c502aa)))) (q (q (q (w 0x16002800705ca 0x1e0e281c104f5 0x460d981650355 0x151a00bc2b1043d) (w 0x1b2c3514019884a 0x1dcc3c1864f0642 0x151c1f6838f0212 0x3ac158854b084a)) (q (w 0x9600b81c1000a 0x10ec37e86fb028d 0xbfc22684490952 0x1434b86e7009a) (w 0x3a016c5ad01ea 0x15a4178802d019e 0xbbc16683e90d4a 0xe4420d82e10af2))) (q (q (w 0x1c002802504f6 0x1fbc1f640078562 0x714222400f800a 0x14003800f02ae) (w 0x1e158821f004a 0xef4007c0190a95 0x5c00380050562 0x3c2f9826a8033)) (q (w 0xac400380170032 0xf52003c64d000a 0xa9a007c0bb07ea 0x1cac3594017800e) (w 0xef4025838f0836 0x5c32f80050cc2 0x55c1bd4019800e 0x197c330838f088a))))) (q (q (q (q (w 0x4b40028007002e 0x5c32f8661000a 0x109c2b04025800e 0xb600b80070ab2) (w 0x2340d686fb0579 0x19c16684a30b4a 0x130c21f815b0362 0xd1c19984c1094e)) (q (w 0x141c783590dca 0x9418980f50cc2 0x71c01680190cce 0xb600380170cbe) (w 0xf7c3f4868304cd 0x8c3af802d0d1a 0x1432f835902b6 0xc8400380170cc2))) (q (q (w 0x1632011c019004a 0xc8401184450ee6 0x197c1c78019004a 0x1400380170cc2) (w 0x1642e640058a0e 0xaac29c4007800a 0x16400cc015002f 0x9613a85488047)) (q (w 0x1522016c3c90a91 0xedc1f5402f863a 0xfe1db8322807b 0x1522022c3c10a91) (w 0x141fb404b87ba 0x14613c8548809f 0x102a02bc0050745 0x142034067800a)))) (q (q (q (w 0x1ae002830680d3 0xc82037c6af0a91 0x1429d4077876e 0x20e138854880fb) (w 0xd52045c0050ac9 0x1420e408d800a 0x25e0028504812b 0x142204dc0050b75)) (q (w 0x14281409d800a 0x2de38e85488157 0x152205ec7850a91 0x142e340c78e4a) (w 0x33600285ca8197 0x10f2067c4550a91 0x1425840db800a 0x39e229854881bb))) (q (q (w 0x152201dc0050075 0x141a940eb9052 0x3be00283fa81db 0x822079c0050335) (w 0x142fc4109800a 0x47e1db82808227 0x117a03ac0750a91 0xe842a44127800a)) (q (w 0x4ae00285128253 0x190a096c3b70a9d 0x142e2412f800a 0x4ce002865c8263) (w 0x1d8a09ac00505a9 0x143294137876e 0x5062e785488273 0x18a20a1c0050611))))))) (q (q (q (q (q (q (w 0x141fe414b800a 0x56e00282d882ab 0x15220aec6990a91 0x140234105820a) (w 0x5961788548808f 0x15ba0b4c0050615 0x1403f416b800a 0x2e0058548800b)) (q (w 0x1fe2f384590ac1 0x5b62ce832f0b35 0x8520bbc1670295 0x274253863f04a2) (w 0x186030809a82f3 0x7141c98157004d 0x13602680f2804f 0x62a03fc07f0bb5))) (q (q (w 0x41c07d40f781ee 0x3c40a7814481f7 0x41e059842b0862 0x5cc3d887b50775) (w 0x10cc08384b502de 0x42409881170232 0x11b433880af0296 0x59c04a809708c6)) (q (w 0x31c03a80e6815f 0x31e338809680eb 0x13209dc13b0bcd 0x14295404d82a2) (w 0x145c29085110a4a 0x1fc2d041458a2a 0x17940a8810a80ff 0x178c28f85e10b2e)))) (q (q (q (w 0x42e04a80db08c6 0x774283811b0265 0x1a3a099c58f03c2 0x16a20a8c1df03c2) (w 0xfb2099c13302ca 0x31c0a84027804e 0x2aa063c58f0266 0x162407a8337097e)) (q (w 0x31c2d381e103b6 0xbc05e8440818f 0x4ce35a864a805f 0x24602a80910171) (w 0x924048842b059d 0x274065807d0896 0x9243894151818e 0x126c11b823b085e))) (q (q (w 0x17920abc0c7013a 0x157c2a380bf0c9a 0x5ee003850682e7 0x10ca000c0c70001) (w 0x31c21a4183818e 0x6660638488830b 0x10ba0cdc0c70855 0x31c3c0419d818e)) (q (w 0x68e06384808343 0x27a076c0c701d9 0x31c239409f818e 0x6ae06388148353) (w 0x120adc0c702b5 0x31c1674005818e 0x5ae063816a835b 0x2ba083c0c7020d))))) (q (q (q (q (w 0x2fc09a40af818e 0x31e09b86e8817f 0x11c209ac1f104e5 0x16c1cf4137848a) (w 0x88433241af8092 0x5160a285268367 0x9ca0e0c00303f9 0x16c1b084d30416)) (q (w 0x1b320e0c1c10366 0xb1405282b1051a 0xa4110864d05c6 0x2960e080bb0366) (w 0x2940e1c64d0dcd 0x2960d9805b0382 0xb2436386a90269 0x82c11e41358442))) (q (q (w 0x4d41b084d303e2 0x6cc02d8221014a 0x1ea4390803e814b 0x4d611080030266) (w 0x5140d780c10f6d 0x118c164873b03de 0x4d403b83db012a 0xf541b082d1036e)) (q (w 0x6cc014805b0a0e 0x884052806f0176 0x30617181c28053 0x30416284e90621) (w 0x88405d80a50052 0x52014c1b300b6 0x1e5436386a90d6e 0x91408540a58442)))) (q (q (q (w 0x9bc02d84d9047a 0xb340998077006e 0x294110806f0592 0x1da428381b30052) (w 0x5411082cb04de 0x8843a586068053 0x148a01bc0290062 0x190429282b7019a)) (q (w 0x7a403a809d0896 0x90c00e8361085a 0x214110800309ba 0xc7c01480310132) (w 0xe2001c507006e 0xa401b831f00ea 0xd2c0f580cc803b 0x159c0b680f5030a))) (q (q (w 0xe60bb859f0b36 0x68c19882ab0bf5 0x59c0848011027a 0x15742a280f50262) (w 0x15ec2f685f10b3a 0x12f405c80150072 0x112c231846d087e 0x7404e8095012e)) (q (w 0x264042801f0466 0xa401b80030a0e 0x534008810680b7 0x15ec2f6859d0aba) (w 0x12f40598039025e 0x25404b8463087e 0xc02d8173003a 0x141c00f8233006e)))))) (q (q (q (q (q (w 0xe0148099010a 0x88400184f30029 0x7fa001c0290062 0x48c0334011869e) (w 0x66c218401d8372 0x18c400e82190322 0xe1404986fd0226 0xecc1d88535068e)) (q (w 0x914126850d02be 0x18fc21f84f900d6 0x27404a808b094e 0x14bc2a084df0a8e) (w 0x153429e82d30a96 0x10c0e580ac803b 0xa61258168803f 0x24417b819b0359))) (q (q (w 0x16142f7844b0c7e 0x8b406d403185a6 0x27424d8247046e 0x14d4030854c806f) (w 0xf6201cc1b1038e 0xe40ec40438cde 0x4aa01cc53d02b2 0x78c0588615050a)) (q (w 0x44182824b049e 0xd240cb833501e6 0x12f404584ed01ea 0x4dc2bf4011812e) (w 0xbc2a2800b0a9a 0x2dc2a2400b8a8e 0x15c1868213070a 0x14e402c824b0f66)))) (q (q (q (w 0x126c00885430016 0x1504045809d09b6 0x76428381490a7a 0x20240df800f0a8e) (w 0x2ec019854b0072 0xea41ea829d0086 0x114403400b8606 0x10dc07c811d044e)) (q (w 0x106403683850082 0x14e4147817d0836 0x141c08280430a7a 0x10da008c535038e) (w 0x43c03280e500a2 0x9a4095402f84ae 0x5f40ba82cd005a 0x174017819f02fe))) (q (q (w 0x24c05584cd0022 0x2ec0e381050a6a 0xc0c1ea80330a7a 0x46005829d0752) (w 0xb60bf81750059 0x151c2a18313101d 0xbc3ab8343017a 0x3ec01688090222)) (q (w 0x14d415d82690d7e 0x2c1ea83a90086 0x14f4008854d05a6 0x129c28383030066) (w 0x2ec04b84bd013a 0x14e2016c29d0a96 0x4414e802d003a 0x2c0e783030066))))) (q (q (q (q (w 0x59c169847a8017 0x71c29a854d0126 0x15040bc40118362 0x76049854b0a5e) (w 0x14d2016c0af0a0d 0x3c2a38507015e 0x44181852f0a82 0x1504016400f8752)) (q (w 0x14e2016c00b0a5e 0xf3c00e814304ba 0x1514222854d05a6 0x151c0af850702ee) (w 0x441ea8093005a 0x2c007818d0752 0xcc29e829d0a96 0x14fa005c5350606))) (q (q (w 0xcac218400f8d7a 0x45c08c83bb0336 0x463b580d302ce 0x760ec83d9095d) (w 0x2e154800b001d 0x3603c801f0019 0x65400680810055 0x1fa2006c1c703b2)) (q (w 0xa6200fc3b1053e 0x2c00a402b852e 0xb613481388017 0xbe2a282a90b91) (w 0x174a019c31b0a99 0x3440a340398c1e 0x5c4034404181a6 0x1160c284b68087)))) (q (q (q (w 0x8d415e40578632 0x16640a8405b81b6 0x16c018813a80bb 0xc604e844b0172) (w 0x1e9202dc05d0b2d 0x934065405d81b2 0x196073801480c3 0x24c0d585d50861)) (q (w 0x15602a80b880cf 0x27425380930061 0x95c32d81e68063 0x20c3b4863a80d3) (w 0x1a2035c75b063e 0x148c2a18069853e 0x17fc01485e680db 0x3ac0a082be8053))) (q (q (w 0x14fa025c04b02ba 0xce155853d0066 0x54172828f0096 0x1be2aa85068097) (w 0x56c0c281a100a9 0xc42b885d50bba 0x274225808b095a 0x3142a8800c8063)) (q (w 0x14f428e8149038e 0x164074862d0142 0xbc03080310a0e 0x274225816500de) (w 0xb6a006c09508c6 0xe1428387eb013e 0x154c2df81c70836 0x16dc05f81550636)))))))) (q (q (q (q (q (q (q (w 0x342d785b10ad6 0xa3c02582e5065a 0x3604d869b02ca 0x159c2ca805b0b21) (w 0x54172800d0063 0x112c0748506801b 0xaac29e404b813a 0xc400a80170096)) (q (w 0x5dc07b405585ca 0x6f4070818f036a 0x16cc2d880bf0636 0x11f422b804b0b7a) (w 0x840cd819d0306 0x4c408480d30242 0x10e4196809302aa 0x860b380970ce2))) (q (q (w 0x7b41e884950119 0x68424784c70332 0x141c02c8007006e 0x17542e985af05ee) (w 0xcb401085db0ae2 0x22c27684ad05ca 0xb940188055001a 0x14fc1548014801b)) (q (w 0x146c0a9402185ca 0x19ec31680f1024a 0x11940ab821d0076 0x6840d5808f0926) (w 0x1640208007006e 0x25403084630a0e 0xe2415c832d02ce 0xc60068021002a)))) (q (q (q (w 0xeec18b81190089 0x16fc096816b01da 0x19c40b3856b0b66 0x27c0da403b812e) (w 0x4c405c8177022e 0xcc4338809d0896 0x1160b380970872 0xba420c807b0079)) (q (w 0x1f0c0f281c70186 0x141c01d8045010a 0x3419680150a72 0x15ac2c885b30b7a) (w 0x2140bd40318062 0x54018800d01ce 0xc61548538801b 0x3600d8015001a))) (q (q (w 0xee40e383cf0719 0x110402f83130812 0x1af401c807d059a 0x19c405c80a107a6) (w 0x243b380710896 0x31c08f809d012e 0x124374828704d2 0x2600680150eca)) (q (w 0xfa01dc0df00b9 0x187401d8013040a 0x543b280090006 0x1ba2001c01b001a) (w 0x540068003004a 0x4c2e185068013 0x84c01a81550ae6 0xbc325804900a2))))) (q (q (q (q (w 0x59412287650dd2 0xc04d80cb0d36 0x4e00680150012 0x12415281550ba5) (w 0x540098765001e 0x1602007c00d0012 0x7cc0658165048a 0x240068003002a)) (q (w 0xc35e85968007 0xe0058015001e 0x3d42f5816b0bed 0x59c0bb818101a2) (w 0x2604a84630236 0x43429180a90729 0x3d42ad860905d2 0x60404280870a1e))) (q (q (w 0x254231811b02ee 0x148a004c0030012 0x3d42ad8609018a 0x5dc0c080870a1e) (w 0x118c017811b0012 0x602004c003012a 0x59c0bb83290cea 0x254231843f0012)) (q (w 0x26017811b0006 0x362f580050bed 0xba408683f90591 0x53c0a681a8801f) (w 0xc7c03a80148027 0xd628380090006 0xfcc2b885d50009 0xcca002c0930cfa)))) (q (q (q (w 0x340098327064a 0x3bc06a8097097a 0xc6c2ec400d8236 0x14c00685e50c02) (w 0x140a580b90312 0x185a002c09d0896 0x254231811b0446 0xc9c08181a8801b)) (q (w 0x6f4051807f009e 0x3bc23f8269024a 0x14c04f80cf00e6 0x5840b18189030e) (w 0x52c02380b901aa 0x129c00283ff001a 0x22c04e84ed0896 0xbc08d8003063e))) (q (q (w 0x2c01a85070012 0xeec142826c800b 0xc6c2fb4009877e 0xaac2a3400d8bae) (w 0x684249821d0f66 0x2d400c8041006e 0x254231809d0936 0xb40144013811e)) (q (w 0x1dac0c781710b7a 0x3cc3d881170202 0x2418b80f5024e 0x68400984b70942) (w 0xdbc04780b50082 0xae404a84630ce2 0x1403b83db002a 0x141c04b843902ce)))))) (q (q (q (q (q (w 0x8c2de40138006 0x1ec40b784310662 0x202c02981170336 0x424098856b0b66) (w 0xf6c00980070172 0x2742258507000a 0xc03b80970872 0x71c1be401382ce)) (q (w 0x324079814903b2 0x2d429e8115031a 0x1340c087b10a3a 0x185c33e80890cea) (w 0x25c21c85070126 0xc03b809508c6 0xda4108802a8047 0x64c019801901fa))) (q (q (w 0xa60c6800307de 0xb62d983d70b79 0x8c405f821b05b9 0x4201ac5ff0bb6) (w 0x5bc01480350662 0x1ec4237847d0922 0x4fc09e819b0002 0x14c00a80d3022e)) (q (w 0x2e408481310092 0x59c0098023000e 0x22c283800506de 0x10e404e84a70896) (w 0x192000c0970ce2 0x188c0184011810a 0x54012807d059a 0xf4a008c011000e)))) (q (q (q (w 0x62c033818f0556 0x3cc0d38117029e 0x2d42e0853d024e 0x19d430b80970872) (w 0x19f404985710006 0x8e06b80568027 0x5c19983490b79 0x12f42da85b91016)) (q (w 0x1e9a00bc007012e 0x5c036802b01ea 0x12402980150046 0x4400986410172) (w 0x141c002836f0002 0x25c25e809d0896 0x600580210006 0x19a40b5800f0bed))) (q (q (w 0x34433a80f50bd6 0x59c04280930302 0x254231811b02ee 0x16001809b0d36) (w 0x2d403281270bad 0x46c049800f810a 0x141c008c0050006 0x7a43a086328027)) (q (w 0x14340158149053e 0x146400a804901de 0x190405c81890a46 0x46c009814b000e) (w 0x25c25e809d0896 0x6f2009c5070006 0xaa00bc0bf0636 0x175c2d7833503d2))))) (q (q (q (q (w 0x4940a98103002e 0x3bc03a846508fa 0x5402480530336 0x2e406a81630312) (w 0x440a58007008e 0x12f4002801300c6 0xe6c04e80970896 0x141c08d8003063e)) (q (w 0x1f2008c001005e 0x5c409c826d0506 0x1ec408b810101c6 0xc5c07a812701e6) (w 0x12dc2508009064a 0x2d402081a10306 0x10e4047809302ce 0x25423180970ce2))) (q (q (w 0x62004c50706de 0x54003803307b6 0x141c03b80270012 0x4e00180010022) (w 0x7a419a83e3066d 0xb41ed802b001a 0x12409f87b102de 0x46408b80b90336)) (q (w 0x112c21c84bd01a6 0x27404b81310212 0x141c003816700ee 0x1dc0138013002a) (w 0xc00880090002 0x38c0c783568013 0x10e425e818b01fe 0x69c08b84c5012e)))) (q (q (q (w 0x3c0cd81830046 0x19d42b885d70baa 0x214049808f00ca 0x4a41bc86b8801f) (w 0x1f406582cd048a 0x4e03a80250dae 0x7a401580a700f9 0x1c00680f5066e)) (q (w 0x2e40248097097a 0x7a006c09d0896 0x1ac3e0853902be 0x6c009800d071e) (w 0x112c05c80530046 0x1c00a836f013a 0xc00785070006 0x24283836f0736))) (q (q (w 0x141a004c0110002 0x10a002c02f000a 0x4041bf8431070a 0x4540d281170f62) (w 0x3b427c843901e6 0x22c04b870b0336 0x9c1ed87b70bd2 0x177c04780390a0e)) (q (w 0xc03b85e10aea 0x4004800502ce 0x57c2a8801c801b 0x156428f818d0186) (w 0x6c40dd86410f62 0x37429f844b0872 0x1edc2f4809d012e 0x140068507004e))))))) (q (q (w 0x24000807702ce 0x19401c40018006 0x60008009010a 0x5428f804900d1) (w 0x16c422586410172 0x141c003809d0a7e 0x600580090002 0xb9400083890029)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h15 h27 h55 h59 h61 h95 h96 h97 h102 h108 h114
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u27 (R u15 (R u11 Z518 11) 15) 27)
  have u9 := (R u27 (R u15 (R u11 Z524 11) 15) 27)
  have u3 := (R u27 (R u15 (R u11 Z529 11) 15) 27)
  have u43 := (R u27 (R u15 (R u11 Z531 11) 15) 27)
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2203804 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u34 Z1802 34),Z3195,Z4164⟩,⟨(R u108 Z607 108),(R Z2115 u97 97),Z3613,(R u108 Z607 108)⟩,⟨(R u18 Z981 18),(R u63 (R u15 Z2402 15) 63),Z3881,(R u18 Z981 18)⟩,⟨(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),Z4012,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1893,(R u63 Z3266 63),(R u1 Z206 1)⟩,⟨(R (R Z670 u79 79) u93 93),(R u108 Z2254 108),Z3706,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1081 18),(R (R Z2538 u97 97) u114 114),Z3910,(R u18 Z1081 18)⟩,⟨Z1452,(R Z2881 u55 55),(R Z4063 u93 93),Z1452⟩⟩,⟨⟨Z275,(R (R Z2009 u111 111) u119 119),Z3341,Z275⟩,⟨(R u15 Z786 15),Z2320,Z3791,(R u15 Z786 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2643 u119 119),(R Z3932 u12 12),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u96 Z1539 96),Z2946,(R Z4114 u43 43),(R u96 Z1539 96)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z2055,Z3542,(R (R Z352 u79 79) u87 87)⟩,⟨(R u18 Z891 18),Z2358,Z3833,(R u18 Z891 18)⟩,⟨Z1235,Z2682,Z3959,Z1235⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2998,Z4135,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1829 98),(R Z3200 u61 61),(R u65 Z28 65)⟩,⟨(R u15 Z622 15),(R u98 Z2148 98),Z3641,(R u15 Z622 15)⟩,⟨(R u82 Z998 82),(R Z2458 u44 44),Z3885,(R u82 Z998 82)⟩,⟨(R u27 (R u11 Z1355 11) 27),Z2757,(R Z4020 u87 87),(R u27 (R u11 Z1355 11) 27)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1901 u97 97) u102 102),(R u63 Z3272 63),(R u65 Z221 65)⟩,⟨Z721,(R u108 Z2258 108),Z3741,Z721⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2560 18) 34),Z3916,(R u18 Z1094 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2898,Z4093,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z300,Z2016,Z3464,Z300⟩,⟨(R u96 Z820 96),(R (R Z2326 u111 111) u125 125),Z3803,(R u96 Z820 96)⟩,⟨Z1182,Z2652,(R Z3937 u12 12),Z1182⟩,⟨Z1545,(R (R Z2961 u123 123) u125 125),(R Z4119 u43 43),Z1545⟩⟩,⟨⟨Z404,Z2064,Z3574,Z404⟩,⟨(R u82 Z907 82),Z2365,Z3849,(R u82 Z907 82)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z2696 u114 114),(R Z3986 u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z1746,(R Z3013 u114 114),Z4140,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u108 (R u98 Z1840 98) 108),Z3222,(R u65 Z118 65)⟩,⟨(R u15 Z633 15),(R u108 (R u98 Z2157 98) 108),Z3665,(R u15 Z633 15)⟩,⟨(R u82 Z1011 82),(R (R Z2485 u111 111) u128 128),Z3898,(R u82 Z1011 82)⟩,⟨(R u27 Z1403 27),Z2788,(R Z4053 u93 93),(R u27 Z1403 27)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1922 34),Z3321,(R u65 Z231 65)⟩,⟨(R u15 Z726 15),(R u108 Z2266 108),Z3763,(R u15 Z726 15)⟩,⟨(R u82 Z1113 82),(R (R Z2615 u55 55) u59 59),(R Z3921 u12 12),(R u82 Z1113 82)⟩,⟨Z1500,(R (R Z2909 u119 119) u128 128),Z4105,Z1500⟩⟩,⟨⟨Z310,Z2028,Z3491,Z310⟩,⟨(R u18 (R u1 Z833 1) 18),Z2331,Z3809,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1192,Z2656,(R Z3945 u93 93),Z1192⟩,⟨(R u96 (R u95 Z1635 95) 96),Z2968,(R Z4123 u43 43),(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨(R u65 Z441 65),Z2093,Z3589,(R u65 Z441 65)⟩,⟨(R u27 Z922 27),Z2374,Z3860,(R u27 Z922 27)⟩,⟨(R u18 Z1303 18),Z2706,Z3997,(R u18 Z1303 18)⟩,⟨Z1778,(R (R Z3092 u44 44) u59 59),Z4153,Z1778⟩⟩⟩,⟨⟨⟨Z184,Z1867,(R (R Z3226 u125 125) u128 128),Z184⟩,⟨Z653,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3684,Z653⟩,⟨Z1037,Z2512,Z3906,Z1037⟩,⟨(R u96 Z1437 96),(R (R Z2805 u102 102) u114 114),(R Z4057 u93 93),(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1983 u55 55),Z3333,(R u65 Z238 65)⟩,⟨(R (R u15 Z748 15) u31 31),Z2276,Z3784,(R (R u15 Z748 15) u31 31)⟩,⟨(R u82 Z1121 82),Z2623,(R Z3928 u12 12),(R u82 Z1121 82)⟩,⟨Z1509,(R (R Z2933 u59 59) u61 61),Z4110,Z1509⟩⟩,⟨⟨(R u15 Z320 15),Z2045,Z3536,(R u15 Z320 15)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2341,Z3817,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1225 96),Z2678,Z3952,(R u96 Z1225 96)⟩,⟨(R (R u96 Z1658 96) u128 128),Z2978,Z4129,(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨Z486,Z2106,Z3595,Z486⟩,⟨Z953,(R u63 Z2390 63),Z3873,Z953⟩,⟨(R u82 Z1322 82),Z2732,Z4006,(R u82 Z1322 82)⟩,⟨(R Z1794 u97 97),Z3112,Z4158,(R Z1794 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1826 98),Z3197,Z4167⟩,⟨(R Z612 u75 75),(R u34 Z2122 34),Z3620,(R Z612 u75 75)⟩,⟨(R u18 Z983 18),Z2435,Z3882,(R u18 Z983 18)⟩,⟨Z1337,(R (R Z2752 u119 119) u125 125),Z4014,Z1337⟩⟩,⟨⟨(R u1 Z207 1),Z1894,(R u63 Z3267 63),(R u1 Z207 1)⟩,⟨Z671,(R u108 Z2255 108),Z3735,Z671⟩,⟨(R u18 Z1083 18),(R (R Z2539 u97 97) u114 114),Z3912,(R u18 Z1083 18)⟩,⟨Z1453,(R Z2883 u55 55),(R Z4064 u93 93),Z1453⟩⟩,⟨⟨Z287,(R (R Z2010 u111 111) u119 119),Z3363,Z287⟩,⟨(R u96 Z815 96),(R (R Z2323 u111 111) u125 125),Z3792,(R u96 Z815 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2645 u119 119) u123 123),(R Z3934 u12 12),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u96 Z1540 96),Z2947,(R Z4115 u43 43),(R u96 Z1540 96)⟩⟩,⟨⟨Z353,Z2056,Z3543,Z353⟩,⟨(R u18 (R Z900 u2 2) 18),Z2359,Z3835,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u27 Z1236 27),Z2690,Z3960,(R u27 Z1236 27)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3003,Z4136,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u108 (R u98 Z1836 98) 108),(R Z3201 u61 61),(R u65 Z29 65)⟩,⟨Z626,(R u98 Z2151 98),Z3642,Z626⟩,⟨(R u82 Z1000 82),Z2459,Z3886,(R u82 Z1000 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2778,(R (R Z4023 u43 43) u87 87),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1903 u97 97) u102 102),Z3317,(R u65 Z225 65)⟩,⟨Z722,(R u108 Z2259 108),Z3756,Z722⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2561 18) 34),Z3917,(R u82 Z1103 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2904,Z4101,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z303,Z2019,Z3465,Z303⟩,⟨Z821,(R (R Z2328 u111 111) u125 125),Z3805,Z821⟩,⟨Z1185,Z2653,(R Z3938 u12 12),Z1185⟩,⟨Z1546,(R (R Z2964 u123 123) u125 125),(R Z4120 u43 43),Z1546⟩⟩,⟨⟨Z405,Z2070,Z3575,Z405⟩,⟨(R u82 Z910 82),Z2367,Z3854,(R u82 Z910 82)⟩,⟨(R (R Z1283 u91 91) u93 93),(R Z2697 u114 114),Z3993,(R (R Z1283 u91 91) u93 93)⟩,⟨(R (R Z1768 u3 3) u43 43),(R Z3015 u114 114),Z4141,(R (R Z1768 u3 3) u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1852,Z3223,(R u65 Z126 65)⟩,⟨(R u15 Z634 15),(R u108 (R u98 Z2158 98) 108),Z3670,(R u15 Z634 15)⟩,⟨(R u82 Z1012 82),Z2488,Z3899,(R u82 Z1012 82)⟩,⟨(R (R Z1420 u12 12) u32 32),Z2794,(R (R Z4054 u43 43) u93 93),(R (R Z1420 u12 12) u32 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1958,Z3325,(R u65 Z232 65)⟩,⟨(R u15 (R u11 Z729 11) 15),(R u108 Z2267 108),Z3765,(R u15 (R u11 Z729 11) 15)⟩,⟨(R u82 Z1115 82),(R (R Z2616 u55 55) u59 59),(R (R Z3922 u12 12) u87 87),(R u82 Z1115 82)⟩,⟨Z1506,(R (R Z2910 u119 119) u128 128),Z4106,Z1506⟩⟩,⟨⟨(R u15 Z314 15),Z2042,Z3495,(R u15 Z314 15)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2332,Z3810,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1208 u32 32),Z2657,Z3949,(R Z1208 u32 32)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z2969,Z4124,(R u96 (R u95 Z1637 95) 96)⟩⟩,⟨⟨(R u65 Z449 65),Z2096,Z3591,(R u65 Z449 65)⟩,⟨(R u27 Z926 27),(R Z2376 u102 102),Z3861,(R u27 Z926 27)⟩,⟨(R u18 Z1306 18),(R (R Z2722 u55 55) u61 61),Z3998,(R u18 Z1306 18)⟩,⟨Z1789,(R Z3093 u59 59),Z4154,Z1789⟩⟩⟩,⟨⟨⟨Z186,Z1875,(R (R Z3227 u125 125) u128 128),Z186⟩,⟨(R (R Z665 u79 79) u93 93),(R u108 Z2250 108),Z3686,(R (R Z665 u79 79) u93 93)⟩,⟨Z1038,Z2513,(R Z3907 u43 43),Z1038⟩,⟨(R u96 Z1438 96),Z2859,(R Z4059 u93 93),(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1984 u55 55),Z3335,(R u65 Z239 65)⟩,⟨Z777,(R Z2299 u61 61),Z3786,Z777⟩,⟨Z1130,Z2630,(R (R Z3929 u12 12) u43 43),Z1130⟩,⟨Z1510,(R (R Z2934 u59 59) u61 61),Z4111,Z1510⟩⟩,⟨⟨Z330,Z2046,Z3538,Z330⟩,⟨(R u82 (R u65 Z862 65) 82),Z2343,Z3826,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1226 96),Z2679,Z3955,(R u96 Z1226 96)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2991,Z4131,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z497,Z2109,Z3596,Z497⟩,⟨(R (R Z964 u87 87) u91 91),(R u63 (R u15 Z2392 15) 63),Z3874,(R (R Z964 u87 87) u91 91)⟩,⟨(R u82 Z1323 82),Z2736,Z4007,(R u82 Z1323 82)⟩,⟨(R Z1795 u97 97),(R u108 Z3117 108),Z4160,(R Z1795 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u108 (R u98 Z1827 98) 108),(R Z3198 u61 61),(R u65 Z25 65)⟩,⟨Z618,(R u34 Z2125 34),Z3632,Z618⟩,⟨(R u18 Z985 18),Z2450,Z3883,(R u18 Z985 18)⟩,⟨(R u27 Z1343 27),Z2753,Z4015,(R u27 Z1343 27)⟩⟩,⟨⟨(R u1 Z212 1),Z1898,(R u63 Z3269 63),(R u1 Z212 1)⟩,⟨Z719,(R u108 Z2256 108),Z3738,Z719⟩,⟨(R u18 Z1087 18),(R u34 (R u18 Z2551 18) 34),Z3913,(R u18 Z1087 18)⟩,⟨Z1455,(R Z2884 u55 55),(R Z4081 u43 43),Z1455⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z2011,Z3460,(R (R Z296 u66 66) u102 102)⟩,⟨(R u96 Z817 96),(R Z2324 u111 111),Z3793,(R u96 Z817 96)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2646 u119 119) u123 123),(R Z3935 u12 12),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u96 Z1541 96),(R (R Z2959 u123 123) u125 125),(R Z4116 u43 43),(R u96 Z1541 96)⟩⟩,⟨⟨Z401,Z2057,Z3545,Z401⟩,⟨(R u82 Z901 82),Z2361,Z3837,(R u82 Z901 82)⟩,⟨Z1242,Z2691,(R Z3982 u87 87),Z1242⟩,⟨(R u98 Z1736 98),Z3004,Z4137,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1837 98),Z3220,(R u65 Z31 65)⟩,⟨Z628,(R u98 Z2152 98),Z3644,Z628⟩,⟨(R u82 Z1009 82),(R Z2460 u44 44),(R Z3895 u12 12),(R u82 Z1009 82)⟩,⟨Z1394,Z2779,(R Z4032 u87 87),Z1394⟩⟩,⟨⟨(R u65 Z226 65),(R u34 Z1910 34),Z3318,(R u65 Z226 65)⟩,⟨Z723,(R u108 Z2261 108),Z3758,Z723⟩,⟨(R u82 Z1107 82),Z2594,(R Z3918 u12 12),(R u82 Z1107 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2906 u119 119) u128 128),(R Z4103 u43 43),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z308 15),Z2020,Z3467,(R u15 Z308 15)⟩,⟨(R u96 Z822 96),Z2329,Z3806,(R u96 Z822 96)⟩,⟨Z1186,Z2654,(R Z3939 u12 12),Z1186⟩,⟨(R Z1551 u93 93),Z2965,(R Z4121 u43 43),(R Z1551 u93 93)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2086 u9 9) u43 43),Z3579,(R u65 Z437 65)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2368,Z3858,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1287 u91 91) u93 93),(R Z2699 u114 114),(R Z3995 u43 43),(R (R Z1287 u91 91) u93 93)⟩,⟨(R (R Z1770 u3 3) u43 43),(R Z3017 u114 114),Z4143,(R (R Z1770 u3 3) u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1854,(R (R Z3224 u125 125) u128 128),(R u65 Z127 65)⟩,⟨Z638,(R u98 Z2160 98),Z3680,Z638⟩,⟨Z1023,Z2499,(R Z3902 u93 93),Z1023⟩,⟨(R u96 Z1432 96),(R (R Z2802 u102 102) u114 114),(R Z4055 u93 93),(R u96 Z1432 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1962,Z3327,(R u65 Z233 65)⟩,⟨(R u15 (R u11 Z735 11) 15),(R u108 Z2273 108),Z3773,(R u15 (R u11 Z735 11) 15)⟩,⟨(R u82 Z1119 82),(R (R Z2619 u55 55) u59 59),(R (R Z3924 u12 12) u93 93),(R u82 Z1119 82)⟩,⟨Z1507,(R Z2911 u128 128),Z4108,Z1507⟩⟩,⟨⟨(R u15 Z315 15),Z2043,Z3496,(R u15 Z315 15)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2333,Z3813,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 Z1222 96),Z2670,(R Z3950 u43 43),(R u96 Z1222 96)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z2972,Z4125,(R u96 (R u95 Z1640 95) 96)⟩⟩,⟨⟨(R u65 Z450 65),Z2102,Z3593,(R u65 Z450 65)⟩,⟨(R u27 Z935 27),(R Z2377 u102 102),Z3866,(R u27 Z935 27)⟩,⟨(R u82 Z1316 82),(R (R Z2724 u55 55) u61 61),Z3999,(R u82 Z1316 82)⟩,⟨Z1790,(R (R Z3094 u44 44) u59 59),Z4156,Z1790⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z1877,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z191 u66 66)⟩,⟨(R (R Z667 u79 79) u93 93),(R u108 Z2252 108),Z3688,(R (R Z667 u79 79) u93 93)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2525,Z3908,(R (R Z1070 u87 87) u93 93)⟩,⟨(R u96 Z1439 96),Z2872,(R Z4060 u93 93),(R u96 Z1439 96)⟩⟩,⟨⟨Z244,(R (R Z2005 u111 111) u119 119),Z3337,Z244⟩,⟨(R u15 Z779 15),(R Z2300 u61 61),Z3787,(R u15 Z779 15)⟩,⟨Z1132,(R (R Z2641 u119 119) u123 123),(R Z3930 u12 12),Z1132⟩,⟨(R Z1526 u32 32),(R (R Z2935 u59 59) u61 61),Z4112,(R Z1526 u32 32)⟩⟩,⟨⟨Z333,Z2047,Z3539,Z333⟩,⟨(R u82 (R u65 Z864 65) 82),Z2345,Z3829,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1227,Z2680,Z3956,Z1227⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2992,Z4132,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z498,(R Z2112 u97 97),Z3598,Z498⟩,⟨Z970,(R u63 Z2396 63),Z3875,Z970⟩,⟨(R u82 Z1325 82),(R (R Z2747 u119 119) u125 125),Z4008,(R u82 Z1325 82)⟩,⟨(R Z1796 u97 97),(R (R Z3119 u123 123) u128 128),Z4161,(R Z1796 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1828 98),(R Z3199 u61 61),(R u65 Z26 65)⟩,⟨(R u15 Z621 15),(R u108 (R u98 Z2145 98) 108),Z3633,(R u15 Z621 15)⟩,⟨(R u82 Z997 82),(R Z2456 u44 44),Z3884,(R u82 Z997 82)⟩,⟨(R u27 (R u11 Z1344 11) 27),Z2755,Z4016,(R u27 (R u11 Z1344 11) 27)⟩⟩,⟨⟨Z218,(R (R Z1900 u97 97) u102 102),(R u63 Z3270 63),Z218⟩,⟨Z720,(R u108 Z2257 108),Z3739,Z720⟩,⟨(R u18 Z1089 18),(R u34 (R u18 Z2557 18) 34),Z3914,(R u18 Z1089 18)⟩,⟨Z1464,Z2897,Z4091,Z1464⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),Z2013,Z3462,(R (R Z298 u66 66) u102 102)⟩,⟨(R u96 Z819 96),(R (R Z2325 u111 111) u125 125),Z3800,(R u96 Z819 96)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2647,(R Z3936 u12 12),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u96 Z1542 96),(R (R Z2960 u123 123) u125 125),(R Z4118 u43 43),(R u96 Z1542 96)⟩⟩,⟨⟨Z402,(R Z2059 u102 102),Z3547,Z402⟩,⟨(R u82 Z906 82),Z2362,Z3841,(R u82 Z906 82)⟩,⟨(R u27 Z1248 27),Z2692,(R Z3985 u93 93),(R u27 Z1248 27)⟩,⟨(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z3010,Z4139,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u108 (R u98 Z1839 98) 108),Z3221,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u15 Z632 15),(R u108 (R u98 Z2154 98) 108),Z3651,(R u15 Z632 15)⟩,⟨(R u82 Z1010 82),Z2476,Z3896,(R u82 Z1010 82)⟩,⟨(R u27 Z1398 27),Z2781,(R Z4051 u93 93),(R u27 Z1398 27)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 Z1911 34),Z3319,(R u65 Z227 65)⟩,⟨(R u15 (R u11 Z725 11) 15),(R u108 Z2262 108),Z3762,(R u15 (R u11 Z725 11) 15)⟩,⟨(R u82 Z1109 82),Z2598,(R Z3920 u12 12),(R u82 Z1109 82)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2907 u119 119) u128 128),Z4104,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z309 15),Z2025,Z3488,(R u15 Z309 15)⟩,⟨(R u96 Z823 96),Z2330,Z3808,(R u96 Z823 96)⟩,⟨Z1189,Z2655,Z3942,Z1189⟩,⟨(R u96 (R u95 Z1633 95) 96),Z2966,(R Z4122 u43 43),(R u96 (R u95 Z1633 95) 96)⟩⟩,⟨⟨(R u65 Z440 65),Z2091,Z3581,(R u65 Z440 65)⟩,⟨Z917,Z2371,Z3859,Z917⟩,⟨(R u18 Z1299 18),Z2700,(R Z3996 u43 43),(R u18 Z1299 18)⟩,⟨Z1777,Z3071,Z4151,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1866,(R (R Z3225 u125 125) u128 128),(R u65 Z130 65)⟩,⟨Z651,(R u108 Z2198 108),Z3682,Z651⟩,⟨Z1025,Z2511,Z3904,Z1025⟩,⟨(R u96 Z1433 96),(R (R Z2804 u102 102) u114 114),(R Z4056 u93 93),(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1982 u55 55),Z3328,(R u65 Z237 65)⟩,⟨(R u15 (R u11 Z742 11) 15),(R u108 Z2275 108),Z3774,(R u15 (R u11 Z742 11) 15)⟩,⟨(R u82 Z1120 82),(R (R Z2620 u55 55) u59 59),(R Z3926 u12 12),(R u82 Z1120 82)⟩,⟨Z1508,Z2912,Z4109,Z1508⟩⟩,⟨⟨Z316,Z2044,Z3500,Z316⟩,⟨(R u18 (R u1 Z840 1) 18),Z2339,Z3816,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1223 96),Z2673,Z3951,(R u96 Z1223 96)⟩,⟨(R u96 Z1643 96),Z2977,Z4127,(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z452 65),Z2103,Z3594,(R u65 Z452 65)⟩,⟨(R Z940 u3 3),(R u63 Z2385 63),Z3868,(R Z940 u3 3)⟩,⟨(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),Z4000,(R u82 Z1319 82)⟩,⟨Z1791,(R (R Z3096 u44 44) u59 59),Z4157,Z1791⟩⟩⟩,⟨⟨⟨Z194,Z1892,(R u63 Z3265 63),Z194⟩,⟨(R (R Z668 u79 79) u93 93),(R u108 Z2253 108),Z3697,(R (R Z668 u79 79) u93 93)⟩,⟨(R Z1074 u93 93),(R (R Z2537 u97 97) u114 114),Z3909,(R Z1074 u93 93)⟩,⟨(R Z1444 u91 91),(R Z2880 u55 55),(R Z4061 u93 93),(R Z1444 u91 91)⟩⟩,⟨⟨Z249,(R (R Z2008 u111 111) u119 119),Z3339,Z249⟩,⟨(R u15 Z781 15),(R Z2302 u61 61),Z3789,(R u15 Z781 15)⟩,⟨Z1141,(R (R Z2642 u119 119) u123 123),(R Z3931 u12 12),Z1141⟩,⟨(R u96 Z1538 96),(R (R Z2938 u59 59) u61 61),Z4113,(R u96 Z1538 96)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2054,Z3540,(R (R Z347 u79 79) u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2356,Z3830,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1228 96),Z2681,Z3957,(R u96 Z1228 96)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2997,Z4133,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R Z509 u66 66),(R Z2114 u97 97),Z3603,(R Z509 u66 66)⟩,⟨(R u18 Z972 18),(R u63 (R u15 Z2398 15) 63),Z3880,(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),Z4010,(R u82 Z1329 82)⟩,⟨(R u34 Z1800 34),Z3177,Z4163,(R u34 Z1800 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

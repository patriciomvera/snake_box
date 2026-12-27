import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 86871887822876) (lf 90119) (lf 90119)) (lf 56628540153895) (lf 119860459298954) (lf 132506990543024)) (node (node (lf 711647915559436422) (lf 15704899690) (lf 711647915559436422) (lf 711647915559436422)) (lf 3288670225) (lf 120410953375891) (lf 3195139)) (node (node (lf 118209782210711) (lf 16108003440) (lf 118209782210711) (lf 118209782210711)) (lf 12416639143) (lf 53332555817037) (lf 3227973)) (node (lf 18144022454295) (lf 102266796621982) (lf 1044962122311188646) (lf 3375473))) (node (node (node (lf 2617434119) (lf 136349911810076) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 5436432455) (lf 134156727894194)) (node (node (lf 5570224147) (lf 12482797626) (lf 5570224147) (lf 5570224147)) (lf 32439150206995) (lf 14295916693) (lf 3490073)) (node (lf 1269787) (lf 8120639513) (lf 6376054815) (lf 3539279)) (node (lf 2214846493) (lf 696397) (lf 136904835915977) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 136350046027806) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 7583965201) (lf 136905641074869)) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (lf 8929061901273753084066) (lf 53332287348821) (lf 3162407)) (node (lf 87421711769747) (lf 1414163272303001626) (lf 15101198496) (lf 3244381)) (node (lf 123705863954589) (lf 118210990497927) (lf 130307900137643) (lf 11678122000))) (node (node (node (lf 7453250302387237781643) (lf 15704809578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685025453) (lf 63227757764691) (lf 1999084)) (node (node (lf 47830836371463) (lf 128657491050586) (lf 47830836371463) (lf 47830836371463)) (lf 16443154611) (lf 51133398278219) (lf 3522871)) (node (lf 8043618172539877081226) (lf 4094009373) (lf 1941733) (lf 3539303)) (node (lf 1400995) (lf 15638077641) (lf 15906726061) (lf 10200834072)))) (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 6241755211) (lf 64329148555347)) (node (node (lf 114908697059469) (lf 102266795671606) (lf 114908697059469) (lf 114908697059469)) (lf 97318524526737) (lf 981902380739747986) (lf 3293443)) (node (node (lf 31338296188951) (lf 16644874360) (lf 31338296188951) (lf 31338296188951)) (lf 12282290327) (lf 53332555767837) (lf 3162439)) (node (lf 10551681742394114621454) (lf 3825606689) (lf 66528037642343) (lf 3359091))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 1504253957957566534) (lf 66528306159701)) (node (node (lf 10403094675) (lf 12483076154) (lf 10403094675) (lf 10403094675)) (lf 63225878470707) (lf 48934106587207) (lf 3359007)) (node (lf 50029859676187) (lf 136901614297241) (lf 53332555800609) (lf 3342675)) (node (lf 53328528793625) (lf 1745101) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (lf 6862972516324592599178) (lf 132506252353741) (lf 66528306077785)) (node (node (lf 954862087250813074) (lf 123159664394326) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 66526963769431) (lf 3162411)) (node (lf 120407060603027) (lf 12685107371) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 88521223381137) (lf 126457260597382) (lf 1062978719843958954) (lf 117657408552976))) (node (node (node (lf 112710479126669) (lf 16241680498) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 50033618214931) (lf 16376496316)) (node (node (lf 84023517546404981246148614) (lf 15033213024) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443220149) (lf 12765570287955625001034) (lf 3506491)) (node (lf 103914654638235) (lf 103916399599773) (lf 57731273482279) (lf 3309929)) (node (lf 434221) (lf 1663051) (lf 15906480301) (lf 102264782405656)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (lf 127005338427527) (lf 7315628109) (lf 1666395641519816754)) (node (node (lf 7674638247921714299016) (lf 123157516910646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 5973385299) (lf 3482023)) (node (node (lf 84122774184073) (lf 136354877866086) (lf 84122774184073) (lf 84122774184073)) (lf 3825655849) (lf 6510338139) (lf 3424585)) (node (lf 10551960965571011592206) (lf 1441222253529661472) (lf 66528037642313) (lf 3539315))) (node (node (node (lf 13356032135) (lf 119857371365406) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 1504253957554880526) (lf 13724918087123332661300)) (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3490079)) (node (lf 50029859659795) (lf 1116994424628740264) (lf 106390194929471084095537184) (lf 3490135)) (node (lf 2214830105) (lf 5839069255) (lf 1925227) (lf 3473791))) (node (node (node (lf 10403029131) (lf 14362632278) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 123709085524113) (lf 13872528070710125068344)) (node (node (lf 17044108140551) (lf 128657222615126) (lf 17044108140551) (lf 17044108140551)) (lf 4094107701) (lf 66526963769429) (lf 3211569)) (node (lf 120407194820755) (lf 12550824107) (lf 1089997568963535010) (lf 3162467)) (node (lf 725166411895472272) (lf 7047028807) (lf 62129722712109) (lf 15369109520))) (node (node (node (lf 17043571204103) (lf 12483674170) (lf 17043571204103) (lf 17043571204103)) (lf 11879702671) (lf 102158438002440724053245970) (lf 8658034801)) (node (node (lf 100615985504407) (lf 131956428636256) (lf 100615985504407) (lf 100615985504407)) (lf 31339772796951) (lf 120410684874907) (lf 3375425)) (node (lf 103914654638229) (lf 12684992669) (lf 1612345848116068390) (lf 3457387)) (node (lf 1417385) (lf 6107521035) (lf 62129454063665) (lf 123155503644696)))) (node (node (node (node (lf 1006706695) (lf 126454307012636) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 15906513101) (lf 134706483716275)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (lf 1080961229026328744) (lf 7852466261) (lf 3277077)) (node (node (lf 828750302635278484) (lf 133057014022256) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136281) (lf 6376087639) (lf 3408207)) (node (lf 720663361889681550) (lf 680003) (lf 108807751488355205353373736) (lf 3342709))) (node (node (node (lf 92918464454791) (lf 126454441230366) (lf 92918464454791) (lf 92918464454791)) (lf 58827831877675) (lf 6510223433) (lf 16443662549)) (node (node (lf 14161436819) (lf 14630469699) (lf 14161436819) (lf 14161436819)) (lf 133602810945683) (lf 118211594469526) (lf 3227941)) (node (lf 50031738707987) (lf 33539064422427) (lf 15101198496) (lf 3391835)) (node (lf 6509830169) (lf 5839052807) (lf 1630362445917470762) (lf 85771570872336))) (node (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 1008921229187940496) (lf 136905574121656)) (node (node (lf 30238650327059) (lf 123159932829786) (lf 30238650327059) (lf 30238650327059)) (lf 7852171285) (lf 66526963769369) (lf 3408183)) (node (lf 120409073868939) (lf 4094124085) (lf 893029) (lf 3359079)) (node (lf 352291) (lf 99135754527527676485877768) (lf 16175177963) (lf 133050571571216))) (node (node (node (lf 87420906365067) (lf 15033811040) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 118211795902611) (lf 1056881)) (node (node (lf 118209782161559) (lf 15436914790) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501828646) (lf 14698496154) (lf 3522881)) (node (lf 846764701413228684) (lf 1532063) (lf 128108608413863) (lf 3244397)) (node (lf 1876141) (lf 120410282221707) (lf 13577380161131920359472) (lf 128653061865496))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 128656552321162) (lf 132506722107568)) (node (node (lf 1187857) (lf 16107552880) (lf 1187857) (lf 1187857)) (lf 7583703081) (lf 133605092909203) (lf 3227907)) (node (node (lf 118209782145159) (lf 16241279077) (lf 118209782145159) (lf 118209782145159)) (lf 101717107859607) (lf 53332555816989) (lf 3260741)) (node (lf 18144022454287) (lf 4094107697) (lf 127558852591782) (lf 3457393))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 5436432399) (lf 134156727763122)) (node (node (lf 3422773267) (lf 117660227125306) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 16443416725) (lf 3244315)) (node (lf 17044376608787) (lf 136901614297269) (lf 778271) (lf 3162451)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 900812294115631238) (lf 1425443) (lf 900812294115631238) (lf 900812294115631238)) (lf 102815948431499) (lf 62128917192781) (lf 16443416757)) (node (node (lf 117108257235091) (lf 16241279043) (lf 117108257235091) (lf 117108257235091)) (lf 8929043885775664726162) (lf 66526426882133) (lf 3211559)) (node (lf 87421711769739) (lf 1414163272302936090) (lf 1859683) (lf 3342685)) (node (lf 88521357598865) (lf 127007083520135) (lf 129758144512202) (lf 100065222246416))) (node (node (node (lf 86321394720907) (lf 16107044899) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 63228026200147) (lf 16376496316)) (node (node (lf 47832447049751) (lf 131956025983066) (lf 47832447049751) (lf 47832447049751)) (lf 12685090997) (lf 51133398278171) (lf 3359035)) (node (lf 1286173) (lf 11658617006051033448476) (lf 2007269) (lf 3211625)) (node (lf 1466531) (lf 14027399305) (lf 16175177933) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 7315497035) (lf 64329148555315)) (node (node (lf 114908697043081) (lf 12214362166) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849709) (lf 1089988771796639890) (lf 3326211)) (node (node (lf 48932092846101) (lf 128658296356966) (lf 48932092846101) (lf 48932092846101)) (lf 828762948696850582) (lf 53332555702301) (lf 3211591)) (node (lf 10551960966121102983190) (lf 1441184869865881632) (lf 62129454243913) (lf 3391859))) (node (node (node (lf 13355835527) (lf 102265185058846) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 12322848423588385046542) (lf 66528306159669)) (node (node (lf 12013707411) (lf 15369453626) (lf 12013707411) (lf 12013707411)) (lf 63225610002451) (lf 48934106488855) (lf 3408159)) (node (lf 50029725442067) (lf 136901614280857) (lf 53332555735073) (lf 3359063)) (node (lf 2214846481) (lf 1876181) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 123709085556881) (lf 66527500640313)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639475) (lf 53332287348761) (lf 3195179)) (node (lf 102814874558603) (lf 12685107355) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 123705863938201) (lf 1646665) (lf 129207784521898) (lf 119856431841296))) (node (node (node (lf 918828891648401546) (lf 16643981347) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 63227757748243) (lf 16376496316)) (node (node (lf 87421443301523) (lf 15369764960) (lf 87421443301523) (lf 87421443301523)) (lf 16443154581) (lf 12765570287955625000986) (lf 3522875)) (node (lf 86322065875085) (lf 12685107373) (lf 57731273252903) (lf 3342697)) (node (lf 10773348927599370633250) (lf 6107537483) (lf 8855504637150434525356) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 14027432139) (lf 1666395641519685682)) (node (node (lf 7674638256168252850316) (lf 12214640694) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 6241820755) (lf 3514795)) (node (node (lf 101715631349911) (lf 131957099724906) (lf 101715631349911) (lf 101715631349911)) (lf 3825655833) (lf 6510338135) (lf 3162443)) (node (lf 88521357615255) (lf 1441222253261226016) (lf 66528037642281) (lf 3178869))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 1712209) (lf 16712114419)) (node (node (lf 14161207443) (lf 133053390143546) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 12617996333166656798742) (lf 3522847)) (node (lf 32437673615371) (lf 1531963) (lf 106390194929471084095471648) (lf 3539287)) (node (lf 2214830097) (lf 6912811079) (lf 59930565173291) (lf 3506559))) (node (node (node (lf 13624254603) (lf 14630469667) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 132505178546321) (lf 13872528070709319761976)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 3825639445) (lf 53332287332377) (lf 3277107)) (node (lf 120407194820747) (lf 12550758555) (lf 1089999767986790562) (lf 3260771)) (node (lf 1008894837821505680) (lf 5973352521) (lf 59930564993069) (lf 126453501706256))) (node (node (node (lf 2080514063) (lf 1425475) (lf 2080514063) (lf 2080514063)) (lf 11745452199) (lf 102158438020455122562727954) (lf 8658034785)) (node (node (lf 118208171548823) (lf 133055940280416) (lf 118208171548823) (lf 118208171548823)) (lf 31339772698647) (lf 14698561738) (lf 3440961)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 1612345298024710182) (lf 3506539)) (node (lf 1482921) (lf 7181262859) (lf 13577380161132188991568) (lf 10201374744)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 14027432077) (lf 134706483585203)) (node (node (lf 5570207763) (lf 131953610063926) (lf 5570207763) (lf 5570207763)) (lf 1466419) (lf 5973385237) (lf 3162391)) (node (node (lf 828746454143238280) (lf 136355548954736) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825639449) (lf 778331) (lf 3440975)) (node (lf 1318945) (lf 811075) (lf 136905372803303) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 128653464518686) (lf 110510650499207) (lf 110510650499207)) (lf 58827831861259) (lf 7583965257) (lf 16443662517)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 14430126230) (lf 3260709)) (node (lf 50031738707979) (lf 32439015923739) (lf 1843360) (lf 3440987)) (node (lf 6509830161) (lf 6912794631) (lf 1630362445917274154) (lf 86871082516496))) (node (node (node (lf 11476885643) (lf 15435874339) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 1080978823225868432) (lf 16712106168)) (node (node (lf 47830836371475) (lf 14630559834) (lf 47830836371475) (lf 47830836371475)) (lf 93091568025198314593337364) (lf 66526426767385) (lf 3424567)) (node (lf 6862900449933387776138) (lf 4094124077) (lf 958565) (lf 3424615)) (node (lf 417827) (lf 14027399367) (lf 132507057873101) (lf 136349106503696))) (node (node (node (lf 96216999387275) (lf 1425509) (lf 96216999387275) (lf 96216999387275)) (lf 3288702993) (lf 133605361361107) (lf 1056865)) (node (node (lf 118208171532435) (lf 15704342629) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501828630) (lf 120410617757850) (lf 3547567)) (node (lf 846763051944411276) (lf 1499311) (lf 127558852821190) (lf 3309933)) (node (lf 1876149) (lf 129206375243915) (lf 132507057856721) (lf 131951596797976))))) (node (node (node (node (node (lf 286739) (lf 10940022812) (lf 286739) (lf 286739)) (lf 10846928731713944436742) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 26939175854089) (lf 16241770610) (lf 26939175854089) (lf 26939175854089)) (lf 7583703057) (lf 133605361344659) (lf 3260675)) (node (node (lf 6715326495144419672198) (lf 16242221170) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388647) (lf 51133398294557) (lf 3293509)) (node (lf 18144022421519) (lf 4094107681) (lf 127008761233574) (lf 3482023))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (lf 7046897705) (lf 5436399631) (lf 133605831098546)) (node (node (lf 5570256915) (lf 119859250413626) (lf 5570256915) (lf 5570256915)) (lf 63225475784723) (lf 134154714497172) (lf 3293467)) (node (lf 17044376608779) (lf 101717107875993) (lf 1843297) (lf 3277139)) (node (lf 18144022437905) (lf 1679561) (lf 136905372803273) (lf 3219847))) (node (node (node (lf 1138699) (lf 1425571) (lf 1138699) (lf 1138699)) (lf 129204227498123) (lf 62128917192777) (lf 9150688575524852891828)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 8929061900174174208146) (lf 48934106603545) (lf 3260711)) (node (lf 120407194837147) (lf 1414162721943142426) (lf 63229100089443) (lf 3318163)) (node (lf 123705863954585) (lf 127008023044231) (lf 129758144512170) (lf 102264245534736))) (node (node (node (lf 95118293049483) (lf 16107462768) (lf 95118293049483) (lf 95118293049483)) (lf 12684992653) (lf 63227623530515) (lf 1999036)) (node (node (lf 47832446984199) (lf 133055537627226) (lf 47832446984199) (lf 47832446984199)) (lf 12416622741) (lf 51133398212635) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 1892455) (lf 3228009)) (node (lf 1859747) (lf 15638012041) (lf 16175177901) (lf 11678187544)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 6241787981) (lf 64329148424243)) (node (node (lf 6493974569610265067656) (lf 117659958689846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 1089990970819895442) (lf 3350935)) (node (node (lf 84626873552489231146975240) (lf 131956831289446) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1515577) (lf 12839352759550854397980) (lf 3293511)) (node (lf 10551960966121102983182) (lf 1441222253529727024) (lf 66527500755017) (lf 3424627))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 1504253957957566478) (lf 66528305913909)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 63225878437907) (lf 12617996333166656897094) (lf 3440927)) (node (lf 50031738724379) (lf 136901614182553) (lf 53332287299617) (lf 3424599)) (node (lf 53328528793617) (lf 125358554317000) (lf 9150634525732254580904) (lf 3408255))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 132505178579089) (lf 13872528070710125199448)) (node (node (lf 1237015) (lf 15369683030) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 66526426882121) (lf 3244331)) (node (lf 120407060603019) (lf 103916399648939) (lf 133606435250403) (lf 3514795)) (node (lf 123705863938193) (lf 5436416071) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 11879702699) (lf 63228026183699) (lf 1056863)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 12765570287955624935450) (lf 3277117)) (node (lf 103914386186389) (lf 12685107357) (lf 1612345848116297798) (lf 3391851)) (node (lf 1384611) (lf 7181279307) (lf 1974385) (lf 117657945423896)))) (node (node (node (node (lf 89070240874630) (lf 10469810204) (lf 89070240874630) (lf 89070240874630)) (lf 6715398561535624495238) (lf 15906480331) (lf 1666395090623021106)) (node (node (lf 7674638256168252850312) (lf 15369420854) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 7852433491) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 133056611369066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639543) (lf 794719) (lf 3244363)) (node (lf 10805829787) (lf 581699) (lf 108807456308923179341512744) (lf 3277173))) (node (node (node (lf 40133852274697) (lf 10604027934) (lf 40133852274697) (lf 40133852274697)) (lf 15637749897) (lf 6510223437) (lf 136905641320661)) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 12617996332616565440534) (lf 3178789)) (node (lf 50029859659787) (lf 33539064487979) (lf 106390194929471083827036192) (lf 3211609)) (node (lf 6509830173) (lf 56630687899719) (lf 58830516477995) (lf 3539327))) (node (node (node (lf 10403045515) (lf 14631067738) (lf 10403045515) (lf 10403045515)) (lf 3288702989) (lf 132506252353681) (lf 136905641238713)) (node (node (lf 47830836387863) (lf 133055269191766) (lf 47830836387863) (lf 47830836387863)) (lf 7852204085) (lf 66526963769417) (lf 3391797)) (node (lf 120409073901723) (lf 846779546229620890) (lf 827491) (lf 3309923)) (node (lf 1008894837821472912) (lf 7047094345) (lf 13429720636300764741676) (lf 128652524994576))) (node (node (node (lf 2080497675) (lf 14362722390) (lf 2080497675) (lf 2080497675)) (lf 11745452175) (lf 120410953392339) (lf 1056889)) (node (node (lf 100615582834823) (lf 136354475212896) (lf 100615582834823) (lf 100615582834823)) (lf 30239992635415) (lf 120410617757850) (lf 3473729)) (node (lf 720662262378037388) (lf 1532087) (lf 128108608643271) (lf 3539307)) (node (lf 1876137) (lf 99740291233316286277107722) (lf 13577380161132188991536) (lf 15369175064)))) (node (node (node (node (lf 2617368583) (lf 131951865233436) (lf 2617368583) (lf 2617368583)) (lf 2751782921) (lf 15906480269) (lf 133605898215603)) (node (node (lf 1812127763) (lf 133053121708086) (lf 1812127763) (lf 1812127763)) (lf 32439284441139) (lf 7852499029) (lf 3211543)) (node (node (lf 828750302635278472) (lf 136355683172466) (lf 828750302635278472) (lf 828750302635278472)) (lf 8120639541) (lf 6376087583) (lf 3457359)) (node (lf 18144022470681) (lf 630857) (lf 132506789404873) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 131951999451166) (lf 92919001325703) (lf 92919001325703)) (lf 10994520700901422022666) (lf 7584096337) (lf 16712114389)) (node (node (lf 46732801122323) (lf 15435874371) (lf 46732801122323) (lf 46732801122323)) (lf 133603213598867) (lf 14430027926) (lf 3309861)) (node (lf 85231410240267290920763402) (lf 11584825526706189451290) (lf 15101198496) (lf 3490139)) (node (lf 88521357631641) (lf 98531217821732469624815622) (lf 1630361895557480490) (lf 9663963152))) (node (node (node (lf 13624369291) (lf 15436374118) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 1728595) (lf 16712007864)) (node (node (lf 47832446984211) (lf 15369715802) (lf 47832446984211) (lf 47832446984211)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3473719)) (node (lf 8043618172539944263826) (lf 4094124061) (lf 1876195) (lf 3457383)) (node (lf 811043) (lf 15638012103) (lf 132507057873069) (lf 85772107743256))) (node (node (node (lf 87420906365063) (lf 1876142) (lf 87420906365063) (lf 87420906365063)) (lf 7583703085) (lf 133604958691475) (lf 3162371)) (node (node (lf 118209782145171) (lf 15705350250) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501730326) (lf 120410617757850) (lf 3178821)) (node (lf 846764701413179532) (lf 1499295) (lf 127558852821158) (lf 3342701)) (node (lf 1026919682631073954) (lf 129207314768011) (lf 132506990739664) (lf 133051108442136))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678220316) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10847144904496058220550) (lf 5436448843) (lf 1990771)) (node (node (lf 26940249612303) (lf 16644423800) (lf 26940249612303) (lf 26940249612303)) (lf 11216124826914660876304) (lf 1089990970954121427) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 16643981413) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388631) (lf 51133398229021) (lf 3342661)) (node (lf 17044242358287) (lf 4094042145) (lf 1908841) (lf 3506545))) (node (node (node (lf 13355786375) (lf 11678236702) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 5033746447) (lf 2007157)) (node (node (lf 5570453523) (lf 123157785346106) (lf 5570453523) (lf 5570453523)) (lf 32439284424723) (lf 1761367) (lf 3522845)) (node (lf 32437673631771) (lf 136901614297257) (lf 53332555800657) (lf 3293523)) (node (lf 2214846489) (lf 1745097) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 1812062219) (lf 12214255651) (lf 1812062219) (lf 1812062219)) (lf 129204361715851) (lf 62128917192721) (lf 2039929)) (node (node (lf 117108525703317) (lf 119861129461846) (lf 117108525703317) (lf 117108525703317)) (lf 8929061901273685835922) (lf 53332287348809) (lf 3309863)) (node (lf 102814874558611) (lf 12685107379) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 123705863954577) (lf 117661167575174) (lf 129758144315562) (lf 9664225296))) (node (node (node (lf 95118293082253) (lf 16241279011) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 63228026216531) (lf 1933500)) (node (node (lf 84023517438318590189256710) (lf 136354072559706) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16443187381) (lf 50033349713947) (lf 3440955)) (node (lf 85837127663781805736280076) (lf 12685107381) (lf 57731273482311) (lf 3260777)) (node (lf 434217) (lf 1044949476249747592) (lf 132507057627309) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 117658213859356) (lf 1204363) (lf 1204363)) (lf 127005875364007) (lf 7315529805) (lf 1666395641519816786)) (node (node (lf 7674566190327676371080) (lf 119858981978166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 1744981) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 133056342933606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655861) (lf 12839366271999003951132) (lf 3342663)) (node (lf 10551960966121102950414) (lf 1441222253529727008) (lf 66527500754985) (lf 3473779))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 1504253957957533710) (lf 13724904574675183108148)) (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 92487031301390908245950482) (lf 103366625961301253300994070) (lf 3473695)) (node (lf 32437673615379) (lf 833265998702641304) (lf 106390194929471084095537232) (lf 3473751)) (node (lf 6509830175) (lf 1630279) (lf 9150666052578913616040) (lf 3441023))) (node (node (node (lf 5033385995) (lf 14362001443) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 132506252353737) (lf 13872528070710125199416)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 7852171315) (lf 66526426882073) (lf 3309867)) (node (lf 120409073885339) (lf 103916399583387) (lf 1053968771944571042) (lf 3539297)) (node (lf 123705863905425) (lf 5973286983) (lf 62129722712141) (lf 9664503824))) (node (node (node (lf 17043571204107) (lf 12215238710) (lf 17043571204107) (lf 17043571204107)) (lf 11879702695) (lf 102157552558725185994768402) (lf 25636634718)) (node (node (lf 87421443301511) (lf 128657893703776) (lf 87421443301511) (lf 87421443301511)) (lf 31339772796967) (lf 12765570287405265141786) (lf 3350935)) (node (lf 103914386186381) (lf 12685058205) (lf 1612345848116297766) (lf 3441003)) (node (lf 1417379) (lf 7181393995) (lf 62129722695761) (lf 119856968712216)))) (node (node (node (node (lf 1105927) (lf 15369207836) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 13758980237) (lf 134706483716307)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 6241853525) (lf 3383707)) (node (node (lf 720660063086346376) (lf 136355146301546) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136297) (lf 6510338079) (lf 3359055)) (node (lf 10805829783) (lf 614467) (lf 108807751456828358694338600) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 15369224222) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 7583965261) (lf 136905641320629)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 133603213615283) (lf 14430126278) (lf 3195173)) (node (lf 50031738740763) (lf 33539064487963) (lf 1843408) (lf 3359067)) (node (lf 2214797329) (lf 6912925767) (lf 1630362445917470794) (lf 83572547584016))) (node (node (node (lf 11476787339) (lf 15033172003) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 1080987069898653896) (lf 16712106216)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 7852236853) (lf 53332287234073) (lf 3359031)) (node (lf 120409073868947) (lf 1548349) (lf 860261) (lf 3342691)) (node (lf 319523) (lf 7047159881) (lf 13429734148748914294828) (lf 131951059927056))) (node (node (node (lf 2080497671) (lf 14631157850) (lf 2080497671) (lf 2080497671)) (lf 792729753094504590) (lf 133605092925651) (lf 8657969249)) (node (node (lf 118207768879239) (lf 15435874405) (lf 118207768879239) (lf 118207768879239)) (lf 11437233557518980268054) (lf 14698561690) (lf 3506497)) (node (lf 846764701413228692) (lf 1532079) (lf 128108608643239) (lf 3178861)) (node (lf 1482925) (lf 129207314784459) (lf 13577380161132188794928) (lf 126454038577176)))) (node (node (node (node (lf 4764852231) (lf 133051376877596) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 1062963875027697804) (lf 134156727894226)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 63225610018867) (lf 16443416787) (lf 3375385)) (node (lf 828750302635262088) (lf 8120639529) (lf 778327) (lf 3490127)) (node (lf 18144022470673) (lf 696393) (lf 132506789404841) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 133051511095326) (lf 92919001391241) (lf 92919001391241)) (lf 10994736873683535806474) (lf 6510223377) (lf 16712114357)) (node (node (lf 10182981059645284720658) (lf 15704342595) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 6863008549520194945170) (lf 118211594469526) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 1414163272303001642) (lf 15101198496) (lf 3178845)) (node (lf 88521357631633) (lf 127008023060679) (lf 130307900334283) (lf 10939924496))) (node (node (node (lf 13624500363) (lf 15704342563) (lf 13624500363) (lf 13624500363)) (lf 15906218155) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 30238650327047) (lf 126458467762266) (lf 30238650327047) (lf 30238650327047)) (lf 12685058227) (lf 1794139) (lf 3506487)) (node (lf 8043618172539944263818) (lf 4094074909) (lf 1908965) (lf 3506535)) (node (lf 1368227) (lf 13490512009) (lf 15906726093) (lf 86871619387416))) (node (node (node (lf 96216999387271) (lf 15436464230) (lf 96216999387271) (lf 96216999387271)) (lf 62125695672337) (lf 133605361377491) (lf 3187075)) (node (node (lf 118208171532423) (lf 16107044965) (lf 118208171532423) (lf 118208171532423)) (lf 1396146124410372118) (lf 53332555817045) (lf 3195205)) (node (lf 1302559) (lf 1433759) (lf 1044962122311188646) (lf 3285391)) (node (lf 1368103) (lf 128657491853515) (lf 132506990739632) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0248fc5590ba9 0x14542144921850a 0xe6c2b64923887a 0x7742b74925872a) (w 0x24842fc492783ae 0x1aa63d586a89253 0x24b60c5892b8de2 0x24be476858911e9)) (q (w 0x62a498c7ab0de1 0x1a5437c4933826e 0xe4c34986f68df3 0x1e843cf49358d62) (w 0xe4a49cc6f3126f 0x4dc453493b850a 0x24fe2a6857a927b 0x1d263cf87a10e91))) (q (q (w 0x1e7e0d785170a69 0x1d1a4a0c5890c99 0x1ea433749438d52 0x1eac3d446978d2e) (w 0x251e3378747128b 0x1eac37149498a6a 0x252e0dd85348dc7 0x15cc4a6c6910eb9)) (q (w 0x25164a2879c929f 0x8ac2d749518cde 0x25563d5878092a7 0x1de24abc6950d65) (w 0x175435c89598f36 0x17544ac870092b7 0x1ecc33745d58746 0x19bc34a87b492b3)))) (q (q (q (w 0xd7440e46b38d66 0xe3c1ae881092bb 0x258607b84bc92bf 0x6bc4b1c1370319) (w 0x24a62c4892892cb 0x259e0d781ab0f99 0x229c45a84c91291 0x192c2fc49699146)) (q (w 0x1e041c9853512d7 0x524b6c6f10e8e 0xbe24b7c1e3057a 0xf6c25e4971862a) (w 0x1d664aa875892e7 0xafa4aac3db0791 0x97c331497585ba 0x1b8c378497784ba))) (q (q (w 0x25ee2ec85fc92f3 0x195a4bec5d90b85 0x1d343a5497f8b4a 0x260e3c2871c9303) (w 0x1fc24c2c67b1065 0x1d3438f49878cf6 0x1a3e34786da8e3f 0x5236dc5191061)) (q (w 0x1cda4c4c149029a 0x1e9c37247378f56 0x262e33d88a68dcb 0x22924c6c67b11b1) (w 0x524c4c84d1312 0x51c0a5885590aa 0x524c4c989029e 0x213400a485990b2))))) (q (q (q (q (w 0x1a643bf86ba909b 0x1c1a05fc0bf03d6 0x1a6635f83a30d1a 0x5724c7c7af0cdd) (w 0x20ba0aec15f001e 0x1b5a0afc5230a3e 0x264637886d78f56 0x158c330499385fa)) (q (w 0x1e8439649958ac2 0x1caa4ccc6ad132f 0x26763ce899b8f56 0x524cfc68f0d59) (w 0xc5446b48499092 0x132444f49a1911a 0x1d1a4d1c891111a 0x1a4c35849a59336))) (q (q (w 0x269e498872a8d27 0x26a6448831511e9 0x1aec15886870da5 0x233442881fc8563) (w 0x214637e83a28d0f 0x1a360f5868d0d7d 0x196a35fc0b309ed 0x144c45148cd8c66)) (q (w 0x120425d49ab914e 0x256e4ad81ea935b 0x17124d7c6330c41 0x1eac38b49b18a9a) (w 0x1ce24dac7471367 0x19d442049b78f4e 0x26ee22485369373 0x197431e85a5075a)))) (q (q (q (w 0x19d446b49bd8cb6 0x27063198656937f 0x10bc4e1c9830d5d 0x19c433b88f4938b) (w 0x27262f18600938f 0x272e33d867511e9 0x2736104859f0b05 0x209a4e7c7a10e35)) (q (w 0x1b6c41749d18a46 0x148428e88c68db7 0x24c43d446db8db6 0x2062498c66f0722) (w 0x22ca4e9c8ad06ba 0x21024eac81f06ba 0x24d40c749d78a46 0x27664228014926b))) (q (q (w 0x20fc4edc5451075 0x277e2a288ee93bb 0x2786409812911b1 0x12ea4aac9550c05) (w 0x8ac30149e388f2 0xf842d649e5844e 0x20624f3c6010bfe 0x27a64568839024e)) (q (w 0x1ac43d9c74d0f65 0x27ae359818e8d63 0x271c47886731235 0x157c2b18658938f) (w 0x27be348878293db 0x27c643a84c9110d 0x27ce12e82670b8d 0x1e324fac5231065)))))) (q (q (q (q (q (w 0x1b9e37389f78f42 0xcc23c4c7ab0f11 0xa5a198c1f103ee 0x1e9c36c4297845a) (w 0x8cc1f349f98f16 0x3fc07d801487cf 0xe3c4bc834093f7 0x27fe3d1867c93fb)) (q (w 0x28060f580070d6a 0x1e2a501c6290ca1 0x14544fa478b8f4e 0x281618a891693eb) (w 0x19f633f867d000d 0xe3a33fc15110b1 0xc543ff4a0786ae 0xc544374a098626))) (q (q (w 0x12e61d784b89417 0x154234ac6950dd5 0x172a2a8c1e50aba 0xbe2506c05b00ba) (w 0x27e43094a0f8ad2 0x18041f084589423 0x1642e54a138bfe 0xc541c9405780ae)) (q (w 0x285e2ec85c4942b 0x1982348c6910de9 0xd744fe46f58c4e 0x1a443c149fd8cda) (w 0x189c1ab86648d23 0x286e2ec86609433 0xbea50ec2a90c29 0x287e1c789919322)))) (q (q (q (w 0x288630785cd0de9 0x13da511c6270cc9 0x1e143b84a2582ae 0x199c17486608ee3) (w 0x28a61548340944f 0x122a3b6c7a70ed9 0x1e843b74a2b893e 0x1e3630785b70f1a)) (q (w 0x16da516c59d0bf9 0x1e8c3914a2f8b9a 0x1c4a518c6fd0e47 0x19b449d47138f46) (w 0x28ce31e86649277 0x13f251ac9211105 0x1e843ad44fd88fe 0x28e605784ba946f))) (q (q (w 0x16b251dc3e10a6d 0x16b62fe8601045e 0xeb251ec26106e5 0x14dc25e841307b6) (w 0x290616f8372947f 0x14ea510ca210b6d 0x189c32b4a43832e 0x1972523c587148b)) (q (w 0x16aa524c30d0b0e 0x292e32b865b0466 0x52526c7710b75 0x27fc37e47e38fc6) (w 0x28024ffc3a3000e 0x52527c29d054e 0x113c1d641ed83da 0x1a6634c81ea94a3))))) (q (q (q (q (w 0x199a302c2790c09 0x147c43a4a5386ae 0x295e34a834094ab 0x296643a851910ed) (w 0x296e43783130fc9 0x21e22a7c55d0a9d 0x1d343c34a5d8a2a 0x297e23f84ba8f0f)) (q (w 0x13da530c3f709f1 0x8cc32d4a6388f6 0xac40f54a658cae 0x148406a818a8563) (w 0x29a63d386aa94cf 0x251633789450ca1 0x1eb2535c9470a61 0x19bc2748a6d936e))) (q (q (w 0xfac1f889fe94df 0xf841ed858294e3 0x29d62a6861e94e7 0x13dc279805d0805) (w 0xbec4cf818e94ef 0xb8c13381fc94f3 0x29ee32d8a650cc2 0x14dc29d81cd08b5)) (q (w 0x185253ec3a9074e 0x193253fc5bd0676 0x15ec30f85870c4e 0x10b44da852e9503) (w 0x166c30149b5887a 0x12cc4d285349507 0x1ce65348738950b 0x29a6234845f13fd)))) (q (q (q (w 0x1e14543c7b10cdd 0x180a3aec75d1513 0x194c13c8a8b8b0e 0x2942546c3210726) (w 0x4a42764a518892 0x250c29a4a8f87de 0x250e039843f031a 0x1002548c1270315)) (q (w 0x632549c3ad08ea 0x170a358c66f0d62 0x1e1c3a54a958bbe 0x162c22285f28e97) (w 0x1e1e21e85328b17 0x62c54bc99f05f5 0xb742ee81fc9533 0x2a6e32d8a651496))) (q (q (w 0x19c454ec5d91105 0x2a8621e85f2953f 0x2a8e105859f0af9 0x1f92552c4390a69) (w 0x1ecc39841a98352 0x1acc49947b38cde 0x1eb63d6866e954f 0x140c554c36d100d)) (q (w 0x462556c6651557 0xe8a557c7e5019a 0x4643f247078e0e 0x2ace31c861e9563) (w 0x1d742b64ab58a9a 0x1f923aec8830b12 0x17ec32b4ab781f2 0x18d454d86229573))))))) (q (q (q (q (q (q (w 0x15b255dc87d108a 0x1cc23acc5f30eb2 0x1d7443f47318e9a 0x187c2a185d90ebb) (w 0x221c1db851b0c72 0xf2425b88751576 0x116a55dc87f10ee 0x1a543da4abd839e)) (q (w 0x2b063378345157f 0x2aea561c3c9096d 0xde44134abb89e6 0x16fe2df8ab2958b) (w 0x1bec3704abb9576 0x19bc17d87b50dc3 0x12dc01784ba958f 0x1ed409b8a569593))) (q (q (w 0xafc1be866f104e 0xd5c1a382df10e2 0x295e14d88450cca 0x2aec31c86230016) (w 0x21dc55d8ac914b2 0x14f22dfc5bf09e6 0x2ad42df4abb8336 0x188c2a68a9a8b7f)) (q (w 0x2a7c44386350c3e 0x16fe43e88450b7e 0x1f0254dcac91585 0x21c0cd82790126) (w 0xc9c32e408780da 0x201c0e08826956b 0x2b2e4a889409587 0xeb4566c4190a6d)))) (q (q (q (w 0x2b460e28826959f 0x16fc569c5df0759 0xca43f245bf90fa 0xeb424f8a4a95ab) (w 0x16fc43e85df15af 0x2a26544878295b3 0x14442e6843d0be6 0x21fc44385890cee)) (q (w 0x1764441887915b2 0x2b761db84ac95b7 0x14d42fb8087085d 0x1e843a387810e36) (w 0x12b4395872d0f56 0x2b4a043c43d0a26 0x21dc43e872b88f6 0x62a56dc5bf15b6))) (q (q (w 0x11dc5674adf81c6 0x2b8e55c853695c3 0x2b642ed83ad093e 0x2b6656d85bf10fa) (w 0xe8c3a887a30df9 0x2b965668ada8dfb 0x1bf2573c53715b5 0x12b41f5854b099a)) (q (w 0x1c5c1db84290eb2 0x1e043c287ab0e5e 0x2b9c21985f30f06 0x11dc43b8a5910ea) (w 0x2b941d6848f08f6 0x210c43988830b12 0x16c4303887d10f6 0x2a7c2df845d0b9a))))) (q (q (q (q (w 0x1bf643f8ad9110e 0x133c0398ad10fc9 0x1cb438e84ad085e 0x1ebc3d887a10f0a) (w 0x11541db87c10cde 0x21d429b853b0866 0xeb423d847714b2 0x221c54f86fd0bb6)) (q (w 0x117443e8adb15b2 0x15b237ec87f0b7e 0x8a432e47178b12 0x172a396c5a30afa) (w 0x82c2be47598492 0x29ec3324ad18b46 0x2b544374a7b8c66 0x1c0638083a295ab))) (q (q (w 0x2b66422887d14f5 0x2b6e21e89470a5d 0xf1a572c87d15a5 0x2b9e2bd857d0062) (w 0x1cbc2564ae98b0e 0x16143c183af0f0a 0x161c2d7822b0be6 0x21d44f8843d15ce)) (q (w 0x173443e8ae508ee 0x1bf42a685bf08ba 0x1e0e2888ad91106 0x254e2bd89530b09) (w 0xeb420c841d010d 0x11fc23d887513e2 0x11742e6878310ee 0x254c1d788830b7e)))) (q (q (q (w 0x21f437e854d15b2 0x16fc43e8ae0810f 0x21c56788788f07 0x295c3104acf90fa) (w 0x16fc567847d093e 0x21e43c184df14b2 0x21e37e854d010e 0x21f4043872b10ed)) (q (w 0x166c32b40878b7e 0x1cae200875888fb 0x241e382150b09 0x7f415982b70e56) (w 0x18842a68ae70b3e 0xeb423d8477093e 0x211404385dd0bb6 0x1bf42a685bf10fa))) (q (q (w 0x2a7c53d8886810f 0x21e43e8845010e 0x209a2dfc6330cc1 0x27ec07681a98352) (w 0x1f0237ec845002a 0xdc047472b8376 0x1e0e1fb84f28eb3 0x27ee43e86331495)) (q (w 0xe8a52bc13709d9 0x150c30f47058e0a 0x1d6c4a0856d0c4e 0x1ebc3d587a10f3a) (w 0x19bc2c486710f52 0x254432947af8ce2 0x14443d7887e92a3 0x21fc4f883b71106)))))) (q (q (q (q (q (w 0x1e0c43a8877110e 0x112c54489288f5f 0x19c4494c5370866 0x29643d78879110e) (w 0xeb443f87831536 0x1ebe44189fb10fa 0x19324fdc2570ba9 0x87c2cc47498e92)) (q (w 0x1f9210fc56d0ae6 0x29ee26c84bb01da 0xdf450581bb071d 0x1bac1a18137104e) (w 0x1ed43d586fb0de2 0xd5c438866f0f52 0x1f0411b83490ce6 0x171c43c8a5d0cce))) (q (q (w 0x16b42098a51089a 0xeb404385bf110e 0x21c2375c7af10fa 0x1ea609b81291552) (w 0x21da3d5ca310745 0x21f41d686eb0f06 0x1cf63a6873c8dd7 0x19ba3d7cac510e1)) (q (w 0x161c2b64a31957e 0x2a7e07182fa94bb 0x2afe43f8acb1105 0x1eba375c6390dd5) (w 0x12923d7c129025a 0x28c41a04ac5818e 0x2b3e04386609463 0x17c20046eb8dd6)))) (q (q (q (w 0x2ada572c5c50b86 0x1d6a55bca0b0642 0x18e4330475b939e 0x19bc53684ea939f) (w 0x2bae1db842894db 0x922576c3b71245 0x14da1a6c34d04ba 0x161c3264aef8826)) (q (w 0x2bc64438ae713e2 0x199a579c59b0bf9 0x2114312805f069a 0x1bac2a689b10b86) (w 0x1cc4f5434d810e 0x2116039818c8dd7 0x10ba494c51b1251 0x1e1425e871d075e))) (q (q (w 0x19bc4f587b1019a 0xd0c438471d80e6 0x1cc4e2818c8f0b 0x16fc33888868f63) (w 0x2bd603987c0938b 0xb122a7c1e50a9d 0x77c10a42c583c6 0x19162b18644842b)) (q (w 0xb0a2a9c1e50aa5 0x78412442c383c6 0xb1e0f182c68493 0xafa160c1e30581) (w 0x15842f542bf83c6 0x16ae2af85aa8bd7 0x25d22d7c55f0b5d 0x76411f497583c6))))) (q (q (q (q (w 0x25063388940847f 0x18ba2cac5570b29 0x19ec3cf462f8ab6 0xef61ca83bc8f3f) (w 0x165a1fac39707e9 0x155c2cc45978aae 0x18c62ad86308b33 0x812157c1db055d)) (q (w 0x15642eb420583ae 0x11ce1cc84728baf 0x11c2237c39908dd 0x76411e44718732) (w 0x81e0eb8206847b 0x151a2a4c1dd0a91 0x7742a5454783ba 0x278e07689e28a97))) (q (q (w 0x2592499c51d1265 0x19dc4da49658a2e 0x144e2898a84936b 0x250a538c39714e1) (w 0xe6453449438a46 0x1ec629187b094d3 0x25b24dec9ed1379 0x1a24003496d8cea)) (q (w 0x1a2e34580068d13 0x1a340c681000d 0x1a1400346838d06 0x1a1635a81ea800f) (w 0x7aa35ac6b703d5 0x1aec0f546b78d72 0x7ae35e81ea8d73 0xe8a16dc6d505b5)))) (q (q (q (w 0x1c0c1d146bb8dfe 0xf6638883d88747 0xb6a337c7b50cdd 0x1e841ec42db8f4e) (w 0x1a863a686a087b3 0x1d42353c6fb0d4d 0x1e8c38446bd8f46 0x1a6e3d1869a8dab)) (q (w 0x1b22360c7a30d81 0x1e9436546c98f46 0x1a063d286808d97 0x1aea35ac7a50d69) (w 0x1e6c3b246bb8f4a 0x1a0e3cd86828df7 0x1c0235bc79b0d6d 0x1dfc3a946ff8f36))) (q (q (w 0x1b163bf86c48e03 0x1a381c77f0ecd 0x1dfc35c40078efe 0xe8e3bf83a28d73) (w 0x1c32352c7450d49 0x1d1439347098e8a 0x1a263a286888e1b 0x1a2a382c7450e09)) (q (w 0x77c00a468b8dde 0x7960f2801483bf 0x520f0c1e10029 0x7bc00a41e383c6) (w 0x1bbe412801483df 0x52388c85d0029 0x219400a472790d2 0x1d3640280148e8b)))))))) (q (q (q (q (q (q (q (w 0x523a8c86d0029 0x1efc00a475390c2 0x3600681fc802b 0x7f2008c01103f9) (w 0xe6c2a440138026 0x151e1cd854683fb 0x7f22a4c39b0a95 0x15542a341fd8aaa)) (q (w 0x15262aa85488a8f 0x2b7a2a5c55d0aa5 0x14544da45538a42 0x1d9e0d689428ecb) (w 0x19823bfc9ab12d1 0x21c1a683ad093e 0x2bbc2e1479b90fa 0x130c38247a18c2e))) (q (q (w 0xc2c43747a3899a 0x1e6c04387a08617 0x221a3cdcacf069a 0xfbc57547a18cea) (w 0x1e9e37283408f4b 0x187a3dac4330f49 0x20163cd87bf8a9e 0x1ed654389830f69)) (q (w 0x21f41d686391009 0x20961c1864e900b 0x21d43cd87b51101 0x21fc43e83ad08ee) (w 0x217655c86608f6b 0x1ed433a888715ae 0x296424f88770a6e 0x21f41d6880508ee)))) (q (q (q (w 0x201623d8a768f6b 0x1e6c43e83ad0f6a 0x4400681e28f6b 0x219628d887690c3) (w 0xe3a434c3ef09dd 0xfbc537486d86ba 0x122405c86209287 0x1224570866092d3)) (q (w 0x18841d4887d0172 0x1ed43cd854f0c3e 0x112449488829357 0x1ed443f88870a6e) (w 0x26d613c83909253 0x1a62494c92910ed 0x24a234cc58d0b1e 0x1bc2494c9ab0c66))) (q (q (w 0x2a242fb4a598d2e 0x16ea542c92114df 0xdf441343398672 0x209c1be886e9513) (w 0x12c406a80d7159f 0x24a431987a095af 0x2bbc27949299356 0x2b7e1fc84f89357)) (q (w 0x2676328899d0961 0x2b861ae81270681 0xedc0ca87b1104d 0x104c3e084f90242) (w 0x14dc0cd84330896 0x11fc43a887f0a76 0x1ed63da89291356 0x106422489c51105))))) (q (q (q (q (w 0x209c039818e9253 0x1e9e3d386aa9357 0x2716310849f0c49 0x2bae21889c30319) (w 0x198257bc1390479 0x150c5438771145e 0x29dc43b863907de 0x1e6c43e83ad1102)) (q (w 0x28be43e83ad1566 0x21443678af70cf9 0xec412884110e0a 0x13a427780490772) (w 0x10b421485b70b7a 0x25644c187710e7a 0x210c439887b150e 0x99c2f54af787de))) (q (q (w 0x2bee330866515f3 0x1a2409581311585 0x13bc3aa83b9008e 0x1cf40fe842d0852) (w 0x2a1c4ac8af71306 0x181c1f7884310e6 0x21d424785651102 0x21dc29d85370866)) (q (w 0x28bc22e847b08ee 0x1e6c3da887d075a 0x11dc53b88768257 0x1e6c0958a550a36) (w 0x254a095c87d075a 0x18d423e4a2f875e 0xee41d889fe9587 0x115457a842c95fb)))) (q (q (q (w 0x150c2db4af58866 0x2ba62a18ae895ff 0xe4a580c1cd0a79 0x1acc0c54b0394b2) (w 0x2c1e3458728960b 0x44009800d13b1 0x2c2e22085f69613 0x14ec0cd89211261)) (q (w 0x1124333888306ae 0x14dc095844b0832 0x2c3e0948a66961b 0x16da588c3ef1101) (w 0x28d44984b138eda 0x2c5e1e289d8962b 0x117427b4b19897e 0x13ca58ec1211637))) (q (q (w 0x1acc5334b1f8826 0x3fc1e284be9643 0xfe44e8815113b2 0x295423f84f709e6) (w 0x1ed40958b0d10ca 0x18e43cd8afa8257 0x1e8225fc87d075a 0x21f41d684bf1586)) (q (w 0x4aa25fc7b50256 0x178c2fe479b8cf2 0x221c3cd88830b36 0x12fc49487b50cea) (w 0x11b4538412b8256 0x146c27584ed097f 0x1ed61d784288f37 0x2672494c6f9071d)))))) (q (q (q (q (q (w 0x2c14413499d81ae 0x1d7e39e875e9587 0xe4a586ca59071d 0xc8406a84b1134e) (w 0x24843f28827099e 0x66c0e681cb0382 0x1f940948b20934f 0x116c0e381cf104e)) (q (w 0x14ec4d388070336 0x221423388830a6e 0x128c0bb49a78256 0x1ea40948665100e) (w 0x13342564b238242 0x36c070842714e2 0x1cc43498b05031a 0x1eb44db84ef12b2))) (q (q (w 0x269e4d38886964b 0xd5c593c49f0cc9 0x1bc4066838f0976 0x4a434b8321160a) (w 0x71c0e788270fca 0xeb453e845b100e 0x14ec0cd853710fa 0x2a661548a989653)) (q (w 0x221a595c18b104d 0x269e4d388751652 0xc3455b83211561 0x2ca64a9887e9563) (w 0x13ba596c0cd0979 0x2672597c42d008e 0x189c307499d8632 0x1da2599c5431663)))) (q (q (q (w 0x1a2c3b54b358e0a 0x183c574864c966f 0x19941ab8b0c95d3 0x201c0948b249673) (w 0x2c960e281cb104e 0x210c43d84cf0fca 0x21ec5924b3b8336 0x1942592c19b1086)) (q (w 0x1be43ce838f1432 0x2b5c399c7331336 0x2cec59287e50642 0x1ac256bc19b08ce) (w 0x209c40380730252 0x1ac60cd81c50396 0x2cd23bdc7050ef5 0x193c215859507d6))) (q (q (w 0x1ab435789371306 0x1cc49a818f0502 0x3342b28a43104e 0x12dc25d8a9b075e) (w 0xeb4247887310f6 0x1f0421985ed10fa 0x742592c53708aa 0x12943328a4302e2)) (q (w 0x66c25d8b250c4e 0x1f0435887e50642 0x2b5c43a853708aa 0xeb40958885091e) (w 0x1aa44d5417190fa 0x334087869f1486 0x14dc22a87c10976 0x115435887c0821f))))) (q (q (q (q (w 0x1d8c2ca469f8a6e 0x127c59c46b18d6a 0xc840cd81711357 0x21f41d6869f0fca) (w 0x136c4d5810e82e3 0x1f941908171006a 0x14dc22a87c10d3e 0xeb42478ad710ea)) (q (w 0x66c095888510fa 0x43e1908b38806b 0x221c4d380350a75 0x5c60aa84f8806b) (w 0x136e2678abd0fc9 0x12ec56480af13b1 0x13cc27b805d0d3f 0xeb44d5c475134f))) (q (q (w 0x1ccc2584abd90fa 0x2c8409084f708ba 0x209c3f280d50642 0x66c22d81c7039e) (w 0x14dc55e887509b6 0x3d408b44db8a76 0x2764154803710de 0x3d60a7814d10e2)) (q (w 0x21f41d783b71651 0x21dc26d88868e67 0x260c57a44db806a 0x209c039818d0d5e) (w 0x1f0429d819b032a 0xfa4090853708aa 0x211255ec4f309ee 0x71441386b38d66)))) (q (q (q (w 0x43c3f24ad78336 0x66c0908ad7021f 0x256438f8af495af 0xfa408781c5104e) (w 0x2af424f8ad709f2 0x14ec0cd887d075a 0x136c29b84550f82 0xd601a8877110e)) (q (w 0xd443289ab14a9 0x276201ac87d075a 0x2c22087c15302a2 0x198433285e105c6) (w 0x21f431e8a650cb6 0x21f41d6803509b7 0x199455c8af894ab 0xd429b863d0cc2))) (q (q (w 0x295652a887d075a 0x13da55ec63d15f5 0x48427c4ad78242 0x2b562a98ad495eb) (w 0x13ca590c63d0cc1 0x2ca622e8b2587d2 0x265c38f84b50852 0x92259cc98f12b2)) (q (w 0x117425d434f869e 0xc34313865a9677 0xe4c34885f8967b 0x2cfe17486668d23) (w 0x1cea5a0c2e90c89 0x161c2fe4b4393ee 0x1cec49b8b458c9a 0x27dc49b8ae88e77))))))) (q (q (q (q (q (q (w 0x13a2574cabf131e 0x2d04333473b8e76 0x21c57c4b418cc2 0xeb431c86610cca) (w 0x2d1e4428af990fa 0x10b41dc804914d1 0xfbc57b85bd1246 0x1db421e884310f6)) (q (w 0x2bde4ac871f0f5a 0x2bdc440854d15e1 0x13fc382875503fa 0x2604326852f0b22) (w 0x21d44c78959126e 0x2214443887310f6 0xef25a4c565087a 0x164400f86bb0e16))) (q (q (w 0x1c7c3268923085a 0x10f44c78959126e 0x220c439887b09fe 0x221c55f8565080a) (w 0x2d2e43b83ef094e 0x1ca41de839f08e1 0x11c052868b0e1e 0x248c27484ed003e)) (q (w 0x1d943a389b30e6e 0x21cc1f78b4b0a5e 0x2d1c441843d1086 0x221c55f856510ee) (w 0xfec58b4765894e 0x153424185c312a6 0x1d944408087069a 0x221c43e8abf1692)))) (q (q (q (w 0x2d1c2028883110a 0x1b4216476590ee 0x9e451a83ef0126 0x177c20c85f71102) (w 0x1e0433085cd083a 0x10f44ac86970e3e 0x117425b4b179106 0x13a45a5c3af1693)) (q (w 0x2c5a5a7c923169b 0x21dc5a387650c4e 0x113439583908ecb 0x2c5e2ff85fd04f2) (w 0x2d1e2f1866706ae 0x12b25a8c66f0df2 0x117438281fd076a 0x1a1430f81eb0d7a))) (q (q (w 0x16dc11c8543063a 0x2ab42e688710b76 0x21cc43d85010cc2 0x16521dac8851086) (w 0x187c3b1854f0aca 0xf5421a845d0d76 0x18e41da852f09d2 0x8945a883ad091e)) (q (w 0x1db44c0864d0b0e 0x25144cb8937136e 0xfbc4c787ad12b2 0x21cc43d887d1102) (w 0xed62f6888510ee 0x2aac1b882490b89 0x198433388070c2e 0x104c39d4b518a06))))) (q (q (q (q (w 0x185c330473b87d2 0x1cea5a9c34d010e 0x2b942e183fb16a2 0x21c1a6845d16a6) (w 0x221443b8887076a 0x4e457e43b590ea 0xa6c22e8341095a 0x8ec2a189c50c3e)) (q (w 0xd5c2dd85b7075a 0x19942e685e310e2 0x140424e8661155a 0x210c439887b10fa) (w 0x175a5a9c3ef0c4e 0x16f45aac5b704a2 0x1bfc2a1877916af 0x117c21c84350c3e))) (q (q (w 0x2d4c274852f08ba 0x265c4db876d1302 0x263c3d689590d2a 0x21cc43d83ef0cde) (w 0x22025a9c6270bda 0xed43138b531436 0xed6442887710ea 0x187c5acc5cd15fd)) (q (w 0xeb431c84770cc2 0x19342c3887d168e 0x1eb437c89370eda 0x2d6e1f7866f131e) (w 0x1bdc3e089811295 0x252e2fe8b17089a 0x252a584c87d1611 0x2c242cf85fd0866)))) (q (q (q (w 0x199c31d835706e2 0x140c40385e30cc2 0x6e419089289297 0x31c2db87e50eea) (w 0x12942e683570a86 0x11dc33086650c3e 0x201c4a583ad0c72 0x19823bac87d0a06)) (q (w 0x2d3421449298bc6 0x14bc3a389b30e6e 0x167c1308b08962f 0x2c5c21985fd0c02) (w 0x1eac2384b178cc6 0x29421c84350f57 0x260427484ed0a5e 0x17342db87730e7a))) (q (q (w 0x2d6e5ad8884969b 0x2d4430b83fb0b85 0x185c50d4b518cc2 0x2d7439d85c296bb) (w 0x117423b83ad16a2 0x2d6c4408087069a 0x1cee442888710fa 0xfbc23b87750f7d)) (q (w 0x286c2f18881075a 0x2c5a3dfc87d0cc2 0xfbc5a6866305be 0x188c44085430a9e) (w 0x123c23b834d0c3e 0x189c3df8929075a 0x1d941da84a70e76 0x221c439887b10fa)))))) (q (q (q (q (q (w 0x199a1dac88510ee 0x1534399473b9556 0x117425683b710fe 0x1bd45744733869a) (w 0x1efe04e868a8ecb 0xfbc2dd84ef009a 0x29c4597868a9557 0x2aac2a38615013e)) (q (w 0x1c1c3aa87650b9a 0xee428084ff0e0a 0x12c429783b70762 0x1db438f8981095a) (w 0x25644cb89f7136e 0x220c21e898f0f5a 0x119c421887310f6 0x2aac383476590ea))) (q (q (w 0x13a41d883b90a02 0x26dc3b684ad0962 0xfbc4c787ad132e 0x17641d68881091e) (w 0x21ec43e85cd0bc6 0x12c2574c84310e6 0x265c1868321155e 0x1bd4251898f128a)) (q (w 0x2ba430386611682 0x2abe43c888708ce 0x12b427484210a5d 0x25644cb89b71302) (w 0x1d92574c98f0f5a 0x221c43c8875155e 0x2abe00f83bc8ecb 0x2c5e21e842d1246)))) (q (q (q (w 0x21c41ab824d0685 0x18ac556866503d6 0x2ab6421887b0c4e 0x151c55684e10c1d) (w 0x1d5458b83ef09ca 0x164435d87050e16 0x17cc2fb85890b26 0x13fc280887310f6)) (q (w 0x27dc3378695087a 0x1e044ac871f131e 0x2ac44a24aad8d2e 0x19845a086f50946) (w 0x181c55685cd165f 0x15f25a6c4a7110e 0x194c4b8858703fe 0x21bc50588710552))) (q (q (w 0x2d6e413837d06f2 0x1245aec07713fd 0xebc21484310872 0x182432685870af6) (w 0x2d6c59184ef08da 0x16ec1d6854510fe 0x21f42e685e30b6e 0xfbc421887310f6)) (q (w 0x2d7e30385b10a96 0x2cbe4438607165d 0x2cbc2ec8b5f1101 0x24dc4db876d0e3e) (w 0x263c3d689590dc2 0x13fc28088870cde 0x1d9443c8b4d1106 0x2d361128594965f))))) (q (q (q (q (w 0x151430489450c9a 0x2d5c5afc98f126e 0x1aec37f87630ef2 0x1db41f7894308c6) (w 0x2adc25e4b578f5a 0x161c5ad86530aea 0x17642fe85ad035e 0x10e421a8b571102)) (q (w 0x24dc4c0852f0866 0x263c4ac8a6b0dc2 0x21cc43d887d0cde 0x2d6e4438adb1106) (w 0xdf443882a910dd 0x1d945978b5a96c3 0x15142db476590f2 0x176444083ef165f))) (q (q (w 0x119c5744b5b8b9a 0x21e43b283b496c7 0x2ac41c743b590ee 0x2d0433384a306ae) (w 0x2aba3b2c8870cc2 0x16dc21684290a8a 0x220c2ec888107de 0x1c7c3b285cd155a)) (q (w 0x1eb44ac86f90eda 0x1c2c44386070cde 0x140429485270d76 0x13544f8887310f6) (w 0x2ab644384d10992 0x1c3e00f868b0e1d 0x10b458b846d009a 0x250c2dd84ed1246)))) (q (q (q (w 0x1eb43b689b707de 0x2d9621e89590e3e 0x2c5c23680470e1d 0x13a42768923085a) (w 0x3cc25d470f887a 0x10bc011819096cf 0x29c45b3882700ee 0x183c22e846d09ce)) (q (w 0xfac38287550a8e 0x19242c48b650e1e 0x210c439887b0be6 0x1f9426884c909aa) (w 0x27dc337895709b2 0x1c7c3d689b7131e 0x10f434b878112b2 0x484036819889cf))) (q (q (w 0x11741d784eb085e 0x209c0798b67097a 0x10f42998b65835e 0x1eb44db84d90fca) (w 0x2da64ac89810e3e 0x11745b38b23104d 0x22041f7894309da 0x21f42f185d9075a)) (q (w 0x2ac4175866296d7 0x2c241c8839306ae 0x1f0413c82950526 0x14cc219843f0c02) (w 0x2d962968b649563 0x2da44418b6b1562 0x19bc37c84d90fca 0x260438f87ad136e))))))))) (q (q (q (q (q (q (q (q (w 0x150c30a4b6992b2 0x21dc5568b6896d7 0x209a5b4c88713e2 0x14cc0c1cb670306) (w 0x260422e84ed085a 0x25644a189b70e3e 0x22045b6c3ef0f5a 0x10f426c87e5010e)) (q (w 0x26045b2853296df 0x1eb44ac89b70e3e 0x170c1f484e896cb 0x2dc61a6854d08ba) (w 0x1f9443b843d16c9 0x2c8c2764b7389b2 0x209c2db87730e7a 0x11dc30f8b670a86))) (q (q (w 0x22041d683ef0c72 0x21f42e680870bc6 0x26042968ab09647 0x19bc4ac8b650df2) (w 0x220c26c87e51646 0x221c4f8887716e6 0x17ca296cb69110a 0x16dc58b89230ace)) (q (w 0x1a5c3b6871f0f02 0xfbc558c7ad12b2 0x13542e680871102 0x2d441a64b238992) (w 0x7aa57cc88515f2 0x1be42e8838f063a 0x22041f7866f1562 0xdc4584821715f2)))) (q (q (q (w 0x1984333863b06ae 0x132442188831646 0x201c2938529110a 0x1c1435d870b0a06) (w 0x1344439887b0a02 0x11dc5624af989aa 0x8d408e4ac58c72 0xe3c1868b47156e)) (q (w 0x198431d8b0906ae 0x201c2f1866706e2 0x2b141d68a590a06 0x14a4281880715f2) (w 0x1f945b488850a5a 0x21f41da89f109b2 0xed643b888710f2 0x198a296c68d0ef9))) (q (q (w 0x6d4313880706de 0xa4c2c38b090c9a 0x1f0430085fd052a 0x24dc2978433087e) (w 0x25644c78a6b1302 0x21f45b885ac95f3 0xa541498b088b5b 0x2d4653f84ee968f)) (q (w 0x10b4214870b155d 0x2da626a85270d76 0x2d5a5b8c1b90fc9 0x2d5e2978439086a) (w 0x2da25b9c1b9071d 0x183c4a2846709c2 0x7ac2a3862b063a 0x164413e87050eaa))))) (q (q (q (q (w 0x17cc2fb85890b26 0x27dc4ac871f087a 0x140454389ef131e 0x14941da4b7589fe) (w 0x24844b64b7789be 0x136440387e50392 0x66c29985350a06 0xefc5a4860e96f3)) (q (w 0x1624324887f0a8e 0x1d5448f82570bf2 0x21ec37f87050ef2 0x2d3a5bdc3cb10e6) (w 0x134421e8b7b07d6 0x1c7c5b6888713e2 0x2ddc4c789f70e7a 0x25644c0869716f2))) (q (q (w 0x139c26c87e5087a 0x2a1c4f78adb13e2 0x2de455644e7910e 0x10f434b89591302) (w 0x2dd2556c4e7110e 0xe9c3038b410b9a 0x25644c08b7916ee 0x221c273843d0d2e)) (q (w 0x2dd643d88731086 0x18ac5bdc21903d5 0x15144a0856f0bf2 0x2ac458b85d10b12) (w 0x263c49b8a37087a 0x1efa558ca8713de 0x119c25884ef008e 0x248c216801f1562)))) (q (q (q (w 0x1c2c5568b7507de 0x13fc35d87050e0e 0x2ddc1e584e70a02 0x1cc439e898116f2) (w 0x10f44ac86970e3e 0x221c421887310f6 0x12dc059848c89cf 0x2ab61df87bf897a)) (q (w 0xe941d38ae50aa2 0x27c429283b50bb2 0x2ac644088830c0e 0x2c140c6801b0f35) (w 0x70c40388270252 0x14cc21f87c10392 0x1e6e421887b0336 0xefc58bc59d0af5))) (q (q (w 0x10c403b868a96eb 0x12dc41383af026a 0x1c7c421887316ce 0x256439e83ef09da) (w 0x1c1c4a1846d08ba 0x1e6c5588b6d086a 0x135426884d90fca 0x137c439887b13e2)) (q (w 0x260439e869309ce 0x2be23cdc88712b2 0x2d5c4404ab18bb2 0x25644c0879b1562) (w 0x220c443887310f6 0xe9c556479b89ce 0x22041f78b68955b 0x21cc43d85d916b6)))))) (q (q (q (q (q (w 0x2ac626484ff0a02 0x1f04413807312c9 0x1cec0e481bd10e2 0x27c428188070eca) (w 0x221c26c87e50a52 0x1c7c37c876d1562 0x256433787ad0d26 0x220c3cd88870c0e)) (q (w 0x2a343f2476589ce 0x10cc21f87c10392 0x25961da819b0a6a 0x2d6c2a5887f16ea) (w 0x181c26f85250bb2 0x2ac644389591302 0xed457cc3a71681 0x2d6e292819b16af))) (q (q (w 0x10fc3e081c916ad 0x2d5e2928b5b0a6a 0x6e429a84331519 0x137c5588b570fca) (w 0x221c4ac89810c0e 0x17645558880951b 0x2aae42188730b9a 0x1c1c5558af912c9)) (q (w 0x12c425683b90762 0x1db4546887508ce 0x1cf44c086f9126e 0x19bc4c787ad0e62) (w 0x1494439887b12b2 0x1404443860709be 0x1e6c281880709fe 0x139e3b284e71106)))) (q (q (q (w 0x15343b2c3bf0af5 0x161c2c4887f0f37 0x2db44f788810be6 0x12f24b2c43d150e) (w 0x25945b74a8d81f2 0x259626c87e50b9a 0x13ac33187a9104d 0x12f422e861701e6)) (q (w 0x1d741d78617896e 0x1eb44db85430a9a 0x220c21e8b6d1102 0x22041da83a515ca) (w 0x1a5c5b6898116f2 0x1f9426f852512b2 0x220c4b2843d09b2 0x221c273888513e2))) (q (q (w 0x2aae1df84bc92cb 0x11c2558c3a515c9 0xe8c41381310e4a 0x26dc21a8b6709da) (w 0x250c3d68b6d08ba 0x2be6439887b07de 0x22025abc54d16e9 0x13643f28af90bb2)) (q (w 0x2d6e26a84c909a2 0x2db61ee83db0bf9 0xed41d28ae50c2e 0x185e26f85250336) (w 0xa4c584863b0cc1 0x18042fe87c1045e 0x185c2998433087e 0x1eb44ac89b71302))))) (q (q (q (q (w 0x1f9457c8881110a 0x135426484d109b2 0x139c4f8896516b6 0x11343954617910e) (w 0xd342d68477075a 0xf842ff45ad90fa 0x3cc25e472b8c02 0x2be60d7882712cb)) (q (w 0x21a2d6c5ad16da 0x2abc2144b5796ae 0xf144b04aaf885a 0x2dbe30b8ada96b7) (w 0x21f424785e30759 0x1f940c1843096ef 0x2dd443f81b90ace 0x1eac24a8b770c9a))) (q (q (w 0x2942a18439086a 0x260427685b70a5e 0x24dc4db876d0e3e 0x1eb44ac8a6b08ba) (w 0x22041f78943131e 0x21cc43d85cd0bb2 0xdf452d4183894e 0x161c41386530b5a)) (q (w 0x10cc44385fd035e 0x24dc4db89810a5e 0x263c3d6895914d6 0x2dbc4418183110a) (w 0x16b644384e70c2e 0x10d43d584951689 0x14bc05284330872 0x24dc4db898109da)))) (q (q (q (w 0x250c4c787ad12b2 0x60c2d6888107de 0x221c439887b094e 0x2dbc441861709ce) (w 0x13b402384308307 0x15cc0108a710cfa 0x21443aa85490966 0x260429784350e0a)) (q (w 0x265c51b89b70e3e 0x11a44c787ad12b2 0x16b61db8ae908be 0x10c23d5cb6f1539) (w 0x296e1dc84b30036 0x13421c843514d2 0x260427685bb0a5e 0x265c4db876d0e3e))) (q (q (w 0xfbc4c787ad12b2 0x21ec2e687ab1102 0x60c43a8ae91086 0x153443f47ab8c2e) (w 0xe941e58ae50b5a 0x21cc43d85b1069a 0x117444284df1086 0xedc0fe434d95d2)) (q (w 0x11c02684310b7a 0x21443aa8a5b0cfa 0x14bc21c84350e0a 0x1db438f898109da) (w 0x1eb44ac8997136e 0xd3444083ef131e 0x2ba4234845f0f56 0x21cc43d818310ea))))))) (q (q (q (q (q (q (w 0x60e30b84e71086 0xfbc1a6c93f1101 0x162443f8b69077e 0x1c7c4f785f30b0e) (w 0x13245918959150e 0x135435d870b0a4e 0x13fc280887310f6 0x2d9c56145ad8b9a)) (q (w 0x185e22e84e30142 0x209c0de80f30331 0x185c27781210262 0xeec03680490d16) (w 0x16ec5b48429085a 0x25644db876d0e3e 0x176444083ef0f5a 0x210c2e685ad1106))) (q (q (w 0x14a42648503100e 0x21ec26a87070a4e 0x1f9427f850110e6 0x15342e141bd89b2) (w 0xcfc09c82ae8b5b 0xc540f5824d0686 0x1a541c78391063a 0x2c2410b866f0df2)) (q (w 0xd5c1b8836f10e2 0x210c0de86670e76 0x27c42948503100e 0x1b4c38284e7110a) (w 0x21ec44384d50746 0x60c27f850110e6 0x22043cd8086837b 0x1aec3858aaf07de)))) (q (q (q (w 0x17342f985870b22 0x21fc253887310f6 0xe945178922810f 0x15342e18ae507d2) (w 0x21fc0438aaf1622 0x129c26f888710fa 0x1aec3858883087a 0x18ba043c87310f6)) (q (w 0x2504157c65305aa 0xe8c3ca80870b12 0x27bc5bc83b50796 0x1a5c49b871f1302) (w 0x10f44c78959150e 0x221c439887b1106 0x13fc28084df0a4a 0x6f427388850306))) (q (q (w 0x185e23b861e810f 0x16dc2a18b750ee9 0x17345ab888107de 0x1dd610585828da7) (w 0xeb42cf8a0b077e 0x189c31c8b09128a 0x199c330837106de 0x21f43d6876d0da6)) (q (w 0x221c4a58503100e 0x21c0de84e7110a 0x18e430b46d38306 0xabe157864c8c2f) (w 0x251431782d7071d 0x4723cdc66f0df2 0xc843f281c90082 0x1e6c3d5c30d156e))))) (q (q (q (q (w 0x10a421f852b0f82 0xe8c3ca82af0ace 0x16dc30b83ad0796 0x178c440854f07de) (w 0x21ec43e85cd0bb2 0x13fc280888510e6 0x263c49b8503100e 0x256438f87ad0eda)) (q (w 0x1eac3e0479b90fe 0x221c0cd81bb076a 0x10cc30243b58a4a 0x161c1da85350722) (w 0xd5c31389450c9a 0x26043cd86670cc2 0x263c4ac86f9126e 0x221c04386d30cde))) (q (q (w 0x60c281880709be 0x248a043c1bd09ce 0xd321dac4ad09c2 0x221443f81fd15ee) (w 0x21cc43d87050eaa 0x1e541578587076e 0xed41d783b10746 0x25644cb89370e3e)) (q (w 0x1404439887b131e 0x2d4c578434d89fe 0x7f43aa87050796 0x22041f785b70a86) (w 0x21cc43d85cd0bb2 0x21fc44284ff0a02 0x21c43a834d1106 0x221c2738183037a)))) (q (q (q (w 0x1eb43b6898f126e 0x282c5b687748c0b 0x2c244a283ad0b3e 0xdc41b786270c72) (w 0x21f430286670cc2 0x22144a58503100e 0x21d41a6888310fe 0x139c0c181bd010e)) (q (w 0x16ec4404605910e 0x1e12369c5cd0bb2 0x1b4c333873b06ae 0x10c421c8a690092) (w 0x13842718a5b0852 0x265c3b6871f095a 0x263c3d689590d2a 0x220c30283b70cde))) (q (q (w 0x21ec0438875069a 0x60c28088871086 0x1882043c1bd09ce 0x29da0c1c2b30c76) (w 0xd362ec81bd8bc6 0x87400c82f30409 0xf6421785710ca6 0x1b141d184390b1a)) (q (w 0x24dc51b887310f6 0x11741a688768033 0xedc4c78997095a 0x10342048428843b) (w 0x17fc5a3845885e7 0x2d041d383a90bfa 0x189c174864d0b0e 0xe8e44386670cc2)))))) (q (q (q (q (q (w 0x10a4025801b0d15 0x181c1d143d9885e 0x64392847309c7 0x124c050821d05e6) (w 0x24dc38f84ad0966 0xedc4c78959132e 0x21d40438525110e 0x18bc4a2401993e2)) (q (w 0xabc2ca81e7044a 0x1aec38287630f2e 0x15ea0f3c98f126e 0x16741d7842115fe) (w 0x124c1d684ad043b 0x21ec43e81e7091e 0x265c43f85ed10e6 0x139e3d6876d131e))) (q (q (w 0xb241b0831f03d5 0xa5458483910726 0xd86421887b04f2 0x93419f860b0b71) (w 0x21c41c8831f050e 0x189c332835706ce 0x167c32686531612 0x14341b086030b0e)) (q (w 0x1bfc38286d10e82 0x17b4439887b0d76 0xebc2bd43618f82 0x124c1d684ad0b3a) (w 0x152c1b0858d891e 0x178c44084e70c0e 0x21fc43e85e50bb2 0x265c33786950df2)))) (q (q (q (w 0x1eb43b6898f126e 0x11ca1b0c4330b9a 0x139e25684b30142 0x10d421f852b06c1) (w 0x21d404388870872 0xd321b0c01913e2 0x79c1e583ad08f6 0x17b4439887b10fa)) (q (w 0x2b3a295c8850bc6 0x1a24302c0dd01b6 0x150c3b485b707e6 0xebc112857b0b2a) (w 0x2514326859d0046 0x12741d684b1095a 0x14ac247839f0926 0x17b4421887310fa))) (q (q (w 0x263c49b899710fe 0x178c2e687ad0eda 0xf62011c5d91102 0xec425684b308d6) (w 0x14343a087430dfe 0x181c2a5858d073f 0x21cc43d887d0046 0x265c43f88771086)) (q (w 0x178c2ec871f131e 0x25644c08535036a 0x1e4c2c382ae8047 0x21fc0fe86bd0af6) (w 0x2cdc5af452b8a86 0x5140cc458d88d6 0x3342cac185104e 0x124295858d0962))))) (q (q (q (q (w 0x1b4c2db83af00da 0x1024179842d14b6 0x201c011839d0742 0x21cc2ec8881036a) (w 0x265c2f688771086 0x1eb43b6898f126e 0x14d40cd85cd0e3e 0x1ca2011c9591302)) (q (w 0x12cc050847307b2 0x2c942db439d895a 0x1174540854d1102 0x1eb43b6898f126e) (w 0xe861d7888510ee 0x21c44383610045 0x8e00c89f110ea 0xd8621c83b10739))) (q (q (w 0x3340cd806d0b29 0x17b443d81e68b1b 0x265c4ac871f06c2 0x16564398843131e) (w 0x163429583a10961 0x201c29a842d075e 0x1044206840905e6 0x21fc43b85950a16)) (q (w 0x1c7c4c78937132e 0x221c27189591302 0x27c443a80870a4a 0x8c4c789370032) (w 0x160c1138b088743 0x161c2ff837106de 0x12b43268667075e 0x1424249849d100e)))) (q (q (q (w 0x265c49b80230742 0x27c443a8887131e 0x24fa00cc01910fe 0x2c241d6859f16da) (w 0x974174863907ee 0x199c33089b10b5a 0x13e2011c87d0bb2 0x17fa174c14d07fa)) (q (w 0x2d3432843a184c2 0x138e35d87630c9a 0x17da2cac0b313b1 0x1946208860b8712) (w 0x21cc43d81b5073e 0xe7a362c43d1086 0x210c439887b036a 0x1b4e1b78b08873f))) (q (q (w 0x189c37a86650bc2 0xbec43785830416 0xebc2c684b10c1a 0x10241798807085a) (w 0x194c2c3839f0a16 0x1b8443b86c5128a 0x263c49b89970cde 0x14d454389ef0e3e)) (q (w 0x1d8e21e89591302 0x424186811d0fc9 0xf942588653019a 0x2a042bd845d0b0e) (w 0xe742a683af0e66 0x210c4398763110a 0x1c7c4c78937132e 0x25644c085350336)))))))) (q (q (q (q (q (q (w 0x27c400c8883087a 0x426043888710ea 0x16dc2c686090961 0x10442048807085a) (w 0x1b144a2839f0a16 0x1db44c7899710ee 0x2a1c4f7871f0f5a 0x10f44ac89810a6a)) (q (w 0x1bfc3a0850c873f 0x102429585b68d8b 0x21ec0da86c50822 0xd841ce83af10e6) (w 0x21fc0848881073e 0x24dc4cb884310e6 0x1c7c3d6876d131e 0x10f44ac89810a6a))) (q (q (w 0x21d44f880191106 0xe72084c087110e 0x25043ae84ad0c12 0x21cc0848565076e) (w 0x21d404388871086 0x24dc4cb843d13e2 0x220c4ac871f131e 0x150c2bd41098032)) (q (w 0x43c27c43618c1e 0x282c3cf8213104e 0x161c21683e90b06 0x251432683af0b1a) (w 0x201c25684b1157e 0x4242848493093a 0x24dc38f89810a6a 0x10f44c78959132e)))) (q (q (q (w 0x21d44f880191106 0x660438877110e 0x184430780a708dd 0x13dc1fe869e8213) (w 0xfdc2e1439d89e6 0x26ac5a0439f8bb6 0x5344ec452b8bb2 0x1a7e27984f90902)) (q (w 0x10bc214804b07e9 0x1d7620b808e8e67 0xca3b1c47f134d 0x3fc03e83c10076) (w 0x6340ff8827021e 0x108421187c10ae6 0x4840da8535087e 0xfa41f684f90d8a))) (q (q (w 0x151430785b70c52 0xeb41e58b7510fe 0x152c53b845d08ea 0x17342ec85e31102) (w 0x21cc43d887d0746 0x255c00c8525110e 0x24dc4fb8a370cde 0x26043d6876d131e)) (q (w 0x181c043887712b2 0x6d432886c48067 0x21ec4a2864d0b22 0x27bc4c7893710e6) (w 0x25644c08535150e 0x16243848aae8077 0x1b14204827d03d6 0x17dc2c98591036a))))) (q (q (q (q (w 0x18ac37a85cd0be6 0x210c439887b0076 0x14d454389ef0e3e 0xee4ac8981087a) (w 0x280c5a085cd0c15 0x10f429a803b091e 0x221c30380331106 0x263c49b8019094e)) (q (w 0x2a1c4f789591302 0x1d8c4424033810e 0x3dc0d4403b90ee 0xea0d4c6fd01fe) (w 0xce04380190066 0xeb44ec83bf12c1 0xee43e83f707fa 0xe744b0848113b1))) (q (q (w 0x2dd41d6460b87fa 0x14ac5a0854b0bc6 0x41de465190fa 0x1c2c38a83f50e66) (w 0x135435d86ff16d2 0x1a7a000c52709a2 0xbcc40383af12c2 0x120401d80010a16)) (q (w 0x21cc43d85b1073a 0x26ac26c87e5094e 0x2caa000c87710fe 0x2b021fac0cd01e6) (w 0xf6415686150b6a 0x5644138871160a 0xebc1e289d9021e 0x120409083f5097a)))) (q (q (q (w 0xfa427984f908ba 0x21cc43d870716d2 0x134426a84a71086 0x13643f285270a52) (w 0x263c4fb866f12ae 0x16d643f89590e3e 0x1b2c0f582a30479 0x1c24024824d0c26)) (q (w 0x117432485930e16 0x17dc2168aaf0b76 0x10442048a770be6 0x444085b5080a) (w 0x21fc4d586511106 0x1354253884310f6 0x1db44c789f70a4e 0x27bc4ac871f0f5a))) (q (q (w 0x181c4438033150e 0x604388770032 0x17cc2fc841113f5 0x13da365c5890b6b) (w 0x127c12e83fd069e 0x2d0433385c30b8a 0x1b2c44185d91436 0x221c439887b0b62)) (q (w 0x12f21a7c5650aa2 0xfd42b686fd875e 0x13e430781210c92 0x16dc53b83e908ba) (w 0x26ac5a085cd0bc6 0x22042a28607110e 0x104420485b687eb 0x255c1fa88768e13)))))) (q (q (q (q (q (w 0x263c4fb8a370cde 0x2dea1fac7ad0eda 0x220c2f985f90ba2 0x18ac324856f07ea) (w 0x1c1442887230212 0xd3c44085450e12 0x27dc3b689ef0002 0x263c3d68a87146e)) (q (w 0x210c439887b0c0e 0x21c43b8019094e 0x149c29484d109aa 0x221c01984d90fca) (w 0x21dc00c8763110a 0x1bec3bc4001810e 0x8ec1b688708033 0x1c1c313868b0cca))) (q (q (w 0x210c439887b09c6 0xeb42ce83608067 0x1814019848f0c52 0xee4210887f0b76) (w 0x12b425883af076e 0x6d453b880708ba 0x17342ec85e31102 0x14bc21c84350746)) (q (w 0x27dc49b876d1302 0x1eb44ac8a6b132e 0x1494443887d131e 0x220c43a808710ee) (w 0xce303800115b6 0x1daa1a7c1b5100d 0x2a2450543618d1a 0x8721fac945035e)))) (q (q (q (w 0x198425683ad0b9a 0xfd431384951252 0x79c011848f1102 0x21cc43d887d10fe) (w 0x263c4cb8a6b110a 0x10d421c87ad0eda 0x220c4ac89810a5e 0x2c94218402395b6)) (q (w 0x11740da88070b1a 0x8c1db84ad0966 0x1c7c4c7899714d6 0x221c43a803312b2) (w 0x8e000808710ee 0xfe405a81a91631 0xce53b84f309ee 0xe8a0f3c9ab0ca1))) (q (q (w 0x183c22e81bd837a 0x161c4bd88810a8a 0x27dc29288870c9a 0x79c43f898f126e) (w 0x5b407a421d8c0e 0x18541f4880709f2 0x117424085b7036a 0xe8c0de86650b9a)) (q (w 0x6e43f2819b0a4a 0x22042a288810c0e 0x21fc10e86271436 0x24dc4fb860703ce) (w 0x3d63d6876d131e 0x187c31180330a9d 0x11fc1fa86271436 0x10fc3e080f5110a))))) (q (q (q (w 0x29ac4c0852f0866 0x221c56d888312b2 0x21c43b80230002 0x4240538b068047) (w 0x1924101860f0c22 0x21bc2b68573008a 0x2b2407c83af13b2 0x21cc53d84bb096e)) (q (w 0x1f9426884c91086 0x174c2db403389b2 0x19f4383868507da 0xaac10080450d16) (w 0x3e407b886f13b2 0x15bc1d783bb097a 0x1854324862b0ada 0xcc22e84810c1e))) (q (q (w 0x1354421887310f6 0x13643f2887709a2 0x79c019c87f0a8a 0x1eb451b89f70eda) (w 0x22142958881131e 0x21dc443802313e2 0x21dc4f88763010e 0x1d92053c023010e)) (q (w 0x177c2f983ad0b0e 0x2d0207ac5c30b9a 0x183c32485f30b9a 0x11d401d80f50a86) (w 0x21f41ce845d0902 0x221444384d90fca 0x3b93e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150368757270354575453),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,2990441),(17,9150368757270354575448),(25,4126130650083085098029837674011175095282384985),(26,9150598482639705194624),(29,33801329037993981517499955140950225540034994053200),(43,129207784038539),(67,9150368757270354575451),(83,9150670523736236236894),(95,2028448950009426134912252296470546),(122,500934694865798787535545835861551336005712),(132,916177787583101432530488442964),(135,986383986577334406),(149,133605763907758),(174,981886983952629915),(175,14362591327),(184,120410080764063),(193,133605830877365),(212,7932883661052659376161),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(254,194621209362531),(258,1324087979945549830),(259,1324114368224616454),(266,819750800968704134),(271,7302553858654636807934968194465862),(286,1342104577746755594),(287,1342130966025822218),(292,837765199746654346),(331,833263249520951440),(343,931043344366741608341088960596),(344,2312442300355490579888528234397714),(351,837769598330101906),(352,1089973376620331187),(353,1089971177462849682),(354,1089973376486105234),(355,1089973376620322962),(365,126034796609696959604080660),(372,129207314391179),(377,1504253958830006342),(389,6789203555527439859766),(408,136351858475181),(412,109411771653769707727052827),(422,132507057742034),(423,95667981393953),(432,13318999609771288756258),(463,1085496717980950733),(464,1085497268139172013),(474,56831271424416542022587717750029475910),(478,12027736550504451858438),(492,8296332500252484392701897606357010),(499,7674750867052342616200),(567,12470404365078758055954),(568,12470512451469814947858),(569,12470512453668838203410),(574,136905574195431),(604,118211594076231),(607,2332724719933960997886116241883142),(621,136904969986222),(627,6937420966373282454330931436748870),(638,1094495120404332698),(649,316941969755201819257287737366),(662,13466573562360965169186),(675,194620672491619),(676,194621209395299),(677,16242262243),(679,15705358563),(680,16242229475),(681,10551929453568162258970),(709,111225898279994892151955529),(714,950355189021360262),(715,13282196222757367775272),(716,13282196226605859799080),(725,1080992019110232232),(726,1094504467595583690),(727,1117024664621220008),(730,500916914047728736808782219252895958237250),(735,16712098028),(746,269902968788159846498022473772),(747,1639371844329504812),(757,1080994218401956012),(773,71032472544649282401452185),(779,133605831139541),(791,1675403390463148084),(792,1675405039931916340),(802,1117027414004367540),(823,28992077918),(830,14351864145614343323654),(831,67707926288481080732336224),(832,14499438098204019736582),(833,14647012050793696149510),(834,14315123789751604543522),(835,963869287847886934),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,38689795660247137419395104),(841,3514655),(842,3547451),(843,27717009502),(844,20106703344301110340738612848971055138),(845,3186967),(847,8080642289267020898438),(848,3514649),(850,3318043),(851,3547421),(852,3383583),(856,2271889873848535090615370251567138),(857,4722789838828884672529),(858,14499591230488700059682),(859,14647165183078376472610),(860,14794739135668052885538),(861,14499591248083033849922),(862,3187043),(863,120406859243667),(864,3186983),(866,247616118703174372530829410332),(868,3186987),(869,4103511361208363789542352484517682080536657986),(873,851275998628741277),(874,3187015),(875,3383607),(877,119861130018911),(880,3547447),(881,3383611),(882,3416379),(883,3039547),(885,4722789838828884639761),(887,711649014735487006),(890,1933429),(892,3547457),(894,14429634631),(895,14647165200672710262850),(896,3285347),(897,3285353),(898,14942313105852063088706),(899,15052993570294320398402),(900,1630361895557636173),(902,3318099),(903,258938448185570069859020344979794796658025749128167458),(904,1035908187906162790),(905,3187019),(907,13208413754460270772294),(910,64984485594151535371345937),(911,3514703),(913,3187027),(915,1089951383434608754),(917,132506990485680),(918,136904701657257),(920,3514711),(921,827043686533885362014318592070),(923,3383643),(924,2842911),(925,8707705471585248583771),(926,3514715),(930,1080944184179867760),(932,13023977843319485825112),(933,3023201),(934,702641815480746012),(936,1116972981198831736),(937,1053922586415644778),(940,62870046267194771252543623),(941,2941263),(942,62871706699349633019265160),(943,2941275),(946,1044962122311327945),(947,4722803380414092361745),(950,3416427),(952,3481963),(957,13466573579955298959426),(959,614085967227491239036241526816),(961,129207314825421),(963,106390195001530327535157280),(964,3383667),(965,3416435),(966,35063092006408789468790858),(975,1585320401054597151),(976,16644423809),(977,122408203798455938494070850),(978,100949254004975754705297488),(979,1292566082363998234),(980,851275993191800859),(982,27918336094),(983,95663618760731),(984,2951794321361710825489),(985,23019389022),(986,1504311683257598026),(991,1089990971021230278),(1009,684627416971264024),(1026,1094503367010066636),(1042,113643749955257345633656881),(1058,10551960966121102983185),(1060,819735405792378934),(1062,837749804301860922),(1064,14315123807345938333762),(1066,981864992377716826),(1068,1008886590141939808),(1070,136905574195409),(1072,8412526043962317013138),(1074,14631157855),(1076,12765628835850292445210),(1078,11806492700365767835677),(1126,16712097976),(1167,1639370194860736556),(1168,95667176218673),(1169,1504264404458881094),(1170,196819561537603),(1171,196819561537571),(1172,16376537293),(1173,2629919),(1174,11843233051280771596310),(1175,9150621011627119288416),(1176,576512433376854048),(1177,10551947470165694996502),(1178,316941061880069820791631560718),(1179,3449209),(1180,3088705),(1181,11806425166162566578193),(1182,8264979067335235330075),(1183,1094503917638443206),(1184,13872496542763753201752),(1185,4722848419712995123282),(1186,4722911482202540408888),(1187,23690477662),(1188,4722803383716452892704),(1190,3481959),(1191,1914086473058533414),(1192,4722911475605470642232),(1193,74962256293719262832951494),(1194,8892375605098747134086),(1195,3547423),(1196,28723642462),(1197,269902968788123804504984715298),(1198,1080949679992578107),(1199,792347517355773034457127649312),(1200,118210788794503),(1201,86441664500191847218667534),(1202,118210788843673),(1203,123154966257695),(1204,73753441132045579415355603),(1205,911162559004888571988586995760),(1206,1020099166546597750554042433568),(1207,1094477525801844870),(1208,1396182408629731366),(1209,118211527385238),(1210,837771247731761298),(1211,16375980203),(1212,2629947),(1213,132506923630800),(1214,132506923581642),(1215,136905574195401),(1216,3514721),(1217,3481935),(1218,123155906568222),(1219,123155503915032),(1220,707150362641645626),(1221,123157785616442),(1222,123159933100122),(1223,28186771550),(1224,1445686270402904086),(1225,1445686270402805782),(1226,229),(1227,3449175),(1228,2810143),(1229,3383639),(1230,2596448045819238029366478682644505),(1231,2547999),(1232,1117010367546572857),(1233,9150593984536427307062),(1234,2892119),(1236,1117015865104793657),(1238,120410952876179),(1239,136905506963634),(1240,1094504467595583658),(1241,3383631),(1242,1441249196128043040),(1243,3416411),(1244,136350046101534),(1245,16175079629),(1246,136905372737720),(1247,136353804197974),(1248,16712098024),(1249,2744607),(1250,133605831123122),(1251,136355549806721),(1252,132505111470256),(1253,16644833409),(1254,1085494517078286505),(1255,16309387477),(1256,11678236767),(1257,1035930179346415677),(1258,1089973374874959933),(1259,136350046027871),(1260,95667310641286),(1261,8633787858466026315806),(1262,8929278060856559296542),(1263,8634085096041432768608),(1264,8265123215508995563547),(1265,118211795427475),(1266,132505111175335),(1267,74962293209726508034556072),(1268,8486340030308973068315),(1269,4722789838828884639758),(1270,16711983288),(1271,3481969),(1272,1117010367009792089),(1273,129206173802669),(1274,15033679967),(1275,3449203),(1276,3039543),(1278,28714165183877209697525786),(1279,2028448957264014187361744988487686),(1280,2028404384168011861222355525255174),(1282,1117021357562339383),(1283,1441255793197776928),(1284,136349642858551),(1286,129207784136843),(1287,93695625300314431248850994),(1288,1400683263504826418),(1289,8892393616199057277072),(1290,11806492734450561318944),(1291,132506923581610),(1292,958525),(1293,16376537323),(1294,13651108582383788974135),(1295,38687840089188797795008534),(1296,111838994275035351972724810),(1297,1540213),(1298,120410617634963),(1299,1933493),(1300,11585073225236054728730),(1301,1103514963975757970),(1302,1085497268072218825),(1304,4722789854223926706202),(1305,16711852220),(1306,131953073455153),(1307,3449191),(1308,118211594117267),(1309,15638208713),(1310,851282596235452572),(1311,8412728725739442626710),(1312,851282596168302748),(1313,15100797079),(1314,16712007797),(1315,16711065705),(1316,16710967353),(1317,9187577558973267345608),(1318,1914089222441615402),(1319,16616688732438838669006218255830958086),(1320,1085492869623087313),(1321,1933373),(1322,1013422079767593088),(1323,104575551798932479471476767),(1324,21542994014),(1325,103375480425478781741383687),(1326,1612416766616289350),(1327,133605361377430),(1328,129207314784410),(1329,133605361361050),(1330,16712106153),(1331,10551929440923711389721),(1332,2028466291749516060052333485178886),(1333,4722803383716721393696),(1334,4722789871818260496410),(1335,4722875449007474868272),(1336,247615514018863101733507317766),(1337,127007620407462),(1338,1099011915513651410),(1339,128657559011532),(1340,232749654376493142173167042574),(1342,131956496572573),(1343,7505387856700126030729720984199195),(1345,1121528813870252208),(1346,52593586392052479409504336),(1347,28455207006),(1349,132505111232617),(1350,118210789040281),(1351,104576031423286146070994973),(1352,86441664356061815668711446),(1353,68916704768357243251392650),(1354,129207784546506),(1355,1292563883072307222),(1356,2332709854981049872613224501952534),(1357,126458267320520),(1359,11437373169657520209951),(1360,13577380161132188991585),(1361,1085494518957400233),(1362,106390194929471083826978848),(1363,38689094625413994817773590),(1364,103916399607836),(1365,127008023060630),(1366,1089998118048161993),(1367,827042477460491792596444201032),(1368,1062978719844090057),(1369,133605831123154),(1370,136904768413865),(1372,1121530463809020113),(1373,15101198369),(1374,1121528264315805900),(1376,4722789853673566847002),(1378,1094492921246490777),(1379,4722789852024635015190),(1380,14430126215),(1381,38690090862213657397018712),(1382,15906644173),(1384,1121523315976364201),(1385,1067482319605629128),(1386,5801385696703180876570825733652504),(1387,14698561563),(1388,16712097966),(1389,4722875442960161013848),(1390,12618036868861905264722),(1391,120410281820299),(1392,1414162721943052317),(1393,1121530463809020129),(1394,1062978719844090060),(1395,1044962122311319752),(1397,28412487194336262801801230),(1398,12322934004627232448586),(1399,15101173963),(1401,1121528814205984976),(1402,14698496027),(1404,7932991760089106620449),(1405,134156526633164),(1406,2028456387322249135360833805762570),(1408,123709018054801),(1409,576512433108418592),(1410,4722789838828884672534),(1411,12507189738243388162054),(1412,98967724851368),(1413,13577380161132188532753),(1414,576512433376919584),(1415,86441553801698162977775641),(1417,1878060425422848074),(1418,72541969292404122800586784),(1419,1085494518957547718),(1421,14698102867),(1422,14697521179),(1423,120410617815245),(1424,16712040661),(1426,14698561611),(1427,14295916732),(1428,14697521227),(1430,14430027799),(1431,13355960682703672369226),(1432,1666466560019808338),(1433,1666466567536140370),(1434,13318999627365622546498),(1436,66193411413770016058294294),(1437,14429634643),(1438,16711065657),(1439,16443605173),(1440,136355684122836),(1441,3039579),(1444,14430027859),(1445,14429085767),(1447,7018540731793652806057205135269962),(1448,503678057627796674783938580335646133010491),(1450,901329760518984575619112189995),(1452,1630433372470599754),(1453,127008022667399),(1454,16617053857906804222867422093053648906),(1456,837765198873780275),(1457,316947410253463010211216949335),(1458,292671749506479785424231733797942956073040),(1459,118211594150041),(1461,1666456664415027250),(1462,132506990485703),(1464,95667712958497),(1465,11806492721256757395481),(1466,1085494518957662409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff449181a90df9 0x17cc2e685c307d2 0xec43f85510b12 0x8c043887713e2) (w 0x1c7c4c789f7110e 0x26042998a8713de 0x220c21e800112b2 0x2c94491403b814e)) (q (w 0xd3a0dec4b7075e 0xf1449183e90d3e 0x21dc4f88af9075e 0x8c26c87e5010e) (w 0x25644c085330e3e 0x40538883087a 0xec4408033110e 0x8c04389f1110a))) (q (q (w 0x263c4fb8a37110e 0x13f2019c7ad0eda 0x68c1f48807029a 0x6a41d788271246) (w 0x11fc25d84b716ce 0x1c7c4c085330066 0x29c441843d12b2 0x21c43b89f10002)) (q (w 0x221c01184d90fca 0x16141ee857c8003 0xce1a586668047 0x12f201dc07513fd) (w 0x1bc41c94087878a 0x13e405b848a814f 0xea41fb878303cf 0xd2e5288536843b)))) (q (q (q (w 0xe9c000887910fa 0x44dd8878869f 0xe741a78034873b 0xcfa01ac00110f2) (w 0x3c244434f8b66 0x112452a439d8802 0x1efa1d1c537089e 0x2cea1fac3a707b6)) (q (w 0x11743094421819a 0x13e227ec4f709c7 0x14ec43c452b87d2 0x2b345a0452f8002) (w 0xea400088790b1b 0x18162f18b408ba7 0x443c85d314a9 0x10cc2288a848ba7))) (q (q (w 0x17341d185371106 0xe9c00088791682 0x100c27c45d38ba6 0x29dc245800f016e) (w 0x1a7e38e88268ca3 0x110437dc2850bf1 0x251450c838e8dfb 0x199c1ab8b148e3b)) (q (w 0x10cc2288a850b9a 0x66c2e9812b0a6e 0x21e401a88830a5e 0x1d450040018002) (w 0x6640778594806b 0xfa41fe842d00da 0x1f940a284f709f2 0x66c0da81b9100e))))) (q (q (q (q (w 0x10f454389830257 0x1b3411f452f9106 0x3fc04345958d6e 0xf0407f84bc8ba7) (w 0x1ade1fe8a9313b2 0x1972366c9470a65 0x9845848763845a 0x166c33385ff0c7e)) (q (w 0x29123b4c5d91436 0x11741d686130b42 0x201a3bac4f714c2 0x4840a2834106ba) (w 0x27dc37284db0eea 0x21bc154898f0f5a 0x21f41bc837d10e2 0x1caa3bac001104e))) (q (q (w 0xd5c1fb83ad136a 0x286c33385c30c7a 0x21423c2c87d0bb2 0x1024389c7330e26) (w 0x10f457684c7076e 0x120435b4793892e 0x21f427b84f914c2 0xaa41ae83408d6f)) (q (w 0xde41be887110de 0x1eae15686128f37 0x12c38a86270d06 0x248c21787331496) (w 0x12f422e83af0782 0x3fc564850b10e2 0x51400b880702aa 0x1e4c43a86b7021e)))) (q (q (q (w 0x220c21e85330a6a 0x260c4c086f90f0a 0x2a1c4ac866f13ee 0x1dd443f8551131e) (w 0x210c439887b10fa 0x16c443b8827110a 0x1da429747158002 0x922297c001104e)) (q (w 0xff412e81b51552 0x176433385c30b8a 0x220c21e812a8e67 0x154454389830e66) (w 0x21dc41387150a5e 0x14be0da85328257 0x165a095c12b10f1 0xc410a4715966a))) (q (q (w 0x15ec1be89e50063 0x29da3bac59b0afa 0x184422e86271252 0xde45b049298c2a) (w 0x11741f48a20928f 0x24a24a5c4f709f2 0x15144c789f7128e 0x10f4441877510fe)) (q (w 0x1dd600088810866 0xc62be80310af5 0x189c1ab834f0c21 0x17cc2e686610cce) (w 0xc42c3859b1106 0xdf44a3872d10e2 0x27dc37289ef06f2 0x22144c787ad150e)))))) (q (q (q (q (q (w 0x1e6c40349298002 0x1db44a58121028a 0x263c3d689f70dca 0x1dd4494887f0a8a) (w 0x21dc440854b110a 0x4ae095882710f2 0x10f44ac89810a5d 0x197418080308a5f)) (q (w 0x12d2180c57d0e5a 0xeb23bac46b01b6 0x10d401d479b8b4a 0x10a421884610872) (w 0xedc52d8775095a 0x14d43c985328077 0xedc59c842f030a 0x260454389830b62))) (q (q (w 0x9223c9c43d12b2 0x16843b2492980b6 0xefc24084b68ecb 0xfdc1fe83ad13b2) (w 0x1d45ae494790fa 0x1dd401d84310982 0xee21a8439076e 0xd0a1a9c3531251)) (q (w 0x2ccc32b4929824e 0xeb425485a10602 0x269e1f483f70852 0x1e7a0f3c1e709e5) (w 0x21f443a81e7134e 0xb42c149a7910a 0xeb404383c50b42 0x251e43e83f7128e)))) (q (q (q (w 0x29944f982e31611 0x183c31386650cb6 0x11744a380f50a86 0x221443e89a7037a) (w 0x1da4441843d09b6 0x17844f9866681eb 0x18fc1968b08928f 0x16d42c386570cba)) (q (w 0x125c26584c70fca 0x21cc43d85330a6a 0x27bc4c080f4934f 0x2a1c4ac89f71306) (w 0x1e1207ac001131e 0x2cc432b47338e66 0x16d42c385670f0b 0x6a429a853309a6))) (q (q (w 0x12dc25e87e508ba 0x10a41d783b30c16 0x21cc43d83e907fa 0x172a0d4c43d0b62) (w 0x6a427c894706a6 0x21cc43d879310ea 0x27bc4c1898f13ee 0x220c4ac8981150e)) (q (w 0x21dc33786f90e66 0x3d443f85510002 0x21dc0958879110a 0x6a6111871481eb) (w 0x29da1a9c14909ed 0x166c180460b893e 0x1c7c01d84288e2b 0x2b5201dc3b70e62))))) (q (q (q (q (w 0xfa427d812114ce 0x189c307845d0076 0x15b42c3865d0cae 0x210c439887b076e) (w 0x291c2b6403b8d26 0x12f422e83af0c1e 0x48458280cd0976 0x401d88751296)) (q (w 0x263c4fb8a3712b2 0x6bc2a287ad0eda 0x438a803b90fe 0x21c42558a908e67) (w 0x2c241f4836b1246 0x1b1431e863f03ce 0x17342e786610cce 0x21ec2c385a30be6))) (q (q (w 0x125c21e887710e6 0xe3a3c9c875098e 0x19442f489ab94a6 0xb9c196863d1612) (w 0x1e4c32e8657061a 0x443b88810256 0x21e443a84cb0fca 0x1c7c34987810de2)) (q (w 0x10f429a853312b2 0x4ac2a587331106 0x1a5c3a3888510ee 0x1e4e43c80f51102) (w 0xdac403892910e1 0x183c58485b306e2 0x199c313863f06ae 0x168c2f985cd0cc2)))) (q (q (q (w 0xc0c10a45b38b0e 0x12f42c0802d0452 0x11742d983008607 0x1a5c3c08793037a) (w 0x263c4fb89590e3e 0x220c21e87ad0dca 0x3d4440854b0e66 0x21e444288770256)) (q (w 0x21e409581af0002 0x4ac43c88850076 0xee43b80f51102 0x3d631f83230cb1) (w 0x199a095c3f71529 0x16ce2f081bd86d6 0x1cce31f83670cc9 0x10a41d383e903cd))) (q (q (w 0x21d410e83b714aa 0x9742a885c88f27 0x43c0c98373010e 0x5a41fb821d02aa) (w 0x199c3e0863f0d3e 0x177c2258a610cc2 0x10cc29d819b043a 0xec43b80010a6e)) (q (w 0x714114832e821f 0x29cc413865d06fa 0x198443f80730c7e 0x1c7c2e68793085a) (w 0x79c1f48959150a 0xe8c44184330a76 0x11443e083e1074e 0x429b810f14aa))))))) (q (q (q (q (q (q (w 0x1ada0aac03b10ee 0x5544b9869f0326 0x43c52a84510f82 0x14dc219853b0336) (w 0x1a7a087c03b10ee 0x1f0427c81e7032a 0x66c1d4844b0826 0x21dc29b84330a76)) (q (w 0x27dc30741558076 0x21fc2a2869f931e 0x195c32e86270606 0xf841ed845d0ca2) (w 0x55452a8a77074e 0x14dc08788810a96 0x21dc01d8001110a 0x43e03989348077))) (q (q (w 0x12d20aac5870af5 0x220c1dc843d07b2 0x189c051847d14e2 0x15942a3860f0c2a) (w 0x1d5438384671086 0x21cc43d83eb0e0a 0x1ade191865a8607 0x199a3c9c72d1611)) (q (w 0x2cc243bc5e106e2 0x161c3aa86570a8e 0xed41d885b50e0a 0x201c43b89a70a52) (w 0x21ec28084ff0a06 0x119c2b285b110e6 0xed63b48883087a 0x13a426384c10605)))) (q (q (q (w 0x27dc1da8b6309d6 0x1e0438f87310e7a 0x1a5c4ac898f0e8e 0x221401d800108ce) (w 0x2181c8790b62 0x150c39643b58ed2 0x189c31f860f1612 0x199453286d28a53)) (q (w 0x1bc42ef89aa8da7 0x6e41df8697075a 0xcb411487e50b06 0x2c242d1865d061a) (w 0x201c43b86d30c7e 0x136e43e850309b6 0x2b6c0dc8b650fc9 0x1a5c3a385330336))) (q (q (w 0xec181887509b6 0xed4441843d0002 0xc9c584430390f2 0x17cc2c3865d01ea) (w 0x1b4a1dac5cd0bc2 0xf6404f86130c4e 0x12d429384c70e0e 0x21ec23383b7095a)) (q (w 0x13fc280884310e6 0x17fa26dc503100e 0x1d8e2ec85a70ec6 0x7ac1668a0f0c21) (w 0x1f940dc827d071e 0x161c32e830d065a 0x17dc2f9886f0e0a 0x21ec2e683b50b16))))) (q (q (q (q (w 0x220c10b884310e6 0x8fc1a142178ec6 0x1ddc1f884e50d92 0x17cc1d9891f1246) (w 0x9f432e85870b6a 0x21ec1c78391061a 0x10f427f850110e6 0x162e01f811c876b)) (q (w 0x1f943e080f3065a 0x6bc0dc81bb104e 0x21c41ab83b50336 0x10f410b873b0cce) (w 0x18fc58487631106 0x136c43a86d30c4e 0x13fc281880710ee 0x443c85b10a02))) (q (q (w 0x1c7c34b87810de2 0x27dc34789590e62 0xec3d686e5131e 0x85e181887f110a) (w 0x15c4441858712f5 0xf640108433087a 0x2741f5870714e2 0x13a425a84c70982)) (q (w 0x119c1db8b6309d6 0x1c7c421887310f6 0x28dc4ac873d0e62 0x276442803b131e) (w 0x286c12d863f1611 0x2b942e284130c02 0xed62ec87630b86 0x2c2426dc32d16e1)))) (q (q (q (w 0x161c32b865d0c7e 0x16d62e685e10be6 0x247c26984d70ef5 0xeb412b87e5080a) (w 0x16a42fc85f316ca 0x21cc43d887d0b0e 0x66c56d80010f02 0x1a5c3a3843d0a66)) (q (w 0x136c32e46d38076 0x10f42998b090da6 0x18fc31e86970e8e 0x2ac42d544db8002) (w 0x21dc40346d38aa2 0x220c2d884db0a5e 0x21d426f8551076a 0x21fc01d8217013a))) (q (q (w 0x27600088790606 0x27432b8a650da5 0x220c21e85330b6a 0x1d1c3c08217076a) (w 0x21e418185510d2e 0x27601d84df0002 0x85e1d383a914a9 0x183c12e85430b89)) (q (w 0x199c33086270a52 0x2b92181ca550bbe 0x14a430785e10a86 0xe942d086570c4e) (w 0x137c4c789f70606 0x22142338001013a 0x35c43743038076 0xcac19183b58fca)))))) (q (q (q (q (q (w 0x2c2226dc63f0cb6 0x177c2f08a550b52 0xa6c17a830a8a53 0x33431386550c26) (w 0x136c294866103fe 0xbd62c3857108ce 0xc2e193832d0769 0x172409683e909dd)) (q (w 0x16cc12e880710e2 0x2c242f0866710ee 0x119c26d865d0616 0x28dc4fb84b505ea) (w 0x25644c787310e7a 0xc0c43f8551076e 0x274442803b08ce 0x1e0437d42f58002))) (q (q (w 0x10cc22587c10d2e 0xe8c52a88830a6e 0x137c3df858707ba 0x21d404e82170076) (w 0x66c503430385ea 0x29542ef853b0cce 0xfd429b430b861a 0x137c34b86f10616)) (q (w 0xbd443a865d0076 0x27604e83030002 0x199c1b783711611 0x1c3a17ac503100e) (w 0x250c56d8467079e 0x248c2f985cd05ea 0x166c2d18883087a 0x442188730aca)))) (q (q (q (w 0x1e042c3887907de 0x256439e871f0d2e 0x221401d809d1102 0x8ec236868a8607) (w 0x1cec383887116a2 0x21cc43d850109fe 0x16dc2e685bd1086 0xc2c5a489428617)) (q (w 0xedc1dd83b310ea 0x21fc2a2856d075e 0x28dc4fb876d0606 0x25644c787ad0e7a) (w 0x27444083ef110a 0xc0e2c388790076 0x6a2185c5e50f25 0x248c2fb85f307a2))) (q (q (w 0x17341858883087a 0x1594323887310f6 0x15ec21987b48353 0x8a42c0430b8bfa) (w 0x220c49183af05ea 0x197431f81a90616 0xbd627f85010cae 0x21bc1948b730fc9)) (q (w 0xc3430883350552 0x21c432b865d0c4e 0x16dc2de85cd0e76 0x1db417a887f0a8a) (w 0x1bc43c0871f13ee 0x1a5c4ac898f0f5a 0x22041f7854b110a 0x443c803b013a))))) (q (q (q (q (w 0xc2c44142f58606 0xeb420281a9169e 0x119c2318875155a 0x250c3c0871f0e7a) (w 0x137c43e869712b2 0x22041f7854b110a 0xbd443c803b013a 0xc0c32b863f0c7a)) (q (w 0x1ebc09e41a98002 0x1b3c1aa86a50f52 0xa6c19d8871047a 0x13432b86270c22) (w 0x16f4090823704a2 0x1db423684ed0b6e 0x1eb44a1873d13ee 0x21fc2a28959131e))) (q (q (w 0x418182f50352 0x27444083ef110a 0x1efc43a413d8076 0x14da0d4c3af076e) (w 0x112c49042f58866 0x295417a85f90a6e 0x220c34b8781027a 0x42c3859b0b42)) (q (w 0x404e854b0602 0x87c00c85d68603 0xf5420785ef04a2 0x10a42b685b70b7a) (w 0x1eb438f8a370eda 0x15140d48959131e 0x4f410b830110fe 0x21ec04e888107de)))) (q (q (q (w 0xec26f80010c8e 0x118c25f4019910a 0x2763c587ac8077 0x4f63d9846715b9) (w 0x1ada0d4c4330c01 0x99c33242178c6e 0xc06069818a843f 0x232181c41509e5)) (q (w 0x178c2df430b80ce 0xed623d83a3875a 0x60008ad90031 0x92200cc9690c3d) (w 0x1ad436843d584be 0x18f45254287850e 0x127c1d643f5874e 0x18541678630897f))) (q (q (w 0x18f41d642cf8c1e 0x14a655e83ac89b7 0x2d02297cb210759 0x2ea2b8c3ad0bbe) (w 0xa0c34640c38186 0x8042b7458184fa 0x38c0c745b58b1e 0x17be24184ba8b93)) (q (w 0xafa352c0e31265 0x1c143cb46b785be 0x17cc3a585348da3 0x1bee24283528da7) (w 0x184a387c7490a69 0xea4302473b8c4e 0x168c196865c8c0b 0x194c2f883928e93)))))))) (q (q (q (q (q (q (q (w 0x260449b86f10a6a 0x1d2e4ac898f0d2e 0x21e23b4c63f0cb5 0x34c53c477b8cf6) (w 0x433c88828f27 0x1ebe29b877a8f53 0x23d9c63b0cc9 0x17ec33047af8f5e)) (q (w 0x1ed643e8a510c7a 0x195a3e0c71f0ee5 0x21f4528863d0f6a 0x1dec3d487af0f42) (w 0x1a541a140018002 0x18f455c852e8ef7 0x1e865288449089e 0x13aa20bc41700d5))) (q (q (w 0x15344a947a9825a 0x1ed64d4864e8f5f 0x201e01680b303bd 0x126c169809b017d) (w 0x13ac11082550216 0xe3c1c8816702ca 0x1d1c37c86a70e6e 0x212204dc35d0e9e)) (q (w 0xc8444f40bf8282 0x5062a685ca8217 0x2fa0b2c3ef09d9 0x4cc34540bf8286) (w 0xc6c1c74167825e 0x11344e4425586b2 0x4c008884885a7 0x160a24dc00d112a)))) (q (q (q (w 0x2dc27946a784de 0x8242be484389f2 0x6a62e681a890df 0x1002438c3ef0b79) (w 0xaba43dc5c5082a 0x225424d46d18da2 0x5e4054817c8937 0x984131866690fb)) (q (w 0x2206130860090ff 0x220e094851d0319 0xc3430789f905f9 0x247e32b865d0c4e) (w 0x248625b88070979 0x24a60f8828b13cd 0x287a4b4c41308b1 0x78a4d3c66d0626))) (q (q (w 0xb8415f49ab8162 0x26ee312861f136b 0xd741898993071d 0x11fc31249938cda) (w 0x187c17086249393 0xafc31249d988fe 0x27d24ecc47f13b2 0x8ac10a49e586fe)) (q (w 0x264a10ac57b0b0a 0x6cc1c849938362 0x54c33f49f186ba 0x21e64f288788cff) (w 0xf562e583d50b85 0x1f8a43cc51510f1 0x183a4f2c7ed01f6 0x1b9c30949f58a8a))))) (q (q (q (q (w 0x280e154861293f7 0xbe2503c78b0c25 0x15545004a0b8552 0xf7425e4a0f8736) (w 0x2994171832e943f 0x51427c4a218cb6 0x291653183ac945f 0x15f2523cb2709ed)) (q (w 0x10cc5454a558b36 0x299e2a288e094b7 0x198a53dc5450c21 0x157c43085e106d6) (w 0x299432b897505ba 0x188430f80b90cb6 0x10542e54a818c66 0x11043d84a858b8a))) (q (q (w 0x2a2e22085f89513 0x1b4e33b843d0da5 0x2072549c4410f99 0x2a56458883d024e) (w 0x259a54ec5dd0b89 0x29e2554c19b012e 0x10f42164ab181c6 0x2a8633b8aa0956f)) (q (w 0x2414008800d0e4d 0x44006884c8e4f 0x20e255ec0131156 0x443774abf876e) (w 0x20dc0098837001a 0x2b3e01183c69587 0x15f256ac54d0b09 0x87c3304ad98a9a)))) (q (q (q (w 0x9042f085c4843f 0x239c26c87ee95b7 0x229c281880a95bb 0x2bc62ec85fe95d3) (w 0x198a57bc3ef0851 0x151444b4af98c66 0xfc41f58a6895ff 0x12ec564810487e3)) (q (w 0x112c22883ac820b 0x2c461208a9c9613 0x2b0a58ac5890be9 0x45a58cc293052a) (w 0x2cfc50d4b218082 0x166c2ff4b238bb2 0x22062f28880964b 0x1caa595c5e50ccd))) (q (q (w 0x2cce2f28b2b04c2 0x1004005815b09ed 0x15dc13b80590102 0xdac12e8a9d13e6) (w 0x199c13085ff06e2 0x18f4494849f0892 0x1794413866114a2 0x1c7c2164081906e)) (q (w 0x24a628d83ef12b2 0xebc2338921105d 0x10a4277827700c2 0x24a438f873d00da) (w 0x146c09683ef12b2 0x29dc418815d07fe 0x20fc4dc80811076 0x198431c849f0c7a)))))) (q (q (q (q (q (w 0x9742198a510892 0x20ac1b8880104ca 0x199c130882706d6 0x1f7a030c8370bca) (w 0x20a40218313023e 0x32c0ad837b0012 0x7c40fb84f91086 0x14cc2818831061a)) (q (w 0x256437c8981071e 0x25a433d83a90cde 0x21e4419845903a6 0xd5c219882700c2) (w 0x20043dd81b306d6 0x1794599866706e2 0x14cc04d8a6a80c3 0x20d44118503025a))) (q (q (w 0x56a040c67b036a 0x26e27984f700ba 0x136441787df13c6 0x17fc2c3870f0992) (w 0x198424f86271082 0x19ec04088310a5e 0x21e441983ad036a 0x20040308455089a)) (q (w 0xdac1b882611056 0x20dc2198b330cce 0xd9c33140618bca 0x18fc32b40818c7e) (w 0xd9e1b681d083a7 0xffe32f8665065a 0x20ba04ec09d0c21 0x132c34f845d096e)))) (q (q (q (w 0xeb44a489dd07b6 0x15f42f184331072 0x19ec0dc85ff0c06 0x1f7c1a588791066) (w 0xcb4116883f0a96 0x189c319863d0452 0x169c3b18a650cba 0x248641b87331586)) (q (w 0x20e415489dd0139 0x8a4193857d1052 0x169c3b1865d0a96 0x20ac319883f0c4e) (w 0x149443c867b1242 0x18f4532409d94ca 0x20cc41b834b1243 0xb8c332409d813a))) (q (q (w 0x198a54ec63f13e7 0x2a7432d4b338bb2 0x2745618b358c7e 0x2cde31f8660813b) (w 0x2ce63d689b702c9 0xeb259dc3ef1061 0x1d6c2b64b3f88a6 0x1efc00583c88eb7)) (q (w 0xdbc3324b45891a 0x2d262d1857c968f 0x8c5a6c4bb078d 0x153456182490412) (w 0xf745a64b4f80be 0x2d3c0f882410062 0x2e415c82bb0162 0x2b0a5a6c54d0016))))) (q (q (q (q (w 0x167c333860104c2 0x7c41bd8248969f 0x18ec15f8b4f0b5e 0x10041d484130032) (w 0xf0c1e28ae70b82 0x153402f8b4d0dde 0x2ace23d8ab2969f 0x2d3c1fb8b51875a)) (q (w 0x20dc5a686ef0786 0x2d361a8805f0a9a 0x2d3e1e3800b0911 0x2d4e1e284830ddd) (w 0x2d3e1d683f7169d 0xf0c57284850ddd 0x27145a98b4f074a 0x170402f8b4d0c4a))) (q (q (w 0x1bba2e0c54d106e 0xe745a6c48507fa 0x2b0c1048826873b 0x187c31282e10bc2) (w 0xefc1e18023073a 0x170454285c5074e 0x2a145a8839d8a9a 0x2d3e2a688370b82)) (q (w 0x10040048617078d 0x2a141ce83ad169e 0xe762a688370b82 0x2b4c2e0c54d0c2d) (w 0x2d3e1ce85ad106e 0x17cc21d84370da1 0x1cbc4cd89ef0f3a 0x46c3ef84cf095a)))) (q (q (q (w 0x19c4119845d0942 0x18e441e85af0c3e 0xbc569848f0bb2 0x2b9c1e38587004e) (w 0x20c428d8b4f105e 0x181c41a882d106e 0x173442083af0a9a 0x2b4a013c39d0b5a)) (q (w 0xe742d688371566 0x209a013c0270a9a 0x15341ce85cb048e 0x189405a84fa805f) (w 0x133c4ce43c7890a 0x201c056811b0fbe 0xf5415e862508ba 0x8a410582091052))) (q (q (w 0x18ec41e8ac30ce2 0x172c2d6825f0bb2 0xf1c00c86270a9a 0x20bc0af802f0dde) (w 0xefc1e183df0046 0x21041ce8027074e 0xacc54040198a9a 0x25dc4d840278c42)) (q (w 0xacc5688ac30bc2 0x15343198a810c42 0x82e29b8878805f 0x2b0a00cc02f0031) (w 0x91c12282150306 0x15342c2822b0012 0x922122c019127e 0x2e415b86ef0422))))))) (q (q (q (q (q (q (w 0x7dc31d861f0c42 0x91400c854d0b0a 0xace0308600848b 0x9145618241104d) (w 0x24fc2a685850456 0x1e6431742458032 0x110404887ba856f 0x1e042fa85f304f2)) (q (w 0x14c418851b0d2e 0x8443778b4d00ae 0xf9431d861f104e 0x16bc561867107c2) (w 0x17642f08841107a 0x16141158587005e 0x17342e58019127e 0xbe2a682450b8a))) (q (q (w 0xae402bc5e11585 0x6449f85850456 0xbc2a682450b8a 0x188431d8056805f) (w 0x8ac12285c5005e 0x153400c893f0b0a 0xbe02e81608033 0x210202bc3090979)) (q (w 0xc4c58140918cba 0x2a1a122c1b90cf6 0x1fa215cc545129e 0x1f7a15ec8b5099e) (w 0x2e4162430989b2 0x116a162c2e10c36 0x2a6a1cec3a70752 0x1aa1e1c4b707ba)))) (q (q (q (w 0xc1c4da43c7883a 0x11dc25d861f0162 0x6441f43dd938a 0x19e41428a6e8033) (w 0xc060ce830087bf 0x259c3dd81bb1065 0x17d631d8b46883b 0x226a30dc5df0ccd)) (q (w 0x8dc2e3472f887a 0x253e0938808904f 0x2122321c6430759 0x105a075c0eb01de) (w 0x3c407540ef80a6 0x3c628e8a5681d7 0x2a3a20bc01310c1 0x146c3d248618a36))) (q (q (w 0x211629188448f4b 0x1dd228ec51d12c5 0x67458747758a42 0x172629085c8833b) (w 0x283a369c5150da5 0x19dc3c3496383ba 0xeae1d583f48f0f 0x2b2a09ec51b0279)) (q (w 0x155c34c43f58ce2 0x1c3e339870e8d33 0x2ada3bfc9c70efd 0x14543c349678a2a) (w 0x250e28d89428f0f 0x24c2365c6710d95 0x22ac55e497786ba 0x24005815a9157))))) (q (q (q (q (w 0x267658485389337 0x1ee24dac5450add 0x15842ff4a0f887e 0x17c1244a578abe) (w 0x81202fc5c50b86 0xd842cb42498d86 0x165e1b9866486c3 0x3400880130ea1)) (q (w 0x2b3c2c249099212 0xace2f282b294df 0x183a547c49f0975 0x4c0f24ab388ce) (w 0x15762ae800d0022 0x1f6255bc01303bd 0x1ae43764abd8882 0x2b2e2c4864e8ddb))) (q (q (w 0x1a2a567c47f1591 0x1a2a091c1250246 0x53c27c412581a2 0x2b462c08706829f) (w 0x1972569c63d0cb5 0x1e2c3084b0f87c2 0x2d3e35a8248969b 0xbea5a8c3b70ae5)) (q (w 0x1c7c2184b538552 0x3fc4f24b5792b2 0x4c3f140ff894e 0x1fd400687f50022) (w 0x11744fd834493cb 0xd1627c84f30242 0x4c008800d0ea5 0x340f0475391fa)))) (q (q (q (w 0x49c40848fd8026 0x2d760c6851d13f7 0x2362018c59b0061 0x4dc4fd4b5f87de) (w 0x38c06987ec93f7 0x2d8e33986cc96c3 0x44009800d10b1 0x5dc028806a96cb)) (q (w 0x19cc4a4406b82fa 0x4b409b880096cf 0x2bde28d8af696d3 0x202a434c51b10d1) (w 0x3544464b6f8252 0x525b8cb610fce 0x23ac5b240158022 0x4c006871091d7))) (q (q (w 0x1c9a388c8f90022 0x148c57547278026 0x2bae1ed853691f3 0xc025b2c0e305f9) (w 0x69c1c74b73824e 0xb540f54b778626 0x272a5bcc55b0436 0x119c5014b7b8c7e)) (q (w 0x57c0938a309407 0x157c32b4b7d905e 0xfbc485455f8ac6 0x2dfe217842d076e) (w 0x246a5c0c22d0531 0x20e25c1c6790cea 0x2c0a5c2c7f7034e 0xedc2174b03862a)))))) (q (q (q (q (q (w 0x22345b88a98970f 0x2e261fe85ca9533 0xe3a552c4d51549 0xf6c5734b8b9342) (w 0x84103457b8af6 0x1a143608206971b 0x175620885d4971f 0x19f25c8c7710b71)) (q (w 0x166c32c4b938266 0x2e5621e89488cb3 0x2e5e186865b1341 0x15f25a4c2091691) (w 0x11543004b998b0e 0x1dee3bd866e9737 0x1a5a5cec1cb0a75 0x6bc5864b9f82be))) (q (q (w 0x66c29d4ba18a2e 0x1bc40c0838e9747 0x2e9634b8a31158e 0x66c0d7853b1191) (w 0x1b6c09b8a30974f 0x122236dc82f118e 0x19f25d4c625138a 0x8dc13b4bab81be)) (q (w 0x1b45d7c1ff175b 0x63c17b833f1763 0x1bc435486d70dc6 0xdbc1b8868685ef) (w 0x2ed62cf8af09767 0x2ede18688cd1341 0x2b423d9c7b30d0d 0x21143e44bb98886)))) (q (q (q (w 0x1be43198b8a9777 0x19ec43c866f0cca 0x57c1804b8b9192 0x2ef61c586f10d52) (w 0x2efe5828337158d 0x2c325e0c06d1759 0xd5c43c88c90cf6 0x2e7c3784bc3973a)) (q (w 0x2f0a5e2c38f173f 0x2e745c54bc3976e 0x1e74111864e9717 0x19f458186970d0a) (w 0x3641ac835b0266 0x2f1e33a8bbf01be 0x193c0c682230069 0x1a5c337879d12ae))) (q (q (w 0x213c46588b71606 0x36406f8bc70cea 0x232c45b8879177e 0xd641ad8675109e) (w 0x235c4d08b8b173a 0x223433286270c66 0xd64518bc3105e 0x2dda3d9cbb30f65)) (q (w 0x20bc44687ed173e 0x18cc5324b8b86ae 0x2e2c33a88d71787 0x29645bb4b8b9766) (w 0x1fb41898b71177e 0x235c33a815f111a 0x20bc5c586650c66 0x24c201ac0351146))))) (q (q (q (q (w 0x296643c88c90cf6 0x1ea25c5cb9f0721 0x2edc5864b9f8a06 0xd74464867b10f2) (w 0x2f125dbc8a3101e 0x228c407835d1342 0x196c46b8675006a 0x1984133837305c6)) (q (w 0x2eea5dfc0350cca 0x1bc429d86a9039e 0x235c4d08675071e 0xd745db8bbf0c66) (w 0x20bc01a880f024e 0xd745de4bb79146 0x203c3f68313024e 0x2ebc1a14bbb905e))) (q (q (w 0xc040c4899300da 0x49c1ae86a90dc6 0x286c23e854e8313 0x235c4698633135e) (w 0x1bc45bb86750cf2 0xd745dd82790312 0x2dc4417880f0fda 0x22344518035176e)) (q (w 0x9e452c4189905e 0x12543184993973a 0x29663608684892b 0x36406f80490cf9) (w 0x4dc499851d1582 0x1f2422383de975f 0x1a1c147828d11a6 0x18fc33385cd04c6)))) (q (q (q (w 0x19ec58188d70cca 0x9e444688791192 0x23221efcb9d06ae 0x264a5dbc67b173a) (w 0x2e5c5d243df87be 0x264e44688d50552 0x264c33a8a6511ad 0x13f24c9c6651766)) (q (w 0x1eb4518878b0242 0x264c3138bb70db6 0x223446a82a9105e 0x197227ec15f1146) (w 0xbe236dc32d0b4e 0x8dc188827703fe 0x1474560868500da 0x25643498137175e))) (q (q (w 0x282a4c9c66f0dc2 0x9dc4b181ff0622 0x37c11b806d0092 0x2c14560818d01b2) (w 0x264c46384f70242 0x1b84308861308ba 0x2564337878b0d26 0x213c46588b70f5a)) (q (w 0x189c5db88d50552 0xd5c1ad83590cca 0x228c0af83df09fa 0xf7e0c4882f111a) (w 0x223446a82a916f9 0x11542a0484f86ba 0x21143e481cf1327 0x19e446488d316fb))))))))) (q (q (q (q (q (q (q (q (w 0x1ba4349884f0cf6 0x203c1ae81270682 0x2354154882f07be 0xf7e451888d0312) (w 0x19925c5c2791715 0x1a1c5cbc2df05c2 0x19e4469828b051e 0x26845d24b8b9716)) (q (w 0x2e9614d888d1146 0x18cc3328a651765 0x20bc0af84fd174a 0x2ec419e4ba587be) (w 0x1b5c371818d12e2 0xe3c4fe86f10d52 0x49c44688d71342 0x19941338a409343))) (q (q (w 0x213c4d086330b7e 0xa6c4178ba5101e 0x213e45183df1716 0x18cc2df8ab90a81) (w 0x19e446984fd0396 0x19d446b867b1192 0x1a4c5be44fd909e 0x203c09383410dd2)) (q (w 0x19e446488d309fa 0x20bc451884f0cf6 0xf1a27ec3df0536 0x5dc0bd866b0392) (w 0x2d405581f705c2 0xb0616382c1001e 0x5ec0e48269078d 0x3c05a80ab02ee)))) (q (q (q (w 0x199c30c82c51376 0xd7440782c10cca 0x228c1ef84fd06ae 0xaa40c488d48157) (w 0x62644688a30536 0x2dc413c89910715 0x22343f68313105e 0xc4c17b8b7684d3)) (q (w 0x1fb44468b71134e 0x179453287b28583 0xb1646b86330b7e 0x1c44b182d90219) (w 0x18543e48281010a 0x14ec22e81cd0c26 0x231c12684f711aa 0xb14090812f0266))) (q (q (w 0x62c499833f0716 0x1a4c372878b0de2 0x1b7c36c86d70d42 0xbec53c88c911a6) (w 0xb0433d86750cf2 0x2dc44d3831304d2 0x2163f6888d105e 0x203c09387a716e5)) (q (w 0x20bc5b889a7010a 0x138a042c88d0fda 0xd4407410d8c4e 0x624055808506ba) (w 0x2b5c54c40359146 0x189c309845d02be 0x1e2c49988c70cca 0x2d4c36f86d90d26))))) (q (q (q (q (w 0x2141ab803511aa 0x2ac3f68b710626 0x624417888d1146 0x286a01ac82f174e) (w 0x2c8c1b940858c4e 0x62631986648157 0x28a201ac37f0069 0x2b2a134c6f10dc6)) (q (w 0x140c36642c18ce2 0x15cc1e88598858b 0x4bc5c942c78ade 0x2eaa17bc68505b3) (w 0x1af42a3438b81b2 0x1c3423743c78d0a 0x184424a861487a3 0x1af43cc854707bf))) (q (q (w 0x2a0224ac6850d1a 0xd443a44e38a9a 0x151c3158610806b 0xafa27ec75503d6) (w 0x18e433245738172 0x18662ec86008b33 0x2c02350c1c10a75 0x2dc441746bd88aa)) (q (w 0x1a3424c82b68dc7 0x1ba60e6853a856f 0x2e823d3c1c50a75 0x153453747b38cf6) (w 0x1aec39a84dc8f93 0x180c2f3879a89bb 0x113459f45e78c02 0x21d22f3c5e70e6b)))) (q (q (q (w 0x18523cdc03506f6 0xe7c29747ed8a8a 0x24dc042864e901f 0x22361c7884f8de6) (w 0x60a46bc25d1655 0x114c51641838a9a 0x194c24c862e92c7 0x14b42eb44998c9e)) (q (w 0x102e20585d68a5b 0x18be2ce84530c05 0x19724c8c44d0a5d 0x115429b49a1861a) (w 0x198431e834a934f 0x16244128b1493fb 0x73c29d48258cea 0x2a6618a88089483))) (q (q (w 0x160a56bc0730b91 0x1a8c09f4b3f875e 0xe6425a413f8d06 0xa041c94683872a) (w 0x38c54b85528d47 0xd8e3768362952f 0xc3c34246ed859a 0x1d403b813e96e7)) (q (w 0x187630e8a80827f 0x16a61d685a90cb9 0x2a0613382611649 0xec426384390a25) (w 0x2df61f280428a27 0x2e2e21f843d0fad 0x42e504810b0fcd 0x129c5b880d70fbd)))))) (q (q (q (q (q (w 0x23f600888fc9413 0x2e4e31f832b0cb5 0x1f0a393c9050e4d 0x171a5d0c7db062a) (w 0x128c0654ba587fa 0x4a447140a98152 0x19f43bb40cb903a 0x2ebe46d86c49757)) (q (w 0x142628585090e0d 0x1932285c67b1191 0x2c32326c55b0aae 0x23264208829062a) (w 0x223a5d8c59b0cb9 0x13b2463c8c701c6 0x1eb436689b7080e 0x19c0bc44078a02))) (q (q (w 0x3400980149767 0x2ede1708416802b 0x5d25ddc1371111 0xdc45d94bbd80d2) (w 0x107c43e802e9767 0x3141b78176805f 0x162e192858a883f 0x2be2074c69d01d1)) (q (w 0x46234ec5e106e2 0xe5c47c487d818a 0xbc0bc4af9872a 0x2efe1548a30805f) (w 0x2f160da81bb0f71 0xee276803b09d5 0x2f1e19586370cb5 0x19ec18a84c90ca5)))) (q (q (q (w 0x2f2602486888ca7 0x242254cca991041 0x1d325e5c49b062a 0x2f36008800d0026) (w 0x2f3e1b8836f1155 0x4400680130e89 0xaa4233861497a3 0x19ec0da897697a7)) (q (w 0x9ae033826a92ef 0x17fa5eac13b0d11 0x4e45ea4b5996b2 0xebc0aa8aa097ab) (w 0x2f5e196855c82ab 0x13ea2d4c3ab0b51 0x11844ff44fb88ba 0x2186281886088c3))) (q (q (w 0x8bc12dc25b11f9 0x22bc430880a97b3 0x22c456588b490c3 0x105c5d44bdb915a) (w 0x2f7e0d18a9097bb 0x2f860d781b90fbd 0x2f76009855d17b9 0x4c008800d10a9)) (q (w 0x2f464808bd090ab 0x22d242ac8dd10a9 0x1f4400a4be389b2 0x2f8e5f187e8802b) (w 0x1b4220bc417135d 0x176402f46d1893a 0x105620a860097cb 0x2ada032c06502f5))))) (q (q (q (q (w 0x254255bc011001a 0x17a43054be78b12 0x182e33286670c8a 0x19125f4cae91149) (w 0x10f441e4645951e 0x110c22286d0951f 0x2d9c53583f50f3a 0x2292221c5890d2e)) (q (w 0x2d9e40586d18252 0x228a40bc8171799 0x2a25e6c7e90996 0x3cc07f40a985d6) (w 0xbae0eb8b7881ff 0x2f3a504c2ed1411 0x147c5c34b7986da 0x1bf633c86fc970f))) (q (q (w 0x2f7a288c511173d 0x145455245178a2e 0x2a963388b148a2b 0xd824f3ca5713cd) (w 0x148455843618aae 0x17562ac85d48a43 0x2eba52bc1c90a75 0x15642964ab19172)) (q (w 0x146628c8b7e8a5b 0x179a527c1db149d 0x146c5ab45e783f2 0x1ace29186b2962b) (w 0x59228ac6730a29 0x18e457d41658a36 0x2c0e33a8b0296af 0x2caa2f3c2930bcd)))) (q (q (q (w 0x146c01d4b7f86e2 0x2e7e21f8b868077 0x2e1a12fc25f11f9 0xaf44514baf9306) (w 0x2f7e2208b86979f 0x237a341c683116d 0x229a5f5c819025a 0x2cb2451c8a30992)) (q (w 0x11fc2794bed875e 0x2a260938a8897df 0x239a451c8a31169 0x27ec4184bf18a06) (w 0x3f44d64bf396d2 0x2fd621e8b8681fb 0x4a5fbc1b90fd1 0xfc5d9817706de))) (q (q (w 0x7245d94bf98182 0x2e261238b8897f7 0x20025fec4770c45 0x20e25ffc1b5035e) (w 0x6bc3774c01835e 0x7ac00d8bc89807 0x30161bd80009793 0x111424882cb15a1)) (q (w 0xe3c53584071462 0x25dc09682c50a22 0x1a5c378835d0a06 0x29c2162c9590e7a) (w 0x77430a451180ee 0x119c3f641db83b6 0x1a8e18f86a28fdb 0x2f9446bc8d7142d))))))) (q (q (q (q (q (q (w 0x1a5c378871c92ef 0x1ae0ea806a8e3b 0x18920eac2e306e5 0x2a6a05ac0b5016e) (w 0x6e43db4ad1874e 0x6d43a64be58376 0x118623584608e9b 0x165a28fc51f0f35)) (q (w 0x2b343334597843e 0x1bf2603c879075a 0x148c4184c098b0e 0x148c41b451b8a36) (w 0x302e2918838906f 0x1bba606c5231079 0xff42794c0f8a46 0x2ff631c8bfc9823))) (q (q (w 0x17ac0fb82670c15 0x17ae53b84751682 0x440a6837100c9 0x3d455a81d10192) (w 0x16342f54065801e 0x17ae1fc84f28b1b 0x20fa305c5231075 0x11d454d4c138a46)) (q (w 0x305e2508116982b 0x13e260cc15315bd 0x28920acc3f902b2 0x306e0ac8c0f0902) (w 0x29da60ec5231055 0x148c3dd45eb8bd6 0x30466088a76983f 0x30861be837b13a1)))) (q (q (q (w 0x148e61085231051 0x21e258fcb1f14ed 0x1b9c514458d8b1a 0x48431383570c26) (w 0x2b3427c86610cce 0x21e43b283ad0826 0x48451446e78552 0x104c60384f906ae)) (q (w 0xc345a94c23874a 0xeb44b98b0f019a 0x1e4437086951846 0x1b9c60585450c2a) (w 0x148c60982a90b1a 0x294422e854b0c16 0x21e40af8b1f08ea 0x13e2373c8370416))) (q (q (w 0xeb42098acd0066 0x20dc0af88790eca 0xcb401e811a8067 0x2a40e8800d01ee) (w 0x292c27c836d06d6 0xe942098c1b180e 0x82c29d8b0914a2 0x1ccc43c815f106e)) (q (w 0x1e4437c893a807b 0x195c186862713ea 0xf41d683e1161e 0x16340cd80331816) (w 0x304c3738c1d0a76 0x303422e854b0c16 0x11d45848c1f14a2 0x82c41b815f163e))))) (q (q (q (q (w 0x2bc607403390f2 0x12ec01ec4f71822 0x112452884751592 0x163641b815f10f2) (w 0x2b2425d87830079 0x209c1a2403d82be 0xd1643c8413159a 0xf1a305c3150a45)) (q (w 0x155c2c4862b03ba 0x184c30a822304fe 0x27bc3c585f70be6 0x3345a986dd0db2) (w 0x15c430585cd12e6 0x10cc33689d71682 0x2c2460f815f0b62 0x148c1548879106e))) (q (q (w 0x1bd41a2427f9826 0x28421a2c879159a 0x195c1868b530c4e 0x25cc1f08b0f019a) (w 0xaa413f8345075a 0x163460685231826 0x82c01e847508ba 0xce0af8033106e)) (q (w 0xcc60e837713a1 0x12ec05781048067 0x146a01ecc2109ee 0x3b460740338066) (w 0x174567803d0976 0xcc23f84f709e6 0x2824371403382be 0xce019851a807b)))) (q (q (q (w 0x13da0afc1131199 0x82e01984bb0326 0x219213fc3a91009 0x2c2a1a2c03306fe) (w 0x1bf444d43c7850a 0x14ec43c451b8f86 0x18cc51081888a47 0x182e1ed84b68b1b)) (q (w 0x2b92336c9010759 0x11d451f46d98bb2 0x6540cb820b09f2 0x21e44ca80330a46) (w 0xd1401983790a3e 0x12f20cac8c90067 0x1ee2014c02b0052 0x1f2a015c1ab0342))) (q (q (w 0xcc55389eb00e6 0xcc09b84ea8417 0x34c189810e868b 0x7343f487c5050a) (w 0x43e019819b0396 0x20c228fc1af11dd 0x147c41d4523835e 0x20c40d088108a3f)) (q (w 0x1b8e0d387dc8dbb 0x24b2373c03314d5 0x1bf60198b7701a6 0x2f943f881b70f99) (w 0x1e0e39c8164836f 0x23ba291c52311b1 0x2ad2402c0331672 0xa143ea48278b4e)))))) (q (q (q (q (q (w 0x21962af8a4a906f 0x1b8a3acc0290eb1 0xfc04b46e38342 0x232621e88e290f3) (w 0x2582496c67511cd 0xcc34b493b8782 0x204c0d088328d2f 0xa44317496197fe)) (q (w 0x30407681168c5f 0x275e2ec872a93a3 0x24c2508c31d0d09 0xcc58649318066) (w 0x1f7c0d888009443 0x1e0c0c646e38dc6 0xa5445547838066 0x117425c42938526))) (q (q (w 0xf1410885848973 0xf1410685829497 0x263e019898e841b 0xcc03982851269) (w 0x29ae0198b02926b 0x2c0e40081b30f75 0x2c2e47a81af1081 0x2c3644881af1051)) (q (w 0x20ea536c03314d9 0x17643334b1f9676 0x105e2ae84169673 0x2c0a59dc5a70bf9) (w 0xcc0c5402b8056 0x63e019818e8317 0x14d2256c0330959 0xcc29845358066)))) (q (q (q (w 0x636019818c8a63 0x13b20c8c0330321 0xcc27544ed8066 0x13a601984e889d7) (w 0x12ca299c0330a65 0xcc25a44b38066 0x12c601984b0896b 0x12ba277c03309dd)) (q (w 0xcc4b644af8066 0x10b6019842c92db 0x10aa217c033085d 0xcc214442b8066) (w 0x10c601984308853 0x29e24f5c03313d5 0xcc5484a798066 0x2b1e0198ac69523))) (q (q (w 0x19ba4a2c0331289 0xcc3d6466f8066 0x256601989588f5b 0x2aba543c033150d) (w 0xcc1ec4aaf8066 0x2b060198ac087b3 0x2c12273c03309cd 0xcc1794b038066)) (q (w 0x1c4e019871285e7 0x2522000c0330001 0xcc3d449498066 0xae601982b88f53) (w 0x1c3a34fc0330d3d 0xcc122470f8066 0x1b3601986cc848b 0xc021fac03307e9))))) (q (q (q (q (w 0xcc5ae43018066 0x28c60198a30960b 0x101a5aec03316c5 0xcc3bd44078066) (w 0x1bae01986ea8ef7 0x2efa3c9c0330f25 0xcc2214b638066 0x2dde0198be68887)) (q (w 0x1a0a4a8c03312a1 0xcc60246838066 0x2e560198b94977f 0x2a9a3a5c0330e95) (w 0xcc1624aa78066 0xce019871c858b 0x1e8238ec63d10b9 0xe8a42ec537120a))) (q (q (w 0x1cc425943a3932a 0x2dc401e882897cb 0x2dc62af834a807b 0xe8e319897f0745) (w 0x1d6e1db875b0861 0x16fa4bfc37f0001 0x2dc431a85371572 0x266425a463590ba)) (q (w 0x20e429088969573 0x4843d84521919e 0x11242fd8ae496e3 0x62c4998b6e97cf) (w 0x3016039818e96df 0x2fb42174c0792ae 0x302e1bb800097db 0x1c1a606c42109dd)))) (q (q (q (w 0xcba269c4d309ae 0x2b3422d44d785ce 0x24ac0c64c0f8cce 0x12fa495c12713e2) (w 0x12fe32e865b0b4a 0x27c621a85010a65 0x632609c9c3085d 0x33c3454c1b824e)) (q (w 0x307e14887d8983b 0x180a610c43d0a69 0x18f423e4c238b4a 0x2bcc1318a82984b) (w 0xd861128360984f 0x6bc41f837f1109 0x30ae34989589853 0x2e8c4794c2d8322))) (q (q (w 0x50c0ba4c299852 0x19d40194c2f80c6 0x18545a184ee9863 0x264622989909687) (w 0x10a2619c2a9152d 0x119c2774c358866 0x30e604e8840986f 0x1a1e3cd87330d0d)) (q (w 0x244a39cc73909dd 0x13bc1f483ef128e 0x2eae5d585d69877 0x30f639089570319) (w 0x304e0398c131809 0x23c261fc67b11d5 0x30fa620c67b0cf2 0x310e0fd81f503f2)))))))) (q (q (q (q (q (q (q (w 0x2442622c6751169 0x2cbe48b891d165e 0x23b2623c6751239 0x19e448c4c498cf6) (w 0x313633d88ee9897 0x30fa627c67b1121 0x31463338a271102 0x22c2629c67917a1)) (q (w 0x29d45ab4c558552 0x315e22e84671896 0x251c33282e318a5 0x2dec195865e98b3) (w 0x317633d88f298b7 0x242262fc675122d 0x19d43ff4c618cea 0x319633a882098c7))) (q (q (w 0x2072633c6791161 0x19e44714c698cf2 0x31b633c883c98d7 0x234a637c6790ff5) (w 0xab45a14c718cf2 0x8e45d5446d88da 0x4e42364b438476 0x11b631986508273)) (q (w 0x2e461f832712e9 0x272c4d7861f05ba 0xb7633d87cc8173 0x318242ec85d188d) (w 0x25d60fd81f503f2 0x24425d5c675113d 0x19e44864c478cea 0x12c41f8842c98c3)))) (q (q (q (w 0xee41d889971306 0x63c60986ad0d5e 0x143c2754c7380e6 0x29c437f81310e82) (w 0x26dc4c1842d07d6 0x1994154873a89d7 0x14ec0a7816918ce 0x53e279845d1882)) (q (w 0x31b239dc2a905fd 0x57c25e474186fa 0x30ec629415f8f7e 0xec463083f10e92) (w 0x57c63883b70772 0xebc4db8983085a 0x220c3d886ab0d5e 0xe7463480cb00e6))) (q (q (w 0x72c5c98c6d0fae 0x218c5c181c51482 0x14dc219867911fe 0x31ac620853b0336) (w 0x12a426284ea82bf 0x301463986ab0d5e 0x74406a807302c6 0x2304431867b18da)) (q (w 0x66c29b843311fe 0x31bc6358c410a76 0x1f5c1d883b902be 0x244a1d8c97f0cf2) (w 0x13bc1f483ef18b2 0x196c53286ab136e 0x32c31e8c57033a 0x112c5848c6d18d2))))) (q (q (q (q (w 0x31841d881c70dd2 0x19e44808b83076e 0x31ac620853b0a6e 0x672065c15f18de) (w 0xeac62b80d51572 0x2c246368c690c7a 0x2e0c0e386e90896 0x676620853b0a6e)) (q (w 0x31b21d8c0d51825 0x1f5c1d883f192fe 0x19e448080cb033a 0x14ec0cd85370866) (w 0x57c6378c6b1882 0x4dc1b68c668197 0x31b40e887b102f6 0x123405680b712fe))) (q (q (w 0x116c566841b0b7e 0x10cc5c189730976 0x57c635853b0336 0x19e43eb80cb11a6) (w 0x2b66208537073a 0x3346098a4318d9 0x14dc21987d7015a 0x19e4620853b0336)) (q (w 0x19941b58c52815b 0x314a0bdcb830e66 0x198429482e30bc2 0x196c5328b830cca) (w 0x11442258b090c7a 0x310429b89011706 0xc9c1338c52833b 0x16fc0c4858d042e)))) (q (q (q (w 0x2b41d787bf119a 0x32c469819d073a 0x14dc33c8b8302be 0x195403240ad9882) (w 0x40c6298745043e 0x2c245c181010646 0x14ec08985371202 0x1ec43a040659882)) (q (w 0x28fc1d784f90242 0x10cc07e8065097a 0x2c243eb853b0336 0x310433c85371202) (w 0x2dc427c4065815a 0x31b425e8a3f075e 0x19419781c50226 0x1f5c29d819b0866))) (q (q (w 0x19e429b89011612 0x2e0c62080ad153a 0x2a54619889a80cb 0x2e0c0e2832918da) (w 0x319c186819b1882 0xcbc1be81d08197 0x194443b85b30196 0x19463881e70826)) (q (w 0x314c10f86331896 0x2b429d8b83153a 0x310429b89011612 0x174c3a240658cf2) (w 0x28a444d40cb9832 0x1aac08d86e501f2 0x7444cd88450086 0x2a463380cb18da)))))) (q (q (q (q (q (w 0xd5c1b8836b0242 0x199c27c884303ce 0x16ac6298acd0826 0x2c3c625863f08b6) (w 0x194466865b0cba 0x2b429d819b1706 0x14dc4808b090fae 0x7b2032c6791882)) (q (w 0x2a40ac811b01ee 0x13e442181e706e6 0x116c56684130cce 0xcb432e8b0f046a) (w 0x310429d85370396 0x299431981f103e6 0x25cc60740a99706 0x13e40b8819306e6))) (q (q (w 0x32e620853b0a6e 0x7440658a43147d 0x2a40f881f30a76 0x310429b89011612) (w 0x33460387208197 0x1cc1f48a3f085a 0x40c0a7889a81fb 0xebc35584bd0f16)) (q (w 0x5343d8884503da 0x3f427c88430242 0x10cc06581c118da 0x1f5c056853b0336) (w 0x310429b89011612 0x29943198c4b0cf2 0xfc2065cb8300ca 0x35c63083b71826)))) (q (q (q (w 0x2ad4114889b0b06 0x19b41ed83e1161e 0x32c63881e70826 0x299431980a918de) (w 0x2e0c58487d700ca 0x14dc21986791202 0x2b4620853b0336 0x29940bd81d480cb)) (q (w 0x18f4332821f0cb6 0x31045c1806514fa 0x2a61e1865680cb 0x1c7429b40ad88fa) (w 0x3f62af80cb8696 0x312431385450f19 0xe9c2458b750cae 0x152c62e8c4d0b9a))) (q (q (w 0x3c1f489cb1382 0x40e2ec85e30806 0x121a089c3a10ccd 0x56631e814f968a) (w 0x2e4466415f8cc2 0xeec5ea40b99396 0x15b4493892509de 0x18c451b873d0f2e)) (q (w 0x16dc3c6876f0ee6 0x262c05c8c5d0a8a 0x123c31e82c90e66 0xeb461f8c490a9e) (w 0x161c2d285a70b36 0x272c3238c4300ca 0x199a0b8cc4d07de 0x2cec628417b84c2))))) (q (q (q (q (w 0x272c2e186d90826 0x6762b0834a8327 0x7b6579856314a1 0x7ce2b6875f09dd) (w 0x29dc59783ef1259 0x17342fd857f0eda 0x199c1d786ab093e 0xdb46098c050cca)) (q (w 0x10cc22a81d10fb6 0x25fc4dc85370696 0x18144ba853b0336 0x152c62f80651396) (w 0x2d4c62282fd03fe 0x42c4e5806510ba 0x26e45d58c6301a6 0x11541b3421792fe))) (q (q (w 0x85c2ec85370cce 0x14ec42e8b53188a 0x26e463180d31396 0x1945d5810b12fe) (w 0xc8e5fe834a842f 0xa6c1918675042d 0x1944e5897505f6 0x2eac63180d30216)) (q (w 0x1f6a10bc97f1372 0x14ec0cd8c05134e 0x318c06980651396 0x19d44bf89b91756) (w 0x85e10b86df0d26 0x317c50d849f096d 0x260c21683ef0647 0x220c3d886af075e)))) (q (q (q (w 0x14ec0cd892d0252 0xd2c4bf89b900e6 0x19429b843312ea 0x270c42243279396) (w 0xfa40908329885a 0xc9c23a84f309ee 0x66c29b834b0866 0x1f6c03981cb1042)) (q (w 0x25d429d81cf0cea 0x25fc4dc89cb00ca 0xfbc1d78322839f 0x1abc4c1842d085e) (w 0xd2c0cd89b90a3a 0x25fc1ba8c450866 0x85c29b89750a76 0x85e03289cb039e))) (q (q (w 0x199a191c6750fb5 0x11d427b834d02d2 0xc8c0398217125a 0x14dc1a5845503a2) (w 0x14ec4bf89b9039e 0x73e03289cb12ea 0x48410bcc3d0859 0xc9e27984f707d2)) (q (w 0xedc197cae7188d 0x73c4df81210f62 0x11ec2a584550646 0x127c33085fb1436) (w 0x66c219844f064e 0x14ec528897f1372 0xd9e03289cb12ea 0x1e2c4a58545065d))))))) (q (q (q (q (q (w 0xfa421687190eda 0x317c2fd836709f2 0x286c330885d0a96 0x26e4193849f08f6) (w 0x10cc0e7819b12fe 0x194528853b089e 0x3192197c9cb12ea 0x220c06a8c630396)) (q (w 0xd9e0cd89cb031e 0x189c2a18ab310b9 0x176450d86d9139e 0x260c21683ef18be) (w 0xd9c35586af0f16 0x1124528832f125a 0x14ec4bf89b90866 0x26fc03289cb12ea))) (q (q (w 0x73e4e58537039e 0x73c03989a70645 0x25fc03289cb1372 0x191c0308c38839f) (w 0x13bc0c384b480c3 0x1c6438d89b7132e 0xc8e1f783b70f4a 0xc8c3e9859b15cd)) (q (w 0x18403987cb08ce 0x14dc219844f08aa 0x129c4bf85b10a96 0x1940e786350c0e) (w 0x1f5426d8a1a865f 0x115403080730fa2 0xcbc29b8449089e 0xcbe03281cf12fe)))) (q (q (q (w 0x3174233854503e5 0x1ccc4c580b9026e 0xeb461f83ef0c7a 0x178c626854f076e) (w 0x161c2d285a70bca 0x180c30086191892 0x310c0e780651506 0x31720f9c97f130a)) (q (w 0xc8c22e84670c3e 0x286c6248c4d0a9e 0x10cc39a863d184a 0x416e829103e6) (w 0x310c4c2898d00e6 0x73c4bf8065065e 0xc8e38e873483e7 0xcbe03281cf1886))) (q (q (w 0x17942f1845d02e1 0x180430c83c30b9a 0x73c0328a830c06 0x416e8291065e) (w 0x26144c6850b00e6 0x5c60f9897f00ca 0x18403987d10f41 0x1940b8853708aa)) (q (w 0x12fa030c1cf12fe 0xeb461f849f13e6 0x16942d385e5069a 0xb4c62186030c02) (w 0x403982dd0522 0x73c03080fd130a 0x310c191806512fe 0x3f44c2807305ba))))) (w 0x186032897f039e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,810742502202146832),(12,1058472916629209118),(17,127008761258150),(19,9187577560622870315189),(20,14429577351),(21,86871888756769),(23,39216647955993635042601702099306913932),(24,75264524642109965081100456),(25,576527278662942752),(26,117660227911766),(29,7017998479299053705291418459914246),(30,963870386419859479),(43,118210789040295),(47,8707921672960638042284),(48,1056783),(50,1966209),(53,4543764887579862523620333416775824),(64,136905036882101),(66,16175161461),(67,127008022642823),(72,1044936279223894046),(77,8080619762471717273746),(78,1121528809910419486),(83,1855553418979311648),(84,1121530463070642386),(85,8892389093356768428188),(86,1121530463808839890),(90,133605830647955),(92,73753441132048876070862977),(95,6715331001493094449206),(97,64383048328715367900954771),(101,136905372762337),(116,118477903405421912725274630),(117,716156463526002742),(119,111611974123661),(120,12765561280205473407007),(122,136904768413877),(127,968361341193633816),(129,4888647568184636471786239052226642),(130,7933045807683017572498),(132,916177787583101432530488442964),(133,136351656902713),(134,1666466566462398514),(135,4564002723181297100501241697853471),(137,132506990739629),(145,123615100178952994481725446),(146,1012654900665982928595003260938),(149,129207784661197),(156,4243192539749424783379),(158,4722884453457749278807),(159,1825580289944514910987658006249487),(160,1094503917571096746),(167,8929260079450714431688),(170,111229698818183583327068231),(172,75264672265604352098066632),(174,981886983952629915),(175,75264561558118312076533960),(178,1558304301117038618),(179,123615100291544634567647238),(189,15839142061),(193,1094503917570941109),(196,16712097980),(197,1288047087694594070),(198,1288047087694594062),(199,1288047087694561294),(200,1288046537603203086),(201,72846488553454370964586625),(202,74960116142588953004081182),(206,132507057791188),(212,132502963200081),(219,123155504037921),(222,15839223981),(231,2031745),(233,16712007861),(234,851282596570955932),(237,203417369329699),(239,91819019944070),(240,94018043199622),(241,98416089710726),(242,124804368777350),(243,1089991520709935306),(245,14905419600110310195234),(246,75264672261104051878109396),(247,95117554827398),(254,194621209362531),(258,1324087979945549830),(259,1324114368224616454),(261,65891770407783708416532502),(262,1044962121572753543),(266,8523413684433464967302),(267,2951812335760220307470),(270,1090000317138518221),(271,1999021),(286,1342104577746755594),(287,1342130966025822218),(290,53330005327897),(292,1765440743427858438),(298,11806492700365566509081),(301,1026919682966642856),(303,1067478468093370536),(308,11843327642267988451354),(309,71333560125763489681875089),(319,133606368043221),(323,277328793864097631546246447120),(329,8892168412026620747834),(331,833263249520951440),(343,931043344366741608341088960596),(344,2312442300355490579888528234397714),(345,1085464278830661662),(347,289712427268387664956875931682),(348,4722884455657577693222),(350,9150422813659485626426),(351,837769598330101906),(352,13872496542763753201720),(353,1089971177462849682),(354,21269940092461194271025220169612132381),(355,891425031574052344718489354278),(359,112443752355270242096283730),(361,132504909906065),(364,117570471193471488694116358),(365,126034796609696959604080660),(372,129207314391179),(373,1819518574713471015),(377,183624683593798),(378,1843281),(379,16616688732437931716369072554770653190),(384,10551785325185745502233),(385,130306826453197),(388,5829855740962542395422),(389,53199119357155448965939336),(403,8080619704189144260622),(404,24181246654547724758818830),(408,136351858475181),(412,109411771653769707727052827),(418,12765561280206010277919),(421,132506453811412),(422,132507057742034),(423,94904698711896048877920306),(425,120410617389203),(432,297137347494716231541116469282),(433,247606446115881701997610811420),(453,117570471175457090184601610),(462,131955691233424),(463,1085496717980950733),(465,136905507086548),(469,136905305669845),(474,75264598474123358187970760),(478,12027736550504451858438),(481,128108541436114),(483,1657395039200706577),(488,14942268070955837972498),(490,8670987639222433071242),(492,1012735900393173226457181380626),(494,1094498968695120058),(495,112443752355270242096021554),(499,7674750867052342616200),(506,544999334170386520),(511,616567892599247385530509541520),(515,4722803382066446860314),(517,1639371844329496620),(522,1085481873164558512),(523,9187573048773214306472),(526,123155906691105),(527,815239504021635225),(528,14429085719),(532,183623811153990),(533,1504246260973486094),(534,183623811153934),(535,183623811121166),(536,183623408467982),(545,21270102386405180730532719012201644064),(560,19109680895795185690677187267669344262),(566,75264672229569507496722636),(567,12470404365078758055954),(568,12470512451469814947858),(569,12470512453668838203410),(574,136905574195431),(586,503637843795665278203456558679590902759458),(588,931043344366741608341088698420),(589,819754099772031030),(598,1540279456911474758),(599,12617969311018801217558),(600,1540279456911474710),(601,1540279456911376406),(602,1540278906820018198),(604,118207566995527),(607,9187564041576040202424),(617,123314123386405014953541657),(619,1103483625746530456),(622,2434136767347830231678982132613144),(625,1121529913650503862),(627,846853145309220565352855535686),(628,1558296054712647754),(630,1558296054712582170),(631,1558295504352788506),(637,120410080493651),(638,549957784193497929607120731413282958934050),(644,123314123386407213708361757),(645,123159664664662),(648,2028466290842526529400892819652623),(649,4722803379867155169302),(650,1585333595798052896),(651,10551974491763392094230),(652,100953940049925980071526414),(653,13577884602226021564470),(654,10551947470165694996494),(655,1053965468711075873),(656,4665484102188652763256395961466894),(657,1008926173902356513),(660,9187559541276088565960),(661,14698102859),(662,33853944681719847509622818),(663,1121526064889823432),(664,12987084341976316444704),(665,12987084341976316379168),(666,12987084341976047943712),(675,194620672491619),(676,194621209395299),(677,16242262243),(679,15705358563),(680,16242229475),(681,10551929453568162258970),(686,124806650757288),(687,2040037),(696,9150675060877680083144),(697,950361788171845811),(701,1044962122311319761),(704,15089945614031377539106),(709,6752269527285920612497),(714,262473513392650549699564290058),(715,134152902312092),(716,16309199036),(724,75264487744119319022731433),(726,1094504467595583690),(727,1117024664621220008),(730,13208413748962376736809),(735,16712098028),(736,1094503917571203285),(740,10551929453568162258958),(746,32947139713123221101887532),(747,1639371844329504812),(755,1121528812594897041),(757,128657559011467),(759,133605092409491),(762,16308936861),(770,136355684163789),(773,118211594559689),(779,133605831139541),(780,132506923434160),(781,15772262588),(782,9187573052623585460403),(791,1085494517279613073),(792,1675405039931916340),(794,136905372737650),(801,1103507266723184821),(802,9150688575523980214422),(806,1693423836756484184),(808,8929278094399113953484),(809,13872496536165609562167),(812,1121530463808970936),(823,3539072),(830,14351864145614343323654),(831,8265127720761850642528),(832,14499438098204019736582),(833,188030850195478),(834,14315123789751604543522),(835,1121513966503526486),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,38689795660247137419395104),(841,3514655),(842,3547451),(843,3383424),(844,2454431560583041301546289728946210),(845,3186967),(846,1121529913650028701),(847,576524531696156754),(848,15100797085),(849,11806492734449621663761),(850,86441553801713007995387935),(851,1044962120431968431),(852,3383583),(856,2271889873848535090615370251567138),(857,576478346570055697),(858,14499591230488700059682),(859,851282596369686674),(860,14794739135668052885538),(861,14499591248083033849922),(862,132506251927697),(863,120406859243667),(864,3186983),(866,247616118703174372530829410332),(868,3186987),(869,500915750973232424705161973518060919259202),(870,576514084792041504),(872,8043618117555973234715),(873,4169450606599229603872),(874,3187015),(875,3383607),(876,1085496717980942540),(877,136905372278937),(878,981871590655082529),(880,3547447),(881,86871888822305),(882,3416379),(883,576514084792107040),(884,15100780689),(885,576478346570022929),(886,247606446115877198397983440924),(887,711649014735487006),(890,1933429),(892,3547457),(893,133605360902291),(894,38687840084672552508801049),(895,14647165200672710262850),(896,3285347),(897,3285353),(898,14942313105852063088706),(899,15052993570294320398402),(900,1630361895557636173),(902,3318099),(903,36574286156395326617550880),(904,1035926881885814886),(905,55497419007053436558229601451265015874),(906,1121528813870399662),(907,13208413754460270772294),(911,3514703),(913,3187027),(915,1089970077414260850),(917,132506990485680),(918,136904701657257),(919,1080963972637270070),(920,3514711),(921,16711639221),(922,1085492868750647441),(923,3383643),(924,1292583126337929242),(925,11437499272096353927190),(926,3514715),(930,1080944184179867760),(932,136904701190297),(933,38690090848694061414940704),(934,5756041752418271895585),(936,1116972981198831736),(937,1053941280395296874),(940,64987437370481044064665735),(941,3837386691975114735630),(942,62871706699349633019265160),(945,136905372819625),(946,1121523315976626377),(947,4722803380414092361745),(948,16711614645),(950,3416427),(952,3481963),(954,12618090908207934595091),(957,576493741612023834),(959,614090803299830711702534963232),(961,32342160285446053338234894),(962,13651712138403350593618),(963,1585329197751697440),(964,3383667),(965,3416435),(969,16926990841650492131713038),(973,14362820694),(975,1585320401054597151),(977,122408203798455938494070850),(978,12322906983029065572432),(979,15100797081),(980,12765561280206010277917),(981,13651113095329265180691),(982,3408000),(983,614091710584585833374241325254),(985,53330340937759),(986,7626800096939074717809861051875424),(991,1089990971021230278),(992,2974031),(996,8966176092743229816966),(1009,684627416971264024),(1014,111829881547431942942285874),(1026,70730425165314363635752986),(1027,116009685147786),(1031,616566986052672832370374303944),(1035,810742502202245148),(1042,931042135182645058132356423741),(1043,136905372393641),(1051,1053921485226065969),(1057,14698496147),(1058,1288047087694594065),(1060,819735405792378934),(1062,837749804301860922),(1063,97025189413133808571318328),(1064,14315123807345938333762),(1066,981883686357368922),(1068,1008886590141939808),(1072,856725236208822016331158601759),(1074,1121530463741853896),(1076,1558304301049856026),(1078,11806492700365767835677),(1079,1044962122311000233),(1080,1630361895557619754),(1083,15772000413),(1084,62870636635070971071570060),(1085,8670987648019666911370),(1086,6789217058629136621718),(1087,1450157),(1088,132505111339181),(1094,596758128050367127568580542496),(1105,9150593984536695742522),(1109,837768498281513018),(1123,8043744286519219970071),(1124,1080983763846643793),(1126,16712097976),(1131,132506923581613),(1141,1008905284121591904),(1148,2730433392477196206094),(1150,1026919682631098536),(1156,1116991675178483832),(1167,616564261504849560192244039702),(1168,16711852201),(1169,1504264404458881094),(1171,196819561537571),(1172,576519582283071502),(1173,316930483483928229463072055310),(1175,9150621011627119288416),(1176,70372771102752),(1177,10551947470165694996502),(1178,38689795444047965348610065),(1179,3449209),(1180,3088705),(1181,118210990121095),(1182,8264979067335235330075),(1183,1094503917638443206),(1184,13872496542763753201752),(1185,576519582350270546),(1186,576527280542253112),(1187,15772237997),(1188,576514084523606048),(1190,3481959),(1191,6715317436811363737627),(1192,576527279736946744),(1193,74962256293719262832951494),(1194,8892375605098747134086),(1195,3547423),(1196,3506304),(1197,269902968788123804504984715298),(1198,1080949679992578107),(1199,792347517355773034457127649312),(1200,123155906789409),(1201,1085497268072161425),(1202,118210788843673),(1203,1504264404458881038),(1204,1008921229120831632),(1205,911162559004888571988586995760),(1206,124523824041332732282142752),(1207,1094477525801844870),(1208,1396182408629731366),(1211,1085496717980680366),(1212,2629947),(1213,132506923630800),(1214,132506923581642),(1215,159),(1216,3514721),(1217,3481935),(1218,123155906568222),(1219,123155503915032),(1220,707150362641645626),(1221,123157785616442),(1222,123159933100122),(1223,3440768),(1224,9187564045975227605137),(1225,132506251952273),(1226,229),(1227,3449175),(1228,2810143),(1229,837756402579759239),(1230,1026944424326987921),(1231,2547999),(1232,16712007737),(1233,9150593984536427307062),(1234,2892119),(1236,1117015865104793657),(1237,98416425255046),(1238,120410952876179),(1239,136905506963634),(1240,1094504467595583658),(1241,3383631),(1242,13208386729564038815782),(1243,3416411),(1245,8966135548799832473746),(1246,136905372737720),(1248,16712098024),(1249,2744607),(1250,133605831123122),(1251,136355549806721),(1252,1094498968963571890),(1254,1085494517078286505),(1255,16309387477),(1256,7932820613957418115208),(1257,1035930179346415677),(1258,1089973374874959933),(1259,132506923376816),(1260,73450582456316567458594962),(1261,8633787858466026315806),(1262,8929278060856559296542),(1263,8634085096041432768608),(1264,8265123215508995563547),(1265,118211795427475),(1266,810742502202212376),(1267,9150670557827942449320),(1268,8486340030308973068315),(1269,576478346570022926),(1270,16711983288),(1271,3481969),(1272,12987084341976249245728),(1274,13651113095330943262802),(1275,3449203),(1276,3039543),(1277,981870484633411611),(1278,1121528814205960417),(1279,2028448957264014187361744988487686),(1280,2028404384168011861222355525255174),(1281,111829918476942290041921591),(1282,1117021357562339383),(1283,1878064824006098994),(1284,711652309847171095),(1285,11437499272096421175334),(1286,129207784136843),(1287,702640713217220636),(1288,117270269065076169429549090),(1289,8892393616199057277072),(1290,11806492734450561318944),(1291,132506923581610),(1292,958525),(1293,16376537323),(1294,13651108582383788974135),(1295,128107534688406),(1296,70372771168288),(1297,1540213),(1298,120410617634963),(1299,1933493),(1300,11585073225236054728730),(1301,1103514963975757970),(1302,1085497268072218825),(1303,120410080534685),(1304,576493741612089370),(1305,16711852220),(1306,131953073455153),(1307,3449191),(1308,118211594117267),(1309,15638208713),(1310,851282596235452572),(1311,8412728725739442626710),(1312,15100747921),(1314,8966144560948097646746),(1315,120410818969754),(1316,16710967353),(1317,1040455773166362759),(1318,1914089222441615402),(1319,2028404386284037923462673126735878),(1320,1085492869623087313),(1321,1933373),(1322,1121528813870399654),(1323,123705595469969),(1324,10884029392041627942946),(1325,132502963167313),(1326,1612416766616289350),(1327,133605361377430),(1328,129207314784410),(1329,133605361361050),(1330,16712106153),(1331,8634058074443668545626),(1332,2028466291749516060052333485178886),(1333,66524144861216),(1334,576511335945879578),(1335,1040455773099180166),(1336,247615514018863101733507317766),(1337,127007620407462),(1338,1099011915513651410),(1339,128657559011532),(1340,16926990841650492131688462),(1341,13651113095330943262770),(1342,131956496572573),(1343,7505387856700126030729720984199195),(1344,1121528813870096557),(1345,1121528813870252208),(1346,129207784546474),(1347,3473536),(1348,34154737214013565804191761),(1349,13577380161131920097297),(1350,118210789040281),(1351,1080950778497736734),(1352,10551803340134145040406),(1353,1008885488952279121),(1354,8855274911783164182555),(1355,26296202859679909463449626),(1356,1116992773615460380),(1357,126458267320520),(1359,11437373169657520209951),(1360,1657386792527921249),(1361,1085494518957400233),(1362,13577348635934797389872),(1363,4722776342873476685846),(1364,67707520536664406315245599),(1365,127008023060630),(1366,1089998118048161993),(1367,100957333674372041076719688),(1368,65889888668765151050661916),(1369,13651113095330339184727),(1371,1026919682631073959),(1373,15101198369),(1374,1089950282312196177),(1375,1035914781552861214),(1376,576493191252230170),(1377,810742502202261534),(1378,1094492921246490777),(1379,576491542320398358),(1380,14430126215),(1381,113643749955257346237980728),(1382,15906644173),(1383,133605361377415),(1384,126458267345106),(1385,16711852216),(1386,1094503917571063974),(1387,10551929453568162258961),(1388,1094503917638443174),(1389,129207784300717),(1390,9150566928848098377817),(1391,120410281820299),(1392,1414162721943052317),(1393,1121530463809020129),(1394,1062978719844090060),(1396,8264979100320718872634),(1397,15101141191),(1398,12322934004627232448586),(1399,15101173963),(1400,132506923630768),(1401,1121528814205984976),(1402,14698496027),(1403,1504261105521393734),(1404,301758769300455438),(1405,134156526633164),(1406,2028456387322249135360833805762570),(1407,8486321992267675230262),(1408,123709018054801),(1409,576478346570055702),(1410,86446239585456102966550542),(1411,12507189738243388162054),(1412,1026944424327389329),(1413,1117015863494377505),(1414,1008906382692761633),(1416,1085496717980590253),(1417,1878060425422848074),(1418,576510785049116686),(1419,1085494518957547718),(1420,8892141388778314014750),(1421,14698102867),(1422,14697521179),(1423,1053962170175938590),(1424,7416311777694326096017),(1425,16175161525),(1426,1121528814205984944),(1427,14295916732),(1428,14697521227),(1429,16174776493),(1430,14430027799),(1432,1666466560019808338),(1433,134156593750204),(1434,2039989),(1435,16712040629),(1436,16175161532),(1438,16711065657),(1439,127558852329543),(1440,136355684122836),(1441,18611402988577760685609519626504519686),(1443,16376045725),(1444,1121523315976298665),(1445,14429085767),(1446,1878064824006230066),(1447,247604330274300416515931127814),(1448,1612345298024849446),(1449,11437499272096421175318),(1450,901329760518984575619112189995),(1451,1094506666551582924),(1452,109416679050727388246532170),(1453,127008022667399),(1454,544988887400448032),(1455,1008926170479853643),(1456,963853886832238615),(1457,4722884429816101527578),(1458,11437373169657520111647),(1459,8043618171433854951451),(1460,711654509138894875),(1461,1666456664415027250),(1462,132506990485703),(1463,86445058993852977741291542),(1465,117269494108169190139822114),(1466,1085494518957662409),(1467,4722911480553876947000),(1468,103915124400186),(1469,134705208270977),(1470,1049431081818857606),(1471,16174653597),(1472,1080965627274182828),(1474,1035914785915191329),(1475,1504258906229702670),(1476,1058470171944280203),(1477,131951059804241),(1478,1324114368224616471),(1479,252569993078367505851036745734),(1480,1914089222441812010),(1481,16711590041),(1482,576522881220673568),(1483,1482931),(1484,127008760971369),(1485,1085497267669303441),(1486,15100780697),(1487,12322888965331752198158),(1488,1116992772810154000),(1489,1843233),(1490,1062978719373934731),(1491,117653515804703),(1492,8966135553199758000274),(1494,792729752825872427),(1495,1914086472320417806),(1496,136905372786872),(1497,779210707002671249),(1498,1085496718316142761),(1499,1103507265045233832),(1500,18777373921608059924081185396179214370),(1501,6863008500583537827867),(1502,7563885732483294199953),(1503,183),(1504,792729752825061391),(1505,16712097961),(1506,85771571437601),(1507,136905506594969),(1508,16616688715104353277841031299877453839),(1509,9150404814659709632569),(1510,7896044216647773003834),(1511,9150548933144977547322),(1512,1080962878159519856),(1513,111829881506892948957519927),(1515,9187500967539676381337),(1516,1049464069583937707),(1517,7626800101776549144912080545464376),(1518,73450656238788712510881960),(1519,12322934004626560786446),(1520,86871619936289),(1521,9150422813660022513722),(1522,1932092624492609558),(1523,72846451650959024357851345),(1524,8265123232005697019962),(1525,8486484144393913065499),(1526,1504320478410629134),(1527,133605361377482),(1528,9150566911255912357917),(1529,981871590654828571),(1530,12322934004627232448526),(1531,837753100084658209),(1532,564549020739889268130908872841),(1533,779209057533894801),(1534,133605092925618),(1535,86871888371745),(1536,1035914782559707169),(1537,5829828728713110102049),(1538,1288047087694561297),(1540,202325776801809),(1541,187),(1542,12766115222959639707671),(1544,120410617774219),(1546,1035948325248606408),(1547,7859263322892843270280),(1549,10551803340134145040398),(1550,1012654900665982928595003195398),(1551,8929309596504143314960),(1552,12987084350772745011232),(1553,1121528812326690992),(1554,136905372786901),(1555,1121528813870252205),(1556,16241279009),(1557,2351232),(1558,576477796478664718),(1559,5903674262249404506251),(1560,66526359519264),(1562,183632468197446),(1563,12765664862997775466522),(1564,1085462078800461854),(1567,1008905284121591937),(1572,126458870636646),(1574,128657893892202),(1575,123157517180982),(1578,8855274888140710928435),(1581,9187523506978356928641),(1582,133055940403314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275a07ecb7b0cad 0x3d43288c3f10fe 0xe941d385a50746 0x5c603281cf104e) (w 0x3d461f85e50225 0x44e03281cf104e 0x13cc23e86331455 0x2e1c1f48c491086)) (q (w 0x17243578983085a 0x1942198bbf189e 0x25fc4c28061039e 0x178c23641f3894e) (w 0x30942cd8af312f6 0x2ca421842dd88fa 0x1abc4cb8983096a 0xc8e2e480e30d5a))) (q (q (w 0x13dc1f4812111f1 0x1764407432f89e6 0x255c090818c86cf 0x15b41f4876109f2) (w 0xd9c62685450eb6 0xcbc1da8c5d0aa2 0x313c0b881130b0e 0xb7462483b70646)) (q (w 0x73c03284a703e6 0x25fc4c2899500c2 0xebc1f484308227 0x33409084bd09f2) (w 0x255c4c1818f031a 0x30fa0b8c7910f1e 0x31320f9c21f14ca 0x1c54624854512fa)))) (q (q (q (w 0x150c154898b06ee 0x73c032860f0c26 0x196c17181f285bb 0x151462641f38cca) (w 0x1c5461f8c490ec6 0x73c032837706d6 0x108430943238a86 0x4121d0ca79065f)) (q (w 0x183c196845d144a 0x262c1b58323187e 0x313c18683a10552 0x25fc4c28171177e) (w 0x317431f862700c2 0x44c28581f30c66 0x27d46264105839e 0x31242a8836708ba))) (q (q (w 0x19745d885a50786 0x26140b8899500ca 0x3174313806112fe 0x44c28581f30c66) (w 0x40c16e4323839e 0x178c1a683ad08ba 0xc8c32a81050cce 0x189c31e863318ba)) (q (w 0x2efc627817103e6 0x73c03281130a16 0x25fc4c2899500c2 0x26140d389868207) (w 0x30fc5bd8b46820b 0x25845bf81050db6 0x73c4bf80650206 0x73c03289950196))))) (q (q (q (q (w 0x286c4c185188197 0x1724219863d0d5e 0x233c44b85370696 0x32c0308c4911be) (w 0x7c404e882703ea 0x40e0e7806512fe 0x4a429d81cb1011 0x634463803d189e)) (q (w 0x32c030818f0b92 0x25fc0f8809d104e 0x3132089c1cf00ca 0x14dc4bd898d07de) (w 0x260c5c384310866 0x1841db81130d5e 0x73c03285a70196 0x18f422a83fe8227))) (q (q (w 0x1e6c1a585370a76 0x169c0fa897f0a16 0x152a0b8c1cf00ca 0x169c4e0872d0ec6) (w 0x5c4089810283e7 0x40e03281cf03e6 0xfbc0c789c30861 0x26346278c4d01a6)) (q (w 0x1efc1a58987075e 0x299432e863d065a 0x32c03081030ec6 0x7c404e882703ea) (w 0x1942d389c112fe 0x1b6c0824103839e 0x40c0e7897f00ca 0x40e081819b0a76)))) (q (q (q (w 0x30fa089cb7f187d 0x25840828b7f1726 0x73c4bf80651746 0x151458941058206) (w 0x147462e85cd0d56 0x262c0c4866b07de 0x2c8c399836f189a 0x2dfc6248c3f16f6)) (q (w 0x1840e780650b36 0x25fc4c281050206 0x44a0b8c0cb131a 0x73c032817101fa) (w 0x249c5a140fd8206 0x4e42db85bd0e12 0x15143b68a370776 0x1ab457c878311f2))) (q (q (w 0x2c1409b8c5d0d56 0x153c4c583ef0172 0x2dec5918733189a 0x41403085ed03ee) (w 0x32c4c6897f130a 0x166c624858701fa 0x2a6a05cc1cf00ca 0x15143ad850b02be)) (q (w 0x15440c98c4d07de 0x30fc2f285bf18ba 0x16942cd8c490172 0x1840e780650b0e) (w 0x2e6065898d0206 0x142a089c67b13c1 0xebc27784670f7e 0x270462e898d11f2)))))) (q (q (q (q (q (w 0x1aac4db81cf0172 0x32c07e8113031a 0x25fc4c2810500c2 0xfbc4a38c4c81fb) (w 0x195c31e80fd07d2 0x2e4065898d039e 0xc34154879281fb 0x197c4c38c4f1316)) (q (w 0x2dec62d80f50e66 0x270462e80fd187e 0x40c03081cf0172 0x2e64bf8985020a) (w 0x7e407ec5e513f9 0x44e03281cf0172 0x17642fd81d30ea5 0x4e44ca89fc8273))) (q (q (w 0x18f457141398a6e 0x67403281cf0172 0x1e120afc0650172 0x10c42c387190f16) (w 0xfbc2a283b70eb6 0x1ce428e417188ce 0x2044564193826e 0x30940f6419d8e22)) (q (w 0x2b434341ed88fa 0x18fc0c9845d08ce 0xfbc0f68711033a 0x25fc04e86350272) (w 0x18408181050226 0x1940e780b902be 0x1e6c5a588f8833b 0xfbc19981370326)))) (q (q (q (w 0x27409c819d02e2 0x40c082811312fe 0x18403280b90c6a 0x10cc2164193839e) (w 0x1abc4c1853703eb 0x2a6a16ec3ef031a 0x7b429b8687089e 0x4e40af819d02e2)) (q (w 0x2e431a81030226 0x5c60e7806100ca 0x20640b80811015 0x5c4335844f02b1) (w 0x4a40408b790a6e 0x57c0f6819305ba 0x25fc089809d0272 0x41408180cb00c2))) (q (q (w 0x73c05c86350c0e 0xb8c4de406180ca 0x2e40e7863f0cca 0x3f442a408180ca) (w 0x2e403088dd0102 0x1940e780cb0206 0x19634b80a680c3 0x204a040c4670969)) (q (w 0x29e03088a710da 0x2e62e1841315c9 0x1bf2065c34d0cc1 0x27bc54340fd834e) (w 0x133c06a84b08207 0x1944f7896a81ab 0x1cc425a4105950e 0x4e650387ac8227))))) (q (q (q (q (w 0x13bc0c884270969 0x1e6c1bc882e82b3 0x2934543415f974e 0x64e030895882e3) (w 0x73e0c5819d8d26 0x25a0f6c59f0c05 0x5d2191c069089a 0x18437343338182)) (q (w 0xe8e2ba86568743 0xec632b84d70cb9 0xac21dac771150d 0x18fc33242b1859a) (w 0x189c2e6882487e3 0xd41bb887487ff 0x108611186b0806b 0x2562225c2ef058d))) (q (q (w 0x2ce42a5444d8e3e 0x1974173847c889f 0xfbc0b844518b36 0x11b61b58b2a82e3) (w 0x223c44c846710d1 0x122e030895e890f 0x284248804b13fd 0x1cf420387a901e2)) (q (w 0x2564349818d0036 0x1b9c1e981271606 0x8e450040f18d9a 0x6341a180490036) (w 0x1b944ac86931606 0x7c34443d38f5a 0x13164918967008e 0x135e26084c70e0d)))) (q (q (q (w 0x1e92194c0730651 0x10dc38344db889a 0x18449844eb8876 0x256228cc35d0a17) (w 0x16361db857f97ca 0xe3c13d82811421 0x29a4256427b8722 0x2e2c1f783288b4f)) (q (w 0x21b22d5c7d71226 0x1843d645b38342 0xed61da85bc8ba7 0x1922fdc3151169) (w 0x1b74245463580c2 0x30a42e4448b914a 0x22c232ac89d107e 0x279a336c8e3026e))) (q (q (w 0x2b02343c1f10bca 0x16dc45f46ad8552 0x3032358c3970736 0x11ca36fc933026e) (w 0x1b9e25984b50922 0x1bf6333825d0b89 0x10f455e8b0111e5 0x199c2e685f70866)) (q (w 0x24c43c0835713aa 0x1c460308c290d2e 0x293c342830f153d 0x154c03a807705b2) (w 0x219c48188c30caa 0x22744bf883f1852 0x295c26288f28cab 0xc4c18787fd03d6))))))) (q (q (q (q (q (q (w 0x131643389031186 0xcdc342838b158d 0xfa4262838f06b2 0x4cc09784f9103e) (w 0x240c4618121024e 0x25fc41f8c2910ce 0x256438f86970de2 0xd640f544c580c2)) (q (w 0x293c34483410e2b 0x63406c80df00ea 0x19bc34a89571606 0x1314472471b80c2) (w 0x240c461871b026e 0x25fc41f8c2910ce 0x22143ec837b113a 0x1c44141828504fa))) (q (q (w 0xbdc0c644c59166 0x37c187831106b6 0x27ac032893112ae 0x2472388c0610cde) (w 0x1c7618683151762 0xe2c1a083590d09 0xb645b94721830e 0x293c3908b03158e)) (q (w 0x1c86030866f0d2a 0x2c941c7884f1239 0x2ce42a883570e3a 0x17645788a170b0e) (w 0x184614827104ea 0x307a138c37b113a 0x161c0908af1108a 0x189c24f864f09ee)))) (q (q (q (w 0x25fc41f8c291436 0x1bcc49b86f10d52 0x1a9436f88d48e67 0x247439988e50dbf) (w 0x20fc614871d184a 0xdec44e806112fe 0x171c1f48a170aa2 0x1bc439b86a90bb2)) (q (w 0x104c5798b408e67 0x171c4828733075a 0x1cce50b85510bb2 0x2db44eb859d0d4d) (w 0x1c741c946a78bb2 0x1846148af104f2 0x247413c8a148e3b 0x1c742bb859b04ee))) (q (q (w 0x285c2a886a70e66 0xdec44e80611852 0x15441b380b88aef 0x275c2ec8905164a) (w 0xc5444643678c32 0x2ce41ab8367123a 0x15dc1368af10b0e 0xdec44e80611852)) (q (w 0x9c6000891904e2 0x23941b3c47514ed 0x195438d88d5026e 0x30a443389031186) (w 0x1b844ab897f107e 0xea444e80610cde 0x48429588e48aef 0x95c1a181710b76))))) (q (q (q (q (w 0x19bc34a8253049a 0x12ea0b8c7ad0eda 0x3341ab88d5164e 0x88417e838f16ca) (w 0x30a40b885770432 0x1bc448a897f107e 0x18433786e10d2e 0x1dc3904343913a)) (q (w 0x1c441ad831100ea 0x1a5c37883910726 0x94c1e9457780c2 0x3642bb871b03d2) (w 0x18433789570316 0x22741a1857683d3 0x219c614897f107e 0x1f621a1c8c31206))) (q (q (w 0x19bc4ab884505a6 0x20fc2bb827900c2 0x240c4338c2912fe 0x104c20a46559186) (w 0x48409b88e509f2 0x20fc2bb82790caa 0x240c4338c2912fe 0xfbc36f44159186)) (q (w 0x19564bf883f1852 0x88417c8335071d 0x2472353c0610432 0x24141868315097e) (w 0x7a41f683388dbf 0x193c268858f0d32 0x1eb43b6879d0066 0xd5c332862706b2)))) (q (q (q (w 0x18434b86f1071e 0xcb4064806a8067 0x18fc301872708a6 0xcc48e85a5097e) (w 0xd5c4ea8b7f0cca 0x120448786df071e 0x23cc53b865116ea 0x1bc42a5834b02e2)) (q (w 0x239439585cd0d2e 0x24141a183ad0caa 0x15dc13c8919082a 0x20fc442837b113a) (w 0x240c4338c2912fe 0x255c4ac873d1186 0x9c448a80610cde 0x1d72019c8b3098a))) (q (q (w 0x2bc35f406b8826 0x5c60698aa68193 0x115a0f4c1c91641 0x2f8c610427194fa) (w 0xd0e1ab861a8673 0x1e4a1f6c1cb0a79 0x5ca20ac313034e 0x69c4194453828e)) (q (w 0x23b2262cbe10fe2 0x2c6c258453d93be 0x20232ac98f132e 0x29ec4704081876e) (w 0x1b7e53d881a8d33 0x23c2388c49f0919 0x174a38dcb8b1526 0x20fc41c89dd169a)))))) (q (q (q (q (q (w 0x1476615851c8e3b 0x12ca393c0730f85 0x265c4c7473381ae 0x1ce609081748e6f) (w 0x8a3a0c45d0959 0x132429842118422 0x1d4e14886028a63 0x1d023adc47509ed)) (q (w 0xd9c5844741876e 0x97e2b0825e86cf 0x188a2b0c0730fb5 0x100a311c63908f6) (w 0x18cc30f440380c6 0x1d761d48b568c67 0x30823afc1bf185d 0x19d435147618cee))) (q (q (w 0x1a8e33c89348ceb 0x24aa2cac1d90b29 0x155c21047638342 0x19e633c86908843) (w 0x1182348c5e30ccd 0xe9c13844618732 0x1d2e33d874a84e3 0xe42162c1b50589)) (q (w 0x19c45bb476f80c2 0x1a8e0d586a28ce3 0x9c233bc6771729 0x19ec16242718752) (w 0x19ee18a8828858b 0x30d23b9c9cd0001 0x1414382478387d2 0x4840bc45058a0e)))) (q (q (q (w 0x27ec368478589de 0x2d7c09b83288da3 0x229a194c7cd11b2 0x2f642fe478d97ee) (w 0x2a142ed80b90c02 0x1fbc069888e8bb7 0x574028817c8bfb 0xc8445a405182c2)) (q (w 0x4dc434415d8fd2 0x1fc40b888a68f1f 0x1e4641988d91122 0x1e4e5828b670319) (w 0x229a02ac05502c1 0x58641988ef0652 0x6b60d6843f0d99 0xca60cd817912c1))) (q (q (w 0x23c447a892f0f69 0x19ec42047a1938e 0x17ee2fd88888f4b 0x1ea644d83151235) (w 0x1b62078c50301e1 0xf6c22c45db8bb6 0x17fc30185e30e6a 0x1ec633b891a8f5b)) (q (w 0x99e0c482670b7d 0x1ed62db87c10859 0x1f0641e82850f75 0x5da05dc0ed0175) (w 0xedc256405180a2 0x18e41a386648fa3 0x14dc25b83db075a 0x170c12f85ca8fb3))))) (q (q (q (q (w 0x225c071883884bf 0x204c0d987cc8ffb 0x10f4458480f978a 0x9e31b8026902f) (w 0x26ac05781e50c49 0x2b241fe84bb09ee 0x45a31bcbef08fe 0x1c4a0e1c0370386)) (q (w 0x207e2148409072e 0x1ff2013c02704bd 0x12c625884ad076e 0xcfc026824d0b29) (w 0x1a441d648258682 0x1324567879a904f 0xa241468ac2907f 0x114e0608452909f))) (q (q (w 0x1fe03f80370615 0xc2e44c8a15122d 0xb9608e82e5022d 0x22940948b691015) (w 0x21143e1485593f6 0x2c0c4ac80e30d26 0x219e0d587c290bb 0x223a43ac1ab0f95)) (q (w 0x2f0c20b48839776 0x22761478bb4911b 0x20721dcc3b90dcd 0x1f7a373c83d0342) (w 0x23d2459c841099e 0x131c28447b18f62 0x1f72461c5330f3e 0x86c2b748cf8642)))) (q (q (q (w 0x178437e4225844a 0x2c9420c8a828dfb 0x157c171841691ab 0xb8e0c488cd1786) (w 0x12ea05ac54d0169 0x6d43f8441788ee 0x6c4409455f8fba 0x22b22afc55f0372)) (q (w 0x2262466c8af0a8a 0x13244a448dd95fe 0x1cc5d786ae91cb 0x10c2479cc05087e) (w 0x42c17e48f98e3e 0x1cde03087369203 0x2df2171c26705c5 0x6ac41e4905846a))) (q (q (w 0x219c414490f8fae 0x6ac5ce87b690cf 0x4dc2774915834e 0x17e248ec4671233) (w 0x2acc46541038206 0x156c2aa88db1206 0x21d643a88309197 0x20e441887ed1075)) (q (w 0x240e5d189608fdb 0x16ba492c2850cf1 0x66211ac3e5046a 0x27021f2c14300f2) (w 0x157452a492b8b36 0x182c54d492d956e 0x6fe0df83e48c17 0x217a1d1c3a3096d)))))))) (q (q (q (q (q (q (q (w 0xf960ec81dd10e2 0x221e443837f1081 0x63c0c5807105b1 0x95612a82f680e3) (w 0x13ba019c3770065 0x1cf40988b030142 0xcc44242f792b2 0x103e207895a8067)) (q (w 0x1cca442c31905f9 0x36c0ac44cf899e 0x12ac217415988d2 0x1cce33b843d08d3) (w 0x24d6613859b0af5 0x2b1a269cc1d09a5 0x1845818a21066e 0x6960d28c049297))) (q (q (w 0x117427c83e914fd 0x119430a495b89ee 0x1de433e86ff054a 0xa962eb852d0eee) (w 0xfd2232c6e90f6d 0x11dc30543f58c4e 0x2bda296c5370696 0xc1c15f444d889a)) (q (w 0x2e5c25d87d90162 0xd2c2248bfd08ee 0x175e3fa83078a6e 0x199a305c7f50695) (w 0x17343ee87e906da 0xb743da8129026e 0x1b643fc854507de 0xcc29d819b0fde)))) (q (q (q (w 0x10cc1d485d70aa2 0x1edc3ef80730fee 0x4a6305853708aa 0x1cc0948475064d) (w 0x10cc29d819b0fbe 0x182c29b84550f6e 0x182c1d38c148253 0xc9e568860a85bb)) (q (w 0x19d42db82510549 0xecc1dd85070092 0x24a437c89f70ee2 0x263c543844d1286) (w 0xfbc2a283b50cde 0x14143cb82ce854b 0x250c15289f70766 0xc9c22e898f089a))) (q (q (w 0x1fbc36c87f90a8a 0x1a843ee806105ba 0x10cc22a87b70252 0x182c1d4848f0a6e) (w 0x1fac3f087f70aa2 0x14ec0cd85ed0fe6 0x1f9a094c5d70066 0x33408081ff1202)) (q (w 0xebc37084bd0b0a 0x16c4226854b0cde 0x65c322410180c2 0x4043fc8b231436) (w 0x21dc44e89e48203 0x24a400087f91646 0x4043ef81d100e6 0x1fd429d834b184a))))) (q (q (q (q (w 0x20c03081290bae 0x2b2405787e28107 0x11d43ad8c110976 0x1fd429b834b0892) (w 0x10cc04187ee8203 0x40429b84550f6e 0x4061bf87e48107 0x1fec5108a191595)) (q (w 0x1f72094c0610106 0x17e20cbc6e9024e 0x42a152c38305ea 0x1ffc09482cf977e) (w 0x20c15287fa8253 0x65c5b142a580c2 0x2efc14287e70f6e 0x19742c382a50722))) (q (q (w 0x1f7c04187fb061a 0x1a5c3c086f10202 0xa14232419780c2 0x1fec2d980650fba) (w 0x4043ef80610106 0x1940cb82ce80cb 0x2e8c03086970de2 0xe242fc40658066)) (q (w 0x1943f441978c9e 0x1f7c0d5846480cb 0x192152c1010dc6 0x17043ae42cf85c6) (w 0x1edc1428a6a85bb 0xdec3f382dd1612 0x19415287f50a6e 0xb3c3ff80830ff6)))) (q (q (q (w 0xa9409440658fca 0x19603287f70f3a 0x192041c0610d2d 0x1966058083059e) (w 0x4a60398bed1809 0x2142152cad50065 0x2f82167c4ff0a02 0xca080c7f10202)) (q (w 0x18c0bc41898312 0xc9e37d803285bb 0x4e21c8c9c90065 0x112615486ad163a) (w 0x192232c6730a69 0x158c5db448f81a6 0x141e31280328a0b 0xd22b1ca510c01))) (q (q (w 0x27b42d4458581c6 0x123e2478b608b53 0x20822e0c07317bd 0x16f22ebc887024e) (w 0x1632305c23b07e6 0x2e74247458d80c2 0x17be2f780328c4b 0x1e94322c7c10c69)) (q (w 0x257437389308ce7 0x47a36cc0611162 0x8ce11a85af0466 0x10ec2fc838912a1) (w 0x18434b87810b22 0x48c2898508846b 0xe260308077030e 0x213a001c0030771)))))) (q (q (q (q (q (w 0x6ac3e943b9835e 0x40e03081028877 0x1a4c42e85c91105 0x5622c8c06112b2) (w 0x1c5c45641598262 0xc3c41246979162 0xca37dc2210552 0xc2442046ff9362)) (q (w 0x11fe23f80328613 0xca31dc63b0065 0x187c01946218c42 0x15362a680328c3f) (w 0x152a3bcc96f0065 0x1841c9454b8c0e 0xe36030838c8727 0x1232161c6070585))) (q (q (w 0x18429a448d8c0e 0x18e631c80328a6b 0xca327c0610c9d 0x11ec019447788ee) (w 0x1216242803288f7 0x17da241c4830065 0x1842f945f780c2 0x14ce03085328be7)) (q (w 0xe3a15dc2bb0065 0x1842fc438f80c2 0x1e5e03089ea8bf3 0xca2a8c6070aa1) (w 0x1843b347b594c6 0x1f060308ac68ecf 0xca2dfc5bf0065 0x1d7401947d9939e)))) (q (q (q (w 0x1f8e3038b408ebb 0xca3dfc6070f7d 0x24fc01946178c2e 0x1fd603089448fcb) (w 0x19ba412cac50065 0x1844c7466f80c2 0x24a60308a869203 0xaba498c0611285)) (q (w 0x18456042af80c2 0x250e4e28032927f 0x2ab22d6c5ad0065 0x181c32849458c0e) (w 0x79e30381e68ca3 0x4f210ec6070439 0x181c2b8413d80c2 0x181630386048ae3))) (q (q (w 0xca3d7c7af0065 0x1844a4495993b2 0x257e52280329293 0x1a7a15cc0610571) (w 0x184545469f80c2 0x25ae4d7803292cf 0x1b324b7cacf0065 0xf7401946cd80c2)) (q (w 0x25ce4dd803287bb 0xca4bac0611461 0x18458a497d94be 0x60e0c18032930b) (w 0xca4c3cba90065 0x18424c44e389c6 0x5060a080328933 0x652359c0610d65))))) (q (q (q (q (w 0x184326419580c2 0x101e03084068c9b 0x144a3bdc0610ef5 0x184375451380c2) (w 0x262e0308bda8dd7 0x110a4c6c06116c5 0x29d4019444380c2 0x25460308950931f)) (q (w 0x3f24d3c061154d 0x9fc01940fd80c2 0x26ae5f7803284ff 0x29b234ec69d0065) (w 0x18410549af80c2 0x187630e80328417 0x27c2087c061021d 0x2f7401949b180c2))) (q (q (w 0x53e303814e9373 0xca319c6330065 0x1842d949bb9382 0x1d8e03087628b67) (w 0xf4a356c0610d59 0x1840b843d380c2 0x21b6030886c82e3 0xce24dfcad90065)) (q (w 0x184082433980c2 0x9ee030827a820b 0x3c21dac0610769 0x181c22740f180c2) (w 0x136e03084da889f 0x1952298c0610a61 0x184616465580c2 0x15fe030857e9383)))) (q (q (q (w 0x4e238ec6070e39 0x188c019413980c2 0x1c4630387108c47 0x2172133c2670065) (w 0x2234019485d80c2 0x18de31b8032911b 0x28822fac5f50065 0x1841e349c380c2)) (q (w 0x1476030851c878f 0x230a41fc83f0065 0x1843c848c380c2 0xc2e030830a8f23) (w 0xca013c0270065 0x2d401945998b32 0x20160308804816b 0x232a0d6c0610359))) (q (q (w 0xb8c01946078c0e 0x105e20b803285c7 0xca12ac06104a9 0x18417b48cb9256) (w 0x239603088e485ef 0xca3e4c7c90065 0x184226452d8a5a 0xc1e1838032889b)) (q (w 0x11220cbc061032d 0x2f1c019406180c2 0xcf4126876e8067 0xc3c178868506b6) (w 0xcf634a86f90622 0x23d2224c95d1161 0x1514438492b97e2 0xa341448010938b))))))) (q (q (q (q (q (q (w 0x19942f186428513 0x2e420fdc1fb0cce 0x1e3a146c9290a8a 0x16244da464388ba) (w 0x27262228bb8938f 0x272e44d86771121 0x273e4588677114d 0xc4c4eac2a90f81)) (q (w 0x277603b819093b3 0x2324efca410f85 0x18dc53b40398072 0x18de4d5847f0826) (w 0x22424f0c1b11011 0x6d40d989df93be 0x23c03180ea93cb 0x290458649e78332))) (q (q (w 0x2fc199884893d7 0x226044807900fa 0x1cc444b8b3f0965 0xd44d181930b1a) (w 0x3cc11782270cba 0x66414c8b81019a 0x224520837f1766 0x8be44a80c70e6a)) (q (w 0xdfc43f8b810239 0x1cd4117814301d6 0x4520a1c895018e 0xdc4075849b045a) (w 0x50c0be875f06de 0x70a0a1c089011a 0x3ac0cc80bf02d6 0x226044814300c6)))) (q (q (q (w 0x2fc0b580eb0385 0x22404789e700c6 0x212406081168113 0x22403c807d01d6) (w 0x2ecc20f849a80fb 0x1f401b803f017e 0x202203ec19b13d6 0x1f9a03ec07d13ca)) (q (w 0x2242044c07d13c2 0x1f43f381b90dd2 0x226433807d8112 0x2240dd86a11121) (w 0x2022044c07d0f86 0x1f43e180890366 0x22604186f080fb 0x31c4ce40bf871a))) (q (q (w 0x22e045854081d7 0x187a075c0eb022d 0xa44611414388ba 0x14dc21981288367) (w 0x64c01e86930e3e 0x20a403e87270f2e 0x1ba435081cb0f86 0x26cc09441bb8a76)) (q (w 0x166c28d41c38d52 0xf4375422f8b0e 0x1f4253853b0396 0x1a8441486e90f86) (w 0x154c4bf82b28533 0x2dfc40784f90242 0x1cd44b489ab006a 0x7e4176888114a2))))) (q (q (q (q (w 0x1f6433382610e56 0xe3633789570bca 0x26d44e182ef0c21 0x28dc45688af119a) (w 0x13ea177c90113ee 0xaa44c686130242 0x107c40782ee883f 0x2dfc44085e70826)) (q (w 0x161c48089f70c4e 0x285c1a585a50a5e 0xd5c540825d0aa2 0xe3423685e50cce) (w 0x17fc10f81f90c7a 0xbbe2f2866704c2 0x66c0da853b114d 0x6d640585fb1386))) (q (q (w 0x2d4c0c0837f0565 0xd5c4c682611386 0xe3433786e11656 0x2a6409388868303) (w 0x26340008181062a 0x2cac1b8835705da 0xbb40da838d05de 0x2cac1b8836b06ae)) (q (w 0x25fc4b0418185de 0x179433383711746 0x2c941458030836b 0x2db458b42b383e2) (w 0x46e482811a85df 0xdae5b28a0b1055 0x4b4436835d04d1 0x9a6470881b115e)))) (q (q (q (w 0x1e543b5844b07bd 0xc3c18886b90d1a 0xe3452989c2871b 0x92c2f688a91096) (w 0x27dc51b81b50bca 0x2332209cc0b1202 0x235c323841308da 0xd5c4e144138aa2)) (q (w 0x2cac0de85fb083f 0x6f4456444b8bca 0x1794176844b0826 0xd744c64413836a) (w 0xe32225cbeb1032 0x8dc46d8a1714ce 0xcfc18a812d03b2 0x17b41ae886d1452))) (q (q (w 0xaa42a881b50496 0x28dc33786950df2 0x104c225890113ee 0x206a096c18116fe) (w 0x235c36f446d8a8a 0x12ce2f286630c4e 0x285c18a846d0719 0x12cc1ab825d1386)) (q (w 0x112c0968803102a 0xaa44808a3713ee 0x92c2f685510826 0x4b60c08b7f036a) (w 0x142c54c82791649 0x26a4053424b9386 0x175c18a89c2814f 0x2cac1ab8a811452)))))) (q (q (q (q (q (w 0x1a540968b7f036a 0x2a04227425d8cde 0x193a159c5e50566 0xe3c37989370dea) (w 0x17fc2c388b50bf6 0x2cac1ab826104ba 0x6d409682b3037a 0xe3a096c2ed0bca)) (q (w 0x6f618a864f1272 0x1b340de892b0495 0x2dfc0da818105da 0x180421985ff0b0e) (w 0x23d2125c5e50d0e 0x17fc2c3824b037a 0x4b413381b50bca 0x19820bdc5e502f6))) (q (q (w 0x5ee0bd86270bca 0x7e433382610ac5 0x4b40bd85e50fb2 0xbe2096c5e514a6) (w 0x19c20bdc2fb171a 0x1b8433741b58992 0xe44058897c83f3 0x2bc4be40b192b2)) (q (w 0x13dc02e896f1092 0x1f0a125c47f1356 0x6ec52088091512 0xbcc389425d80fa) (w 0x131c0c986cd0e3e 0x222c44989490982 0x92c01a84df00fa 0x632133c5b1087a)))) (q (q (q (w 0x1c8c03a84e71332 0x1c1c42881670d16 0xeb2159c0db01c2 0xe7c2ec87d905de) (w 0xbe644a82ef8a9a 0x239428a84350565 0x211c449889f1346 0xd426f807d1116)) (q (w 0x64c4c085250496 0x14c424987d08567 0x1f444f89a30566 0x1cc4292824b006a) (w 0x16fa159c1931302 0x225c15984138bb2 0x2224133889b05f2 0x104c34380aa84cf))) (q (q (w 0x9e42ec866705de 0x29043e187270ec6 0x92c0bf803d112a 0x2ae44481bb1012) (w 0x2244055825d1135 0x5fc01e888904ce 0x1adc33540ab8496 0x189c4c78621090a)) (q (w 0x10f4369870f0b9a 0x227c3d78a3b1122 0x225403e889b09c6 0x1f942c3854d0956) (w 0x92c01a83b7112e 0x85212ec0ab075e 0x25cc282800b1622 0xeb423d8943131e))))) (q (q (q (q (w 0x8ac12e839f0b3a 0x225c2a682a50fca 0x225405583af076e 0x13da055c24b006a) (w 0x1d428e425d8e82 0xace03e89ca84cf 0x240217cc4c714e1 0x2f344e7444b93ee)) (q (w 0xb9c496444f914e 0xa3c1458bb108fa 0x113e3c6844e85cf 0x22443f384cb0565) (w 0x12ce18a838e88db 0x1d2a265c4330be5 0x1b32273c3150992 0x300c42c44fb9392))) (q (q (w 0x14c02e81748a0b 0x176089819280a7 0x14e0cd805312c1 0x44e29a89a5095d) (w 0xeb215fcb97057d 0x265451f43ad932a 0x146e4ca8952895f 0x42009c9950025)) (q (w 0x26540064011932a 0x14be4ca852e801b 0x15c2294c9950a51 0x26543d74535932a) (w 0x158e4ca895e8a83 0xd2a2b8c9951611 0x265447e434b932a 0x16964ca89908b3b)))) (q (q (q (w 0x26e22ebc9950e69 0x265425f45e7932a 0x96e4ca825a897f 0x2ada1b3c99506cd) (w 0x26544464621932a 0x1ade4ca88268d0f 0x176a369c9950f59 0x265449645db932a)) (q (w 0x14b64ca852c8dbf 0xa22183c995060d 0x26545fc4289932a 0x3ae4ca80ea8de7) (w 0xb9a177c99505dd 0x35c44242e7932a 0x29458384728deb 0xedc2c6805d0922))) (q (q (w 0x1e5c0e7804700ee 0x161c2c18838814b 0x25440ff83af0ad6 0x1f7c18c86f5099e) (w 0x64c398866f0dc2 0x11ce323882f1166 0x124645b80e30d05 0x1db421481a90d61)) (q (w 0xe540c985d30e3e 0x23e20d4c5b1072e 0xdfc416819300e6 0xa443e38397072a) (w 0xde441641a98352 0x6a60d48000899f 0x10aa2b5c3771141 0x694357898305ea))))))))) (q (q (q (q (q (q (q (q (w 0x123c35e87c700e6 0xe5c1ca8b9d0fd6 0x22840938af8834b 0x67e039819f06ee) (w 0x1f1c22a82910c31 0x22fc0d2880d033e 0xb9c592419f8352 0xd5c59c41a58bb2)) (q (w 0x6f2341c4b30857 0x2ce42c38357010a 0x1bfa042c5d90bfe 0x1e24042826d143a) (w 0x69446286830de2 0xe6c1bb88a10bb2 0x2160d488bf0732 0x6961cc839b1439))) (q (q (w 0x67c45d81af0109 0xe5c48c408590e6 0x214267419f8732 0x1534096805e837b) (w 0x6a445f837f037a 0x22fc2ec8085105a 0x112c0d2405f8352 0x228202fc05f034b)) (q (w 0x214416805f06f2 0x2163a987c680bf 0x2120d4c37f1059 0x10c421480730866) (w 0xe5c1ca89291306 0x2162c3837f105a 0x15b40dec94d1251 0x22f41cd8395010a)))) (q (q (q (w 0x1faa02fc87300be 0x69c3e388bb1482 0x6a2042c1ab035e 0x161c4dd426d8922) (w 0x28dc38b856d118a 0x6941cd83951202 0x228402f88c1117a 0x12ca02fc87306ee)) (q (w 0xdfc416808514a6 0x16fc462408590e6 0x1dc435885cd010a 0x21633789290df2) (w 0x69643981a50ad5 0x9b20cfc19f0351 0x1cc40cf88b90162 0x22842a681930e7a))) (q (q (w 0x21cc02f81a506ee 0x17e0d2808505da 0x2162a683770161 0x18620cfc3a70695) (w 0x2a8c0c18a1704b6 0xdec43941838a9a 0x97a02fc05f1116 0x25cc170835110f6)) (q (w 0x1f94115861f0a0e 0x84c2a6800b0012 0x2f9c2a04009854a 0xe9c4a185370c3a) (w 0x12220d2c7e50a9a 0xb400481a5010e 0x2615282130016 0xf745428a3b0759))))) (q (q (q (q (w 0x1f94152837704e6 0xb6004854d042a 0x3c4b981a50911 0x9cc0a08a850802) (w 0x153410a82a506ee 0x141a016c02d0012 0x506152854d060a 0xa942a683051285)) (q (w 0x15c24441a5805a 0xb41528141034a 0x10041ea4057801e 0x15342d783a506ea) (w 0xb410787e50456 0xeb20a0c057054a 0x15342d0802715de 0x2f9c0c140278456))) (q (q (w 0xa942a680270282 0x77a013c02d0fca 0x15c01389430576 0x15341528009005a) (w 0x9e57583ac8013 0xb6004854d150a 0x2e5c1a38a7d06e5 0x285c2f086390cca)) (q (w 0x153437f802d1286 0x1ba431c8596805b 0x2e5c1ed845b075a 0x176401683510a6e) (w 0x9a016c0090bbe 0x15342ef802d1286 0x2e429b40098012 0x632004c54d0012)))) (q (q (q (w 0x492013c075026a 0x1f02016c05f019e 0x14da02bc139167a 0x175c30041258ae2) (w 0xa140d58634826b 0x15b425c86148283 0x69621a85328307 0x56a0d4c4750759)) (q (w 0x15c20efc4f91086 0x3c29b809b08ea 0x78624181e0841f 0x13ea061c4790185) (w 0x140c10ac05f070e 0x8ae13e828306c6 0xeb20d8c1b110d9 0x21c0f0426d9556))) (q (q (w 0x177c2d683fb0976 0x153430b826d150a 0x9b6520810a83c3 0x13bc02382f313fd) (w 0x130c538898509d2 0x9ce02f8467099a 0x216a135c37104d5 0xa960eb81dd16a2)) (q (w 0x210215dc4c908c9 0xe2c16742e191ca 0x1a4c21c8305804e 0x17c0c989490742) (w 0xb3c1e7844c868f 0x176a1a8c05f0a4e 0x17c57e43779646 0xbec4cf818a872b)))))) (q (q (q (q (q (w 0x27441188118872f 0x832118c0c10396 0x11244e1420d8b46 0x20f422480fc8733) (w 0x8845e48c1a81fb 0x1b6434982a3049a 0x73c4ba877b0732 0x20f447f88630326)) (q (w 0x1b9c224881d1162 0xbc44ba439b80be 0x112445881cf0732 0x41bd889b0733) (w 0x1b9c41e81570242 0x13dc0a8c1510292 0x25221d2c48502af 0x1a221eac57f084a))) (q (q (w 0x2a7c17f82eb0406 0xe6a175c05f01c6 0x3b425d439b952a 0xfee2a2891287bb) (w 0x13e2045c08b01d5 0x5d4132808b01de 0x22e06081cb02ee 0x2a4435586e515c1)) (q (w 0x3ae41e881d0dce 0x54407586bf0115 0x1052045cc0b1162 0x14ec0e687d700e6) (w 0x3f2075c89b0552 0x22c3fd80eb152a 0x2efc44d82a901c6 0x20f41d28c0b1162)))) (q (q (q (w 0xbcc366408b91a6 0x135c1038435076e 0xf54344868b0d8e 0x73c3cb813300ee) (w 0x3ae02f81930e3e 0x1a3c17f821b035e 0x218c04c89010f82 0xaa404588f111fe)) (q (w 0x38c1d28c0b1162 0x226a045c83d11a6 0x55a045c08b177e 0x22e4bf808b0902) (w 0x6c2077c4e10fa1 0xf8c29f40fd8626 0x10e4e882310086 0x22c433682a9072d))) (q (q (w 0x55e520848e82a3 0x5de1f78b5510e1 0x2ea0d8c05f0609 0x17c3d140bb8906) (w 0x1e02f80068463 0x1a2a132c05f0d11 0x17c365430580be 0xf8e02f86c4874b)) (q (w 0x214220ac05f0e09 0x17c383447980be 0x122602f86ba8907 0x1a02248c05f0cf9) (w 0x17c1ec44b980be 0x59e02f816687b3 0xe2a091c05f0245 0x17c527438b80be))))) (q (q (q (q (w 0xb6602f82d8899f 0x1422270c05f0ba9 0x17c09f44e980be 0x110e02f8442827f) (w 0xf4a162c05f0589 0x17c39043d380be 0x141e02f857689f7 0x135a26ec05f09b9)) (q (w 0x17c27544d780be 0x3c602f80f089d7 0x952284c05f1185 0x17c038425580be) (w 0xb3e02f82ce80e3 0xe22269c05f09a5 0x17c052438980be 0x2960b186d080bf))) (q (q (w 0x3c2293c17f10a9 0x245401540f18346 0x49c3bd402b883a 0xe3c1428ba08347) (w 0x150633786f90a16 0xbcc26384c107c5 0x24a44c186cd0f3e 0x10822b5c0830e8e)) (q (w 0x18d421c82d704a6 0x23943fa89510f66 0x11fc27b4421835e 0x165e24884788aef) (w 0x135a0dec1bd1369 0x37425583d905e6 0xf561ea87968b5b 0x2041db8775027d)))) (q (q (q (w 0x1f4431381428b5f 0xa8416d41439282 0xd6418e862d017a 0x1b0c25c84890d6a) (w 0xdfc41e40bd840a 0x22c41ac86850716 0xd02150c86311fe 0x1fea026c33f009a)) (q (w 0x6bc0d388f114ae 0xb6e41e86e7121e 0x47406080370e89 0x73a1a0c1c90232) (w 0xe32178c97505e2 0x15141ad894d13ee 0x142c49489010c6a 0x218c47f891314d6))) (q (q (w 0xc4c069815086ff 0x8ec35384fa8913 0x1ab428e86f10dc2 0xdfc11dc0830cde) (w 0x244c43188ff121a 0x23fc11d85068b7f 0x270a11dc91310c6 0x37c471823b06b6)) (q (w 0x8ee458866d02a2 0x1756336898d1161 0x11403783410fad 0x6340c580cd0716) (w 0xc44342819d10c6 0x19b443188ff061a 0xd6c1ac84890ff6 0x11645885d50892))))))) (q (q (q (q (q (q (w 0x218c0a882670715 0xd5c0c488e31162 0x62647f88630d0a 0x25ca0cec4910d09) (w 0x6bc41542678a9a 0x176e1488af08683 0x1876033837102f9 0x11f436d86410dbd)) (q (w 0xedc47c819288fb 0x91e1238ba48c3f 0x242316cc551135 0x40c4b6830d0b0e) (w 0xd82048c0830c6a 0xe4c3b082d107ae 0xb4637887470ede 0xaa418c80d3072d))) (q (q (w 0x28a44bc84b28633 0x7ee1b781fa86c3 0x1b321ebc5810905 0x1c7c21a842d0812) (w 0xa540f644098326 0x63403b803a8c83 0x17dc12c82d08077 0xb5c1c7467d8bf2)) (q (w 0xea18dc6310636 0xb3a01dc1cf0362 0x10b400f83cf0922 0x9c09884e50852) (w 0x3a625c80e88363 0xe2c1a384d108f1 0xb3e0c98693004e 0x1cf434984390075)))) (q (q (q (w 0x864143403b8326 0x29ac4b8835906b6 0xdc172438f8966 0x31c1d642e581ee) (w 0x30430e8012879f 0x25f4076809a885b 0x20c3c044e588fe 0x25420d808c8c3b)) (q (w 0x341e083e68c63 0xf9e0348067075a 0x1072340c19b0eb1 0x25fc0cd86810a7e) (w 0x1a2629f84c48d03 0x1a064bf819b0d02 0x1a264bf819b0d11 0x47408b80c707cd))) (q (q (w 0x14e420e803705ca 0x66c340868901ee 0x14fc4b043e792fe 0xf9e4bf819b07ce) (w 0x229a340cc0111d9 0x14ec20e43418682 0x1b8a344c97f0336 0x1a2401b84c50dd2)) (q (w 0x1064333468992fe 0x474116800d04c2 0x24ec1d6863105ca 0x3dc08b80c70052) (w 0xf9c4b084c50d12 0x25fc5d1819b083a 0x12040a484f48053 0x2584240835281ef))))) (q (q (q (q (w 0x14140a684f88293 0x9864b080290292 0x234144c2890001 0x31406383ad0082) (w 0x18c029805907f2 0xa40cd81490a0a 0x98420e8961098a 0x3ec4d640539746)) (q (w 0x5262b8853e81f7 0x14ac21883af12c9 0x66403681930e3e 0x21640dc810101fe) (w 0x2e8c0cd80fb0052 0x16451740ff80a6 0x1660cd80f30332 0x6dc0df80cd13b1))) (q (q (w 0xdf403e85770202 0x2e8c07f80590f1a 0x1d3442c405980a6 0x203c079819900f2) (w 0x3ec01480590abe 0x1660298ba30336 0x54c0a2874d0cfd 0x14c07d8ba300b2)) (q (w 0x2fcc4c640538052 0x26341c289d480b3 0x106c199848c80f3 0x286c22b40f38752) (w 0x3ee24687110752 0x3fe4e880b70de5 0x4207dc0fb03c1 0x1e14080c37106de)))) (q (q (q (w 0x2bdc1f78719136e 0x141403180fb0a3e 0x66c22e858b01fe 0x148c20e89610866) (w 0xa41e483af00a6 0x2e8c26280f907b6 0x131407c84bb12fe 0x11f207cc97f1746)) (q (w 0x10641d684570bba 0x3cc05b848c81f7 0x1d242ae80b881e7 0x3ee5c980fb10ee) (w 0x1f8c1c085db04e1 0x3ec05c854d0aea 0x10cc1d7844d0a3e 0xf6c01483c90a46))) (q (q (w 0x2e8c2628961083a 0x115a07dc05312fe 0x147c07d84190bb2 0x10cc1d780f9089a) (w 0xf6c4bf80530a46 0x11dc25b40f99746 0x33439c807881f7 0x31c07d819b097a)) (q (w 0x9e413b800081f7 0xd5c02a805b017e 0xe0207fc05102ea 0x444144808d00f6) (w 0x13140cd80ff018a 0x7fc20e896100c6 0x334585831505fa 0xb8c33786e100fa)))))) (q (q (q (q (q (w 0xa428284c5151a 0x25fc5d187bf097a 0x1a1203dc05301f2 0x3ec03d40ff8506) (w 0x2584014850500c6 0x2a3403e8341083a 0x25fc5d184c501f2 0x1ec07684bc80f7)) (q (w 0x25fc5d184c501f2 0x1f207ccabb00f7 0x25a07dc00106f6 0x402088c1110512) (w 0x5f402a808f007e 0x2dc5de415382ea 0x3044f184bb075a 0x66c0f480b781da))) (q (q (w 0x10720bac0c101da 0xa40cd81750086 0x25fc48180ed12fe 0x5d61dc80008087) (w 0x54a0bec2910001 0x18c029807b0336 0x258401480430a0a 0x54e4bf80f9083a)) (q (w 0x18c03d819b0221 0x107401480430a0a 0x3e44b08153018a 0x8b408e411192fe) (w 0x444080803f012e 0x1414031807b0336 0x258420e80290086 0xba04bc97f01f2)))) (q (q (q (w 0x10400883ad04c6 0x1540478093007e 0x31406380970652 0x1074282806302a6) (w 0xa40cd80f912c2 0x10c03d897f00a6 0xbc07c84c4805f 0x52c16e402f92fe)) (q (w 0x2ea020c02f0336 0x14143bc81470182 0x2584262802f0052 0x10741b680408087) (w 0x106017804312c2 0x10e062836502e5 0x14e1ba82c306a9 0x114c282814b0486))) (q (q (w 0x66c0fb806706d2 0x2584262802f0052 0x14a02ac041083a 0xdb40cd802f0086) (w 0x25840a5800f0082 0xca2007c02f098a 0xbc0a5800f0692 0xfc08b400f92c2)) (q (w 0x3b406080430026 0x66c0078505028e 0x2584262802f0052 0x30a007c055083a) (w 0xfc1d68013056a 0x51c07680c103d2 0x18c034850513a2 0x258420e8055001e))))) (q (q (q (q (w 0xbc014819b098a 0x3e01783791746 0x1494009c97f0a3d 0x10f41d287868053) (w 0xb3a017c4d509a2 0x20c3a389a71362 0x6c416781ce8083 0x2d74349871f0a02)) (q (w 0x19dc21e819309aa 0x244c01488fb10be 0x10e03b81668053 0x2542029c0cd12f9) (w 0x151a02ac94914b6 0xd8c0848a0b0ad2 0x10543ab84e90a02 0x18e0f5868d0e1a))) (q (q (w 0x18c14f832f05f5 0x217c511864f0446 0x1e2c041879d11f6 0x135433786e10ba6) (w 0xd5c26488d109a2 0x180c489406784a6 0x9e432785870be2 0x19c3668a230866)) (q (w 0xbb418589c306ae 0x191c041879d0de2 0x7400f82b880cf 0x36c25583d8803f) (w 0x23e2a18a5c80f7 0xdda049c35b0edd 0x17043fb40978a9a 0x23b205dc7b70ff6)))) (q (q (q (w 0x15fa060c58d07aa 0x187a060c0c1157e 0x118403a818d009e 0x260c17984390fa2) (w 0x25240708957132e 0x19bc48089290742 0x1b1a027c3b70b1a 0x31610380c384ca)) (q (w 0x31e15484671149 0x1bea076c93d11b1 0x4065a980f98706 0x12e403a81331381) (w 0xbfc18b82070d86 0x19bc37082a916a6 0x45e195887c8223 0x12440f5835b04f5))) (q (q (w 0x19d40c780e104ca 0x4cc3a786f912ae 0x10fc3b38465025e 0x211c44987270f86) (w 0x51e5918ac2823b 0x1f4a0a5c0e30e75 0x2e7a0a9c89715ae 0x3aa0b9c7c30e4e)) (q (w 0x52c47982010f9e 0xa940a9817301c6 0x1a4c38f86e1146e 0x64c3378901025e) (w 0x404283415390ba 0x23a4453889101c6 0x1b842e986e510ae 0x9e402a41738cde)))))))) (q (q (q (q (q (q (q (w 0x1e943a5883c8333 0x211c02741b79082 0x6fe071889301c6 0x3020f4c6771219) (w 0x11144a441f7837e 0x3040df81e8845b 0xaa41c3833e8183 0x7a64d182b2837f)) (q (w 0x121a006c00d14dd 0x3c440442438aa6 0x224c42388911112 0x1e6c0e780e3118e) (w 0x132422142618a4e 0x224c221889e84c7 0xb144004271912e 0x18ec1b78b328513))) (q (q (w 0xb0e1488134856b 0x22244d1811d113d 0x13241ea411d8f36 0x2ae07180aa858b) (w 0x241a16eca5902f5 0x3c444742e58c9a 0x224c42388891012 0x1b3421184ec81e3)) (q (w 0x20541c7882085fb 0x2fa428182a91006 0x19bc37086f905fa 0x20441ae8360862f) (w 0x3c418b88a511ce 0x634422837b014e 0x44db86930df2 0x17b42e981930cde)))) (q (q (q (w 0xc5e293817f12c2 0x206a078c0f11121 0x13fc28184710f1e 0x1c17e872517d2) (w 0xf940c68027014e 0x26dc3b686930df2 0x19bc07180df01b2 0x25840e785d30326)) (q (w 0x1e078852702fe 0x73c13080cd03c1 0xd7425943298a4e 0x229447388110df2) (w 0x3c419480070cde 0x2efc18b817f12c2 0x134403b8596800f 0x9e416780550f2e))) (q (q (w 0x17ec45a86350a2a 0x220c4d888a91096 0x260407681370262 0x3c60c98693004e) (w 0x22745bf8a270ab9 0xb3a098c5d906ee 0x22a445a88890a2a 0xc5e0c989811362)) (q (w 0x245c1a3838b06a1 0x1a4c0138907113e 0x190c25d43298326 0x5dc47d432f9132) (w 0xb3c199c7770aaa 0xca428a832f0716 0x26044d882fd062e 0x64c349818d004e))))) (q (q (q (q (w 0xb3e1f281cf019a 0x23d444882a9071d 0x1e6c16788e9114e 0x2114098824307ca) (w 0x1db44db85ed01e2 0x1be40c986930ba6 0x1c1bd866f0dc2 0x231c21f8128859f)) (q (w 0xc5415489d5071e 0x236445288e7111e 0xdec167885311b6 0x64c38f86930bda) (w 0xb3e33786e10df2 0x119c3c781310a3d 0x3c0af85230682 0x174c4db8007059e))) (q (q (w 0x229a098c00102fe 0xbdc24842cf862e 0x224c44c847907de 0xc5e0c98693004e) (w 0xc5c020838b0665 0xbf419484ff0a2a 0x9c1f289811362 0x1a4c0c68077039e)) (q (w 0x166435b43338326 0x1f34259862f06ae 0xb3c19988f51122 0xdec07881cf108a) (w 0x64c34989b70bda 0x1db41f2866f0df2 0x409880970ba6 0x45ac886e8693)))) (q (q (q (w 0x179c1f7859f052a 0x25c2fa8b7f0a3e 0x174c3b6802b001e 0x4c4003834902fe) (w 0x12f41df86b6800f 0xd5c06688c70b32 0x223c18a84b31296 0x22945df866f0df2)) (q (w 0x1c0bf852311ce 0xdec44440078262 0x1f12098c683012f 0x2e7424786eb0dd2) (w 0xd4e52087c48693 0x149c5b78845091e 0x1a4c1bd88890692 0xd2600380010326))) (q (q (w 0xd5644f81570ac1 0x176439382911735 0x2e7440a43658d06 0xaa42478ae1071e) (w 0xf94121879b065e 0x1cc09b85ed06ca 0xd5400080cd06f6 0x1a4c370800106f6)) (q (w 0x1bc437289b70eda 0x14742e981930cde 0xd240038083134e 0x66c4c9802a86cb) (w 0x1c0bf83650057 0x290408585b286cb 0x1e6a1b4c7271012 0xda2183c6a5060e)))))) (q (q (q (q (q (w 0xdec183836d8376 0x1be41a4851d0002 0xd940c9866f0d26 0x1c0bf802b000e) (w 0x122c5ce85fc8057 0x69c5ce87ee860f 0x252a1a4c17f0dba 0xdec4478315060e)) (q (w 0xd2433786f90002 0x1c01588a511ce 0x7843cd400782fe 0x41a015c0cd01c6) (w 0x47c08c80370166 0x19d41ad87148167 0x41e248826504f6 0x4665bf85f50ab9))) (q (q (w 0x8aa08fc28f03d9 0xb3c4e187c1053e 0x229c45884d114d6 0x273c45a88890bf6) (w 0x1a1213dc8a91096 0xd6402482830716 0x141c28e89a706b6 0x246c1548975127e)) (q (w 0x4dc483886b113e 0x10426a8346860f 0x123425080508083 0x72425d8945016e) (w 0x1ea4020815080a3 0xc1c44d886311fe 0x1eac53840b7800e 0x138455085570c92)))) (q (q (q (w 0x1174226892303b6 0x9f425e84bb075e 0x1e2c03b80cd0f36 0x1344082871f0f02) (w 0x269c36688e509aa 0x64c04185d30a3a 0xc1c05b843d0cee 0x1c5df827b000e)) (q (w 0xd2614184fa816f 0x37c28e8a6b00ea 0xaa41b0839706b6 0x215c47488f511e2) (w 0x4dc05b88911352 0x2de5df800704f6 0x1f2c066835700a1 0x1f044e1848b0f36))) (q (q (w 0x139c37c828515ba 0x29ac33b82a9062a 0x238c46c888f0cde 0x2efc05b88a511ce) (w 0x2dba05bc00702fe 0x1f14520848f0dd2 0x22c40c981410d26 0x3ca13dc8890bf6)) (q (w 0x251425d845b073a 0x1e6c1f681cb1482 0x2a5c3fd895d019a 0x18b4244836102a2) (w 0x9ec09b889b0f52 0x3ce00380b7177e 0x1f3c535835b0691 0x54639385410f7a))))) (q (q (q (q (w 0x544520848f06d9 0x269c37c807500ee 0x3cc359866f0a3a 0x2efc13d8137060e) (w 0x1f2a079c007016e 0x29043e5427b8dd2 0xc545a981410bfa 0x19bc3708bbf111e)) (q (w 0x3cc45288e711c6 0x25b205bc007016e 0x229a079c285088e 0xd2645a85fb0e96) (w 0x2efc03e80e300f1 0x57c0bf834101da 0xd9605b800f035e 0xdbe3e28a410fd1))) (q (q (w 0xdd643a8a570fdd 0x6ac1b7813700f1 0x3c0af80e3034e 0x239c18a89d48357) (w 0x1f407181ab114a 0x3c0af8365177e 0x1044d340b7816e 0x23c45df889b0357)) (q (w 0x238c47f88631162 0x1f5a1b2c0071236 0x1cc247839914ae 0x2efc28e89a71136) (w 0x22c433688e306ca 0xb442fc4365800e 0xb3411542d1887a 0x29ac4e187c109a2)))) (q (q (q (w 0x212c4548677059e 0x17ec4538889116a 0x227c01583288457 0x1e3c014432990d6) (w 0x12ec1f2845d062e 0x1454472879b03c2 0x101c3c384970652 0x1dc09b843d0cee)) (q (w 0x1d1c4d380cd0a3a 0xa60c9873d0106 0xe2c1ad835901fd 0x26a444889c30c6a) (w 0x1db4014885711d2 0x14744d385d300ea 0x2dc1b28bbf0456 0xebc1794029800e))) (q (q (w 0x3341ae84bd1562 0x1c7c26a84d10f36 0x139c366894b1386 0xc5445281930cee) (w 0x236444788c901ff 0x1c5df802911ce 0x37c061400786ca 0xbdc15887c102f6)) (q (w 0x12cc1f7827d0506 0x22242fd88af14d6 0x1b8437c88a9116a 0xf943378957004e) (w 0x2262014c5d30eda 0xa641b440c382ae 0xc14394847101c6 0x1e3c0b282f70926))))))) (q (q (q (q (w 0xd540a880c307de 0x14744d386b300ee 0x9c1f28029026e 0x1cf433789570df2) (w 0xa62e9876d0326 0xc540a0827b0915 0x1be40bf88e7111e 0x1c1b28bbf0cde)) (q (w 0x1c0048bbf0052 0x1e05b856506ca 0x1f22014c3750a45 0x2d944c381ff0016) (w 0x19bc3e086e10536 0x2dc004854d1352 0x3c0af807d01c6 0x7f43844009800e))) (q (q (w 0x124c3aa87430a1e 0x1e3c03a8265060a 0x20140ac89c113ba 0xd0407688570a3e) (w 0x1f4071890302c6 0x1cc4337895702be 0x174c3b681930e7a 0x6bc5d1800f02fe)) (q (w 0x30e13c8bac8017 0x2405b85650015 0xa400381af177e 0x1c0d3817f1206) (w 0x8c1e78232800f 0x1f8a004c54d137e 0x127c27b400b8eb6 0x18144eb83ad1436)))) (q (q (q (w 0x60459188aa8047 0x1c4448001113a 0x2c8c4844029977e 0x28b40fd8014816f) (w 0x56219843f141e 0x5415d800b0f35 0x2e0c68c1b0242 0xc541b0818705f5)) (q (w 0x260400587270552 0x1bc437b86a90dae 0x2dc2ec842b0ede 0x2c59188ea8017) (w 0xa45df889d0516 0x18142ec8a1304f2 0x1b3a005c001000e 0x4a200ac23f04ca))) (w 0x19bc0c989570e3e 0x53 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,103375628089504463476408327),(3,1117019715812147231),(4,41210936229538909918150507829535121522),(5,41210956511948514307780757918803296287),(6,69823804974935439404499110),(7,1761313),(8,98967590600843),(9,128657893703713),(10,32038157726939636452900870),(12,1058472916629209118),(15,517972787932028935),(17,74962293205216857603391603),(19,1288079523354763275),(20,968317902497505297),(21,71032915135853724371771415),(22,15089589791725851959306),(23,61151627513902261114204163375257821216),(24,75264524642109965081100456),(25,136901345615986),(26,14362787926),(28,53198971783196262018416775),(29,19109680920556404512414883975111368730),(30,963870386419859479),(32,20106601917395090605436000027101356055),(33,15089702383366206349327),(34,4868318102952823195198904185651231),(38,1414163272303001611),(39,2332732150294759442171190384525343),(40,314457132859015865658455700498180610334835),(41,120410952581143),(42,72844274430684240670031904),(43,9186996507748172447766),(44,65892287042749350055206967),(46,47834259308566),(47,282281462117727544507394940950),(48,8080196385067437056042),(49,10215629338908794238463701782428186245173903463978072453193758277472944162),(50,123709487775768),(51,4746383463504526401792493467656224),(53,7564079388915934544008),(56,963203790936997240536834424849),(60,4243016879569996300310),(61,1012735900725291188674200068119),(62,12214255649),(63,435807790716356108556700885127),(64,12618090917005437362198),(65,413),(66,71032915284528045936205938),(67,127008022642823),(68,321),(69,131956093378672),(71,1612416774937829446),(72,47756739275831658301095966),(73,1441184319573172256),(75,102266325909558),(77,8080619762471717273746),(78,1121528809910419486),(82,981886975428763675),(83,792356586808438597562869219360),(84,1121530463070642386),(85,581898014015761143380039688215),(86,1121530463808839890),(88,8338914727845095194738),(89,4340958121495338938979303585644689),(90,1058472916428152946),(92,1062978719844090065),(93,827016490277997801603527335960),(94,38091735754146744303198525659444054403482143244294),(95,4026990640),(96,326709292092690150405272723784081915248671),(97,788221203784802347),(98,30829084315358019092299782),(99,65893319875754501448589363),(100,14698078355),(101,134156593619154),(106,12618117929806504124441),(116,212942008510136900825406062598),(117,136129065422540002023336998713184831586322),(118,8265123232001669980187),(119,103366958025214777635823691),(120,41210956484709903032618051183141183515),(121,15200662114420499152913),(122,136904768413877),(123,986406529451401363),(124,777461105199692869254003482673),(125,442401),(126,1441184320042803225),(127,36225235712940881987867454631424819231),(128,6369444173131509922946491580030998),(129,62129386946608),(130,4464621021529240895520),(131,53171574250564517535711672885842100230),(132,916177787583101432530488442964),(133,136351656902713),(134,1666466566462398514),(135,557129238669591922963502260255),(136,20106906165908874219120715119674408966),(137,240186967199498103152342990870),(139,9187293788211378331798),(140,1085492316041617522),(141,70426718083504490834690182),(142,337597330710349157287618440994686123638815),(143,1085494517749375145),(145,15089589791726120427526),(146,15101231249),(148,100955858443749600448995345),(149,129207784661197),(150,16174653495),(152,792354471594082637732783800352),(154,1085497266796888209),(156,63779392602162),(158,517970588104065111),(159,222846737750271085600548470799),(160,62126165319697),(161,7627032830268672713277070407041111),(163,8892389084009711517726),(164,123709286514833),(165,93695994163116321102151711),(167,8486484175187554664563),(169,4665404862539756770088531133726751),(170,111229698818183583327068231),(171,1013389634442616855),(172,104584702257691367991140371),(174,1116994972370288697),(175,14362001441),(176,4746638510285410799007433988112416),(178,1558304301117038618),(179,15089702383366206349318),(184,3357573164031870754841),(185,4543720319922956357463370306420767),(186,6641625090540633333793),(187,110025605532102609328627788),(189,93702598165047054264844328),(190,16174686353),(192,132505849405495),(193,7505377983404543734616880419979314),(196,22747295617143131117063090150218298031348463697951),(197,1288047087694594070),(198,1288047087694594062),(199,1288047087694561294),(200,1288046537603203086),(201,428),(202,9150404802557564420126),(203,931042135182645058132087799841),(204,72842245180744791612596256),(206,247603725516224686323537100806),(207,16175079625),(209,270248416054075421),(210,1585320401323008032),(212,986406530055766216),(213,2454419179369517896171386722058271),(214,53332488216593),(216,3724613747799689189566023328769605180508594203),(217,9187564030580252598417),(218,4464621029226963460152),(219,614090801750051959004069101598),(221,123707273224246),(222,517972787999858726),(223,94904919856627961284608033),(225,15237978922786587140113),(231,17594266632214),(233,16712007861),(234,851282596570955932),(237,203417369329699),(239,8080583733674698309770),(241,98416089710726),(242,124804368777350),(243,986405980367044723),(244,9150666047630171619382),(245,14905419600110310195234),(246,1085494517749383337),(247,95117554827398),(249,136905372786857),(250,183632468197390),(251,313096999642935135708181922857503607226399),(252,311),(253,132504574402717),(258,1324087979945549830),(259,1324114368224616454),(261,8043428966921446613014),(262,1121523315238051975),(263,557139214299982732749607936139),(264,1040455772226838663),(266,2292159902540341538861246558117922),(267,2951812335760220307470),(270,1058466323318284403),(271,1999021),(274,1612345298024603689),(278,508960090112991264),(279,111230362932560310414999606),(280,14942407690241203429452),(282,544997683224977441),(285,39881586497192807100286866479332458527),(286,1342104577746755594),(287,1342130966025822218),(289,57494912166266087438690674832132268058),(290,53330005327897),(291,1062978719373975691),(292,1765440743427858438),(293,986406528108871734),(298,435578046205519662110949182453532078579718),(301,98967926169768),(302,12618559319405035716695),(303,1058470170803470504),(304,554663031953063593589235515423),(305,299615948062349129859136675872),(306,1823976541990764550),(307,71032915243979706371031154),(308,4746623645332425819207001845456928),(309,8707655931444491165841),(310,1117016414861008953),(312,5030607089134016699139895255810080),(313,3858483556694910338239653052797115670122872838),(319,128657559036018),(323,277328793864097631546246447120),(324,3205006988825065155456645919424542),(326,517973337956999210),(329,8892168412026620747834),(331,833263249520951440),(336,39880612835046621321395870992745816074),(338,196828017123363),(343,113652751966364216383438932),(345,1080987068085764150),(346,1085496714960543858),(347,289712427268387664956875931682),(348,517972787932479526),(350,9150422813659485626426),(351,102266796662930),(352,13872496542763753201720),(353,1085497266796880017),(354,4464548962832469975062),(355,891425031574052344718489354278),(359,41210611589652314130715559830273384471),(360,68462706006797076615730122034721865760),(361,132504909906065),(364,14351832620417824284678),(365,131951999451169),(366,51509653890049997393332488773183012898),(368,74959230424131299029811230),(369,2039922),(370,206724829847640),(371,1121528813869998255),(372,129207314391179),(373,421969577030705656456758333513648002187274),(375,1085496718316494962),(376,18136064266755552825303066),(377,183624683593798),(378,1843281),(379,409868250168680467),(380,16617317566374991582866159095785865222),(382,104575662479396918909943823),(384,10551785325185745502233),(385,130306826453197),(386,1841990940500246534),(387,5030631847935023776678176526434335),(388,9150296712870456139806),(389,96723216208173269390852128),(396,299616248301339463385859964953),(397,112441907680863969712799769),(401,72845344589573134576918664),(403,120407060537458),(407,7018293143788341619373525996847135),(408,136351858475181),(409,4036905872940675771275072670609101508936196122),(412,871584747920597225230045757472),(414,71952335094390630085134960507564015639),(416,1008908581716049953),(417,15772262461),(418,12765561280206010277919),(419,2028481148239097677074515515138071),(420,614085966194455548264196816928),(421,16175079636),(422,132507057742034),(423,94904698711896048877920306),(424,117269752556264099083411545),(425,1013412181007876112),(432,36574249064727902658232346),(433,247606446115881701997610811420),(435,70730462468695505940086929),(436,6490985159436812755039172818100239),(437,767579045237236939775961128998),(438,792356586845314003684968095759),(439,1013412174632255504),(443,132506923581658),(447,4868357695575536308212293714706464),(452,16617317571326145321508789697367990287),(453,14351814606019314769930),(454,4126125166018348756271647798104106132606124066),(455,435612939698086789559169020407340656230416),(456,1017933926738837618),(457,175925618933792),(458,247614305093047990154204168202),(461,72542412077327681185513490),(463,1085496717980950733),(465,9187577554025263587538),(466,61146942257474661218891842470466420808),(469,136905305669845),(470,14228750536),(472,1121523862779265176),(474,58830449360938),(478,12027736550504451858438),(481,128108541436114),(483,202317723697169),(488,14942268070955837972498),(489,145657469609199642671983077534381105168402),(491,279804675123381625397363220514),(494,118211594100883),(495,112443752355270242096021554),(497,30226576990133590396829724),(498,199027308847139),(504,16711647413),(506,1103448436743397464),(509,8855491060922825105507),(511,931042139757982528365619109949),(513,8633995072431021236365),(515,436899196801646618),(516,53331481591822),(517,1639371844329496620),(519,269902968788146322503121567778),(521,136905372819570),(522,1824012830304206920),(523,118211795402866),(526,123155906691105),(527,12684034080),(528,2454448891441839511367138140241951),(532,183623811153990),(533,16175161405),(534,54407860709329341582041233),(535,183623811121166),(541,1035907085977788447),(545,299615948062349129859136684064),(548,1080966175620202557),(549,371),(550,58829979648070),(551,8855446079357343432762),(552,136905372786869),(560,2332724718724998253256490438705158),(564,12322825909438941159438),(566,8855446061762875154486),(567,12470404365078758055954),(569,7895918115859816964126),(572,1747451636638908488),(573,120410819158130),(575,120410953375858),(577,1837523629186318408),(578,120410684416114),(580,4868318102952823195197803130511385),(582,981901281160478835),(583,1013393482733314071),(584,1751918947952836614),(586,503637843795665278203456558679590902759458),(588,113652751966364216383176756),(589,819754099772031030),(598,1540279456911474758),(599,1013428127887089814),(600,103371643899066700337438802),(601,1441218405239021600),(602,1540278906820018198),(604,1769933346462318598),(607,1121528812528042168),(610,123155906756641),(613,1657439569421631592),(615,247605841542286926641138581510),(617,16617317561419300461217300369379508230),(619,15052993577442018517068),(621,481941791085092944),(622,297135835857889432578000748568),(624,4021867640762111950892),(625,1121525515335155826),(626,66196621561609045002100850),(627,4464621025927757226016),(628,15052993577442286829597),(629,1837530777085706321),(630,1558296054712582170),(631,1558295504352788506),(637,136122750940485778154724214206602305159174),(638,549957784193497929607120731413282958934050),(642,8264852994036614610977),(643,30225322453890797161152543),(644,8276094658304262991257186722897949),(645,4026925088),(648,2028466290842526529400892819652623),(649,436896997509955606),(650,1585333595798052896),(651,10551974491763392094230),(652,32438814507037),(653,9150666051479267770566),(654,409860003831472142),(655,1053965468711075873),(656,4665484102188652763256395961466894),(657,1008926173902356513),(659,981886983817388059),(660,1121528264315732168),(662,1085493969134739570),(663,136905037021384),(664,12987052816778924843040),(665,1585320401323032608),(666,1117021914432864371),(670,8634112177563386011744),(672,9150404794864540024864),(675,194620672491619),(676,194621209395299),(677,15705333875),(678,129208120270962),(679,15705358563),(680,15436898419),(681,10551929453568162258970),(686,124806650757288),(687,123155772538913),(688,1116971880478400527),(689,986400482003206258),(693,2028481147936829441292492695920668),(697,950361788171845811),(699,120410952908914),(701,1044962122311319761),(704,15089945614031377539106),(706,963870379506655255),(710,56630755123222),(712,539798078894301289120163684366),(714,32040223802813787805122570),(715,247613398103517339262421909510),(716,14295728242),(718,98967590625448),(722,1121528814205804689),(723,465522895143708307142464802077541291606022),(724,9187559539075454533801),(725,4868357704340248473414348109504538),(726,55497297305169081291358455222612803607),(727,465525387689586834457206067663668479442959),(729,1441184320109928477),(730,13208413748962376736809),(735,21925134060230659347520825251581982248843505516550),(740,10551929453568162258958),(745,416),(746,594277112176858300195380060191),(747,132505379938449),(757,128657559011467),(759,118207567519858),(761,1657386792527921232),(762,12147990642),(763,1657386792527724592),(764,1657386792259289136),(765,1116994974383554617),(766,8043600154838469697559),(770,136355616759923),(771,1666451723256750181),(773,1630361895557357579),(779,124259244089458),(780,132506923434160),(781,15772262588),(782,369),(783,56630687907854),(784,98967590600871),(785,120410818887794),(786,1013396231512383511),(790,8855274924974552252467),(791,1085494517279613073),(793,136904365981810),(794,3758489632),(795,120410953359474),(796,16443416690),(800,1085494517749325969),(802,8855148803290304872478),(807,1693419988130267192),(808,8634062632476437217395),(809,13872496536165609562167),(810,986372986695770134),(812,1121530463808970936),(822,8855419042361449373723),(823,432),(824,544997684231733304),(825,74962256073004392680521758),(827,62128917250080),(828,4169432579003828797472),(829,819742001720664094),(830,560846487607681651636061303832976388538400),(832,1035951070201561121),(833,11807001703885046210592),(834,14315123789751604543522),(835,136901278662770),(838,15089887040847405711394),(839,3449143),(840,16174915772),(841,3514655),(842,3547451),(843,886437612163849164542370693178),(844,916146359274931756155043266610),(845,3186967),(846,1121525511442636914),(847,63779392733266),(848,15100797085),(849,508937546298998801),(851,792375319070627035314632597536),(854,517946396431958042),(857,17594266632209),(858,14499591230488700059682),(860,14794739135668052885538),(864,3186983),(868,3186987),(870,53332488618016),(873,8892375601801084854448),(874,3187015),(877,136905372278937),(879,9187564043223227007144),(880,3547447),(882,3416379),(884,15100780689),(885,17594266599441),(886,247606446115877198397983440924),(887,711649014735487006),(894,15772434605),(896,3285347),(897,3285353),(900,1630361895557636173),(903,36574286156395326617550880),(904,1103501769634365555),(907,13208413754460270772294),(909,131956428898385),(910,70730646661362233630933022),(911,3514703),(913,3187027),(915,819734300642762767),(918,136904701657257),(919,1080963972637270070),(920,3514711),(921,100949475338879189205049358),(923,343),(926,3514715),(930,1080944184179867760),(932,136904701190297),(933,4464621025927824343072),(936,1116972981198831736),(941,120410953392282),(942,131957100552306),(944,1585329197751664672),(946,1121523315976626377),(948,16711614645),(950,3416427),(953,132506654916777),(954,12618090908207934595091),(957,32989308600346),(959,614090803299830711702534963232),(961,183632469254214),(963,1585329197751697440),(965,3416435),(967,12765628834200420835359),(968,554663030920027897868583698464),(969,86446239720617418101612558),(971,17594266599438),(973,14362820694),(976,931005871798895180185370263648),(978,1116992773749678110),(979,15100797081),(980,1117024661197946937),(984,9150666047623862616096),(985,53330340937759),(986,120410818691186),(991,981902930495455347),(992,30790016974870),(1009,136355281272947),(1014,7505070978810781734718419558088734),(1018,66528238829624),(1022,8486322015906839584791),(1026,8634085085595334041626),(1027,116009685147786),(1035,1080966171660525626),(1039,6774587281134563412350251209130054),(1042,968391028410359922),(1051,1053921485226065969),(1055,66195551420748845068066905),(1057,14698496147),(1058,1288047087694594065),(1060,819735405792378934),(1062,837749804301860922),(1063,6641625099887354978334),(1068,1008886590141939808),(1070,6715263409007521685530),(1072,856725236208822016331158601759),(1074,1121530463741853896),(1076,1558304301049856026),(1078,1441184320109936669),(1079,1044962122311000233),(1083,15772000413),(1084,62870636635070971071570060),(1089,8043618185727237677083),(1091,16643981342),(1102,1085496718316134569),(1105,9150593984536695742522),(1109,837768498281513018),(1123,8043744286519219970071),(1124,1080983763846643793),(1125,136905372786802),(1126,8634112156672665083962),(1127,702645112874147868),(1130,1121528813870227632),(1134,8634112154473641828406),(1138,544988887064903712),(1141,1008905284121591904),(1152,420),(1153,10604478497),(1156,1116991675178483832),(1166,104576326557677776622018591),(1167,616564261504849560192244039702),(1168,16711852201),(1169,1504264404458881094),(1170,4169432579003828666385),(1171,196819561537571),(1175,9150621011627119288416),(1176,58830046847058),(1177,10551947470165694996502),(1178,9187564043226314358957),(1181,118210990121095),(1186,1040451375120064627),(1187,15772237997),(1188,53332220182560),(1189,2176968032515577339926),(1191,6715317436811363737627),(1192,66527433523256),(1194,8892375605098747134086),(1195,3547423),(1197,7505387888133931411227947395670043),(1198,1080949679992578107),(1200,123155906789409),(1201,1085497268072161425),(1203,1657386792259026961),(1205,136904365719666),(1206,124523824041332732282142752),(1208,1396182408629731366),(1209,8338874179505261527154),(1210,32989308665882),(1211,1085496717980680366),(1213,132506923630800),(1214,120410952876146),(1215,159),(1216,3514721),(1220,707150362641645626),(1221,931005871798895159290219675704),(1222,517946946456313882),(1229,837756402579759239),(1232,16712007737),(1233,9150593984536427307062),(1235,409860003831472150),(1236,1117015865104793657),(1239,50583642456090),(1240,1585320401255899168),(1245,16712007794),(1246,136905372737720),(1248,17044175241230),(1249,4026990624),(1250,13355960682153648021546),(1251,108203325485551235583762470),(1254,1085494517078286505),(1255,8855446063957603205152),(1257,1035930179346415677),(1258,517946396499173398),(1259,132506923376816),(1261,8633787858466026315806),(1262,1288046537603203079),(1263,819739251263848464),(1268,8486340030308973068315),(1275,3449203),(1276,3039543),(1281,111829918476942290041921591),(1282,1117021357562339383),(1284,711652309847171095),(1285,11437499272096421175334),(1286,129207784136843),(1289,8892393616199057277072),(1291,132506923581610),(1293,16376537323),(1295,128107534688406),(1297,1540213),(1299,1933493),(1300,11585073225236054728730),(1305,16711852220),(1306,131953073455153),(1307,3449191),(1308,118211594117267),(1310,851282596235452572),(1312,15100747921),(1315,120410818969754),(1316,16710967353),(1317,1040455773166362759),(1322,1121528813870399654),(1323,123705595469969),(1328,129207314784410),(1330,16712106153),(1332,2028466291749516060052333485178886),(1333,66524144861216),(1336,247615514018863101733507317766),(1337,127007620407462),(1339,128657559011532),(1343,7505387856700126030729720984199195),(1345,1121528813870252208),(1346,129207784546474),(1351,1080950778497736734),(1352,10551803340134145040406),(1354,8855274911783164182555),(1355,26296202859679909463449626),(1356,1116992773615460380),(1357,126458267320520),(1359,11437373169657520209951),(1360,1657386792527921249),(1362,13577348635934797389872),(1364,67707520536664406315245599),(1365,127008023060630),(1367,100957333674372041076719688),(1377,810742502202261534),(1382,15906644173),(1385,16711852216),(1389,129207784300717),(1391,120410281820299),(1392,1414162721943052317),(1396,8264979100320718872634),(1398,12322934004627232448586),(1399,15101173963),(1400,132506923630768),(1402,14698496027),(1403,1504261105521393734),(1405,134156526633164),(1413,1117015863494377505),(1420,8892141388778314014750),(1422,14697521179),(1423,1053962170175938590),(1425,16175161525),(1426,1121528814205984944),(1430,14430027799),(1432,1666466560019808338),(1433,134156593750204),(1434,2039989),(1435,16712040629),(1436,16175161532),(1443,16376045725),(1444,1121523315976298665),(1447,247604330274300416515931127814),(1449,11437499272096421175318),(1453,127008022667399),(1454,544988887400448032),(1455,1008926170479853643),(1458,11437373169657520111647),(1461,1666456664415027250),(1466,1085494518957662409),(1468,103915124400186),(1471,16174653597),(1474,1035914785915191329),(1475,1504258906229702670),(1476,1058470171944280203),(1479,252569993078367505851036745734),(1481,16711590041),(1484,127008760971369),(1486,15100780697),(1489,1843233),(1496,136905372786872),(1497,779210707002671249),(1498,1085496718316142761),(1503,183),(1504,792729752825061391),(1509,9150404814659709632569),(1511,9150548933144977547322),(1512,1080962878159519856),(1513,111829881506892948957519927),(1515,9187500967539676381337),(1521,9150422813660022513722),(1530,12322934004627232448526),(1533,779209057533894801),(1535,86871888371745),(1538,1288047087694561297),(1540,202325776801809),(1541,187),(1547,7859263322892843270280),(1549,10551803340134145040398),(1554,136905372786901),(1555,1121528813870252205),(1560,66526359519264),(1563,12765664862997775466522),(1564,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c27e89f902f5 0x12041748848816f 0x22aa043c0870976 0x6045918293176a) (w 0x2c5df80071112 0x444e890882a3 0x1c3a0c0c89f0302 0x15d425b88911346)) (q (w 0x126c219858715b6 0xa4444e861915e2 0x4840c083610002 0x189c24f835709ee) (w 0xeb450d8b230cce 0x54430285d912c6 0x2e0038bbf0016 0xbec05b80a107a1))) (q (q (w 0x192403182cd0c26 0x9f414184e11542 0x13443c086e10f16 0x239453589c309aa) (w 0x20c33785d316ba 0x22d442588a90692 0x17ec44488a7087a 0x1c26f8565177e)) (q (w 0x18e00588b10b62 0x270a05bc78105a1 0x1e2c07c849506b2 0x174c13e82830d2a) (w 0x246c15485070cde 0x546483886b113e 0x1d5c2a3844b0c29 0x11743a2801702ce)))) (q (q (q (w 0x48454a84f705d2 0x22c43185b102fe 0xba45ad8744802f 0x2a5c4ae87fb0f36) (w 0x1ea400b83610632 0x1c045862d1136 0x5e2b285b102a2 0x1c2c03088470d69)) (q (w 0x1d403b83bd0b2a 0xd641f1840905e6 0x192c32489c30b66 0xa0c2708aa10aae) (w 0x1bc43c0871f04fa 0x239426a84d1020a 0x19dc36680830326 0x2efc0a88017087a))) (q (q (w 0x1c2d884df0aca 0xb7200bc0630016 0x6061ad83590506 0x26a415484b30a0e) (w 0x1bc43708bbf1122 0x23a447a80830cde 0x18c00b88f110ae 0x1a005c5650016)) (q (w 0x252200bc00b05de 0x41bd80851146 0x229c00b88b1087a 0x13ea031c00b000e) (w 0x9f4141807500ee 0x2da042c5070f2e 0x246a049c6f10126 0x241c435889f010a))))) (q (q (q (q (w 0x2c43cd80ab058a 0x15340038017177e 0x21205bc0630016 0x23c45df88910056) (w 0x2dc42b88e9002e 0x1f8a005c00b00c6 0x10cc29c40178bb2 0xcc4057811a8057)) (q (w 0xdcc04d899b0bfe 0x13dc0b48a3d03a2 0x14dc24f84a308aa 0x5c50d8b230cce) (w 0x1c005853b0bb2 0x22d2031cbbf02fe 0x201c539409b82a2 0x13dc257853507fa))) (q (q (w 0x2be29b875b09f2 0x5fc10786b30f89 0x13c451c40b78242 0x2bc05b81df02b6) (w 0x22240bf853b021e 0x18c003800b1162 0x9b44e140b7977e 0x202444d835d0a82)) (q (w 0x46e52087b8821f 0xc641ae80650d66 0x1920a8c10f06c2 0x5440dd81cb0632) (w 0x2be057853b0242 0x5462ca80751835 0x1c00580af016d 0x16c45df80630136)))) (q (q (q (w 0xaf461840af8aca 0xaac09f40b79482 0x1a8c05b87c4834f 0x22c444485fb01c6) (w 0x7460dd810e816f 0x78607183151295 0x2bc3cd80b703a2 0x2efc03185650136)) (q (w 0x99a031c00b0b62 0x26e3da847b016a 0xeb429b83e10af5 0x2c404d854d0256) (w 0x1c0318bbf0a9a 0x1dc088400b8016 0x38c4ea4063825e 0x57c5df807d1352))) (q (q (w 0x5fc0d7800f0682 0x305a057c00b0137 0x4ac00440b5806e 0x146a004c54d0426) (w 0x1741d783810422 0x24055826708ba 0xba4193885905de 0x13140af819b000e)) (q (w 0x3c0d7817f12c2 0x2e8c057854d0016 0x10f45ae40098016 0x2e45a88a71162) (w 0x76c41080631011 0x117428b81cf0f2e 0x1a4c25e84b7019a 0x18e48089f70326)))))) (q (q (q (q (q (w 0x53427b8adf0351 0x2b82088c751015f 0x22d444f88210552 0x18140d48a7683a3) (w 0x306a0d4c54b16ea 0x12b42fd8a99084a 0x1e6c47284c91862 0x181453b845d0352)) (q (w 0x1bc400380a703a2 0x64c39886930106 0x245df866f0d2a 0x83e21f802883fb) (w 0x84600481a9000d 0x7b422c81c90165 0xc340858bcb04f2 0x19941ab89c30a16))) (q (q (w 0xe9c250849f03f6 0x18145bf8a770ca2 0x5fc5df81fd0422 0x442059c009000e) (w 0x12ec25e8481077e 0x334071879b1496 0x246c00081d1010a 0x241c43588b5113e)) (q (w 0x44633786950a96 0x7b6274835f0b01 0x10140bc840309f1 0x202c1f181c91312) (w 0x1f141ab8a4b03da 0x12cc45184970002 0x145419c80f314d6 0x22c444489cf0016)))) (q (q (q (w 0x137c454884b114e 0x20c3a386f10a96 0xd6410c82dc81e7 0x29ac2598a0b06b6) (w 0x23fc44d87a90c5a 0x1a3c04186f110c6 0x155c1eb41799202 0x17a40088aa10592)) (q (w 0xeb43f182090b9a 0x117423a827703b6 0x77c27c84f300b6 0x10bc17983e900da) (w 0x18c1d783bf1246 0x1c7c3c0856502fe 0x10f448089f70326 0x20c3a38787092e))) (q (q (w 0xbca02dc67704f2 0x2a82031c41102aa 0xf8a0aac5570ab2 0x125c26f805b02c6) (w 0x55433b87470f0e 0x403180830f02 0x10f4264896d0f36 0x1c28a87870cee)) (q (w 0x20c3c087470a96 0x240bc81930e3e 0x604259405b8aca 0x26a453582a90303) (w 0x16c42b88e91122 0x1a3c08880f302f2 0x2efc04189010de2 0x2400385650166))))) (q (q (q (q (w 0x1d41c5405b8136 0xf8c23c8c1b1522 0x3ce11c833e8167 0x49c1ae82f10b65) (w 0x1802088c0830de2 0x5e623f834d0c6e 0x241c435850704f2 0x18bc169856283f7)) (q (w 0x172409085610002 0x9e40fd879b0aa6 0x1c0c985070d26 0x2c2c435890700b6) (w 0x2efc44f88b502fe 0x38c4be879a83f7 0x214104c0cd03fb 0x16c00381fb1236))) (q (q (w 0x5fc585886b120e 0x7ee5df889f116a 0x4661c089cd0231 0x17ac0f181e50721) (w 0x29da0f1c47f064e 0x83c13c87c505a6 0x846444847f14d6 0x8443cd88a30841)) (q (w 0x242b2884b0bf6 0x16c0038bbf03f6 0x14c4a542118bda 0xf1408c4053862a) (w 0x92a08cc0b103c6 0x37c0c7405380a6 0x18bc16983ac831f 0xc5418e811d0522)))) (q (q (q (w 0x1e6c264827f1862 0x245df821100a6 0xe04003805b03f6 0x1e6a08ecbbf02fe) (w 0x44407188130232 0x229c44889a91296 0x24003817f023a 0x139208ccbbf00b6)) (q (w 0x20fc5f1811d83c6 0x22c421e877f0692 0x16c004800702fe 0x78e08c8bbf03f6) (w 0x14c3cd81e103d1 0x7ec02d800703c6 0x182a029c119177e 0x7ac05882650a86))) (q (q (w 0x3643cd876d06b2 0x270c13e828301be 0x141c04281e10ba6 0x23a444889a911e2) (w 0x14c47788a710ae 0x16c00480070232 0x23aa029cbbf03f6 0x17d41c085d7023e)) (q (w 0x10744b0862316fe 0x38c3e0829b035e 0x1f4007815f02fe 0x1e642c984988233) (w 0x277403a8305099e 0x1e741ad83371382 0xa9c0c986930106 0x81a08fc7c1053a))))))) (q (q (q (q (q (q (w 0x1a1439486c10006 0x2fc13e82830b02 0x23c408f81930e62 0x1a3c14e8b650232) (w 0x23a44d489010f82 0x6bc03e80e310ae 0x14c007815f0682 0x137c2b2817f177e)) (q (w 0xe0fd805b000e 0x10e3cb8043039d 0x10c06f80d90609 0x1cc23486ea80a7) (w 0x16e0c9871f0f8a 0xc004827f0695 0x17ec0938a98817f 0xd5c22a89c310ba))) (q (q (w 0x1e6c24f86650a6e 0x18140d48a770ca2 0xc5df8009000e 0x290408887268233) (w 0x17ec0858a991836 0xc0c989c30d26 0x212c0d3411f977e 0x27543e08797039e)) (q (w 0x42c24781a782c6 0x4640dd8b9d0353 0x2efc001800709be 0x14dc56683668233) (w 0x2dc1e3879b0f8a 0x1a540e880830f02 0x17342248bbf0cde 0x46408f83570cce)))) (q (q (q (w 0x2de00380030012 0x2140f0c1570f71 0x43c1e38803102a 0x199c2e680b706ba) (w 0x1e0408f83570892 0xc5df81190106 0x6ec0e581a8816f 0x1c26f853b016e)) (q (w 0x306a05bcbbf0006 0x2fa087c80906d2 0x1f1205fc007016e 0x22c40a08119824a) (w 0x47e0018bbf0bf6 0x20740a081e11295 0x1bc408781111532 0x43e0c986930106))) (q (q (w 0x21ac2a083830a0d 0x1ea418a8a41120e 0x8244a541258216 0x47c08781bb024a) (w 0x2dc5df80030eba 0x1e00480bf000e 0x2de165809f07a5 0xe0018ba3000d)) (q (w 0x1e4528861114d 0x222205fc80511b1 0x220c199410f977e 0x43c5df888f1122) (w 0x64c2e9873d0eda 0x17b4001855106ee 0x4961ae81a2823f 0xd5c27b81210ef5))))) (q (q (q (q (w 0x5c50d8667093e 0x25dc50b8237012e 0x47c00185510bb2 0xc7c19d83d2802f) (w 0xd5c2e687b3051a 0xa8c31386650cc2 0x117430a860f055a 0x211c44c88dd14ee)) (q (w 0x225c4488893113e 0x24044fb810f177e 0xc08f8605002e 0x2260448682802f) (w 0x18204bc017116a 0x8dc04b8a1b0c4e 0xc2a88a1706ee 0x20540d54061802e))) (q (q (w 0x1ab408881d91022 0x149c00380a703a2 0x1cf404186f105da 0x1e33786950326) (w 0x16d43e0824d0dd9 0xb3c53584b3138a 0x22bc2fd88ad119a 0x2294454884b116a)) (q (w 0x28dc04186f105da 0xc2e9876d1202 0xcca003c00702c6 0x25e0c9873d026e) (w 0x1cc0d684090165 0x1a641c785150c52 0x214c46d88e711be 0x1d1c37882ed012e)))) (q (q (q (w 0x1a3c0c986930106 0x25e154890113ee 0x23a447a8845071d 0xaa404b80ed10ae) (w 0x1a4c04186f1000e 0x1db4480868f0326 0x69204bc0030ba6 0x7ac346841509d2)) (q (w 0xb3430840a786be 0x134405383630c56 0x145461885b504a6 0x22b44668a6b0966) (w 0x212c45a88a70bf6 0x1d1c37882ed1152 0x24044fb8a370106 0x28142a289108167))) (q (q (w 0x19941ab89c30966 0x117430a86130c4e 0x27dc04186f114ee 0x181405982a91202) (w 0xc00b8061012e 0x4844ad40178bda 0x2ce5df889e80c3 0x224c159802f1135)) (q (w 0x2cc000837b112e 0x20c3c08747002e 0xc1c473402f8006 0xb640aa8684821f) (w 0x2f04356411f8cda 0x8410c811f031a 0xd641ad81ff03ae 0x12cc4b882791296)))))) (q (q (q (q (q (w 0x40878a6b062a 0x5c01782ed0552 0x1a4c04187810de2 0xbe480868f0326) (w 0x18ac12686a70b29 0x22443d086ad14d6 0x23d4013800106f6 0xbc46c80ed11d2)) (q (w 0x20c3ce86f1002e 0x240434781930d26 0x236c342402f8006 0x63208fc13705b2) (w 0x1a141c582d900ea 0xa0c06f89c306b2 0x141c04280f904fa 0x241c000837b113e))) (q (q (w 0x1a4c48d88b510d6 0x16c433786950326 0x134426a83a48347 0x2c33b81a58f02) (w 0x22c421e88a90106 0x22b400b81a30b62 0x4cc15041a98006 0xe3c1ad8201108a)) (q (w 0x4259894b1416 0x2efc44d87a90c5a 0x1bc443188ff121a 0x1a3c0c986930106) (w 0x2e3a0d6c0031202 0x9f414180df06b2 0x29ac04284b312e2 0x23dc42d88970552)))) (q (q (q (w 0x240434780830de2 0x145426883a483c3 0x55421e86770f0e 0x41bd81e103c7) (w 0x5c0d185b1035a 0x6a404187810e8e 0x61c30f41a98006 0x13e422e83e900ba)) (q (w 0x6b61db812109ee 0x7ee2e684eb0be5 0x18a41ab86690b02 0x29ac25986270c56) (w 0x41bd88910f42 0x23b42c488e910ae 0x1bc400b88f10346 0x6a4041879d0f02))) (q (q (w 0x43c45a41a38006 0x68c0038888821f 0x5c04b889a800f 0xe2c02140978346) (w 0xeec23c8483017a 0xa0c305856d0e12 0x16242a281d704fa 0x7844e3810509a2)) (q (w 0x55421e86770f0e 0x1454003802f012e 0x1e043a38bbf021e 0x1db44808a370106) (w 0x1e00180170ba6 0xbdc248846308f1 0x182c3c783b30e12 0x64c39e80bf16be))))) (q (q (q (q (w 0x23a442b88ef11b2 0x23c438b89c7004a 0x23bc45388f511da 0x28dc003853d01da) (w 0x68c2e9876d1202 0xf8a003c003002e 0x16d4268827d014e 0x14543848a6b0966)) (q (w 0x23340058889139e 0x22d445788b1115a 0x1d1c37888a91096 0x2e4808a370106) (w 0x1c2428680530e85 0x1e1c24b81110c16 0x246c3d8889f0a8a 0x1d1c4358911122e))) (q (q (w 0xd6c150402f8106 0x252c4e185b50c16 0x244c3d4889b0a8a 0x1db44808a37121a) (w 0x25e00180010ba6 0x9f414180250179 0x40c38b860b0e12 0x271c28a843d0f0e)) (q (w 0x1d1c44c889311ba 0x1624493876d0106 0x60a053c901146e 0x1e6c06680670a8a) (w 0xc5427382fb0e96 0x7842c480a70552 0x2efc005802f012e 0x24044fb8a370d1e)))) (q (q (q (w 0x5c0d185d30eda 0x2e00384df0006 0xaa453583150301 0x243447b885b112e) (w 0x240434780830de2 0x17e406185bc805f 0x1e0421284270002 0x6340ff806d0106)) (q (w 0x18438b89c7125e 0x229c47a88ed11e2 0x1c005853d11de 0x1a4c51b89f70eda) (w 0x68c0c989010ba6 0x1a12003c003002e 0x15840fa400b85b2 0x1c7c41086e90a6e))) (q (q (w 0x8dc1f48193024a 0x15442ec8a170b86 0x16e420583b4802f 0x1df43cc83df066a) (w 0x27dc1ac835b0d1a 0x13dc47340619202 0xa8c1e98121026e 0x1a7c308845d055a)) (q (w 0x24044fb886b120e 0x8e412b85b880cf 0x29e10c81bc812f 0x270c31a80610446) (w 0x2e7408540bd8a8a 0x1db405e8bbf03a2 0x245c33785d30d2a 0x241c00385ed002e)))))))) (q (q (q (q (q (q (q (w 0x22d4001891110d6 0x173417a85f6802f 0x2fe1ab83830cce 0x2fc28580f90165) (w 0x20c3c088b5120e 0x2ce2d8866f0d2a 0x21b43ed86e91041 0x1bc445a80b30282)) (q (w 0x12c13240b38106 0x73c0c683b50036 0xf7c1568337066a 0xd6c34681eb0f32) (w 0x27dc0c9869306b2 0x2bd4473404b9202 0xf4c53f834507d2 0xc6c156860d093a))) (q (q (w 0x29043cc87ff07be 0xa1416a87db0b02 0x894025850b00ce 0x20c378886b120e) (w 0x27dc51b81930e7a 0x12a033c5451202 0x19c4e186350506 0x1db405989170a8a)) (q (w 0x22d400b891b0ba6 0xc483886b1222 0x1bc40984017800e 0x2e743fb40678106) (w 0x8c05c40b39032 0x1dec13c81210c32 0x285c11b85d90a16 0x25dc0338b3906ae)))) (q (q (q (w 0x632033c0030aa2 0x33c12a826500de 0x1a14143807101a2 0x123c5a9407183d6) (w 0x19e03380168173 0x1e4c0908a470695 0x2fe5ce8073108a 0x64c3498a410f8a)) (q (w 0x123c37582868187 0xd7c1bd88890b6a 0x240451b85ed1016 0x18d4129884b1152) (w 0xb343e040cf82ba 0x22242da848f06c6 0x28dc067816306f6 0x22b442588a91202))) (q (q (w 0x57431a8253119a 0x30e00083570186 0x30c4e18bbf0bf5 0xc0338007002e) (w 0x192c010858c8187 0xedc15c856d040a 0x1ad43cd86c30a8a 0x1fe43f987e100ca)) (q (w 0x2ce0598901146e 0x2e7452080bf0f71 0x64c34980b3017f 0xc54190831f0006) (w 0xd641ae8357000e 0x163c05340b386b6 0x200c40a87dd00e2 0x6ea053c81b1032))))) (q (q (q (q (w 0x2e405380cf86f6 0x1a4c04186f10bda 0x18d4480868f0326 0x40c98693017e) (w 0xd741ac835b0166 0x19c00b800706ae 0x2a62033c0c30006 0x224c0f540a786f6)) (q (w 0x6c156826506f6 0x2b840ec824d0092 0x29c0928a911836 0x19bc34a81930d26) (w 0x1bc4259850b0002 0x270c18f831d0106 0x40678006814f 0x30c03384b3014e))) (q (q (w 0x19e00b80830de2 0x2a942fc8259081d 0x162418e831f0706 0x1a340fd8662814f) (w 0xa0c313862b0c52 0x29c31a898b04fa 0x20c3ce878106ae 0x22c42c4884b1152)) (q (w 0xc456801700ce 0xa141a940b38b62 0x2fe4e1850b02ba 0xe0c55285d1169d) (w 0x1e0418a831d063e 0x2fc42588a90106 0x30c511898a8187 0x23344e38697004a)))) (q (q (q (w 0x2fc1ab80b3115e 0x5c00388ad1162 0x28dc041879d00ce 0x1fda059c0031202) (w 0x1fec3f987e1014e 0x2e7440c40c38642 0x200c40a80a6819f 0x30c0678b9d0892)) (q (w 0x1ba43e940a78b62 0x243440c81410187 0x1fec2c78070819f 0xb04327886311fe) (w 0x1bc406786650c4e 0x64c34980830f3a 0xd6c1ac835d06ae 0x50408d40cf8c6a))) (q (q (w 0x33c068cb9d0892 0x20c3c0835d014e 0x1a4c0a88124814f 0x173426540cf8326) (w 0x33c37488ce820b 0x1fcc142827d0f6e 0xc7c190831d0ff6 0x2074142811a8217)) (q (w 0x6c1568014821f 0x2b840ec824d0092 0x1a4c0928a911836 0x46e33786950326) (w 0x42c08d8b9d021d 0x16c405389c30a16 0x1c0018067002e 0x8c41fa40a78166)))))) (q (q (q (q (q (w 0x7ac2e685cf0cd6 0x1f843fb8aa50f36 0x1fe43fd80650fe6 0x9601282488217) (w 0x271c098c6b50e2e 0x206c40188150a8a 0x240451b844913a6 0x42c5ce831f062a)) (q (w 0x1e04190831f0706 0xd641ae83570106 0x942b6410b86b6 0xa0c4e385450d6a) (w 0x206c40188150b12 0x1c2012c44913a6 0x1fec37487d70502 0x19aa038c86311fe))) (q (q (w 0xb043138537020a 0x1c40a080c30b12 0x1e0437880b9004a 0x64c34980830f3a) (w 0xd5c4808a370d1e 0x18d41ad835906ba 0xd7408580d10216 0x271c04b8130804b)) (q (w 0x1fcc3f087f70a8a 0x23da038c7f90ff6 0xe6c1e981ff138e 0x1b4156800104ee) (w 0x2b8408d81d9046e 0x43c09381251836 0x28dc0c9869302fe 0xc7433786951202)))) (q (q (q (w 0x142c13c89c3063e 0xc8418f8071173a 0x270c28584b3063a 0x1c05980a7004a) (w 0x20c3788067002e 0x174c3b68901146e 0xa8c1e940078006 0x5e0e78975013e)) (q (w 0x14944528bbf01e1 0x10f40d88786804b 0x94336844300cf 0x22b445a884b1152) (w 0x1a4c0418747114a 0xc00381930e3e 0x30c42968bce804b 0x1c645a8b9d02ba))) (q (q (w 0xd5c33383ff0cc9 0x19b4053c0bf013f 0x1e7401288a700e2 0x22d445680830f02) (w 0x9600385270006 0x25c2038cbbf1105 0xcdc06f811f0402 0x12cc4a5825306b2)) (q (w 0x4dc4298a6b062a 0x240434780830de2 0x4dc47388df00e2 0x2ce0e6814880e3) (w 0x9600180710049 0x30c42a780b11145 0x2efc44485fb0d06 0x1bc445a80070a4a))))) (q (q (q (q (w 0xd2a038c0030106 0x1c445384f708f6 0x15dc4514071800e 0x22d445485250886) (w 0x2e405388a68173 0x1e043ce80711162 0xc45a88ad0106 0x38c02f4071800e)) (q (w 0x137c000837b113e 0x15dc3cd891110d6 0x61c29040a78242 0x12cc4a583370aee) (w 0x4840bf8897062a 0x153a05cc0830de2 0x2c612580b10d06 0x2c43cd84c904b9))) (q (q (w 0x1bc40908bbf0172 0x2e60c987310106 0x224405fc0e31295 0x41bd834b1352) (w 0x13dc23f847b0f36 0x48400380030172 0x940908071014e 0x1ea205cc003000e)) (q (w 0x1fd4000837b04e2 0x12b41e683e3093a 0x103407184f708ba 0x239429882e50caa) (w 0x137c2bb879b0992 0x20c3ce8747024e 0x1c405381930e62 0xc00380250242)))) (q (q (q (w 0x259c3dc40c38172 0x1f742c48a41021e 0x5fc409881d13d2 0x3460418781024e) (w 0x2ea078c1ad11d9 0x3c429d80b30396 0x11ec38f800301a2 0x1c23f879b01aa)) (q (w 0x1cc409084f708ba 0x1c405380c30326 0xc00380250242 0x255425e40258172) (w 0x1a441d6893b143e 0x1e6c1ab87e9082e 0x154c25980d304f2 0x41bd888914d6))) (q (q (w 0x64c34980830de2 0xada038c1cf019a 0x262c141827d05ae 0x17ec53589c30ce2) (w 0x1c44588bbf1112 0x9400380830f3a 0x22b445a884b1152 0x111c49240718006)) (q (w 0x1a343cc8498814f 0xccc2ec82c28173 0x1cf428e80010ac2 0x5c43ff88250326) (w 0x17b4071879b11ce 0x444410862511ea 0x2ee5df81cf113e 0x1d4141827d09f5))))))) (q (q (q (q (q (q (w 0xe2c19e40c38a0e 0x73c337814100de 0x2ec061891a81a3 0x73c28e876d01be) (w 0x239c5df889f0ba6 0x94003890710d6 0x29043e940bb80e2 0xb0a06ac8ed0fee)) (q (w 0x286c1c087270c72 0x3c60bf85d90d06 0x4161d68a1f0da5 0x9e41ab8691097a) (w 0x20c3788a6b0966 0xd2c082410b8a4a 0x9e41ab8691097a 0x20c3788a6b0966))) (q (q (w 0x223c4348898820b 0x25cc22e8105021f 0x17bc078854f0c2e 0x33439e80830de2) (w 0x73c0c98693031a 0x101c28a85a681e3 0xedc03a88911346 0x1ff444988471482)) (q (w 0x231c01e855310ba 0x1d1c0bf80f10f36 0x63400d87310106 0x2efc0e781930d26) (w 0x41a078c003000e 0x10444d406f80de 0x10643188ff11c6 0x216c44b81ab11bd)))) (q (q (q (w 0x1d1c02081e302aa 0x4160e780830f02 0x226c47881570fad 0x47e1b68890820f) (w 0x2114083809f01a9 0x64c349879d0f02 0x1bc425981cf01a6 0x20c378811f0106)) (q (w 0x27e0c98693031a 0x1043c7843d01fd 0x117408781930e7a 0x33439e85ef12e6) (w 0x16c42a781cf0326 0x1e6c2a981e88083 0x27c29281050082 0xc5df81930d26))) (q (q (w 0x1c405d80f1000e 0x34406a4041804a 0x23dc42d889701a6 0x64c349818d039e) (w 0xddc047897a80e3 0x1c0fe8888811f 0x7f444f409f819a 0x124c2cb40bb819a)) (q (w 0x5fc25880750a2a 0x2394298840d0a62 0x1f0c52088911346 0x36c449884700de) (w 0x2c43cd803d0aa6 0x63400d87310e8e 0x2ec0bf81930d26 0x73c04186f1013e))))) (q (q (q (q (w 0x1c0208bbf004a 0x1bc4ef40b18006 0x224c44d884704c6 0xf42a987fd01b6) (w 0x2ec058897d0f36 0x1c020817f013e 0x6c06680830de2 0x73c0c98693031a)) (q (w 0x1e0128003177e 0x1f043cb80a3027d 0xf631c8a1a804b 0x20c33b81a516b9) (w 0x20407082728083 0x1a4c09e83b702b2 0x64c39e87310e3e 0x5fc58580030d02))) (q (q (w 0x57c0d788e910ae 0x5fc2918007001e 0x295c5c2406f800e 0x27e0d0843b1032) (w 0x1be0038ba300dd 0x23bc03683ef0c3d 0x240451b808f012a 0x286c28f408f876e)) (q (w 0x10cc2eb84db0c72 0x23ac14a803f011e 0x57c0cd8b7f0bea 0x13142918903001e) (w 0x1334534408f883a 0x61403b80750b1a 0x3c0af84ef0c3e 0x6bc0bf808e812b)))) (q (q (q (w 0xfac11882ae811f 0x1e744d784ed08be 0x1d540c9873d0106 0x3ba051c7010f2a) (w 0x28c17980950462 0x1cf4398871f0eaa 0x3c0af83b70326 0xfbc17980948147)) (q (w 0x3c0af83b702ca 0x2540518548812b 0x23c47885890e2e 0x148c007815f076e) (w 0x6bc474885702fe 0x28dc0c9873d0e3e 0xc340806f1202 0x6bc076817f1616))) (q (q (w 0x133411a406f800e 0x1ba047c00f02be 0x57a037c0071746 0x1a0404ac00f035a) (w 0x26c00340a382fe 0x13dc0b78b388137 0x1b422e808d14ee 0x3c0af8191096a)) (q (w 0x66c19187310d26 0x13e40b58114811b 0x10cc1f483251552 0x38c5c3861f00fa) (w 0xa5404680cd030a 0x26c2fa88eb007e 0x64c38f819b16fe 0x28c20e8961098a)))))) (q (q (q (q (q (w 0x1a040d783b700de 0x3c0af817f0006 0x10dc0cb403f800e 0x12d403a84610c12) (w 0x3c0af819113ba 0x1a4c041879d0f02 0x1f604781930e62 0x210c27980b50a09)) (q (w 0x61430f83e903ce 0x14f4174807d019a 0x10744b084c50336 0x16240d788e910ae) (w 0xedc4808a370e2e 0x3c0af817f0d02 0x1d542d8854880fb 0x10dc035823114ee))) (q (q (w 0xfa42828429006e 0x117427b84f3029a 0x6442c684b500da 0x1cc438f86930336) (w 0x1c5c20e84c50326 0x57c1db8901146e 0x5fc4b08327001e 0xc141f98548806f)) (q (w 0x130c11884eb0eaa 0x2e1c30f84370286 0xdc0c280e101b6 0x23c438b854300fa) (w 0x1e740af83b7007e 0x64c398871f0106 0x1a040078901146e 0x23a442b817f1616)))) (q (q (q (w 0x1c0d780030146 0x5fc04f403780de 0xfe0018007006e 0x117429c878309e5) (w 0xac5c3406b896a 0x66c1db806b030a 0x1cc438f800f02be 0x1c01b803f0326)) (q (w 0x10ac285400780de 0x166c015caf104f2 0x30941d64037800e 0x18841458000807f) (w 0x23542f18227166e 0x1c52a8765007e 0x2ec4173829680d7 0x166c2bd89351506))) (q (q (w 0xdc2a5806b00df 0x3d4018406b800e 0x2a0c32086df0522 0x175a018c59b184e) (w 0x1ac018c031184a 0x232c00380370a96 0x18f41d64037800e 0xc3420f866480d7)) (q (w 0x167203ec0070cb6 0x177c2ba85c50dfa 0x18fc31e83ad0f7e 0x1c2d185a100fa) (w 0x9f426084e080fb 0x14cc2898aa10bf2 0x5cc0c3866d1292 0x1c6c1bd859110ba))))) (q (q (q (q (w 0x20c3c08747006e 0x161c03e879b0002 0xd0c4e1407d8b62 0x19744a283ad061a) (w 0x1c03e86570c7a 0x252c4258066811b 0x1c9c0c3866d034e 0x9842c8885d1292)) (q (w 0x28d4303837b02e6 0x1d1c349871f13ee 0x20c0c989010c6a 0x1974186808d0f36) (w 0xdc38d85b100fa 0x70c3c0407d800e 0x238a046c22f0f86 0x1f2a047c66d0b56))) (q (q (w 0x17e41428837089a 0xebc04dc0830f02 0x82a04fc5870f7e 0x252404d805b0956) (w 0x196c31e809e8147 0x13ec046409f800e 0x85c03a807706f6 0x1f3c3de83ef026e)) (q (w 0x9f441b87c50f96 0x19e40538a350506 0x28c3cd809f061a 0x23604780070b0e) (w 0x1c7c41b8af70f95 0xebc0c986350282 0x120a04fc30d0f7e 0x1ef44d8893300f6)))) (q (q (q (w 0x1304263805b0f96 0x155c3a386930e3e 0x20c0c989490282 0x18f404f879b0146) (w 0x23432e8657061a 0x5fc03e8161011e 0x16e00380370e36 0x19b443188ff0075)) (q (w 0x1cba01dc43d1192 0xee01b803b177e 0x21428e801b0185 0x23c45df807b9122) (w 0x229c42b88e911b2 0x23c201dc0370076 0x215c47488d900f6 0x21dc11d407d914e))) (q (q (w 0x1d24224838317a2 0x1fec4c685071726 0x218c47f889b0912 0x236003866d1162) (w 0x33406980510fd1 0x2ba40d8818b16f2 0x64c36686930e3e 0x212c4528889139e)) (q (w 0x1432047c17f1152 0x61c04fc7430812 0x1b340428053092e 0x4dc42988db1292) (w 0x28e05288830266 0x226451382410b39 0x76c3c782770186 0x12f42e6845d0af2))))))))) (q (q (q (q (q (q (q (w 0x33413c85f30976 0x1cf44fb806d00ee 0x14744d381030f02 0x161c04181931202) (w 0x18740aa406d8b46 0x17f2036c06d014b 0x20441ab80cd00a2 0x223c088898d010a)) (q (w 0x28c052806d10a6 0x2efc0bf85a3011e 0x270c1a1854a80db 0x23e5df808f1692) (w 0x3a425d80990e21 0x30c26984a7019a 0x1d403b845d03b6 0x27dc066818d0976))) (q (q (w 0x24044a481cf0d26 0x23c05180a50326 0xc3431e83ad080a 0x2514036865d0cae) (w 0x16c01d8bbf011a 0x236202dc037000e 0x229c42b88e900f6 0x1b402d838080db)) (q (w 0xdc5df817f011a 0x2224033855280b7 0x1b642588a51162 0x56448e85110a39) (w 0x1cc4349888f108e 0x19b203dc1930e7a 0x1b403d85530146 0x1c7c34980830e8e)))) (q (q (q (w 0x252426384c10326 0x24044fb860700fa 0xec5df805b0f36 0xa0c1c94037806e) (w 0x1dc0c7403b8622 0x1b6071808480b7 0x1ee003803705c5 0x9443bb86c90479)) (q (w 0x26c401385b702ee 0x1d1c34983b50eda 0x20c0c983ef0ba6 0xdda03ec8cd115e) (w 0xf2c0a7408d8aa2 0x34c25d84dd0756 0x125c0e7879b019a 0x19c4d887870aa6))) (q (q (w 0x22944588889139e 0x1d1c32388a91096 0x64c38f86930106 0xd6c353818880cf) (w 0x175428386ad06b2 0x218c47f889b008a 0x240434780830de2 0xf2c5384045800e)) (q (w 0x53c21481db0132 0x12ec1d7845d091a 0x10f405283ab097a 0x1c7c17e84ff008a) (w 0x24044fb81930e7a 0x3340038137011a 0x1164d3851d0036 0x16c06180a30319))))) (q (q (q (q (w 0x236c464888f11c6 0x23e0c9869310a6 0x130406d81db05f1 0x181c2338c370182) (w 0x4dc022801b0f36 0x19c04789a70a3a 0x240439e89f7011a 0x1ec003817f0326)) (q (w 0x11600382e3177e 0x1f62f6807d1149 0x8fc2aa8351068d 0xd6c3cc86cf07be) (w 0x14c1c5826506b2 0xaa43568a2901b2 0xcbc01383e505fa 0x90c066801b0f36))) (q (q (w 0x191c09b89a70a3a 0x27dc0c9873d0d26 0x1db433786951202 0x9e03e80070ba6) (w 0xbaa029c45d0159 0x189c029879b08d6 0x182c04b86990c2a 0x238428382a90a8a)) (q (w 0x237c42988db111e 0x27dc347807d004e 0x1c2e9876d1202 0x16fc05280c2804f) (w 0xcbc1f28a2906b6 0x19bc34a81930e7a 0x269c00d80cd026e 0x4dc121879b0a3a)))) (q (q (q (w 0x23c0c9873d0d26 0x174c3b6802700ce 0x1145df807b000e 0x23aa013c00705c6) (w 0x72436d8117025a 0x204c06187cd11e2 0x44406680df00e6 0x22443c889a70a3a)) (q (w 0x229c42b88e911b2 0x1c0bf8bbf004e 0x152c018806e804f 0x2b7a018c59b0056) (w 0x135c0274045829a 0x1c7c3998796809f 0x23fc02740538326 0x63402980e102ce))) (q (q (w 0x64c34984090f2e 0x58c21a856a80cf 0x5fc47f839b009e 0x64c39883b70eea) (w 0x554284856a809f 0x1e043a3804f087a 0x1d418283b70106 0xedc3ba806700ee)) (q (w 0x44a027c1930e62 0x61c0b3839509ae 0x19e03a8077025e 0x126a012c025039d) (w 0xec41958b250bca 0x166c0f98bb105ce 0x9bc46a803e80df 0xac2a58a5516ea)))))) (q (q (q (q (q (w 0x1c0bf859b0702 0x1862015c0070062 0xf0a018c5d90b4a 0xeb201fc65d097e) (w 0xd5c51985d70366 0xb4c01f830d1386 0x1f14000803f8522 0x4ac5094073841e)) (q (w 0x25c1c640778bb2 0x1f5403dc545017a 0x1ef4283827900ee 0x83c3e187d30f9e) (w 0x27dc51b85510bda 0x4323803f1202 0x10d4284403f80e6 0x1d42d7830508c2))) (q (q (w 0x16c263877500ba 0xedc07185c90aa6 0x212c456888903ee 0x20c3a3817f1152) (w 0x1ce0c987310d26 0xedc05e8a490ad9 0x225c449889911ba 0x240451b82a50c8e)) (q (w 0x3ac2aa83de80ef 0x4bc10d830f0f32 0x154c0a58a9f0086 0x64c34982a901c6) (w 0x1f648089f70d1e 0x54c148803100ee 0x28dc2f68647054a 0x1e6c03980011202)))) (q (q (q (w 0xac2e9876d007e 0xae0038027177e 0x20c3c0867d0a15 0x7fc22e891e807f) (w 0x2aac2c184b7019a 0x75203bc5a1077e 0x178432d8a6516f2 0xeb4297863d1466)) (q (w 0x9d401c859c811b 0x56c0b78169109a 0x289c2e38843128e 0xfdc530861b048e) (w 0x152c03b808d0bbe 0x4ac04640398a86 0x12041fc884c811b 0x5ea047c4f709f2))) (q (q (w 0x1a14361829f061e 0x1d406c838b0972 0x23c090818d039e 0x292c3b2808d0a52) (w 0xfc13c827d0072 0x1a3c000803b00b6 0x24043e286f10d26 0x205c01480830326)) (q (w 0x22a442588891162 0x9c0158bbf0c8e 0xa6003856502fe 0x178432d816d03a9) (w 0x28cc3ad8475094a 0xe61d6852f0c7a 0x157201fc12b0eca 0x32403ac1e5041a))))) (q (q (q (q (w 0x202404382e910ee 0x2cd42a585b10236 0xdc44a78016810f 0x14a42f4866706ae) (w 0x2d243b288990936 0x459a8087007e 0x211c44d80930506 0x20c2b286471126)) (q (w 0x11741d14017800e 0x150c30886150c4e 0x20740228744810f 0x59c0c640458116) (w 0x64c349805b0186 0x1423781da811f 0x1cfc3a1808f0e46 0x19dc3c384970a1a))) (q (q (w 0x14a42028045014a 0x129c26f8a4b0eca 0x21c08880830e8e 0x448089f70552) (w 0x5c1548087007e 0x2efc014890113ee 0x1600380270056 0x19c307854300c5)) (q (w 0x248c25584a9039e 0x189c31e81e707d2 0x1d245c9849b043e 0x11b426080530f0e) (w 0x211c159889b0e5e 0x1e043a388931112 0x27dc0c9871f0106 0x202a00bc79b1202)))) (q (q (q (w 0x1f141c488ab17f6 0x1bac3c387491726 0x22a442588b1089e 0x1c09080830e8e) (w 0x75c03e40298f36 0x154c01480458296 0x1a3c00b80e30b92 0x1e6c0c989010d26)) (q (w 0x9c0038647000a 0x422002c02b177e 0xbcc3948aa10ace 0xd6c1f1858109c2) (w 0x270c31a886d06b2 0x29941e5830d0c4e 0x4ac24d83ad0b52 0x154426f85b115b6))) (q (q (w 0x64c38f87810de2 0x225c253890113ee 0x2cd41d588471126 0x20c3a3889b0f0e) (w 0x219422e8b30802f 0xb402140299536 0xa41e5848309ba 0x226446e87090c16)) (q (w 0x1e1c0008497002e 0x222442382b31136 0x20c3a386471126 0x5e253890113ee) (w 0x1fa40f680d30049 0xc3419689c30c6a 0x4ac1e588ab0b52 0x22a426f808d15b6))))))) (q (q (q (q (q (q (w 0x22c43c38b351096 0x9600380830e8e 0xf8c26e81230601 0x1c2401483cb0906) (w 0x125c01288af119a 0x22c402d87870002 0x191c454884b139e 0x1a4c041874709be)) (q (w 0x129c48089f70326 0x15442e9876d002e 0x9c5df802b000a 0xf045964025800e) (w 0x22c28387450202 0x1a54480868f11fe 0x10241f140298cde 0x19dc3c380c3092e))) (q (q (w 0x1d1c26f8029014a 0x1a4c02d81110106 0x15ba014c3cb0326 0x77442d8a0b1492) (w 0x240451b868f03ae 0x4ac0148038805b 0xa62d880071712 0x30c0478497013d)) (q (w 0x1d1c05286770f0e 0x1a4c02d81110106 0x1ec1bf40438326 0x243447f891300a7) (w 0x191c00080290086 0x24044fb8a3709be 0x1c2a885d30eda 0x2bec18186608053)))) (q (q (q (w 0x184430a862708ba 0x9401680288087 0x174c3b6802b002e 0x1c0028bbf004e) (w 0x225c423804e802f 0x5c3cd8073008a 0x191c00289010d1e 0x2efc01384df000e)) (q (w 0x1c17180058056 0x25ac24282be802f 0x17c055854f0c66 0x225c423824b0f36) (w 0x75c062402589be 0x2d4c09782ff0436 0x93c00a40298552 0x1ab406c81d90092))) (q (q (w 0x8b200ac01b131a 0x204452401b89aa 0x207a022c737115a 0x10f43c383b702aa) (w 0xb82024c4c70982 0x12041ee404f951e 0x11745b58a0c80bf 0x1bbc1fe84f309f2)) (q (w 0x32425d406780be 0x7c23040738902 0x2a43cd8bf5098e 0x184430a862708ba) (w 0x1e1c4ed860b0e12 0x20e441e82a90cee 0x1c7c41a88231056 0x24044fb81931302))))) (q (q (q (q (w 0x2aba00fc5d30eda 0x20c458f83510daa 0x1ee41a81930e3e 0xc2441f811d0f35) (w 0x1f6420867711ca 0x1e6c41c8b5b00cd 0x20d4420804f0082 0x2a3c48089f7107a)) (q (w 0x15cc319404f8b62 0x3340c1406792d6 0x1b844ed82a916a6 0x24044fb8a370cde) (w 0x22e1208000810f 0x2047c28f0001 0x292c00040999712 0x28e4378000813f))) (q (q (w 0x203fc07f0001 0xa8400040a5909e 0x2ae1238000814f 0x2056c89d0001) (w 0x3c0af400180de 0x15e233805680df 0x1ae2d0806b0cb5 0x1532006c55d0019)) (q (w 0x102058c54317a6 0x20f454781b500de 0x210441988350b62 0xbb400387a51072) (w 0x8c0be841c8083 0x1ab437881210d06 0x171411b83770106 0x1c420882b0aa2)))) (q (q (q (w 0x4d2011c0410bb2 0x2ffc20e82b51632 0x1a0c01e85d91066 0x10401180830de2) (w 0x8e4bf80071082 0xa0c13e83590171 0x20c53589c30f3a 0x1ba4400403d862a)) (q (w 0x270c020c64506ba 0xbb43d28089016b 0x2e8c003882b0046 0x221a011c97f0046) (w 0x632011c023000e 0x4341e14015802a 0x1a1a044c65d0cb6 0x229a019c69d0066))) (q (q (w 0x1fc205cc82b000a 0x1cc06988591276 0x23a44788039010a 0x9c002812b0132) (w 0xb6011802d0aa2 0x2b0c25d810d14c9 0x2440808b35019a 0x20d4419883d151e)) (q (w 0x1e2c37285b1005a 0x8c33786e10ba6 0x2e415485510dfa 0x1ce0028172805b) (w 0x1e1c02485ad0101 0x20e441e8a8f0cee 0x1cc41188351066 0x16c4176802d006a)))))) (q (q (q (q (q (w 0x1c7c04187810e8e 0x8c17181930e62 0x1e404a80ec805b 0x12603781af01c6) (w 0x8dc2e681bf0bed 0x2bb41f485cb0b86 0x15440248833151e 0x174c372834100de)) (q (w 0x64c38f80830f02 0xcc016868105b6 0x8c01684c512c2 0x1554308402d92fe) (w 0x110409440338ab6 0x126458882b0232 0x189c4328a1f0cad 0x33425d845d0272))) (q (q (w 0xaa4044830d16a6 0xb44bf83ab0092 0x1c7c33786e112ae 0x8c48089f70326) (w 0x11458e805c8123 0x19bc4ab80e30aa6 0x20aa022c8ad076e 0xd4022805d92fe)) (q (w 0x282204ac2ed0122 0x2fc5a986451482 0x2a04cc66f0dc2 0x52c2a9801d03ae) (w 0x2e743ef400b8b92 0xd6c1ae800b1002 0xc4c18780f90a16 0x1a5437089570132)))) (q (q (q (w 0x27dc15480330cde 0x25fc04c83111202 0xbb40488035012a 0xb45d1802d0b62) (w 0x2e2005c02305c6 0xb6400a402d92fe 0x94c1ac80df0d0a 0x255c3d986351296)) (q (w 0x24044fb80330cde 0xac41540158552 0x18fc599402b914e 0xcfc047825b06ae) (w 0x285c297823713ae 0x1a54047c39f0bb2 0xac15485510cde 0xc2015c00b0046))) (q (q (w 0x8c015841d02fa 0x154400583770016 0x8c005841312fe 0xc604783768057) (w 0x15441bb819f0119 0xae011802b0016 0x1a5401582a90061 0x2c2a880230cde)) (q (w 0x2e00580230826 0x210441984c9036d 0xae0db88328047 0x142018c00900b9) (w 0xc240668801009e 0x19143e0835706ba 0x19ec41981950056 0x2c00482ed1082))))) (q (q (q (q (w 0xa1431a404f8552 0xc44bf804e80a3 0x25fc01140318016 0x2c00482ed006a) (w 0x1040ca40318062 0xbb4420867b1056 0xc44bf800b0012 0x8640eb82dc8063)) (q (w 0x18d4505835b06b2 0xcc33786e11386 0x106154890113ee 0x12e435a835b0099) (w 0x18ac1b582070d86 0x1b8407280dd0b26 0x1f044a887f50dca 0x132415485d30cde))) (q (q (w 0x1bc2b28833009b 0xbb4420867b0062 0x20d4411882b107a 0xc45d1800b0012) (w 0x2b40a3403192fe 0xc40058009025a 0x25fc00c403192fe 0x26018800b0012)) (q (w 0x662d882ed00e5 0x159400280411055 0x2e4c3ef40318016 0xfc01a80191586) (w 0x2400586fd0e5a 0xdc005404f85da 0x1cc3b48ac280e7 0xc41868313009e)))) (q (q (q (w 0x24005872d0dfa 0x2403b80388063 0x251c03a40398016 0x2ac51381df01ee) (w 0x2c01c85df07ee 0x14ba027c5430012 0xd203ac5a10bc2 0xc402782ed0032)) (q (w 0x1de2b280408033 0x1d2432e80750ab9 0xc3418987df1726 0x87400c882b00ee) (w 0xc4004800b009e 0xeb431e821e8033 0x24841d64075928a 0x1ae035865c80ef))) (q (w 0x102046c01900e5 0x15945c987df0626 0x168c4d08040811f 0x21dc14440918aca) (w 0x208c04780910aba 0x20ac418883d106a 0x2c0188019011a 0x198012))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121528813870039094),(1,136354945515551),(2,8264979077780998455327),(3,16644522015),(4,136355213951031),(5,129208052826167),(6,8523359631341660733606),(7,1761313),(8,98967590600843),(9,128657893703713),(10,19109802615004354093543310238412963871),(11,1008908577622196255),(12,4868360204401573829323166186922016),(13,544997683828957216),(15,2776769487173890973525202358471035444179238942),(17,614090803299686581121765867550),(18,5050889509922888842903494404079647),(19,1008926175780929567),(20,51509917566327511716459643920892116998),(21,614090803299686581121832976414),(22,1008908578830368800),(23,594280738806770214743078035488),(25,203417369485362),(26,14362787926),(27,69823731205976837784338463),(28,581898015085771418431294029879),(29,1441214006856851488),(30,2454453846526800965273302199451680),(31,75264303281181083049844922),(32,4243210536554540228640),(33,111834493805471296291356722),(34,569508637365029988720527540255),(36,55501070187446110938865865604523835424),(37,163354645944955315847611964280853858877471),(38,16991718457558205877684497191394157591281302691874),(39,581900433085034139878106751031),(40,62126165327889),(41,2268364313744760512467837804218135847855647338642350030880),(42,72844274430684240670031904),(43,75259875432023017860251670),(44,65892287042749350055206967),(45,1288059732145463303),(46,12482723870),(47,120410952900755),(48,492748808054210104164257477494990757494818),(49,911224822743391341560359264333),(50,123709487775768),(51,9187496464489939107954),(53,136904701477048),(54,279804675233985519298898296863),(55,704545),(56,4665404853170102048210243979304986),(57,581899526353645297330037194783),(58,75264155648675649896685683),(59,136902889504937),(60,4243016879569996300310),(61,2609483940706461353048586215981586792594341918),(62,337598992346755929196056272622285526138910),(63,53199119357155449502834823),(64,12618090917005437362198),(65,413),(66,279804674200949825227647606806),(67,38884279985997387260458263161680093214),(68,111834825828848030161199154),(69,15772000427),(73,8356649896469834682718156923093024),(75,13355924648405873598509),(77,70730203876452419813113926),(78,1121528809910419486),(79,127008761372807),(81,127558852821161),(82,810745250310135838),(83,4868238852423188762918383685656586),(84,1121530463070642386),(86,132506923622569),(87,986406529317183627),(88,916146661986501892092209881143),(89,123709286490257),(90,72543850923312100256514078),(91,1193225991038563485151610531389329626622017559),(92,8264979101421706625056),(94,492748808054210104164368166965532556541984),(99,65893319875754501448589363),(101,134156593619154),(103,2150183023828508639873210566041629),(121,11585037196439035723821),(125,442401),(126,1441184320042803225),(133,596752086520452672543437283360),(136,265742616732360733),(146,32438411845661),(150,16174653495),(156,63779392602162),(165,93695994163116321102151711),(186,6641625090540633333793),(188,1085487921149378674),(190,16174686353),(201,428),(202,9150404802557564420126),(204,72842245180744791612596256),(206,247603725516224686323537100806),(218,4464621029226963460152),(221,123707273224246),(231,17594266632214),(233,16712007861),(247,95117554827398),(252,311),(266,2292159902540341538861246558117922),(270,1058466323318284403),(271,1999021),(290,53330005327897),(303,1058470170803470504),(308,4746623645332425819207001845456928),(309,8707655931444491165841),(319,128657559036018),(323,277328793864097631546246447120),(338,196828017123363),(355,891425031574052344718489354278),(365,131951999451169),(369,2039922),(388,9150296712870456139806),(389,96723216208173269390852128),(416,1008908581716049953),(421,16175079636),(423,94904698711896048877920306),(437,767579045237236939775961128998),(439,1013412174632255504),(447,4868357695575536308212293714706464),(454,4126125166018348756271647798104106132606124066),(458,247614305093047990154204168202),(469,136905305669845),(470,14228750536),(472,1121523862779265176),(495,112443752355270242096021554),(498,199027308847139),(504,16711647413),(509,8855491060922825105507),(526,123155906691105),(534,54407860709329341582041233),(549,371),(550,58829979648070),(552,136905372786869),(569,7895918115859816964126),(583,1013393482733314071),(601,1441218405239021600),(610,123155906756641),(619,15052993577442018517068),(621,481941791085092944),(625,1121525515335155826),(642,8264852994036614610977),(643,30225322453890797161152543),(645,4026925088),(652,32438814507037),(655,1053965468711075873),(657,1008926173902356513),(660,1121528264315732168),(670,8634112177563386011744),(677,15705333875),(679,15705358563),(681,10551929453568162258970),(686,124806650757288),(687,123155772538913),(704,15089945614031377539106),(706,963870379506655255),(716,14295728242),(718,98967590625448),(730,13208413748962376736809),(740,10551929453568162258958),(745,416),(747,132505379938449),(762,12147990642),(773,1630361895557357579),(781,15772262588),(784,98967590600871),(794,3758489632),(809,13872496536165609562167),(812,1121530463808970936),(823,432),(825,74962256073004392680521758),(832,1035951070201561121),(834,14315123789751604543522),(842,3547451),(845,3186967),(847,63779392733266),(848,15100797085),(860,14794739135668052885538),(879,9187564043223227007144),(880,3547447),(884,15100780689),(894,15772434605),(897,3285353),(910,70730646661362233630933022),(911,3514703),(918,136904701657257),(920,3514711),(926,3514715),(932,136904701190297),(942,131957100552306),(944,1585329197751664672),(946,1121523315976626377),(950,3416427),(953,132506654916777),(967,12765628834200420835359),(978,1116992773749678110),(979,15100797081),(992,30790016974870),(1014,7505070978810781734718419558088734),(1018,66528238829624),(1042,968391028410359922),(1051,1053921485226065969),(1058,1288047087694594065),(1083,15772000413),(1084,62870636635070971071570060),(1091,16643981342),(1125,136905372786802),(1141,1008905284121591904),(1152,420),(1153,10604478497),(1169,1504264404458881094),(1176,58830046847058),(1186,1040451375120064627),(1187,15772237997),(1192,66527433523256),(1195,3547423),(1198,1080949679992578107),(1200,123155906789409),(1205,136904365719666),(1208,1396182408629731366),(1210,32989308665882),(1215,159),(1232,16712007737),(1245,16712007794),(1246,136905372737720),(1249,4026990624),(1250,13355960682153648021546),(1268,8486340030308973068315),(1275,3449203),(1281,111829918476942290041921591),(1282,1117021357562339383),(1285,11437499272096421175334),(1297,1540213),(1299,1933493),(1305,16711852220),(1307,3449191),(1312,15100747921),(1323,123705595469969),(1328,129207314784410),(1330,16712106153),(1333,66524144861216),(1337,127007620407462),(1346,129207784546474),(1351,1080950778497736734),(1359,11437373169657520209951),(1360,1657386792527921249),(1377,810742502202261534),(1385,16711852216),(1399,15101173963),(1405,134156526633164),(1413,1117015863494377505),(1423,1053962170175938590),(1434,2039989),(1443,16376045725),(1449,11437499272096421175318),(1481,16711590041),(1484,127008760971369),(1486,15100780697),(1489,1843233),(1497,779210707002671249),(1503,183),(1513,111829881506892948957519927),(1515,9187500967539676381337),(1538,1288047087694561297),(1540,202325776801809),(1541,187),(1560,66526359519264),(1563,12765664862997775466522),(1564,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xfc018c06d0069 0x229c005800905da 0xc2036c8e910ae 0x229c176806d009e) (w 0x23c441988e910ae 0x6441980730032 0x2b40e986de8033 0x2400c859b025a)) (q (w 0x150c01c40198016 0xc60058009007e 0x1da01ccb350ab9 0x25fc00c406d928a) (w 0x2e4c0d78ac28033 0x25fc39686fd098a 0x1ce00c800b0012 0x874035887717ad))) (q (q (w 0x9aa03bcb93001e 0x1d242ae85e10116 0x13144b08b9302ea 0x2c004897f083a) (w 0x2d1c2af408b8032 0x1ca046c63f1726 0x31c34f40738116 0x22e48089f70c22)) (q (w 0x23439686fd11d5 0x1cc00c800b0012 0x131403b8960811f 0x64005800912fe) (w 0x112c0584077811e 0x229c047807711b2 0x64037800b00e6 0x2cd4310800c8033)))) (q (q (q (w 0x3601f86fd0e5a 0x2cd4008840104bd 0x1cb42ce40118e5a 0x442ef8a85144e) (w 0xeb2006c6fd001a 0x14dc114863d14e6 0x462d1865d14ca 0x186c027814506e5)) (q (w 0x1574008821d14c2 0x2c00c8b35001a 0x7e41b540118012 0x29cc3d3830d03fe) (w 0x14dc1d8865d006a 0xfdc1d680310b42 0x7c410f89470c7a 0x2c00480190022))) (q (q (w 0x189c045401185da 0x1b453280350063 0x44176800d0a86 0x270a01fc00b0012) (w 0xd5c2d1865d061a 0x3401c803f0c36 0xd2027c00b0012 0x189c00885430116)) (q (w 0xe401f85df0cc2 0xbb40058009001a 0xe4007804e8073 0x150c018821e8073) (w 0x4401c8075006a 0xbb40058009001a 0x345778946801b 0x135a006c0190072))))) (q (q (q (q (w 0xd0405c40118b02 0xc64bf83408033 0x2201cc017114d 0x34176800b09c6) (w 0xd42c480868013 0x20ac3d28023107a 0xbb400388411072 0x7c41d400b8012)) (q (w 0x2e00580091066 0x2c002853d0085 0x64154890113ee 0x9c005400d8012) (w 0x10c291400b801a 0xc42a282a917a6 0x2c037851f0d02 0x2e004890113ee))) (q (q (w 0x672006c02f1221 0x80c050827d06b2 0x2d4c31a89c303ae 0xcc33786e11416) (w 0xec48089f70552 0x182c00cc0830de2 0x218c029890c803f 0xcc2e9876d146e)) (q (w 0xbe48089f70552 0x122005c97f0015 0x1c02280350756 0x19bc4ab82ed1056) (w 0x14201fc1930e3e 0x71c3f487c50626 0x2c29d803f038a 0x295c247403f9162)))) (q (q (q (w 0x141c042881b106e 0x1fda022c83b0222 0x1c44f483130396 0x1142a280411072) (w 0xaa4019852505da 0x240ee890113ee 0x1461fd890c809f 0x14e3fc80fd1035)) (q (w 0x151402083130fed 0x13c0e281c100a6 0x1bc429d804300a2 0x2448089f70106) (w 0x10e01f82a90016 0xc3404280890b09 0x15140208839001a 0xcc17681dd00a2))) (q (q (w 0x13e48089f70552 0x11642f80451225 0xbb400387a50169 0x38c152808480a7) (w 0x28dc17680350fda 0x24044fb82a90066 0x14c32380a9005e 0x1854308845d0c4e)) (q (w 0xaa40198045009e 0x10c01f890113ee 0x20da022c0090016 0x281418582690dd2) (w 0x2404186f105da 0x1a841868268809f 0x1fe2029c0090112 0xd404080d70f4e)))))) (q (q (q (q (q (w 0x242c470804f00a6 0xaa40c9873105da 0x13e004890113ee 0x1e541ef8315003d) (w 0xcc2e9876d0d72 0x185404186f10076 0xaa448089f70a8a 0x214a00fc35b06b2)) (q (w 0x221a029c1d9138a 0x1b604186f10966 0xbb40068053003e 0x197a006c5d30eda) (w 0x642b6830d0b0e 0x2a401a860b076e 0x1854308845d0c4e 0x27dc51b82ed0a8a))) (q (q (w 0xaa42e9876d1202 0xc4c3d387f68033 0x13c00680190082 0x5fc0058043007e) (w 0x29c5a9400d808a 0x16d418a84b30c16 0xdfc0178051012e 0x1bc4006890d1226)) (q (w 0x28dc33786e10106 0x242e9876d1202 0x2e8c005400d807e 0x74014400b801a) (w 0x38c2e485530266 0xc02e400d8296 0xea429440198016 0x1d944bf80090092)))) (q (q (q (w 0x1c7c33789570a96 0x6400580090326 0x9f40ce4019805a 0x2a7c31a82ab053e) (w 0x16c602836f0626 0x38c2e48553008e 0x212c33786e112ae 0x1bc4458803b1152)) (q (w 0x17417680350106 0x1e9200cc02d0032 0x104176800312fe 0x7bc475401d8aca) (w 0x204c59a805f015e 0xdc00281110fe2 0xe0c1a7401f8626 0x20f43c08aa10126))) (q (q (w 0x20cc32d86270c22 0x161c00f88231076 0x20c3b2809f1342 0x24044fb866f0d2a) (w 0x10418a830d0552 0x242a5872d0aca 0x7e0058019003a 0x10143b080110125)) (q (w 0x208c419883d00d6 0xbb400f8035001a 0x1b844ab80830e8e 0x27dc15480330cde) (w 0xc3c18a830d1202 0x6400e85650082 0x2572008c97f0016 0x12dc02c83af0136))))) (q (q (q (q (w 0x161c09c845d09e6 0x72c57784330c4e 0x196c32e853b1482 0x1d9403283ad0a6e) (w 0x7e56982a90a96 0x290432e8c090f75 0xd4006883d0fbe 0x20c3c082ed003e)) (q (w 0x2433786e112ae 0xc3400e80110626 0x2c2b280190082 0x14ec018400d92fe) (w 0x13441e40118336 0x2c2c3d288331046 0x2c2b282ed0006 0x44154803300de))) (q (q (w 0xe48089f7001a 0x23ac03c81211765 0x1bc0cd81af01c6 0x1fc0a685048033) (w 0x6456180a51766 0x66c291808d085a 0x662628961083a 0x4ec49180630729)) (q (w 0x37461b849d1066 0xf941f789310f1e 0x642338a0300ae 0x4c001872d05b6) (w 0x1e04037800b0a96 0x64c39e871f0106 0xaa401985d30eda 0x24044fb800d0022)))) (q (q (q (w 0x25fc0068ba30012 0x2e003805c8007 0x25ac03382df07e1 0x4601c805c801b) (w 0x6600182e30015 0x208c41a85890079 0x1c4bf88391082 0x20f200fc0030032)) (q (w 0xb6003802992fe 0x1e940da401f803e 0x1bc41988391616 0x7c00382ed12fe) (w 0x1ea00fc0070052 0x18d4547821500fa 0x20d400d84d106b2 0x6543d288411046))) (q (q (w 0x20cc011883b0056 0x159400380190012 0x25fc00182ed003e 0x5d443c401b805a) (w 0x17d403484191586 0x66c57d821f0cc2 0x1e9426487f50c4e 0x107426288331616)) (q (w 0x25fc03782ed12c2 0x1c004801b0006 0x6c00182e28037 0x2cc1ae88008037) (w 0x1c4bf8673032a 0x6400d80030eba 0xc17182ed0012 0x39a001c01b1746))))))) (q (q (q (q (q (w 0x1a1402a869b0992 0x1b4535835b04f2 0x1b844b88021000e 0xc15487c10cde) (w 0x1bc06587ec8033 0x185422e80a10032 0x189c31585450402 0x20ec419871d1072)) (q (w 0x1e943e088351046 0x25c448089f705da 0x24001866f0dc2 0x2c15480071082) (w 0x1bc5cc86528033 0x1e74419854b003a 0x1b844b881ff0106 0x1c42080090cde))) (q (q (w 0x13640cc401b8552 0x6c00c81b9048a 0x1e94419800b0006 0x25fc003884105da) (w 0xd5c511871c8033 0x1c004806d003a 0x645d1800b0552 0xcd43e0400b92fe)) (q (w 0x42c58f80cd0b76 0xd42e6882502f2 0xc2413c86671002 0x1db41ab835d0992) (w 0x174c0ca8c310c6a 0x1e9441d884105da 0x24176882b1066 0x25fc0058003000e)))) (q (q (q (w 0x1a041d787728033 0x9fc29184db089a 0x161c30184330bae 0x5f42fa8ac312a2) (w 0x21044b0841d0992 0x4c03788330f4a 0x24176801912fe 0x2c0018007025a)) (q (w 0xd5c2cc834a8033 0x640058007032a 0x2e4bf800305da 0x21044818b9d08e5) (w 0x2c003897f001e 0x54477400b8032 0x1040eb8201017a 0x1db433786e11416))) (q (q (w 0x27dc15480330ba6 0x14477400f9202 0x2c323812d1872 0xe3200ac0090006) (w 0x1514025801981e6 0xcc51b866f0d2a 0xc4448089f70552 0x30e400288ec8037)) (q (w 0xc0058647025a 0x1e5438182c6803b 0x151400d83df03ae 0xc3c1888015003a) (w 0x17b40048c39001e 0x27dc51b8647025a 0xaa400580031202 0x18400c400f8022))))) (q (q (q (q (w 0x28dc33786950a8a 0xaa401985d30eda 0x56188890113ee 0x153c006897f001d) (w 0x3e005800905da 0x18fc505830d0cb1 0x1cb42be86df03fe 0x232c2cd812d0a96)) (q (w 0x19bc3708009001e 0x3e00580030022 0x152c05184510dbd 0x2c2cd812d0012) (w 0x28cc1a540118006 0x2c00789c306ae 0x26f400140198006 0x2c00c830d001e))) (q (q (w 0x27200cc031001f 0xc0968a9f12fe 0x1bc005866f0dc2 0x6e00c82a9001e) (w 0x25fc0ec80150d01 0xaa400d8385067e 0x17b433786950032 0x4c00586470006)) (q (w 0x66c29d800f0012 0xbb42a7800d001e 0x44004c00b0012 0x2c004859b1376) (w 0xb2c06740038006 0x25d44e1824d0506 0x49c1ae81250a16 0x2e5df88288013)))) (q (q (q (w 0x2242003c003000e 0x2efc0018829002e 0xc005400d92fe 0x270c14180b68017) (w 0xd7428c81cf12ea 0x20a44048009024e 0x211c449889b0376 0x2efc00680031112)) (q (w 0xc07d400992fe 0x92004c009001b 0x2efc0138891000a 0x211414340058006) (w 0x255c12682210596 0x4944e1850b12ea 0x2024093835d0cde 0xc44488471126))) (q (w 0x1a007c0090bda 0x6ec0074005800a 0x2c5df80050006 0xc5df8000800b) (w 0x3400380050012 0xc0b12fe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h32 h39 h55 h59 h61 h95 h96 h97 h108 h110 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3940,(R u1 Z8 1),(R u1 Z8 1)⟩,Z926,(R (R Z1900 u97 97) u103 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z348 u103 103),(R Z4029 u23 23),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u32 Z1199 32),Z2103,Z3319⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,(R u95 Z1372 95),Z2331,Z3635⟩,⟨Z725,(R (R u95 Z1600 95) u96 96),(R Z2644 u123 123),Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),(R u39 Z1959 39),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4051,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1241,(R u98 Z2152 98),Z3437⟩,⟨Z618,(R u32 Z1413 32),(R u63 Z2401 63),Z3688⟩,⟨(R u32 Z780 32),(R u34 Z1723 34),Z2681,Z3861⟩⟩,⟨⟨⟨Z185,Z3979,Z185,Z185⟩,Z1053,(R u39 Z2021 39),Z3007⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,Z1283,Z2224,Z3498⟩,⟨Z645,(R (R Z1470 u31 31) u61 61),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3745⟩,⟨Z807,Z1781,Z2736,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z244,Z4008,Z244,Z244⟩,(R u82 Z1113 82),Z2067,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z530,Z4128,Z530,Z530⟩,(R u82 Z1323 82),Z2281,Z3579⟩,⟨Z670,(R u32 Z1514 32),(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R u126 Z2788 126),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3944,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,(R u34 Z1910 34),Z2920⟩,⟨⟨Z383,Z4034,Z383,Z383⟩,Z1211,(R Z2112 u97 97),Z3325⟩,⟨⟨Z571,Z4150,Z571,Z571⟩,(R u95 Z1384 95),Z2342,Z3642⟩,⟨(R Z745 u31 31),(R u32 Z1623 32),Z2652,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R (R u39 Z1979 39) u55 55),Z2968⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1248,Z2172,Z3460⟩,⟨Z622,Z1430,Z2448,Z3706⟩,⟨Z784,(R u98 Z1739 98),Z2693,Z3880⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3984,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1070,Z2051,Z3085⟩,⟨⟨(R Z509 u66 66),Z4115,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1288,Z2229,Z3517⟩,⟨Z651,(R u95 Z1475 95),Z2512,Z3760⟩,⟨Z814,(R (R Z1795 u97 97) u103 103),(R Z2751 u125 125),Z3907⟩⟩,⟨⟨⟨Z288,Z4012,Z288,Z288⟩,(R u82 Z1121 82),Z2077,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z536,Z4133,Z536,Z536⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3595⟩,⟨Z700,Z1534,Z2598,Z3799⟩,⟨(R u18 Z894 18),Z1852,(R u126 Z2799 126),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,Z962,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z402,Z4041,Z402,Z402⟩,Z1218,(R u34 Z2119 34),Z3335⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,(R u32 Z1399 32),(R u63 Z2385 63),Z3654⟩,⟨(R Z750 u31 31),(R u32 (R Z1630 u31 31) 32),Z2664,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),(R (R u39 Z1984 39) u55 55),(R Z2991 u62 62)⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1260,(R Z2193 u59 59),Z3465⟩,⟨Z631,(R Z1442 u96 96),Z2458,Z3722⟩,⟨(R u32 Z789 32),(R u39 Z1751 39),Z2700,Z3884⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3996,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),Z2055,(R Z3094 u59 59)⟩,⟨⟨Z517,Z4119,Z517,Z517⟩,(R u18 Z1299 18),Z2235,Z3546⟩,⟨Z657,(R u95 Z1484 95),(R Z2538 u97 97),Z3765⟩,⟨(R Z824 u96 96),(R u34 Z1802 34),Z2757,Z3911⟩⟩,⟨⟨⟨Z305,(R Z4018 u23 23),Z305,Z305⟩,(R u95 Z1163 95),Z2088,(R u63 Z3269 63)⟩,⟨⟨Z544,Z4137,Z544,Z544⟩,Z1344,Z2320,Z3614⟩,⟨Z709,(R u126 Z1546 126),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R u82 Z906 82),(R u39 Z1867 39),Z2878,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3955,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),(R u98 Z1943 98),Z2947⟩,⟨⟨Z406,Z4045,Z406,Z406⟩,(R Z1230 u96 96),(R u34 Z2131 34),Z3417⟩,⟨⟨(R Z614 u108 108),Z4162,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1404,(R u63 Z2394 63),Z3682⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1668 1) 34),Z2673,Z3849⟩⟩,⟨⟨⟨Z173,Z3975,Z173,Z173⟩,Z1032,(R u39 Z2016 39),(R u126 Z2997 126)⟩,⟨⟨(R u65 Z452 65),Z4083,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1271,(R (R Z2218 u108 108) u111 111),Z3491⟩,⟨Z637,Z1455,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3735⟩,⟨(R u32 Z796 32),(R u39 Z1764 39),(R (R Z2722 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4000,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),(R Z2059 u103 103),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z524,Z4124,Z524,Z524⟩,(R u18 Z1308 18),Z2242,Z3574⟩,⟨Z664,(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨(R u18 (R u1 Z836 1) 18),Z1824,(R u126 Z2781 126),Z3915⟩⟩,⟨⟨⟨Z328,(R Z4025 u23 23),Z328,Z328⟩,Z1182,Z2094,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,(R (R Z1363 u31 31) u59 59),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3619⟩,⟨(R Z721 u110 110),(R u127 (R u95 Z1595 95) 127),Z2630,Z3813⟩,⟨(R u82 Z912 82),Z1887,(R Z2884 u55 55),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,Z937,(R (R Z1901 u97 97) u103 103),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z353,(R Z4030 u23 23),Z353,Z353⟩,(R u32 Z1200 32),Z2106,Z3321⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,Z1375,Z2333,Z3637⟩,⟨Z726,(R u32 Z1617 32),(R (R Z2645 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z983 18),(R u39 Z1962 39),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4054,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R u98 Z2163 98),Z3445⟩,⟨Z619,Z1424,(R u63 (R u39 Z2402 39) 63),Z3697⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),Z2682,Z3866⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3981 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1057,Z2025,(R u126 Z3010 126)⟩,⟨⟨Z489,Z4097,Z489,Z489⟩,Z1285,Z2226,Z3500⟩,⟨Z646,(R (R Z1471 u31 31) u61 61),Z2488,Z3749⟩,⟨Z808,Z1782,(R (R Z2747 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨Z275,Z4009,Z275,Z275⟩,(R u82 Z1115 82),Z2070,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,(R u82 Z1325 82),Z2283,Z3589⟩,⟨Z671,(R Z1525 u62 62),(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),(R u126 Z2793 126),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R u34 Z1911 34),Z2921⟩,⟨⟨Z392,Z4036,Z392,Z392⟩,Z1212,(R Z2114 u97 97),Z3327⟩,⟨⟨Z581,Z4153,Z581,Z581⟩,(R Z1391 u123 123),Z2344,Z3644⟩,⟨(R Z747 u31 31),(R u32 (R Z1627 u31 31) 32),Z2653,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u39 Z1980 39),Z2969⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1251,Z2179,Z3462⟩,⟨Z625,Z1436,Z2450,Z3716⟩,⟨(R u32 Z785 32),(R u98 Z1742 98),Z2696,Z3881⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,Z2052,Z3091⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1290 18),Z2230,Z3519⟩,⟨Z652,(R u95 Z1476 95),Z2513,Z3762⟩,⟨Z816,Z1799,(R (R Z2752 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4013,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,Z2080,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z539,Z4134,Z539,Z539⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3596⟩,⟨Z702,(R u126 Z1535 126),Z2604,Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1854 39),Z2802,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z403,Z4042,Z403,Z403⟩,Z1224,(R u34 Z2122 34),Z3337⟩,⟨⟨Z597,Z4158,Z597,Z597⟩,(R u32 Z1400 32),(R u63 Z2388 63),Z3661⟩,⟨Z751,(R u32 (R Z1631 u31 31) 32),Z2665,Z3842⟩⟩,⟨⟨⟨Z139,Z3972,Z139,Z139⟩,(R u82 Z1011 82),Z2011,(R u126 Z2992 126)⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,(R Z2195 u59 59),Z3467⟩,⟨Z632,Z1447,Z2459,Z3724⟩,⟨(R u32 Z791 32),(R u39 Z1752 39),Z2707,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3997,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),Z2056,(R Z3096 u59 59)⟩,⟨⟨Z518,Z4120,Z518,Z518⟩,(R u18 Z1302 18),Z2236,Z3559⟩,⟨Z659,(R u95 Z1487 95),(R Z2539 u97 97),Z3771⟩,⟨(R Z827 u96 96),(R u34 Z1810 34),Z2763,Z3912⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4020 u23 23),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u95 Z1166 95),Z2089,(R u63 Z3270 63)⟩,⟨⟨Z545,Z4138,Z545,Z545⟩,Z1349,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3616⟩,⟨Z718,(R Z1547 u96 96),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R u82 Z907 82),(R u39 Z1868 39),(R Z2880 u55 55),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u98 Z1944 98),Z2948⟩,⟨⟨(R u1 Z415 1),Z4046,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1235,(R u34 Z2132 34),Z3422⟩,⟨⟨(R Z615 u108 108),Z4163,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 Z1406 32),(R u63 (R u39 Z2396 39) 63),Z3683⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),Z2678,Z3854⟩⟩,⟨⟨⟨Z174,Z3976,Z174,Z174⟩,Z1043,(R u39 Z2017 39),(R u126 Z2998 126)⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,Z1277,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3493⟩,⟨Z638,Z1464,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3737⟩,⟨(R u32 Z797 32),(R u39 Z1765 39),(R (R Z2724 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4005,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),(R Z2060 u103 103),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,Z1311,Z2243,Z3575⟩,⟨Z665,(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2782,Z3916⟩⟩,⟨⟨⟨Z329,(R Z4026 u23 23),Z329,Z329⟩,(R u32 Z1196 32),Z2096,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2327 u110 110) u125 125),Z3620⟩,⟨(R Z722 u110 110),(R u127 (R u95 Z1597 95) 127),(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨(R u82 Z914 82),Z1888,Z2897,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3942,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z938 u23 23),Z1905,(R Z2911 u128 128)⟩,⟨⟨Z359,(R Z4031 u23 23),Z359,Z359⟩,(R u32 Z1202 32),Z2109,Z3323⟩,⟨⟨Z559,Z4148,Z559,Z559⟩,(R u95 Z1378 95),Z2336,Z3639⟩,⟨Z729,(R u32 Z1618 32),(R (R Z2646 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3962,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z985 18),(R u39 Z1965 39),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4055,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1245,(R (R Z2166 u108 108) u110 110),Z3447⟩,⟨Z620,Z1428,Z2435,Z3703⟩,⟨Z782,(R u98 Z1735 98),Z2690,Z3868⟩⟩,⟨⟨⟨Z194,(R Z3982 u23 23),Z194,Z194⟩,Z1059,Z2028,Z3015⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,Z1286,Z2227,Z3503⟩,⟨Z648,(R (R Z1473 u31 31) u61 61),Z2499,Z3756⟩,⟨Z810,Z1792,(R (R Z2748 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨Z281,Z4010,Z281,Z281⟩,(R u82 Z1119 82),Z2074,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,(R u82 Z1328 82),Z2285,Z3591⟩,⟨Z694,Z1532,Z2594,Z3795⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R u126 Z2794 126),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,(R u34 Z1916 34),Z2922⟩,⟨⟨Z400,Z4039,Z400,Z400⟩,Z1214,(R Z2115 u97 97),Z3328⟩,⟨⟨Z586,Z4154,Z586,Z586⟩,Z1394,(R Z2354 u62 62),Z3649⟩,⟨(R Z748 u31 31),(R u32 (R Z1628 u31 31) 32),Z2655,Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R (R u39 Z1982 39) u55 55),Z2981⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1254,(R Z2191 u59 59),Z3463⟩,⟨Z628,Z1440,Z2453,Z3719⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3882⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),Z2053,(R Z3092 u59 59)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R u18 Z1293 18),Z2231,Z3521⟩,⟨Z653,Z1478,Z2525,Z3763⟩,⟨Z818,(R u34 Z1800 34),Z2753,Z3909⟩⟩,⟨⟨⟨Z300,Z4014,Z300,Z300⟩,(R u95 Z1157 95),Z2083,(R u63 Z3235 63)⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,Z1341,(R Z2300 u61 61),Z3602⟩,⟨Z703,(R u126 Z1536 126),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R u82 Z901 82),(R u39 Z1855 39),Z2859,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3953,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z964,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z404,Z4043,Z404,Z404⟩,Z1227,(R u34 Z2125 34),Z3339⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,(R u32 Z1401 32),(R u63 (R u39 Z2390 39) 63),Z3665⟩,⟨(R u95 Z753 95),(R u34 (R u1 Z1663 1) 34),Z2670,Z3847⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,(R u82 Z1012 82),(R u39 Z2013 39),Z2994⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,(R Z2196 u59 59),Z3488⟩,⟨Z633,Z1452,Z2460,Z3726⟩,⟨(R u32 Z793 32),Z1754,Z2719,Z3886⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3998,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1088 18),Z2057,Z3112⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,(R u18 Z1303 18),Z2240,Z3564⟩,⟨Z660,(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R Z828 u96 96),(R u34 Z1811 34),(R Z2778 u62 62),Z3913⟩⟩,⟨⟨⟨(R u39 Z315 39),(R Z4023 u23 23),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u95 Z1169 95),Z2091,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,Z1355,(R (R Z2324 u110 110) u111 111),Z3617⟩,⟨(R Z719 u110 110),(R u127 (R u95 Z1592 95) 127),Z2623,Z3809⟩,⟨(R u82 Z909 82),Z1877,(R Z2881 u55 55),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3957,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z973 18),(R u98 Z1950 98),Z2958⟩,⟨⟨(R u1 Z417 1),Z4047,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1236,(R u34 Z2134 34),Z3424⟩,⟨⟨(R Z616 u108 108),Z4165,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u32 Z1407 32),(R u63 Z2398 63),Z3684⟩,⟨Z778,(R u34 Z1719 34),Z2679,Z3858⟩⟩,⟨⟨⟨Z175,Z3977,Z175,Z175⟩,(R Z1044 u23 23),(R u39 Z2019 39),(R u126 Z3003 126)⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,Z1280,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3495⟩,⟨Z639,(R Z1468 u31 31),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3739⟩,⟨Z804,Z1770,(R (R Z2726 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z2064,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,(R u82 Z1316 82),Z2247,Z3577⟩,⟨Z667,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2783,Z3918⟩⟩,⟨⟨⟨Z331,(R Z4027 u23 23),Z331,Z331⟩,(R u32 Z1197 32),Z2100,Z3317⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1598 95) 127),(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨(R u82 (R Z916 u66 66) 82),Z1898,(R (R Z2906 u119 119) u128 128),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3943 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z940 u23 23),(R u34 Z1906 34),Z2912⟩,⟨⟨Z361,(R Z4032 u23 23),Z361,Z361⟩,(R Z1205 u23 23),(R Z2111 u97 97),Z3324⟩,⟨⟨Z564,Z4149,Z564,Z564⟩,(R u95 Z1379 95),Z2338,Z3641⟩,⟨Z735,(R u32 Z1620 32),Z2647,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3963 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R u39 Z1971 39),Z2965⟩,⟨⟨(R u1 Z426 1),Z4056,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1247,Z2170,Z3458⟩,⟨Z621,Z1429,Z2446,Z3704⟩,⟨(R u32 Z783 32),(R u98 Z1736 98),Z2691,Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3983,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1065,Z2031,Z3071⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,Z1287,Z2228,Z3505⟩,⟨Z650,(R u95 Z1474 95),Z2511,Z3758⟩,⟨Z812,(R (R Z1794 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,(R u82 Z1120 82),Z2076,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z534,Z4131,Z534,Z534⟩,(R u82 Z1329 82),Z2294,Z3593⟩,⟨Z695,(R u126 Z1533 126),Z2597,Z3797⟩,⟨(R u18 Z891 18),(R Z1850 u108 108),Z2795,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3950,(R u65 Z28 65),(R u65 Z28 65)⟩,Z961,(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z401,Z4040,Z401,Z401⟩,Z1215,Z2117,Z3333⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,(R u32 Z1395 32),(R Z2355 u62 62),Z3651⟩,⟨(R Z749 u31 31),(R u32 (R Z1629 u31 31) 32),Z2656,Z3839⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1009 82),(R (R u39 Z1983 39) u55 55),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1259,Z2192,Z3464⟩,⟨Z630,(R Z1441 u96 96),Z2456,Z3721⟩,⟨(R u32 Z787 32),Z1746,Z2699,Z3883⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3995,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),Z2054,(R Z3093 u59 59)⟩,⟨⟨Z513,Z4118,Z513,Z513⟩,(R u18 Z1297 18),Z2233,Z3524⟩,⟨Z654,Z1481,(R Z2537 u97 97),Z3764⟩,⟨Z821,(R u34 Z1801 34),Z2756,Z3910⟩⟩,⟨⟨⟨Z302,(R Z4017 u23 23),Z302,Z302⟩,(R u95 Z1160 95),Z2086,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,Z1343,(R Z2302 u61 61),Z3613⟩,⟨Z705,(R u126 Z1545 126),(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨(R u82 Z902 82),(R u39 Z1866 39),Z2871,Z3930⟩⟩⟩,⟨⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z970,(R u98 Z1938 98),Z2946⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,(R Z1229 u96 96),(R u34 Z2128 34),Z3341⟩,⟨⟨(R Z613 u108 108),Z4160,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1403,(R u63 Z2392 63),Z3680⟩,⟨(R u95 Z756 95),(R u34 (R u1 Z1666 1) 34),Z2671,Z3848⟩⟩,⟨⟨⟨Z172,Z3974,Z172,Z172⟩,Z1023,(R u39 Z2014 39),Z2995⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1268,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3489⟩,⟨Z634,Z1453,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3733⟩,⟨(R u32 Z794 32),(R u39 Z1763 39),(R (R Z2721 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3999,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R Z2058 u103 103),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,(R u18 Z1306 18),Z2241,Z3572⟩,⟨Z663,Z1500,(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),(R Z2779 u62 62),Z3914⟩⟩,⟨⟨⟨(R u39 Z318 39),(R Z4024 u23 23),(R u39 Z318 39),(R u39 Z318 39)⟩,(R Z1178 u119 119),Z2093,(R u63 Z3272 63)⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,(R Z1362 u31 31),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3618⟩,⟨(R Z720 u110 110),(R u127 (R u95 Z1594 95) 127),Z2624,Z3810⟩,⟨(R u82 Z910 82),Z1886,(R Z2883 u55 55),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3958,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),(R Z1955 u110 110),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4048,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1239,(R u98 Z2151 98),Z3432⟩,⟨(R Z617 u108 108),(R u32 Z1412 32),(R u63 (R u39 Z2399 39) 63),Z3686⟩,⟨Z779,(R u34 Z1720 34),Z2680,Z3860⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,(R Z1046 u23 23),(R u39 Z2020 39),(R u126 Z3004 126)⟩,⟨⟨(R Z483 u2 2),Z4093,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1282,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z643,(R (R Z1469 u31 31) u61 61),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3742⟩,⟨Z805,Z1780,Z2732,Z3899⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4007,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1109 82),Z2065,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z529,Z4127,Z529,Z529⟩,(R u82 Z1319 82),Z2276,Z3578⟩,⟨Z668,(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R u126 Z2787 126),Z3919⟩⟩,⟨⟨⟨Z332,(R Z4028 u23 23),Z332,Z332⟩,Z1198,Z2102,Z3318⟩,⟨⟨Z556,Z4145,Z556,Z556⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3633⟩,⟨Z724,(R u127 (R u95 Z1599 95) 127),(R Z2643 u119 119),Z3823⟩,⟨Z917,(R (R Z1899 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

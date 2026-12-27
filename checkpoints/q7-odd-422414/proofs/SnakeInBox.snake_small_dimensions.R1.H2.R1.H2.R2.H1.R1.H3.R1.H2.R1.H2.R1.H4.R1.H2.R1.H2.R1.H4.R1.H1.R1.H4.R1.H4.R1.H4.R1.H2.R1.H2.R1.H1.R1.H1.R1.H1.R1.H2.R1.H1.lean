import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (lf 10805829775) (lf 1745097) (lf 1612345848116068390)) (node (node (lf 43432789794827) (lf 3359103) (lf 43432789794827) (lf 43432789794827)) (lf 12416524425) (lf 1679437) (lf 139104127393965)) (node (node (lf 117108257235091) (lf 1523770) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 981902380739747986) (lf 136905641238745)) (node (lf 32437539397651) (lf 1515577) (lf 51133398212635) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (lf 88521357598865) (lf 113812943986823) (lf 13282160193960348811304)) (node (node (lf 113810124955787) (lf 138548129792016) (lf 113810124955787) (lf 113810124955787)) (lf 129204227498123) (lf 5302214727) (lf 132506990739632)) (node (node (lf 30238650327047) (lf 1982578) (lf 30238650327047) (lf 30238650327047)) (lf 63225878437907) (lf 16443449557) (lf 14020102025498287898684)) (node (lf 120407060603027) (lf 1116994424628740264) (lf 6241869901) (lf 3277107))) (node (node (node (lf 1006739467) (lf 3441003) (lf 1006739467) (lf 1006739467)) (lf 56628540153895) (lf 598025) (lf 1925227)) (node (node (lf 79724190736521) (lf 102265050841116) (lf 79724190736521) (lf 79724190736521)) (lf 15906218155) (lf 5302198289) (lf 68727597867123)) (node (node (lf 118208171532423) (lf 138553095848026) (lf 118208171532423) (lf 118208171532423)) (lf 3825639475) (lf 119311441649815) (lf 1056889)) (node (lf 8043618172539877081226) (lf 12550824091) (lf 139103053652125) (lf 3522875))) (node (node (node (lf 13624500363) (lf 3539315) (lf 13624500363) (lf 13624500363)) (lf 1035927981128999046) (lf 12175328513094859710474) (lf 68726792478797)) (node (node (lf 5570224147) (lf 128653464518686) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 63227757748243) (lf 139104933028053)) (node (lf 119307817394327) (lf 1499191) (lf 5973385241) (lf 3244303)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 761945) (lf 3342667)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (lf 1318945) (lf 47834058006599) (lf 15571148966)) (node (node (lf 43433863536647) (lf 3473791) (lf 43433863536647) (lf 43433863536647)) (lf 1400875) (lf 761933) (lf 1135039063399170220)) (node (node (lf 117108525703317) (lf 126456320278586) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 5973385299) (lf 136905574121688)) (node (lf 50029859659795) (lf 66524279136297) (lf 12765570287405265141786) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (lf 88521290481808) (lf 118211393151111) (lf 132506789404873)) (node (node (lf 113811198697607) (lf 102264782405656) (lf 113811198697607) (lf 113811198697607)) (lf 1053944579064430763) (lf 12322848423038629232654) (lf 63228563054643)) (node (node (lf 84023517546404981246148614) (lf 119860592590926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133602945179827) (lf 16443416725) (lf 139104127525053)) (node (lf 102815008776339) (lf 33539064422427) (lf 68725718605853) (lf 3424567))) (node (node (node (lf 2885902347) (lf 3178861) (lf 2885902347) (lf 2885902347)) (lf 56628540137479) (lf 13490512009) (lf 1630361895557480490)) (node (node (lf 97316510998665) (lf 126454307012636) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 925773) (lf 68727329415221)) (node (node (lf 7895918115861830975622) (lf 136354877866086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852204085) (lf 118761685926038) (lf 3195139)) (node (lf 85837127663781805736280084) (lf 33539064504349) (lf 1135028616763637916) (lf 3350935))) (node (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (lf 3825541159) (lf 113813212455051) (lf 68726792233005)) (node (node (lf 10134659219) (lf 1425454) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 12470512453668838203410) (lf 1135043461982863540)) (node (lf 119307817394313) (lf 1396146674501828646) (lf 136903762043093) (lf 3490077)) (node (lf 8117414155484147122316) (lf 1532087) (lf 729121) (lf 3490127)))) (node (node (node (node (lf 2617368583) (lf 3293533) (lf 2617368583) (lf 2617368583)) (lf 2214846489) (lf 47834057990151) (lf 15503769766)) (node (node (lf 96216999387275) (lf 86871082516496) (lf 96216999387275) (lf 96216999387275)) (lf 32438747488267) (lf 14832738507) (lf 7584194609)) (node (node (lf 17044108140563) (lf 136351925076026) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 7852499029) (lf 136904768684216)) (node (lf 50031738707987) (lf 101717107974297) (lf 120410684874907) (lf 3162411))) (node (node (node (lf 92918464454791) (lf 3506535) (lf 92918464454791) (lf 92918464454791)) (lf 160532187676712) (lf 1035941177416278150) (lf 128108608430249)) (node (node (lf 7600842271574581174410) (lf 119856968712216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3288703019) (lf 113813011087502) (lf 1666395090623021106)) (node (node (lf 87421443301511) (lf 136353267253326) (lf 87421443301511) (lf 87421443301511)) (lf 133603213631667) (lf 48934106488855) (lf 139104060407996)) (node (lf 120409073901723) (lf 1414163272302936090) (lf 8389369885) (lf 3211577))) (node (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (lf 100616656707719) (lf 1044953874296258696) (lf 129758144315562)) (node (node (lf 792721505079378060) (lf 138548935098396) (lf 792721505079378060) (lf 792721505079378060)) (lf 1433647) (lf 925713) (lf 13724936101522781667380)) (node (node (lf 48932092846103) (lf 138554169589866) (lf 48932092846103) (lf 48932092846103)) (lf 12148170901) (lf 5973401685) (lf 3293443)) (node (lf 103914386186389) (lf 68723570860061) (lf 778319) (lf 3227973))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (lf 7046897705) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 10403111059) (lf 113261912113206) (lf 10403111059) (lf 10403111059)) (lf 792729753094504590) (lf 133605361361107) (lf 2039929)) (node (lf 7969822186296669536392) (lf 12416639155) (lf 136903762043033) (lf 3473695)) (node (lf 18144022454287) (lf 1499295) (lf 194621209362531) (lf 3293523)))) (node (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (lf 2214797329) (lf 12027736546106405347334) (lf 62129454243881)) (node (node (lf 113809185431687) (lf 113259361976336) (lf 113809185431687) (lf 113809185431687)) (lf 10994736881380184383498) (lf 14832738445) (lf 16175169768)) (node (node (lf 47832447000599) (lf 1785946) (lf 47832447000599) (lf 47832447000599)) (lf 63225475784723) (lf 14832804051) (lf 68727329235005)) (node (lf 87421711769739) (lf 136901614297241) (lf 120960977551514) (lf 3457327))) (node (node (node (lf 110512261177481) (lf 3309929) (lf 110512261177481) (lf 110512261177481)) (lf 12081004712) (lf 5973286983) (lf 136904835670185)) (node (node (lf 26940249612303) (lf 133051108442136) (lf 26940249612303) (lf 26940249612303)) (lf 7315267629) (lf 647245) (lf 134156727763122)) (node (node (lf 118207768879239) (lf 126458467762266) (lf 118207768879239) (lf 118207768879239)) (lf 1089973376620331187) (lf 12617996333166656798742) (lf 8658067577)) (node (lf 8043492070650799079562) (lf 12685107355) (lf 139103053766861) (lf 3391803))) (node (node (node (lf 11476787339) (lf 3391859) (lf 11476787339) (lf 11476787339)) (lf 127005875298439) (lf 58829979639883) (lf 1941613)) (node (node (lf 1543675923) (lf 113260301500446) (lf 1543675923) (lf 1543675923)) (lf 1360113478899417126) (lf 63228026200147) (lf 136905641320629)) (node (lf 84122774184073) (lf 16443187381) (lf 5973401625) (lf 3482023)) (node (lf 121506840682637) (lf 139100906021045) (lf 6376087583) (lf 3162439))) (node (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (lf 15637749927) (lf 1053962173398221003) (lf 130307900154029)) (node (node (lf 14161240211) (lf 128655075131446) (lf 14161240211) (lf 14161240211)) (lf 62125695688721) (lf 120410953375891) (lf 13872528070710125199448)) (node (lf 17044376608787) (lf 12282388631) (lf 977398781112287384) (lf 3211553)) (node (lf 10551960966121102983182) (lf 696393) (lf 57731273482279) (lf 3424599))))) (node (node (node (node (node (lf 141838208024582) (lf 3391835) (lf 141838208024582) (lf 141838208024582)) (lf 10671579279) (lf 1745101) (lf 1612345298024710182)) (node (node (lf 43433863536651) (lf 3383707) (lf 43433863536651) (lf 43433863536651)) (lf 15637881001) (lf 630859) (lf 1135039063399415980)) (node (node (lf 99516339626131) (lf 113262180548666) (lf 99516339626131) (lf 99516339626131)) (lf 97318524493969) (lf 1089988771796639890) (lf 136905641238713)) (node (lf 32437539397643) (lf 31339772813337) (lf 12765570287955625001034) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (lf 88521223381137) (lf 127008023060679) (lf 13282196222757367775272)) (node (node (lf 113811198697611) (lf 85772107743256) (lf 113811198697611) (lf 113811198697611)) (lf 129204361715851) (lf 5302214671) (lf 1990771)) (node (node (lf 47830836371463) (lf 2031736) (lf 47830836371463) (lf 47830836371463)) (lf 11289668611578937106450) (lf 14564368533) (lf 139104664527069)) (node (lf 102814874558603) (lf 1531963) (lf 8389369947) (lf 3309875))) (node (node (node (lf 1812062219) (lf 3457387) (lf 1812062219) (lf 1812062219)) (lf 30239724199943) (lf 7047159881) (lf 1630362445917470794)) (node (node (lf 97316511015053) (lf 1277980) (lf 97316511015053) (lf 97316511015053)) (lf 12685025453) (lf 925775) (lf 66528306159701)) (node (node (lf 118209782210711) (lf 128658296356966) (lf 118209782210711) (lf 118209782210711)) (lf 4094074931) (lf 118211661586583) (lf 1056881)) (node (lf 1286173) (lf 12550758555) (lf 1135028616763703500) (lf 3178813))) (node (node (node (lf 7453250302387237781643) (lf 3178869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1035927981531652230) (lf 12175328519691929477130) (lf 68726792478765)) (node (node (lf 3422773267) (lf 131951999451166) (lf 3422773267) (lf 3422773267)) (lf 97318524510351) (lf 63228026183699) (lf 139104933028021)) (node (lf 101715094462601) (lf 31339772796951) (lf 8120901705) (lf 3277079)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 6241853473) (lf 3359055)))) (node (node (node (node (lf 9799024774) (lf 3539291) (lf 9799024774) (lf 9799024774)) (lf 18144022470681) (lf 56630151028807) (lf 127558852591782)) (node (node (lf 43433863667727) (lf 3506559) (lf 43433863667727) (lf 43433863667727)) (lf 32438747504683) (lf 893005) (lf 1974385)) (node (node (lf 954862087250813074) (lf 128655343566906) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030800529) (lf 6241820755) (lf 136905574121656)) (node (lf 32437673615371) (lf 66524279136281) (lf 121510733439179) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3408231) (lf 13356032135) (lf 13356032135)) (lf 88521156264080) (lf 127007486173319) (lf 132506789404841)) (node (node (lf 113811198828687) (lf 1245208) (lf 113811198828687) (lf 113811198828687)) (lf 1053937981860438154) (lf 113813078204559) (lf 1666395641519816786)) (node (node (lf 87421443301523) (lf 126457662455886) (lf 87421443301523) (lf 87421443301523)) (lf 102816485367955) (lf 9003002018649834406036) (lf 139104597410012)) (node (lf 120407194820755) (lf 32439015923739) (lf 8389369941) (lf 3473719))) (node (node (node (lf 5033385995) (lf 3244397) (lf 5033385995) (lf 5033385995)) (lf 10847144907794660253702) (lf 15638143177) (lf 130307900137643)) (node (node (lf 6493974569610265067656) (lf 128653330300956) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 630801) (lf 68727597867093)) (node (node (lf 7896026205551422750854) (lf 138553901154406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7852236853) (lf 118761685827734) (lf 3227907)) (node (lf 85837127663781805736280076) (lf 68723570860085) (lf 1135028616360984732) (lf 3547567))) (node (node (node (lf 95118293049483) (lf 3342709) (lf 95118293049483) (lf 95118293049483)) (lf 7046766631) (lf 129207314784459) (lf 13429734148749316948012)) (node (node (lf 10403094675) (lf 138550143057966) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 120410953392339) (lf 1117027414004367540)) (node (lf 6789122479188201341064) (lf 1396146674501828630) (lf 119311441764505) (lf 3359007)) (node (lf 8117414157133615890572) (lf 1532079) (lf 12987084340327049003040) (lf 3539279)))) (node (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (lf 2214846481) (lf 56630151012359) (lf 1908841)) (node (node (lf 113809185431691) (lf 100065222246416) (lf 113809185431691) (lf 113809185431691)) (lf 58827831894059) (lf 15906480331) (lf 7584161841)) (node (node (lf 17044108140551) (lf 138550948364346) (lf 17044108140551) (lf 17044108140551)) (lf 32439284441139) (lf 6241820693) (lf 1121530463204868280)) (node (lf 50031738707979) (lf 136901614297269) (lf 120960977617098) (lf 3309867))) (node (node (node (lf 92919001325703) (lf 3539303) (lf 92919001325703) (lf 92919001325703)) (lf 1417385) (lf 1035945575462789254) (lf 136905372803273)) (node (node (lf 7600842271574581174406) (lf 126454038577176) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094009387) (lf 13893189774) (lf 134706483585203)) (node (node (lf 100615985504407) (lf 138552290541646) (lf 100615985504407) (lf 100615985504407)) (lf 133602945163411) (lf 47834326425623) (lf 1139544861982818492)) (node (lf 120409073868947) (lf 1414162721943142426) (lf 105181121517887267174711324) (lf 3277113))) (node (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (lf 127005875314855) (lf 1663051) (lf 129758144315562)) (node (node (lf 792721505079378056) (lf 100066161770526) (lf 792721505079378056) (lf 792721505079378056)) (lf 26941189349391) (lf 1728595) (lf 13724936103172250435636)) (node (node (lf 48932092911641) (lf 138554572243056) (lf 48932092911641) (lf 48932092911641)) (lf 16443154611) (lf 66526426882133) (lf 3326211)) (node (lf 121506572230805) (lf 68723570810909) (lf 778271) (lf 3260741))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (lf 11879653543) (lf 120410416439435) (lf 132507057873069)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 120410819158163) (lf 66528306077753)) (node (lf 7969822190145161576584) (lf 101717107957911) (lf 136903762026649) (lf 3490079)) (node (lf 18144022421519) (lf 1433759) (lf 194621209395299) (lf 3342675)))) (node (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (lf 10625473221738958618640) (lf 12027736550504451858438) (lf 66527500755017)) (node (node (lf 96217938927759) (lf 126453501706256) (lf 96217938927759) (lf 96217938927759)) (lf 129204361732267) (lf 15906480269) (lf 132506990739632)) (node (node (lf 30238650327059) (lf 1884262) (lf 30238650327059) (lf 30238650327059)) (lf 32439284424723) (lf 16443416787) (lf 14020102025498824900700)) (node (lf 102815008792731) (lf 136901614280857) (lf 120410617757850) (lf 3522863))) (node (node (node (lf 900812294115631238) (lf 3342697) (lf 900812294115631238) (lf 900812294115631238)) (lf 1368103) (lf 7047028807) (lf 1080992019110232232)) (node (node (lf 2214731791) (lf 136349643374616) (lf 2214731791) (lf 2214731791)) (lf 7315365933) (lf 7583948877) (lf 134156727763122)) (node (node (lf 118209782161559) (lf 128657491050586) (lf 118209782161559) (lf 118209782161559)) (lf 1089971177462849682) (lf 12617996332616565440534) (lf 8658067569)) (node (lf 8043618172539944263826) (lf 103916399648939) (lf 121510733389981) (lf 3440955))) (node (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (lf 819750800968704134) (lf 50033081278475) (lf 68727060930667)) (node (node (lf 1812111379) (lf 117658348077086) (lf 1812111379) (lf 1812111379)) (lf 1360113478899417102) (lf 63227623530515) (lf 139104664576213)) (node (lf 101715094462613) (lf 12685058197) (lf 66526426882121) (lf 3514795)) (node (lf 121508719763613) (lf 103916399599773) (lf 6376054863) (lf 3211591))) (node (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (lf 12416589993) (lf 981897982156300426) (lf 139104396091597)) (node (node (lf 14161436819) (lf 131953610063926) (lf 14161436819) (lf 14161436819)) (lf 11215841098488869093392) (lf 133605092909203) (lf 13872528070710125199416)) (node (lf 17044376608779) (lf 100617327796375) (lf 1117012018828214424) (lf 3244321)) (node (lf 10551960966121102950414) (lf 696397) (lf 57731273252903) (lf 3473751))))) (node (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (lf 10671546511) (lf 14228750536) (lf 128108608413863)) (node (node (lf 25840603750407) (lf 3408255) (lf 25840603750407) (lf 25840603750407)) (lf 15637749897) (lf 6241755211) (lf 1080994218401956012)) (node (node (lf 117108525670547) (lf 117660227125306) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 1089990970819895442) (lf 136905641107641)) (node (lf 50031738724379) (lf 66524279136309) (lf 12765570287955625000986) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (lf 88521290514584) (lf 118210990497927) (lf 13282196226605859799080)) (node (node (lf 96217938911367) (lf 86871619387416) (lf 96217938911367) (lf 96217938911367)) (lf 129205167022219) (lf 5302181903) (lf 64329148555315)) (node (node (lf 47832447049751) (lf 2064508) (lf 47832447049751) (lf 47832447049751)) (lf 11289920813158069854226) (lf 16443482325) (lf 139104664527037)) (node (lf 120407060603019) (lf 33539064487979) (lf 6241869853) (lf 3359031))) (node (node (node (lf 2885804043) (lf 3506539) (lf 2885804043) (lf 2885804043)) (lf 56628540203047) (lf 14564270279) (lf 1630362445917470762)) (node (node (lf 97316511015049) (lf 113260167282716) (lf 97316511015049) (lf 97316511015049)) (lf 11879686285) (lf 647185) (lf 66528306159669)) (node (node (lf 118209782145159) (lf 131956831289446) (lf 118209782145159) (lf 118209782145159)) (lf 7852171315) (lf 118761685926086) (lf 3162371)) (node (lf 33537319477275) (lf 846779546229620890) (lf 995415378645057692) (lf 3244349))) (node (node (node (lf 86321394720907) (lf 3228021) (lf 86321394720907) (lf 86321394720907)) (lf 1384489) (lf 120410416455883) (lf 68727060930637)) (node (node (lf 5570256915) (lf 136350046027806) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 12470404365078758055954) (lf 136905641074869)) (node (lf 119307280507017) (lf 31339772698647) (lf 5973286937) (lf 3522841)) (node (lf 8117414157133615939732) (lf 851282596235411612) (lf 1056861) (lf 3440975)))) (node (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (lf 18144022470673) (lf 56630687899719) (lf 127558852591782)) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 58827026571307) (lf 630797) (lf 7584194665)) (node (node (lf 954862087519248530) (lf 131953878499386) (lf 954862087519248530) (lf 954862087519248530)) (lf 797232803100295312) (lf 7852433491) (lf 136905573990584)) (node (lf 50029859659787) (lf 11511025036863824265240) (lf 121510733439131) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3424615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 368681) (lf 127008023044231) (lf 136904835915977)) (node (node (lf 6420178585566483398790) (lf 113259898847256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1053944578930204810) (lf 13893189830) (lf 1666395641519816754)) (node (node (lf 100615582834835) (lf 128656685744206) (lf 100615582834835) (lf 100615582834835)) (lf 133603213615283) (lf 1761367) (lf 139104597409980)) (node (lf 102815008776331) (lf 1414163272303001642) (lf 6241820701) (lf 3506487))) (node (node (node (lf 5033517067) (lf 3309933) (lf 5033517067) (lf 5033517067)) (lf 10847144912192706764806) (lf 14564270217) (lf 15839617226)) (node (node (lf 720655664502898824) (lf 133051376877596) (lf 720655664502898824) (lf 720655664502898824)) (lf 15906218125) (lf 925769) (lf 68727597867061)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 12416622771) (lf 118211594469526) (lf 3260675)) (node (lf 121506840682651) (lf 33539064438813) (lf 778331) (lf 3178821))) (node (node (node (lf 112710479093899) (lf 3252619) (lf 112710479093899) (lf 112710479093899)) (lf 3825606697) (lf 120410282221707) (lf 13429788193594314162220)) (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (lf 11745452175) (lf 133605092925651) (lf 1135041812513849524)) (node (lf 7969714099905612644488) (lf 1396146674501730326) (lf 136903762043081) (lf 3408159)) (node (lf 1302559) (lf 1532063) (lf 63229100089443) (lf 3162451)))) (node (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (lf 2214830105) (lf 56630687883271) (lf 66528037642343)) (node (node (lf 87420906365063) (lf 102264245534736) (lf 87420906365063) (lf 87420906365063)) (lf 58827026554891) (lf 13758980237) (lf 13577380161132188991536)) (node (node (lf 30238650343447) (lf 1687630) (lf 30238650343447) (lf 30238650343447)) (lf 63225610018867) (lf 7852433429) (lf 2072701)) (node (lf 85232590957988797898440714) (lf 101717107875993) (lf 990912328639266970) (lf 3408175))) (node (node (node (lf 92919001391241) (lf 3178857) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 1646665) (lf 136905372803241)) (node (node (lf 7600842271574514024582) (lf 128653061865496) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7315234859) (lf 13893157006) (lf 16376553682)) (node (node (lf 118208171548823) (lf 119861129461846) (lf 118208171548823) (lf 118208171548823)) (lf 133603213598867) (lf 12617996333166656897094) (lf 1139544861982818492)) (node (lf 120409073868939) (lf 12685107379) (lf 139103053766869) (lf 3309881))) (node (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (lf 127004935774343) (lf 50033081294923) (lf 129758144315562)) (node (node (lf 792721505079361672) (lf 102265185058846) (lf 792721505079361672) (lf 792721505079361672)) (lf 26941189316623) (lf 50033618231379) (lf 139104933028083)) (node (node (lf 84628054252200188107210772) (lf 138554706460786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 5973401673) (lf 3350935)) (node (lf 121506572230797) (lf 11658900734476825231388) (lf 6376087639) (lf 3293509))) (node (node (node (lf 918828892453707914) (lf 3539321) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524455) (lf 129206509461643) (lf 139104127639757)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (lf 62125695688749) (lf 133604958691475) (lf 66528305946681)) (node (lf 7969822190145161560200) (lf 12416639143) (lf 136903761928345) (lf 3522847)) (node (lf 17044242358287) (lf 102266796621982) (lf 1892455) (lf 3359063)))) (node (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (lf 88521357631641) (lf 118211393167559) (lf 66527500754985)) (node (node (lf 113810124972175) (lf 128652524994576) (lf 113810124972175) (lf 113810124972175)) (lf 102815948431499) (lf 1062970472097464460) (lf 16175169712)) (node (node (lf 47830836371475) (lf 1917034) (lf 47830836371475) (lf 47830836371475)) (lf 63225878470707) (lf 14295916693) (lf 14020102025498824900668)) (node (lf 120407194837147) (lf 136901614182553) (lf 1810525) (lf 3244337))) (node (node (node (lf 900812294652502150) (lf 3359083) (lf 900812294652502150) (lf 900812294652502150)) (lf 30239724216359) (lf 729161) (lf 1117020816129196200)) (node (node (lf 3288473615) (lf 138548666662936) (lf 3288473615) (lf 3288473615)) (lf 11879686315) (lf 647241) (lf 16309174450)) (node (node (lf 118208171532435) (lf 131956025983066) (lf 118208171532435) (lf 118208171532435)) (lf 1089973376486105234) (lf 119311441748167) (lf 1056893)) (node (lf 8043618172539944263818) (lf 103916399648923) (lf 139103053766813) (lf 3473723))) (node (node (node (lf 11476885643) (lf 3473779) (lf 11476885643) (lf 11476885643)) (lf 1035927981531660455) (lf 58829174300683) (lf 62129722712141)) (node (node (lf 1812127763) (lf 119857371365406) (lf 1812127763) (lf 1812127763)) (lf 1360113478899384334) (lf 63228026216531) (lf 139104664576181)) (node (lf 119307280507029) (lf 16443220149) (lf 66526426882073) (lf 3547567)) (node (lf 121506572181645) (lf 139100906021037) (lf 6376054815) (lf 3342663))) (node (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (lf 11879653513) (lf 1053955576194228362) (lf 139104396091565)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11216124826914660876304) (lf 133605361344659) (lf 13872528070710125068344)) (node (lf 32437673631771) (lf 12282290327) (lf 1794139) (lf 3293473)) (node (lf 10551960965571011592206) (lf 178126521466952) (lf 1612345848116297798) (lf 3490135))))) (node (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (lf 720663361889681550) (lf 1630279) (lf 15571148998)) (node (node (lf 43432789794823) (lf 3441023) (lf 43432789794823) (lf 43432789794823)) (lf 8560118009301034123400) (lf 7315497035) (lf 1135037413930401964)) (node (node (lf 99516339658901) (lf 119859250413626) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849681) (lf 1744981) (lf 136904835801273)) (node (lf 32437673615379) (lf 31339772715033) (lf 12765570287955624935450) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (lf 88521290514576) (lf 127008023109831) (lf 136905372803303)) (node (node (lf 113810124955783) (lf 100065759117336) (lf 113810124955783) (lf 113810124955783)) (lf 837765199746654346) (lf 43435743043599) (lf 64329148424243)) (node (node (lf 47832446984199) (lf 117661569302606) (lf 47832446984199) (lf 47832446984199)) (lf 11289920815357093109778) (lf 14832803989) (lf 139104664395965)) (node (lf 120409073885339) (lf 33539064487963) (lf 68725718605901) (lf 3408183))) (node (node (node (lf 5033287691) (lf 3539307) (lf 5033287691) (lf 5033287691)) (lf 56628003266567) (lf 15638012103) (lf 1630362445917274154)) (node (node (lf 97317584773263) (lf 119857237147676) (lf 97317584773263) (lf 97317584773263)) (lf 15906250925) (lf 7583948817) (lf 68727329415253)) (node (node (lf 6715326495144419672198) (lf 133056342933606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094107701) (lf 972895731106496662) (lf 3187075)) (node (lf 51131384569883) (lf 1548349) (lf 1135028616763703452) (lf 3309885))) (node (node (node (lf 95117487743115) (lf 3277173) (lf 95117487743115) (lf 95117487743115)) (lf 3288670247) (lf 129206509478091) (lf 68727060930605)) (node (node (lf 5570453523) (lf 138549069316126) (lf 5570453523) (lf 5570453523)) (lf 97318524477583) (lf 12470512451469814947858) (lf 139104664330421)) (node (lf 119307280490633) (lf 30239992635415) (lf 8120901657) (lf 3244315)) (node (lf 8117414157133615939724) (lf 1135011022429913260) (lf 761889) (lf 3457359)))) (node (node (node (node (lf 1543626759) (lf 3244381) (lf 1543626759) (lf 1543626759)) (lf 2214846493) (lf 56630687948871) (lf 127558852591782)) (node (node (lf 87420906365067) (lf 85771570872336) (lf 87420906365067) (lf 87420906365067)) (lf 58827831877675) (lf 7315628109) (lf 62129722695729)) (node (node (lf 1237015) (lf 133053390143546) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 7852466261) (lf 1121530463204868280)) (node (lf 50031738740763) (lf 11511308765289616048152) (lf 121510733373595) (lf 3326247))) (node (node (node (lf 84122371432583) (lf 3457383) (lf 84122371432583) (lf 84122371432583)) (lf 434217) (lf 963883583378350214) (lf 136904835915945)) (node (node (lf 7600842263877932630150) (lf 117657945423896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1417261) (lf 113813011087502) (lf 1666395641519685682)) (node (node (lf 118207768879251) (lf 131955220676686) (lf 118207768879251) (lf 118207768879251)) (lf 133602810945683) (lf 48934106587159) (lf 139104597278908)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 8389369933) (lf 3522871))) (node (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (lf 127005338443943) (lf 15638012041) (lf 15839617194)) (node (node (lf 792713258540826760) (lf 136349911810076) (lf 792713258540826760) (lf 792713258540826760)) (lf 8707709976289488486540) (lf 598033) (lf 13724918087124272185396)) (node (node (lf 31338296188951) (lf 136355146301546) (lf 31338296188951) (lf 31338296188951)) (lf 12685058227) (lf 1777753) (lf 3285391)) (node (lf 86322065875085) (lf 68723570860077) (lf 778327) (lf 3195205))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (lf 7046832169) (lf 129206375243915) (lf 139104396091627)) (node (node (lf 14161191059) (lf 1490998) (lf 14161191059) (lf 14161191059)) (lf 11745419407) (lf 118211795902611) (lf 1135043461982617780)) (node (lf 7969822190145161576596) (lf 1396146124410372118) (lf 119311441666201) (lf 3440927)) (node (lf 18144022454295) (lf 1499311) (lf 194620672491619) (lf 3277139)))) (node (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (lf 2214830097) (lf 12027664488512367419398) (lf 62129454243913)) (node (node (lf 96216999387271) (lf 1179664) (lf 96216999387271) (lf 96216999387271)) (lf 58827831861259) (lf 15906611405) (lf 132507057856689)) (node (node (lf 47830836387863) (lf 1753174) (lf 47830836387863) (lf 47830836387863)) (lf 63225878454323) (lf 14564368595) (lf 68727329366077)) (node (lf 87421711769747) (lf 136901614297257) (lf 120960977617050) (lf 3440943))) (node (node (node (lf 110511187435657) (lf 3211625) (lf 110511187435657) (lf 110511187435657)) (lf 1482925) (lf 598087) (lf 132506789159081)) (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 113813011087502) (lf 16376553650)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 837769598330101906) (lf 12617996333166656897046) (lf 25636634718)) (node (lf 6862900449933387776138) (lf 12685107371) (lf 121510733455517) (lf 3359035))) (node (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (lf 127005338427527) (lf 58829979623499) (lf 15772237994)) (node (node (lf 1204243) (lf 1294366) (lf 1204243) (lf 1204243)) (lf 25841409253391) (lf 63227757764691) (lf 136905641320661)) (node (node (lf 84628054252200188107210760) (lf 138555109113976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 8120901719) (lf 3449251)) (node (lf 121508719730843) (lf 103916399665309) (lf 6376087631) (lf 3342661))) (node (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (lf 11342766217) (lf 129207314768011) (lf 139104127639725)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 133605361377491) (lf 66527500640313)) (node (lf 1269787) (lf 12416639127) (lf 1117012018962530504) (lf 3178785)) (node (lf 10551960966121102983190) (lf 630857) (lf 57731273482311) (lf 3408215)))) (node (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (lf 88521357631633) (lf 127007486189767) (lf 66528037642281)) (node (node (lf 113811198713999) (lf 136349106503696) (lf 113811198713999) (lf 113811198713999)) (lf 129205167038635) (lf 1695823) (lf 16175136944)) (node (node (lf 47832446984211) (lf 1966192) (lf 47832446984211) (lf 47832446984211)) (lf 63225610002451) (lf 14832836821) (lf 14020102025498824769596)) (node (lf 102814874558611) (lf 833265998702641304) (lf 6241869909) (lf 3162419))) (node (node (node (lf 1138699) (lf 3391851) (lf 1138699) (lf 1138699)) (lf 56628003282983) (lf 860233) (lf 1117024664621220008)) (node (node (lf 3288604689) (lf 86871887822876) (lf 3288604689) (lf 3288604689)) (lf 12684992683) (lf 7583948873) (lf 2007157)) (node (node (lf 118209782145171) (lf 136354072559706) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 119311441748119) (lf 8658034801)) (node (lf 8043618171440365453450) (lf 12550824107) (lf 139103053717661) (lf 3506491))) (node (node (node (lf 13624369291) (lf 3506547) (lf 13624369291) (lf 13624369291)) (lf 1035923583082487942) (lf 58829979607051) (lf 62129722712109)) (node (node (lf 3422740499) (lf 126454441230366) (lf 3422740499) (lf 3422740499)) (lf 1360112928808026126) (lf 50033618214931) (lf 134706483601589)) (node (lf 101715631349911) (lf 16443154581) (lf 8120901717) (lf 3383707)) (node (lf 121508719730837) (lf 139100906021021) (lf 6375989279) (lf 3162443))) (node (node (node (lf 25840603750411) (lf 3416479) (lf 25840603750411) (lf 25840603750411)) (lf 15637815465) (lf 1053962173263995018) (lf 132507057627309)) (node (node (lf 86321931657363) (lf 138550679928886) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 1089990970954121427) (lf 13872528070709319761976)) (node (lf 50029859676187) (lf 828762948696850582) (lf 51133398278171) (lf 3178789)) (node (lf 10805829783) (lf 1679561) (lf 1612345848116297766) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23a24acc4f70a89 0x1daa17cc89705f2 0x164259476b9106 0x25760c781f692b7) (w 0x12ca4afc0590159 0x21cc4384961813e 0x258e01084b490e3 0x20624b2c56f0809)) (q (w 0x185437c496790e6 0x25ae3b5881492d3 0x1d7e3af88810e6d 0x12ca4b6c88310dd) (w 0x220c440496f80ee 0x25c639b88151103 0x22423dbc8830f6d 0x1e1a4b9c8e309a2))) (q (q (w 0xff411887d51026 0x25de3ac882e92eb 0x220443749798c06 0x25a44bdc7371103) (w 0x1e964b687a492fb 0x12b24b6c4710b25 0x109c256497f880e 0x260e13c863e9303)) (q (w 0x10a420284690015 0x12742024985883a 0x262602b84b2930f 0x1dd24c5c4670965) (w 0x26425a498d8eba 0x264612282d8931f 0x1cda4c9c0230969 0x1d7444649959116)))) (q (q (q (w 0x1dc23bac7750e6e 0x12d24cbc79910ae 0x27425a4999880e 0x267603b89989337) (w 0x152a4cfc4d1112d 0x63c0fc49a18272 0x269614982da9347 0x24e24d3c3350015)) (q (w 0x1e7a4d4c935084e 0xc943bf879f90ee 0xf2c38e49ab8462 0x1a524d6c7390d9a) (w 0x7ea30fc2f70c3e 0xcda4d7c211022a 0xb0439649b1869a 0x19bc34c49b3857e))) (q (q (w 0x26de3378652936b 0x1ae24dcc5710e21 0x19bc32649bb8daa 0x24941ef8900937b) (w 0x27063198708937f 0x206a4e1c39502d5 0x215c3f3481b903a 0x1fa640e87e88fcf)) (q (w 0x2a3d4c7570f51 0x271e0d089c5834a 0x2054400c8831001 0x272e3ad87be9393) (w 0x1db43dcc87f0f71 0x272e4e58808939b 0x2a4e7c73d1249 0x1cda4e8c1970332))))) (q (q (q (q (w 0x11cc48a4887910e 0x16e4232859893a7 0x25962b5896493ab 0x245a4ebc7590f31) (w 0x240dd49d98b9e 0x177449341bb837a 0x176c46d41bd91b2 0x2a0dec1bd0bbe)) (q (w 0x276e0d58927835e 0xeba4eec7a506d9 0x1d6c3d649df8622 0x278e43987f893c3) (w 0x279e29c89e58ede 0x1dba3fac8830fe9 0x27841b749e98f52 0x215c44449eb8ee6))) (q (q (w 0xb743ccc7370f32 0x1e6e3ae879a93db 0x10124f7c9e30fc9 0x155c47e49f18b72) (w 0x21fc43e49f391e6 0x1d6e3ad877293eb 0x1e023b9c5710e19 0x27de11887b110f2)) (q (w 0x1e14193874f0f41 0x27e63e683fc8e9f 0x1d5611887550f11 0x165a3c4c4730b31) (w 0x1b5438649fb81ea 0x27fe2a184b693fb 0x2a500c4f90a91 0x19ec34c4a038142)))) (q (q (q (w 0x280e5018914940b 0x1ada503c0f70015 0x220c3f14a098daa 0x200a505c8150fc7) (w 0x1fde3fb8a0d90fe 0x12d2507c7391245 0x107425a4a11884e 0x285641686009427)) (q (w 0x248a50bc6d50e11 0x1f9c3b84a198e7e 0x1d5e3ab8a149437 0x248a50ac67b0d39) (w 0x25dc3fd4a1d8e82 0x28860978170943f 0xd6c29381df0219 0x12b402d80ac83bf))) (q (q (w 0x279c0fd4a23896a 0x1f9643987e4944b 0x2482513c4730b25 0x1802514c91909ba) (w 0x17b44704a2b8c2a 0x28be2dd81e2945b 0x28c616e899703f5 0xa6c328c6790ca1)) (q (w 0xf8c0f44a3388ce 0x19fc34c4a358b82 0x13bc2a44a37880a 0x9e434f4a398ad6) (w 0x20744454a3b84e6 0x28f63ba81fa9117 0x215251fc44b0d3d 0x18a422848558eb2)))))) (q (q (q (q (q (w 0xafc16586529483 0x21bc441883c9487 0x220e21584b4907b 0xec2522c6130d3d) (w 0x216a523c3d10526 0x1eee3dd8a4990e6 0x1a6a525c6590d39 0xa0c34f4a4d8cb2)) (q (w 0x294621484b4949f 0x294e21480a90969 0x295611982370741 0xb252bc27b0619) (w 0xa0c2284a598852 0x297643786fe94b7 0x297e0a0813d0015 0x1d12530c0290969))) (q (q (w 0xc3bf8a6390ee 0xa3414a8a658462 0x29a62b386fc94cf 0x2162535c6c111c9) (w 0xa4c16f4a6d90fe 0x216443f882a94df 0x29ae53588e690b3 0x1d163a387450005)) (q (w 0x1aba3a3c4730965 0x1e9437f4a718d82 0x21fc3ca4a7386da 0x29d60d885968f2b) (w 0x1f0253bc4070a8d 0xe2c534475d8eba 0x29a612286028f83 0x21ea53cc59d0e35)))) (q (q (q (w 0x1d643d54a7b8f6e 0x17402f86568eb3 0x29fe23884b694fb 0x195a540c4710965) (w 0x2972541c05900b6 0x19bc3274a5d8c2a 0x2a1e35f872a950b 0x2a2635f83c70e5d)) (q (w 0x27c2545c66f0e55 0x2a362c989f18b6a 0x1baa547c41d0959 0x19645434a918a42) (w 0x1afc3974a878d56 0x165a54ac59d1527 0x215c4214a978366 0x1caa3dec7bd1533))) (q (q (w 0x20ba54dc73106ba 0xc741d747598eb2 0x2a761498646905f 0x1ef632387bd0761) (w 0x1e9c54fc87f107d 0x2a8e20f84b49543 0x1cc2552c5ed0c91 0x21cc4204aa78cb2)) (q (w 0x1aac321885b90b6 0x2aae3ae83ac9553 0x20fa556c6290d31 0x9141b447958f2a) (w 0x2abe179869e907f 0x1fb2558c5250e61 0x2ace3e687ed90ee 0x166a3efc8770fbd))))) (q (q (q (q (w 0x196c3904ab588e2 0x166407c8926956f 0xe2c4914ab98b26 0x2af625a89149577) (w 0x174c55fc3f111ad 0x2b0e20e854a9583 0x166a562c4c7123d 0x21cc4164ac789ee)) (q (w 0x2b262e988d690e7 0x1532565c3d11185 0x1012566c0270056 0x276c2cd4acf8a3e) (w 0x17342e9891911ae 0x12ca566c9d9159a 0x29c5014ad18156 0x13e42598a03922a))) (q (q (w 0x174c48c891511ae 0x276456685cd0ba2 0x98c1f98ac8959b 0xac56089d9084e) (w 0x2b062e8891484c7 0x11142a4426384c6 0x2b2256ac43115a7 0x246427c854d027a)) (q (w 0x2c13189d90b9a 0x17444e989189593 0x98c25a49d38b9a 0x2b344e98ac884c7) (w 0x2b2401182629593 0x9fc31e42639582 0x2462564c6990d3a 0x2b5e2328acd8b9a)))) (q (q (q (w 0x2b6656084711599 0x235a56bcad71581 0x153421485d313b6 0x11f423f859113b2) (w 0x2b5e56c805f15ae 0x2c56cc4290a99 0x152c2268a5895b7 0x13e44c284050016)) (q (w 0x2616232847309d6 0x2966202851f0b2d 0x26142a68549088a 0x24542328ad704c6) (w 0x111420242638ba2 0x2b3413189d8930b 0x235c27c8a0284c7 0x2b5e2e685d31232))) (q (q (w 0x127c25589d90a9a 0x12442cb426384c6 0x98e1318ac095bb 0x2402560c6571239) (w 0x280c2574adf8526 0x174c27c891511ae 0x98c4ec854d0ba2 0x245413184ac95c3)) (q (w 0x2b8657089190bae 0x1bb2571c5190809 0x2b96384871106b2 0x12ca573c3f111dd) (w 0x2b5c2cd42018402 0x235c21489db0966 0x173448c82630ba6 0x276457085d1122a))))))) (q (q (q (q (q (q (w 0x274c05089fe84c7 0x24542e988d714be 0x6bc2cd82630ba2 0x174c46b8a5f13a6) (w 0x17b448e426384c6 0x190a4e9c91b0ba3 0x1d641b64a87950e 0x2b8635f870895af)) (q (w 0x2b32574c34d073d 0xa0c31d426384c6 0x191a566c7090e1a 0x81425a4aeb9532) (w 0x98e13189d895db 0x1f324ecc9d705b5 0x1f361fe800314c6 0x298e189831b14c9))) (q (q (w 0x1caa577c3c70e61 0xe42024af18a42 0x171c20185c88073 0x172602f84b68b8f) (w 0x1662579c4f70a91 0x268257ac5b908d6 0x149435a49a192ca 0x2be6278859715ef)) (q (w 0x1c3257dc4710959 0x153257ec7090506 0x1d3c1184ad395a6 0x2b7656e859a8e9f) (w 0x2bfe2ee811703ed 0x1db2580c3310d79 0x220437e4b0390fe 0x2c1636088818e6e)))) (q (q (q (w 0x22124b8c9710bd5 0x1cdc2c18b07941a 0x173439e85a31613 0x115422d87cc9617) (w 0x27364e683b0961b 0x165c2c9805f08f9 0xdac4f481fa961f 0x2c4e16582389623)) (q (w 0x1c3457e872b06aa 0x2c5e24b8686962b 0x2c6632483ab0d61 0x2c6e2a185410a55) (w 0x2c7630986bf0df1 0xf258fc65b0c85 0xa04590c01f0892 0x2c96313869e9647))) (q (q (w 0x2574401cb031005 0x1f32581c18f0b0e 0x161a593c4df09aa 0x2c5a594c45902fe) (w 0x2c5e34f8699058e 0x2cae404881d1329 0x160c4218857100d 0x7da421c4590c92)) (q (w 0x15644f3485782fa 0x11ea57fcaff022e 0xf2596c40509d6 0x2cbe06a80d10036) (w 0x161a598c4270a99 0x17c4c44b338b46 0x16144e485ea9313 0x1aac40e885e966b))))) (q (q (q (q (w 0xa0401d4b379012 0x1d4c3e487e09673 0x193259dc00308c2 0x2cfe2338b3d8cea) (w 0xdaa4f0c9e10ff9 0x19cc11c4b4193d2 0x1fe44b385ea9687 0x12c603b84b08ff3)) (q (w 0x4944b3c9e703ed 0x2d16032806293cf 0x2d1e129862b0c11 0x2d263eb84bd07f9) (w 0x97a5a5c0650199 0x222c3fe4b4d84e6 0x2d3e29c888b8e6e 0x1cda5a8c77512b9))) (q (q (w 0x16c44b84b53910a 0x2d5e2d1897096ab 0x1cdc43e887f1109 0xff243fc71b10fb) (w 0xbc0b547d78fae 0x2d6643d871c910b 0x1ad25adc0930965 0x20743fe4b5d8dae)) (q (w 0x2d3e0928b4e96bf 0x2232444c8890e6d 0x1cdc1d98b618eba 0x2d9623a800a96c7) (w 0x22343d7c7cb0f5d 0xe2c5b3c73706d6 0xa42a44b698232 0x942564b6b8a8a)))) (q (q (q (w 0xf441d74b6d8966 0x2dc63d7836e96df 0x2dce5b584310a89 0x2dd62568b6d0865) (w 0x1b425bbc18f16c5 0x4940fb4b798692 0x2df630a85fc96f7 0x206640c89e30a6d)) (q (w 0x18bc30482750e21 0x2e061b886b696ff 0x2e0e31782530c11 0x2e1636c83290d6d) (w 0xff258acb150e5d 0x13241fe47d18fa2 0x1b3c43388510fa6 0x1824015842e970f))) (q (q (w 0x10ac3084b898c0e 0x18425c6c2551717 0x1c224c1c6071306 0x264c3084b8f8c4e) (w 0x1b5439549938856 0x2e4e4ad86529723 0x2dd25cac18f0765 0x63c2c34b9788ce)) (q (w 0x1014233864c9733 0x153409d857a9737 0x1f541fe4b9d8a8a 0x2e7e35f86b48fab) (w 0x1ad435e83530ddd 0x25ee4bd86fe9743 0x17f4301826b0c49 0x2e9631a82389747)))))) (q (q (q (q (q (w 0xff25d3c2bd0d39 0x15cc3864ab39566 0x2eae30986989753 0x166a404c81d1011) (w 0x2d8439b4bad836a 0x2e9e5d3865296c3 0x20c45d7c6130bf9 0x1ff63fe881d0d32)) (q (w 0x14aa5d8c12506d5 0x2d841d74bb38212 0x2ed62da872a96c3 0x193c326806108f5) (w 0x2e4e23a8b92976f 0x16123f2c7e51059 0x1a6a416c737160e 0xafc1534b078c26))) (q (q (w 0x2eee21385449773 0x25a25dec6270d31 0x174c4d749698e7e 0x28e60978a38935f) (w 0x290251ac0731469 0x1d043e04a41883e 0x25762ec895c8f83 0x187a599c5cd1665)) (q (w 0x17345ab461f8e7e 0x2bfe2e98afe96af 0xa59ac5cd1669 0x1d4c00147518ea2) (w 0x1d263a480028ea7 0xa3a5c74b0005 0x1dfc11840038e9a 0x1dfe3c082308e9b)))) (q (q (q (w 0x8c23c0c7830461 0x1e1c11847838f0a 0x1e163e783fc8463 0x1cda1fec7d307f9) (w 0x20743b44737911a 0x1d963e587648ed3 0x1f623c3c8771041 0x21dc3c847cb90ee)) (q (w 0x1d2643c87488f23 0x1e123bfc8790efd 0x21b4411478590f2 0x1f4e43688648f9f) (w 0x1e023a5c86d0e95 0x21b43e8478190da 0x1f6642888248fa3 0x1e0a001c8510005))) (q (q (w 0x21441fe478390a2 0x1df6409877c87fb 0x20423f8c8130fe1 0x204c3a848119026) (w 0x1f5640987d48ea3 0x1d4a3c7c7c90f1d 0x17745bd47538f92 0x204e2ec8b028f93)) (q (w 0x2bfa40ec73d16ad 0x17745a748218422 0x2c21685009047 0x18f434f482581f6) (w 0x214634382c70466 0x6145b748659592 0x21de1b989b090db 0x1ada43cc4910965))))) (q (q (q (q (w 0x1a72446c50101f6 0x19ec5644aff892e 0x186c30e89749607 0x2d5e3a887a2969f) (w 0x2bda5b7c46516e9 0x146c35e4af78a32 0x286c0fc4b7b8d6e 0x16c23f4bbf8952)) (q (w 0x2f0e25a84ad1783 0x1a6434f82c70d0d 0x1cbc1658684978b 0x48c08e8752978f) (w 0x12ca5e5c1fb1793 0x1b5c5c74bcd88a6 0x104420487cc979f 0x2f463a988288813))) (q (q (w 0x7da5e9c0590555 0x134c35c47758eea 0xc4426986bc97ab 0x29ee53d83b097af) (w 0x190a5ecc627162d 0x124c3984bdb953e 0x2f7e09d854897bb 0x2f860bb84d30b2d)) (q (w 0x138c5864be38a6e 0x2f9e43e871e97cb 0x20c25f4c6590e35 0x17f42c18beb9012) (w 0x12a25f6c459081e 0x10cc25a4bef8fce 0x11fc5f8c05b000a 0x16125facb7517e7)))) (q (q (q (w 0x2fde38f886d0d4e 0x195c5fcc2c10d11 0x46429b4bfb8c9a 0x2ffe3ea883897fb) (w 0x19ac600c7d51099 0x2f442f74c038576 0x190c54c87fa980b 0x116420785ed0a6a)) (q (w 0x16c0054c0789ba 0x25a441e8b1e9813 0x2a41ec6c10bda 0x17c0054c0b81e2) (w 0x26245b6800a981b 0x19944ba4c0f8b22 0xd5411c49758cce 0x1d4c3ee84189823))) (q (q (w 0x2f1e5e3872a9827 0x1b843954c158dc2 0x134c2298592982f 0x306e2388bfa9833) (w 0x2fda60ec4d30a91 0x16125fbc5a9030a 0x1cc260fc17f0b52 0xd743754c2186ba)) (q (w 0x201652488049847 0x42a59bcb370b05 0x30960f581e701d6 0x1cc2613c0250a99) (w 0x1932611c72b1846 0x30ae5db8c298922 0x30b636d84ed0d69 0x139a617c62b0d31)))))))) (q (q (q (q (q (q (q (w 0x116458444e79566 0x30c613886209613 0x1012619c1350a91 0x1cc461ac5bf0b82) (w 0x1a741618730986f 0x1b6c2768bb29873 0x213e3aa884e9877 0x1ad2578c51f15e1)) (q (w 0xc2411c4c3d8a2e 0x31065788c22987f 0x310e20384d30a89 0x152c2a280f50a09) (w 0x181a623c423188b 0x312e2118c498c52 0x1522626c0870ea5 0x7fc2a44c4f821e))) (q (q (w 0x3146211860683ff 0x152a629c4470d31 0x108c2a54c55826a 0x14e400784a898af) (w 0xffc5db4c598822 0x1be45bc86fe98b7 0x317609d854a96f3 0x1ada62fc4230c1d)) (q (w 0x19ec5874c618dba 0x3842744c638cde 0x1662274c5350a72 0x1bf2632c1a508ee) (w 0x2a618c6f91862 0x203c2d94c678342 0x209c2f7480f8fa2 0x19c4235864c98d3)))) (q (q (q (w 0x166427c89c498d7 0x125406649c58b26 0x31be11180cc98db 0x1012638c4f90015) (w 0x12143214c739896 0x1d5441d4485891e 0x31de27b86b498eb 0x183a63cc7230d31)) (q (w 0x108c3148ad306fa 0x31ee57b8ba086fb 0x182263ec035050d 0x1cc263fc611088e) (w 0x20642f543b98772 0x32061ae86ee9033 0x1512641c42d0a95 0x112c4da4c8598a6))) (q (q (w 0x32163378c85190f 0x322636e832d0d6d 0x4e4645c12f0015 0x323e07f80fc991b) (w 0x32462cc80f90a05 0x14d2649c40f0a69 0x10046234c9589a6 0x29363098a4c988f)) (q (w 0x18a45e24c9785e6 0x43c60e4c9987fe 0x327622985989937 0x166264fc67b1845) (w 0x140c00480f908fa 0x3a40864ca1961e 0x8e2074c17302ea 0x16dc2024ca387ba))))) (q (q (q (q (w 0x125c5fc4ca58b76 0x320a5fcc64d0cae 0x19bc5de4ca78282 0x32ae015825a9953) (w 0x2a1a656c67b0e55 0x165c2cc84d308a6 0x18246558606950f 0xe042a7870c9957)) (q (w 0x1c441ba8caa995f 0x10121bac60916fe 0x47429d4cb188d6 0x19c43264cb389c2) (w 0x32de3198404996b 0x32e62b685690809 0x195c33c805d054d 0x18b430346798c9a))) (q (q (w 0x31463168c509977 0x2e2265ec1451905 0x101265fc607088a 0x2b92660c5750ae6) (w 0x330e3138b8f0a4a 0x3316200863315c9 0x1cc2648cc910b25 0x1012663c6771486)) (q (w 0x6842cb4cc98cea 0xdd631383749997 0x33361c0831106fd 0x189c65f8a051971) (w 0x1b8c1c9870a940b 0x1e363a8878c999f 0x1cba59ec46b1679 0x334e3718cd187b2)))) (q (q (q (w 0x33564438a490d55 0x180266bc27b0d3d 0x336e3848cd98c26 0x1cc266ec35d0dd9) (w 0x338633b8cdf87c6 0x1c42671c3970e21 0x19bc31a869b04f6 0x339e01a817299cb)) (q (w 0xc32674c6e30471 0x8d43764ceb857a 0xf8c11c4ced8c76 0x13645f24cef87c2) (w 0x324e26e8c9297cb 0x13f435e488b9116 0x33ce18486a099e3 0x164a67ac2cb0e5d))) (q (q (w 0x2e4267bc4970926 0x33dc65c4cf98b72 0xcb435c4cfb89ee 0x33ec67c4cfd8db2) (w 0x1bc0654cf99972 0x1cb41ef85c48197 0x1cb267dc6d51722 0x19ec5c84cff8cfa)) (q (w 0x13c44f88d01880a 0x223644686b49a07 0x25fa682c4670959 0xf445fb4d0788a6) (w 0x342622984ac97ef 0x200429a8d070b05 0x100c6484d078fea 0x181a685cc1b17f2)))))) (q (q (q (q (q (w 0x11145ba4d0d884e 0x145c4b64d0f895a 0x344e23289809a23 0x101268ac4651921) (w 0xb041534d1788ce 0x101c2f685fc9a33 0x10a44b1854a9a37 0x34763708acc92c7)) (q (w 0x100468e4d1f880a 0x348604984b69a3b 0x2a691c51b0809 0x349e04c8d258126) (w 0x11864fc87df08c1 0x1aac35883450da5 0x1f7e184869c868b 0x2ff2694c4730959))) (q (q (w 0x30542024bfd8ab2 0x34562018d14982b 0x305e4f88c170809 0x26044b18c090969) (w 0x11c46854c09884e 0x34ae65285989a17 0x34b636483150d59 0x14dc29a80170831)) (q (w 0x302407a854a8833 0x3112604cbbb084e 0x195a697c401083a 0x34ce23a8d3192b6) (w 0x12b2688c51f1a21 0x11c44c04d35883e 0x32d62338cb49a6f 0x25b42cc80f9181d)))) (q (q (q (w 0x40407e4c0f88e2 0x34e6360871e8203 0x171269dc7850fb5 0x9042ff4d3d8802) (w 0x4940fd42418c3a 0x341e26e8d069a7f 0x96a6a0c4070bf9 0x21a43674d438046)) (q (w 0x1dc25a4d458faa 0x35262488ace9a8f 0x183a5cfc4d3173d 0x20242c34d4b8c26) (w 0x134c5854d4d932a 0xd2c2878d449a9f 0x354e23a84b29aa3 0x15226aacd270016))) (q (q (w 0x2d726abc4fb027e 0x354438d4d5989da 0x124c34c4d518e42 0x35763138d0c9ab7) (w 0x357e20286331789 0x2e5a6b0c4fb0a91 0x2bc42024b9787fe 0x1cb26b1c66f190e)) (q (w 0x19f46b2c69d0586 0x26045e084b49acf 0x100c2bb4bc1884e 0x4944ae4d6987fe) (w 0x35b622585769ad7 0x2f0a61ec5211879 0x21426b7c3ff083a 0x214656484b30926))))) (q (q (q (q (w 0x2f126b8c34f066d 0x114c25b4d5b9ab6 0x35d635f86b89ae7 0x2b8a6bbc66f0d39) (w 0x1e841914ae38922 0x1e863ea88688647 0x11942fe86131789 0x35e625a84b3080e)) (q (w 0x12da6bdc59d181d 0xa5c3244d7d8856 0x360612c8b8a9aff 0x14126c1c4fd1995) (w 0x3c45984d858a2e 0x112c4c14d8781f2 0x2d7c42f4d898c0e 0x327e2018c9e90bf))) (q (q (w 0x362e317839d0e21 0x182265dc41f1975 0x363e3158d8d9476 0x1c2a6c8c27304b5) (w 0x12d26c9c62f072e 0x137429b4d958842 0x36664b28c549b2f 0x14d26cdc197040d)) (q (w 0x1d7c52e4d9d89ba 0x10744b18a2294bb 0x272e4e583b09b3f 0xffc2228c871785) (w 0x368e39187089b43 0x1c326d2c6330d32 0x4545884da78dc6 0x36ae36e872c9b53)))) (q (q (q (w 0x1a626d6c75d0761 0x17f26d7c405092e 0x1c0439547598eb2 0x2c3a6d8c67b0d32) (w 0x1cb26d9c4050a2e 0x14843764db5858e 0x112c13f863e9b6f 0x1b3436589749b73)) (q (w 0x36ee0c2858492eb 0x36f601380f50015 0x224a6dfc4290a95 0x130c4784dc189a2) (w 0x37162b3881c9b87 0x23ea6e3c3d10e41 0x370447d4dc39b86 0x61c0c587529b83))) (q (q (w 0x6240c687509b93 0x3736245866c9b97 0x1c426e7c46712c1 0x2c8e5908b23050a) (w 0x364601182e71b21 0x1a72258c4530961 0x189c3034dd185d2 0x375605184b69ba7)) (q (w 0x1a726ebc5170a01 0x2cea6ecc65305c2 0x3e42c94ddb808e 0xcbc35d4ddd8b32) (w 0x377e1f0872e8d77 0x1822512c1171449 0x27242c14de1849e 0x1fdc29a4de38bd6))))))) (q (q (q (q (q (q (w 0x1e845bc47f78b12 0x34413e8b208f43 0x3ac0f54b21819a 0x113c5974de583ce) (w 0x1cc26f3c0d5050a 0x9826f4c2c3058e 0x112c202426184f2 0x37b661e8cbf1bd7)) (q (w 0x37be19686d90d6d 0x291a6f8c2c30d39 0x17640fc4df3830a 0x107c2024df582fe) (w 0x22fa6fcc9d51bef 0x2b42594dfb842e 0x10a404c84ae9bfb 0x263e214898e9bff))) (q (q (w 0x2a700c9f10b2d 0x33b45664e0381e6 0x21643554ced95ca 0x1c3e35f870e9c0b) (w 0x381e2a28dbd0a95 0x1a1a704c3010d39 0xd4c19b4e0b8582 0x383e35e86b51c1b)) (q (w 0x10c2708c6630e39 0x2b542a64e13888a 0x385627b86bc95ab 0x13dc35a83530d79) (w 0x385c19b86bc9c2f 0x2b7452c4e1989ee 0x184413c825a94b3 0x124c2594e1b8c0e)))) (q (q (q (w 0x387e07f816e9c3b 0x10a456c85170a95 0x388e05388829c43 0x29662a48ad314b1) (w 0x346632b8d190c99 0x183a712c7950c8d 0x109c3084e278896 0x38ae224816c9c53)) (q (w 0x10124ffc9ff0b35 0x109c70d4e2d8846 0x38c626986b09c5f 0x38ce123823f14c9) (w 0x1cbc39684970b89 0x38de2f686aa9c6b 0x1aba3ddc7bb0d5d 0x1e443a64e39863a))) (q (q (w 0x34ee69d84168f23 0x1aba4ffc47313fd 0x1e6c16c4e3b94da 0x38fe18e83689c7b) (w 0x152a720c53d0969 0x3372721c44b088e 0x947094cdd8e4e 0x1842709c54d0a92)) (q (w 0x1662722c023004a 0x191a723c19d0b7a 0x14642814aa7954e 0x10142788e009c93) (w 0x2f1422384b49c97 0x39363138608978b 0x393e18983cb0759 0x1c22728c41f1c4d))))) (q (q (q (q (w 0x111c2194baf975e 0x395622284329ca7 0x8e272bc6330d31 0xd341df864f0cee) (w 0x39663868afd1362 0x1cbc2c58cb91119 0x1adc1df83b50cae 0x1c2a72dc6d50d6a)) (q (w 0x396c72ec9b11bd6 0x1adc35a80fb1cb2 0xeec19b4e5b8daa 0x1cb4248834f0caa) (w 0x396a1ddc6750e56 0x3ec1dd8e59187a 0xeee36a86b70d6a 0x8cc13d869f0d11))) (q (q (w 0x1014225870b073e 0xefc6f7864f1982 0x1ad407d83bb1cba 0x195a32acc3d0d6e) (w 0x225272cc64f0926 0x2d8a72dc903098e 0x247c72d89250e76 0x386c29e842e9cb7)) (q (w 0x397600282a31a66 0x6f414483111cb5 0x7c0678b6d085a 0x16640bb8e4505c2) (w 0x2c12b8611104a 0xcdc11b82a707e6 0x18ec72e80fb077e 0x125c249849b0ce2)))) (q (q (q (w 0xefc19b823507fe 0x18ea0dec0fb1cb2 0xb84175869d0c22 0x11bc44682a70a7a) (w 0x1c2c0de864d08d6 0xcdc4d88235046e 0x19541ff8e59077e 0x1adc35a80fb0776)) (q (w 0x130c48a41bd987a 0x1f404588908cab 0x236403c889880fb 0x130c44c407d80fa) (w 0x22c51e482589a2 0x396e261891e9133 0x35272ec1250a6d 0x195448f4e5f80e2))) (q (q (w 0x235c10988969cc3 0x399626188d89cc7 0x231241fc83f11d1 0x399e48188d902fa) (w 0x193a734c5b10bd5 0x10bc70d4e6b8ce6 0x2a736c47b000a 0xfac73684751326)) (q (w 0x2b342028d5909e2 0xa7c32b8e591cd6 0x1c341a682391362 0x1ad407d81bd15fa) (w 0x399447149938d6e 0x82406a8e629ccb 0x223460d8e609cdb 0x2096412891e9837)))))) (q (q (q (q (q (w 0xe7c0af80d51b3e 0x113c1f683eb1c86 0xb1c4c984011836 0xeec72c864f059a) (w 0x8e44d8829f1cd6 0x1c2457e870d069a 0x1adc35a80fb037a 0x264e5558736837b)) (q (w 0x2aae48a808b11ad 0x240c60dc4c51129 0x163428c85049b3f 0x39c622c89189cdf) (w 0x225c739c4c51229 0x6a40d6800a9ceb 0x39de26288968353 0x245a217cc7f085d))) (q (q (w 0x247a73cc91b081e 0x101c3084e7b89a2 0x39fe28c85009cfb 0x1caa558cab10dd5) (w 0x19dc3274cf599ea 0x1ba2741c29b1d03 0x169446846e99562 0x130c49e48d18b46)) (q (w 0x159c451493d9252 0x159c45848a3919e 0x390c31e48cf927e 0x3a16337869a9563) (w 0x3a1e3aa88290be1 0x201a744c4fb15a9 0x201e2c1840717de 0x2b1644b8ac51405)))) (q (q (q (w 0x234446385b11281 0x2fbe36a872c91a3 0x23da3fcc7f91b2d 0x11545934e8b8bda) (w 0x125c3424e8d88b6 0x3a3e30986088d0b 0x225a748c03501a5 0x1afc5ea4e7b9cf6)) (q (w 0x1cb4342872e97ab 0x15245b581468d0b 0x3a5616082389d27 0x1ada74bc29b1cd5) (w 0x1a5274cc359069a 0x18dc6c64e9b8c2a 0x3a7601b816c9b1b 0x30863378c211515))) (q (q (w 0x6da34dc6270d35 0xf643964e9f80be 0x18d466b4ea18dc6 0x335e66b87109d47) (w 0x1caa752c66f0e59 0x11642c34ea78dc6 0x3aae0d385969d53 0x17f23f2c7e50bf9)) (q (w 0x1c2184e059c0a 0x375a756c505188a 0x2e040de4eaf9972 0x3ac614986449703) (w 0x181a759c5a311b9 0x182275ac44b088a 0x18fc6554eb78c5e 0x8e275cc2330536))))) (q (q (q (q (w 0x13ec0054ebb8586 0x1adc19481bc9d7b 0x19c431484049d7f 0x1e7e3cf874c9d83) (w 0x1012761c59d0e61 0x17c0e04ec58c5a 0x30d41f187349d8f 0x17b44bc88889d93)) (q (w 0x35360c28d4c92f3 0x22ee2ab85591175 0xcf2765c567115d 0x3b361a986b301f6) (w 0x21662fe88590d61 0x24de45d8ecb126d 0x3b2e2a2844716e5 0x236a767c4c3116d))) (q (q (w 0xde47064ed18276 0x13b42a486b501e6 0x2f121bccb7b187a 0x11fc2594bc587fe) (w 0x1a7a769c3ff1c1b 0x111c3884ed58c6a 0xfc446a4ed78a8a 0x15403a4ed987d2)) (q (w 0x3b7608381749db7 0x1d4a478c08b11e1 0x101276fc7d700fe 0xe6c76e46e78dce) (w 0x113c0ba4ee19982 0x15e2771c63d0896 0x3372772c3ff0806 0x3e47374cdd8a4a)))) (q (q (q (w 0x2ed636d8bb49cdf 0x34e25ccc5d91731 0x1cec55b4d398e72 0x39762ee8e5c956f) (w 0x2ca26cbc5d51b2d 0x15ac61d4b298bae 0x307e2ec8c1e9877 0x324a4d1c5d91345)) (q (w 0x17746594c938bae 0x34fe2ee8d3e9967 0x222a76bc56d1dad 0x7b4736488b8bae) (w 0x25f639f897c9cdb 0x210a582c7391609 0x176c62c48438bae 0x2dbe1ff8b6e98b3))) (q (q (w 0x28923fbc5d50fed 0x17745e54a258bba 0x2fb62ed8bec9797 0x2c605880050165) (w 0x2ff2059c5bf1875 0x17546ce45cf8b9e 0x30ee2b68d2e97fb 0x301a584c5d71611)) (q (w 0x17546834c078bb6 0x2dec37786b69a0f 0x309e0108c269a5f 0x6de0028007036d) (w 0x165a6cec47112c1 0x17b42ff4ee78b3a 0xac30282609dd3 0x1a1e1ff868684c3))))))))) (q (q (q (q (q (q (q (q (w 0x17ca775c40f0c01 0x103c4a54eed9052 0x10c42a54eef9266 0x1a1e343863c9de3) (w 0x230a779c0610965 0x31fc31f4215842a 0x34242c44ef58c12 0x1dfc3d8838c9a13)) (q (w 0x193403082a69def 0x10345934ef98c9e 0x3bf61ae870a9df7 0x3bfe05480a30015) (w 0x3c063278e590d11 0x1622217c42f0c21 0x11643244f0388b2 0x3c1e2388b6c9e0b))) (q (q (w 0x1522784c67d0d39 0x3c40dc4f0b8a36 0x3c36227803c8373 0x33a03ac49b00e9) (w 0x3b444524f0f813e 0x19f43748cfe9da3 0x3c4e28d86ec9e23 0x33b278ac6c111f9)) (q (w 0xb8c2594ced8a4a 0x3c5e30a86fa85c7 0x2daa6bec0a91af9 0x44c3a94f1989ee) (w 0x3c760d385989e37 0x2eb25efc4d317bd 0x1ba43964bad88ee 0x15342228ace8dd3)))) (q (q (q (w 0x12ec3eb4f1f8a92 0x1b8428f870c8977 0x217e42f86ae9e43 0x1a7a791c4dd17d9) (w 0x134c77346878d0e 0x1ce443e8d389dcf 0x16145ea871e90fb 0x1d7c404887b17ab)) (q (w 0x18ac34f4f25932a 0x1c2c6db87109e4f 0x157408c8a729b6f 0xc741b54a738716) (w 0x26543f484a89e53 0x1740308ac69e57 0x3cbe1cf870c9e5b 0x5dc26987bb0765))) (q (q (w 0x231a3ddc5990b26 0x7e44d18f3182fa 0x3c8e2f68f229e67 0x38961498e251349) (w 0x914321879505b9 0x243c47689090bda 0x216c35647959c4a 0x216e18e85ed1d62)) (q (w 0x232a487c6271955 0xeb41d7829302fa 0x3cd6799876d0f72 0x1ef279bc6d50e15) (w 0x63c79847bd8526 0x3ce6381872c9e63 0x9147588aa106d1 0x2ffa550c31d0bda))))) (q (q (q (q (w 0x9bc31284870a1a 0x192435886ad0876 0x2a8416c85ff0c06 0x25dc4eb85ed0526) (w 0x1e9c53687ab1532 0x2a86122831d06d2 0x22be0928115115d 0x22a43a0856712e1)) (q (w 0x63c45f4f3b84c6 0x45c4824f3d830a 0x23ca79fc8a911aa 0x229e45788a7022e) (w 0x268a457ca0d1651 0x191a479c2db132e 0x1e44794b2988a6 0x38f671e873691e7))) (q (q (w 0x13dc52c4f41848a 0x3d1624487cc9e87 0x3d1e223844b12b1 0x2b747a38af70809) (w 0x2efa7a4c4f70b2e 0x1cec4444bbf8bbe 0x103c04584a89e97 0x3d3e092836c9e9b)) (q (w 0x3a027a8ce030a91 0xc6c1b74e81853e 0x9a41a482309ea7 0xe6c1c981469eab) (w 0x28727abc009000a 0x307a7acc9cf0dc6 0x1c42e14c1f9006 0x33027adc1e503c2)))) (q (q (q (w 0x3d763888bbd0ce2 0x247a71cc4dd1c71 0x9144a142f985f2 0x3d7e16e89a511f2) (w 0xcda7b0c65b1d61 0x9f41874f638012 0x161a7b2c0d1019a 0xb1c06849cb9396)) (q (w 0x16740f34f67859a 0x63c03c81f89ed3 0x23ce14988f29ed7 0x3c027b6c5ab0fa9) (w 0x16ac3eb4f6f855e 0x16bc7b64f718b5e 0x3dce41385f09edb 0x92a5c5c2571715))) (q (q (w 0xa2c3aa4f75802a 0xe241c287549eef 0x3dee2298b989ef3 0x2a027bec06503c1) (w 0x11cc5ad4f7f80ee 0x3e0e27e8a969f03 0x2f327c2c0991105 0x2a643224f8780ee)) (q (w 0x3e2e2388ddc9f13 0x36f27c6ce45085d 0x62c3a24f8f88e6 0x3e4e313870a9f23) (w 0x3d2a7cac24f1d6d 0x1cda7cbc65b1f12 0x119c3294dad9b5a 0x194a7cdc6711f33)))))) (q (q (q (q (q (w 0x12ca7cec67108d6 0x2dec2804f9f85d2 0x28345ea4fa18d7a 0x18a434f4bd593ea) (w 0x3e9609087449f47 0x364007843d0f99 0x1c7c24680410a2a 0x7240fc81f70bd6)) (q (w 0x1d6c40d887b0396 0xebc3df87b70ed2 0x174c1e8817d0b62 0x18ac74240418e7a) (w 0x72631b869e81b3 0x1a720e5c0ff0295 0x16946dd448d8e52 0x1da628686d28a2b))) (q (q (w 0xd4e1a783530e5d 0x2a2a3dfc6330d3d 0x148c0f54e858d7e 0x3ea636a872e9f4f) (w 0x3c5a7d5c3cd0e99 0x18e43894f178e7e 0x11c46988d189f5b 0x3ebe2038cd89a63)) (q (w 0x17fc301843b0c49 0x3ece52286009f63 0x1a7451f84970809 0xe2411e83689f6b) (w 0xb7c0fa836e9f6f 0x3e460c38f909f73 0x90c11e8fbb8e9a 0xeb47278fb9079e)))) (q (q (q (w 0x1d743d7879b16c6 0xe245324fbd8e6e 0x3e9608d8fa49f7f 0x264a7e0c5f30bfd) (w 0x1e1c2f749938526 0x19ec2024fc38e9a 0x1ab43b486b09f8b 0x17bc36286ac8ed3)) (q (w 0xb727e3c8270462 0x27c43974fc985e6 0x21403f87509f97 0x3f3e14582d89f9b) (w 0x1cba7e8c0fb066d 0x10fc3114fd38db6 0x188e15b82bb0d2a 0x3ed246dc8a711b5))) (q (q (w 0x63c5ea4fb58a3e 0x277e0c789df0b46 0x1a727eac4591731 0xb1c3294fd7860e) (w 0x19fc65b4fd9857a 0xeb233fc69d0d3e 0x1bc0684fdb8526 0x3f7e04e84b29fbb)) (q (w 0x3f861ac83550e59 0x305a7f1c5ed0d61 0xf1c39a4fe598d6 0x112c61a4fe78b3a) (w 0x3fa64fe8f371f52 0x1b8c31d844b0e19 0x9fc4da4feb999e 0x3fbe1948c609fdb))))) (q (q (q (q (w 0x2ef2427c84f0cd9 0x1b8c3424ff18cfa 0x30de5568c369fe7 0xe6431685750e21) (w 0x2d4c54f86489feb 0x20ec7d84ff78bda 0x3fee04589a29ff3 0x2a72678c33319e1)) (q (w 0x36845f94a9d88b2 0x3ffe7c386469ffb 0x2462800c3911db9 0x40164929003903a) (w 0x24fa5abcb57064d 0x183a4abc9570b46 0x1d9c0ca5007880e 0x134c72e41958e96))) (q (q (w 0x2d5e0718b568ecf 0x2d060928b410f91 0x1c7a804c05303d1 0x130c4a6500b8b46) (w 0x403e2078a68a01b 0x2c92808c30b1da9 0x18e43885013860e 0xb0c34d5015880a)) (q (w 0x2aac51e50178596 0xea80cc8d711d2 0x112c2bc501b889e 0x4076386870b0a3e) (w 0x234a5f3c5a317cd 0x3b3c45648f191e2 0x2aee55d88aa9d9f 0x14b445381191149)))) (q (q (q (w 0x39ae14f8e6aa03f 0x1c32810c08b03f5 0x2232811c6e30736 0x19d47cc50258daa) (w 0x202429785849f33 0x40a61848f08a04f 0x3b7a4f6c24513d9 0x138c2848483010a)) (q (w 0x26342c285871bea 0x1cdc4b88a0d087a 0x3b7e0bf85a516a6 0xc24815c30b0471) (w 0x40be2038bfca05b 0x25c44ca90270ee9 0x2d7c2bf8536a04f 0x40c64ca89710eea))) (q (q (w 0x40ce122840f12f1 0x2bba81ac6350d31 0xc2c06c4aef8b3a 0x3ace75988e6a06f) (w 0x212281cc4a31665 0x63c813503b8e8a 0x40f61888b60a04f 0x1c4281fc5e10b09)) (q (w 0x49447a50418c4e 0x1d6c6fa4935926a 0x1c7c2458c02a087 0x13343eb4c038e36) (w 0xc247ee50458b3e 0x411e03880cc9fbb 0x161a824c27f01a5 0x2d4c506904b8906))))))) (q (q (q (q (q (q (w 0x19ec7b2504d8b42 0x414603780cca09f 0x79a0e7c1cf0199 0x24c066505380de) (w 0xd4066505580ca 0x416602c80cca0af 0x416e00280070381 0x414a82ec07103c5)) (q (w 0xbcc06a505387c6 0x12746f28ec6a0bf 0x16dc08481e2a0c3 0x4196083816aa0c7) (w 0x3f02833c27301a5 0xe546734fc18f0e 0x19dc1f18bee99cf 0x41ae2418462a0d3))) (q (q (w 0x3c9a836c4bd1ee1 0x4743ba4f278616 0x41be0428fcd1b96 0xb3a0e4c30b0391) (w 0xb3e037829f0ce6 0x2d82830d06103cd 0x147c0b65071863a 0x41d6261890ca0e7)) (q (w 0x2f962c38be50b09 0x41de1cd86d90e19 0x191a775c2451dd5 0x41d44814a4b9496) (w 0xe74317870aa0eb 0x41ee084816ea0f3 0x1374358507d8ae6 0x1dc068507f863a)))) (q (q (q (w 0xc2444f508185e6 0xf9c16481e2913f 0x42161618f08a107 0x1ad435b80fb1361) (w 0x19c18480d0a10f 0x64c3a84067811e 0x422e33d8bbca113 0x230a844c1912111)) (q (w 0x19d45cd49bf937e 0x347480a508d880a 0x27de4fb838ea02b 0x1f5a847c4d70f99) (w 0x2140fa8753209a 0xa4c5bb509180fe 0xcc618883311202 0x2dde29b8efb0a71))) (q (q (w 0x1f5c5bcc61b16f1 0x41bc3a9859f10d2 0x7cc08e881d12e2 0x155c042807f16ee) (w 0x221c4f1875f10de 0x25c40f8904a9df7 0x2d4c5068efb0b42 0x83c4614efb8aae)) (q (w 0x2e561498b94a097 0x3d72837c5a51185 0x16127aec3990c4e 0x424e26e8d9703de) (w 0x42560c6845f0b11 0x8e284bc1a30015 0x426e13f9099857a 0x227284ec2451dd1))))) (q (q (q (q (w 0x227648588e11ed6 0x84e1078213111d 0x1272447c25b1de9 0x1cf44a9509f8192) (w 0x268c47349538e86 0x37ec44850a19226 0x83c42b42138426 0x227644e893a90af)) (q (w 0x22aa49dc5ed1d61 0x3fec4524dfb8422 0x428e45688b11152 0x40c62ac81172061) (w 0x1dd2852c3e10471 0x399e08b84c31cce 0x130c512840f1289 0x399c49750a78116))) (q (q (w 0x399e2b38910925f 0x22a2076c0ed0215 0x16c44994e679cce 0x3dac45048c5918a) (w 0x149c0854f6b9226 0x2f8a293c1e103ce 0x45c443877513c6 0x42a62388d1897c7)) (q (w 0x15e2855cc3d1119 0x3cdc4fe8c3d0c72 0x25c42ce8be28c73 0x429a5f1c5590422) (w 0x1e82853c5590422 0x19bc77c50ad8a22 0x365c4f2895ca15f 0x42ce61e8ba0a163)))) (q (q (q (w 0x18a85ac9890015 0x42844a050b78922 0x244c0c78940a143 0x399c42b88a2a173) (w 0x2604249869c9147 0x24c25a50bb9782 0x42fe6c4854aa17b 0x42fa860c4030af5)) (q (w 0x3e3c4c050bf884e 0x36244c18bbb188e 0x7e25ddcef5084e 0x1d6c3cd82df0092) (w 0x311e03f89950e6e 0x195a7c7c4270a95 0x36d434250c3854a 0x1534222857a9b6b))) (q (q (w 0x3c2c37550c58a92 0x101c5ce4a919522 0x431e17a82309e17 0x21bc26484cd2159) (w 0x18543af897112fa 0x23040bf8906a15b 0x432e1388ef6a193 0xff2866c02b04bd)) (q (w 0x1b341c687b3099a 0x21bc4b4897b0d96 0x433e3af86150992 0x43461e882931b59) (w 0x2a92543c5ed150d 0x434e2298aa58526 0x182286ac65b10fd 0x324286bc25304fe)))))) (q (q (q (q (q (w 0x4366201846b17f2 0x241286dc3431355 0x1a0a86ec8a90ab2 0x1b044be50df9ece) (w 0x3cee79d8910a1c3 0x1d2786c2851e19 0xb4417c4075859a 0x407e1b0901e85f3)) (q (w 0x215a28ac5cd0a29 0x176484a45d38ba6 0x3d362ed8f4c90af 0xb3a74dc73f1d35) (w 0x8dc78842cf8612 0x17762ee89e69e23 0x188a020c20f0081 0x1cf45f3422d845a))) (q (q (w 0x177e2ef88988c47 0x40ca3fcc5cd0ff1 0x175c79545db8bb6 0x279e39e89709133) (w 0x2dda5f3c5d52125 0x2a046bc45d58baa 0x277e2e689de96ef 0x402a6bcc5cd1dbd)) (q (w 0xf6c1674edf8e7a 0x3aa62eb8ea8859f 0x188a795c3090cfd 0x31ac86c45cd8b9a) (w 0x175e2eb8be48c47 0xcc24efc73d13bd 0x83c6bc43318bb2 0x2f9635486488bb3)))) (q (q (q (w 0x165c2c983331d3d 0x26b47434d798d7a 0x3a1e32d8f610c3e 0x241274fc2cb1e01) (w 0xc19149058aae 0x1a1e343869c8647 0x194a805d0ad1295 0x9e45dd42e385c6)) (q (w 0x2eee6868e29217e 0x3072819c4f70b25 0x1e46fa4c1d8a9e 0x37d648388c1112a) (w 0x31ee27b8c7b1af1 0x26ac3c580010499 0xd0c13380018efe 0x2e541d882df056e))) (q (q (w 0x275c4d5c293134a 0x63c3b687710f72 0x424e1498b629af3 0x2352482c9051221) (w 0x1bc06a4df59bea 0x1ae429090c4a12b 0x13ec6ab8333027e 0x436609f8a00a17f)) (q (w 0x97a871cdfb11ad 0x438449050e584ee 0x86444b50e1924a 0x43a61f890e2a1cf) (w 0x438648d90e1123d 0x400c80550eb926e 0x39945f188aca007 0x130c2ce859908e6))))) (q (q (q (q (w 0x245c1f8893712e2 0x24dc351891f2006 0x429c4974be3a1d6 0x6942598e651d9e) (w 0x2f8c02b805f035e 0x23a448f9003122e 0x24dc87586a307d2 0x6bc678800a835f)) (q (w 0x43ac351891f2006 0x6be87483ef126e 0x4384497c5671155 0x3b3e36085cc97c7) (w 0x42fc2cb8c0d0b25 0x25c4801859d09ee 0x6bc5f186a3123e 0x6be49783f121c6))) (q (q (w 0x1abc37d823b1999 0x248430a8a2b0d82 0x1d7c437891b124a 0x221c4398b5314da) (w 0x152420384d3123e 0x155c48b813b0a96 0x2f8e0d790e10a9e 0xb6448e82890c9d)) (q (w 0x8fc17b86590cb6 0x433c42a89d70c3e 0x53448d89251e96 0x354a30fc8e906c2) (w 0x187c0d748558126 0x694695461f87de 0x187e30f891e981b 0x27e412381910e89)))) (q (q (q (w 0x20242648a2b0b0a 0xfc2d1899512ee 0x240400589191e96 0x157c474891b124a) (w 0x101c2698d570ac6 0x4ec2a484f70a96 0x187c2a78557122e 0xfbc0d783e917c6)) (q (w 0x24c4ff41af923e 0x67c84b461f8caa 0x235c10788c313ff 0x196439941a98352) (w 0x24e42ec894697c7 0x10122ecc8df1192 0x1e2249cc41d13aa 0x130c4b889150b3a))) (q (q (w 0x2d4430f89188f13 0x240446b84d1112e 0xfa41f88149021e 0x1e2448c41498012) (w 0x155c48088d716a2 0x134c2ce88188c3f 0x245a40cc59b0b32 0x524099813b0c3e)) (q (w 0x4112099c3e9021e 0x159c08885eb0ea6 0x1948298f648293 0x16742d288c30446) (w 0xb5c5b1461f8bd6 0x34ec8488a2b01be 0x187c2ab855f0ac6 0x1dc04281491156)))))))) (q (q (q (q (q (q (q (w 0x21cc44b89a31ff6 0x134482688150eb6 0x2d443af8995110e 0x240446b8919031e) (w 0x187e01f88e91236 0xdc4a3cc3520a5 0x187a666c0cd1eca 0x187e0d783e907e2)) (q (w 0x152c27589390ca9 0x153c2ab89170a92 0x6bc099861f0f12 0x1940498ccc8267) (w 0x235c10788c30caa 0x134444b83f121c6 0x439c455461f8412 0x6bc30f81328f13))) (q (q (w 0x4a482290268267 0x5243a980030ec6 0x1d6c4d1808500fe 0x1d7c4ca904d102a) (w 0x2472094c18f16a2 0x16642298471154a 0x20542f590ad0b3a 0x5265a98a9f0ebe)) (q (w 0x245c455813b1401 0x187e2a785570ace 0x246430f81490ca9 0xd841f888d70252) (w 0x35c48088e90e2a 0x42940f241498016 0xd401b8c3520a6 0x1bc1f181e08ec7)))) (q (q (q (w 0x5ac1c883950472 0x83c46180ff0ec6 0x438c73188d7025a 0x2c0a4820907e2) (w 0x4cc1f481af1236 0x3fc111816a8267 0x280607f87628293 0x21542578d1b1239)) (q (w 0x185485684c3122a 0x2b02552c88710e6 0x246427b89210bda 0x101c26985fd207e) (w 0x22ac09d854b0a92 0x153c2ab8567122e 0x21cc2688897154a 0x1c544ca88871012))) (q (q (w 0x15c02e891b0c2a 0x230a552c17700be 0x4a42d288d7032e 0x434c48e40d781ae) (w 0x35c48c896d1bba 0x42b4261859d122a 0x2a7c07c871512e2 0x152448b40d796a6)) (q (w 0x35c094c54f0aae 0x2a9400580f101f2 0x246c48088e906c2 0xdc61a873281af) (w 0x3440668f650586 0x1d7c4298e9b0cb2 0xbdc17a8ef68e67 0x25f41a486bf0e66))))) (q (q (q (q (w 0x53430a836112f6 0x246c47484d1112e 0x245c5ef85848e67 0x1ccc2a785570bc6) (w 0x230c10489951012 0x230c0d28919041e 0xfc487188d7041e 0x35c0bb805100ae)) (q (w 0x524872837e8e67 0x3dc1f890e30376 0x412c46b4aa581e2 0x2f7e0d581a11583) (w 0xe042688aa5112d 0x3e40948bdf12f6 0x35c399800b01e2 0x33a06bc91b0c2a))) (q (q (w 0x4ca399cb4d21ca 0x247c0d783e901ae 0x4ec45188a481af 0x25744674133821e) (w 0x43c09d88a51cce 0x22e42f68b18835f 0x11dc26984f7116a 0x1dd42cc859708a6)) (q (w 0x4cc4528e670b7a 0x26543ad810f0276 0x228e5a98a6d153e 0x229608787751da1) (w 0x1fda45cc22303c1 0x1fde25984531332 0x35a467d06f1231 0x3df456040d787de)))) (q (q (q (w 0xd3c1a8820907e2 0x28a429b4aa5867a 0x16f42cb4a298aae 0x251e4a3823897bf) (w 0x247448c8f031229 0x346e01b80cc999b 0x1d1a230c04708c1 0xd440f44e678146)) (q (w 0x3b4607084e683d3 0x1612409cbcd1025 0x26544048971183a 0x35e06b89229e07) (w 0x141420085171de1 0x47420687cc9de3 0x3df66cb8bfd0246 0x3f8a4adc06112b5))) (q (q (w 0x25e448e4fe389ba 0x268a801c91b1242 0x3df446c500b9df6 0x20744924f7d9926) (w 0x24045a888d6a07f 0x41be0878143208b 0x268c3248f871229 0x235c14985ed1ff6)) (q (w 0x1d6c1f88901123a 0x23a45a98a9f132a 0x6ba7c3c91b1242 0xfa47c341af8286) (w 0x425e67090ae9f0f 0x1762466c955119a 0x2ff47be8eef212e 0x16841f88d33119a)))))) (q (q (q (q (q (w 0x2d7c2ce859f0b4a 0xfc4ca881d12e2 0x176648b855711d2 0x41bc466cef115a9) (w 0x3e1c2ec80091a66 0x41122ecc0d707d2 0xfbc2ec4955821e 0x2c9c20a891a8bb3)) (q (w 0x245c29c8537086e 0x239c77d90a09ddf 0x247419888d69de3 0x402e80588e09efb) (w 0x1d144318b7913f1 0x2de676c8123023a 0x3b664a88b9511cd 0x2d8c1e38581154d))) (q (q (w 0x2a9e2ce82931326 0x1d6c5bc8ed92016 0x2a7c39b875d132a 0x221c438881d16a6) (w 0x155c4b885a10b3e 0x2e5446f4b7987e2 0xc445bc89091286 0x168477783f11f42)) (q (w 0x155c5af875d12e2 0x2448b89950e6e 0x402e47486a3007e 0x1012553c311154d) (w 0x2a9c44e50459606 0x8e413d830b06fe 0x1a6434f867d169a 0x40fc7f790451c86)))) (q (q (q (w 0x35c4b889551202 0x2d4c54f89950eb6 0x63c55f4aa791d2 0x41be2d18b4d9e06) (w 0x42845a880df2121 0x26543ad8ed911ce 0x411276cc7370eba 0x63c46c8d6f9ade)) (q (w 0x42462f08f031612 0x88c4d180770199 0x23848228065006e 0x424446588b5113a) (w 0x240428a906f1db2 0x158c0d7812909a6 0xde455385670abe 0x26543ad880907e2))) (q (q (w 0xfa42ec900b11d2 0x2d322ecc3ef01ae 0x168c4ca875b035e 0x20742ab89170ace) (w 0x3bc245ac3e91202 0x24ca5a6c8e907e2 0x239c7fd8f6b10aa 0x23a44ca875b07e2)) (q (w 0x22d41f485d91202 0x2a2c58e89b4916b 0x221c4b888710b3a 0x314c5c98430963b) (w 0x159c48b81af0a96 0x2c743ad854f0aae 0x35c45a866f132a 0x17661f783e90bb2))))) (q (q (q (q (w 0x2f2a45acb4d1295 0x17ec46c8c471df6 0x30c44ca875b081e 0x1e143eb8bc3106e) (w 0xffc21a86f9080e 0x134c82286bf0a6a 0xccc35e8b7b0d6e 0x245c1f888b50016)) (q (w 0x1d6c35180d70d16 0x20542f5859f0b42 0x21bc4ca8b5f103a 0x17647c388e90ebe) (w 0x13ec5d045fb87d2 0x3af4569494b8016 0xde44aa894b208a 0x176406b85fb07e2))) (q (q (w 0x2a2fdc3e91f0e 0x153c2ab89171aae 0x17ee7c385d90bf6 0x3c424a5c557207d) (w 0x25568578a85057e 0x1624489818f11cd 0xfc468c84531616 0x20240d7812909a6)) (q (w 0x252c48b89950eb6 0x255481f856712aa 0x35c2fd83e90bb2 0x20743ad88b49297) (w 0x155c58e8557132a 0xfa406b89170d46 0x2b2245ac94b0bf6 0x25942b78b4d8ce2)))) (q (q (q (w 0x2c45a8d57217e 0x176406b85fb1296 0xffc2498ac88bb3 0x17622fdcbc3095a) (w 0xfbc47445d987de 0x17662ec8918916b 0x252e54282bf215d 0x311e37c8a4d0e39)) (q (w 0x2a7c543ca871239 0x2d4c58e859d1492 0x246c4908971110e 0x11dc6388916963b) (w 0x17b42fb891d0a6a 0x165c2cc84d319aa 0x1b044b886f90b3a 0x26545af875f10de))) (q (q (w 0x166432c8a788bef 0x17b448e84770c9a 0x4ec09484d319aa 0x187c48b88ab0016) (w 0x1b042fb85570ace 0x24843af887b124a 0x97a2fbc5d91236 0x2c742ec4a799476)) (q (w 0x314a58ec0d70bee 0x13ac49c84310cb2 0x17b4094854b1d62 0x248448e800b1146) (w 0x2d4c54f891b1202 0x436447480d712aa 0x155c48b83f10a9e 0xfa42fb8b1d0ace))))))) (q (q (q (q (q (q (w 0x16f409945f78bb2 0x245c2b385970252 0x2a1c49048a38aae 0x11240b849399236) (w 0xfbc2fb4a87888a 0x2454239800a8bef 0x26545af85351cf2 0x245258ec9170aae)) (q (w 0x13dc58e4ef19cf2 0x165c2cc84d309fa 0x2e8258ec5d90bee 0x15240a181330b6e) (w 0x159c3ad891709ee 0x25c44ca854f0aae 0x16742ec85f707d2 0x50c4514133963a))) (q (q (w 0x155c48b84f70a92 0x26544b8875b0a9e 0x4cc1f48b1d0b3a 0x12b2099c5d90bee) (w 0xe422845f798a6 0x6bc48b40398c6e 0x18de2ab85670252 0x1414200840310c9)) (q (w 0x1d6c802863701f2 0x4cc06b83e9132a 0x6cc0da800a90cb 0x24942d888c29147) (w 0x6947b5c971163b 0x2c0d08f6aa017 0x230a805d00b1ed7 0x2404492891d21a2)))) (q (q (q (w 0x2c0d28177116a 0x153c2ab891721b2 0x4cc43288a32016 0x219453e813290cb) (w 0x3e41f881c09147 0x228c8028c0b0252 0x3daa451c3e90266 0x43640054c0b94fa)) (q (w 0x302c2a78557122e 0x4cc43288a314fa 0x228e4c488cc90cb 0x246c490888b1229) (w 0xfbc7c389189817 0x3dac1f789549ed7 0x3dae1f480d710ca 0x164c2698ef10a69))) (q (q (w 0x3e1e005805f1312 0x26545af859d122e 0x402e7b5813312e2 0x248448e82931fed) (w 0xdfa837c91b1202 0x23a284bc38114f2 0x377422983ef20de 0x3dac80589710b3a)) (q (w 0x2a1c219500b87d2 0x41be0879018950f 0x246c480893b1241 0x2a7c474893b923a) (w 0x13ac611865916a6 0x327c1f790b5161e 0x42fe1aa83e4a14f 0x43141bf85210e5e))))) (q (q (q (q (w 0x31044b28a790cfa 0x3c407c81a121b2 0x167464f90a701ee 0xfbc1f4813312e2) (w 0x35c4328f6b2016 0x308c32c893aa017 0x152454f858d09d6 0xfbc47488a516a6)) (q (w 0x155c2b3891707e2 0x4cc0bb900b0a9e 0x22964328f6b07d2 0x308439881a107c9) (w 0x1934704858f0016 0x2294337895514fa 0x35c43283e91ed6 0x424c4a148658266))) (q (q (w 0xc447778b791212 0x1a8c0058fa1007e 0x24644f18177209a 0x245c2ab88e9110e) (w 0x3dc07c86bc914b 0x4cc1f788a51287 0x2a9a452c3e910ca 0x246481f8c2d07e2)) (q (w 0x2a9e452886507d2 0x22725bcced91225 0x4244851844918de 0x2de44c48901208a) (w 0x6ec0e0805100ae 0x3c0c2a585a307e2 0x18dc0d784d309da 0x5dc06b8737131a)))) (q (q (q (w 0x219448c88a50266 0x159c2a783e911d2 0x250c55385630abe 0x6be1f788650266) (w 0x25c44f1859d1f0d 0x6bc48b8557110e 0x24bc4b846378266 0x16742dc8f1f0276)) (q (w 0x17c0d2859318f6 0x13dc1f88b010016 0x21940d789430c6e 0x425c44041af8266) (w 0x164c73c8c948c6f 0x25c44f1859d118a 0x354c48b8557110e 0x147c5408b72914b))) (q (q (w 0x13dc2c985cb0802 0x194c3378671114a 0x17c02b805d034a 0x6bc06b81330016) (w 0x18da0d7c5d910ca 0x3e435c81290d7e 0x35c0d780f701e2 0x4ce1f788650266)) (q (w 0x10ca0d7cc0b1231 0x24c2fd80cd0892 0x398c5608065035e 0x4cc06b83f10412) (w 0x172e00589170aae 0x246449285a317cd 0x111471545d99242 0x155c0d785fb0866)))))) (q (q (q (q (q (w 0x2b0448b812d01fe 0x35c2e583f121c6 0x235a2e5c1330412 0x2d4c4f18a0d0bb2) (w 0xfa44aa85d9910e 0x35c2e589170aae 0xdfa2e5c13307e2 0x8e41f48391154a)) (q (w 0x3f740668733006a 0x2c46680650126 0x4ec5608e630412 0x249231bc3f121c6) (w 0xf1c49089191d9e 0x2b0473182091eb6 0xe542b789468e67 0x1d8c0a4816d0722))) (q (q (w 0x28e439980ff0276 0x2b042e5863701fe 0x35c1f890e31cc6 0x5b22e5c1330412) (w 0x10cc222844901d6 0x25544c485fb0016 0x155c0d7810f0bb2 0x438c10489171452)) (q (w 0x6be0d4888713c6 0x438c09d88a30015 0x2ac451b82388bb3 0x29e41bf8391072a) (w 0x3dc07c8a3915a6 0x438c0d7813b0bb2 0x4cc06b85cb07e2 0x24647be8fa0835f)))) (q (q (q (w 0x3d3430d8e8c8b97 0x3bc448a85fd0a6a 0x172c32088550be6 0x4740918751104e) (w 0x235c77d818f03fa 0x278c35189011232 0x1cdc4c6888710e6 0x155c01f88890fce)) (q (w 0x172e48d8e63122e 0x114c2698b5b15a9 0x17662d18b330b0a 0x36b42c283c71ed1) (w 0x247435e829309a6 0x63c5a98a0d1efa 0x114c4de463791ae 0x215456a84d30b12))) (q (q (w 0x63c2ec89250c6e 0x2834480891911ae 0x172c09d806516a6 0x438c10480d70016) (w 0x4cc1f88ac11cc6 0x3bc40c78d088c6f 0x101c480891911ae 0x13ec48b85570a6a)) (q (w 0x4b407f80fd09a6 0x278c50686370666 0x2b041f4888716a6 0x4cc1f888e921c6) (w 0x134c6664637835e 0x24647be8d6f0d7a 0x176449280b3136e 0x172c09d80d71232))))) (q (q (q (q (w 0x5dc0058ec700ba 0x28345608e6321c6 0x2ce09981a916a6 0x6a61c08d750df9) (w 0x6a41bf90e502d5 0x3c407580f90252 0x1d7c43780b301ee 0x18dc1f890e311d2)) (q (w 0x2ce0998209035e 0x2594075c46d1a55 0x34a477840f78ade 0xf2c43e41a9880e) (w 0x9c430d838d1ee2 0x21bc3608b050df2 0x2f7c49241af8ebe 0x1d243a987b1035e))) (q (q (w 0x6a429c8cb30246 0xfc48b85030aae 0x2404490888713c6 0xe361c88c3e835f) (w 0x97c558837f0d3e 0x6bc09d80f719ce 0x53406b836111ae 0x438c03290631236)) (q (w 0xfa45528ac10412 0x2cc1f88e630016 0x255449c40f78266 0x32462341af8b7a) (w 0x32940f281e3078e 0x2c141c08149006e 0x2a7c0d789250d82 0x2d4c437887b1492)))) (q (q (q (w 0x248430f875f110e 0x3fc0968e630412 0xfa41f88ac121c6 0x35c09980b301ee) (w 0x165c2de8ba08193 0x278c0d4853481ef 0x245c2ab8917110e 0x418c07b84d309ee)) (q (w 0x398c871820900ca 0x4b464740f79582 0x3dc00584fd0666 0xfc456090e30192) (w 0x2b044e381330166 0x2ce09980b307e2 0x1012064caf70b85 0x85c44b40f78a2e))) (q (q (w 0xfbc05941339186 0x6a604f84b48167 0x38ca0d7c4e1211d 0x148544217862e) (w 0x38842828ad88b97 0x13ec35e45d9800e 0x11b42c9461f8666 0x1cce28e816c8c6f)) (q (w 0x354a3b1c4470861 0x381c71447b18142 0x18dc5874865884e 0x228e80f88da8c6f) (w 0x22964c0847510c9 0x28ec172801d04b5 0x18a434f860f08a2 0x236e2488bf8918b)))))))))) (q (q (q (q (q (q (w 0x51a497cced1599 0x13c4587414792c6 0x28410349398806 0x26de09e8d60928f) (w 0x2562514ce230015 0x2ba435b4a379c5a 0x32fa53cc70d15fa 0x9cc76a4aa58c4e)) (q (w 0x2a9e48786270c12 0x29fa2a3c4ef0a8d 0xd5c0864a7f8856 0x2eda558c16d02e6) (w 0x2aec4774b018cde 0x24cc754894096b7 0x124423c495192a2 0x2de65958ea888f3))) (q (q (w 0x2f9e01280210a95 0x237446c8b0911c1 0x98c0c785849817 0x31be4ae8803188f) (w 0x31ee4918dc51155 0x272a64acf0d0199 0x33b613184591e7a 0x230c455820b11ad)) (q (w 0x6141e889ca8417 0x235a4e5c45904c6 0x200448c891d1faa 0x342613185eb102a) (w 0x17aa6a9c26312e1 0x40f47924a0b9416 0x134c7074d6184c6 0x35860c28d609aeb)))) (q (q (q (w 0x170a676c29319d9 0x160a6e2c3ff0802 0x1edc22c8fdb17ae 0x2e3a3dbc2631002) (w 0x35d458548018db2 0x247422c83f10746 0x2f5e48a89b71232 0x30aa6bac9b71c1d)) (q (w 0x35d428c85c3092e 0x24945eb83a307e2 0x35d64018ea897af 0x98c122879905bd) (w 0x24740c78b789c13 0x167448c891511ae 0x2de613189cf17ae 0x32661584970191))) (q (q (w 0x3f6457f4b7996f2 0x18d46714bd78922 0x2834754891c99c7 0x38ae48a826316a6) (w 0x302a6b0c3d11ac1 0x63c46b4c0b988e 0x3b5607988769d9f 0x277a76cc0b100c5)) (q (w 0x12646f349df8f72 0x3bbe4d2891c9bcf 0x4d410388e900ee 0x63c46b83f3043a) (w 0x1cdc715879b02ee 0x171c2ce8263139e 0xbcc6e2857b0192 0x396c5bc851f1f6a))))) (q (q (q (q (w 0x398277dc919122a 0x3c0e0648efb17b2 0x1c7c35f8d4f0d69 0x1ede22c87b710f6) (w 0x3d6c35e835101d9 0x8640bb84d3112e 0x279c7158b090412 0x98c48e88ab139e)) (q (w 0x23a448e87b7078e 0x171c48a89cf07e6 0x153c77d85710a3e 0x3b648c859d16f2) (w 0x153c48a90e31a11 0x15c44e780ed0b3a 0x23ba076cb791df6 0xfc417982891e82))) (q (q (w 0x98c48d8fb50ca6 0x24541f988e91cb6 0x124478180ed139e 0x2de428f85c3092e) (w 0xd461f788ee81db 0x3b43dbd0e312e1 0x16744e78efb0ae2 0x3b61318b790a9e)) (q (w 0x130c45b821111c5 0x2c7a5bcc26312e2 0x3b44924d0988b2 0x2c246dd88ca81db) (w 0x50c7074d4f84c6 0x353a715c9b70a92 0x353e1318b53141a 0x268250cca19123d)))) (q (q (q (w 0x98c3af4efb884a 0x2d6c5b388ee9e07 0x2c2448e4f2584c6 0x28742ce89191e83) (w 0xe8c71584d3122a 0x383c07986bc9c57 0x40627bec5491ed7 0x15247be810f07de)) (q (w 0x2d4c5068c0b09a6 0x38ac50e83a30b3a 0x4ec7be4f8784c6 0x438c60584d30a92) (w 0x38ac50e83a30b3a 0x98c50e8f871656 0xc1c7d14b2b9232 0x3fc097816c9817))) (q (q (w 0x125c61685c49c57 0xffc69e4f879856 0x3b47c38b2a9a7b 0x3f663378ac89fab) (w 0x2a7edc5c11601 0x3f6c730500b8122 0x3b45958fd51fb7 0x3f564d88a089657)) (q (w 0x26de4db89fd07e2 0xfbc6f38ed90015 0x1264112839f197a 0x32f41cc8fd4997b) (w 0xd541f282c31366 0x13ec28c85c51c6a 0x27f423c8afd0d6a 0x26dc0dd86d50e12)))))) (q (q (q (q (q (w 0x32f61d180ed1656 0x237446c8ced11c1 0xb0c597807d1e6a 0xfbc1f2822511d2) (w 0xd3424c83c70732 0x171471a83111362 0x2dcc61686b709f6 0x2bf44fe859d197a)) (q (w 0x2cac69e89b70daa 0x2b0413183a301da 0x3b459583a3136e 0x1adc27d8876844b) (w 0x30d43168e431d96 0x1c244fe83a3044a 0x8960768b2b0daa 0x247a43bc6d51701))) (q (q (w 0x21dc11249b78e86 0x8960768b2b13fa 0x8e243bc66f1855 0x1afc36e86f9113e) (w 0x1a64309862b0d6a 0x147c2a78fb5208a 0x24546a784c509a6 0x125c50e875f10de)) (q (w 0x147c69e859d0b8a 0x2464131822501da 0x3c7a3afc0ed1f0e 0x245458484d31ed6) (w 0xfc42ce83a3123a 0x16744b287b7143a 0x98c50e85c10a9e 0x24643af822501da)))) (q (q (q (w 0x3b43af85c11ac6 0x3ed23afce61044a 0x28241a783e50586 0x3b436a8e350746) (w 0x3984112875f0a3e 0x1d7c2b680ed186a 0x283c49240ed844a 0x235c4578b52844b)) (q (w 0x98c48a891d1186 0x43545cf8b088ebf 0x227e07689008f6f 0x37d23dbc2630f6d) (w 0x244c46088d5183e 0xfac48048af920e 0x226c122889291ab 0x246c70488ee9127))) (q (q (w 0xfb46cf4a0f9556 0x147c5ec857a9657 0x87c5954b2f9b8a 0x367a595c5c701da) (w 0xfac79d4b8187d6 0x8242ce8b810446 0x2e065ec85c701da 0x33ac57f8e0b0d39)) (q (w 0x269c09c8c82973f 0x18ac5cf83c500c6 0x8a40588d9f162e 0x7340ed847901da) (w 0x307e59585c703b2 0x307c111820918f5 0x24645c085c717b2 0x1e661318798983f))))) (q (q (w 0x18c4d3842d0059 0xb745cf823b078a 0x3ed458b82f30c56 0x273c6cf879911d2) (w 0x2e0405888e900fa 0x2cbc111816902c2 0x76c23c80ed183e 0x2cac2e381d9039a)) (w 0xfb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(28,596752388752150814567853006993),(32,562982392370028573),(51,8892109854235140694155),(58,130302598029450),(62,343045006045318078232779713098963276275837),(88,927837191354318991),(89,74961887142613322904313950),(100,9298253517066514153678),(101,53199119357155448965939336),(107,74962256289190918019350622),(108,9335137998015349260457),(116,534854176828936409132123234440),(117,8080597252170094690443),(118,8966113035201688485947),(123,119311173255368),(128,64383048328715367900954771),(148,115458788237401),(153,10470162465),(163,534855084371860353594118299794),(164,55616380669045303061651592),(202,27202970889757340920266758),(212,113812742463633),(215,34759827421229969580310534),(219,837756402579759239),(220,8043492070650799120522),(221,981886983952629915),(222,1121530463943221430),(228,132504641413265),(229,529893348768813499840763961478),(231,48362825760364177378099336),(239,121508719665298),(244,66497856869826268782346380),(255,972895731106193567),(256,113813010784415),(261,86871888822305),(265,86871888756769),(266,10469253145),(267,2332732137901572505995236178280458),(274,16913465473),(278,911232676960712175905661231149),(280,222104838832168),(288,13208413748962376736809),(304,128106460790951),(305,95),(359,8892389092256384262289),(369,8707921662516351344815),(380,131951059410991),(401,17531416866987303042629638),(408,601694174053453080856019460127),(418,921139219441970303187357958226),(424,1433654),(425,139102986346675),(442,1121528813870317742),(444,133605092925626),(446,8892371093253520957623),(454,72844606751344730173546641),(476,1139540462862295195),(477,1139547611231772854),(510,220457719136328),(516,26297235985448724523532298),(524,6937391252185562137352696987500616),(535,1040449175492542598),(560,32039633624114613744893967),(572,1053963823470985419),(578,1630361895557636173),(582,1139543211708489904),(600,113812741644303),(605,1837530776011923528),(627,34457559077345613054541842),(628,6937420966373282454330931436748870),(650,1558295504352665629),(659,465519862336850895076083253388),(675,7969961830873688096915),(739,138553297944732),(740,932353984919879819),(741,8670956116773820547207),(742,68727262109756),(743,1540278906819895321),(744,128650578813027),(745,1288061931101593622),(746,6936839127603273488371326264623110),(747,856689267197407851383156326406),(748,8929206034605582499975),(749,316947410622438421332469669935),(750,26599578080272879938953242),(751,4722722293080878473238),(763,1085497266461556937),(765,74962293200719308108980422),(783,133605092679827),(785,9298249013466752532685),(795,8634067138824709456011),(796,76473745663666372201488536),(808,1058458625931321514),(810,1687665),(828,8670893063630258290843),(831,1121528812594921645),(834,9335151511563211866284),(835,623996742093032377854448730280),(845,1121528814205984944),(861,1099011913835520147),(883,1139545409590984885),(884,9335169527061367193780),(903,1121523865061097589),(921,65289853522512868277403784),(923,28992077918),(930,213856219643910),(931,120410415939723),(932,216055242899462),(933,218254266155014),(934,213308745809960),(935,34456525915544702910005266),(936,222652312666118),(937,224851335921670),(938,224853617901608),(939,1896072624640409638),(940,1400676665629884486),(941,3514655),(942,3547451),(943,70729761217668686677770331),(945,1049465170840576134),(946,3547417),(947,12618523254323059023903),(948,921139219441970303187357696050),(949,3383583),(953,1121530462063755417),(954,4722789838828884672534),(958,3318049),(959,216057524879400),(960,218256548134952),(961,220455571390504),(962,216059672625224),(963,3187043),(964,10201727009),(966,162179173138438),(967,3350823),(968,164380478373928),(970,40213812287271249763470245097743179790),(972,2482304),(973,3547439),(975,168778524885032),(976,62476312257366017395436919340032163912),(978,3088695),(980,3449143),(983,3547447),(984,129206509101195),(987,601677549331117465749892587599),(988,3416379),(989,544759813427198308464242081834),(990,32644945066126123295170586),(991,136905372541104),(992,1693419988129865753),(996,10551929453568162258970),(997,3187015),(998,3099395317538511470598),(999,3252579),(1000,218258695880776),(1001,3252597),(1002,222656742391880),(1003,224306009833544),(1004,3285347),(1007,132506990256273),(1009,3383631),(1010,1508763056686776390),(1011,3481935),(1012,3514703),(1014,3187027),(1016,3318099),(1018,3383639),(1019,62567150450249943745183770),(1020,316947410068982056475947171862),(1022,12655551931824233791558),(1024,9187573055923462799541),(1025,2842911),(1026,3039579),(1027,492728548786953075409384194062),(1028,3514715),(1031,37480131907821365445066780),(1032,3318109),(1033,512550096525354522710328467478),(1036,4442347877523953961508349472407574),(1037,3514721),(1038,68725584363552),(1040,391851652568793113),(1041,4722762847470307696671),(1042,16107815056),(1046,4722789871818260496410),(1047,11585073225236054728730),(1054,309521584070648513799190675530),(1055,11437765008663691845682),(1057,32342381650910976496230442),(1063,37480832969660159670714408),(1064,623996742093032377856529334414),(1066,129206508986507),(1067,12765628834200420605963),(1068,34760454700612563551961138),(1069,287236849716500806075570118703),(1071,1544798451580682290),(1074,1040450275608486026),(1078,11585118278274758623261),(1080,3449209),(1081,3449191),(1083,9335137998014678515918),(1084,121509928083598),(1086,4612231017210527318076),(1087,4722929496601989464156),(1088,4722911482202540408888),(1089,127007485706375),(1090,55616491349509745386070151),(1091,28186771550),(1092,28455207006),(1093,38689869442725882091987023),(1094,1099011914372661460),(1095,74962256293693970575589510),(1097,8486322008206566809616),(1100,4722776353871411855374),(1102,47524647472956074956047890093449797664),(1103,8966113035201688486074),(1105,7896026205551489114135),(1106,1058472920522350799),(1107,963870386016215063),(1111,41875103893079899000691297442077204512),(1114,1499182),(1116,56825306493165181198278796),(1117,136349643120727),(1122,8892371093802672767158),(1126,599232500292500697545736077446),(1127,14631010397),(1128,138553096110173),(1130,1433658),(1133,1135039063265091789),(1144,7600878300365559554063),(1145,264946673646399610962649014289),(1154,1117010367815032890),(1159,9187564043223361241256),(1171,986375739971616902),(1175,623997044361407791259945992392),(1178,8043744286519219970071),(1179,136353804386393),(1180,8966171583096624423118),(1181,109416715953224384858914863),(1182,131956026753114),(1185,16308723859),(1187,7637672709877644050571),(1189,9335137998012530770094),(1192,856730678146176996341057290266),(1193,16913399937),(1194,76473708765689471984681134),(1195,1135043460169924701),(1196,1094495120471548102),(1197,13892935819),(1198,10551947470165694996502),(1199,6420237140058287759494),(1200,113813010899089),(1201,118761685901447),(1202,119311441690777),(1203,232759326963731751916523438102),(1204,13872496542763753201752),(1205,2892063),(1206,1058466873409683663),(1207,13893189647),(1208,576512435524665376),(1209,131951999713310),(1210,37783396502006285545832488),(1211,3481959),(1212,38689869460746878073749542),(1213,4722911475605470642232),(1214,4464634545523806421080),(1215,13893189703),(1216,127008023109834),(1217,1117024664487002310),(1218,119311240364231),(1219,8707854111270720045196),(1220,13892804747),(1221,129206509478030),(1222,3547423),(1223,118211392708743),(1224,11142297321521979711530),(1225,38689574254271261716135983),(1226,28723642462),(1227,2482463),(1228,13892698183),(1229,113812742332561),(1230,13892116495),(1231,1179761),(1232,968386083359498375),(1233,10551947470165694996494),(1234,11142315338119512449038),(1235,1094477525801844870),(1236,8043712770668483002454),(1237,3501628076212217737214886696519013108675723278),(1238,14020088512500382261301),(1239,1288059732078305294),(1240,837771247731761298),(1241,139104596893867),(1242,139104396075240),(1243,1966209),(1244,1121523864993988761),(1245,1139547611231568050),(1246,139104396075210),(1247,103912170799132),(1248,1121530463808848073),(1249,55314591967526261657600136),(1250,8117553798961654112390),(1251,120407060603014),(1252,2892123),(1253,309517351981630540618521722909),(1254,1292566082363932698),(1255,2064513),(1256,87421711769734),(1257,128658296430691),(1258,1139531116141191322),(1259,3481903),(1260,1914056233065988110),(1261,120407194820742),(1262,1697887849535553558),(1263,126039482375444899532595231),(1264,2810167),(1265,3449175),(1266,2810143),(1267,563001636642553888),(1268,2547999),(1269,1292563332980850710),(1270,38689426680315922522431502),(1271,2810191),(1272,139103053766856),(1273,1117010367546597430),(1274,3416445),(1275,4427475311459307946008),(1276,213310893555784),(1277,990912324880752787),(1278,1139547611231617208),(1279,102814874558598),(1280,626446022704158281875865084041),(1281,87420973473870),(1282,9335174030110903443662),(1283,98416693690502),(1284,139104933011634),(1285,12359895041820924248096),(1286,3416411),(1287,69520835506141548071215146),(1288,127008023109774),(1289,118211393167502),(1290,139104395829424),(1291,1139547611231748312),(1292,16644964481),(1293,2744607),(1294,2031745),(1295,2941271),(1296,65289927187888124550340744),(1297,7637843854910089724038),(1298,26599578080260235488075790),(1299,990912328639307915),(1300,1040445324047564938),(1301,13208413754460270542886),(1302,8633787858466026315806),(1303,66196252509633430609363084),(1304,232747236229651964539936358414),(1305,1058459725644292269),(1306,9334975834338937225364),(1307,73450766923757856256327884),(1308,118211795427475),(1309,16174620839),(1310,4722789838828884639758),(1311,132505715417264),(1312,8892371093803075444872),(1313,129206173802669),(1314,16174678121),(1315,94905289007684416478355482),(1316,3449203),(1317,13356528173640116158506),(1318,132502963200105),(1319,132503567728809),(1320,118211392684167),(1321,118211392954503),(1322,136351858475181),(1323,833263249520951440),(1324,986406529988247702),(1325,7969898772231695442056),(1326,38690090848697360352739384),(1327,118208171532426),(1328,113809588076679),(1329,17833685210871661313736710),(1330,1918659564040838266886),(1331,32340684347767820887670790),(1332,13208332681418425950255),(1333,9298275992726473170974),(1334,3416435),(1335,11142315338119445266446),(1336,13651153631026661179442),(1337,38690090808156164995727385),(1338,990912328639144095),(1339,972895731106103367),(1340,9187577560621594886296),(1341,1715904447336759322),(1342,15771852939),(1343,8671010166567827783815),(1344,129207314800782),(1345,15771754635),(1346,139104396075178),(1347,569517102945257196904988704902),(1348,139102985822269),(1349,1139544862318485724),(1350,1139531116342493384),(1351,118211393175753),(1352,9150688575523980214422),(1353,139102986403957),(1354,139100838338653),(1355,990912328639144083),(1356,3481963),(1357,139104060407989),(1358,109411771653779054783848495),(1359,3416427),(1360,2434173912501107104681488659439663),(1361,127007486189710),(1362,9187564043225710379214),(1363,1121528813870039214),(1364,35063092006408789468790858),(1365,113260301246479),(1366,132506990731465),(1367,16175136817),(1368,534854175943384603354314457224),(1369,186372858675272),(1370,1058466323049865370),(1371,14020088508102268911676),(1372,990912328102043782),(1373,136349642858551),(1374,13288718414),(1375,1499166),(1376,10604478497),(1377,972895730905194646),(1378,1080951331542401167),(1379,1094495120404332698),(1380,1117025214578606280),(1381,85770296074299),(1382,9187577558973267247304),(1383,121510599164104),(1384,113813010899103),(1385,118211594494102),(1386,8486470663288824971398),(1387,1616823056242884630),(1388,968389382498336903),(1389,7933045821426375999626),(1390,120410617782426),(1391,102261762416683),(1392,136904768684149),(1393,121510196502728),(1394,9298280542513307254996),(1395,1302582),(1396,833265998635532440),(1397,1914089222441615402),(1398,113812742332567),(1399,139104059367485),(1400,139104060383445),(1401,1094495120471548054),(1402,1139539913039519898),(1403,16309264597),(1404,133605361361050),(1405,129207314800838),(1406,136905573990569),(1407,132505983885488),(1408,9335137998014477091020),(1409,9335169526511208865992),(1410,4612231017210527285304),(1411,132506990280809),(1412,4722848418613416312911),(1413,68725584314442),(1414,27506161805062804009533446),(1415,8634067138824709456076),(1416,232749654376493142173167042574),(1417,130304812941480),(1418,1139547611298758872),(1419,1135039612953886941),(1420,7505387856700126030729720984199195),(1421,73752592532275843088703636),(1422,16912711773),(1423,13356005721448725102666),(1424,7342524800849396482188),(1425,1121515067826962569),(1426,136905372786864),(1427,27506272503542194532073478),(1428,1630414672786972714),(1429,623995230197816030781236322463),(1430,64987548258139110620332170),(1432,1040449725517127830),(1433,1558314196654440474),(1434,38689020838453646253621274),(1435,287236849347507371761057022026),(1436,900821639964467334),(1437,32039412254177976394006534),(1438,139103993290957),(1439,139103993192653),(1440,26296202859679909463449626),(1441,1085497818096238760),(1442,61057026490673648194666635),(1443,132506654793897),(1444,224306009858124),(1445,5903665248452677296264),(1446,9150670557278186873032),(1447,36573880323514957748928556),(1448,38689094625413994817773590),(1449,27918336094),(1450,4722929484506018873373),(1451,34456525915544701768908806),(1452,15200693646216236204092),(1453,136351656902713),(1454,136905506857170),(1455,3514711),(1456,4722789854223926706202),(1457,4722789853673566847002),(1458,1058459725509836934),(1459,4722789852024635015190),(1460,38690090763120168722120729),(1461,118761685926023),(1462,13893189767),(1463,1035948325181448397),(1464,1950088878576943126),(1465,8486475169637500305608),(1466,1035945575932575944),(1467,886441239347285044121161228386),(1468,72541379032622560979910735),(1469,16309199026),(1470,13208413754460270772294),(1471,136904701575337),(1473,136904701305001),(1474,136905506611381),(1475,36272091640024608841203764),(1476,1044962121505947848),(1477,127007485976711),(1478,127007485927559),(1479,1121530463808970968),(1480,1139547611231781084),(1481,129758144356491),(1482,94904624852840169098043423),(1483,1058472370632253645),(1484,12765561280205473407007),(1485,1062978718904475848),(1486,74961333870937287085834423),(1488,1135043461848400082),(1489,891425031574052344718489616454),(1490,1121528814004240556),(1491,1085497268340605101),(1492,1121530461929537689),(1493,16175169641),(1494,1058466323049701515),(1495,108208048433055081740124230),(1496,11437373169657520209951),(1497,73752592536779443454320793),(1498,1139544312226996437),(1499,1062978719307120844),(1500,851282595832750218),(1501,9150675063626660503759),(1502,136905372827879),(1503,23879015370781403396653070),(1504,8634116677871190270156),(1505,1053962173465329862),(1506,9298244509316563935374),(1507,9335151511563212128460),(1508,1842020078430904330),(1509,123623216985036756824997898),(1510,13892698187),(1511,9187573055923462799573),(1512,195164521971718),(1513,1053937981860438159),(1514,69290938346567771454956415572857290778),(1515,1085496717645291693),(1516,9298280541963685781725),(1517,1878060425422848074),(1518,1139531665762771132),(1519,1139531116342124698),(1520,120960976576539),(1521,1139544860908814445),(1522,109412029908191688335450154),(1523,118761685377159),(1524,14020592919508079771740),(1525,2941275),(1526,2170475350252355925755882562535503),(1527,1139547611231781052),(1528,8486466158039729242251),(1529,579425459663930110101102878920),(1530,70730646931632093518201032),(1531,63145348290971402350547985950191345693),(1532,1135039063265091786),(1533,1135039063264952522),(1534,12618090910408166268998),(1535,198467486580808),(1536,200666509836360),(1537,7707632599820903830494030546501704),(1538,3911169165215450349574),(1539,284758853980834210783664201807),(1540,127008090284239),(1541,1085494517279613073),(1542,986399382491603083),(1543,129207382008015),(1544,103916265373864),(1545,30830486416546749686562822),(1546,76473745650166570851860680),(1547,9335174027361318961352),(1548,120960976576587),(1549,102264245706810),(1550,118207567044691),(1552,1139543212648267957),(1553,9335169527061367455956),(1554,544757697290793403921059741836),(1555,118211594018951),(1556,129758144471245),(1558,139104530129109),(1559,132506990731433),(1560,7627077366491404415415201427030088),(1561,972895731106177177),(1562,139103053611165),(1563,9335137998565105172637),(1564,1139543212715376813),(1565,9187568539678377894089),(1566,16309231829),(1567,1085466478122434705),(1568,9335169527061367455961),(1569,118761684885575),(1570,8929206035155875692742),(1571,12765561280206010277919),(1572,132506654941382),(1573,132506655056073),(1574,15089792453708613804042),(1575,118761685925911),(1576,136904701567177),(1577,132506990485703),(1578,972895730300870809),(1579,1040450275608436886),(1580,103375480398456633684475911),(1581,1062978719307120841),(1582,972895730301067417),(1583,1044962121573015718),(1584,139104529850546),(1585,76473450488742895968469198),(1586,1058466873409249419),(1587,986374640459923590),(1588,222108463186019),(1589,132506923524301),(1590,7564079388915934544008),(1591,27808651527885493341773846),(1592,986406530055225478),(1593,1085494518219440332),(1594,198465338834984),(1595,134156727836887),(1596,1139545412074275037),(1598,70124486732194071539032209),(1599,15503794342),(1600,1135043461982617789),(1601,1040450275608019079),(1602,9335137998014275797193),(1603,1139543212648243401),(1604,139104529899701),(1605,968358042658750598),(1606,118207768879242),(1607,63475173277808086433841299),(1608,8929215044004330766538),(1609,103367400792108542938767439),(1610,70425832635282603967086726),(1611,132498466873393),(1612,1135039612953878729),(1613,118761684885527),(1614,120960977158219),(1615,9335169527061703000269),(1616,599233709292125307270466224332),(1617,1139514622124392616),(1618,121510733349021),(1619,1040450275608092807),(1620,1139547611097555175),(1621,1044962119358202024),(1622,1139544862318362829),(1623,136905572950073),(1624,1058466323184050376),(1625,12618090908207934595091),(1626,132506923425997),(1627,1121528814004502732),(1628,136903762043084),(1629,136904701501641),(1631,1044962121707339982),(1632,136903761952921),(1633,76171514204273961841959128),(1634,9298280542513911234761),(1635,1139539913106604205),(1636,1139541013624946888),(1637,990912328638898323),(1638,104580717454789894455574554),(1639,1139547610493149365),(1640,1139544860908806325),(1641,1139547609687875765),(1642,4722888963654916227154),(1643,1121528813937426601),(1644,1612416766616059942),(1645,108208048433055081739894822),(1646,134706416558269),(1647,1139540462862180509),(1648,1139539913106366621),(1649,1121528812863414441),(1650,9335174030111171870889),(1651,65288746528717261354746001),(1652,1139547611365474472),(1653,797232803033186448),(1655,139100905865373),(1656,133605361115283),(1657,1085497268139040913),(1658,139104597278893),(1659,130306826453197),(1660,9335174031209609765079),(1661,626472924476854018960980017339),(1662,1121529911972421813),(1663,1139544862318100653),(1664,76473745663681218024734920),(1665,76473745663681217957617864),(1666,129206509478086),(1667,124829228345221518832894039),(1668,109412398870107956041179215),(1669,76171255940846431313248463),(1670,127558852731087),(1671,1035947225669820618),(1672,1058466323519676623),(1673,1040451924875927757),(1674,8929215044004330725581),(1675,1058462474557808840),(1676,1058456975590146186),(1677,7416311777693990502540),(1678,9335174029561080512725),(1679,76473745650164371560169672),(1680,932356186828841099),(1681,134704336044232),(1682,932325396946477190),(1683,113809252556943),(1684,120410416398475),(1685,986399382491603098),(1686,13651153627726985224245),(1687,1135043461848137906),(1688,1058466322848366766),(1689,15772278923),(1690,127007486197961),(1691,1058472920723677391),(1692,14020088512500852293692),(1693,25995004526041467670028294),(1694,121510666248348),(1695,10551929453568162258958),(1696,1612398074985767010),(1697,819750800968704143),(1698,36272091640008665385730100),(1699,13893156879),(1700,121510599155912),(1701,127006881923177),(1702,38689094629935189449990173),(1704,63140926257734053179022696360545189960),(1705,70374918914080),(1706,1058459721684623494),(1707,1094493471136735379),(1708,136905506873557),(1709,1135039612953886923),(1710,1121528813870309583),(1711,9298280541963685626060),(1712,73446966471072129072193565),(1713,1139543212648243404),(1714,1139544862318493869),(1715,139104597450925),(1716,136354006221005),(1717,86441553801713007995387935),(1718,1117020815256895700),(1719,5132063720829772909830683879964879),(1720,851282596369686674),(1721,113812742193227),(1722,10588913034053053702170),(1723,139104396075184),(1724,47688366808428672603897123629693132814),(1725,129207314800733),(1726,1040445326933483655),(1727,13355924648406880313355),(1728,127007486042247),(1729,1094495670428213395),(1730,1089990971155439762),(1731,1040449725315375251),(1732,1117024664487141574),(1733,1121523315305160857),(1734,132506654941353),(1735,16175128745),(1736,100067437764751),(1737,1121530463137489065),(1738,113812943519879),(1739,12618090910408166268950),(1740,968386083359547545),(1741,5903674262249538740366),(1742,1058466322848276625),(1744,9335137988668561154249),(1745,9335174027911947329752),(1746,9335174030110232346825),(1747,1139547609419415733),(1748,232749654376493142173167067150),(1749,1139544312226742453),(1750,4722789854223926640666),(1751,1085495068377907400),(1752,9335174030110165246157),(1753,70730278001255868154872008),(1754,9335151511563211866289),(1755,9298280542513306992820),(1756,1117024664621359281),(1757,104575551798932480008347677),(1758,116009685147786),(1759,972895730904776839),(1760,131953610326070),(1761,131955221250102),(1762,138553297944777),(1763,114852675792881974466011165),(1764,1842004685268148230),(1765,1824007878944710662),(1766,1639378441600868396),(1767,1058459725644292241),(1768,132506990272655),(1769,136905372786886),(1770,932356186829086859),(1771,981904030141407378),(1772,1085497268340605103),(1773,32039412254177976394047494),(1774,120960977551507),(1775,1139544860908757149),(1776,127558852403369),(1777,316941063208429079672444764192),(1778,8117414157133615882380),(1780,139102986313901),(1781,128107668996300),(1782,8966158070648139268300),(1783,136905506644149),(1784,132506990387373),(1785,94905289007702009469853725),(1786,5801308944722386652897029327806496),(1787,1040448076048335047),(1788,76473081472792229632860314),(1789,10200817695),(1790,62569364433376044695765126),(1791,968387732895309959),(1792,1139531116342476954),(1793,98416425255046),(1794,35063091988392191936053318),(1795,972895730300936330),(1796,4722830383870988599310),(1798,8634058125027981770890),(1799,1094490170655686802),(1800,114852675792886373519163437),(1801,8486470663288824971407),(1802,133605361377458),(1803,133605361377461),(1804,8966104026351219949714),(1805,1040440377788973190),(1806,130306021105806),(1807,65288783381671362860073107),(1808,968391031765778567),(1809,127007485845639),(1810,32644945066125572801159182),(1811,1040450824424702118),(1812,127008023109798),(1813,65289927079803932852248712),(1814,1040449725651321031),(1815,8523364149785366216838),(1816,1666447868322136114),(1817,31131758528153741401669642),(1818,9335151499467107565724),(1819,13651113095330943262802),(1820,111829918476942290041921591),(1821,1878064824006098994),(1822,4722789847626051567654),(1823,11437499272096421175334),(1824,977399330801049742),(1825,128107534688406),(1826,15503319175),(1827,1139531115805270173),(1828,1089992620221554834),(1829,9335146996416699236506),(1830,136905372786854),(1831,11585118260682304167978),(1832,1040450824827379878),(1833,1049465171377447046),(1834,1035947225669755014),(1835,136905372827849),(1836,15772262570),(1837,1966159),(1838,12617969311018801094687),(1839,7563957791726800871560),(1840,1966286),(1841,10604380193),(1842,131955221053470),(1843,120410416210059),(1844,106390195055571873393016861),(1845,132506923262125),(1846,792710509358227487),(1847,133055739748507),(1848,119853948723275),(1849,1687569),(1850,1687696),(1851,1179727),(1852,126458199138375),(1853,1966224),(1854,15503507527),(1855,995415378779332754),(1856,139103993028781),(1857,139103992930477),(1858,1139543212648267893),(1859,4237642543515028428393852329292736487647207468),(1860,73450730012249808406995078),(1861,8486321992267675230262),(1862,27506272503543844001349638),(1863,15503507561),(1864,6494015110253986848910),(1865,65289927304997658451706002),(1866,130304208887976),(1867,132506923163821),(1868,16308969653),(1869,13577348635934797389872),(1870,65289410570967669760229521),(1871,9298240007368082956458),(1872,1139547610761617589),(1873,136905372410025),(1874,1139544862318485692),(1875,1139547610761887925),(1876,12765628834750780792858),(1877,990912328639144093),(1878,4908912642396202648349303235002568),(1879,9187460452737296728210),(1880,13355929156955920621615),(1881,1135026963468754974),(1882,15503925449),(1883,136904701190310),(1884,614090803705735650221237837995),(1885,103915929870504),(1886,1094492921112117382),(1887,1121530463943221429),(1888,8892398125847945208020),(1889,139104060145757),(1890,1121524415823773900),(1891,8043694749126906568850),(1892,9335151509361906786461),(1893,8597218685024632193230),(1894,134704335896755),(1895,86867525984283),(1896,34457559077345613054541847),(1897,8634058125027780444298),(1898,102266997989527),(1899,1121514518809747640),(1901,918845935957803149),(1902,65288783476248604570755208),(1903,1711436585662898236),(1904,75263159357832243644145800),(1905,614088687900872197106937569428),(1906,119311374590104),(1907,120406858768467),(1908,13208386729564038815782),(1909,108202698242195238399959087),(1910,224308023345251),(1911,11142887295272188502030),(1912,126458200178759),(1913,113810930253963),(1914,1117024664486740134),(1915,2103172047373022330904),(1916,1062978717159375020),(1917,968386083560824967),(1918,1121523863249158325),(1919,113811198722191),(1920,1135039063264690346),(1921,3383424),(1922,13355924648408021327914),(1923,129207314800775),(1924,139104395591853),(1925,74961333870937287085711431),(1926,128103306305670),(1927,7637744776267170939016),(1928,9335169527061702738093),(1929,1135041812513841332),(1930,9150404784419448447030),(1931,13872496542763753201720),(1932,1094495120471548039),(1933,15089576277628300705802),(1934,990912328102273181),(1935,995413729243398294),(1936,1139547609755197624),(1937,284758551638698843234070356047),(1938,9150404799263593086998),(1939,132506654679185),(1940,11437499272096421175318),(1941,1121528812594897041),(1942,1094495120404078731),(1943,75264635254996223537774744),(1944,981870484633411611),(1945,708167594684214036332414230542),(1947,1139547611231748280),(1948,9335174027362258354361),(1949,9150422813659686715424),(1950,711654509138894875),(1951,7896044219949998620695),(1952,8633652737832016035919),(1953,1094495120403939478),(1954,3431472739662302363654),(1955,1094502817254269129),(1956,1094502817254269082),(1957,233104854622302),(1958,100949106358957323512569887),(1959,11437373169657520111647),(1960,7969961829223145488518),(1961,11437247068317056942099),(1962,1819518574713471015),(1963,9187311814154826997899),(1964,16443154561),(1965,5111707026057354508643886771110033),(1966,9187564045425672904857),(1967,747786514375139103323181146126),(1968,109412398870107956040917039),(1969,837769598330101899),(1970,72541969418522507976229004),(1971,1067448230181216398),(1972,6936696433977169379421),(1974,222659493994568),(1975,1135039063264673837),(1976,224308761436232),(1977,222109000056931),(1978,10847144907794660253719),(1979,15089702393262884872232),(1980,1842038771873669164),(1981,12766061180315008196639),(1982,8966090515553948483766),(1983,129207314800655),(1984,120410415964299),(1985,1094495670428459155),(1986,127007485730951),(1987,626471110792909137843655917724),(1988,1914089222441812010),(1989,1058466873409659027),(1990,1040449175492542607),(1991,1040450275608486038),(1992,1751932692720738310),(1993,1121530463808970936),(1994,136904701239465),(1995,4612194984015730294826),(1996,1139539912234213546),(1997,1085496716705767594),(1998,1085496717511073962),(1999,113813010915503),(2000,1094494570581213330),(2001,132506654941360),(2002,1751930493697449994),(2003,66498926925102680015872140),(2004,1139547611231649980),(2005,14314948153214964662301),(2006,9187577545777181294761),(2007,1612416773058781222),(2008,891425031574052344718489354278),(2009,13208954221050171277350),(2010,132505983983792),(2011,11437526291494759424041),(2012,6288294709540321106910483858055195),(2013,17833574498879822037737478),(2014,2596457942689168883803926728884255),(2015,299598718729367594470465421318),(2016,117581244339748101895807014),(2017,3911169165217732329512),(2018,1139543212782420168),(2019,8195009592078595304595239553302568),(2020,1360184397399375886),(2021,1139544860841803964),(2022,1823983689688825871),(2023,11142099159290017587238),(2024,950361788171845811),(2025,1139544311153205436),(2027,132506990272657),(2028,9335169526511544615112),(2029,9335110968720131473565),(2030,8892109854235006476430),(2031,113813010768017),(2032,139104060121269),(2033,111829881547431942942285874),(2034,76473745654671270997614792),(2035,1139544861981777981),(2036,9335174031207529119901),(2037,626472924366146514227314466984),(2038,1139543212647915689),(2039,139104529866933),(2040,1139547611097522349),(2041,76473745650166568704188588),(2042,1121523314298642585),(2043,38689869460746878073782314),(2044,1010267275345448851108805279782),(2045,86441553765684210439553055),(2046,42041724006837904197098694317402849483),(2047,13356375013869389955087),(2048,65288746582760457151651976),(2049,73148646198809850488078374),(2050,138553095553056),(2051,127558852329543),(2052,66497856824778177679360139),(2053,788210208870621318),(2054,131957099675727),(2055,108202661326189092844003375),(2056,136905372278929),(2057,1121528813869981841),(2058,626472924366146531820909822121),(2059,1121528813870096557),(2060,62266099888730169598541846),(2061,1049431081818857606),(2062,9187577548526832779416),(2064,86441664446142054620454934),(2065,1139547609419391129),(2066,9335174031209542631636),(2067,316941063208429079121145102367),(2068,139104395567249),(2069,1085466478122467473),(2070,132503232192657),(2071,12618469225971206258775),(2072,38689094625429387980562457),(2073,1094495670428688586),(2074,136905372827817),(2075,9335137998015349203089),(2076,12765709898993511907343),(2077,200662080110598),(2080,1121528813870317752),(2081,15827716260403152658446),(2082,9335169526511208923336),(2083,7563885732482690171016),(2084,8596943934656338837640),(2085,10469253151),(2086,576512435457466394),(2087,5132036475266362384403459457794188),(2088,6383294111765278867592),(2089,76472675437228434505547921),(2090,7637672708777528352904),(2091,6235720156976579199116),(2092,6309507128873035325576),(2093,981886983952621703),(2094,66498483964537087903039633),(2095,720655664368648241),(2096,39216688545571643131650155491791970444),(2097,66196547657538609962229900),(2098,55617266144289887205113992),(2099,6235751686022261489800),(2100,9335174031210683146397),(2101,1486246157188947978),(2102,224308761436239),(2103,62266099888742816264470560),(2104,38689869402176441069002778),(2105,66801010567343725257851016),(2106,131955221282874),(2107,1121529912375025817),(2108,1121530463137374361),(2109,65289853400915678606860438),(2110,75263491412736369298186390),(2111,111829881506892948957519927),(2112,720655664367935503),(2113,5111711970866114490478215791067284),(2114,139104395698349),(2115,1099011912224940214),(2116,1824007880823758854),(2117,1139547611097522381),(2118,1139539912569774280),(2122,6494033124652764766344),(2124,98967926169768),(2125,128105185681579),(2126,108203104088588605979025455),(2127,71334740848004539675189385),(2128,708177872841491411418101317646),(2130,1139514621117661341),(2133,1099011914372686038),(2134,2596455474971368998528150510698528),(2135,9335137998012329345196),(2136,284753715345052498618726211606),(2137,1135043461848441042),(2138,113809856544902),(2139,66800715464475091397607563),(2140,9298140900131283918875),(2141,72846414748459278966317232),(2142,113812742217867),(2143,851282596570955932),(2144,1117012018358452376),(2145,129206173786251),(2146,9150553451042148909206),(2147,14905478146905801613352),(2148,8043618171433854951451),(2149,3874072990348069928984),(2150,1035937327380496551),(2154,38690238436166247341867100),(2155,127005875380393),(2157,34456636605016344422055954),(2158,963872585039945786),(2159,76171182140358783877128334),(2161,10604445729),(2163,9663946777),(2164,12282167329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c45e81150bbd 0xfac47584c51142 0x244c47383e911fe 0x273c595807d1266) (w 0x1f62e380ed0412 0x7e20b0c3eb113d 0x29da0e6c2631aea 0x157c27341d989a6)) (q (w 0x152c269880683b7 0x43c2a782630a92 0x2aac80c845912e2 0x1674403c915123a) (w 0x227c1f688e9139e 0x228648c826302c2 0x3b7c475c3c71eb5 0x153428386cb02ba))) (q (q (w 0x12e420384e70a8a 0x12f4254817701ca 0x27d43f384d31d52 0x2d4c4448b09141a) (w 0x248c48e8aab08b2 0xfb473190e3124a 0x1a8c2ce852d11d2 0x3b44808915139e)) (q (w 0x171c03e81611142 0x1f65ec891904c6 0x134c1128f411229 0x57657b859d1742) (w 0x170c57f83071835 0xfac57b80ed1206 0x22861f6889e82c3 0x98c47489cf100d)))) (q (q (q (w 0x5860b088a10b3a 0x15c45b984d31e81 0x16740b0891521c6 0x1f40ae89cf1b8a) (w 0x247a03ec9191142 0x894492891d0f6e 0x57603e859d122a 0x269a0b0c4592019)) (q (w 0x1842112c6bd16d6 0x41d212bc42d04ae 0x1ede03e80ed07d6 0x12a2403c2ab0789) (w 0x40320b0c26302c2 0x3af411248a19d52 0x5843f38888844b 0x8e414e806300ee))) (q (q (w 0x2dfc20389ff044a 0x37bc24c89cf1c36 0x8961319075122a 0x142168e070c21) (w 0x89683a83e9044a 0x238c45b81152041 0x130c45bc26311f6 0x238e2f5881f131a)) (q (w 0x82403b8a0b02c1 0xefc4d3852700c6 0x14f435e83350782 0xfa448a8e1b080e) (w 0x15c42a78def139e 0x2724450416184c6 0x5dc0cd90e30bd6 0x66e131854f122a))))) (q (q (q (q (w 0x149c10483ed11c5 0xfa447489150336 0x273c2ce8161000e 0x15c42a78def0932) (w 0x2adc48e416184c6 0x26344fa8925116e 0x438c2f5881f102e 0x153c4e788e907da)) (q (w 0xfa413189150ae2 0x41d41128161078e 0x5743db8af70b86 0x11e42e380ed0b3a) (w 0x24f20b0c91900fa 0x12a20aec07d02ba 0x98c22c8b091886 0x153c2b88b788337))) (q (q (w 0x247458484d316e6 0x167448a895307da 0x3714076815d20ea 0x1f648c807d02c2) (w 0x57628c851f16e5 0x23ea03ec0c900f9 0x3cba064c945048a 0x14642928cfd15fa)) (q (w 0x8967c3807c82c3 0x66a23cc263110d 0x1d7a0cdc8890fce 0x227c1f6859d143a) (w 0x30cc45544999232 0x171e3e7884a8a4f 0x41ba112c2250931 0x134c1f68f1f07d6)))) (q (q (q (w 0x24542ce891d1612 0x2c0472d449984c6 0x3f6c03e475f8b82 0x287444f85c10932) (w 0x126603e82251232 0x24720cdc2630335 0x23a4555819b0ebe 0xfb4871856f07d6)) (q (w 0x246448a8c350932 0x89450e889f0b3a 0x98c416419b80fa 0x58628f8160844b) (w 0x58471a83b51411 0x1f40cd86d5113e 0x14646518e3482c3 0x27f457e839b0d6a))) (q (q (w 0x1b5444f81610ae2 0x7820b0c07d0336 0x56c0af800b0346 0x29e419a8e431df6) (w 0x3fa434282cd1412 0xf7c65c87090c66 0x30d42e083bb0daa 0x5842e085bf19f6)) (q (w 0x1f603e889f0336 0x1f603e83e9113d 0x1f45b9815d1d59 0x57e13181f682b7) (w 0x14d20b0c26303f5 0x98c2f5419b84c6 0x7e613181f883ef 0x161a0fdc26303f9)))))) (q (q (q (q (q (w 0x98c2c241fd84c6 0x14d613185828933 0x14ea29cc2630a71 0x98c29b453b84c6) (w 0x160e13185888a6f 0x28f2254c2630951 0x98c518458584c6 0x16261318b108b0f)) (q (w 0x2d9a2f5c2631609 0x98c5b4468584c6 0x1ede13188808ebf 0x2d4a39bc2630e6d) (w 0x98c4ca47cf84c6 0x22061318888905b 0x2d8a443c263166d 0x98c274488984c6))) (q (q (w 0x1dd6131877489d3 0x106244fc26317ed 0x98c6a6441984c6 0x22de1318dba9143) (w 0x3352471c26312f1 0x98c4be48fb84c6 0x21fe131887e927b 0x21f24a2c2631e65)) (q (w 0x98c5b0487d84c6 0x25c61318f4a92a7 0x264a4bcc2631f2d 0x98c5ea497d84c6) (w 0x26561318fbc9327 0x279a4e4c2631fed 0x98c71e49e784c6 0x282e131902693ff)))) (q (q (q (w 0x40624f6c26313d9 0x98c8264a3184c6 0x29de1318dac947b 0x36a253cc2632061) (w 0x98c8384b0584c6 0x2cae13190ac9623 0x297244ec2631139 0x98c86a4a5d84c6)) (q (w 0x2cde1318e68965f 0x2d524bdc26312f5 0x98c0594b5384c6 0x2d5613190028167) (w 0x35a5b0c2631999 0x98c4b340d784c6 0x2d461318b5092cf 0x20625b1c2632041))) (q (q (w 0x98c6f1481984c6 0x2d9e821882c84c7 0x20ca4b3c11712cd 0x2d7c29c4b6996e2) (w 0x229c45188d296f3 0xdc61b889b09147 0x8e2453c4591c49 0x34025c0c88d0db2)) (q (w 0x12a24e0c6d51382 0x2e9a3f2c40f0fca 0x2ba435c4b9f8ce6 0x2e9e36b85190e1a) (w 0x3a4a5eac9e50a75 0x12cc219847f0012 0xfcc4744bf7896a 0x41041ac8f129837))))) (q (q (q (q (w 0x1940f14c1f971e 0x15842b287d69857 0xd661ac839e8ac3 0x348a2b2c1451b7d) (w 0x310e388870d0c66 0x1c341bf83e91d99 0x18ee721863a98f7 0x1d4a65ec17d03f1)) (q (w 0x3943e64ccd8222 0x9a416c4cd58a16 0x144c06d87cc99db 0x33ee27c8b308a27) (w 0x31f2691c2cb03cd 0x31f6129862b072a 0x2c926a6c6e1171d 0x57a6a7cbbd058e))) (q (q (w 0x36e088815501b6 0x3baa6baca3f02d9 0x1d6c4164d9f8c26 0x3526d6c1fb1b53) (w 0x36ee03881e302ce 0x378e032819903c5 0xf26f3c2350c7d 0xa4c4444e0b889a)) (q (w 0x1cc46f883e49c7b 0x39a62228afa87cb 0x16623a1c74314f1 0x12f47464ebd8362) (w 0x3b666cb89189d9b 0x12a276fc9990a71 0x28342c149ef93de 0x1ac440285829e5f)))) (q (q (q (w 0x3cd605989229e67 0x8927a0c6c11249 0x2f540fd4f4b89ba 0xe0c1c3884e9ed7) (w 0xc740be8b40870f 0x3e5e18e8b409f0f 0x26fa7decb5f17f9 0x160a4dfc18f02fe)) (q (w 0xd543974fd589ba 0x3fde7f0870c9fb7 0x253a801c39911dd 0xc14474500d8bda) (w 0x407e4018582a033 0x19b25f6c5ed17d9 0x124423d5021a076 0x33c02a8074a04f))) (q (q (w 0xc1c78750318966 0x124410082269e1f 0x432100c9cf0b82 0x30cc09a817101de) (w 0x3bc2a4410d8456 0x65c11c813d146a 0x8ae2328e4682e3 0x5c4115850503fd)) (q (w 0x2882086c9cf021a 0x1274234800b01fe 0x434113822900e6 0x3d6411c89630402) (w 0x79c6f290b480e7 0x23cc55f410d8b82 0xfa44808897123a 0x275448c85051d26))))))) (q (q (q (q (q (q (w 0x258c4e7800b1312 0x12446f441719cc6 0x5c400480ad0966 0xc04474896305e6) (w 0xe1c42d4171939e 0xfb447789011542 0x247449088ab07e2 0x120434587151236)) (q (w 0x5c44e78a85055e 0xb14542810d01d2 0xaf44748073210a 0x101401d82390602) (w 0x1a5c35f8f5912c6 0x410438686330c6a 0x273c37889fd0e22 0x1c247ac82388077))) (q (q (w 0x395c31980738cfa 0x3f8411c40e9939e 0x3a4202867b021b 0x287401d89cf04f6) (w 0x19ec34c87031aca 0x273c13d80e9080a 0x3f1201dca1d0076 0xec34f869d0c66)) (q (w 0xee4db89cf143a 0x1cb40b8d0850471 0x1c3457e866f1fc2 0x26dc50e89cf0dc2) (w 0x248455088ee83ff 0x5c2100c91b123a 0x1c3457e822b86aa 0xec4db8a1d0dc2)))) (q (q (q (w 0x14643974387939e 0x23ce4e78a1d0dc2 0x23bc2f687591e51 0x1d6648d891d1242) (w 0x3d5c81180ad17ed 0xfac1f689f10472 0x1d64480872f19fe 0x1c243098afd139e)) (q (w 0xddc087870d0702 0x15242a28b6b080e 0x7fc616838711e6 0x28743708d4d0e1a) (w 0xec2008403136e 0x12447cf403b939e 0x26dc4e78cad07ea 0x421418641ff8746))) (q (q (w 0x18d40ff872d07de 0x32e434e86990e02 0x7fe01d89b7139e 0x18d41f98d670619) (w 0x1a7434c81ff0e02 0x26dc4e78cb90cf6 0x328c39641ff8076 0x24021bbc9cf1d42)) (q (w 0x1c0431a837703fe 0x26dc65c867b0d32 0xee50e803b139e 0x256c15683eb0555) (w 0x28c77941ff857a 0x2dd2154c2a9055a 0x256c33d863308fe 0xe1e592869d0d3e))))) (q (q (q (q (w 0x26da3accc110e19 0xec4e781ff070e 0x2bf43ac41ff943a 0x1d664d9872d070f) (w 0x395c2028bbd172d 0x23cc370875891e7 0x26dc337803b143a 0x23ba0ffc1ff139e)) (q (w 0x2fd23acc9211f2e 0x2c9434f867b0c66 0x273a4d9cd770d3a 0x1a5c79c422b8456) (w 0x3d643844a219366 0x288403986989543 0x3a8c4e7803b0456 0x18cc6d14073943a))) (q (q (w 0x2fd634b8710957f 0x273c3988a9b02e1 0x2a1423f849102e3 0x1a645ba863517e2) (w 0x1cc5fa8e57177a 0x287401d89cf1366 0x2c52039c9b703fe 0x7fe4e786e10b6a)) (q (w 0x3a258acda513e1 0x1194202863319ae 0x273c58a89c11922 0x5820ffc9b703fe) (w 0x2fd673188d71146 0x328e7ac839b0e25 0xec50e81ff00e5 0xfa44c68bf480e7)))) (q (q (q (w 0x190c480884707da 0x246c47485ed1c4a 0x3ea44908cbb05d2 0x196451f82f30076) (w 0x1dc4e7844b0d32 0x247422989b7096a 0x28742ba844515f6 0x295c38541ff80e6)) (q (w 0x1e544744d6587de 0x26345fa80ab07da 0x246c2f68643108e 0x196417989211976) (w 0x2bec48e845300ee 0x15d401d8445096a 0x28740ff87231aca 0x28fc4e786990cfa))) (q (q (w 0x1e56039844b136e 0x3cdc35c8ea315d1 0x162c3918d650f2a 0x1a6433e8a3f03fe) (w 0x15d44e789b70896 0x8aa0ffc073143a 0x1c2c3caca1d1d46 0x1a6450e81ff0e4a)) (q (w 0x1cc4e789b70896 0x11144db84ad1b42 0x235a0ffc073139e 0x1dc1018e6303f2) (w 0x145c7008177096a 0x11942028073139e 0x30f44904ae983fe 0x2a7c32185ed17eb)))))) (q (q (q (q (q (w 0x247448d8ae90eda 0x196423884531ba6 0x7fc232840515e2 0x2ba650e89cf00e6) (w 0x29d448087bd1835 0x259c4554d65923a 0x245c6b28e6311ae 0x2ba42038a1d1982)) (q (w 0x196470083c702ee 0x148457885170e5e 0x153c01d89f1080a 0x114c4e781ff00e6) (w 0x259e4db847108ca 0x377428b8d030a05 0x1cc01d89f1151a 0x26dc4b389cf03fe))) (q (q (w 0x2ba66ee800a92cf 0x18224b3c9671439 0x14847c98a5705ce 0x2ef46a7867b080a) (w 0x2dd425989b30c4e 0x1cc0ff8a1d12ce 0x14da173c9cf0076 0xb9c4db49e593ca)) (q (w 0x28645818bf285cf 0x119c6b189b69433 0x2bc61738073139e 0x273c5f88db108fd) (w 0xb9c6a489670076 0x26dc57881ff00e6 0xec4e78af11432 0xee173896703fe)))) (q (q (q (w 0x14847c987950e5d 0x2ef46a4867b080a 0x1cc4e78a1d136e 0xee01d82e703fe) (w 0x23a2039c9d51231 0x1d422987bd1e1e 0x1d632c8f810b26 0x7404f830705e1)) (q (w 0x1ef403a88e91c16 0x1d632c859702ee 0x12d4667809d1145 0x14dc2bc84070896) (w 0x153c26985170336 0x7fc03a8ffc83ff 0x114c321884113c6 0x32e448b8d0f0552))) (q (q (w 0x240433d86591982 0x17b41f083c719a6 0x24741a98a091242 0x1e547c9891b0cde) (w 0x19f411c8f590e5e 0x26dc80889cf02e2 0x1e543868a1d0076 0x19f411c8f590e5e)) (q (w 0x28744db901102e2 0x273a03ac9cf0076 0x7fe4db8a1d162a 0x8e47ac86970e11) (w 0x273c0ff89b30612 0x28744db803b2022 0x11fc1538a848553 0x3a845ba8bf10922))))) (q (q (q (q (w 0x3d645c782a91cae 0x26cc18483070472 0x404403a89cf03fe 0x7fe50e803b136e) (w 0xc2411c8f591fed 0x26dc80889cf0d3a 0xfd2154ca1d0076 0x2745e981b9078a)) (q (w 0x40c42a4809f0126 0x146434b8393069a 0x1c2438690231646 0x1c8c11c8bc3080a) (w 0x19f433d866f0e52 0x3a458a8c350552 0x404403a89cf03fe 0x3a650e803b136e))) (q (q (w 0x3894480832b0789 0x1dc04c8bd30016 0x12d485e84530b1e 0x24742228da1095a) (w 0x19ec3378729080a 0x8e417989cf0cb2 0x2874808851f1e56 0x3a47da830711d2)) (q (w 0x7fe4db803b00ea 0x433404e837f07e9 0x343c25684b30a82 0x3a843968d49069e) (w 0x7fc72b8bbd1fc2 0x3cac18382391eb2 0x4044074851f1f6a 0xec4e78a1d136e)))) (q (q (q (w 0x1d648a803b80ea 0x301c64986590ff9 0x3aa2074c5ed081e 0xcfc3b483ab0bca) (w 0x212c18087d30472 0xa3c149866d11d2 0x202454f8a6d1e0a 0x1c542fe88311056)) (q (w 0x1a2c50e86f1139e 0x7fe2f68075136e 0xaa627183211e65 0xb9e14b828f2041) (w 0x138e1d88fe71d51 0x211c422875d1012 0x1c5415482e71e0a 0x1444355454188b2))) (q (q (w 0x136442088431492 0x1d1417389f91e0a 0x104c2a081930322 0x273c38a81ff0816) (w 0x17b403a89b70d16 0xd142888aa883ff 0x190c4208a490afe 0x64c14b84e2868b)) (q (w 0xaa60c882a889c7 0x13642c183450a69 0xaa43a9886b0fae 0x17f400c840b09c6) (w 0x1d7443988090bfe 0x190c4238841108a 0x184c380863503fe 0x120433d869d0d32)))))))) (q (q (q (q (q (q (q (w 0x17b407489171972 0x26dc2a789cf0e2a 0x1d422c8a1d0de2 0x32e40768cac8033) (w 0x248436a8c3d111a 0xec4e789190032 0x1c2a00cc9b7143a 0x340c07d83710896)) (q (w 0x3a636a8a090d6a 0x235c3ac817d1185 0x23a418383f31cc6 0x245c39782010b7a) (w 0x8e465c822b199e 0x19f433d838104f6 0x1bc434c869f0e16 0x247400c80e90d16))) (q (q (w 0x28744db83a31236 0x36c46d940ed939e 0x1c8c07641ff93e2 0x112c72b856d1942) (w 0x3a40ff83ff0802 0xec4e7891d0032 0xe8c48d89b7143a 0x19bc6148db08033)) (q (w 0x28744e780191ac6 0x1c041bb4019936e 0x19bc4da80e9a06a 0x3b64db8a1d139e) (w 0x26dc50e80e90d31 0x248436a90aa81d3 0x153c4e78919180e 0x80648b8075143a)))) (q (q (q (w 0x16f44c6820b16c5 0x8ac29c872f0ffe 0x23a413d88d71146 0xfa41f5870b07da) (w 0x273c03a89b7143a 0x1c8c6504345922e 0x112c1a283718daa 0x8040ff8401147e)) (q (w 0x330465c8917081e 0x247407486590cf6 0x246c00c890101da 0x28742a7803b139e) (w 0x273c5028075136e 0x664db8a1d0076 0x3ec11c83971361 0x273c50486b5069a))) (q (q (w 0xa4c48e40e9943a 0x273c1e3894b0762 0x3b648082d1136e 0x7fe455811911dd) (w 0x80615d82b50761 0xd161f5895d1201 0x23a21bbc31d06dd 0xfcc057440b87d6)) (q (w 0xe0456b40af840e 0x9142f68ed70c06 0x24741ba891b16e6 0x151420388e90076) (w 0x112e00c8549021e 0x2e3c271cecb0e11 0x163e5de8b728a83 0x163c225cc850895))))) (q (q (q (q (w 0xec47789cf07e6 0x163e00c85490286 0x3f14477844b139d 0x1b840a183f30b1e) (w 0x287448b85410a92 0x6401d89cf09ba 0x1ad20a1c4d3136e 0x273c225c9210daa)) (q (w 0x134c0a18a1d0bcb 0x273c54d83e48287 0x165c53a819d18c6 0x27c21f2c9cf0076) (w 0x273c48c83e51cae 0x26dc2698143143a 0xf944f886331b46 0x134c0a18a1d1232))) (q (q (w 0x50e4db8019139e 0x273c50e8019157d 0x26dc1f289f11cae 0x2aa21f2c9cf143a) (w 0x1c2448d86bf0bda 0x196420085031896 0x6450b8921123a 0x11f40048453143a)) (q (w 0xec4e7866f0cf6 0x101437087088c07 0x287400c867b0c06 0x42fc3894759939e) (w 0x27c43708ebd0e5e 0x391c50e8019080a 0x643844795939e 0x216c47447d3943a)))) (q (q (q (w 0x24041f9891b11de 0x8e475e8c4b19c6 0x1afc371872306e2 0x1d643ca84010fa6) (w 0x6401d8a171242 0x19ec33e8659143a 0x1d664e7866f123a 0x2404207831d10b1)) (q (w 0x334c2f688ef122e 0x246c1f884eb1242 0x10144f88d030472 0x184c31986350c4e) (w 0x19ec337891d0eb2 0x28740a189b70cfa 0x85a3acc3e5139e 0x17fc32480e30096))) (q (q (w 0x25dc54c80ed075a 0xa4c430885d0eba 0xabc48088e90d56 0xf1c1ee83f30bda) (w 0x248435f891d0472 0x32b46358a9b0e62 0x305c4f88d031236 0x184c31986350c4e)) (q (w 0x1a82076c9cf143a 0x16e410bc7310586 0x3b434c42af939e 0x26dc0a183e50eb2) (w 0xf9634c89b681db 0x1b843accead09fd 0x273c5c887958e56 0x18cc07680190076)))))) (q (q (q (q (q (w 0x28744db83e50c4e 0x27f41158bee8ffb 0x189c3fe85190eb2 0x273c1f286330c6a) (w 0x28744db80190076 0x3a44fe422b81da 0x3a650e8019139e 0x17f42c184132111)) (q (w 0x1b4c439880910d2 0x190c5548841108a 0x240407489210bda 0x1b8428c833f19a6) (w 0x101411c891b0a0e 0x184c31986350c4e 0x1bc44db89cf0e2a 0xf9648e8459143a))) (q (q (w 0x11642f68ae11551 0x287400c8a171242 0x108c27f47fd939e 0x246c6a68607080a) (w 0x24741f28a170ffa 0x196433e867b0cde 0x26dc00c89cf0456 0x3b448c8a1d0286)) (q (w 0x641f983748457 0x5c227fc9b7143a 0x19345808491206a 0x20ae50e803b139e) (w 0x103c1618b071c09 0x2a6c48b86bf0472 0x273c2c787310e56 0x20ac48e85ed0286)))) (q (q (q (w 0x8ac2f284ff1236 0x40d44db80ed143a 0x1c22418c9b7143a 0x245c35f8bed0c26) (w 0x20c42ce858f110e 0x20ac48e84590bda 0x246c48c81430032 0x287411585e509fe)) (q (w 0x245a2c7c9b701da 0x21cc2fe840f0a82 0x190c30986bf1082 0x11642f687fd1552) (w 0x163c32c866f123a 0x8ac2f284ff1236 0x273c50e80ed1232 0x50c4db80190076))) (q (q (w 0x17f45f5858281db 0x8ae33e8e568287 0x248227fc6271711 0x101428c86b51e46) (w 0x184c3198723123a 0x2bfc34e8d771236 0x273c2ce8b250d3e 0x26dc1838919143a)) (q (w 0x13742f681428a83 0x2404074818f1242 0x8e422c86e119a6 0x19ec48e840f080a) (w 0x184c31986350cfa 0x1a7c34e8d771236 0x28744db89cf164a 0xc1c2a080ed11ae))))) (q (q (q (q (w 0x22c03d88e9112e 0x3b44db88d71232 0x19ec26983e48287 0x35dc76586590cfa) (w 0x273c592869f0d3a 0x28744db80190076 0x1ec4748897060e 0x235c48c89170116)) (q (w 0x50e0a180ed136e 0x8e428d8fdb1885 0x18d433e8c63080a 0xec34f869d0c66) (w 0x1ec44b8307142a 0x50c46b808b11d2 0x26dc0768019143a 0x1efc4f843e5939e))) (q (q (w 0x23a444b830707ca 0x50c46b808b00f6 0x287407689b7139e 0x6458a89b68287) (w 0x35da1f2c9cf143a 0x333c65082391bd2 0xffc20086331382 0x338c1f289cf0076)) (q (w 0x15064db8019143a 0x1b8433e82af0809 0x273c66787090472 0x26dc00c8a1d19c6) (w 0x26d433d8370855f 0x2e3c6a68627177a 0x14ec60c84a886e3 0x1dbc3b889e30fce)))) (q (q (q (w 0x2efa2c7cd3f024a 0x164c700845302ee 0x1efe3378fe48bcb 0x26343fec17703f1) (w 0x17f422988330b32 0x1efc48e85ed0fca 0x184c2f28d031242 0x163c4778541055e)) (q (w 0x14b41b8891b081e 0x28744db80190076 0x235c4e783e50286 0x19ec0b8437181da) (w 0x189c76584eb080a 0x338c1f2803b055e 0x273c50e89b70032 0x8e433e821682e3))) (q (q (w 0x338c0b88633199e 0x273c50e89b70032 0x5c61b8891707ca 0x166420384530951) (w 0x7e408781770a96 0x21744c687e702c2 0x2bf411c421790c2 0xabe00c89cf19ea)) (q (w 0x246c2f689bd1239 0xc7448083eb06ea 0x644e786ab0d5e 0xaba2a0ca1d136e) (w 0x273c397870d06aa 0x33942e842af8032 0xf741ba82391236 0x26dc00c89cf07d6))))))) (q (q (q (q (q (q (w 0x326c357458f943a 0x2a5c74948318b12 0x8e4355839d09a6 0xc7448083dd0b1e) (w 0x5c447783811062 0x50c07688d7042e 0x248437186bf0032 0xdc448b82af0daa)) (q (w 0x163e50e89cf07ca 0x1efc2698e371239 0x41043198ecb1236 0x85c4db803b0e22) (w 0x640a180ed11ae 0xabc36a89210d7e 0x273c1f28371122e 0x180c2a047bf943a))) (q (q (w 0x19ec631840509a6 0x1efc381858f0e62 0x1afc37086d51242 0x5c44778217055e) (w 0x6401d8371122e 0xf940a18a1d136e 0x5c607688d7139e 0x72a10bc67d19bd)) (q (w 0xa1c0ba8173004e 0xc2c1ce80351372 0x377a0e5c63519c6 0x438c0e582391eb2) (w 0x8247318ac1042e 0x3b44db801902e2 0x5c61f289cf143a 0x338c0a18d3f11dd)))) (q (q (q (w 0x26dc07688d70032 0x116448e42af943a 0x12a44da891906e3 0x103c15787710fce) (w 0x18d40b88143139e 0x245c48d8a1d136e 0xabe00c8a1d16fe 0x11640b08a1b0951)) (q (w 0x2464477891d022a 0xe7462288ab080e 0x339457e87110dc2 0x338c0b88143055e) (w 0x18d450b80ed11ae 0x273c50e8019136e 0x2b040e590e2855f 0x3b44db80191cc6))) (q (q (w 0xabe1578209143a 0x18cc6518c3f0d3d 0x26dc00c89cf186a 0x2b0473182af143a) (w 0x8e21f2c0ed21c6 0x408c11c4541842e 0x2b0487183e5042e 0x3b44db8019139e)) (q (w 0x2f6a1f2c2af143a 0x248432c876d0bda 0x3ea439a84591346 0x334c1f0891d1202) (w 0x163e11c8f591842 0x273c2a080191541 0x180e1578a1d136e 0x163c4db8217139d))))) (q (q (q (q (w 0x273c30186271236 0xabc0a18a1d136e 0x246407688d707ca 0x1214173458f82e2) (w 0x104c15486430c92 0x7345df85ed153e 0x25140c789210eda 0x2474480845901d2)) (q (w 0x8dc7ac8c2119a6 0x50c34589cf0e2a 0x246407688d707ca 0x189c48d858f02e2) (w 0x2dca074ca1d136e 0x17b43f289170f2a 0x2484415891d08b2 0x3a411c867d1722))) (q (q (w 0x184c31986271236 0x26dc00c803b139e 0x24641578143143a 0x5fc461403b82e2) (w 0x311448b40e99232 0x2efc203858309ba 0xec50b89211232 0x28344e78a1d0032)) (q (w 0x163c07481f90eda 0x235c1f2814302e2 0x331c48e42a981da 0x1b84154845308b2) (w 0x287400c89cf0e12 0xaa601d81711232 0x24041c0831d1609 0x334c38988ab11de)))) (q (q (q (w 0x8e47ac8ca3199e 0xec50b89210552 0x50c50e8019139e 0x3b446b83e5055e) (w 0x114c52183868077 0x283433781fd0e5a 0x7e40e6876d123a 0x1f4c3198c3501d2)) (q (w 0x28744db8019139e 0x3b446b83e50286 0xec2ce81711232 0x2f5c0e6891c8033) (w 0x26dc61a840501d2 0x3b446b83e50286 0x1b842ce81711232 0x6437182390076))) (q (q (w 0x3a615789cf143a 0x26dc074863318f1 0xec50e89cf0032 0x63c80f89a28033) (w 0x6600c80748077 0x2dfc03acd4f0471 0x3b65c786e301d3 0x1c2433e8ea319d1)) (q (w 0x8e20a1c6990e22 0x5c60a186350cfa 0x30ca0e6cba50285 0x1c3439a839f0a32) (w 0x11a41f884050dc2 0xaa605084b317e2 0x2272157c70319fd 0x1d6c4eb8df5134a)))))) (q (q (q (q (q (w 0x1dc4168881078a 0xe1e23489d500c6 0x127461a8e631312 0x1c34370840508d2) (w 0xbcc00c833b055e 0xc0447482c50612 0x1a7415e8bef150a 0x5c40e690850552)) (q (w 0xf960a186330c6a 0x26241f4833d070d 0x11a424e8c351cc6 0x2fbc00c86e1080a) (w 0xe1e03c81f8867b 0xf9419e82af0e19 0x23a4162830905e6 0x1a7415e8a850602))) (q (q (w 0x734842800b0552 0x50c319863502e2 0xabe2488dfc8553 0x1cc4370840507e2) (w 0xcf600486330e5a 0x3d7c48489ed11d9 0x1b8443c840487cb 0xf9403b872d0e62)) (q (w 0x18cc00c888113ae 0xaa419e88e905e6 0x2a1418081430612 0x1a740e682bd210a) (w 0xabc202433d82e2 0x1cb439886e107da 0x18cc1548009067a 0x1a7418083090286)))) (q (q (q (w 0xaa60b881cd210a 0x1b84202849116d9 0x50c319872d0e62 0x5c40e690850552) (w 0x73626e849882e3 0xfb47ab81b9100d 0x14641f589b31e3e 0x19ec33786971c6a)) (q (w 0x334c7508b15186a 0xd3411b81430c66 0x5c4371870d06aa 0x2fdc03b85848373) (w 0x82e00c88d70416 0x23a43e78a9f1275 0x3c7c087820b07e6 0x2c5461a85191366))) (q (q (w 0xe4c1aa80190e5e 0x1a5c32c86e30e1a 0x19bc319867b080a 0x50c0b890230372) (w 0x3f2c51089631fc2 0x5c4371870d06aa 0x38d20dcc1430c66 0x6e47d48ba7186a)) (q (w 0x1c341aa83931f96 0x18d40b886e32046 0x14ea0a1c1430c66 0x3b40a1417189ba) (w 0x2f5c15f873081db 0x11e20a1c67d150a 0x24520dcc6ad1492 0x10342fe420b81da))))) (q (q (q (q (w 0xabe2d48d608553 0x12a2180cb5f0a75 0xcf63f481fb0a66 0x7ea299ce3b0f9d) (w 0x129c29d458f8116 0x34a253c58303f6 0x2202301c097005e 0x4dc4e1470395d6)) (q (w 0x168c0fb40338066 0x1e5600c882c8e27 0x78a3dfc27b01a9 0x346c20247d381fe) (w 0x201e40d882c8fcb 0xc3a415c3551df9 0x1c42418c235046e 0x22021acc70906b2))) (q (q (w 0x3c0c5ac48419532 0x27f2421c65b0e76 0x27454048459982 0x12d42328df6908f) (w 0x3ec19d48598966 0x216e0bb8af881f7 0x160a42ec5a503f9 0x8dc7f948618d52)) (q (w 0x21e628f857890d3 0x182c443cd910969 0x1c0e22c87028c17 0x160a33fc2f30cfd) (w 0x1244256488d88b2 0x142402387cc913b 0x28f445b8b9901c2 0x1d6c0fc800f1012)))) (q (q (q (w 0x10f40be8775105a 0x2df448d48b79aa6 0x15442aa87d69277 0x12ee25f84ba92c7) (w 0x12fe27c84f70675 0x20b242ec18510b9 0x26c6207896796f2 0x66a4d9c6c110fd)) (q (w 0x133c4fc49b7964e 0x11146a444cf8996 0x1f3a4e0c4b3096a 0x210432449c38032) (w 0x14e449a88dc8c93 0x2e64460484197fa 0x23ba45fc8bf118e 0x2dc439b48c7824a))) (q (q (w 0x273e18e888891bb 0x3ca2502c73b1059 0x286608c853913c2 0xab250dcd630415) (w 0xbc44ad82c10c96 0xb0633888f2855b 0x2a1485782bd1aed 0x12d413082ac857b)) (q (w 0x27c34f869d0966 0x268a130c3ef060e 0xa8c32b42ad9b52 0x36a40fc464b88ea) (w 0x28761708d7691e7 0x27ea510c65b1651 0x4545a849fb81e2 0x29d61118e9c9487))))))))) (q (q (q (q (q (q (q (q (w 0x3bea54bcfed1aed 0x11345674a9b87fe 0x782550c16b02de 0x26143884aa9833e) (w 0x12a24c2c70b0dc2 0x15c42a54abf8116 0x4945ea8d3e959f 0x6e62f681b895af)) (q (w 0x14da42fc85f0a6d 0x11e44f18d531dce 0x2bae26485d495c3 0x3b6a0b8c40f02e1) (w 0x3b6448b4af1892a 0x146e28d8504960b 0x194a583cd850e1a 0x68c6154b1588de))) (q (q (w 0x2c8e1048ac11cc6 0x282a594c3e91201 0x35e40fc4b598b46 0x1b647c94b71831e) (w 0x46429c4b798726 0x11e25d3c559174b 0xf444a04bd393c6 0x28341d781fd117e)) (q (w 0x3cc44a2876d0f72 0x13ec09f854c8edb 0x3f8c48c48bf884e 0x247448d89171242) (w 0x246c0dc89209283 0x34520dcc019123a 0x16e464f4bd58b72 0x25a62ab896897af)))) (q (q (q (w 0x3f2a5edc4d315ad 0x7da5f5c4010dc2 0x13ac7004bed8aae 0x32e40764bf18802) (w 0x2fde04c8d9497e7 0x301e36d84f10d71 0x2b0260cd0bd1445 0x19f461c4c2997be)) (q (w 0x310e0a68dfa987f 0x31f259bc73d166d 0x87c6f14c638616 0x1c4e39e871298f3) (w 0x18da059c7410165 0x16a44e54637944e 0x188e59e86228b53 0x3cd20aec40102b9))) (q (q (w 0x1460c47418032 0x289e1088a789397 0x2d4a39dc73b165d 0x100401c473d8e7a) (w 0x72e11181ca8073 0x36ea53cc67b0e61 0x14b44204b2f8446 0x2d4e00c8f249083)) (q (w 0x2972059c6f10165 0x645aa473f8e7e 0x1ce639c89b294bb 0x1d0a1c9c3931fd5) (w 0x6451842118422 0x26ce00c8a0e8e87 0x26aa198c0190661 0x134404649ab831e))))) (q (q (q (q (w 0x101c29d408d8986 0x125c5f74a0f896a 0xee42cb4a318e5e 0x28421dcc7270e4a) (w 0x3842392ce2f1c8a 0x1e7417e4727879e 0x5f44e642fd8f02 0x5dc7b44b55997a)) (q (w 0x1ae260cc5830a6a 0x2aac01d4c7d9daa 0x324e48c890111ae 0x200e24c880303f1) (w 0x1a62650c689176d 0x3964338869d2136 0x22c408a88f49947 0x6ec02881ea998f))) (q (q (w 0x420c0f241bb8382 0x338e1c587b699bf 0xa9a446c18f1119 0x43240fc4ce59ec6) (w 0xcd435e4945928a 0x11444c34ce989f6 0x33d602b81c0930f 0x2c4e7d48b131721)) (q (w 0x33fe10481e71581 0x2c02687c5a5116d 0x33c4124d159946 0x3ea41658b909a37) (w 0x358609781489a9b 0x38aa6b2c07112c9 0x1ec1564d6792ca 0x246448a88971202)))) (q (q (q (w 0x24ca03dc8d70032 0x644034d798b46 0x368e09780fc900f 0x7926d2c6dd1bbd) (w 0x35e449441bb8376 0x36c6207819a9af3 0x166a6d9c6d52089 0x2ba26ddc5991c92)) (q (w 0x11c45408c65004a 0x168c58e891915f6 0x194a574c7150b3a 0x205c15389f517d2) (w 0x249438982330b46 0xfbc871825f0d7e 0x153c1bf86b91376 0x22fc19983f1027e))) (q (q (w 0x245400c8d5707d2 0x97e48c84fb000e 0x205e3268e950cad 0x180245fc4731819) (w 0x1dc34984af080e 0x2fa67048991048a 0x355e1b789e10a75 0x16742d18a8b1249)) (q (w 0x374e1f88e629517 0x36ba5dccbb90ca5 0x49448b4daf8a3e 0x37a62f485389bc7) (w 0x40d26fac5710a91 0x1b6475f4dfd8ce2 0x152470186bc9c0b 0x40cc27b8b6b08ee)))))) (q (q (q (q (q (w 0xbc110816c9c17 0x389670288169c23 0x1ae25b4cb690bfd 0x8e436e835301ee) (w 0x38de83681f681ef 0x29e661a8a790809 0x2aa271dc4070335 0x29ec3904aa981fe)) (q (w 0x189c6d78cc294f7 0x22043f384a89c93 0x5cc1ab816c9d3b 0x5fc79e88c086af) (w 0x2bf2460cf31120e 0x1d6c19e4ead8daa 0x3af61498a76867b 0x1ee44178a891c71))) (q (q (w 0x1cfc48d482f94da 0x16c24e473f923e 0x3afe75682389513 0x181a06cc30501b1) (w 0xc162038ef10c62 0x3cba318c7e71101 0x11644e18795067a 0x16c432433d8116)) (q (w 0x345a432c981096a 0x12d42598d1d083a 0x229624f820b114a 0x3a2268bcac700f9) (w 0x1a8c6624e89800e 0xa440418e08998b 0x3b5e08f8f529dab 0x3b66241848b0c85)))) (q (q (q (w 0x3b6e13882690bfd 0x32f2160c4030581 0x3ab46084da99b52 0x15224fecfa913fa) (w 0x31fa608c4ed0ad6 0x381e2118eb51c0e 0x13b45bd8c3d1ea1 0x3bce2df8fd29dcf)) (q (w 0x16e4248898100f9 0x31ce639867b0e62 0x242277dd0870e19 0x23e277ec90b0bda) (w 0xa4c4c84e8b9d16 0x3c8e5eb8d629e1f 0x34466888e690809 0x6439b898d0689))) (q (q (w 0x22ac47781151886 0x440218194868b 0x57c06d836d1e52 0x26343b287af135e) (w 0x1b0459b86fd10ea 0x159c00c89b5124a 0x235206dc1151886 0x65608a87af1e52)) (q (w 0x2a0444b8ddd1a4d 0x247c73084d108e2 0x1bfc2ce861301b6 0x65440f887503ee) (w 0x159c00c83451232 0x310c5ad88ef1246 0x6439b40db9156 0x1fc2208512832b))))) (q (q (q (q (w 0x55c0aa836d0022 0x1d943d789af02be 0x7dc2448195131a 0x45462185670032) (w 0x22ac06d88e9100e 0x36e5ad88ef1246 0x109c0aacd0512c9 0x5546df41579f1e)) (q (w 0x15c45a643458852 0x24540ab89650ade 0x110651c800a82af 0x101402c8c8d068a) (w 0x63c4014513996a 0x235c48c89011cc6 0x134c27590c310aa 0x28e42a4800b1406))) (q (q (w 0x194c337892515d2 0x144c65a840500ee 0x2a289c915068a 0x144c02d84ab0a8e) (w 0x245465a8405068a 0x21547318584868b 0x4d409c800b11ae 0x641a2810f025e)) (q (w 0x12a21a2c077122a 0x367c34f45138fd2 0x27b423c82f310e6 0x131e00c84c7123e) (w 0x280c27e81ab1569 0x297c7a14547922a 0x6473c8e9c8ecb 0x10141828e9c9007)))) (q (q (q (w 0x10bc57c8cf11a86 0x166c22987651006 0x2c4ed84fd15ba 0x6404a808f0136) (w 0x151c73b849f00ee 0x131e2638896860b 0x151e48c84531615 0x268445582192009)) (q (w 0x24942a386530ce2 0xa2417982f91aee 0x6403b8e0913da 0x23a401186111236) (w 0xc1404a8897014a 0x94010854b0a9e 0x8665738c2709a6 0x86448b84c715cd))) (q (q (w 0x29404a8a0311d2 0x184448d800700ee 0xa62052c023004a 0x372c0c782198f26) (w 0x27b46d682b1031a 0x63c59444c79c12 0x263426381fb11de 0xbe2263c0190e6e)) (q (w 0xadc86d45478d3e 0xb7c16d83b3047e 0x17a44db43b18762 0x3bc44018455097a) (w 0xa447318099122a 0x24040c782ad0762 0x49408e88ef07d2 0x1e6c3ae8b5f098e))))))) (q (q (q (q (q (q (w 0x1dc4748737105a 0x3400c86410d46 0x245c48c80a511ae 0x8c01286111236) (w 0x3a345e9853a8763 0x49431884a90982 0x245477883ef11de 0xec404b80a9112e)) (q (w 0x3400c8077122e 0x235c01180250c22 0x39d21d8c919014a 0x131a1d9c0970152) (w 0x230c1ef900503de 0x33fa260c91902fe 0x3982263d0e31aca 0x2c406186319aee))) (q (q (w 0x153c80283b3014a 0x941d880210a96 0x79c06386308ecb 0x130426390050eca) (w 0x1dc0bb817f1186 0x246446b800d0c82 0x23a4010854b0a9e 0x1f41d980a50162)) (q (w 0x94308891b0762 0x3f246bb40b18046 0x7e43b88e6113ae 0x29446b8077200a) (w 0xec4010854b0a9e 0x246c1f488ef048a 0x23a401180250c22 0x3982063c0b10766)))) (q (q (q (w 0x168c112417f9fb2 0x2a6c2b8817f124a 0x6405880c721c6 0x134c010854b1232) (w 0x8c0128611184e 0x892058c3b1014a 0x235c0c780190bce 0x168c4de8924818f)) (q (w 0x324c59a84531cc2 0x2c4480818f018e 0x246405288d70032 0x134c010854b0a9e) (w 0x23a401283b1184e 0x358c48f40b18766 0x398c80284d11a0a 0x153c0588099112e))) (q (q (w 0x29401083b10a96 0x9457d40b1804a 0x13dc61340c78162 0xec63ad879482ff) (w 0x29446b807703f2 0x118c4f78db08767 0x62c25c87e112c6 0x23bc1f489011b92)) (q (w 0x14bc0fb446395ae 0x1f8c4c6881502c2 0x114c2ce84a90fd6 0x118c269859b0b2e) (w 0x190403b83b302ee 0x29446b800d0032 0x245448d89170afa 0x1844058817f1de2))))) (q (q (q (q (w 0x31e0638023004a 0x2f4a1d9c4531005 0x17a46d844638032 0x200c229859309a6) (w 0x26448a891b122e 0x1844058817f1cc6 0x29403b8023004a 0x130600c8bd3018e)) (q (w 0x4940b990031245 0x36c429d854f0aae 0x2a84019838c898f 0x7540e98e611cda) (w 0x82440184530b36 0x37a20e9c5bb122a 0x134c0e988ef024a 0x3bc42608463098e))) (q (q (w 0x2b048718099122a 0x245c06382091cc6 0x29446b80b102fe 0x6c01286111236) (w 0x6e03b80210046 0x200a052c05718cd 0x114c55a891500ee 0x2c600d80a50b36)) (q (w 0x12e42f48bcb12c5 0x20b44c68b5f1b62 0x6403b89150e6e 0x3542063c03f11ae) (w 0x3c0c6a9887b0996 0x101c56b88ef0166 0x398c329865915f6 0x24940638093112e)))) (q (q (q (w 0x34ac2ce85bd086a 0x2c02c805b18ca 0x29405884d309fa 0x6c00c86a300ee) (w 0x17d4296830511ae 0xfa46d48900814b 0x2bec2038ad711de 0x6403b80930426)) (q (w 0x294461830511ae 0x2c602d859b09a6 0x2b040be906b177d 0x47409187530fc2) (w 0x235c2be817d1ed6 0x2b0456b40c79186 0x31c48083e911de 0x134c05889151de2))) (q (q (w 0x1dc01f805b0b36 0x14b418288d70c82 0x2452058c0a50bea 0x13f455a859b0766) (w 0x6c03b80b10016 0x36a2058c5f50a5a 0x2b0448080c78032 0x6cc46188d700ee)) (q (w 0x29405880570016 0x2372052c3050036 0x10bc18881250476 0x33c455a86bd11de) (w 0x2a0c00584fd1286 0x6429680a51236 0x29618288d70036 0x2c07989431e85)))))) (q (q (q (q (q (w 0x245c00d8a831c2a 0x438c2c240a5814a 0x323446b801900ee 0x43c00d800b027a) (w 0x24942908db28163 0x640fb87131516 0xec40fd417f8a9e 0x24640c7807703a7)) (q (w 0x97a0eac901014a 0xccc35c857b0e0a 0x3f435c852909f6 0x75408a88ef0666) (w 0x12ac20e85491156 0x2c4709849f0a9a 0x29400d800b09f6 0xd944bb8a2a83ab))) (q (q (w 0x247c39f8dad1102 0x248c3a0815711de 0x1dc0c781d50ae2 0x153c48d89190032) (w 0x127c2a684070a92 0x2c27d80b11c26 0x55e05289010036 0x55c46b80ab1a31)) (q (w 0x2c4709854d0956 0x33a400d800b09f6 0x39d2058c01b0016 0x247a0abc0a30122) (w 0x1dac268881502fe 0x225c46b8e6303f2 0x1534055809f088a 0x3c40bb8e890a92)))) (q (q (q (w 0x55c00580b101f2 0x29448c801b00ee 0x1ae41b98e928157 0x1b5c1a285490e1a) (w 0x55e20284ed1972 0x16144778fa5099d 0x101428381570e82 0x398c73d8f9b151e)) (q (w 0x257c004803f00b6 0x6403b8897015a 0x127c46b80ab0036 0x2c4a180b0807f) (w 0x6e00d803f0126 0x200a01fcd4d13f9 0x2ae48c891d08b2 0x3de44bd853106d9))) (q (q (w 0x25dc2ff85f31052 0x2c639b87af1102 0x40720abc6152139 0x406a0bfc6d5108a) (w 0x2a0448c41d5850a 0x30f475a84048427 0x42c1ad81e684bf 0x3e82182c00900ca)) (q (w 0x119448e89190662 0x36545b6840508ce 0x23a41f888d70132 0x216c48c434587de) (w 0x2dec18883311c7a 0xfc446b8019123a 0xfbc47483e91202 0xe44164823886e7))))) (q (q (q (q (w 0x5ac01981e30376 0x4dc01782230212 0x2664410416ba0b6 0x5aa164c8d71156) (w 0xbc111810920e6 0x63c04c82c9026e 0x5ae46b89011232 0x6456088cf116d)) (q (w 0xb26461891911ae 0xd141b98a8102d6 0x24041f88099122e 0x272448d434587d2) (w 0x24742298f850526 0x6dc1648a811b76 0x24041f880990032 0xd1449083ef11d2))) (q (q (w 0x2f344e441b787d2 0x24747c282931236 0x245c00c816b0b96 0x23a448083f10132) (w 0xfa41a2892107de 0xa4c4e4416b836e 0x246c2298467123a 0x36544418b6d080a)) (q (w 0x23a41a2892102d6 0x2641f483ef1202 0x35020b5c00b0032 0x114c52541b78c26) (w 0x269417982f916da 0xa4c44089d71532 0xfa44808019123a 0x225c1f788e900f2)))) (q (q (q (w 0xab2164c3f111ae 0x6423889191ba6 0x225c03c83e91202 0x23a416483f111ae) (w 0x2c0b58b6d07de 0xb2628b816c82d7 0x28c21a2c02114c1 0x119c68c43738daa)) (q (w 0x14003816a871b 0xece5af85368763 0x2344457876d11ad 0x42c1bf81e30622) (w 0xfa45c2870720b6 0x23a46c286991722 0x1194249849521d2 0x2a4011822908a6))) (q (q (w 0x134c5718077014e 0x2db465c85710ada 0x2b647108a51131e 0x1c1d88565028a) (w 0x247c4c7899e8217 0x42c003800502d6 0x26846368dfe8217 0x82401780990852)) (q (w 0xe461c890648453 0xb408484210aed 0x8e4128803319ce 0xfc4560839120a2) (w 0x374c04c802f0452 0x8a609b810b0412 0x2b62164c51d0591 0x8a48744145828a)))))))) (q (q (q (q (q (q (q (w 0xec6866854a8453 0x11a4034895b00c5 0x2b5a034c0931312 0x2daa210c40700ee) (w 0xa1431f44c1a166 0x134c538444f889e 0x133e74f864e898f 0x26944c88fcd1ee5)) (q (w 0x38242f8452d8526 0x1d3411887871f9a 0x3d8429682f505ee 0x6c470c452d8526) (w 0x81a0d8cf430356 0x383a297c199011e 0x38a2298ce1b0a86 0x35222bbc427110e))) (q (q (w 0x109c25688651d6a 0x31f438645cb80fa 0x18c627686d70a92 0xb8c1534705880a) (w 0x119c3388b9f0d3a 0x13ec35d42e39f36 0x1c1e31a8cd68d77 0x7a619b8d7103d1)) (q (w 0x1012297c21f0a5d 0x33a47be473f96ba 0x3e823b2c6b50e02 0x2a647ff476b8652) (w 0x3c723b6c8810b0a 0x167c5a447718b7a 0x1f8625c85611aa6 0x6243ba80e10b05)))) (q (q (q (w 0x14e23f1c82d1012 0x2cca3f5c40f0aae 0xe2c1b6480388a6 0x207e2ae8ba4900f) (w 0x129e26f811d094d 0x3b7a2b0cccd0ac1 0x7ea3b7c76f13c6 0x6144614821831e)) (q (w 0x216e2298b18905b 0x1f4418c84db0d61 0x213c424884b0e8a 0xae4137868f0cda) (w 0x27fc21d80470026 0x1cdc3cd8ee905be 0x1f3c536888112ee 0xae62f68649090e))) (q (q (w 0x210a18cc3d110f9 0x3dec25944878d82 0x1f3e2f68d0889b7 0x14ca424cc6b1bd9) (w 0xc7443e8b110afe 0x17a44d8484b8d82 0x221e2f381fc90cb 0x22be2cf85a113f1)) (q (w 0xc1245bc30518f1 0xc160cc8c790a46 0x1c121b9c3731241 0x1c459047059972) (w 0x101420e899a91ab 0x257e203899a91bb 0x26521ddc3bb1241 0x385449049958526))))) (q (q (q (q (w 0xc4c18d852c935f 0x26543cd8a99063a 0x28da296c7371102 0x1cde2dd85b71972) (w 0xc744e78be10a65 0x26f612f8e0a936f 0x224a4efc9df1241 0x1752064c0c909a2)) (q (w 0x1f2449c79713c6 0x21424acc9590bf6 0x273465e4851978a 0x83603c817d041a) (w 0x1a7a35ec6bd1241 0x111c2fd460b8c16 0x298c1d645fb8c7a 0x134c35486bc8c7b))) (q (q (w 0x27be5048920939b 0x2482417c59d105d 0x22c41049bb9376 0x27f603e8b909043) (w 0x369a501ccb92029 0x11642544a099972 0x292e74489209463 0x5d2530c4a303f9)) (q (w 0xa0e227863f0506 0x23ce00c808b11e5 0x2a2e16282c31849 0x6426e86c111f5) (w 0x169c332887e95b3 0x116c2c145a78032 0x6242534665831a 0x21fe49d891e894f)))) (q (q (q (w 0x1b7e5d086df0d69 0x298249dc0911689 0x2a546a94ae39012 0x2a5600c856719c6) (w 0x248227bc4f71241 0xcb449043298652 0xcbe1978920865b 0x248236cc6d91241)) (q (w 0x1adc49046dd8dba 0x1ad635a89208d6f 0x1baa35cc6b91241 0x1a8c37646eb8d46) (w 0x269e4d389208ddb 0x141219dc6a30675 0x640fb45058d46 0x1b5636a892083ef))) (q (q (w 0x1bf236dc6db1241 0x6437f46fd8032 0x1be600c86f88dff 0x248237dc0190df5) (w 0x13c449044ed89da 0x13d627a892089e3 0x2482281c6a30a05 0x13ec49044fd89fa)) (q (w 0x1ace359892089f7 0x1c8238dc0190e35 0x6434a47218032 0x1c7600c871c8d2b) (w 0xce238fc0190e3d 0x1b5c49043398d46 0xcd619a89208daf 0x1612199c3331241)))))) (q (q (q (q (q (w 0x2b1c49045858032 0x2b963518ae4958f 0x2482574c0191aa5 0x2e844904af995f2) (w 0x1a1600c86849633 0x1d7a594cb911241 0x64411475f8032 0x2cd63518c229047)) (q (w 0x248259bc6a31889 0x30b44904b45979e 0x2db600c8f02969b 0x30c23dbc0190f6d) (w 0x6423c4b918032 0x220600c888088f3 0x2222584c0191611 0x2bdc49048898032))) (q (q (w 0x2dee5bd892095ef 0x1dd25cfcbb51241 0x6444f47758032 0x2e866ac8920913f) (w 0x35425d2c6a31985 0x33e44904bb58032 0x2f3e3518c90977f 0x222a5e9cd031241)) (q (w 0x1a8c620488b8032 0x308e3518c9e97c3 0x342a612c6a31875 0x360c4904c2d8d46) (w 0x30ee70c89209863 0x248261ece171241 0x37bc49041bd837a 0x311672589209883)))) (q (q (q (w 0x33723d0c0190f41 0x1a8c7374c678d46 0x228600c88a098fb 0x23ea471c01911c5) (w 0x3a6449048fb8032 0x324e69789209923 0x248264fcf191241 0x1a8c7884c7798ee)) (q (w 0x2fbe5f78920997b 0x24821bcc3791241 0x645394c6198c2 0x1ba635186e894e7) (w 0x2482661cf371241 0x383c4904ccd99fa 0x3376796892099af 0x24824a9c01912a5))) (q (q (w 0x3d0c4904cf99e92 0x3226644892099fb 0x248244cc0191131 0x644be4d039e8e) (w 0x34267d4892092fb 0x2482685cfe91241 0x2e144904d279fde 0x34be7d08920970b)) (q (w 0x264e00c89931241 0x2482116c0190459 0x644e44d419f06 0x27fe00c89fe9393) (w 0x27b2505c0191415 0x6460149ed8032 0x177e00c85de9807 0x29da51ec0191479))))) (q (q (q (q (w 0x643fc4a778032 0x176e00c85da8ff3 0x2482513c019144d 0x6458843318662) (w 0x2cae00c8b2a9623 0x2a425ddc6a31775 0x18e44904a918d46 0x25ee00c897a8c73)) (q (w 0x188a6a1c0191b8d 0x1a8c52e46238d46 0x35e00c80d694bb 0x248230fc61f1241) (w 0x1a8c4aa4cf199e2 0x2d4600c8b5092ab 0x2f5a40cc0191031 0x1a8c2ec4bd78d46))) (q (q (w 0x233635188cc8bb3 0x2482131c01904c5 0x1f449049439286 0x354600c8e0880fb) (w 0x24826a9cf7d1241 0x41a449049399272 0x200640089209ab3 0x89251bca371241)) (q (w 0x6415742258032 0x1a8c49742af9242 0x307e3518c1e925f 0xf926b1c0191e95) (w 0x1a8c3ac43e58032 0x359681289208eb3 0x24825c0cb811241 0x34044904a17942e)))) (q (q (q (w 0x35c63518f129a03 0x1e62422c8451241 0x644e747998032 0x290e00c8a42939f) (w 0x2d9a4d8c0191361 0x643244b678032 0x1c0e00c87028c93 0x2fb2687c0191a1d)) (q (w 0x645704bed8032 0x259e00c896695c3 0x24825acc01916b1 0x1a8c4a04b7996f2) (w 0x360e3518db69283 0x6e2583c6a3160d 0x1a8c5ea41b98d46 0x36163518d8497ab))) (q (q (w 0x2482299c0190a65 0x1a8c28d4c07980e 0x1c9e00c87268a37 0x36ea5aecb5d1241) (w 0x35344904d9f8d46 0x36a675f89209a9b 0x2fa26d6ce0b1241 0x345c4904be98032)) (q (w 0x36966d289209a2f 0x24826d9ce051241 0x6471e4b139626 0x29ee00c8a7a9b6f) (w 0xab2671c01919c5 0x3ab449042ad8032 0x36fe00c8e369b77 0x2482674cce91241))))))) (q (q (q (q (q (w 0x389449040f781ee 0x374e00c8ed49b8f 0x24822e5c5cb1241 0x3bcc4904c7398e6) (w 0x5fe0bf89209bd3 0x24826f6c6a31c91 0x1dac49046bb8d76 0x37be00c8ebc8ed7)) (q (w 0x24820d8c1b11241 0x294490425f84be 0x1cfe39f8920814b 0x24823f0c0190fc1) (w 0xfc49045318a62 0x18c63188920807f 0x24826ffcee71241 0x30444904af395e6))) (q (q (w 0x3ee35180fa9823 0x2482702cefb1241 0x1a8c79144c18982 0x1d963b289208d47) (w 0x1db200dc01b1241 0x643f1476d8032 0x2c600c80b08fc7 0x248215cc0190571)) (q (w 0x6442548499092 0x219600c88649097 0x2652382c7051241 0x6429649958032) (w 0x1cde39b89208a5b 0x248200cc019136d 0x256449049b7937a 0x26f66d5892092b3)))) (q (q (q (w 0x24824fec9fd1241 0x1b7c4904daba0ee 0x24861118a2e8dbf 0x235c4808b951239) (w 0x11340164a2f9232 0xb6862857b0a7a 0x3c12704c4d316c1 0x12f42eb4e0b8bda)) (q (w 0xc0c17f82388baf 0x383e02e90088607 0x1cc4397867b0dcd 0x22042f68f888dcf) (w 0x24fe2ab893e9c2b 0x230a70bc6a50e39 0x16a648e89150b52 0x386648588e31211))) (q (q (w 0x37966f281c103cd 0x3b221c9c2350725 0xc740dc46818d02 0x42744774e2191de) (w 0x1a12712c91b123a 0x83c4704e37863a 0xc746db48cb9196 0x1ae435f87b69c7b)) (q (w 0x1e5440485d69c93 0x392e2ce8ae88baf 0x1c92734c3ff2181 0xbbe5088e2905de) (w 0x365a18cc5b10631 0x59c0664e6f88c6 0x3a2680385389cf3 0xe82749c2c307cd))))) (q (w 0xc4435c43a186aa 0x1c1c31983589d33 0x3a7e2298bfa9d3b 0x4cc57485571245) (w 0xc245568c351d5b 0x16742e5869d122e 0xeb58daa 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,66499000275189672045895722),(13,71032878373021100350234738),(22,5030574912670249091632906623893639),(25,6752269527285920596103),(28,72845750544066088493457553),(29,27506087995559712257204238),(31,1139547609688113266),(32,562982392370028573),(51,8892109854235140694155),(52,113813211979915),(57,1139524518936789082),(58,1121528813870022824),(61,8043708259925788590112),(62,995415378846400626),(70,9961750731850824892422),(82,129207314276466),(85,8634112174271494742030),(87,510079659085119510680716787846),(88,20106885893416393068330141798646513702),(89,126456119214201),(99,265729972281516046),(100,8855473083360102178855),(101,53199119357155448965939336),(107,1117024664419754118),(108,9335137998015349252265),(109,9150643506538129285151),(116,1121528813870317748),(117,8080597252170094690443),(118,1139547611097399503),(123,626464158805286995980201558130),(125,950359589014364275),(128,64383048328715367900954771),(133,136903090692231),(134,1139540460513362088),(148,115458788237401),(153,10470162465),(161,1139543212648145069),(162,968389382498607239),(163,534855084371860353594118299794),(164,55616380669045303061651592),(170,8670947113974021800089),(171,886401642377635721902182293551),(173,69521389070625237620080840),(174,1035949424760234190),(175,1288047087694594070),(176,1288047087694561294),(181,963884131992879242),(184,103367400792108542871592982),(191,76473745564587181741637746),(202,432),(205,1540279456911474758),(212,113812742463633),(215,34759827421229969580310534),(216,8080642278270897930354),(219,1612416773058781282),(220,1053968764427460658),(221,4462669911486872350414054800654482),(222,1121530463405916274),(228,132504641413265),(229,616566985314505793359047762065),(230,12765664863547799822362),(231,48362825760364177378099336),(233,17044175241230),(234,128102769434758),(236,972895727079022663),(237,299615947176828843780154654738),(239,121508719665298),(244,544749839051600474697813344396),(251,193520221224992),(252,1288047087694594062),(253,1288046537603203086),(254,1558296054712582170),(255,100065759387671),(256,1414190210337841178),(261,1139547611097399374),(262,18136064221712409658892305),(264,508956791510655001),(265,129206508961882),(266,10469253145),(267,1139543211641249949),(268,14905446625006609326090),(274,50583642456090),(276,113811735502881),(277,1139547611097276589),(278,111234457600773039487164461),(280,222104838832168),(288,13208413748962376736809),(299,127008022847623),(303,127008157302898),(304,1085481322133446801),(305,3394610785512663367712),(321,614090803631881119930512515220),(340,13208337187768711700553),(342,409860003831472142),(343,563012631691485213),(348,2515303550009019421672902249234470),(350,1139543212647989422),(352,9187564045424532250829),(356,7859263322892843270280),(359,8892389092256384262289),(369,8892389103253648261258),(371,2515296122368783587787465577086982),(375,127008023109814),(380,131951059410991),(382,4132304886632550826000),(384,1932092074401251350),(385,98967926202513),(386,544759207414955676838015410315),(396,563016481592795165),(401,17531416866987303042629638),(404,100617462112370),(406,102816485367922),(407,99517816004722),(408,55314960695216860261900319),(409,100617327632498),(410,102816350888050),(412,837769598330101875),(413,819754100241612915),(414,32342123373969347006685210),(418,13892771975),(424,1433654),(425,139102986346675),(427,7969808679346279465096),(428,9187523502580377649304),(440,128648968003659),(441,1139547608681250930),(442,1121528813870317742),(443,11437499272096353927190),(444,118211795697778),(446,8892371093253520957623),(451,10551749296938616569873),(454,8670902072478780473482),(456,55315034689386229911437448),(457,9335174029561080242357),(464,1116996623853338792),(472,69521204589650608743833750),(473,1932092624492707862),(476,9335156003616356540603),(477,1139547610694467698),(498,747786514375157185341655736334),(510,220457719136328),(516,26297235985448724523532298),(517,1531950),(524,846849518089030855946956030024),(528,60149335686491133622616095),(535,1040449175492542598),(544,968391028141801606),(549,139104932741234),(551,136355549880457),(560,32039633624114613744893967),(561,343),(572,420),(578,1630361895557636173),(579,4612231017211802509372),(582,1139543211708489904),(588,1558296054712647706),(595,856757880895007686586643243027),(596,1504245711217672206),(600,113812741644303),(605,224307956056143),(607,8080642294215360282803),(608,9298276024068795850866),(611,13651540942794041221170),(615,1135039063264829610),(621,104579720988273670095331359),(625,75264635318065312367788238),(627,34457559077345613054541842),(628,846853145309220565352855535686),(630,118211795902578),(632,120410819158130),(634,117112149532786),(635,120410953375858),(637,118211661160562),(638,120410684416114),(639,9187564043225508987080),(641,963886882650996851),(642,981901281160478835),(649,1932087675817869326),(650,1558295504352665629),(653,1103501769634365555),(659,972895731106177048),(662,37783101309035419481268255),(663,716158662482206859),(664,4685768988882194592082466660466802),(665,63779392602162),(666,1558296054712647754),(667,1540279456911474710),(668,1540279456911376406),(669,1540278906820018198),(672,9335137989765589434525),(675,1044931880237277231),(688,26901403531150036876476422),(690,972895730905047175),(699,1040449725315596465),(705,1558295504352788506),(706,17594266599438),(707,14508844000472858901004302),(708,16926990841650492131688462),(711,10551893420373029634070),(723,563013732679770189),(724,70729761208644442509500458),(739,2990435),(740,932353984919879819),(741,1040453024588947570),(742,68727262109756),(743,1540278906819895321),(744,128650578813027),(745,1288061931101593622),(746,6936839127603273488371326264623110),(747,4243165518151995834374),(748,8043748803866770071667),(749,34760565381070958293868591),(750,26599578080272879938953242),(751,355810211233259542),(754,42041298039091981039655947453574930446),(757,563016481593032760),(763,1085497266461556937),(765,614091105900306089425457766568),(769,6494042131851751071879),(773,8892375605649039999158),(783,118209782112370),(785,1058466323318284403),(792,9187451444438664429682),(795,1053963273782313099),(796,76473745533045489326555250),(797,8855486620552029077654),(798,6368825186185023938097789209231366),(804,58830449360938),(805,129206509232267),(808,1058458625931321514),(810,1687665),(818,12765556771658379026443),(828,8670893063630258290843),(831,1121528812594896945),(832,9335151492319476555933),(834,30790016974870),(835,623996742093032377854448730280),(842,1657386792527921200),(845,1121528814205984944),(849,76473708761182572748939379),(857,134704335839346),(858,16376283250),(859,16376021106),(860,134154512908402),(861,1098996518726295666),(862,14094319730),(874,139104933027954),(875,136905641074802),(876,136905640812658),(877,139104664330354),(878,139104664068210),(879,1135043459633553522),(883,9335137989766931775669),(884,9335169523759611019379),(885,1117027411990839411),(886,1135041810500321395),(892,1693419988130267224),(893,1693419988130267192),(894,1693419988130136120),(895,1693419987324829752),(897,486447589735653418),(898,9187446934790850691186),(899,136905372663977),(903,1121523865061097589),(905,1585335794418778144),(909,1711436585663037532),(910,1711436585663037500),(911,1711436585662906428),(912,1711436585126035516),(914,1040449725315596462),(915,14020088509751536082989),(921,65289853522512868277403784),(923,75264155662188648540119154),(924,563016481593196636),(925,563013732679901276),(926,68725382578205),(927,1121511769628016754),(928,136354878382214),(929,927837191353401366),(930,213856219643910),(931,120410415939723),(932,216055242899462),(933,218254266155014),(934,213308745809960),(935,34456525915544702910005266),(936,222652312666118),(937,224851335921670),(938,224853617901608),(939,1896072624640409638),(940,569518312498392242719450267763),(941,3514655),(942,3547451),(943,544983387359035417),(945,1049465170840576134),(946,75264229422138395597103218),(947,12618523254323059023903),(948,921139219441970303187357696050),(949,8043744287075083632754),(950,62565896143685233074757654),(951,10589363421503380185110),(952,1139531115805499549),(953,1121530462063755417),(954,17594266632214),(958,3318049),(959,216057524879400),(960,218256548134952),(961,220455571390504),(962,216059672625224),(963,3187043),(964,10201727009),(966,162179173138438),(967,3350823),(968,164380478373928),(970,428),(972,303),(973,3547439),(975,168778524885032),(976,7626493056676983223126425174900808),(978,3088695),(980,3449143),(983,3547447),(984,129206509101195),(987,66528238829624),(988,3416379),(989,544759813427198308464242081834),(990,32644945066126123295170586),(991,6826056503580221866120),(992,1693419988129865753),(996,10551929453568162258970),(997,3187015),(998,3099395317538511470598),(999,896306371617738378730550288463),(1000,218258695880776),(1001,66496823744058005826723980),(1002,222656742391880),(1003,224306009833544),(1004,3285347),(1007,132506990256273),(1008,1837518681048088601),(1009,409868250168680467),(1010,64080595431817482507239564),(1011,3481935),(1012,3514703),(1013,12618117938602933084182),(1014,3187027),(1016,3318099),(1018,3383639),(1019,62567150450249943745183770),(1020,34760011924706101771370518),(1022,1288114707726852110),(1024,9187564043225642999922),(1025,1558357079889764378),(1026,3039579),(1027,11437526291493953937430),(1028,3514715),(1031,37480131907821365445066780),(1032,3318109),(1033,512550096525354522710328467478),(1035,129206173728936),(1036,66196141802109452939427862),(1037,3514721),(1038,68725584363552),(1039,12618117929805699014681),(1040,86441553765684210439544854),(1041,396364600662482975),(1042,16107815056),(1045,136904768463029),(1046,85768014356507),(1047,8458391237142673787398800298926106),(1048,131953543487662),(1054,309521584070648513799190675530),(1055,11437765008663691845682),(1056,846816880043695580120248672326),(1057,563013732679901244),(1058,9335174009766783688818),(1059,1058466322848145553),(1060,596758131850837821648973447282),(1061,37783396492986988374745143),(1063,37480832969660159670714408),(1064,76171477306278366437564558),(1066,129206508986507),(1067,12765628834200420605963),(1068,1040451924674601102),(1069,7505387883296789250697935456788507),(1070,1558295503815794717),(1071,35063091916325800731099158),(1072,104576326593708772664172570),(1074,463918595676839958),(1076,9335174029561348718773),(1078,11585118278274758623261),(1080,3449209),(1081,3449191),(1083,9335137998014678515918),(1084,995414829023428760),(1086,563016481593065532),(1087,13208949747138566045766),(1088,424),(1089,127007485706375),(1090,55616491349509745386070151),(1091,1558295503815581722),(1092,32438948806682),(1093,4243215057748501389391),(1094,104576031409769848825667615),(1095,74962256293693970575589510),(1097,6145825153060858341837383464468486),(1100,409871001766641678),(1102,121509928083654),(1103,940939013525403965817992208413),(1104,414381198463688733),(1105,963870386419859479),(1106,76473745627638676774838414),(1107,267427390608980068933149515790),(1111,213311497658440),(1114,1499182),(1115,4462655047742924050855373231497355),(1116,56825306493165181198278796),(1117,136349643120727),(1119,986402131270672523),(1120,8043618172539943247899),(1122,8892371093802672767158),(1123,100061396852759),(1125,1053929184693141537),(1126,569518312461471699435135221875),(1127,14631010397),(1128,138553096110173),(1130,61964790780053343849029774),(1133,1135039063265091789),(1134,7933054828629254725777),(1137,517972787932479526),(1141,5111707026056321477463310483988541),(1144,7600878300365559554063),(1145,355810211233259546),(1149,63779392733266),(1154,1117010367815032890),(1159,9187564043223361241256),(1168,542279700448223087761007190156),(1171,986375739971616902),(1175,623997044287575774020696080499),(1178,8043744286519219970071),(1179,136353804386393),(1180,8634067138824910782578),(1181,61057211016662830317445259),(1182,544999334170386520),(1183,1117012560395837527),(1184,111834272426527470155358258),(1185,10403078258),(1186,86446239720617418101612558),(1187,7637672709877644050571),(1189,9335137998012530770094),(1192,856730678146176996341057290266),(1193,32989308665882),(1194,76473708761182570533994611),(1195,1135043460169924701),(1196,5030634339535196763575412145569906),(1197,13892935819),(1198,10551947470165694996502),(1199,113810124972103),(1200,113813010899089),(1201,224306345467980),(1202,119311441690777),(1203,48384350666774),(1204,13872496542763753201751),(1205,2892063),(1206,1058466873409683663),(1207,13893189647),(1208,28455182449),(1209,131951999713310),(1210,37783396502006285545832488),(1211,3481959),(1212,563012083009732650),(1213,66527433523256),(1214,481918149437308975),(1215,13893189703),(1216,127008023109834),(1217,1117024664487002310),(1218,9335174025161289031864),(1219,4787223137138912663617736597930120),(1220,13892804747),(1221,129206509478030),(1222,3547423),(1223,118211392708743),(1224,11142297321521979711530),(1225,1032495794575179479632694444058),(1226,37782879731931553494065183),(1227,2482463),(1228,13892698183),(1229,113812742332561),(1230,13892116495),(1231,1179761),(1232,968386083359498375),(1233,10551947470165694996494),(1234,11142315338119512449038),(1235,842271545871089778),(1236,8043712770668483002454),(1237,427444833521999235499864098696168592367630),(1238,14020088512500382261301),(1239,120410953105522),(1240,463919145969901590),(1241,8486430115495793778730),(1242,139104396075240),(1243,71032915289033846801662066),(1244,1121523864993988761),(1245,1139547609016713330),(1246,1139540460714762354),(1247,851248505401106459),(1248,121510599188622),(1249,416),(1250,8117553798961654112390),(1251,120407060603014),(1252,517972787932512298),(1253,932353986195079307),(1254,97863179329587),(1255,517946396431958042),(1256,87421711769734),(1257,128658296430691),(1258,1139531116141191322),(1259,3481903),(1260,1914056233065988110),(1261,120407194820742),(1262,1697887849535553558),(1263,126035128894303908177338399),(1264,2810167),(1265,3449175),(1266,1292581477406097430),(1267,68725651472416),(1268,2547999),(1269,1292563332980850710),(1270,463901001410535438),(1271,139104932479090),(1272,139103053766856),(1273,1117010367546597430),(1274,3416445),(1275,4427475311459307946008),(1276,213310893555784),(1277,120960977133715),(1278,76473745632143375913828466),(1279,26391433527334),(1280,626446022704158281875865084041),(1281,626472924366146531271154008233),(1282,28723617905),(1283,98416693690502),(1284,9335174015815440072885),(1285,3394610784961363705887),(1286,3416411),(1287,12618505269611363713046),(1288,127008023109774),(1289,118211393167502),(1290,139104395829424),(1291,1139547610493419634),(1292,284752808613717738307371589657),(1293,9335174030111171772494),(1294,1139543212647899307),(1295,2941271),(1296,13356357008817132494890),(1297,7637843854910089724038),(1298,26599578080260235488075790),(1299,50033617788953),(1300,1040445324047564938),(1301,13208413754460270542886),(1302,8633787858466026315806),(1303,94909310897861870236352559),(1304,12322906976431190360078),(1305,1058459725644292269),(1306,9334975834338937225364),(1307,69823546729544850863652978),(1308,118211795427475),(1309,16174620839),(1310,6107537434),(1311,132505715417264),(1312,8892371093803075444872),(1313,3357573164031870754841),(1314,16174678121),(1315,94905289007684416478355482),(1316,3449203),(1317,8486470661086043594866),(1318,132502963200105),(1319,132503567728809),(1320,118211392684167),(1321,118211392954503),(1322,136351858475181),(1323,833263249520951440),(1324,986406529988247702),(1325,7969898772231695442056),(1326,1053968764359983142),(1327,118208171532426),(1328,12765561280205808680975),(1329,17833685210871661313736710),(1330,1918659564040838266886),(1331,32340684347767820887670790),(1332,13208332681418425950255),(1333,9298275992726473170974),(1334,3416435),(1335,11142315338119445266446),(1336,13651153631026661179442),(1337,4464580488031405129753),(1338,65289410557456870878118033),(1339,32989308600346),(1340,9335137985368885264541),(1341,37782916774041237999403034),(1342,15771852939),(1343,8671010166567827783815),(1344,129207314800782),(1345,15771754635),(1346,139104396075178),(1347,569517102945257196904988704902),(1348,8707854107418469433483),(1349,544757696995631995089851752600),(1350,1139531116342493384),(1351,118211393175753),(1352,9150688560678224183411),(1353,139102986403957),(1354,9334899244551123501081),(1355,139104396075177),(1356,3481963),(1357,118210990121095),(1358,109411771653779054783848495),(1359,3416427),(1360,66800678634040638034854036),(1361,127007486189710),(1362,9187564043225710379214),(1363,1121528813870039214),(1364,56826413324833400894414988),(1365,113260301246479),(1366,132506990731465),(1367,16175136817),(1368,534854175943384603354314457224),(1369,186372858675272),(1370,1058466323049865370),(1371,14020088508102268911676),(1372,990912328102043782),(1373,136349642858551),(1374,13288718414),(1375,12322780866295170981919),(1376,10604478497),(1377,972895730905194646),(1378,1080951331542401167),(1379,986406529451376754),(1380,1117025214578606280),(1381,85770296074299),(1382,9187577558973267247304),(1383,1121514518004048022),(1384,113813010899103),(1385,118211594494102),(1386,8486470663288824971398),(1387,26297162157928485549760526),(1388,4612231017210795745367),(1389,7933045821426375999626),(1390,120410617782426),(1391,102261762416683),(1392,8080367507011749019670),(1393,15827720796441594249231),(1394,9298280537014675341427),(1395,1302582),(1396,6174736416),(1397,6936863890030947339794800969859078),(1398,113812742332567),(1399,139104059367485),(1400,111611974221965),(1401,986407080079573106),(1402,1139539913039519898),(1403,14832803954),(1404,120410818691186),(1405,129207314800838),(1406,136905573990569),(1407,132505983885488),(1408,9335137998014477091020),(1409,9335169526511208865992),(1410,12618554848791562485782),(1411,9187460449436949430387),(1412,481935743771099215),(1413,68725584314442),(1414,27506161805062804009533446),(1415,8634067138824709456076),(1416,517946946456313882),(1417,9335174018562608398450),(1418,1062978718434410635),(1419,1135039612953886941),(1420,1135043459768008818),(1421,73752592532275843088703636),(1422,16912711773),(1423,13356005721448725102666),(1424,7342524800849396482188),(1425,8117409652433872838689),(1426,136905372786864),(1427,27506272503542194532073478),(1428,1139547610761887858),(1429,37481165033591828967522336),(1430,64987548258139110620332170),(1431,544759209075239204665674637457),(1432,1040449725517127830),(1433,1558314196654440474),(1434,9335169523761758765171),(1435,8043753311868605218931),(1436,900821639964467334),(1437,32039412254177976394006534),(1438,139103993290957),(1439,139103993192653),(1440,26296202859679909463449626),(1441,1085497818096238760),(1442,9187564043225643262066),(1443,132506654793897),(1444,224306009858124),(1445,5903665248452677296264),(1446,139102651064434),(1447,36573880323514957748928556),(1448,409860003831472150),(1449,1116992773346967574),(1450,18136064199188913963900942),(1451,34456525915544701768908806),(1452,4612095893826194112543),(1453,136351656902713),(1454,136903493566578),(1455,3514711),(1456,12766200861180406939674),(1457,10551893420373096783894),(1458,1058459725509836934),(1459,409845160357371918),(1460,31435871780642546117820438),(1461,118761685926023),(1462,413),(1463,1035948325181448397),(1464,18943669410329915171187442776304508942),(1465,8486475169637500305608),(1466,1035945575932575944),(1467,886441239347285044121161228386),(1468,9187564043223428407410),(1469,14295646322),(1470,13208413754460270772294),(1471,136904701575337),(1472,75263676015313683523895410),(1473,136904701305001),(1474,136901480063090),(1475,36272091640024608841203764),(1476,1044962121505947848),(1477,127007485976711),(1478,127007485927559),(1479,1121530463808970968),(1480,931039717331005828323848421448),(1481,129758144356491),(1482,94904624852840169098043423),(1483,1058472370632253645),(1484,12765561280205473407007),(1485,1062978718904475848),(1486,74961333870937287085834423),(1487,1139540462795399282),(1488,136903627808882),(1489,891425031574052344718489616454),(1490,76171514199764863985320051),(1491,1540278906014588953),(1492,1121530461929537689),(1493,16175169641),(1494,1058466323049701515),(1495,108208048433055081740124230),(1496,11437373169657520209951),(1497,73752592536779443454320793),(1498,7707625170669437038695704552898632),(1499,1062978719307120844),(1500,71335294236808805858263178),(1501,9150666051478529630323),(1502,136905372827879),(1503,9335174018015335997554),(1504,8634116677871190270156),(1505,1053962173465329862),(1506,9298244509316563935374),(1507,9335151511563212128460),(1508,1842020078430904330),(1509,123623216985036756824997898),(1510,13892698187),(1511,8117553798412569755763),(1512,195164521971718),(1513,76473745654661923538010226),(1514,9335038907277064642675),(1515,9335169526510470668403),(1516,9298280541963685781725),(1517,63774047033422727061168142),(1518,1139531665762771132),(1519,1139531116342124698),(1520,9335169523761758806131),(1521,1139544860908814445),(1522,109412029908191688335450154),(1523,118761685377159),(1524,7261850416460390540085379914391594),(1525,1139547609620979900),(1526,1585333595462623264),(1527,1139547610761625714),(1528,1139531116678127770),(1529,9335174030109829619916),(1530,14564368498),(1531,113812943544455),(1532,1135039063265091786),(1533,1135039063264952522),(1534,12618090910408166268998),(1535,198467486580808),(1536,200666509836360),(1537,940872213068901052624216424520),(1538,3911169165215450349574),(1539,1139531116543623282),(1540,127008090284239),(1541,1085494517279613073),(1542,986399382491603083),(1543,129207382008015),(1544,968391028141899890),(1545,30830486416546749686562822),(1546,76473745650166570851860680),(1547,9335174027361318961352),(1548,856711332602670283501880361034),(1549,1302574),(1550,118207567044691),(1551,76171514199764863649734771),(1552,1139543212648267957),(1553,9335169526510537777267),(1554,9187460451637516640371),(1555,118211594018951),(1556,9335038905074752634913),(1557,66496823744058005491163275),(1558,76171182131343341909565555),(1559,132506990731433),(1560,990912325082046578),(1561,972895731106177177),(1562,139103053611165),(1563,9335137998565105172637),(1564,1139543212715376813),(1565,8080642280471464657010),(1566,120410953130098),(1567,139104395952301),(1568,136901748498546),(1569,2214846489),(1570,9335038901779036323954),(1571,12765561280206010277919),(1572,132506654941382),(1573,132506655056073),(1574,15089792453708613804042),(1575,118761685925911),(1576,136904701567177),(1577,132506990485703),(1578,972895730300870809),(1579,1040450275608436886),(1580,103375480398456633684475911),(1581,1062978719307120841),(1582,972895730301067417),(1583,1044962121573015718),(1584,139100369076338),(1585,8892371075658583056529),(1586,1058466873409249419),(1587,134705007009907),(1588,222108463186019),(1589,132506923524301),(1590,7564079388915934544008),(1591,27808651527885493341773846),(1592,986406530055225478),(1593,76473450461718548955234418),(1594,198465338834984),(1595,134155117191282),(1596,8117283551094550700171),(1597,75263602214811197378969750),(1598,121510196109427),(1599,15503794342),(1600,1135043461982617789),(1601,1040450275608019079),(1602,9335137998014275797193),(1603,1139543212648243401),(1604,139100771754098),(1605,968358042658750598),(1606,118207768879242),(1607,63475173277808086433841299),(1608,12416622706),(1609,1135043457620263026),(1610,70425832635282603967086726),(1611,132498466873393),(1612,1135039612953878729),(1613,118761684885527),(1614,120960977158219),(1615,986407080079450226),(1616,76171182131342791616856236),(1617,132506923409588),(1618,121510733349021),(1619,1040450275608092807),(1620,1139547611097555175),(1621,1044962119358202024),(1622,1139544862318362829),(1623,136905572950073),(1624,1058466323184050376),(1625,12618090908207934595091),(1626,132506923425997),(1627,1121528814004502732),(1628,136903762043084),(1629,136904701501641),(1630,9335169526508390031475),(1631,1044962121707339982),(1632,136903761952921),(1633,1139547610493157490),(1634,9298280541962477576307),(1635,8043600154838469697559),(1636,1139541013624946888),(1637,990912328638898323),(1638,1121511768487010418),(1639,1139547610493149365),(1640,1139544860908806325),(1641,1139547609687875765),(1642,28110587807869520008265734),(1643,945858188544196722),(1644,1612416766616059942),(1645,108208048433055081739894822),(1646,986406527370879090),(1647,623988277582909994478114914452),(1648,1139539913106366621),(1649,544999332492271641),(1650,56221766037669437796352171),(1651,65288746528717261354746001),(1652,118210050547826),(1653,797232803033186448),(1654,11142090152090762821673),(1655,139100905865373),(1656,120408805367922),(1657,1085497268139040913),(1658,8043618172539877081231),(1659,130306826453197),(1660,1049459124130234482),(1661,8523382168583599734931),(1662,986406526230118514),(1663,8117414156033902870561),(1664,76473745654662473360932978),(1665,1049459124130619506),(1666,129206509478086),(1667,124829228345221518832894039),(1668,1139547609687883890),(1669,9335174000970690699378),(1670,127558852731087),(1671,409860003831472157),(1672,1058466323519627468),(1673,1040451924875927757),(1674,9335137998014477090996),(1675,8154429267762761384050),(1676,1058456975590146186),(1677,8855364993670376947848),(1678,9335174029561080512725),(1679,76473745650164371560169672),(1680,932356186828841099),(1681,71636972158769917806723212),(1682,932325396946477190),(1683,139100503318642),(1684,120410416398475),(1685,986399382491603098),(1686,13651153627726985224245),(1687,981902378457514098),(1688,1058466322848366766),(1689,15772278923),(1690,127007486197961),(1691,1058472920723677391),(1692,14020088512500852293692),(1693,25995004526041467670028294),(1694,121510666248348),(1695,10551929453568162258958),(1696,990912327095312498),(1697,14020088505352482938909),(1698,36272091640008665385730100),(1699,13893156879),(1700,121510599155912),(1701,127006881923177),(1702,1139547609687761010),(1703,136905372786861),(1704,463901001343385614),(1705,7969961829223615610994),(1706,1058459721684623494),(1707,26297162157928486757777430),(1708,9335174026808475754610),(1709,1135039612953886923),(1710,1121528813870309583),(1711,9298280541963685626060),(1712,64986551913254707258335368),(1713,517964540790104090),(1714,9335174017465378832498),(1715,64987289796530653948436616),(1716,136354006221005),(1717,86441553801713007995387935),(1718,1117020815256895700),(1719,5132063720829772909830683879964879),(1720,1135041810433212531),(1721,113812742193227),(1722,596747853951963501626255376520),(1723,139104396075184),(1724,1135026966689980494),(1725,129207314800733),(1726,1040445326933483655),(1727,13355924648406880313355),(1728,127007486042247),(1729,9298280537012527595635),(1730,981904029939548275),(1731,1040449725315375251),(1732,1117024664487141574),(1733,1121523315305160857),(1734,132506654941353),(1735,16175128745),(1736,100067437764751),(1737,1121530463137489065),(1738,113812943519879),(1739,12618090910408166268950),(1740,968386083359547545),(1741,5903674262249538740366),(1742,1058466322848276625),(1743,8080637785666051260531),(1744,9335137988668561154249),(1745,64987511238522682488291475),(1746,1139531664151781490),(1747,1139547609419415733),(1748,9335174016363585175666),(1749,1121515066619011186),(1750,8670960626972531286130),(1751,1085495068377948360),(1752,12618036865563303231567),(1753,136904969724018),(1754,9335151511563211866289),(1755,481917599077490714),(1756,1117024664621359281),(1757,1139547609419292786),(1758,116009685147786),(1759,15054128499941211496480),(1760,131953610326070),(1761,131955221250102),(1762,138553297944777),(1763,1121525513388884082),(1764,1842004685268148230),(1765,1824007878944710662),(1766,1639378441600868396),(1767,1058459725644292241),(1768,132506990272655),(1769,3800385095994014294027),(1770,932356186829086859),(1771,981904030141407378),(1772,1085497268340605103),(1773,32039412254177976394047494),(1774,120960977551507),(1775,1139544860908757149),(1776,127558852403369),(1777,117651435413527),(1778,4462669911486872350414054800588938),(1779,1117024664621220021),(1780,1139527816330846322),(1781,128107668996300),(1782,76171514199764863985188979),(1783,481918149437284378),(1784,132506990387373),(1785,94905289007702009469853725),(1786,1121514518809354390),(1787,1040448076048335047),(1788,76473081472792229632860314),(1789,10200817695),(1790,1121528814138663081),(1791,968391027135135858),(1792,1139531116342476954),(1793,98416425255046),(1794,9187577545776174645362),(1795,127008023060618),(1796,12766200861180743499802),(1797,109412029908202684592807978),(1798,8634058125027981770890),(1799,8117414163180929843339),(1800,65287861012938631364616327),(1801,8486470663288824971407),(1802,517973337956999210),(1803,114852565067381536404766771),(1804,70730646787462470421659686),(1805,1040440377788973190),(1806,130306021105806),(1807,65288783381671362860073107),(1808,8634112154473709068347),(1809,127007485845639),(1810,108207494967663784778072111),(1811,1040450824424702118),(1812,127008023109798),(1813,65289927079803932852248712),(1814,1040449725651321031),(1815,8523364149785366216838),(1816,1666447868322136114),(1817,31131758528153741401669642),(1818,9335151499467107565724),(1819,517946396499173398),(1820,111829918476942290041921591),(1821,1540340479873966162),(1822,4243233054552609906714),(1823,11437499272096421175334),(1824,977399330801049742),(1825,128107534688406),(1826,15503319175),(1827,1139531115805270173),(1828,7748434218219788238904),(1829,14831779872),(1830,136905372786854),(1831,11585118260682304167978),(1832,1040450824827379878),(1833,1049465171377447046),(1834,1035947225669755014),(1835,136905372827849),(1836,15772262570),(1837,1966159),(1838,12617969311018801094687),(1839,7563957791726800871560),(1840,1966286),(1841,10604380193),(1842,131955221053470),(1843,120410416210059),(1844,136354006147224),(1845,132506923262125),(1846,792710509358227487),(1847,517963990832963606),(1848,119853948723275),(1849,1687569),(1850,1687696),(1851,1179727),(1852,65590129361329886120231052),(1853,1966224),(1854,15503507527),(1855,995415378779332754),(1856,139103993028781),(1857,139103992930477),(1858,1139543212648267893),(1859,4237642543515028428393852329292736487647207468),(1860,103371717906723774963310614),(1861,8634112154473641828406),(1862,27506272503543844001349638),(1863,15503507561),(1864,6494015110253986848910),(1865,1135011022429913265),(1866,130304208887976),(1867,132506923163821),(1868,134154512384051),(1869,13577348635934797389872),(1870,9187564034978299166872),(1871,1135039063264952395),(1872,1139547610761617589),(1873,136905372410025),(1874,1139544862318485692),(1875,1139547610761887925),(1876,12765628834750780792858),(1877,990912328639144093),(1878,1116978479159279703),(1879,9187460452737296728210),(1880,13355929156955920621615),(1881,1135026963468754974),(1882,5132056293189610989030578419245170),(1883,136904701190310),(1884,614090803705735650221237837995),(1885,103915929870504),(1888,8892398125847945208020),(1889,139104060145757),(1890,1121524415823773900),(1891,8043694749126906568850),(1893,8597218685024632193230),(1894,3357699280217754394630),(1895,86867525984283),(1896,34457559077345613054541847),(1897,8634058125027780444298),(1899,11437373171306787553299),(1900,199018786078797),(1901,1612345298024603689),(1902,65288783476248604570755208),(1904,75263159357832243644145800),(1905,614088687900872197106937569428),(1906,119311374590104),(1908,13208386729564038815782),(1909,108202698242195238399959087),(1910,224308023345251),(1911,11142887295272188502030),(1912,126458200178759),(1914,1117024664486740134),(1915,2103172047373022330904),(1916,1062978717159375020),(1918,8634112156672665083962),(1919,113811198722191),(1920,1135039063264690346),(1923,129207314800775),(1924,139104395591853),(1925,74961333870937287085711431),(1926,128103306305670),(1927,91277847448039477437923375),(1930,9150404784419448447030),(1931,13872496542763753201720),(1933,15089576277628300705802),(1935,995413729243398294),(1936,1139547609755197624),(1939,132506654679185),(1940,11437499272096421175318),(1941,1121528812594897041),(1949,9150422813659686715424),(1951,7896044219949998620695),(1952,138546586230899),(1954,3431472739662302363654),(1958,100949106358957323512569887),(1959,11437373169657520111647),(1962,1819518574713471015),(1965,5111707026057354508643886771110033),(1966,9187564045425672904857),(1970,72541969418522507976229004),(1971,1067448230181216398),(1974,222659493994568),(1975,1135039063264673837),(1976,224308761436232),(1978,10847144907794660253719),(1979,15089702393262884872232),(1980,1842038771873669164),(1983,129207314800655),(1984,120410415964299),(1986,127007485730951),(1987,284752505349182113926925770781),(1989,1058466873409659027),(1990,1040449175492542607),(1992,1751932692720738310),(1993,1121530463808970936),(1994,136904701239465),(1996,1139539912234213546),(1997,1085496716705767594),(1998,1085496717511073962),(2001,132506654941360),(2002,1751930493697449994),(2003,66498926925102680015872140),(2005,14314948153214964662301),(2006,9187577545777181294761),(2007,1612416773058781222),(2008,891425031574052344718489354278),(2009,13208954221050171277350),(2010,132505983983792),(2011,11437526291494759424041),(2012,6288294709540321106910483858055195),(2013,17833574498879822037737478),(2014,15827824379233628250182),(2015,299598718729367594470465421318),(2016,117581244339748101895807014),(2017,3911169165217732329512),(2019,8195009592078595304595239553302568),(2021,1139544860841803964),(2022,1823983689688825871),(2023,11142099159290017587238),(2024,950361788171845811),(2026,12765664862997775466522),(2027,132506990272657),(2030,8892109854235006476430),(2031,113813010768017),(2032,139104060121269),(2040,1139547611097522349),(2042,1121523314298642585),(2044,1010267275345448851108805279782),(2045,86441553765684210439553055),(2048,65288746582760457151651976),(2050,138553095553056),(2053,788210208870621318),(2054,9150638968851158327395),(2055,108202661326189092844003375),(2056,136905372278929),(2057,1121528813869981841),(2059,1121528813870096557),(2060,132503030800430),(2062,9187577548526832779416),(2063,1292583126337929242),(2065,1139547609419391129),(2067,995415378242396298),(2068,139104395567249),(2069,1085466478122467473),(2070,132503232192657),(2071,12618469225971206258775),(2075,9335137998015349203089),(2076,12765709898993511907343),(2080,1121528813870317752),(2082,9335169526511208923336),(2083,7563885732482690171016),(2084,8596943934656338837640),(2085,10469253151),(2087,5132036475266362384403459457794188),(2089,76472675437228434505547921),(2090,7637672708777528352904),(2091,6235720156976579199116),(2092,6309507128873035325576),(2094,66498483964537087903039633),(2095,720655664368648241),(2096,39216688545571643131650155491791970444),(2097,66196547657538609962229900),(2099,6235751686022261489800),(2108,1121530463137374361),(2109,65289853400915678606860438),(2110,75263491412736369298186390),(2111,111829881506892948957519927),(2112,720655664367935503),(2114,139104395698349),(2116,1824007880823758854),(2117,1139547611097522381),(2118,1139539912569774280),(2122,6494033124652764766344),(2124,98967926169768),(2126,108203104088588605979025455),(2127,71334740848004539675189385),(2128,708177872841491411418101317646),(2130,1139514621117661341),(2135,9335137998012329345196),(2136,284753715345052498618726211606),(2139,66800715464475091397607563),(2140,9298140900131283918875),(2141,72846414748459278966317232),(2142,113812742217867),(2143,851282596570955932),(2145,129206173786251),(2146,9150553451042148909206),(2147,14905478146905801613352),(2149,3874072990348069928984),(2155,127005875380393),(2158,963872585039945786),(2159,76171182140358783877128334),(2161,10604445729),(2163,9663946777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35345f782c30919 0x340c34c448d8cfa 0x16741848eac9a07 0x19f448b869d0b7a) (w 0x30e433e89f11a06 0x18cc3504c398cfa 0x2fbc2dc82c3182e 0x30e633e8c391a9a)) (q (w 0x30fe61f822b13e1 0x30fc681d0851979 0x1f7c0994c399872 0x3ab61f18cbc987f) (w 0x1ba611b83dd0dd1 0x11e44388bab0df5 0x3afe03b89ec9d7b 0x19f439686bf1d79))) (q (q (w 0x37c633e8df11246 0x1a647218c5315d9 0x172c1848ac91cc6 0x32f4398869d00fa) (w 0x32f469745cb8cfa 0x172c11b83ed066e 0x792576c3611872 0x3fc0cb8a351542)) (q (w 0x2aec1c090290266 0x28d657682091be2 0x2ec05f8b9307c9 0x26c40ca89150f36) (w 0x155c61a8aad1236 0xfb40cc806b03ce 0x19c44b81331246 0x4ac00583f311d2)))) (q (q (q (w 0x19f451a810f0262 0x30e42e589171576 0x19e1b082091be2 0x398a035c5f10c91) (w 0x4214033867d0fbe 0x172e33e8c3e80cf 0x85a3efc63319e5 0x1f7e33e87df186a)) (q (w 0x79c0bb8db71835 0x172c72b8c34946b 0x1a6a550c0670cfa 0x24747108a35058a) (w 0x2a8439a8ce10d7e 0x2fbc1b08901063a 0x1f7c73183ed0cfa 0x82403390850b96))) (q (q (w 0x85c1158c3480cf 0x2562162cead0457 0x153c48b807d083a 0x37a453c8ae917da) (w 0x1cc42ce8b6d102a 0x19c1f1867d058a 0x8ac491822b1872 0x19c5568a7880cf)) (q (w 0x19f41f182c51bd2 0x8ae4bb888080cf 0x426454242c58bfe 0x8dc03385cb9aee) (w 0x127c50d40678466 0x389234dc1431602 0x24041f588e91756 0x21cc33e83610d36))))) (q (q (q (q (w 0x240234dcc3908f2 0x1a6e34d867d0dd2 0x2a1439686bf1c41 0x273c5888289078e) (w 0x19f41b08919030a 0x19c461869b1872 0x1a6e4168918830b 0x6160c28ff11a05)) (q (w 0x34f45f78eb51591 0x1cc461c872d030a 0x19c33e8f090586 0x616334872080cf) (w 0x19a61b58f7506d1 0x245c2a7810f1cdd 0x26f46b08edd0292 0xf8401b82091fc2))) (q (q (w 0x2454584891c8dd3 0x137419786b88e6b 0x19bc391873509a6 0x16f448c859d0dd2) (w 0x30d401b8d67122e 0x170487182091cc6 0x17ec061869e8dd3 0x290407881e10966)) (q (w 0x8e47708da106ae 0x19bc33e872908fe 0xdc07f85bd0012 0x3c661a81c90b82) (w 0x395c184810d1dc5 0x3c4556869d0d32 0x398c61a82090392 0x3c637490e301fe)))) (q (q (q (w 0x8e2086c3092129 0xdc078810d0392 0x82473190e3186a 0x15bc05540f19582) (w 0x264010891514ea 0x77403280770016 0x3e8c6bb8e6d01a6 0x2b042de80f10412)) (q (w 0x8673190e3006e 0x13543eb8c590ea5 0x1fa45af8189031a 0x1e5419e87350972) (w 0x247448b891508b2 0x153c643856f1b42 0x246a055c43521c6 0x52c1b68423048a))) (q (q (w 0x11440ca80290f5e 0xe047f0810f0d2e 0x40040ba816d11de 0x23a411c81070156) (w 0x167401083070616 0x43407885bd1232 0x2b0473190e3006e 0x17042df84050412)) (q (w 0x389a010c8d71582 0x2ec4d24029888a 0x24640a98e6e8157 0x1ebc0ca40f19e52) (w 0x245c1b081ff01e2 0x16f4455890115ce 0xfb487140f1a1c6 0x346448e40f181e2)))))) (q (q (q (q (q (w 0x297c56984d31612 0x245448c859d204e 0x11342a2415387e6 0x14140e4c0cd1642) (w 0x54c004808f00ca 0x101487383ed11ba 0x16fc10490e31156 0x3c607885c10b7a)) (q (w 0x3c40a9c2151155 0x776121836e81e3 0x33f210ac9e502c1 0x30ec4d7894301e6) (w 0x114635f8e9881e7 0x3a22dfc2750471 0x2ab420240e99002 0x17ee635866f173e))) (q (q (w 0x1062154c43f0551 0x1f8c3a2467d89ba 0x1ba60c989ce8d33 0x270a19cc34f0671) (w 0x13742994723941a 0x2e4421f86f88e53 0x17bc2e3866a8e6b 0x13fc5528cc48b8f)) (q (w 0x1f7e56589248cd7 0x2c446b187190a65 0x270a38cc31d09ba 0x20b655b880193ea) (w 0x398a4acc65b1c29 0x278c50749bd9a4a 0x118c29b49e588f2 0x2b61f780ac941f)))) (q (q (q (w 0x28d64ae818f203d 0x159425a805b0159 0x2402056c4ad0a7e 0x2b251ac919146a) (w 0x351c2c240ada17a 0x1594056800a9483 0x5aa056c0f50a7e 0x12ba53cc0ad01ea)) (q (w 0x2a860028473137a 0x398c03285c903c5 0x2b041048005137a 0x15402f81e28b93) (w 0x140428e85c8954b 0x24622e4caa11cfe 0x114c51a4aa18b06 0x235c2e484d3021e))) (q (q (w 0x3d40568a7907d2 0x17266ea89ca815b 0x1722056ca79015a 0x2b653c80ad08e6) (w 0x30aa180c3010f29 0x101c18045c98446 0x150c087891709a6 0x52a056c0ad1397)) (q (w 0xd1605680f5068a 0x2a3efc7df1201 0x150c07a898f217a 0x3d477f4a35868a) (w 0x150c09c8a351446 0xd142a184b5068a 0x14fc05680f5028e 0x20242c140ad868a))))) (q (q (q (q (w 0x8245528ac081eb 0x11a402a87e4828f 0x39fa02ac0931a42 0x272c25a43458b16) (w 0x1514056c0ad040a 0x272e282807c840b 0x1b603690b703cd 0x272a31ac6351371)) (q (w 0x23d2511c4030b76 0x12ca47ac8ff103a 0xf247d54a359ab6 0x60c0c0897d0e8a) (w 0x8f41218e3d063a 0x201e08c880694f3 0x5fa343ca4f0d0d 0x134c4dd4a4f8b72))) (q (q (w 0x1a145af83110a6e 0x14e2552c1190f2a 0x7f474684a1024e 0x2d7c2f384bd044a) (w 0x395255bc7951012 0x124c4b2453d8a7a 0x2b2e60489810d3a 0x792576ccb91811)) (q (w 0x97a5cfcca50342 0x14944db4bab996a 0x312c6358c77080a 0x26de09283008a4b) (w 0x3052615c6d70809 0x3c1c05945b58b6a 0x21265d588489877 0x349c2e54c3f86ea)))) (q (q (q (w 0x9ec66145cb968e 0x2de45928d4f0472 0x32b465c4c598c4e 0x34aa643c6d5007e) (w 0xccc0054cbd9a6a 0x11d45c44cf396f6 0x3bd431f802b0016 0x32aa31fc6890466)) (q (w 0xcda681c2350652 0x1824681881704a6 0x2040c681f89a07 0x4460888f1a9a43) (w 0x57c2c281891899 0x438c3f08d210222 0x6544c688d71156 0x39bc35f8cae8223))) (q (q (w 0x1c4a3f0c5330d0a 0x274c3244c4d92d6 0xcc435e4caf8c82 0x63c3918b6109a6) (w 0x15f424f88d71366 0x11641498caf0c82 0x2bbc6f7433187e2 0x15f4461869b1142)) (q (w 0x2bbe1378a649143 0x196434e8691123d 0x9144ff82f30e06 0xa4c48d833111de) (w 0x249422c88a08663 0x127c32082930b52 0x16a432c87028b53 0x76435845a98526))))))) (q (q (q (q (q (q (w 0x18a430741d98bfa 0x10b46418dbd165a 0x13e452c469196d6 0x228627584048e07) (w 0x1012596ccb90e21 0x2a047304d259536 0x153420e8a4a9a4f 0x11c45634d3d89f6)) (q (w 0x40627781009bab 0x14da6f8c56715d1 0x208c48b4e2799aa 0x33ea736c407084e) (w 0x2cf412f413f827e 0x97c62b4cfb95e6 0x168c4924c57880a 0x1a72131c91904c6))) (q (q (w 0x98c1048c6d19d6 0x260c338864d08a6 0x1c040de42639cb2 0x1cc41db894a8e03) (w 0x1c044c182630cde 0x95426984f71396 0x153472c8259003a 0x97c50886070c22)) (q (w 0x95c703854f17ea 0x1c641842d1c8a 0x93c11c401d800a 0x18144da8eb91df2) (w 0xffc0a18eb8849f 0x9fc1768d1a8287 0x3be411c862b050a 0xcbc12786090286)))) (q (q (q (w 0x33a430f86bd0a9a 0x11bc4fe800b09f6 0x19d43268467092a 0x33ec62b83ff1cb2) (w 0x2c620a1c01d169a 0x93e00484fb1bfe 0x98e19b8de71a05 0x98c6498235111d)) (q (w 0xffc72c84930546 0x2c66b84ed18ae 0x1522131c01d049e 0xbb612f8c5709da) (w 0x2c24990c304c5 0x7412782ed0ce2 0x435c1428d1a84c7 0x2a0c64982391a06))) (q (q (w 0xb7c4cb8944850b 0x33fc70789150116 0x1adc11d8c8106be 0xa1411a83291dea) (w 0x19c413183f111ae 0x34cc0298d1711d2 0xa8c15082a50c9a 0x93c005805d00c2)) (q (w 0x39641448403003a 0x9dc68d406185da 0x2a0c11c8eb704e6 0x284432686711b66) (w 0x2a0c029846f0542 0x50c03082ed1cb2 0x96c1198ce480a7 0x1af4304832f05d6))))) (q (q (q (q (w 0x13ec674861f0eca 0x7403080530016 0x14e0a182ed1cb2 0x337467e8a07135d) (w 0x741768e5900a6 0x224041874480a7 0x50e10f8d9a80c3 0x1ca2127cd7303f9)) (q (w 0x304a12dc3430696 0x155402181890026 0x39bc2c287750602 0x10e437c426389ba) (w 0x3082139c61b0bfa 0x185437f428590ee 0x1b7c36e86b48543 0xbae35f86b68547))) (q (q (w 0x10c7a242ed8622 0x2c3444c85350b06 0xca626e855b0aa6 0x12f46908fa5115d) (w 0x1e5457486058eb6 0xa161428d148c37 0xdae1b589e902bd 0x171230fce4318bd)) (q (w 0x18422e2c07d00d2 0x7600e8027085a 0x3622013cd4b12f5 0x25ac5f646dd884e) (w 0x1c0625289668dbf 0xdbc7aa82490ea1 0x16123b2c1251762 0x108457d4877824a)))) (q (q (q (w 0x1e644d244219502 0x3c7a3ccc8e9129a 0x274103488f825e 0x4f402948998442) (w 0x252e1228806928b 0x15224a6ca750809 0x13ec6d14997825e 0x27f652988e893d3)) (q (w 0x11463db84510d09 0x2302130c3eb04c1 0x272c73f43eb83da 0x272e11b8a8a9183) (w 0x1d4a107c20f1a1d 0x15c3a34a07810a 0x230c149820c80af 0x225c48e88d71202))) (q (q (w 0x37e420f88bf0fbe 0x3e041f883e90cae 0x166c27884ad12b6 0x11cc25980a311d2) (w 0x240406388c28147 0x2b04106c8d7018f 0x16f40528b1694a7 0x1dc0518e5314a6)) (q (w 0xfa400284ad0966 0x11cc2cc8ac707e2 0x12cc049899e8147 0x28c529c91f08e6) (w 0x2a3c45f40a380ae 0xfc456048bf88e6 0x1dc050820c9517 0x367a106c7471516)))))) (q (q (q (q (q (w 0x28c2398009117e 0x28e1f4820d034a 0x8364808b1111dd 0x14741648b3902dd) (w 0x244de48bf8a2e 0x2a2e3a380a1000a 0x1e6c1f282f315fd 0x12fc1e24a8f832a)) (q (w 0x1c1c18682370586 0x294c5478ac915fe 0x107429e8405092e 0x16644c08d331a52) (w 0x399c47480a3000a 0x1d1c02c809300ee 0x11cc2cd84eb08e6 0x228c45d8818897f))) (q (q (w 0x39542248a171562 0x245c5458df91ca6 0x28405180050296 0x12fc0048d9f0e8e) (w 0x16f44f8859b0a32 0x161a45dc4730b32 0xbe403b81250192 0x22ec25640c99b82)) (q (w 0x28404985bd044e 0x89e23985990e8e 0x357c56b89f315d1 0x3242568b6f080e) (w 0x2a2c3a3809300ee 0x167426984bf122e 0x166c11385990a32 0x399c47480a308e6)))) (q (q (q (w 0x27cc5de8dc08193 0x101447f849713ce 0x12b4203841f15ae 0x1d1c04980770192) (w 0x12fc05189171516 0x166428c859d09a6 0x28e11384730b36 0x19645ec8c530865)) (q (w 0x132c5da88e5095a 0x21ec2aa855712e6 0x22444738b6d13ce 0x24c00282270146) (w 0x245c54587470142 0x167425f80091b3e 0x15c69984730b32 0x28618f836e80af))) (q (q (w 0x28e02b8f8b0015 0x165a064c0810ea5 0x33a4079422789ee 0x12fe269803a88e7) (w 0xb8a115c22b1dd1 0xeca171c6711726 0x338c34287950d4e 0x16121d9c38b0232)) (q (w 0x17e434a45878e02 0x1a9e5b689ff10a6 0x6b60d681990fbd 0x35fa380c58f11d1) (w 0x1241d7445d88ba 0x284448b4747875a 0xf3c10087209123 0x285c6dd863a9177))))) (q (q (q (q (w 0x279e56f891c92e7 0x2312529c307123d 0x4ac0a148c5883e 0x2a3e04b900a9517) (w 0xf8e03783e303d5 0x5d61ce8cc102e9 0x34430180650015 0x2a3c56090e30412)) (q (w 0x35d420246039cc6 0x1fe2095c12b01fe 0xae470a47f98b46 0x103c2ac8a24951f) (w 0x365c2f18d62944b 0x258a56fc1f303e2 0x144c3ca4b0d8972 0x1ab258bc40f0a27))) (q (q (w 0x158c3e645f98bf2 0x7dc241804709b2 0x206c0fc8b990a2a 0x120e2d2875b1012) (w 0x1b9e1f08c350dcd 0x240259cc4cd115d 0x22ba5c9c919031e 0x168c39c4bd98e8a)) (q (w 0x186c2af89f898a7 0x1e543ad8d211f4a 0x320608a85de98af 0xd5a17fc2ff1cc5) (w 0x1012641c139005e 0xc1c3014cdd8212 0x18c62b486308c07 0xc7471f814f06dd)))) (q (q (q (w 0xa2c1488a62829f 0x6543ae83af14ee 0x1f6e3a487da99c7 0x8e2672cfa503a5) (w 0x22121f1c0ff07c6 0x1ccc2a448858272 0x43c1b647339562 0x33ae2b890229563)) (q (w 0x33ee7db8fc30d59 0x90c3a68f9119c9 0xb74148828b047a 0x33960ca879b05b6) (w 0x8c2649c3371925 0x20145384d039eda 0x29144bd48058932 0x2540538e74948b))) (q (q (w 0x152c6c2854c814f 0x29c5288e749a1f 0x38440e787329a2b 0x34540178207000e) (w 0x73e1048141014e 0x247432986711cc1 0x264414489011e1e 0x23a447781950f36)) (q (w 0x34c1798c6d1236 0xfcc0e789650412 0x345401783ed07e2 0x6fa0e7c0a714a2) (w 0x1c00281b1208e 0x345401783f1040e 0xfb40e78ca712ca 0x1cce0a08209014e)))))))) (q (q (q (q (q (q (q (w 0x14cc1e38a930fbd 0x674480831d1622 0x134c3998d0f18fa 0x5dc0e7842d0a9a) (w 0xfc410388ef07da 0x5040038209014e 0x81c0ce8152839f 0x2543c447338412)) (q (w 0x343c0e787331527 0x1cce0038141085a 0x80c528872316c1 0x13dc02984d302ee) (w 0x1ccc0a0842d0a9a 0x1c8c54982068e47 0x1c8e0e781410412 0x23bc4808e3d1239))) (q (q (w 0x81c0bb83ed07e2 0x50405383f311d2 0x235423d47338412 0x34540a9819d1a1e) (w 0xfb452887331a32 0x824053820707e6 0x73c0a08007000a 0x15342698aa0814f)) (q (w 0x114c23d80711642 0x1e544048177000a 0x81c0e78153033a 0x8240a0809514a2) (w 0x1a5c648870a8e67 0x272c11c830f0db2 0x334068849d0062 0x972018c0711cd2)))) (q (q (q (w 0x1014016844d20ce 0x1c8c00380311d5e 0x67403e83f307e2 0x294410381cf02a6) (w 0x145c39980950412 0x504053854b0a9a 0xc4441f891a805b 0x2dac5ad85210d72)) (q (w 0x6543d784ed0c62 0x97682384048063 0xb400f84250062 0xfcc1f688ef02a6) (w 0x73c104809507e2 0x73c3c480a70e46 0x2b0454d8ca4805b 0x8e2018c02d21c6))) (q (q (w 0xc2c1f280a78722 0x183c261891f1a32 0x940118139000a 0x309c2c8849d058e) (w 0x26448a81950f36 0xbcc04b88e9034e 0x35401880cd00ee 0x824560896500e2)) (q (w 0xb473190e3005e 0x73c34b8db8839f 0xc46138591093a 0x1c406680d50ae2) (w 0xbc1048ac112ca 0x73e0168e6321c6 0xb0c11c830b1cb5 0x73c49081e7020e))))) (q (q (q (q (w 0x33406a8099122a 0xc4104896500e2 0x438c731802f1582 0x9ec75d4031805a) (w 0x296a0e7c0d503ce 0x1bc2028239084a 0x2f9c066430f80e2 0x5cc084830f07cb)) (q (w 0xbc0188c8302da 0x438c5608e630272 0xf92018c02d0412 0xb47318209005e) (w 0x438a1f2c02d21c6 0x424187444d805a 0xbc641817302da 0xf9422681391cc6))) (q (q (w 0xb4560802d0412 0x22141d081ea82db 0xc2c11c81070722 0x3542b88139021a) (w 0x25940388209005e 0xb40b68e631582 0x24744be8900861f 0xdfc15383111cb2)) (q (w 0x37940e783c70586 0x1c00283e90382 0x35441888e90046 0x1c410480cd012e) (w 0x246a0e0ce631582 0x7044778ebf0c1a 0x309c511830f1b72 0x15c409c8031000e)))) (q (q (q (w 0x35417980250046 0x33404c809711d2 0x25940388209005e 0xb40b68e631582) (w 0x121a011c02d21c6 0x69448e81e7078e 0x2b04104806518ca 0x8c4e240259cc6)) (q (w 0x18a462f402d9582 0xbcc6c889ed1236 0x33406a88e900ee 0x2c03282090c06) (w 0x438c01b8ac10046 0x245472d83611cc6 0xe6408680d68063 0x152c0b982390846))) (q (q (w 0x23bc09d839119ce 0x16ec4b282090062 0x398c8718ca5006e 0x8c005802d00ae) (w 0x259453a40319582 0xc409780ff194a 0x2b04871802d0b76 0x30a4492402d9cc6)) (q (w 0x2b0427c81a10063 0x11b408487e4812f 0x16f4032814700b6 0x82404b89250016) (w 0x398c56090e30046 0x41c7494097805a 0x35e03285c903ce 0x16c23690630fc9)))))) (q (q (q (q (q (w 0x2b04871820900ca 0xdc6b3416d9cc6 0x337a0d2c5bb194a 0x368c0d281e5069e) (w 0x5b400580ff09f2 0x2b0487180230412 0x25c4e387151cc6 0xb60118ac1005a)) (q (w 0x25e09e81ab0e05 0xb404b80230015 0x295452b868682db 0x11240b988251506) (w 0x390c6cc8ae50846 0x166469585bb0ade 0x14bc02d84eb1c8e 0xfc467e820714b2))) (q (q (w 0x8241f98057026a 0xe0464a8710834b 0xc120d5ce371576 0x246c0d58029194a) (w 0x1ebc0a7823b048a 0x43c032808f032a 0x23a445587890a5e 0x23bc079820907e6)) (q (w 0x5b40d2890107e2 0x2a0b6c02d0046 0x4cc09a8207011e 0x25c011816d02a6) (w 0x25c493802d0412 0xb72016c023005a 0x5b60ca879b20be 0x69648c83710951)))) (q (q (q (w 0x1afc375833f19f5 0xf1c3ef89231c6a 0xc7471e8b110516 0x1ebc5248943139e) (w 0x2b542fa819508f2 0x5dc480802d0046 0x3e40a98a3911de 0x2f843ef8b108357)) (q (w 0x12cc4e084931286 0x30cc20285710356 0xfc44778ad31472 0xfcc47489010406) (w 0x3e40bb8153026a 0x6920d5c02d037e 0x292c2a68945080e 0x2b4c66441a589f6))) (q (q (w 0x134c48e82890ca6 0x3aa44e787df08a6 0x1a6c106885d0a2a 0x20240d288c3119e) (w 0x246451c87950fd2 0x23bc48a80770016 0x6ac1f88899040e 0x240401680230412)) (q (w 0x6960a981350266 0x134c33a89651865 0x230c48e85150ca6 0x2c443ca81ad1012) (w 0x5dc71e805d00be 0x202439089508357 0x1e543ef88d110f6 0x3d94338867b16da))))) (q (q (q (q (w 0x101424e86591ece 0x171425980cd006e 0xb448c81ab1822 0x23bc1f988e91202) (w 0x14402f817707e2 0x4cc0d2808f040e 0x1461048153026a 0x25f202fc54f1811)) (q (w 0x28c448a41538622 0x15342038919123a 0x694277800a834b 0xb401187950fd2) (w 0x2744104820700ee 0x7920d2c0510046 0x384c78f89450672 0x65c277810501fa))) (q (q (w 0x297c0d2800b0286 0x1441f880230412 0x2c842a241a58806 0x2d4c1c08cb9160e) (w 0x23bc104831d1e52 0x14a435c41ab8806 0x1f42768c7903d2 0x24040ca87af0356)) (q (w 0x23c032810f026a 0x69400481990a5e 0x69602883f1005a 0x2d6c491856708a1) (w 0x38a448d41ab8c62 0x6ac0a7823b048a 0xfcc47481950f5e 0x4d405688ab1202)))) (q (q (q (w 0x6941f888ef021e 0x14bc0a1800a8357 0x69404e81ab035b 0x6b20d2c0510046) (w 0x23720d5c09d0046 0x6ae0d58a5f00d2 0x334068827d0079 0x6b60cc88b6807b)) (q (w 0x1f40788dc50079 0x297c0478065035a 0x6fe0118209026a 0x7068628bbd1cb5) (w 0x134c584864d1239 0x53c122891b0382 0x1f424b81950f5e 0x2454455859d204e))) (q (q (w 0x114c289414f9232 0x19ec73041c180ee 0x70424e82cb07ce 0xd6c077854d080e) (w 0x23a40a781e703c6 0x2c48a82030136 0x8c1048901007a 0x6fc29783f111de)) (q (w 0xffc01681a50356 0x1f4a04dc05100e2 0x824005814f832e 0x706038852f0046) (w 0x73e18e897d1239 0x240c4838b091215 0x368c2698bb9039e 0x3fc45c83c70672))))))) (q (q (q (q (q (q (w 0x1f424b800b032e 0x23a40e0859d204e 0x23bc011809b07e6 0x6ac0df852f07e2) (w 0x144038802d034a 0xf1c68c81ce8137 0x23a427d80ef03ca 0x65c20283f315a6)) (q (w 0x11ec1f888ef0412 0x10120e0c52f005a 0xb428281cf95a6 0x8c0e0800a83d3) (w 0x6fc480852f0356 0x14401681a50356 0x28046b341c18136 0x170c07881e9032e))) (q (q (w 0x6fc04d81c100fa 0x14401682090356 0x6644a3409b834a 0x27b4717891a81e3) (w 0x696474802306c2 0x1a7c57f81d50255 0x1dc0d282f305f2 0x2c0cb82071472)) (q (w 0x23a407883f111de 0x4d4011820907e6 0x65c057412b8f12 0x8c00580230412) (w 0x39d2057c789026a 0x19ec562412b8256 0xd6c00482cb07ce 0x81c02781e303ce)))) (q (q (q (w 0x6640958789026a 0x144104809b015e 0x81c027805b093a 0x6640958789026a) (w 0x144104809b015e 0x27b41798546834b 0x366472184231236 0x78c08481a5080a)) (q (w 0x81c4778077009e 0xfcc0cc88e907e2 0x1e2409a8209015e 0x13e028809b0256) (w 0x152420e88bf0809 0x4d401182091b32 0x1a7417c40af92ca 0x3afc259419985e6))) (q (q (w 0x126c4c0891b0332 0x2bc005814f092a 0x3c447483f111de 0x4d4095804f07e6) (w 0x824028809b0f12 0x15c401f404f8046 0x26e276854480a3 0x27da057c2f111d1)) (q (w 0x1b5c35c40f184d2 0x53e04f88e88257 0x10120ccc26111d1 0x2c0688a3900e2) (w 0x8c104895b05c2 0x696731809f1582 0x101427d80690015 0x24742f683791aa6))))) (q (q (q (q (w 0xbcc34a86590c9e 0x8ec1f781a505e2 0x247c30a8a2b16fa 0x27c25a840704c2) (w 0x21cc5b688530046 0x246c4918e6308f2 0x2cc1fa41a5809e 0x15220d5c04f0046)) (q (w 0x6940d541bf89f6 0x359c00541a59246 0x6941ff803720aa 0x398c01182091582) (w 0x8c05941a5809e 0xa2472c41ab9246 0x7064c580771aa2 0x2474787908114dd))) (q (q (w 0x6ac47782450382 0x82447481950f36 0x1014038891b1202 0x2b04731856f0ad6) (w 0x247a0d5c04f034a 0xd7435d8925107a 0xbfc6f2823907c2 0x24742298035060e)) (q (w 0x258406680d11382 0x2c0d5809f1b9e 0xb4011820900d2 0x1c4491891b0a9e) (w 0x398c2b7856b080a 0x438c02781a51582 0x13c87141a5809e 0x2c6468e1e8357)))) (q (q (q (w 0x19643268bb708de 0x82478b838118a6 0x246456081ab0046 0x246c0168b6d10de) (w 0x13c49186c1034a 0x247c62d8ac88383 0x249462986590382 0xb448c8923034a)) (q (w 0xc741a888e88383 0x17b470586ad0526 0x270c5368a9f123a 0x3be20eac9230d82) (w 0x247c35083070612 0x153c37c893d0c26 0x19643608e630382 0x24944918c5303aa))) (q (q (w 0x245448d8b6d10de 0x24040168919034a 0x69432a41c1809e 0x100456441d5923e) (w 0x11643218659166a 0x308c580891d0bda 0x270c54f89190042 0x7040ea89151236)) (q (w 0x7060d2804f005a 0x396a0eac12f1495 0x7a6237849d0ce2 0x7a448e888d11ad) (w 0x1943ca880912ca 0x414c06b41e99cc6 0xd5c13d8cf50472 0x11240b980d5019a)))))) (q (q (q (q (q (w 0x134c0f4854b0862 0x240403e820915aa 0x19448a802d1232 0x6940d581d50016) (w 0x398c0e08ac10046 0x27b447441e9809e 0x334179830300ee 0x194083815901aa)) (q (w 0x3acc25181d28407 0x24642698583044a 0x2dca13ec7951012 0xdc677827d02ca) (w 0x5dc67a80cd006a 0x23bc10181e303d6 0x1940f4810f0276 0x398c48a891b0016))) (q (q (w 0x13c56080230412 0x7040ea802d00fa 0x1cea0d2c1a50356 0x2494566891f0d7e) (w 0xdc11c8c351fba 0x215482a891d006a 0x2b0487182090126 0x6fa0d5c59d1cc6)) (q (w 0x36ac0d5800b025e 0x438c2b8802300fa 0x7061cd8238837f 0x3fc51c816f1e56) (w 0x1dca0f4c571025e 0x1a46af86e50736 0x7a400588550356 0x309461a892f2022)))) (q (q (q (w 0x15c47318ac10046 0x6ae0df820921c6 0x4ec1c08e3711dd 0x1d8c4668711021e) (w 0xffc01b8b371ace 0x6fc0d5815b02ba 0x15c47318ac10046 0x26e20adc20921c6)) (q (w 0x38dc1c08b071d96 0x2334087813b11de 0x1d620aec5710046 0x3fc51c8ad514ea) (w 0x2b04011815d025e 0x57687185711cc6 0x152420280f920b9 0x6ae09780ff1472))) (q (q (w 0x152c28d8407175d 0x33bc74941bf8a92 0x5643b981bb06ba 0x11e443981bf02c6) (w 0x34448e80350bda 0x26f4032885520aa 0x57461281ab0016 0x246c7318ac10046)) (q (w 0x24040ad90e30ae2 0xb402781a50412 0x42484f840482bb 0x8e40f58ec7058e) (w 0xd401b8e9301ae 0x26f4032905501a2 0x2b0487182090016 0x34f40d541639cc6))))) (q (q (q (q (w 0x33d406841bf825e 0x1940dd85c91d26 0x4ec10188ee83d3 0x33d406b427d8412) (w 0x1124170c0d5019a 0x7a413e854b0862 0x6fc005816300ca 0x56c0ae803f1b56)) (q (w 0x398c560802d0046 0x438c2b8891b1202 0x56e0d2804f0412 0x24720aec06505c1) (w 0x8e415f8b090ca6 0x134c07c81e106aa 0x38ac2a4816f006a 0x246407f812f0412))) (q (q (w 0x3ed20b1c915005a 0x2454261891f060e 0x339486541a59302 0x21bc46b8aab0df2) (w 0x2db417982bb0796 0x3442f5873910fa 0x1b040d288e9016a 0x58c2a785711246)) (q (w 0x125c248898100fa 0x1014480892500e2 0xb40118209186a 0x28e4004814d009e) (w 0x29d20b1c59d02b6 0x413c49241bf8ade 0x23bc1f78c53016a 0x82432c82cb1622)))) (q (q (q (w 0x221a13ec3c70046 0x1be215fc7951012 0x114c15f42e18d82 0x248c4a1827d093a) (w 0x5dc6c389011232 0x6ac0f181eb0ae2 0x6fc202816300e2 0x24027802d0412)) (q (w 0x3fc0ad8a39025e 0x13c560804f1cc6 0x6ae43e892282c7 0x1d6c2698c4f03f5) (w 0x175c3ca8225010e 0x1f446b8b9311ae 0x245401689190b3a 0x6fe027815b1812))) (q (q (w 0x9f60ad8c091cc1 0x6ec1aa8cef03d1 0x1524282810902de 0xb4104813b19ce) (w 0x58c0058e631582 0x7a60df8023009e 0x3f7434e8cf51a45 0xf1c58843058612)) (q (w 0xc3e0f181bb02ee 0x41c1adcf270471 0x82413e8305061e 0x58c00580651202) (w 0x13c7318ac10046 0x23bc0ad802d037e 0x2c6c04d41e983d2 0x9f618388e88137))))))))) (q (q (q (q (q (q (q (q (w 0x196486f83058f7a 0x5bc04d8405093a 0x8e422c835d06aa 0xdc161891d19de) (w 0x3340688657006a 0x5dc67a805d078e 0x8240f181470376 0x245401689191202)) (q (w 0x2c032815b1812 0x398c560802302c6 0x1760f481bf009e 0x195c18584c30f31) (w 0x1dc02d805919de 0x3340ae82f30606 0x2404104815901aa 0x56c6048915005a))) (q (q (w 0x8c0b1800b00ca 0x17408381bf1cc6 0x5ca04dc04f1582 0x56601a80d504f6) (w 0x3a4c1658a8901a1 0x10140ac8cef0472 0x82404d854b0846 0x58c005806502b6)) (q (w 0x41c0df8e630046 0x13c560805d0212 0x101416390608137 0x34401a80370472) (w 0x26c67f8cf5019a 0x6fc02e81070212 0x2b04731800b00ca 0x13c01680230412)))) (q (q (q (w 0x33d473c405d82c6 0x2b041048cff03d6 0x12f4601409b9cc6 0x11644fa84d90986) (w 0x5dc15f89c3044a 0x1674104816703c2 0x1b046a48981122a 0x2b042b78c35124a)) (q (w 0x5b20aec5711246 0x2e4c2c785d7002a 0x23a43ca875b11ae 0x57406680770122) (w 0x35244c0891500fa 0x56c104809b0b3a 0x19401689190ade 0x2b0401181630016))) (q (q (w 0x26e027805d1cc6 0x167461a8d391249 0x2a7448e415d9582 0x2cbc06b86590cea) (w 0x2a7c4fa815d093a 0x19448082091386 0x229a06bce631582 0x2cbc48e865905e6)) (q (w 0x35c03e8657093a 0x24467a891511d2 0x1dc4de805b00b2 0x101401689191202) (w 0x15c4491856b0ade 0x8c0b1800b00ca 0x13c02e8e631582 0x1a0a048c09b078e))))) (q (q (q (q (w 0x127422c8659060a 0x17240a3891d02ee 0x19448c807d00a6 0x57648a8e631582) (w 0x12720b6c65918a5 0x398c5608065028e 0x69406b88e8828f 0x5b40a38d4903ae)) (q (w 0xb0c677892502ba 0x245401a816502ce 0x24450880cd01a2 0x248c032809b078e) (w 0x240448c800b080a 0x15bc2b88ac11cc6 0x8240b1805d0ad6 0x56c027802d0046))) (q (q (w 0x2d2a016c04f21c6 0x3294005803700b6 0x89c5638add111e 0x8c10481a709ee) (w 0xb47318ac121c6 0x19403e81e6809f 0xb410481a310aa 0x67c07f89e880bb)) (q (w 0xb4011800b134e 0x562048cac121c6 0x33204dc91b0406 0x8e401a865700b6) (w 0x82402e83db07ae 0x398c032804f21c6 0xb45608091054a 0x261c211891a80bb)))) (q (q (q (w 0x9fc4b2840513da 0x82406a849d05e6 0x24ec47483e911de 0xd4591810900ee) (w 0x33fc1ed83d70472 0x8c03189bd00fa 0x1940d1804f0012 0x438c0168ac10122)) (q (w 0xf6c02e86831cc6 0x26f403e8cff07be 0x13c004802300c6 0x398c04880650346) (w 0x35202ecac1005a 0x8e401a805d0616 0x1f467f83db07ae 0x8c1048063137a))) (q (q (w 0x68c004804f21c6 0x2b040488065005a 0xf5c0f0405d9cc6 0x415c11c4063820e) (w 0x194031829d00b2 0x2b0404881a31cc6 0x166104802d21c6 0x15406ac41d0809)) (q (w 0x784036807d0212 0x415c11c83db03ce 0x18c02c805d00b6 0x13c04881a300ca) (w 0x2b04871802d0412 0xcec1e2404f9cc6 0xa7402cc3e900ab 0xf6c554800b0346)))))) (q (q (q (q (q (w 0x8c104823700de 0x398c56090e3005a 0x18c02c405b809e 0x397a02cc209005a) (w 0x5b448c405d8616 0x121c48e80eb162a 0x2594491805d123e 0x13c104856f0ae2)) (q (w 0x16c11c80350346 0x24941e38e6321c6 0x1b6560802d07be 0x2c5432c88010e39) (w 0x2463608487123a 0x13c0488afd1245 0x438c01a805d123e 0x2b04731805b0472))) (q (q (w 0x4ec673405d8412 0x100c376805c8123 0x2c8a02ec04f124a 0x438c63386ed0212) (w 0x6aa06bcac107be 0x82459181750b3a 0x3ae73190e3006a 0x101447784230135)) (q (w 0x249404880eb0212 0xf1c1ef806d00ba 0x2402d823900b2 0x68c0318e63009e) (w 0x82401690e31582 0x21f42d189188123 0x9648f804f004a 0x94491839d1f59)))) (q (q (q (w 0x77c20280910072 0x17406b80eb0212 0xf1c1ef892500da 0x240278e6300b2) (w 0x2b040d180630472 0x16c104802d21c6 0x18c11c803520b2 0x438c01682090346)) (q (w 0x9602d8e631582 0x8e401a87bf1ac1 0x94005819f00c6 0x438c01680230412) (w 0x9602d8e631582 0x101411c832b0201 0x4bc07f8a75006a 0x2c4b28d67033e))) (q (q (w 0x16c012806500e2 0x8248718ac11cc6 0xb41f6802d0046 0x96030874c8047) (w 0x3462016c067215d 0x2dac269858308a6 0x398201ac7951012 0xd42a79005005a)) (q (w 0x245448c8331123a 0xfc401185f511de 0x29441f988e907da 0x504103819d02ee) (w 0xb60058095043e 0x343c2a6801d1c11 0x246c3ca842d1012 0x5dc0ce802d0282))))) (q (q (q (q (w 0x254528821f040e 0x2ca2016c00b0282 0x116407a40358cea 0x74269890b0f2a) (w 0x5042168d0f0a9a 0x28fc8224039920e 0x3694486902d190e 0x145c40e89130986)) (q (w 0x8c2a5854d0a9e 0x87c276825c809f 0x335c212801f012a 0xe4483807d009e) (w 0x5dc0ce8a511206 0x25410f8141040e 0x31b423d404f87e2 0x101c00f8e191a32))) (q (q (w 0x2424122804f1a1e 0xb447689030072 0x29441038177033a 0x87c00580950282) (w 0xfcc47483ed07e2 0x11ec813905c805b 0x1c424b81e28073 0x1a7434f8e43080a)) (q (w 0x2464198891c809f 0x240401c8d19122a 0x1c4748ad501de 0x2740cb821f012e) (w 0x398201cc13d0286 0x16609e8143013a 0x35844918df11155 0x167461a83551bda)))) (q (q (q (w 0x187c0f181e10472 0x3644061830b0612 0x3bc02c804f018a 0xfc401184fb09de) (w 0x4f40a18197043e 0xfb41f9802d0072 0x40b41a781e080b3 0x13e0e7804f00e2)) (q (w 0x43145928f2b2055 0x16e07f8103020a 0x14840f283390d69 0x16c07e804f0a3e) (w 0x65c1f683f1043e 0x164730813d0a92 0x2741f983ed0072 0xb6016813d0286))) (q (q (w 0xd6201cc1c90079 0x33478687110502 0x167471b8f3a807b 0x4d45ad810f0046) (w 0x2b9c016852f07e2 0x14740d6404f87da 0x230202cc21f18f2 0x16428c804f09ee)) (q (w 0x14bc09a8009015a 0x1410f8039005a 0x14bc09a8065011e 0x14fc01c404f805a) (w 0x1940478005043e 0x13a01cc52f026a 0x141f8821f007a 0x14bc09a8065011e))))))) (q (q (q (q (q (q (w 0x1532016c02d0072 0x11e201cc54b1c82 0x1c8201ec0b10eae 0x1a5411885e7056e) (w 0x1b2c26489750faa 0xe241c286f9099a 0x25ec4fa885310de 0x13e2ab89c316da)) (q (w 0x1663ba8c9b0449 0x16e5a884b918ad 0x1ecc1e7818507f9 0x1c7a02ec38f13ee) (w 0x17602e83470692 0x135c363855110bd 0x1b621b853880c7 0x2b82047c01106dd))) (q (q (w 0xc441b7409182ee 0x25e0438dc8812b 0x238a04dc1890ee9 0x1922058c0110026) (w 0x33b2025c0490096 0x18b44f840c384da 0x2462062c03f142e 0x2732066cb931ac6)) (q (w 0x914807836f0622 0x36e06d88d681af 0x3ae48a89b11235 0x3a343a98eed0551) (w 0x3f64b581f681eb 0x4c02184891c4d 0x16145748b5f086e 0x4063ca89670eea)))) (q (q (q (w 0x244a081c4f116b9 0x31ba082c9070ff2 0x2402084c4dd0b46 0x4be48c81172162) (w 0x22ba09dc4671855 0x2ff421b867d0f96 0x4f63ca8ae916be 0x16ac25e8ab309d1)) (q (w 0x11e457489e30912 0x2d1428f8fa68283 0x1be0378f2b202e 0x51e48f8a531649) (w 0x92a0acc81d1179 0x376c0fc415b8f1a 0x20243ad8a3d1faa 0x62c0e9415d8f2a))) (q (q (w 0x92c3c587490102 0xc74794836f0712 0x2c120b1c1950f5e 0x1e9471f416593c6) (w 0xdda0b3c6130dfe 0x2f244b1416d824a 0x5d609e8263147a 0x2caa0c2c7d51ea9)) (q (w 0x1b7c6b541978aae 0x185402741a38b46 0x4b40d08c8e834b 0x17ca0d5c4fd0666) (w 0x63459341ad97a2 0x24644678a608377 0x1e54506875b03f2 0xfac0f68ac11386))))) (q (q (q (q (w 0xfbc47988e8837f 0x75e3378c368393 0x23b40efc4bd18ad 0x186a0f0c4b91222) (w 0x23ba0f3c8fd0bc2 0x29840f384bd18ae 0x1e543ad81f90972 0x270c5068b930eea)) (q (w 0x181447f41e987de 0x7e43ba8a610b46 0x80e5c987950eb6 0x171a0f4c1e91231) (w 0x24946298ad90402 0x160c48e8455050a 0x248c26e818f111a 0x8c48b89191202))) (q (q (w 0x127c34585f503d2 0x7a64e18a0d0f72 0x92e4748b9311e5 0x3a14492425d83d2) (w 0x20a42f78ad911f6 0x48c2ce891d0ea6 0x2084623888d0cca 0x240449184dd094e)) (q (w 0x17d412e8023122e 0x2d7c3ad89c3141a 0x24640f488e90f2a 0x27e422c869883d3) (w 0x1e543ad8d2111f2 0x79c2cf84bd00b6 0x21c3ba84b914c2 0x7843ca875b03f2)))) (q (q (q (w 0x28341f78b930eea 0x92c24f82851386 0x28341f7820283c3 0x2c220f3c1e11386) (w 0x242c5f684bd03b6 0x12e42d187131222 0x76e0c781892172 0x43c40e80531209)) (q (w 0x177c7fd90a103b6 0x79c474808b11e6 0x7843ca875b1036 0x23a20edc1e903da) (w 0xcf431581e19bc2 0x369410b891d0472 0x245c24f8021050a 0x74a0f3c1ed0046))) (q (q (w 0x63c47781252072 0x8c48b89c3141a 0x3b34112420387de 0x270c50685a31666) (w 0x20840918023122e 0x79c492820311d2 0x24040c787950eb6 0x6fc0ed8023122e)) (q (w 0x24540dfc91903d2 0x245c5e68fd483b7 0xab450680771422 0x24040f3c18f1386) (w 0x245a101c1db03d3 0x40bc256405f80be 0x1cbc3738a908497 0x1e8a12ecc4b186a)))))) (q (q (q (q (q (w 0x231213fc3251f9a 0x2f0a140cc351b42 0x37c13f429d913a 0x37bc1568b510686) (w 0x23a42e5891d1b6e 0x63c101836107de 0xba485d42a99202 0x30242138bab096a)) (q (w 0x2c1978c60857f 0x3a5c3258b8b0472 0x19ec6e840d981b2 0x1772161cbc3096a) (w 0x248c16184070aae 0xafc48b80d911de 0x24040c782a907ea 0x36610181ed03b6))) (q (q (w 0x2423a876b102d 0x101420f8c488553 0xaa4005833316f6 0x360465a825f1812) (w 0x12fc5ce42bf968e 0xffc201845300ee 0x109c5e08981096a 0x240410181db057e)) (q (w 0x45e08b88aa8587 0xb0c48b8b591249 0x2cc2161c0d91202 0x2a401d84d31916) (w 0x39a4234845300ee 0x30245e08981096a 0x30245d58901084e 0x248a01dc1db0406)))) (q (q (q (w 0x36447789250346 0xec48082c3122e 0xee16181ed07ea 0x12d411d807714dd) (w 0x167443e40a98c22 0x153c11d816681b3 0x59e6048e291a1a 0x379201dc03b1231)) (q (w 0xf8c1e383910182 0x26f40498def025a 0x25542ab891d0fee 0x82479390e30042) (w 0x13741f788e91f0a 0x248c4808023122e 0x1be445d90ca8347 0x21ec18b875d0dfa))) (q (q (w 0x341c402880b10de 0x310c2d18557039a 0x1b04011891709ba 0x240449181a3124a) (w 0x7b473189191726 0x6fc48a904b06c2 0x36942a041a38076 0x12ca0e6cf270042)) (q (w 0x26ac03b81db9006 0x1e543cd875d1012 0xafc492891d032a 0x68c5c98901039a) (w 0xd8482583ef11d2 0x7b473189190bea 0x68e0df803b122a 0x7367368d4703a5))))) (q (q (q (q (w 0x2404491818f0aae 0x24540d188ef024a 0xec01189171232 0x3e943a6403b837e) (w 0x16c2b1861a8347 0x28440ba891680b7 0xfbc474807700fe 0x63c24f85f5055a)) (q (w 0x6fe604891682eb 0x23ba101c54f0aae 0x24545a881c900b6 0x16e4808b931232) (w 0x2d4403b81251121 0x16a15fc8ef055a 0x92a02dc91903d2 0x8c48b89230aae))) (q (q (w 0x2d7c4048fd508a6 0x8c48b8b930f2a 0x247c32a891900b6 0x302202dc9230076) (w 0xec73041e98dba 0x1d1459c8a0a8497 0x2d44042807f023a 0x22d40f48917055a)) (q (w 0xec48f89011232 0x240412582bf0496 0x337414141e99232 0xa0e12f860918fe) (w 0x253215fc0690719 0x2c679812d01fe 0x97c14182530552 0x8241f78229057e)))) (q (q (q (w 0x398c8718ac10046 0xafe7368d4684a7 0xb0e47781250399 0x16c0f6855704a6) (w 0x245c491803b1726 0xee12581e90046 0xd0c29b84df04fd 0x26ac6db8def03e6)) (q (w 0x245c2fa8361116a 0x6543ae879b0046 0x155c161879516be 0x8c48b891d1232) (w 0x2404491824b0076 0xee02d81e91726 0x2c3202dc7510f25 0x161c3ba80871b92))) (q (q (w 0x29f467c41e98b0a 0x26bc1bd8e030c12 0x303a125c053003a 0x134c210425393e2) (w 0x157c3608c028587 0x16742de8ae9124a 0x5dc43d8599097a 0x2aac47980c716da)) (q (w 0x2454491864103da 0xb1e3378dd8818f 0x108c2a284d30a65 0x1044618ca50ade) (w 0xc7416389250d82 0x2cd2163c90111de 0x349400542e98cde 0x230c1448c651f3a)))))))) (q (q (q (q (q (w 0x249436080410f76 0x37742c984eb05d2 0xc74491803b058e 0x402163c90111de) (w 0xba648b8557024a 0x22d447780db058e 0xec0f680c711d2 0x23ea063c68b1246)) (q (w 0x17bc20d86c309ae 0x372441487dd0fae 0x1fa425e8abf002e 0x23cc2ef84b90f2a) (w 0x31c42a442c7922a 0xba44b28c8d0d22 0xb1c45a88ef01b6 0x31c229846b08ee))) (q (q (w 0x190401d85f503da 0x1022063c9231202 0x5040c581870b56 0x245447984b915d2) (w 0x22d44638586858f 0x249448b8557058e 0x15f406385fb0a4a 0x245449189010076)) (q (w 0x392c7c540c79cc2 0x34dc48b816b0aae 0xec06380571246 0x5dc4bf85dc85d3) (w 0x245c2ab81251032 0x248c17488ef1a6e 0x31e01d80c708e2 0x3bd431f82331df1)))) (q (q (q (w 0x11ac12c861118fe 0x33c41258d190016 0x250c66b423387de 0x1022125caf909e2) (w 0x134c18085370aa6 0x5dc0c581870b2e 0x1e545af875b0b1e 0xb2601782c885d3)) (q (w 0x25b40518bcf015a 0xc0e2388d35194a 0x8cc12c8b3d0505 0xc1665280a28467) (w 0x300c08784d70a6d 0x1e541c8887b16be 0x130c631823916da 0x300a187c6c10aae))) (q (q (w 0xc963608b6d10f6 0x23bc092831d00c6 0x249448f810d061e 0x16f42618435006e) (w 0x438c104859d194a 0x8c48b81ed1cc6 0x16bc192430f922a 0x8e2192c3f707f6)) (q (w 0x2e2401b8391021a 0x184c19282e9021e 0x249443786c10df2 0x318c1f7895516da) (w 0x398c8718209116a 0xc3c48a89170aae 0x240449181ed1582 0x31c011803b0c82))))) (q (q (q (w 0x40dc11c432b8d16 0x58a197cc21042e 0xc9420884e105d2 0x4942ab88230a66) (w 0xcbc49286c1063a 0x17d4345832b11de 0x24547318023122e 0x248c0f68ac1061e)) (q (w 0xec32080c71202 0x82401d83031cc2 0x398c8718ac10046 0x181a174c1ed018e) (w 0x1e547608b5f1c76 0x134c2c5864d17f6 0x16dc2de85bb1632 0x248c01189170aae))) (q (q (w 0x40b406582388607 0x335a187cc632002 0x2d7c18788ef0ece 0x155c10488490f2a) (w 0x2944918023122e 0x30c4632800b005e 0xec1748ac10606 0x7b406390e31cc6)) (w 0x61f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,66499000275189672045895722),(13,71032878373021100350234738),(14,1058472920454586482),(16,1139543211708235809),(17,1761313),(18,23878203610465966420541455),(19,8523287566047618203704),(20,127008157278374),(22,118208171581585),(24,8080619747078285787169),(25,6752269527285920596103),(26,9335174026811630264434),(28,968387732626915470),(29,1117019715812147231),(30,2454453844411180794473893188698150),(31,1139547609688113266),(32,562982392370028573),(37,58830448975883),(39,37783396483986937757491233),(40,9335174018564957085810),(41,1058472920454709362),(42,465521978768795551508016021619),(43,14698537099),(44,65289926773522866186215450),(45,164378196393990),(46,63140865398117378243453527212329074712),(47,127007485272150),(48,1751943688910684175),(49,4612203980218995982358),(51,139104395567159),(52,113813211979915),(53,13060808273374600577066),(54,1540279456911400982),(55,616566985867926131068355354738),(57,1139524518936789082),(58,1121528813870022824),(61,8043708259925788590112),(62,995415378846400626),(70,9961750731850824892422),(71,11437229051168694591495),(72,8080070268882895724566),(74,1396214294466838550),(75,15089792469102649106447),(77,409845160357314579),(80,11437499269896189689875),(81,1058466873409659014),(82,129207314276466),(83,453138044387519280696312119432),(84,91282422709020538201137199),(85,91277847249875045982674961),(86,14161666199),(87,792727004046802990),(88,517972787932028935),(89,126456119214201),(97,1360118426701742121),(98,9335174024612539990130),(99,9150643533478445187103),(100,15089792453708613804038),(101,53199119357155448965939336),(102,8043618148896148742175),(106,968390482010407111),(107,7261870192064704909931283600498710),(108,995364245246730300),(109,9150643506538532241523),(116,1121528813870317682),(117,1035941169899167766),(118,1139547611097399503),(120,4427475311459307937816),(121,986406528377864306),(122,3991988576910657747944928656685325766904332294),(123,626464158805286995980201558130),(125,950359589014364275),(126,157786093322272),(128,396364598112149526),(129,136903896244338),(130,5111707018196643132216373019934742),(132,309519769796358256334014242838),(133,136903090692231),(134,8892109854235006476424),(136,86871619887183),(139,83568722436119),(148,115458788237401),(149,1121513419297931378),(151,539798076422185381663951020057),(153,10470162465),(157,75264672234066509316030578),(158,34760380859587575962779680),(159,8523382168583600005267),(160,309519467528014383525246058528),(161,5866771763054372855950),(162,968389382498607239),(163,1121523312553500784),(164,55616380669045303061651592),(167,113809185431598),(169,806203161198420015),(170,8670947113974021800089),(171,886401642377635721902182293551),(172,9297843610326659235864),(173,30829305680793252013359110),(174,19109802600157536914409200847297855494),(175,1288047087694594070),(176,1288047087694561294),(177,164715775311175016414308963896036180508678),(178,15533140412437671641110),(179,571993285550147018618080526391),(181,963884131992879242),(182,93695994163116321102151711),(184,103367400792108542871592982),(186,571990866813037039029768683551),(191,76473745564587181741637746),(194,35364179619045444489150503),(202,432),(203,37481165033591828967514144),(204,132505043869742),(205,1540279456911474758),(209,16624648679265192862998538),(210,37783396483986388001677345),(212,113812742463633),(213,8080498149338524049522),(214,4206335084793312657414),(215,34759827421229969580310534),(216,8080642278270897930354),(219,1612416773058781282),(220,1053968764427460658),(221,225331384349017657608155389958),(222,1121530463405916274),(223,127008090218582),(224,1121498023584923801),(228,824202164665835546),(229,616566985314505793359047762065),(230,69823103431138356452605974),(231,968390482211733654),(233,17044175241230),(234,8486470661086244921458),(235,9335137998015349358749),(236,61484056442545548688442607980019204146),(237,12766079222203590336538),(238,11437229051170372370439),(239,299608995484386126795819442199),(240,127558852354094),(243,69823103552755339480006687),(244,3210089285633765007382),(251,193520221224992),(252,1288047087694594062),(253,1288046537603203086),(254,1558296054712582170),(255,100065759387671),(256,1414190210337841178),(257,127007485534297),(258,972895730905170071),(261,1139547611097399374),(262,837769593967050778),(263,50031738740765),(264,508956791510655001),(265,129206508961882),(266,26599578134303431016497166),(267,1139543211641249949),(268,14905446625006609326090),(274,50583642456090),(275,990912328974418034),(276,113811735502881),(277,517972787999858726),(278,111234457600773039487164461),(280,222104838832168),(281,22655951787956629713302816503287229951621089779826),(288,13208413748962376736809),(293,986405428866236530),(295,104579721240502737086144538),(297,1139539913039536328),(299,127008022847623),(301,517963990765641781),(302,5132063720829662161795750644858995),(303,127008157302898),(304,132505044115601),(305,284757040001736913736574427158),(313,113652235457531251960594505),(318,132503030603822),(319,282266651374322593258251894799),(320,626470506182425377938855084189),(321,5030631862747464349683287845970034),(322,1139543212648251598),(334,1053963823470993606),(336,13872496541113814548536),(337,136353536188530),(340,581897712817436535779753025650),(342,409860003831472142),(343,563012631691485213),(348,2515303550009019421672902249234470),(350,1139543212647989422),(351,8523328055558881402895),(352,9187564045424532250829),(353,581898014938210922210647080991),(354,57181517660198),(355,34230156474939573221102859621270552607),(356,64383085141138172070207623),(359,8892389092256384262289),(368,13872514559911175979096),(369,1085496716705767610),(371,2515296122368783587787465577086982),(372,9150643533478445867039),(373,11946336370),(374,7852671027),(375,127008023109814),(380,131951059410991),(382,4132304886632550826000),(383,797233352923136033),(384,47834259308566),(385,614089292400842153792501596193),(386,8670956116774759932038),(391,9150670557278253826079),(396,563016481592795165),(401,17531416866987303042629638),(404,57491565274013368737156950738342133766),(406,102816485367922),(408,8485984209099603533871),(409,100617327632498),(410,102816350888050),(418,995413179554685074),(424,1433654),(425,139102986346675),(427,7969808679346279465096),(429,1085494515870302353),(437,16926990841650492131721238),(441,1139547608681250930),(442,1121528813870317742),(446,8892371093253520957623),(451,10551749296938616569873),(454,8670902072478780473482),(456,55315034689386229911437448),(457,9335174029561080242357),(472,69521204589650608743833750),(473,4464630028179209642009),(476,9335156003616356540603),(477,1139547610694467698),(510,220457719136328),(517,1531950),(524,846849518089030855946956030024),(535,1040449175492542598),(544,968391028141801606),(549,139104932741234),(551,136355549880457),(552,63473070155292609173970966),(558,13355924648407215857675),(560,32039633624114613744893967),(561,343),(569,986406528109142130),(572,420),(577,583944648542469077495657104962697379856390),(578,1630361895557636173),(582,1139547611097047154),(588,1558296054712647706),(595,856757880895007686586643243027),(600,113812741644303),(605,224307956056143),(608,9298276024068795850866),(611,13651540942794041221170),(615,1135039063264829610),(621,104579720988273670095331359),(625,75264635318065312367788238),(627,34457559077345613054541842),(632,120410819158130),(634,117112149532786),(635,120410953375858),(638,120410684416114),(639,9187564043225508987080),(641,963886882650996851),(650,1558295504352665629),(658,8892389116448727556210),(659,972895731106177048),(662,37783101309035419481268255),(663,716158662482206859),(664,4685768988882194592082466660466802),(665,63779392602162),(666,1558296054712647754),(667,1540279456911474710),(668,1540279456911376406),(669,1540278906820018198),(670,1035947225468428422),(688,26901403531150036876476422),(690,972895730905047175),(699,1040449725315596465),(705,1558295504352788506),(706,17594266599438),(707,3247018813573319352342),(708,16926990841650492131688462),(711,10551893420373029634070),(723,563013732679770189),(724,5755866086190589894703),(730,626472924366164547869290889416),(735,101716906573991),(742,68727262109756),(743,1540278906819895321),(744,128650578813027),(745,1288061931101593622),(746,6936839127603273488371326264623110),(748,8043748803866770071667),(749,34760565381070958293868591),(751,355810211233259542),(754,42041298039091981039655947453574930446),(757,563016481593032760),(763,1085497266461556937),(764,111829918476949987696984103),(765,9335137998015349612658),(769,8892118860334011392033),(773,8892375605649039999158),(785,1058466323318284403),(792,1121514519010951282),(794,9187564034427402395801),(795,1053963273782313099),(796,76473745533045489326555250),(797,8855486620552029077654),(798,6368825186185023938097789209231366),(804,58830449360938),(805,129206509232267),(808,1058458625931321514),(810,1687665),(820,767611684168065468537604784168),(821,76171514199764863515476083),(828,8670893063630258290843),(831,1121528812594896945),(832,9335151492319476555933),(834,30790016974870),(842,1657386792527921200),(849,76473708761182572748939379),(851,34156139364758386114945066),(857,134704335839346),(858,16376283250),(859,16376021106),(860,134154512908402),(862,14094319730),(874,139104933027954),(875,136905641074802),(877,139104664330354),(883,1139543210299138205),(884,4243160996958571937803),(892,1693419988130267224),(893,1693419988130267192),(894,1693419988130136120),(895,1693419987324829752),(896,10552321279929815875606),(898,9187446934790850691186),(899,136905372663977),(903,1121523865061097589),(908,37783175023969513712836634),(909,1711436585663037532),(910,1711436585663037500),(911,1711436585662906428),(912,1711436585126035516),(914,1040449725315596462),(915,14020088509751536082989),(916,522480784801194034),(922,113652309244507547402813528),(923,75264155662188648540119154),(924,563016481593196636),(925,563013732679901276),(926,68725382578205),(927,1121511769628016754),(928,136354878382214),(929,927837191353401366),(930,213856219643910),(931,1414163272303001611),(933,218254266155014),(934,213308745809960),(935,34456525915544702910005266),(936,222652312666118),(937,224851335921670),(938,224853617901608),(941,3514655),(942,3547451),(943,544983387359035417),(946,51509958133631061579194132508788801546),(948,921139219441970303187357696050),(950,62565896143685233074757654),(951,10589363421503380185110),(952,1139531115805499549),(954,17594266632214),(958,3318049),(959,216057524879400),(960,218256548134952),(961,220455571390504),(962,216059672625224),(963,3187043),(964,10201727009),(966,162179173138438),(967,3350823),(968,164380478373928),(970,428),(973,3547439),(975,168778524885032),(976,7626493056676983223126425174900808),(980,3449143),(983,3547447),(984,129206509101195),(987,66528238829624),(988,3416379),(992,1693419988129865753),(996,10551929453568162258970),(997,3187015),(998,3099395317538511470598),(999,896306371617738378730550288463),(1000,218258695880776),(1002,222656742391880),(1003,224306009833544),(1004,3285347),(1005,179771359182854),(1007,138550948626493),(1008,616528899539132577154924429334),(1009,409868250168680467),(1011,3481935),(1012,3514703),(1013,12618117938602933084182),(1014,3187027),(1016,3318099),(1018,3383639),(1022,1288114707726852110),(1027,11437526309087280939033),(1028,3514715),(1031,37480131907821365445066780),(1032,3318109),(1033,512550096525354522710328467478),(1035,129206173728936),(1036,66196141802109452939427862),(1037,3514721),(1038,68725584363552),(1039,12618117929805699014681),(1041,396364600662482975),(1045,136904768463029),(1046,563012083009683516),(1047,8458391237142673787398800298926106),(1056,846816880043695580120248672326),(1057,563013732679901244),(1058,9335174009766783688818),(1059,1058466322848145553),(1061,37783396492986988374745143),(1063,37480832969660159670714408),(1064,76171477306278366437564558),(1066,129206508986507),(1067,12765628834200420605963),(1068,1040451924674601102),(1069,7505387883296789250697935456788507),(1072,104576326593708772664172570),(1074,463918595676839958),(1076,9335174029561348718773),(1078,11585118278274758623261),(1080,3449209),(1081,3449191),(1083,391843406298734606),(1084,995414829023428760),(1086,563016481593065532),(1087,13208949747138566045766),(1088,424),(1089,127007485706375),(1092,32438948806682),(1093,4243215057748501389391),(1097,6145825153060858341837383464468486),(1100,7637668203529170501777),(1103,940939013525403965817992208413),(1104,986406530055766216),(1105,963870386419859479),(1106,76473745627638676774838414),(1111,213311497658440),(1114,1499182),(1117,114859537981668596111482906),(1123,100061396852759),(1125,1053929184693141537),(1127,14631010397),(1128,138553096110173),(1133,1135039063265091789),(1137,517972787932479526),(1141,5111707026056321477463310483988541),(1144,7600878300365559554063),(1145,355810211233259546),(1146,9298140897929844932640),(1149,63779392733266),(1159,9187564043223361241256),(1178,8043744286519219970071),(1179,136353804386393),(1180,8634067138824910782578),(1182,544999334170386520),(1183,1117012560395837527),(1184,111834272426527470155358258),(1185,10403078258),(1186,8671010164365583343730),(1189,93696215596118192817561625),(1193,32989308665882),(1194,76473708761182570533994611),(1195,1135043460169924701),(1196,4612203994514123972650),(1198,10551947470165694996502),(1199,113810124972103),(1200,113813010899089),(1201,224306345467980),(1202,119311441690777),(1204,13872496542763753201751),(1206,1058466873409683663),(1207,13893189647),(1208,28455182449),(1209,626472924366146531821647741042),(1211,3481959),(1212,563012083009732650),(1213,66527433523256),(1214,481918149437308975),(1216,127008023109834),(1217,1117024664487002310),(1218,9335174025161289031864),(1220,13892804747),(1221,129206509478030),(1222,3547423),(1223,118211392708743),(1224,11142297321521979711530),(1225,1032495794575179479632694444058),(1226,37782879731931553494065183),(1227,972895731106128019),(1228,13892698183),(1229,113812742332561),(1230,13892116495),(1231,1179761),(1232,968386083359498375),(1233,10551947470165694996494),(1234,11142315338119512449038),(1235,842271545871089778),(1236,8043712770668483002454),(1238,14020088512500382261301),(1239,120410953105522),(1240,463919145969901590),(1241,8486430115495793778730),(1242,139104396075240),(1243,391858252256043039),(1245,1139547609016713330),(1246,7637663695530825400353),(1247,851248505401106459),(1248,121510599188622),(1249,416),(1252,517972787932512298),(1255,517946396431958042),(1257,128658296430691),(1258,1139531116141191322),(1259,3481903),(1260,1914056233065988110),(1261,120407194820742),(1262,1697887849535553558),(1263,126035128894303908177338399),(1264,2810167),(1265,3449175),(1266,932323194030407702),(1267,128655343083563),(1269,1292563332980850710),(1270,463901001410535438),(1271,139104932479090),(1272,139103053766856),(1273,1117010367546597430),(1274,3416445),(1275,4427475311459307946008),(1276,213310893555784),(1277,120960977133715),(1278,118211392626734),(1279,26391433527334),(1281,626472924366146531271154008233),(1282,28723617905),(1283,15089648338520537948170),(1284,9335174015815440072885),(1286,3416411),(1287,48384350765078),(1288,127008023109774),(1289,118211393167502),(1290,139104395829424),(1291,1139547610493419634),(1292,284752808613717738307371589657),(1293,9335174030111171772494),(1294,1139543212647899307),(1295,2941271),(1296,13356357008817132494890),(1298,31133049944347491539558414),(1299,50033617788953),(1300,1040445324047564938),(1301,13208413754460270542886),(1302,8633787858466026315806),(1303,94909310897861870236352559),(1305,1058459725644292269),(1306,9298244509318241706126),(1307,69823546729544850863652978),(1308,118211795427475),(1309,16174620839),(1310,6107537434),(1311,132505715417264),(1312,932353976664580118),(1313,3357573164031870754841),(1314,1085464275340427320),(1315,94905289007684416478355482),(1316,3449203),(1318,132502963200105),(1319,76473745564589931191795826),(1321,97318524297328),(1322,136351858475181),(1326,1053968764359983142),(1329,17833685210871661313736710),(1330,1918659564040838266886),(1331,32340684347767820887670790),(1332,13208332681418425950255),(1333,9298275992726473170974),(1334,3416435),(1335,11142315338119445266446),(1336,13651153631026661179442),(1337,4464580488031405129753),(1339,32989308600346),(1340,34760565182894980355907613),(1341,37782916774041237999403034),(1342,15771852939),(1343,8671010166567827783815),(1344,129207314800782),(1346,139104396075178),(1347,569517102945257196904988704902),(1349,5866771764703640297614),(1350,1139531116342493384),(1351,307043890308155370335036063782),(1354,9334899244551123501081),(1355,139104396075177),(1356,3481963),(1358,109411771653779054783848495),(1359,3416427),(1361,127007486189710),(1362,626472919716927443170583044121),(1363,1121528813870039214),(1365,113260301246479),(1366,132506990731465),(1367,16175136817),(1368,1396198901371297830),(1370,1058466323049865370),(1371,27506309415046388587438106),(1372,990912328102043782),(1374,13288718414),(1375,12322780866295170981919),(1376,10604478497),(1377,972895730905194646),(1380,1117025214578606280),(1381,8892371093253319426201),(1382,9187577558973267247304),(1383,1121514518004048022),(1384,113813010899103),(1385,118211594494102),(1387,26297162157928485549760526),(1389,7933045821426375999626),(1391,103367400738063144695619599),(1392,8080367507011749019670),(1393,15827720796441594249231),(1396,6174736416),(1397,6936863890030947339794800969859078),(1398,1121523315238363340),(1399,31736221446968253834412038),(1400,111611974221965),(1401,986407080079573106),(1402,1139539913039519898),(1403,14832803954),(1404,120410818691186),(1405,129207314800838),(1409,9335169526511208865992),(1410,12618554848791562485782),(1412,481935743771099215),(1413,68725584314442),(1415,8634067138824709456076),(1416,517946946456313882),(1417,9335174018562608398450),(1419,463918595677175822),(1420,1135043459768008818),(1422,16912711773),(1423,13356005721448725102666),(1425,8117409652433872838689),(1426,136905372786864),(1427,27506272503542194532073478),(1429,37481165033591828967522336),(1430,1121523864994152632),(1432,1040449725517127830),(1433,1558314196654440474),(1434,9335169523761758765171),(1437,32039412254177976394006534),(1438,139103993290957),(1439,139103993192653),(1440,26296202859679909463449626),(1441,1085497818096238760),(1442,9187564043225643262066),(1443,132506654793897),(1444,224306009858124),(1446,139102651064434),(1447,36573880323514957748928556),(1448,409860003831472150),(1450,18136064199188913963900942),(1451,34456525915544701768908806),(1452,4612095893826194112543),(1453,136351656902713),(1454,136903493566578),(1455,3514711),(1456,12766200861180406939674),(1457,10551893420373096783894),(1458,1058459725509836934),(1459,409845160357371918),(1460,31435871780642546117820438),(1462,413),(1463,1035948325181448397),(1464,18943669410329915171187442776304508942),(1465,8486475169637500305608),(1466,1035945575932575944),(1467,886441239347285044121161228386),(1468,9187564043223428407410),(1469,14295646322),(1471,136904701575337),(1472,75263676015313683523895410),(1473,136904701305001),(1474,136901480063090),(1475,36272091640024608841203764),(1476,1044962121505947848),(1477,127007485976711),(1478,127007485927559),(1479,1121530463808970968),(1480,931039717331005828323848421448),(1481,119859249930267),(1482,94904624852840169098043423),(1483,1058472370632253645),(1484,12765561280205473407007),(1485,1062978718904475848),(1487,66196068168295132548989075),(1488,136903627808882),(1489,891425031574052344718489616454),(1490,76171514199764863985320051),(1491,1540278906014588953),(1492,1121530461929537689),(1493,8892389116448593272946),(1494,1058466323049701515),(1496,11437373169657520209951),(1497,73752592536779443454320793),(1498,7707625170669437038695704552898632),(1499,1062978719307120844),(1501,9150666051478529630323),(1502,136905372827879),(1503,9335174018015335997554),(1505,1053962173465329862),(1506,9298244509316563935374),(1507,9335151511563212128460),(1509,123623216985036756824997898),(1513,76473745654661923538010226),(1514,9335038907277064642675),(1515,9335169526510470668403),(1516,3431504264859693957126),(1517,63774047033422727061168142),(1518,1139531665762771132),(1519,1139531116342124698),(1521,1139544860908814445),(1522,109412029908191688335450154),(1524,7261850416460390540085379914391594),(1525,1139547609620979900),(1526,1585333595462623264),(1527,1139547610761625714),(1528,1139531116678127770),(1529,9335174030109829619916),(1530,14564368498),(1531,113812943544455),(1532,1135039063265091786),(1533,1135039063264952522),(1534,12618090910408166268998),(1535,198467486580808),(1536,200666509836360),(1537,940872213068901052624216424520),(1538,3911169165215450349574),(1539,1139531116543623282),(1540,127008090284239),(1541,1085494517279613073),(1542,986399382491603083),(1543,129207382008015),(1544,968391028141899890),(1545,30830486416546749686562822),(1546,76473745650166570851860680),(1547,9335174027361318961352),(1548,856711332602670283501880361034),(1549,1302574),(1550,118207567044691),(1551,76171514199764863649734771),(1552,1139543212648267957),(1553,9335169526510537777267),(1554,9187460451637516640371),(1556,9335038905074752634913),(1558,76171182131343341909565555),(1559,132506990731433),(1560,990912325082046578),(1562,139103053611165),(1564,139104395944109),(1565,8671005662968200749177),(1566,120410953130098),(1567,616566986015761324875837718642),(1568,136901748498546),(1569,2214846489),(1570,9335038901779036323954),(1571,12765561280206010277919),(1573,132506655056073),(1574,1292601818639695904),(1576,136904701567177),(1578,972895730300870809),(1580,9335174030110903165042),(1582,972895730301067417),(1584,139100369076338),(1585,8892371075658583056529),(1586,1058466873409249419),(1588,222108463186019),(1589,132506923524301),(1592,986406530055225478),(1593,76473450461718548955234418),(1594,198465338834984),(1595,134155117191282),(1597,75263602214811197378969750),(1599,15503794342),(1600,2914833287466285522969),(1602,9335137998014275797193),(1604,139100771754098),(1606,118207768879242),(1609,76171477058551796273922162),(1611,132498466873393),(1612,1135039612953878729),(1614,120960977158219),(1615,986407080079450226),(1616,76171182131342791616856236),(1617,132506923409588),(1618,121510733349021),(1620,1139547611097555175),(1621,1044962119358202024),(1622,1139544862318362829),(1623,1035891143395065898),(1624,1058466323184050376),(1625,12618090908207934595091),(1626,132506923425997),(1627,1121528814004502732),(1628,136903762043084),(1629,136904701501641),(1630,8523382164185217736858),(1631,1044962121707339982),(1632,136903761952921),(1633,1139547610493157490),(1634,9298280541962477576307),(1635,8043600154838469697559),(1637,990912328638898323),(1638,1121511768487010418),(1639,1139547610493149365),(1640,1139544860908806325),(1641,1139547609687875765),(1642,28110587807869520008265734),(1643,945858188544196722),(1644,1612416766616059942),(1645,108208048433055081739894822),(1648,1139539913106366621),(1649,18136064257743956060880902),(1651,65288746528717261354746001),(1652,118210050547826),(1653,1139547609352282265),(1656,120408805367922),(1659,130306826453197),(1661,4126059831970073725397927969633190445918314540),(1662,986406526230118514),(1663,8117414156033902870561),(1664,76473745654662473360932978),(1665,4612104892778641981480),(1666,129206509478086),(1668,1139547609687883890),(1669,9335174000970690699378),(1672,1058466323519627468),(1673,1040451924875927757),(1676,1058456975590146186),(1678,9335174029561080512725),(1679,76473745650164371560169672),(1680,10551947481160811274251),(1683,131957167710350),(1685,986399382491603098),(1686,13651153627726985224245),(1687,981902378457514098),(1688,1058466322848366766),(1689,15772278923),(1690,127007486197961),(1691,1058472920723677391),(1693,25995004526041467670028294),(1695,10551929453568162258958),(1696,990912327095312498),(1697,14020088505352482938909),(1698,36272091640008665385730100),(1699,13893156879),(1702,1139547609687761010),(1703,136905372786861),(1704,463901001343385614),(1705,7969961829223615610994),(1706,1058459721684623494),(1707,26297162157928486757777430),(1708,9335174026808475754610),(1709,1135039612953886923),(1710,1121528813870309583),(1711,9298280541963685626060),(1713,517964540790104090),(1714,9335174017465378832498),(1716,136354006221005),(1717,86441553801713007995387935),(1718,1117020815256895700),(1719,5132063720829772909830683879964879),(1720,1135041810433212531),(1721,113812742193227),(1723,139104396075184),(1724,1135026966689980494),(1725,129207314800733),(1726,1040445326933483655),(1728,127007486042247),(1729,9298280537012527595635),(1733,1121523315305160857),(1734,132506654941353),(1735,16175128745),(1736,100067437764751),(1737,1121530463137489065),(1738,113812943519879),(1739,12618090910408166268950),(1742,1058466322848276625),(1744,9335137988668561154249),(1746,1139531664151781490),(1747,1139547609419415733),(1748,9335174016363585175666),(1749,1121515066619011186),(1750,8670960626972531286130),(1751,1085495068377948360),(1752,12618036865563303231567),(1753,136904969724018),(1754,9335151511563211866289),(1755,481917599077490714),(1757,1139547609419292786),(1758,116009685147786),(1759,15054128499941211496480),(1761,131955221250102),(1763,1121525513388884082),(1764,1842004685268148230),(1765,1824007878944710662),(1766,1639378441600868396),(1767,1058459725644292241),(1769,3800385095994014294027),(1770,8670956121173276180594),(1771,981904030141407378),(1774,120960977551507),(1775,1139544860908757149),(1777,117651435413527),(1778,4462669911486872350414054800588938),(1780,1139527816330846322),(1781,128107668996300),(1782,76171514199764863985188979),(1783,481918149437284378),(1784,66526627758105),(1785,94905289007702009469853725),(1786,1121514518809354390),(1787,1040448076048335047),(1788,76473081472792229632860314),(1789,10200817695),(1790,1121528814138663081),(1792,1139531116342476954),(1793,98416425255046),(1794,9187577545776174645362),(1798,8634058125027981770890),(1802,517973337956999210),(1803,114852565067381536404766771),(1805,1040440377788973190),(1806,130306021105806),(1808,8634112154473709068347),(1809,127007485845639),(1810,108207494967663784778072111),(1814,1040449725651321031),(1815,8523364149785366216838),(1816,1666447868322136114),(1817,31131758528153741401669642),(1820,111829918476942290041921591),(1822,4243233054552609906714),(1823,11437499272096421175334),(1825,128107534688406),(1826,15503319175),(1827,1139531115805270173),(1828,7748434218219788238904),(1830,136905372786854),(1831,11585118260682304167978),(1832,1040450824827379878),(1833,1049465171377447046),(1835,136905372827849),(1836,15772262570),(1837,1966159),(1838,12617969311018801094687),(1839,7563957791726800871560),(1840,1966286),(1841,10604380193),(1842,131955221053470),(1845,132506923262125),(1846,8523328116583991533599),(1848,119853948723275),(1849,1687569),(1851,1179727),(1853,1966224),(1854,15503507527),(1855,995415378779332754),(1856,139103993028781),(1857,139103992930477),(1859,4237642543515028428393852329292736487647207468),(1860,103371717906723774963310614),(1861,8634112154473641828406),(1863,15503507561),(1864,6494015110253986848910),(1866,130304208887976),(1869,13577348635934797389872),(1870,9187564034978299166872),(1871,1135039063264952395),(1872,1139547610761617589),(1873,136905372410025),(1874,1139544862318485692),(1875,1139547610761887925),(1876,12765628834750780792858),(1877,990912328639144093),(1880,13355929156955920621615),(1889,139104060145757),(1890,1121524415823773900),(1895,86867525984283),(1896,34457559077345613054541847),(1897,8634058125027780444298),(1899,11437373171306787553299),(1900,199018786078797),(1901,1612345298024603689),(1906,119311374590104),(1909,108202698242195238399959087),(1911,11142887295272188502030),(1912,126458200178759),(1914,1117024664486740134),(1915,2103172047373022330904),(1916,1062978717159375020),(1918,8634112156672665083962),(1920,1135039063264690346),(1923,129207314800775),(1925,74961333870937287085711431),(1926,128103306305670),(1927,91277847448039477437923375),(1930,9150404784419448447030),(1931,13872496542763753201720),(1936,1139547609755197624),(1939,132506654679185),(1940,11437499272096421175318),(1941,1121528812594897041),(1951,7896044219949998620695),(1952,138546586230899),(1958,100949106358957323512569887),(1959,11437373169657520111647),(1962,1819518574713471015),(1965,5111707026057354508643886771110033),(1966,9187564045425672904857),(1971,1067448230181216398),(1974,222659493994568),(1975,1135039063264673837),(1976,224308761436232),(1979,15089702393262884872232),(1980,1842038771873669164),(1983,129207314800655),(1986,127007485730951),(1987,284752505349182113926925770781),(1990,1040449175492542607),(1992,1751932692720738310),(1993,1121530463808970936),(1994,136904701239465),(1996,1139539912234213546),(1997,1085496716705767594),(1998,1085496717511073962),(2002,1751930493697449994),(2007,1612416773058781222),(2008,891425031574052344718489354278),(2009,13208954221050171277350),(2010,132505983983792),(2011,11437526291494759424041),(2012,6288294709540321106910483858055195),(2013,17833574498879822037737478),(2014,15827824379233628250182),(2015,299598718729367594470465421318),(2016,117581244339748101895807014),(2019,8195009592078595304595239553302568),(2021,1139544860841803964),(2022,1823983689688825871),(2023,11142099159290017587238),(2024,950361788171845811),(2026,12765664862997775466522),(2027,132506990272657),(2031,113813010768017),(2042,1121523314298642585),(2044,1010267275345448851108805279782),(2050,138553095553056),(2054,9150638968851158327395),(2055,108202661326189092844003375),(2056,136905372278929),(2057,1121528813869981841),(2060,132503030800430),(2062,9187577548526832779416),(2065,1139547609419391129),(2080,1121528813870317752),(2084,8596943934656338837640),(2085,10469253151),(2108,1121530463137374361),(2109,65289853400915678606860438),(2110,75263491412736369298186390),(2111,111829881506892948957519927),(2116,1824007880823758854),(2117,1139547611097522381),(2118,1139539912569774280),(2124,98967926169768),(2126,108203104088588605979025455),(2130,1139514621117661341),(2143,851282596570955932),(2145,129206173786251),(2147,14905478146905801613352),(2158,963872585039945786),(2161,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x335c26984631cb9 0x2c187823311de 0xec1818c651862 0x7b48718ac10412) (w 0x31c01189170aae 0x7a2063c2e91246 0x1b9c11c41e9824a 0x9363c6824c8467)) (q (w 0x36fa00ac267002a 0xc0e5e582e992c6 0x312c5eb88a1161d 0x269400a8a6e861f) (w 0x2aac2ef818b030e 0x7b41b088b50392 0x6543cd89150bea 0x230c18c8924802b))) (q (q (w 0x245c6258ca513e2 0xc96480859d17da 0x245c26985571cb9 0xc3e5eb830f161e) (w 0x12f43eb855f1b7d 0x9ac334432b8972 0x1e3c7bc86fb1c7e 0x1b0439389950656)) (q (w 0xc94187432f863a 0x24943ca8b5f0076 0x1ea400a88ef065e 0x2054437887b08f2) (w 0x248c48e891516da 0x39842fa80c71202 0x7c06580a6861f 0x18442178f8d026e)))) (q (q (q (w 0x269453782f30476 0x240445a8b471556 0x29e0ca879b123a 0x38f44ca81770061) (w 0x134c270841102c6 0xc740928e5d1046 0x245c3ca8b5f03da 0x29c73040318046)) (q (w 0x398c2ab803111de 0x8c48b90e31582 0x247448a830f0412 0x17d40f689011246) (w 0x2a018c0c70076 0x29e6c08057027e 0x32e42c8507101d 0x10146fc86290c15))) (q (q (w 0x4de0d08bdf09e6 0x5dc2298be51b6d 0x134c1498e01151a 0x4fc6658b1c827f) (w 0x101c20f819b09a6 0x2a7c57483250152 0x155c3cd881516be 0x6545b687951386)) (q (w 0x3604053800b122e 0x24744808057116a 0x58e6898964827f 0x59e604816716b6) (w 0x245c2ab82bf1a7d 0xec0ca898d02ce 0x23bc49189010062 0x4de5eb8136861f))))) (q (q (q (q (w 0x1654203807717b5 0x11942dd84ad0966 0xc409f830e864b 0x4fe06389230076) (w 0x7bc187c3c71bdd 0x101c20f8539173e 0x1e543cd8b5f0152 0x245c10488b5032a)) (q (w 0x2654474432f8046 0x4dc18e892504c2 0x2c07f832f11de 0x2b0473185571f0a) (w 0x4fc011891721c6 0xec018805703da 0x31c48e89231202 0x1fc0c581f8826f))) (q (q (w 0x14e40cd8123035e 0x133426480a9080e 0x1e545af89230aae 0x3fc19740a9916a) (w 0x5ac05490e31582 0x1e6c5dd805703da 0x248c2ab8195131a 0x1842054c91d123e)) (q (w 0x23bc736816d0476 0x6542ab87af0152 0x248c09b8bbb122e 0x31c01d80311202) (w 0x24e478585e48063 0xdf447489f10116 0x89a054c4f707de 0x2ba43ba859d02ee)))) (q (q (q (w 0x13dc2a78b31021e 0x16b43e641379812 0x5e40bd8123097a 0x7242ef8ae90972) (w 0x5e649c8b18827f 0x43c2a780fd16c5 0x16dc2dd8ad3146e 0x2a40bc859d194a)) (q (w 0x27c458740fd89ee 0x5ee175872682f3 0x2a048c0910ee9 0x155c04841ab8356) (w 0x230a0e4c125035f 0x2a407e87df16aa 0x2404149803b0062 0x2aac48a80c7123a))) (q (q (w 0x2e42054c8b503da 0x3e4440788350a22 0xb1c574812310de 0x2db425c88f3097a) (w 0x245c2ab813f0b0e 0x15f42fa868b0152 0x248c48080310076 0x2a673088b5122a)) (q (w 0x62c0c384110499 0x207ec58f0a72 0x37bc6db82b70686 0xb7c13380fd03de) (w 0x1d6c5af879b05b6 0x245c2ab8795032a 0x245455580a90046 0x248c01885f503da)))))) (q (q (q (q (q (w 0x240445a829306c2 0x5aa000c0c7123a 0x15c05380a999e2 0x601d80310002) (w 0xc1c6058a1502f1 0x25c3ba40fd87ea 0x46c3a940978b0a 0x161a04bc0970242)) (q (w 0x3cc48b8557024a 0xdba09fc91511de 0x16dc58c41798756 0x1e545af8e5d09a6) (w 0x180c0bb870083df 0x3f40f78c310b2e 0x398c560875b122a 0x23bc72e84d3024a))) (q (q (w 0x245c2ab879516be 0x7b4000813f0046 0x248c01d80c70062 0x245a07ec9151cb6) (w 0x72609b813f8392 0x85400580771105 0x7be02b84d309fa 0x23bc49180310391)) (q (w 0x72601d80fd0002 0x8561308f851c35 0xec61481770399 0x2d7c72e84d3024a) (w 0x8c48b85570f2a 0x3f40e488ef1246 0x1c6a01dc1ed0002 0x10dc37987271a06)))) (q (q (q (w 0xec492865b009e 0xe241c28215123e 0x2d7c72e84d308a2 0x1e54736882310f6) (w 0x2474480803116da 0x7b473180fd018e 0x245c09289230aae 0x447781c90046)) (q (w 0xc604f88588003 0x2a1201dc2bf0b09 0x3832027c955143a 0x3f60028d951606) (w 0x5720e4c4d310b5 0x158c601411d823a 0x21ec2d1881d0abe 0x198c322415d96da))) (q (q (w 0x3ac445a4215851e 0x93415d884e849b 0x22ac5ad8df1090a 0x270c54f89231202) (w 0x246c23c88731db6 0x3bda126c3470002 0xea415987750346 0x3b6c3218e15009a)) (q (w 0x9861a3847910e6 0x98415d8ed9109d 0x24041a3824d029a 0x21cc76d89c3153e) (w 0x936000891b08f2 0x32bc0bb8c9d1725 0x1bd41f78e2084c3 0x2e4a15fc90115d2))))) (q (q (q (q (w 0x832163c1770b32 0x167416382eb87de 0x23a422982bf065f 0x2a7c4808eb10c86) (w 0xce648e89d31386 0x8ac6f782471b91 0x157c37b88e90fae 0x2ba415f8ed9087a)) (q (w 0x270c54f891b1202 0x802115c91d13a6 0x98648082b504c2 0x213c36283170371) (w 0x8ac2ce848504c2 0x247476d824d0672 0x248c480804f13a6 0x21cc34589251236))) (q (q (w 0x2a7c0ca875d08f2 0x1bfa115c0011386 0x1d44118861d0252 0x3c36284d301c2) (w 0x7e40dc86b1021e 0xea415983a50eea 0x24043218e15009a 0x1d6c5b6886f1236)) (q (w 0x2a7c23c8a490f2a 0x93648e89d31386 0x10f46e6855f1801 0x3b0c15fcae91db2) (w 0xf1c12686590576 0x270c54f89250d16 0x3ca2126c91d13a6 0x27e41f788ef1f4a)))) (q (q (q (w 0x2ba476c843d0abe 0x3ac447484790f52 0x2a7c321804d1202 0xcbc48d8e151386) (w 0x3ac432188e908a6 0x274c4e18a9f1202 0x16f4461404d923a 0x8041308b9302fa)) (q (w 0x141c59a42019202 0x24040c7817d0b66 0xb9a130c59d124a 0x254c0fc800f0642) (w 0x2044130877514ee 0xafc242866d109a 0x93402686590402 0x1d6c34589231202))) (q (q (w 0x2a7c0ca875d0f2a 0x44e9822b1386 0x136492804f123a 0x2bec03b82ad1231) (w 0x21fc203804f896a 0x245423c88731246 0x2a0404f8d308403 0x167c3e8409f9726)) (q (w 0x114c48c879d1732 0xb542598a8105f6 0x99c04f81f900ee 0x13c44b84071456) (w 0x3a6c15b84c909a2 0x2222115c901099a 0xa2448c8b9310c2 0x1934327845308e2))))))) (q (q (q (q (q (q (w 0x9363ca88091202 0x7e410682d31169 0x134444b809f14ee 0x93432c8e9b0456) (w 0x240426189150402 0x214c48d8923123e 0x1e54404875b16da 0x4026847910e6)) (q (w 0x2f7c0e482c68457 0x2e4c0be88c30b7a 0x11e4524890102ee 0x36d20e4c9c3153e) (w 0x23a40dc82f10d7e 0x24041448293074a 0x32ba130c3c7123a 0x23a2133c0771ae6))) (q (q (w 0x99c149826105d6 0x21fc20389010caa 0x247c30a85ff0476 0x1dc23c88731236) (w 0x274c48e81c903f2 0x8ac3ca875b124a 0x1360008923009a 0x134c1d380d90b2d)) (q (w 0x292436088fb0d5a 0x165a06cc17708f2 0x1c742ce83a7098e 0x8ae0bb86c10e72) (w 0x25c006874111dd 0x93448a832b0ea6 0x61c06c822b0cb2 0x13449189010316)))) (q (q (q (w 0x29245b6887b102a 0x36fa06cc00108f2 0x30ec09489150192 0x134c070831d11de) (w 0x1b0448088fb0d5a 0x11e45248b6d102a 0x3172064c00f021e 0x9a44778601080e)) (q (w 0x3dc445582311ef2 0x158c2b389171eda 0x1bec37c854f0aae 0x16bc2d583cf169e) (w 0x240439c871d135a 0x2db443d886f0d82 0x1d4a115c47910e6 0x222419580810642))) (q (q (w 0x193c1268289122a 0x3c064822b0cb2 0x246406c877503f2 0x1b0448d890102ba) (w 0x2db440a8923009a 0x190400087950eb6 0x23cc48a40c98d16 0x342b288e91f22)) (q (w 0x3de447780b307de 0x245c33389f90fae 0x8ac264855f0ac6 0x21bc78b890112d2) (w 0x247c49e854f16da 0x13436080011236 0x21f2064c0c91246 0x3660c583a719aa))))) (q (q (q (q (w 0x7dc37c85ab169d 0x3643ba810f0252 0x8ac0598661001a 0x1c9c43788151236) (w 0xc5c5b6887b0d82 0x247471084d31202 0x11e4439886f04e6 0x6e44e988fb1236)) (q (w 0x1345b686c10192 0x13600089011246 0x3260fb843d1805 0x24c206cc5650165) (w 0x13244b14129896a 0x93650984048457 0x35ba130cc851591 0x111c5644267969a))) (q (q (w 0x3f607e80b2856f 0xade33782b71369 0x2a130c66f04c1 0x33c402b84f7028a) (w 0xafe7eb88e8828b 0x2fb2163c1250fd5 0x343a942e79af6 0x162059c0b30656)) (q (w 0xbae2d1881d0a9e 0x11c433785f704a5 0x2594561840484a7 0x34fa17dcc1105e3) (w 0x378c477432f9efe 0x1ec55582be8673 0x19bc15682b7009e 0x448081ed124a)))) (q (q (q (w 0x2b8c3ca404f9232 0x3b4215bc915055a 0x28f411286cb0ac6 0x2d445ac815d103a) (w 0x168c40942bf8b46 0x246415f89008677 0x13c34586411726 0x22ba027c04d1246)) (q (w 0x158c2f980590f0e 0x2cac10089170a9e 0x240402684c3032e 0x2e4c48c891b1246) (w 0x4027891f0c82 0x158c2af846080b3 0x16440e8b330986 0x19045c98923147a))) (q (q (w 0x240448c82ad123e 0x13e02787951012 0x20425e80e117b1 0x3c48a8b61056e) (w 0x202448c8b51055a 0x3f419c40598f2a 0x1dc5a8804d04ce 0x13c02c8919055a)) (q (w 0x448089231726 0x157c768822481fb 0x40142d18b590ac6 0x246451e8b51124a) (w 0x134c42b8fa48403 0x3646a989f911de 0x245c2a785630abe 0x3f448f81971656)))))) (q (q (q (q (q (w 0x28f402c82010e2a 0x2e4c48d8923009a 0x240448c8b51123a 0x402787951012) (w 0x2cc04b88ee809f 0x2a0202cc9250656 0x155c6d84097814a 0x2f7c11384d3122e)) (q (w 0x61c46180590b7a 0x24040bb817d0316 0x2d7c5b688151236 0xfbc07940598f2a) (w 0x245c3e483508167 0x16447988e90166 0x1d6c026804f1246 0x3ca02cc0010f2a))) (q (q (w 0x2a447740b3828a 0x245c2ab8091024a 0x16448a80570166 0x136026804f1246) (w 0x129c0b881230651 0x2d7c3ad888b081e 0x2c9a027c7951012 0x21c04089b10ab6)) (q (w 0x245c2c18b1703e6 0x116424480598046 0x48c07a40819d52 0x202404089b108b6) (w 0x137c23c88730f2a 0x2a040c023122e 0x367447440878592 0x36c404080588153)))) (q (q (q (w 0x245c2ab804f0972 0x1e544048b5f0046 0x1661148740809f 0x247c4748a530d3d) (w 0x1754309861500fe 0x93c2d185a10f42 0x101c206841509aa 0x74c4118e5d00ee)) (q (w 0x164477812502ca 0x2d7c404804f122a 0x2db43ca847910de 0x448d89191726) (w 0x248c2ab81ed1cc6 0x13e0268023122e 0x339c2918d6d050d 0xcc185839504a2))) (q (q (w 0xbc08683910472 0x43c47787411cc2 0x246c10489b11046 0x155c0f68e6321c6) (w 0x3bc448a89171246 0x2a5c11c40338046 0x16f410b8da50103 0x40198ac08167)) (q (w 0x23a2019c04d03da 0x91453740d98352 0x12d448e88e900ee 0x1e6c2038afb0352) (w 0x246c48081951046 0x248c2ab81ed1cc6 0x23bc0278023122e 0x4026803300b2))))) (q (q (q (q (w 0x28ec172830c8067 0x243a026cd4f164a 0x3c9c11c8307199e 0x13e3138d4f164a) (w 0x97c5db8b7f1685 0x3da02ccdb31946 0x13413d80291b5e 0x285c6a78b252116)) (q (w 0x1012014c6271986 0x1f4028404d8dc2 0x19c4319870480a3 0x152207ac69d0d3e) (w 0x32e401f40f798f6 0xc1c07a40fd806a 0x144175893281eb 0x48e0928dc2821b))) (q (q (w 0x5c66f6856d1749 0x166460f846b1971 0x16620d4c1710b2e 0x33dc5de41f397f2) (w 0x13dc1be87050403 0x10042b68a36842f 0x40c202422987fe 0x11dc005825918fe)) (q (w 0x33c45c2881708d6 0x326427f424f9706 0x2dca127c24f18b2 0x138a128c4eb0ad2) (w 0x96627b86d5177e 0x19dc38681d1217d 0x2fac5f884eb0a56 0x27c42028c170dc2)))) (q (q (q (w 0x2cf465c8b3d18a2 0x2f1c67b872a83a3 0x1ab435886bf09a6 0x13dc100873e84f7) (w 0x9a40ad42298452 0x15c40ac8cc682b7 0x153c07441598a9e 0x2afc4f88c9c850f)) (q (w 0x38b215fc4070846 0xb262a4854b09d6 0x95411c42e592ca 0x61c0ad836e84ab) (w 0x22a20adc31d1e52 0x15c403b8cc71346 0x45448b8c091422 0x1b5c5d44307824a))) (q (q (w 0xca62ab803a861b 0x1062013c23b004d 0x3634655433989a6 0x35a412f433d8c52) (w 0x2b470186bc86a3 0x145c565857a86ab 0xd666048a3f1662 0xd762138d0515d9)) (q (w 0x37b46888c1f12d9 0x11c469b8d350582 0xdc63d7816c8583 0x41221bbc5bd1581) (w 0x3e343048ef5005e 0x2dec42c4379885e 0xdf62698e4886f7 0xdfe1258c6b0809)))))))) (q (q (q (q (q (q (q (w 0x298a1c8c4d308a1 0x245a1cac2f705ea 0xf6e5ac83a185d6 0x3841a5861914c9) (w 0xebc35886ad03b2 0x1d7423c8a4910e6 0x13920ecc10f032a 0xebe35886ad0a1a)) (q (w 0x16741f1c4c91769 0x21ec32384530b32 0x196c4e18a9f16da 0xa3c3b2884287cb) (w 0x1ea41f283ab0752 0x6bc0c3818b08f2 0x5dc0928ae10aaa 0x9044ab8ae88753))) (q (q (w 0x7643a6854f02b2 0xa5c3568fa50696 0xc744e785ed0566 0x11e452488731622) (w 0x5663ba81150242 0x2363a587610119 0x1da41ea8483075d 0xd2c3e188630fde)) (q (w 0xa5c3568fa50006 0xc744e785ed0566 0x1f2423c8a491622 0x48408d87950eb6) (w 0x4c51540038eea 0x21cc09082490b0a 0x13244fc41d988f2 0x24a408688ac852f)))) (q (q (q (w 0x9364c5824c821b 0x35421a5c96f03f1 0x4940f8824502f2 0x245a0bcc023122e) (w 0x3eca0d2c023034a 0x9fc0fc43e7880e 0x1dd43ad80df0686 0x9fe3ca8db71bde)) (q (w 0x2ad21f5c50b15d1 0x17c410a42c38586 0x46c3ed841687df 0x299a1f9c1250242) (w 0x2141fdc31f062a 0x11e43d4858506de 0x10361a08b568813 0x1afc72e85e30e75))) (q (q (w 0x10341b6441989a6 0x10c122808506de 0xac417b879e881b 0x38c6a889ed064e) (w 0x1d4410c432783e2 0x35444f680490562 0x86608d812103ea 0x10744b2820505e1)) (q (w 0x10340b04205880a 0x57e4c687af02be 0xbc60938c0520fd 0xbc448b85d91c5d) (w 0xdea206c5f5021e 0x1e6c1b38a6f00ee 0x35421bdc311032a 0x17a05ecf0f017a))))) (q (q (q (q (w 0x1e5440d8ae917da 0xae615c8a688837 0x14cc32386bf17c5 0x2a7c2ce857f0b02) (w 0xa4c05e44219386 0x576360815c817b 0x31a2211c4dd1615 0x109638c907f2112)) (q (w 0x265a216c5571039 0x27ec2a4442f89f2 0xae4758443189f2 0x6040128a6e8573) (w 0x38f453c83c9079a 0x6543cd831d12fa 0x2cac2af8296804b 0x35c1804181899a))) (q (q (w 0x374c76b81ad024e 0x1904122840f201e 0x11e443981950f5e 0x103c413806a852f) (w 0x2fb40a08f6d0942 0x1e5440d84bd0aae 0x28c69a89f080d7 0xf262d88d428283)) (q (w 0xf221e6cad111d1 0x3f4422544478cb6 0x303c468444993de 0x1e5440d81f70b3a) (w 0x427464b8e1483ef 0x1bea226c2931e1e 0xc743608e3f0bf2 0x115630a8a7288a3)))) (q (q (q (w 0x351222dc82f1ac5 0xa6c474446187a6 0xa9e16882a68537 0xfd2155c2d10555) (w 0xb4405a43f585a2 0x118e51988e8816b 0xdd2236c96111d1 0xb44655437585a2)) (q (w 0x11ee168867888eb 0x3462241cdcf11d1 0xb4470d448585a2 0x12461688e2e890f) (w 0x23a224ac2d11df1 0xb443a1449b9f2a 0x12861688954893b 0xaf2251c2d11a61))) (q (q (w 0xb4455342bd85a2 0x95e12b88e8894f 0x23a2254ce8311d1 0xb4439244bf8c96) (w 0x138e1688530898f 0xe321d8c2d10761 0x2e2c474438d85a2 0x13ae80988e889d3)) (q (w 0x23a2276c2d1187d 0xbfc4744147828e 0x1036168840c85ff 0x23a2168c2d10679) (w 0xc4474433d9afa 0x3d607a88e88063 0xb72277c023122d 0x86c05dc0bf0176)))))) (q (q (q (q (q (w 0x13fe4ce8a2a89f7 0x7e069801f1ca5 0xeb2282c4dd0fc1 0xe1467d828b079e) (w 0x17ac3d7875d1492 0x141e18e819508f2 0x136316804d0e19 0x7166db81c512f9)) (q (w 0x54e1e7815302f5 0x3a1a055c0bf0155 0x15640df417b82a6 0x101c01341bf8a9e) (w 0x144e01988d6804f 0x266c12284071455 0x21cc26888971836 0x144c48d891f08f2))) (q (q (w 0x306a28cce611246 0x128628985190942 0x3f0228dcc1b0a25 0x185423c818110e6) (w 0x147e38a86410303 0x1e6c14582f505b1 0x91430a8195007a 0x306c122851f09de)) (q (w 0x190448d8923123e 0xf648085130942 0xf601e82bd0a35 0x1286300895f112d) (w 0x25dc60d824509a2 0x247c49289710c2a 0x398401e85131236 0x247c0d289248a3f)))) (q (q (q (w 0x147e28f8922834b 0x40140fb819d1ba9 0x43c17d88ab0ace 0x21bc228836d05c6) (w 0x29240ca87af16da 0x914480892508f2 0x1146251891883ef 0xbea0aec64102ba)) (q (w 0x7dc5ad813505c6 0xb9c80241f786c2 0x5740fb89170aae 0x144c5b688151836) (w 0x249448d851f0d16 0x18747bb415d807a 0x104c00786011aa2 0xdb406f83130ea6))) (q (q (w 0x21cc0ca87af06d2 0x7de6e9824508f2 0xeb4044831b0ea5 0x3de414583cf1aa2) (w 0xcac28d8dd303ee 0x2db40ca88150eba 0x246c492815d122a 0x35420aec03d1202)) (q (w 0x5dc1d5820700ee 0x1de4265821a83ef 0xf3c1e88b4f0efe 0x43c09381f719c6) (w 0xda430e86cb0d9a 0x8244bd87b706da 0x1ebc4a582450aae 0x1142103c4ef032a))))) (q (q (q (q (w 0x1282189c9011096 0x24642e680bb0de6 0x1e6c1228313012e 0x246c23c8873032a) (w 0x1dfc3bc84fa8177 0x6543cd83cf07a2 0x299414583ac8627 0x26c46e9812706c6)) (q (w 0xe1418980bb122a 0x252c76b82070712 0x9140ca87af0eba 0x240448d89251836) (w 0x155c01e85130066 0xf6491815d09de 0x38fc05dc2ed06d1 0x1ebc5b6886f1e2e))) (q (q (w 0x8120aec245032a 0x245c4558cb91a3a 0x3ca459f8bb1022a 0x15c44b94207863a) (w 0x290c08789171156 0x25c48c895d1ad6 0x1ebc4c68901040e 0x81e730803d032a)) (q (w 0x1f2469f8f7f1725 0x282450182388517 0xa2c48b84a9167e 0xf40ca898d11ae) (w 0x235c10383811cc2 0x35646d58da8840f 0xacc1a389f685db 0x27c134820d139e)))) (q (q (q (w 0x33041768f2902da 0x1bc41b0814f1316 0xf40ca87af1202 0x310c5608655024a) (w 0x81c2778e631bf6 0x1f204fc8d7123e 0xd203ec0fd04b2 0xd61768cc10b82)) (q (w 0x235a04fcc1b013d 0xd841fa42078516 0x32e468f420d813e 0x218c3694259984a) (w 0x14441a481270e8a 0xdbc76b81930a6a 0x116c26e8e3906d2 0x246c48c831d048a))) (q (q (w 0x1ebc4e187151202 0x29243ca8809032a 0x1ec4242845308f2 0x128c59f8259122e) (w 0x8341dd803d0de2 0x27e01e809f06c2 0x240448d82971229 0x27e04f8e60841b)) (q (w 0xacc14c80df00b5 0xda41b68045001e 0x9144f689911c7e 0xe0455288aa8517) (w 0x285c661854f1982 0x306c10342ed89de 0x235a189c195131a 0x447dd43479836))))))) (q (q (q (q (q (q (w 0x104e69f816d0f92 0x180429986130e1d 0x152c2a4840709a6 0x6543d7836f021e) (w 0x2b32228c47910e6 0x14cc35f854b083a 0x22ac2b8854909a6 0x43c5d88917022a)) (q (w 0xf40ca87af1e52 0x84a20ece61063a 0x84e2c28b5100ee 0x128622885711155) (w 0x245c1098365022a 0x6544c6831d040e 0xe0446b891b007a 0x235c20e8e610997))) (q (q (w 0x2fe4051441d9202 0x1072051c4711e0e 0x91471f44fb9836 0x6543d7891b0996) (w 0x5cc017800a8997 0x87c29781431156 0xe040878151013a 0x38fc1b788c3112e)) (q (w 0x91444f854f09a2 0x247c49290051232 0x27c251831d1236 0x1ebc5b6887b1202) (w 0x1e5440481950eba 0x50e27d841d1cc2 0x13bc48c8ecf0e31 0x30b47304151924a)))) (q (q (q (w 0x27c480802302a2 0x13ee60d841d8286 0x137458584530909 0x147e25187b11232) (w 0x13bc04f89251cc2 0x50e20e84fb0286 0x81c48c8b930741 0x6544c688d7012e)) (q (w 0x27c4928e610743 0x2bcc48b441d8286 0x148660d841c89f7 0x1802291ce610946) (w 0x266c5da84070d1a 0x168c44b84cd0992 0x401448c824509a2 0x21ec48d891f124a))) (q (q (w 0x398423c887316da 0x27c37885210a46 0x107620e8143007a 0x2a660d80a91cc5) (w 0x202446b85a309b5 0x53c48c89010f2a 0x2a404f89251cc6 0x2a67308c1b083a)) (q (w 0xf2c4fb83a50185 0x277c7a788bb06de 0x235c2d18179024a 0x2db443d89c309de) (w 0x6543ae87af0f36 0x2464871814d048a 0x249414b89150946 0x27c378891b1202))))) (q (q (q (q (w 0xf420e84ef0286 0x128c05441798152 0x107427780a9041a 0x2b40fb42978286) (w 0x136e18889930d72 0x6b41a48edb13ed 0x1d1c1b48119024e 0x1afc33384db06de)) (q (w 0x21ec4e185cd0e42 0x11e4439875d16da 0x1ebc1228ed70b46 0x5dc0ed41ad832a) (w 0xd8408781ff1132 0x2fa20edc09d09de 0xe941d38b3308a6 0x6543d7879b06de))) (q (q (w 0x11e443987951012 0x76c4cf43a5848a 0x249448c81ad074a 0x1bc4320891b123e) (w 0x1e5440484ef0412 0x10740a1809f1202 0xa5c0bc80a9007a 0x13bc0a180a9041a)) (q (w 0x2e4c175409f883a 0x230c18280a99232 0x3b466289250082 0x4544fe88ab0ae2) (w 0x132c46b89170426 0x6544c6809f040e 0x50e480831d007a 0xe04228851f122d)))) (q (q (q (w 0x24948028e3f0a9e 0x306c15e84a3048a 0x240448d831d0286 0xf40ca87af013e) (w 0x127c59f8a1a8287 0x6b614886e882f3 0x127c1718a1b1249 0xe840edc03d013e)) (q (w 0x81474e42918286 0xa5e3188cb90e0a 0x154406486bf0379 0x128c48c90050b46) (w 0x21ec40a868b0c82 0x306c24f8a1b16da 0xa5c48b829103b6 0xf404f814305c6))) (q (q (w 0x10a44d040c986c2 0x49408489188287 0x32dc388410991ae 0x398a0edccc1061a) (w 0xa5e0cc82919836 0x241a182c1511201 0x13ba1d0c9130846 0x128c18289250a3e)) (q (w 0x27c064829702f2 0x36ac3c443a5807a 0x2a043838817013a 0x4aa1d3c4711a22) (w 0x395c112840509a6 0x43c188867303ee 0xe6c1b683690472 0x9140ed8381073a)))))) (q (q (q (q (q (w 0x4ae48d81950f5e 0x22ac3c4895f174d 0x168c3ca8b5f0256 0x13bc10489251232) (w 0xe9c24f8a1b052e 0xe9417183f51202 0x27c1b080c9052e 0x1b8c75240c9807a)) (q (w 0xeb480c9099078e 0x4ae54282891aee 0x32e466282510809 0x24540f488d683ef) (w 0x4ac0fb891703d3 0xc7463581950eba 0x27c064803d1202 0x1554134805c8257))) (q (q (w 0x5b45d880630bc6 0x13bc46b81251046 0x2db443d90e3029a 0x17618e81950f5e) (w 0x103c13e8d77124a 0x246c4808e63122a 0xf4378812b09de 0xada031c0c9013e)) (q (w 0x24645c989250b46 0x18c142890111ae 0xa1418280c9013e 0x306c064809f00c6) (w 0x131407a889680c7 0x240448a81e9122e 0x27c0318c1b0192 0x17a44114063807a)))) (q (q (q (w 0x2454277840f11ae 0x32460d80631236 0x49c3a982e880c7 0x401207ac4b91dae) (w 0x11442a78cb918d6 0x38fc1c080f5122e 0xc741228dd306de 0x240448d8915124a)) (q (w 0x6543d78b6d102a 0x27c15e803d0192 0xfe45a440f580c6 0x1d4c41d862507ee) (w 0xdbc76b8271024e 0x9146e98eeb1c7e 0x240448d8915063a 0x11e443981950f5e))) (q (q (w 0x1a2c37880f509de 0xf40648063013e 0x3d61b080f2813f 0x1314461802d112d) (w 0x249407a8919055e 0x83448a891700fa 0x27c1fa80c91202 0xf61b08063007a)) (q (w 0x248c48c85570279 0xf4063834680c7 0x27e0168e7a80fb 0x398426182e700c5) (w 0x3982064c91f1246 0x398207ac8cf0836 0x27c07a812b8946 0x20540648917007a))))) (q (q (q (q (w 0x235c2fa892316da 0x32601e80c700fa 0x7de72384710ca9 0x2c1408f81ad05e1) (w 0x47e27780231232 0x6b609988471cc1 0x2494106c6c10a0d 0x47c0d681f704a3)) (q (w 0x247c27786410aae 0x11e4524879516be 0x235c2fa89011246 0x32401e80c700fa) (w 0x134c2a785268193 0x1b0453885070f82 0x17d432082bd124a 0x2db4437831d007a))) (q (q (w 0x6b623c8a491202 0x19c54b8c210471 0x155c5f6859d04a2 0x2db440a81ad122e) (w 0x32403e85f50c82 0x31c46b89231202 0x67469541ad807a 0x77609381dc833b)) (q (w 0x32606482bd00f9 0x190449285570419 0x2404064892309de 0x6b403e803d0bea) (w 0x14c4a284e28193 0xce435a41ad803a 0x22bc5af86bf0f96 0x1e542668ae90f6e)))) (q (q (q (w 0x17d424f84a31232 0xaf448f8e610aae 0x235c03e81ad122e 0xd8401e80c9018e) (w 0x1a4c7e78f7883ef 0xa0c3d087d70476 0x1684437879b043a 0x133407a8ae90b3e)) (q (w 0x2cfc48c8b6d032a 0xaf448f87150946 0x1f40d689170aae 0xf406480c711ae) (w 0x121a106c36116b6 0x43c0988539080e 0x7dc1068e608263 0x248c480807d057a))) (q (q (w 0x155c095900483ef 0xd8460d81ad122e 0xf406380c911ae 0xdfa106c92303ee) (w 0x245c2ab900505a2 0x8d464941ad835a 0x2c6431484fd08ea 0x235c60d824b06fe)) (q (w 0x6b460d424b818e 0x32410680c711ae 0x6b60fb8361007a 0x21b4461821d20f5) (w 0x248a0fbcb7b0622 0x1ebc05d41ad835a 0x3a3a05dc1950f6e 0x2ee05d897b0476))))))))) (q (q (q (q (q (q (q (q (w 0x113c304827708e9 0x2d6c0988172841b 0x1e5405d8b5f0702 0x31c46b89230aae) (w 0xaf410684ef0412 0x6b4011835100fa 0x1f60648361007a 0x5cc1ab8a550b7d)) (q (w 0x9de4f0836c84a3 0x230c58c80ff0a01 0x92c48c82af03ee 0x4c40b9816f041a) (w 0x2d7c05d838116b6 0x6543ca85570eba 0x8244808923124a 0x235c03e8c1b09de))) (q (q (w 0x6b40118351018e 0x1f60648361007a 0x3e1c46185bd1bbd 0x240401e81d1122e) (w 0x22aa05dc07d0dc6 0xdac48b811519d6 0x1f405d8b931682 0x22aa05dc901063a)) (q (w 0x33046888917025e 0x130c48a8b3f15da 0x2ec1c08da70a9e 0x1f424d84a90472) (w 0xfd446b891f007a 0x330481140bb86c2 0x32659f8aec818f 0x136660804d0e21)))) (q (q (q (w 0xf8406386750e59 0x32a405d412f8dc6 0x306a05dc03d00fa 0x32fc5bf41318256) (w 0x4c405d416f8c5e 0x6440c9840c8263 0x32448b845b0a0a 0x270c52484c3122a)) (q (w 0x247c48c831d08f2 0xf432083611202 0x9d44c240c980fa 0x5ce31786090c0e) (w 0x4c405d80c91835 0x2ee01e807d1952 0x12a487180c70471 0x188c0b9812b1836))) (q (q (w 0x4bc11c40c78046 0x126c25490e31582 0x17a408f40c99836 0xf42fa86411202) (w 0x11e4524879516be 0xf403e80c70192 0xf403e8ca90176 0x2ec0518e608177)) (q (w 0x10c453e800a818f 0xac0b88cb90352 0x393416086070cd6 0x2ec03e80c70c4e) (w 0x95c005402b807a 0x2fe46ee8a7d08f6 0x31ac235862303e6 0xae05d803d0056))))) (q (q (q (q (w 0x31e0ca898d040d 0x2ec1898c1b02a1 0xe84229864c8193 0x2ec344802b0192) (w 0x1f401e8aed122e 0x42608489248193 0x2492064c0c91cc1 0xc4c48b88d70152)) (q (w 0xf208fc02b0176 0x119c1e6412b9302 0x120c14880c9023e 0x168c06640c98192) (w 0x398208fc8d7019b 0xc1c10940c98192 0x263401e836111ae 0x2404097c07d032a))) (q (q (w 0x274545800a8263 0x225c45587b11c46 0x54626881bf1186 0x247c48c900510da) (w 0xc740ca875d124a 0x2ec01e81311202 0x249421289188263 0x11e43d78a4903ba)) (q (w 0x240418e84ef032a 0xf42fa86410262 0x32473081318176 0x31c48b40c98056) (w 0xf4064807d1aba 0xf427582911836 0x1ea063c07d0192 0xac03e803d028e)))) (q (q (q (w 0x306c06380c90d16 0x306c2758e6280f7 0x1f401e80c900f6 0x41046c581c080f7) (w 0x307c2a440c79982 0x324253807a82e3 0x1ee03e803d06c2 0xb0c02081a11185)) (q (w 0x24044928347063a 0x11c419e800b0176 0x2bb448b8057007a 0x1f401e84710ca2) (w 0x4aa064c07b0536 0x1f401e8aed08ce 0x245c60d81088257 0x32405d89010256))) (q (q (w 0x32425181308193 0x1ec01e807d1a9e 0xf403e8d4f1cc2 0x8ec1b840c980f6) (w 0x53c62380af1016 0x137473182ff11ae 0x249448c8c1b0b46 0x32427780bb1202)) (q (w 0x2be03d829b0056 0x1f40578d4f0261 0x3984015807b007a 0xf403e807b1a9e) (w 0x1ee27a8b5c8057 0xcec268814f112d 0x2be492891f1232 0x2ee0de813b1b8d)))))) (q (q (q (q (q (w 0x1ec5c084630809 0x12fc005835500a6 0x32ec051849b09d2 0xeec051812e8193) (w 0x24041b0802b00fa 0x54480241099cc2 0x249448f8919055e 0x1f41dd89010146)) (q (w 0x4240158361007a 0xe3420241099cc2 0x125203dc00900f6 0x140411b84030d12) (w 0x1ec66b8d2f066e 0xeec0518cbb0192 0xf401580231cc2 0x32603e810906c2))) (q (q (w 0x36cc651825f01d1 0xf403e802b0192 0xf620085b48057 0x24744e981c90f91) (w 0xac0ca898d11ae 0xf406a854480fb 0x1194546403d9972 0x225201ec03d07fe)) (q (w 0x2c7c268845308da 0x2c27c803d1226 0x2a7c77e890b121a 0x27f402b802b1386) (w 0x114c0d0859a8193 0x274c0208b1f1186 0x1064928347123a 0x31c401e800b123e)))) (q (q (q (w 0x2a7c4fe80c9063a 0x15c289802b1386 0xf403e8916807b 0x274c718804080fb) (w 0x270c54f800b123e 0x11e4524831d00ae 0x1b24134874c8083 0x1f240b68bb11f22)) (q (w 0x24744e98e21042a 0x26341b08925068e 0x270c54f81950f5e 0x3402040c9863a) (w 0x245c480807d0192 0xa006c02b007a 0x246c48e89d30392 0x3982001c7150056))) (q (q (w 0xc46b400d801a 0x5644a0403d9202 0x246c48f8b93123a 0xac23c8a4906c2) (w 0xf4480800d063a 0x3c45d8400d91ae 0x13bc0ca87af02da 0x85436488d7063a)) (q (w 0x1ab44e18a9f0d82 0xc7423c8a490bda 0x24941bb827a807b 0x53483f8919007a) (w 0x240487185ed063a 0x34277891d1236 0x3601584791492 0x3201ec99911c5))))) (q (q (q (q (w 0x924532400d9836 0x238c2fe84e104d6 0x85422e86b10d92 0x24744e98e211de2) (w 0xd8448d8925122a 0xc744e18a9f10e6 0x3ac2020c4791492 0x274c7128f0f0d1e)) (q (w 0xd8448d891f123a 0x21cc0ca879b1202 0xac4e18a9f08f2 0x41a3400d801a) (w 0x28440a78e7a8003 0x62c008815a80fb 0x5b40928d3f0f92 0x17d403e8917068e))) (q (q (w 0x39840ca87af131a 0x13203ec901001a 0x14141c0891917aa 0x235c87181251762) (w 0x13bc01181950f5e 0x35608785048193 0x398418e8c1b0191 0x34480807d0002)) (q (w 0x2f544f88c148003 0x8ec73e805c8193 0x235c019816d0de2 0x24940ca87af09de) (w 0x1f44808001001a 0x1afc00c40019836 0xf1c46185bd0e5e 0x25f40be8a2f124a)))) (q (q (q (w 0xc7429682931c7a 0x240448f891d11ae 0xac00081950eba 0x18c04e80ca8033) (w 0x39ec09e8489038e 0x2eec101841b122e 0x248c26685f5093e 0x640068e61123e)) (q (w 0xac48e897d1c7a 0x1760008901063a 0x1f64f889d51829 0x22ac48b80d51131) (w 0x153c0df88971812 0x24642108ae909a2 0x247448f8cbb00fa 0x3402e8e6102ee))) (q (q (w 0x38f414987150032 0xac48e897d078e 0x1760008901063a 0x32e5f5850317bd) (w 0x6473d8fdf0ca9 0x249432d864708a6 0x2a7c149891f00ba 0xac480891d1386)) (q (w 0x3fc281405d8002 0x16f45ef81e50a3a 0x1b0c21b89f881ab 0x38e45fe84c90e8a) (w 0x35448c81930322 0x2d7c2ab875f1156 0xc7423c8a490f2a 0x8b41ea40e982ee))))))) (q (q (q (q (q (q (w 0x422412d87c71072 0x32c07781e481e3 0x3c448c85bd17be 0xf1c0bb87151246) (w 0xf1c46180e91186 0x38f44be81c503ba 0x240448f891d063a 0x2db4429800d0bea)) (q (w 0xac00081950f5e 0x17427780230412 0x2e9c3be821a801b 0x39ec7ef8e6080bb) (w 0xa4c32d864708a6 0x247c48e8019124a 0x44e18a9f1202 0x21a2000c00d0056))) (q (q (w 0xd844f78449069e 0x1b3a006c0010056 0x6639d8ae90a1e 0x153c48b840718a9) (w 0x2cac0cb8a2b16b6 0x246c491824502ba 0x11e4439871506c2 0x146c46b89010002)) (q (w 0x14da065c91f0066 0x36dc36883630a1a 0x29947bc804310d6 0xe241c282f5082a) (w 0x35442ab8a2b1dae 0x9140ae89691e1e 0x21bc38a891b1246 0x6543d7879b16da)))) (q (q (q (w 0x11e4439879516be 0x146c27780010526 0xac065891d1202 0x3cc07a40cb923e) (w 0x32c0008361013e 0x1e8204fc9230a26 0x191c0cd868d0a16 0x12cc25a8453080e)) (q (w 0x2fb473d84c9013a 0x27c48b85571cc2 0x24744918293099a 0x144c38a89010002) (w 0x21bc3ca881b16be 0x146c4e18a9f16da 0x1caa04fc91f0056 0x2a8c61a8bc71c3a))) (q (q (w 0x2ac44b40e9813a 0x28a2074c0e901df 0x2a8c545840508d2 0x3a22078c09d0966) (w 0xbe44ff823b06ca 0x1be4455861301e2 0x1afc36d87c10dfa 0x1e6c5b6886f01d2)) (q (w 0xa4c3ca8b5f032a 0x19542778557123a 0xdec48c40e991ae 0x20245af85150a6e) (w 0xc4435e40f18f2a 0x27fc041839481eb 0x49c1b3891514de 0x3d4269853701e2))))) (q (q (q (q (w 0x155c07488c3038a 0x2d7c0ca879b09de 0x248c48e82930f2a 0x32c01989010a36) (w 0x247c015809f0002 0x27e2b88c088107 0x248a006c00d0105 0x14642fa892502f6)) (q (w 0x21ec54f891f123a 0x146c5b689c310a6 0xac00689010002 0x2a607980a88107) (w 0x4943e483a9015d 0xd8473080a9122e 0x247448f80011202 0x6544c6891b124a))) (q (q (w 0x32e1a3802b001a 0x24041b08307015d 0x2be0658083001a 0xf9404683ab011d) (w 0x5dc0c380430aaa 0x4943e48d3f0076 0x40578137122e 0x247c04186f11202)) (q (w 0x26340658925123a 0xac00681950f5e 0x2361a3891f0caa 0x101c77880d91cc5) (w 0x13bc0f685e91046 0x23e1a3808d0046 0x16dc2b984f11765 0xc601880af8dae)))) (q (q (q (w 0x12dc6a285551cd9 0x135422984570796 0x311c599882d0e76 0xc448c8b930b46) (w 0x20c3788001029e 0x230c3ca880909de 0x24045b6887b088e 0x34492802b123a)) (q (w 0x398c6fd808f123e 0xd1c730808d03da 0x3db443380188063 0xbdc17a82310f06) (w 0x1d7435384cd1c9e 0x448d819512f2 0x249432d80830de2 0xc4149891f001a))) (q (q (w 0x236015891d1202 0x3db448c84350339 0x114c43380190b46 0x191c41387d91186) (w 0x235c2f884471c9e 0x25e443d875d153e 0x2db40ca89c30a5a 0x2342fa82930cb6)) (q (w 0x20c37889010002 0x2494015891d123e 0x17200cc031001a 0xbd45328231082a) (w 0x1a9c76b804705ee 0x1ebc27782451aa2 0x1763ca8b5f032a 0x1cec264850d1a89)))))) (q (q (q (q (q (w 0x173c5d384371eda 0x17c4413877d0436 0x393c32380b700ba 0x2d7c54f8e7b088e) (w 0x14b44bc887b0eba 0x2db40ca87951386 0xc4149801909de 0x247c48e89250cb6)) (q (w 0xac00689010002 0x2162000c0830de2 0x9c40f400d815e 0x59c10e80d48033) (w 0x10840e389191186 0xd84226891b0836 0xa4c01988d71246 0x11e443981950f36))) (q (q (w 0x25f41e38e3d02ee 0x146c4808001063a 0x972013c02b123a 0x108448c4031826a) (w 0x5dc48b80d517da 0xc4226891a80bb 0x94461821d00ba 0xcc46b8027122a)) (q (w 0x1e6c3ca881b0526 0x1ebc7db847910e6 0xf1c71e8923032a 0x2404000831d12fa) (w 0x96015891d0a36 0x1d4c21b84570fad 0x64c5fe85350d86 0x137471c84210322)))) (q (q (q (w 0x77446180d51232 0x8c27781c50aae 0xa4c49180250412 0x1ebc3ca880916be) (w 0x5dc23c8a49032a 0xc744be83c71c7a 0xac48e851b1202 0x25ec747891a804b)) (q (w 0x38fc2b3823b048a 0xd840128b5b1156 0x6543d789231202 0x99c48a40258a36) (w 0x9e48c891d0662 0x39cc018c57706b1 0xb409a8897004e 0x235c480836101e6))) (q (q (w 0x428d802b0066 0x1dc748405d804a 0x2f46a882f3112e 0x246a041c2931e1e) (w 0x369411c80831b1e 0x17448b8bed0b3a 0x248c4808067043a 0x1e5440d803311ae)) (q (w 0x247428d81950f36 0x176012802b0002 0x9c01885a91229 0xd8407981351232) (w 0xcc46b89010002 0x94015891d0a36 0xbc5788ab8804f 0x1dc11080d301a2))))) (q (q (q (q (w 0x2f46a882f3112e 0x165a018c2931e1e 0x15c4ed800b09fa 0x8bc36840839c46) (w 0x219c41b86211722 0x12f41fe87850f42 0xc448d8083122a 0x12242ce88cf0b5a)) (q (w 0x9c48b855717da 0x1c54345805d1186 0x235c491890100ce 0x21bc3ca881b0066) (w 0x146c0ca879b16da 0x940158001123a 0x1a7c00f899a804f 0x1ddc0308915003f))) (q (q (w 0x1dc05c88970436 0x3c3c6a88ed705e6 0xa4c46b891b048a 0xc627780230412) (w 0x3ba02ec5bd0105 0xa046d282391e4e 0x1760ca879b00ba 0x191c11c8659185d)) (q (w 0x391c2de84531b4a 0x8ca030c9c3153e 0x2a7432c8aad185e 0x17448a80611232) (w 0x19c1b081c30062 0x1ebc3cd829311ae 0xc64e18a9f032a 0x26c46d8836306f9)))) (q (q (q (w 0xbcc03b801f122a 0x248c48d8f0f1aa2 0x176188891d0526 0x1747938c610471) (w 0x4cc46181c50622 0x8c27785570062 0x19c0a680270412 0x240401988d71246)) (q (w 0x6543cd879516be 0xac000891d0a36 0xe442e74027804a 0x159c1b084ef03fe) (w 0x10c00887528063 0x269416c87d70636 0x10fc288897d1bde 0x2ba41e382f30912))) (q (q (w 0x25ec0188a95148a 0x2d6c45585670f82 0x248c1b08025004e 0x1e545af89010526) (w 0x6543cd8b6d10de 0xac000891d0a36 0x7e04e801e8023 0x5fa012c02d043e)) (q (w 0xd3c1a983731412 0x9e4f78449069a 0xd1a016cc750c49 0xd8401389010006) (w 0xe047c940038022 0x8e411d86e31c7e 0x189c033849b0c12 0x1a2c0a380288063)))))))) (q (q (q (q (w 0x6543d780030062 0xe00880011202 0x274c14982450571 0x2a7c439891d1236) (w 0xac014c4791386 0x9c00189010e2a 0xc253801106c2 0xe008800106c2)) (q (w 0x22a408c8277174d 0x1eb47de88b0804f 0x245c01380311432 0x36bc753867b1972) (w 0x11141c0839b1f96 0x20ac5c78f930a9e 0x8ec20382390dc6 0x1824253860703c2))) (q (q (w 0x44313806706c2 0xaec1d640278002 0x219c3c1828f1c2a 0x274c1a487691db6) (w 0x1d7448e81b91236 0x11e45248873032a 0xac0148c1a8063 0xc745d888d70e2a)) (q (w 0x13bc0ca87af1202 0x240418e80310006 0xac00886f10e2a 0xd4c5278d648063) (w 0x11247028517069a 0xc436a844b13de 0xc011801106c2 0x32b2013c0270063)))) (q (q (q (w 0xbb402ec3ff1b5e 0x189c01386d5142e 0x400880030062 0x248c7a081b88007) (w 0xac0018901063a 0x245c6fa88aa8023 0x3ca45d8810f022a 0x61c2724027863a)) (q (w 0x45452187f10eea 0x3b6c4fb84130462 0x85435884d3004e 0x249446b86c70d92) (w 0x24740dc891b13a6 0x21cc0ca87af131a 0xc7437889c3153e 0x240460d84791492))) (q (q (w 0x46008802b0006 0xa44be87171d61 0x2a7c48e81b913a6 0x2404013c31d1386) (w 0x102008c02b0022 0x460d8e630332 0xc00884ef0046 0x240401389010056)) (w 0x118056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107651127),(1,16980066359),(6,616563963110808357464184045682),(8,126456320385079),(10,69823066965520762815119391),(12,6937156049320274192820426349273113),(13,71032878373021100350234738),(14,1058472920454586482),(15,596756620066319939117239230609),(16,1139543211708235809),(17,1761313),(18,72846267066397204730323089),(21,15772106807),(22,36271907132028932963270696),(25,16644522015),(26,9335174026807401980018),(28,968387732626915470),(29,69823103431138356519755798),(30,7637591620891941068838),(31,1139547609688113266),(37,58830448975883),(38,9335174024611533095065),(39,1139547611097522321),(40,76473745551076932749303922),(41,1058472920454709362),(42,465521978768795551508016021619),(43,14698537099),(44,75264524660127114785833074),(45,164378196393990),(46,9335151512112833700045),(47,127007485272150),(49,74961444114493184276021280),(51,139104395567159),(52,113813211979915),(53,2535600816404299732640437843083296),(54,1540279456911400982),(55,616566985867926131068355354738),(57,1139524518936789082),(58,1121528813870022824),(61,616565171593874605069453639727),(62,626472924366164547868888203418),(64,1139543212647940268),(65,8523386674382250434674),(67,527426233476203905599208038538),(72,8080070268882895757334),(74,1396214294466838550),(75,129207314800754),(77,409845160357314579),(79,1121523315238363289),(80,11437499269896189689875),(81,1135039063265075407),(82,129207314276466),(83,1040451924875927735),(84,64986625812805597402497055),(85,11142315338119445225489),(86,14161666199),(88,517972787932028935),(89,9335137998014543798386),(90,7600770205733803311151),(93,75264303173080395858378866),(94,91277847448039477437915153),(97,1360118426701742121),(98,9335174024612539990130),(99,9187564043224837619865),(100,5132066196407619976145780923236467),(102,65893319920805891422216223),(106,5131991912145547659635698408038515),(107,7261870192064704909931283600498710),(109,9150643506538532241523),(117,1035941169899167766),(118,1139547611097399503),(121,986406528377864306),(123,75263602232825595888451734),(125,950359589014364275),(126,9335174026811630346354),(128,396364598112149526),(129,136903896244338),(130,5111707018196643132216373019934742),(133,136903090692231),(134,41376643466475583386916034032106160152),(136,86871619887183),(139,83568722436119),(142,19109802600157536914409200847297896454),(143,65893320069430178294227031),(145,8855364996965219950615),(148,1117001568769474638),(155,69823546725036846611693599),(159,8080637741129185624095),(160,76473229100791863128440966),(161,968387733029593223),(162,986406529787158642),(164,55616380669045303061651592),(169,114852565062877384337121325),(170,8670947113974021800089),(171,886401642377635721902182293551),(175,8782565639842110285384908540207126),(176,1288047087694561294),(177,8523382169683648700569),(178,15533140412437671641110),(181,963884131992879242),(183,1121523315171246249),(184,623997044324473763018895966323),(186,571990866813037039029768683551),(188,1139547611097555151),(191,76473745564587181741637746),(192,307045703955184264552217100320),(194,35364179619045444489150503),(202,432),(204,132505043869742),(209,16624648679265192862998538),(210,9298239943587549077537),(212,5111783787106236708159583228739699),(213,66195440839381188409868402),(215,8080218887670598983702),(216,8080642278270897930354),(219,1612416773058781282),(220,1053968764427460658),(221,225331384349017657608155389958),(222,1121530463405916274),(223,127007485272089),(228,76471420797393502849982491),(229,616566985314505793359047762065),(230,69823103431138356452605974),(231,968390482211733654),(233,17044175241230),(234,8486470661086244921458),(235,9335137998015349358749),(236,36574175471404191230189575),(237,9187564028380088311922),(238,11437373169107428827143),(239,299608995484386126795819442199),(243,69823103552755339480006687),(244,7600770174942175485984),(247,38385900748465908241769819784737972246),(252,1288047087694594062),(253,1288046537603203086),(254,1558296054712582170),(256,9187564043225844564173),(257,127007485534297),(258,968390482010407065),(261,1139547611097399374),(262,9150666051476314464303),(263,50031738740765),(264,508956791510655001),(265,8670901992204095709206),(267,616566985868133326889730629746),(268,262474420308425731350280232983),(274,50583642456090),(275,990912328974418034),(276,9187564043225844605042),(277,224307956097111),(280,222104838832168),(288,13208413748962376736809),(294,1058464124160827534),(295,616566985868133326341316993138),(296,614083548195174838264646516872),(297,1139543212648259791),(298,1040430481513177223),(300,5132066196407472397690141375299699),(304,76473708761182573487120594),(305,284757040001736913736574427158),(307,5132063720829772909830683879923826),(313,113652235457531251960594505),(318,132503030603822),(319,282282669899700414925699801114),(322,1139543212648251598),(323,1121528813869482073),(325,51513710409124042249651836107134205999),(334,1053963823470993606),(336,13872496541113814548536),(337,136353536188530),(339,837764100167647279),(340,581897712817436535779753025650),(341,1053936882281431087),(342,409860003831472142),(350,1139543212647989295),(351,55500400845644456337817044060641550367),(352,623997044324491785664011559027),(354,57181517660198),(355,103367622153035227825889311),(356,8523382169133892862102),(359,8892389092256384262289),(360,1085494517279670319),(368,13872514559911175979096),(369,1085496716705767610),(370,8523382168583398432918),(373,7932662951678455308314),(375,127008023109814),(381,7933032308978427805810),(382,4132304886632550826000),(384,47834259308566),(385,58491832893194249658358301287589724170),(390,1121513417552896114),(391,851239157404917786),(396,563016481592795165),(401,17531416866987303042629638),(402,4442360272339221196769321334079519),(403,155187536750620208121331455836306624733211),(404,571990864525514653307196661782),(405,15054128499943426088992),(406,102816485367922),(407,708172734943746073946409402399),(408,8485984209099603533871),(409,100617327632498),(410,102816350888050),(418,995413179554685074),(421,10552469966337551360026),(424,1117019715745267826),(425,139102986346675),(429,1085494515870302353),(430,1121525515335426255),(442,1121528813870317615),(444,5030631862747833464712045868032145),(451,10551749296938616569873),(457,9335174029561080242357),(471,916177787546131378791088799762),(472,69521204589647310141702191),(473,4464630028179209642009),(476,9335156003616356540603),(477,1139547610694467698),(484,1711436585125765149),(493,4612095878431219376154),(497,7707625170669437061222498984206408),(499,13208954233699454214182),(501,48384216555552),(503,896375582989850701324553248813),(505,23576710133417695275835402),(506,102266796490799),(509,284758549830683712087677796358),(516,19109822793423367188100046196108943382),(517,1531950),(524,56829466532606527905631145723624169503),(525,1040445321496985632),(534,563016479982411808),(535,986407080079597715),(544,968391028141801606),(547,14020088508102268641309),(549,139104932741234),(552,5050854846392788943917650935169062),(554,36574175471421784959795225),(560,2535598341431173753980246311804957),(569,986406528109142130),(570,1044962119358152751),(572,420),(578,1058456975589851183),(579,1040440377788645423),(582,1139547611097047154),(584,8523364149785365889071),(588,1558296054712647706),(590,927828387811295254),(592,5050852361140989566391968971669528),(593,1058466322848366639),(595,1121528813870039087),(600,113812741644303),(605,224307956056143),(608,9298276024068795850866),(611,1040449725315596335),(615,1135039063264829610),(627,34457559077345613054541842),(630,616566986015761324875837227055),(631,704545),(635,120410953375858),(637,986407075717202006),(638,120410684416114),(639,108206498352553511121895439),(649,16644522142),(653,16644522030),(658,8892389116448727556210),(665,63779392602162),(667,1540279456911474710),(669,1540278906820018198),(670,1035947225468428422),(688,26901403531150036876476422),(705,1558295504352788506),(706,17594266599438),(708,16926990841650492131688462),(723,563013732679770189),(742,68727262109756),(744,128650578813027),(745,1288061931101593622),(749,34760565381070958293868591),(751,355810211233259542),(757,563016481593032760),(765,9335137998015349612658),(794,9187564034427402395801),(795,1053963273782313099),(796,76473745533045489326555250),(797,8855486620552029077654),(798,6368825186185023938097789209231366),(804,58830449360938),(810,1687665),(821,76171514199764863515476083),(831,1121528812594896945),(832,9335151492319476555933),(834,30790016974870),(842,1657386792527921200),(849,76473708761182572748939379),(857,134704335839346),(858,16376283250),(859,16376021106),(860,134154512908402),(862,14094319730),(874,139104933027954),(875,136905641074802),(893,1693419988130267192),(894,1693419988130136120),(895,1693419987324829752),(909,1711436585663037532),(910,1711436585663037500),(911,1711436585662906428),(915,14020088509751536082989),(916,522480784801194034),(922,113652309244507547402813528),(923,75264155662188648540119154),(925,563013732679901276),(926,68725382578205),(934,213308745809960),(935,34456525915544702910005266),(936,222652312666118),(937,224851335921670),(938,224853617901608),(941,3514655),(942,3547451),(950,62565896143685233074757654),(951,10589363421503380185110),(952,1139531115805499549),(954,17594266632214),(958,3318049),(960,218256548134952),(963,3187043),(968,164380478373928),(970,428),(973,3547439),(976,7626493056676983223126425174900808),(980,3449143),(983,3547447),(988,3416379),(996,10551929453568162258970),(999,896306371617738378730550288463),(1002,222656742391880),(1003,224306009833544),(1009,409868250168680467),(1011,3481935),(1012,3514703),(1014,3187027),(1018,3383639),(1022,1288114707726852110),(1027,11437526309087280939033),(1028,3514715),(1035,129206173728936),(1036,66196141802109452939427862),(1037,3514721),(1038,68725584363552),(1041,396364600662482975),(1045,136904768463029),(1046,563012083009683516),(1056,846816880043695580120248672326),(1058,9335174009766783688818),(1064,76171477306278366437564558),(1066,129206508986507),(1074,463918595676839958),(1076,9335174029561348718773),(1080,3449209),(1081,3449191),(1083,391843406298734606),(1084,995414829023428760),(1086,563016481593065532),(1088,424),(1089,127007485706375),(1097,6145825153060858341837383464468486),(1105,963870386419859479),(1106,76473745627638676774838414),(1114,1499182),(1123,100061396852759),(1125,1053929184693141537),(1127,14631010397),(1133,1135039063265091789),(1137,517972787932479526),(1141,5111707026056321477463310483988541),(1144,7600878300365559554063),(1145,355810211233259546),(1146,9298140897929844932640),(1178,8043744286519219970071),(1179,136353804386393),(1182,544999334170386520),(1183,1117012560395837527),(1185,10403078258),(1196,4612203994514123972650),(1201,224306345467980),(1202,119311441690777),(1204,13872496542763753201751),(1209,626472924366146531821647741042),(1211,3481959),(1213,66527433523256),(1217,1117024664487002310),(1220,13892804747),(1221,129206509478030),(1222,3547423),(1223,118211392708743),(1224,11142297321521979711530),(1228,13892698183),(1232,968386083359498375),(1233,10551947470165694996494),(1235,842271545871089778),(1236,8043712770668483002454),(1239,120410953105522),(1241,8486430115495793778730),(1242,139104396075240),(1243,391858252256043039),(1245,1139547609016713330),(1246,7637663695530825400353),(1247,851248505401106459),(1248,121510599188622),(1249,416),(1252,517972787932512298),(1257,128658296430691),(1258,1139531116141191322),(1259,3481903),(1260,1914056233065988110),(1262,1697887849535553558),(1265,3449175),(1266,932323194030407702),(1267,128655343083563),(1269,1292563332980850710),(1270,463901001410535438),(1271,139104932479090),(1272,139103053766856),(1273,1117010367546597430),(1274,3416445),(1276,213310893555784),(1279,26391433527334),(1281,626472924366146531271154008233),(1282,28723617905),(1283,15089648338520537948170),(1284,9335174015815440072885),(1286,3416411),(1287,48384350765078),(1288,127008023109774),(1291,1139547610493419634),(1293,9335174030111171772494),(1295,2941271),(1296,13356357008817132494890),(1298,31133049944347491539558414),(1299,50033617788953),(1301,13208413754460270542886),(1302,8633787858466026315806),(1306,9298244509318241706126),(1307,69823546729544850863652978),(1308,118211795427475),(1312,932353976664580118),(1315,94905289007684416478355482),(1316,3449203),(1318,132502963200105),(1326,1053968764359983142),(1330,1918659564040838266886),(1331,32340684347767820887670790),(1332,13208332681418425950255),(1333,9298275992726473170974),(1334,3416435),(1335,11142315338119445266446),(1336,13651153631026661179442),(1341,37782916774041237999403034),(1342,15771852939),(1343,8671010166567827783815),(1344,129207314800782),(1346,139104396075178),(1347,569517102945257196904988704902),(1350,1139531116342493384),(1351,307043890308155370335036063782),(1356,3481963),(1359,3416427),(1365,113260301246479),(1367,16175136817),(1368,1396198901371297830),(1371,27506309415046388587438106),(1374,13288718414),(1375,12322780866295170981919),(1376,10604478497),(1380,1117025214578606280),(1382,9187577558973267247304),(1383,1121514518004048022),(1385,118211594494102),(1387,26297162157928485549760526),(1389,7933045821426375999626),(1391,103367400738063144695619599),(1396,6174736416),(1397,6936863890030947339794800969859078),(1398,1121523315238363340),(1399,31736221446968253834412038),(1402,1139539913039519898),(1403,14832803954),(1404,120410818691186),(1412,481935743771099215),(1417,9335174018562608398450),(1420,1135043459768008818),(1422,16912711773),(1425,8117409652433872838689),(1426,136905372786864),(1429,37481165033591828967522336),(1430,1121523864994152632),(1433,1558314196654440474),(1437,32039412254177976394006534),(1439,139103993192653),(1442,9187564043225643262066),(1446,139102651064434),(1452,4612095893826194112543),(1453,136351656902713),(1455,3514711),(1457,10551893420373096783894),(1458,1058459725509836934),(1459,409845160357371918),(1460,31435871780642546117820438),(1462,413),(1463,1035948325181448397),(1464,18943669410329915171187442776304508942),(1466,1035945575932575944),(1467,886441239347285044121161228386),(1468,9187564043223428407410),(1469,14295646322),(1473,136904701305001),(1474,136901480063090),(1475,36272091640024608841203764),(1476,1044962121505947848),(1478,127007485927559),(1481,119859249930267),(1482,94904624852840169098043423),(1483,1058472370632253645),(1485,1062978718904475848),(1488,136903627808882),(1489,891425031574052344718489616454),(1493,8892389116448593272946),(1494,1058466323049701515),(1496,11437373169657520209951),(1502,136905372827879),(1505,1053962173465329862),(1506,9298244509316563935374),(1507,9335151511563212128460),(1509,123623216985036756824997898),(1513,76473745654661923538010226),(1515,9335169526510470668403),(1518,1139531665762771132),(1527,1139547610761625714),(1528,1139531116678127770),(1529,9335174030109829619916),(1530,14564368498),(1531,113812943544455),(1533,1135039063264952522),(1535,198467486580808),(1539,1139531116543623282),(1540,127008090284239),(1542,986399382491603083),(1545,30830486416546749686562822),(1546,76473745650166570851860680),(1548,856711332602670283501880361034),(1549,1302574),(1550,118207567044691),(1552,1139543212648267957),(1553,9335169526510537777267),(1562,139103053611165),(1564,139104395944109),(1566,120410953130098),(1568,136901748498546),(1569,2214846489),(1570,9335038901779036323954),(1574,1292601818639695904),(1576,136904701567177),(1580,9335174030110903165042),(1584,139100369076338),(1585,8892371075658583056529),(1589,132506923524301),(1593,76473450461718548955234418),(1595,134155117191282),(1599,15503794342),(1600,2914833287466285522969),(1604,139100771754098),(1606,118207768879242),(1612,1135039612953878729),(1615,986407080079450226),(1616,76171182131342791616856236),(1617,132506923409588),(1618,121510733349021),(1623,1035891143395065898),(1624,1058466323184050376),(1625,12618090908207934595091),(1626,132506923425997),(1628,136903762043084),(1629,136904701501641),(1630,8523382164185217736858),(1632,136903761952921),(1634,9298280541962477576307),(1638,1121511768487010418),(1639,1139547610493149365),(1640,1139544860908806325),(1641,1139547609687875765),(1642,28110587807869520008265734),(1644,1612416766616059942),(1645,108208048433055081739894822),(1648,1139539913106366621),(1652,118210050547826),(1653,1139547609352282265),(1656,120408805367922),(1662,986406526230118514),(1663,8117414156033902870561),(1664,76473745654662473360932978),(1666,129206509478086),(1668,1139547609687883890),(1669,9335174000970690699378),(1673,1040451924875927757),(1678,9335174029561080512725),(1680,10551947481160811274251),(1683,131957167710350),(1686,13651153627726985224245),(1687,981902378457514098),(1689,15772278923),(1693,25995004526041467670028294),(1695,10551929453568162258958),(1696,990912327095312498),(1699,13893156879),(1702,1139547609687761010),(1703,136905372786861),(1704,463901001343385614),(1706,1058459721684623494),(1707,26297162157928486757777430),(1708,9335174026808475754610),(1709,1135039612953886923),(1710,1121528813870309583),(1711,9298280541963685626060),(1714,9335174017465378832498),(1720,1135041810433212531),(1723,139104396075184),(1724,1135026966689980494),(1729,9298280537012527595635),(1733,1121523315305160857),(1736,100067437764751),(1737,1121530463137489065),(1739,12618090910408166268950),(1744,9335137988668561154249),(1746,1139531664151781490),(1748,9335174016363585175666),(1749,1121515066619011186),(1750,8670960626972531286130),(1751,1085495068377948360),(1752,12618036865563303231567),(1755,481917599077490714),(1757,1139547609419292786),(1758,116009685147786),(1759,15054128499941211496480),(1761,131955221250102),(1763,1121525513388884082),(1764,1842004685268148230),(1765,1824007878944710662),(1769,3800385095994014294027),(1771,981904030141407378),(1774,120960977551507),(1778,4462669911486872350414054800588938),(1780,1139527816330846322),(1781,128107668996300),(1782,76171514199764863985188979),(1783,481918149437284378),(1785,94905289007702009469853725),(1787,1040448076048335047),(1790,1121528814138663081),(1802,517973337956999210),(1803,114852565067381536404766771),(1810,108207494967663784778072111),(1817,31131758528153741401669642),(1822,4243233054552609906714),(1825,128107534688406),(1826,15503319175),(1830,136905372786854),(1831,11585118260682304167978),(1832,1040450824827379878),(1835,136905372827849),(1836,15772262570),(1838,12617969311018801094687),(1839,7563957791726800871560),(1840,1966286),(1841,10604380193),(1842,131955221053470),(1845,132506923262125),(1846,8523328116583991533599),(1848,119853948723275),(1851,1179727),(1853,1966224),(1855,995415378779332754),(1856,139103993028781),(1861,8634112154473641828406),(1866,130304208887976),(1869,13577348635934797389872),(1871,1135039063264952395),(1872,1139547610761617589),(1873,136905372410025),(1876,12765628834750780792858),(1877,990912328639144093),(1880,13355929156955920621615),(1890,1121524415823773900),(1897,8634058125027780444298),(1899,11437373171306787553299),(1901,1612345298024603689),(1906,119311374590104),(1909,108202698242195238399959087),(1911,11142887295272188502030),(1920,1135039063264690346),(1926,128103306305670),(1927,91277847448039477437923375),(1930,9150404784419448447030),(1931,13872496542763753201720),(1936,1139547609755197624),(1941,1121528812594897041),(1951,7896044219949998620695),(1958,100949106358957323512569887),(1959,11437373169657520111647),(1962,1819518574713471015),(1965,5111707026057354508643886771110033),(1966,9187564045425672904857),(1971,1067448230181216398),(1975,1135039063264673837),(1980,1842038771873669164),(1983,129207314800655),(1986,127007485730951),(1992,1751932692720738310),(1993,1121530463808970936),(1996,1139539912234213546),(1997,1085496716705767594),(1998,1085496717511073962),(2002,1751930493697449994),(2007,1612416773058781222),(2008,891425031574052344718489354278),(2010,132505983983792),(2011,11437526291494759424041),(2012,6288294709540321106910483858055195),(2015,299598718729367594470465421318),(2019,8195009592078595304595239553302568),(2022,1823983689688825871),(2026,12765664862997775466522),(2042,1121523314298642585),(2044,1010267275345448851108805279782),(2050,138553095553056),(2054,9150638968851158327395),(2056,136905372278929),(2062,9187577548526832779416),(2080,1121528813870317752),(2085,10469253151),(2108,1121530463137374361),(2110,75263491412736369298186390),(2118,1139539912569774280),(2126,108203104088588605979025455),(2130,1139514621117661341),(2145,129206173786251),(2147,14905478146905801613352),(2158,963872585039945786),(2161,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc2038cd91ab5 0xc946af4027896a 0x174c0bb8af91186 0x2d6409287c91232) (w 0xcc054891703d2 0x41b0892511ae 0xc0ca898d0022 0x306c014c9010056)) (q (w 0x3bac0448aee8063 0x3b5c01389151ba6 0xd840798153122e 0x21cc3d78b6d10f6) (w 0x9143cd8f0f08f2 0x24940ca875d1c9e 0x24741498d5100ee 0xac001891b1202))) (q (q (w 0x10600880010062 0x24544618025112d 0x24641988df3017a 0xa43ae80010082) (w 0x246c78782f3124a 0x1e6c0188901123a 0x960158003032a 0x2452014cb6f1abd)) (q (w 0x235c0cc812510ca 0x306c48d84ef1cc6 0x26ca018c001004a 0x11e44398361004e) (w 0x246c6a88077048a 0x9bc0a98a648083 0x24546e98eeb0112 0x2e444b8041003e)))) (q (q (q (w 0x393c6a882f31dae 0xc41498f0f048a 0x4480891b124a 0x1e6c5b6887b0022) (w 0x21cc0ca875d0f5e 0x8c104800308f2 0x94015891d09de 0x7e08180288023)) (q (w 0xcac48a82030e69 0x3edc39387551076 0x4345831d0d82 0x21bc40a80110bea) (w 0x393c3d78b6d10f6 0x24040ca875d0526 0x20a012c003124a 0x80c20d90050b3a))) (q (q (w 0x2ac2018c0110006 0x1d547bc81b1047a 0x15f40358153122e 0x393c3d7887b06c2) (w 0xcac0ca875d0526 0x3aa2020cb6d102a 0x155c58484e701ca 0x246480285a30abe)) (q (w 0x245425c84bd0082 0x1e5440480250062 0x248c00189251202 0xac48e803311ae) (w 0x2fc10d40258a36 0x8c4021877d1dde 0x3edc0ee872714ca 0x29c418c83b301ca))))) (q (q (q (q (w 0xcc71e831d0d82 0x1ebc3cd8b6d10f6 0xa4c72784791492 0x6543ae851b123a) (w 0xc49289010056 0x9427789230aae 0x25ec13789fe8063 0x1e02020c389047a)) (q (w 0x1ddc3bd878707de 0x1f54093806c8087 0x198431e86cb0462 0xf240c1871f0cc6) (w 0x21ec1e885b1148e 0x393c3ca8b5f16da 0x155c02081950eba 0x6440340618526))) (q (q (w 0x2d7c0ca87af0716 0x2ac10d40198f2a 0x10402180610032 0x442fa85570062) (w 0x13bc4e18a9f0f36 0x393c4918033004a 0x1d7428d891d0526 0x2494480802b032a)) (q (w 0x157400c40258006 0x356c25989148033 0x9f46c88897098a 0x189c1b08e4d164a) (w 0x40018011004a 0x41b084a70056 0x23bc000c0250022 0x24645c983da8007)))) (q (q (q (w 0xa008c901124a 0x27044524025916a 0xc605689728057 0xf8a015c02b01f9) (w 0x45c1094033899a 0xfc4289404191ae 0xfd401240438006 0x96408e891680c3)) (q (w 0xab4008800f167e 0x235c5c989190eea 0x128c3208043093e 0x245a007c901004a) (w 0xe5c5018cc10082 0x262c6ac82391b52 0x268c10780771186 0x1e5404b875b1232))) (q (q (w 0x1841c98901001e 0x235a020c8d70086 0x3c04b806b8022 0x11c40a0400f8082) (w 0x235c0ba89188083 0x132036c0611202 0x128c01240838732 0x224036800e8113)) (q (w 0x1ec5b28816811b 0x2345c18cbb170a 0x1840858025001e 0x3414202400f8086) (w 0x3fc83e8037150e 0x2154005812d0292 0x2b0401182090216 0xde87183991cc6)))))) (q (q (q (q (q (w 0x3e640348ce1054d 0x10c01280830b82 0x23408f8924811b 0x398c56090e309de) (w 0x24640218061006e 0x2a046c00f0112 0x2e0c65d807b0552 0x9401b8089011a)) (q (w 0x8c02180610216 0x7241a5400f801e 0x19243ad892508a6 0x279c4e9879512b2) (w 0x3c48d88d7123a 0x2a03dc91f004a 0x42c046c05719e2 0x2e4c13f408f8086))) (q (q (w 0x940008901123a 0x2a65fa8d1c813b 0x8c2047c08f0139 0x29bc16c8fcd05ee) (w 0x23c03040ab9c66 0x1ee46b807b001e 0x230c2298ca51bb9 0x249432d84470c8e)) (q (w 0x29c02b80c902d6 0x1ec030806d1976 0x279c48e891f1202 0x3c4e189f5153e) (w 0x272036c043004a 0x184085806d011a 0xfa036c00f0086 0x26ea01fcdd71cfe)))) (q (q (q (w 0x15c005833309fa 0x1a46fb407b8216 0x1b446b408f896a 0x1e0411f82de80db) (w 0xf5405587c500fe 0x36dc6f78321062e 0x1c540ca879b0392 0xa4c70a865f0bda)) (q (w 0x412c0e1891b004a 0x247c0078901123a 0xc3c6f240a780da 0x1c448c8069031e) (w 0x32ec04180c9186a 0x8240128043014e 0x438c030904b0046 0x3c48e89011cc6))) (q (q (w 0x256448f406980da 0x3c480891d0526 0x12ca041c925004a 0x6840a481e30182) (w 0x3294005812d01fe 0x398c104810b00ae 0x2462053d0e30732 0x1a449284ef023e)) (q (w 0x288448f40af80da 0x246c65d80af014e 0x2a7c03489250106 0x18482580431386) (w 0x94007891d0526 0x3592034c06d1202 0x2aa041c07b0152 0x168c22f822509be))))) (q (q (q (q (w 0xd0c1e7891f1666 0x24640c78b951bde 0x1e6c0418925011a 0x270c0ca87b9141a) (w 0x13bc011810b1236 0x4292041c91d0526 0x21147fa8d930d02 0x2361cc86d51a16)) (q (w 0x29e87180570355 0x3fc83e89431eb5 0x398c104800b025a 0x29c871808d0732) (w 0x184021810b00da 0x24c186808e8153 0x438c1cc8e630152 0x24e030804300da))) (q (q (w 0xa4c32d85a314f5 0x63c04983c7123e 0x23449280a71232 0x240448e80690106) (w 0x10c085802521c6 0x184036904b001e 0x5e4008400f91ae 0x10c00780250946)) (q (w 0x114c2ce8ddc80d3 0x279c657800b15d2 0x42c02b8025123a 0x3b42a7806900c2) (w 0xd2a036c043001e 0x279c6578b9308a6 0x943ca875b123a 0xb6a036c06d00d2)))) (q (q (q (w 0x2ddc34e807705e6 0x246c4e98e150cb2 0x11e443981950f36 0x3c480891d0526) (w 0x44036802500d2 0x2e0c03a406980da 0x27fa036c627199e 0x8ec01289e7155e)) (q (w 0x1d602186271c9a 0x3c034806d0582 0x412041c04300c2 0x23648b8f3f21ba) (w 0x3d7404681e71231 0x3574030806d0106 0x1d4021800f00d2 0x286a034c00f00d2))) (q (q (w 0x10c007849f05c6 0x14f414e8d0080db 0x3684036844b17ea 0x18408580ed00f6) (w 0x1ac036c00f0086 0x7a035c0690112 0x1b4035809d028a 0x10c030800f00d2)) (q (w 0x1ae5d58374803f 0x1ae436b82011abd 0x2c62c833309fa 0x18404e810b00ae) (w 0x10c007801f00d6 0x28d200fc069004a 0x7c46b406980ee 0x114c72b8b74803f))))))) (q (q (q (q (q (q (w 0x1b670a89c90cb2 0xc345c28f2b0471 0xdc48e829300da 0x438c1cc80231236) (w 0x7aa01bce632022 0x8e41af80711056 0x41047c98daf018e 0xdc3138d4f1fea)) (q (w 0x398c48083992022 0x9403090e31582 0x7c1048043001e 0xe1f88002801f) (w 0x7e730800f801e 0x2aac48c8b711239 0x3c000890111ae 0x18d41d880f6806f))) (q (q (w 0x36c2021c3990ae2 0x12f44b187d707d6 0x62c02189171796 0x12e4087898d16be) (w 0x177c0ca879511e6 0x23bc555891b003e 0x3c0008901122a 0x1aaa021c513004a)) (q (w 0x249428882bd13a6 0x36fc2d984bd19aa 0x158467e880d15d2 0x2e4c7c88dc914da) (w 0x44c0bb818b02fa 0x270c25c881b021e 0x1e5424e88f30222 0x3c48a8901003e)))) (q (q (q (w 0x18601280431156 0x246c0308a25122d 0x10c48a8aab1156 0x10e46b800f004a) (w 0x245400f804f1ced 0x1862898043001e 0x24740d48303122d 0x5dc0c5875b1036)) (q (w 0x1e5400a84b90022 0x23bc48a801f11e6 0x184492800f0002 0x10c01289011556) (w 0xda008c00f0a26 0x17d400f800f00b2 0x5410b824e802b 0x4008802511de))) (q (q (w 0x10c289801f001e 0x33448c401191ae 0x29342fe401589de 0x3bbc2f68eb105e6) (w 0xde480801f123a 0x12146608cc51819 0x7c15e851318d6 0xdc15e8925002a)) (q (w 0x246c7a6840f08a6 0x1e543f490e31582 0x22044bb89c3153e 0x22c27781950f36) (w 0x9400f8011122a 0x7aa00ac8d7001e 0x3304415810700e2 0x3fd48208d831bda))))) (q (q (q (q (w 0x8248718ac10732 0x189c000801111de 0x144c00f8015009e 0x966fe8dc6802b) (w 0x344606802f0169 0x116417989191cbe 0x114c012891d1dde 0x1f9c45a808b1e9a)) (q (w 0x246c0ca88810f36 0x2404007891509de 0xe640ed807107fe 0x23bc1048ac121c6) (w 0x398c00f80150002 0x8e2007c5130022 0x965bc806f18c6 0x438c012800f11ad))) (q (q (w 0x23bc73180151582 0x428980110412 0x112a000c003003e 0xe8c0004003807e) (w 0x247c74d8922801f 0x5619680008023 0x200fc3d90001 0xa7c000402587ae)) (q (w 0xde1528000805f 0x2021c9a70001 0x6cc000404f836a 0x1b60d3800080c3) (w 0x2037c3bd0001 0xf140004075833e 0x20e1ef800080f7 0x2044c00f0531)))) (q (q (q (w 0x102c000408d87d2 0x2761f680008127 0x2053c3bf0001 0xf0c00040a98782) (w 0x2be1da80008157 0x205ac3b70001 0xf7400040b9866a 0x2fe6698000817b)) (q (w 0x2060cc410001 0x3aac00040c79d42 0x32e5d680008193 0x2066cccd0001) (w 0x350400040d19912 0x366167800081a7 0x2074d0c30001 0x2c8c00040ef8772))) (q (q (w 0x3ce740800081e3 0x207ac00f0e9d 0x33a400040f79cd6 0x416007832281fb) (w 0x2083c7710001 0x154000410999a2 0x15600782188003 0xc9a085c00f02bd)) (q (w 0x3a2c358400f801e 0x37e08d80df01c2 0x13dc23984c10015 0x27c45ee8a8c81c3) (w 0x3422088cad3039e 0x18da089c06f0b1a 0x13dc07086ef15ee 0x1aaa070cc3d18ee)))))) (q (q (q (q (q (w 0x45e74588ff1e2a 0x24d208cd00d1291 0x1e543ba88091faa 0x20d45d1411d922e) (w 0x246a08fcfa507e6 0x248c4778915058e 0x28d40db84b4824f 0x44c225412b8bda)) (q (w 0x1b5c566411393de 0x184027800a825b 0x27cc26e89b6809f 0x2d7c48b8841127e) (w 0x3dfc6a840618f2a 0x24c48d88ef1366 0x155c0928164825f 0x245c49188ef0263))) (q (q (w 0x91427f8d508267 0x248c47789b3026b 0x22044bb82891236 0x299209dc91f0126) (w 0x10e41c283f30136 0x28ac17a893d1e2e 0x264436081d900fe 0x249448c8d51048a)) (q (w 0x21bc48d892311de 0x22044bb89d716da 0x235c4d9849f123e 0x50602a81f8827b) (w 0x246c491813511dd 0x26cc48f888112ee 0x5060a08584826b 0xb4c32786590021)))) (q (q (q (w 0x190448d88ef0282 0x214c3ca875b11ae 0x24c09a801196da 0x55c48e413b8276) (w 0x25dc48d892311de 0x24c09d891f1102 0xb1435289688277 0x494122861506de)) (q (w 0x21bc46b891b1246 0x24c23c87a916da 0x51648f88ef09de 0x133c03d413b8276) (w 0xc54513838e828f 0x372c1b782650f6a 0x1f240928f4f0472 0x96448c891701e6))) (q (q (w 0x2aac0428a811316 0x1bc4320814100ee 0x1ea43ca875b0276 0x246c12288d708f2) (w 0x245a0a4c09311de 0x45409288ab159e 0x101c5478409021e 0x24747128a5d0c32)) (q (w 0x246c47782450292 0x25dc38a813b11ae 0x52648f80931102 0xe041c184a10239) (w 0x8c418a83691f72 0x275c4ff82f705ea 0x91423c87a91102 0xa247b78088823b))))) (q (q (q (q (w 0x1f8c7e68793023a 0x262c48c8bfb08a6 0x1dc555807f0146 0x1d6c320891b0282) (w 0x235c477811d8f2a 0xc543f983ae829f 0xfcc53387530f9e 0x102406f8121024a)) (q (w 0x238c30b8619052a 0x38944e9824512b2 0x25dc48d8925123a 0x2a7c47781519102) (w 0x53c46b89c314da 0x4ec0498149123e 0xa2456f8d508277 0x4941b7831100f6))) (q (q (w 0x1ea43ca8b5f09de 0x246448d824508f2 0x8c560808301aa 0x52646b820921c6) (w 0x3f34863414f91de 0x275c6a889ff0186 0x51a061c2451102 0xc7c18a80c30512)) (q (w 0x9147a7836f0622 0x49423c87a91236 0x235c04988ef09de 0x10541fd40c3923e) (w 0x2564471861906de 0x249448e8e25048a 0x24c09281479236 0x22044bb88ef09de)))) (q (q (q (w 0x30c46b84790f52 0x4ec48f8093029e 0x35604180d48277 0x20609d80f70101) (w 0x299c18a86c50371 0x2a3c20480df0242 0x3894122861d11c6 0x246c49188ef123a)) (q (w 0x2924440897711ae 0x1c54040814f88f2 0xa2409740818126 0x54e0bc8a85050a) (w 0xa547d88fa51069 0x8e454782650812 0x274c122806714d2 0x235c48d88ef123a))) (q (q (w 0x22044bb87150d16 0x5661ce863482af 0x226a0adc8b3122e 0x54c0ab415da022) (w 0x4ec04980810de2 0x1e543ad81408103 0x43c1f380388283 0x1dc122888112ee)) (q (w 0x81451c8d548073 0x54e5ad88970286 0xdb401c830b112d 0x50403c8cb502a6) (w 0x11e43d482450c82 0x4c448b40398126 0x8e45558a810072 0x1dc23c813b01ee)))))))) (q (q (q (q (q (q (q (w 0x248c04986410282 0xe647788d71236 0x4c618a838506d1 0x17b43a882410461) (w 0x37c0908295051a 0x25dc2c28d510282 0x9140988a491102 0x9a0a9c4790f52)) (q (w 0x3fe2013c88112ee 0x48413782950ea6 0x16144f68d5101be 0x9142ff84791492) (w 0x139206fc88112ee 0x20d441c87ed1b96 0x14cc28484430c42 0xd941b385eb0df6))) (q (q (w 0x1b045b6886f047a 0x9bc37d41578242 0xb7416f8a670712 0x29720afc1570262) (w 0x1dc55581659332 0x4a20a9c24502a6 0x37c20380770116 0x54c08c894f14d2)) (q (w 0x246c44089770d16 0x11c53241198126 0x385432480b10cc6 0x2abc4f640479aa2) (w 0xc7c0238a670026 0x29a435681310c26 0x28b4122909d0482 0x29ac47288e111ce)))) (q (q (q (w 0x22044bb811911be 0x24c23c8a490f52 0x1c742478cd48163 0x39c082834310fa) (w 0x91c00b88e281cf 0x16140fc804b01ce 0x1ab443d87950eb6 0x25dc13984791492)) (q (w 0x5e5b6886f1102 0x5c03b885111e1 0x3a2c47e8f1511f2 0x23dc469811711fe) (w 0xe423c8a490162 0x5e040813b0126 0x49448b8cb908a1 0x9141b4836f0702))) (q (q (w 0xe604984790f52 0x10ec20b82711e9d 0x91453485ff1f62 0x35c42038cda8097) (w 0x245c65c85490a96 0x24c122810f024a 0x184c596891681cf 0x22044bb86010602)) (q (w 0x101c6a38aaa820b 0x1f7402586a9020a 0x1a2c7e687531072 0x22c03f80850de2) (w 0xe418f86410282 0x25dc073836d0702 0x91423c87a91102 0x4540ad40e78126))))) (q (q (q (q (w 0x1e543ad85851a7e 0x46603c815c822f 0x39c11c8093022e 0x5c65180f70102) (w 0x37a073c8d70276 0x9a06fc1410bda 0x45e0498077048a 0x3b6c023ca67008d)) (q (w 0xdb41b780e30682 0x238c21d811f0eea 0x24b449985ed213a 0x214045807f022e) (w 0x1bc4345824501be 0x11e43d4888112ee 0x184c71241178126 0x15c42a48d710e12))) (q (q (w 0x43c08a89171166 0x1e543ad85851a7e 0x45c049888112ee 0x10cc217847e823f) (w 0x1c0048f0d02d2 0xb347b38001019e 0x1a7420182cb1d2a 0x3cac25984b5146a)) (q (w 0x226c11c8bc50612 0x22c03c81191256 0x24c08b811f00ee 0x9bc146802c8003) (w 0x237a004c9ed1aa2 0x2362013c077004e 0x34b40048027094a 0x91484e8a690876)))) (q (q (q (w 0x237c47088e7145a 0x11e44bb8a490002 0x1a2c04980e71102 0x4ec00b86f10102) (w 0xac417e400191de 0x264f68d5104da 0x2a0425a840700c1 0x2403b808b122a)) (q (w 0x8c3458e63016e 0x1ea41b7831506da 0x914277812508f2 0x22200bc8ef0126) (w 0x9b415880490f22 0x4944f68d5103f6 0x2af2013c64109de 0x12c3548105080e))) (q (q (w 0x3f343a988390fba 0x1dc042808b00fe 0x5c3788ca3004e 0xdbc1c0831f062a) (w 0x1d6c4bb87a906da 0x9143ca888108f2 0x23bc092868b0126 0x246c09d800109de)) (q (w 0x398c05b8008804f 0x59448a402d8d16 0xc5401680770116 0x494122836d06de) (w 0x11e43d484ef11de 0x4ec013891b0126 0x4d2000c8d70002 0x42013c09305a6)))))) (q (q (q (q (q (w 0x91401389ff0512 0x246c04986410282 0xdb4087863a8023 0x282465c83810e12) (w 0x1c32013c6e3046a 0xe04790870b1bd6 0x91401389171e9e 0x2fc04984790f52)) (q (w 0x31c33a891b0dc6 0x3c02008c0010022 0xbdc48f4027846e 0x4f203cc23d13fe) (w 0x9c1448093025e 0x47448f40818002 0x9c14480790102 0x235c04980010022))) (q (q (w 0x10ec1f9401191de 0x7c434814e804f 0x2a640a840818e2a 0x247c44084791492) (w 0x4447788d70102 0x27fa008c0010126 0x27644404081848a 0x12402d8088818f)) (q (w 0x12c70b89248093 0x1d4c1e387dd1076 0xe4188831f00f6 0xa243278e590cb2) (w 0x25dc5b6887b0102 0x21423c87a91102 0x19040a0807f0116 0x351a01cc6f10126)))) (q (q (q (w 0x24c555869f1f5e 0x1a2c01c82f300b7 0x22044bb82450022 0x24c320891b0282) (w 0xa2c3f18fbe8073 0x2a0438e89190566 0x21ec4918aab0d82 0x1ea444089d716da)) (q (w 0x1fc042807708f2 0x20432089250282 0x195c32c84530126 0x24c04082890c9e) (w 0x25dc122805a8113 0xe404482f31102 0x504000833f0022 0xe604986411236))) (q (q (w 0x235a02dc11b0141 0xbcc04040398072 0xe45428d770512 0x23bc00880931236) (w 0xa5411e81a28073 0x31c16e8585051a 0x3f32044c88113ae 0x12a050c2d500b6)) (q (w 0x1d4c3ee883b0ba2 0x1a2c02d80850116 0x11602286f1048a 0x1dc555812b1239) (w 0x22044bb868b01be 0x4405886f111ae 0x12e049891b0072 0x27b40a7804511ad))))) (q (q (q (q (w 0x1ea444089770102 0x82a022c71508f2 0x2fc06f808b1f6a 0x1a2c04986f111ae) (w 0x1c54022814f05e6 0x44000891b0096 0x4647780930072 0x114c5408fd51231)) (q (w 0x22c4048657122a 0x1e54144807703e2 0x24c48d808113da 0x4447788d709de) (w 0x9409588ca8073 0x22c188891500f6 0x27b41b7828900ee 0x49448d82450102))) (q (q (w 0x1ea4440897709de 0x2362012c09308f2 0x176c47180771332 0x237c470824513da) (w 0xe404984ef004a 0x96000801111de 0x2843da8c43071d 0x1ea47a7826d005a)) (q (w 0x91400b84790de2 0x13bc19f80931236 0x235c000801111de 0x4c0234017804a) (w 0x297448e8925005a 0x3d3c02d826d13a6 0x1ea4277891b048a 0x5c46b809308f2)))) (q (q (q (w 0x23bc000833f004a 0x3c415540178022 0xd4c084807b06be 0x5c00f80211842) (w 0x4400082370126 0x5c0618010802f 0x23bc0a48092804b 0x247a012c011004a)) (q (w 0x23bc2778125028e 0x11e43d4888112ee 0x5c012801111ae 0x21a40a2402d8126) (w 0x5c012802d003e 0x14ea000c0010022 0x1104102401181ae 0x29f4455898b0286))) (q (q (w 0x7e403b8775022a 0x1e543ad87c9122e 0x5dc0fc8aab02ee 0x24c3ca875b0002) (w 0x238a00bc8ef11ae 0x96496909d004e 0x7f42d280751191 0x13c22989a90016)) (q (w 0x263c25984b51312 0x9e0bb892b1136 0xb6122803d1239 0x9c01682450049) (w 0x7e448b807700fe 0x1f243ba838711e6 0x20240ca898d02ee 0x24c23c88730f2a))))))) (q (q (q (q (q (q (w 0x23bc00b800111ae 0x245c5088914802f 0x263404580770f92 0x2f411c4025832a) (w 0x102403d8265003e 0x1ebc1b783110512 0x431c16c4027832a 0x3f341a0802700f2)) (q (w 0x1ebc02d836f06da 0x132013c1950f36 0x22ac491872900e6 0xe041c183851eaa) (w 0x3f3453283150d0a 0x7d40bb808500fe 0x612016c093047a 0x14dc299850f0872))) (q (q (w 0x38c0728cb30d0a 0x1db432f865d005a 0x1e545af802705ae 0x247c0fa81770126) (w 0x9403b8a11122e 0x2452013c093002e 0x9c48e402d8116 0x245a013c093005a)) (q (w 0x12d42488e6d0aae 0x129c03b89231106 0x24c013802d0126 0x2f403d4027802e) (w 0x15246c580fb0472 0x307437e40398ae2 0xe449186c50d5e 0xb6c0448289067e)))) (q (q (q (w 0x1e6c0878b6d10de 0x6544c681f902ee 0x11e45248125122e 0xf62c281151156) (w 0x49448b82ef1cc1 0xd9401e40458b0a 0x1e6c2c282dd06ce 0x39c455f403d832a)) (q (w 0x11e0498407057e 0x152c4d08fb51845 0xf41798047090e 0x24c25389151156) (w 0x43c3ca87e9008a 0x26340fc8177022a 0x16140928917032a 0x49448b891d098e))) (q (q (w 0x5c01380930b0a 0x102013c8ef11ae 0x177c48a403d94fe 0x2f5c35182c88083) (w 0x230c4df81d6808b 0x246448a8b6711e6 0x43c0928917008a 0x5c38a80930082)) (q (w 0x24c555802711ae 0x5c013866f177a 0x11657a82e48083 0xbd47e383150e99) (w 0x136425d404785ee 0x11c16e83670d62 0x3e943a988270bde 0x11448c8d211b96))))) (q (q (q (q (w 0x48452481771156 0x1e6c4c6810f0236 0x161423c88f31902 0x19042fa8093032a) (w 0x10448f891511ae 0x10600b80271246 0x104022c877122d 0x24c46b802d11ae)) (q (w 0xe401782388083 0x22ac2b88ceb1b16 0x23cc640810f02ee 0x245402280930b0a) (w 0x10446b8017004e 0x279201cc0931556 0x1dc01e891909ba 0xd7448b81250b0a))) (q (q (w 0xe446b8017004e 0x1040aa80da8083 0x5c6048427004e 0xf403140458072) (w 0x127c2fa887700ee 0x10401c8017004e 0x23bc46b8045122e 0x245c2b88170804f)) (q (w 0x1614455810f024a 0xe604989151902 0xb7416f82b10091 0x49409081570f36) (w 0x23cc24e819501ba 0xf64918925122a 0x24a020c4b917fd 0x1a2c32085f5007a)))) (q (q (q (w 0x5c0138e610072 0x235c049802d11ae 0x2474360815e8073 0x2db443787af1246) (w 0x48408d81950f36 0x129c34585f5124a 0x34fc2c2809303f2 0x398401687950eb6)) (q (w 0xe40498027002e 0xbbc48b402d91ae 0xb201cc585024a 0xf603b80171422) (w 0x245c24f82631231 0x940fa8a81007a 0xe403b85f50126 0x1a5201ec017005a))) (q (q (w 0xb4c204836d04e2 0x114c32d864705ae 0x1ebc03b84b3123a 0x2a7c5b68853032a) (w 0x7d448f80931386 0x24c01c803d004a 0x5c013802d124a 0x10e404d8c12804b)) (q (w 0x245c0808061127e 0x365c2a78374804f 0x4940d789228073 0x131c022c917007b) (w 0x11e04984a70126 0x245c092849f004d 0x1614023808500fe 0x49401284a70bea)))))) (q (q (q (q (q (w 0x5c01684c7122e 0x5e47788d70126 0x249200fc01f10d1 0x5a012c92305c2) (w 0x1b406a4017811a 0xb60118132804f 0x824560802721c5 0x19aa013c0170046)) (q (w 0x11e01380170046 0xe2426b80410c41 0x17ac72e80250876 0x11c49185571046) (w 0x1e545b68b5f10de 0x13bc48a8027124a 0x9634585f5002e 0x13bc3ca8b5f0071))) (q (q (w 0x24c48c8479005a 0x398401284ef024a 0x74a012c01711de 0x13bc47781251556) (w 0x40bb8093002e 0x32f2012c08d004a 0x2b4043402780da 0x329420280c909e6)) (q (w 0x2b0473180570412 0x234243402da1c6 0x1194016841f1f0a 0x398c0128093004e) (w 0x2016c0171582 0x2b04036802d011a 0x12c42c1402d802e 0xe63ca880903a6)))) (q (q (q (w 0xc042038f85090d 0x398c01288ef024a 0x13bc049891909ba 0x106046802d002e) (w 0x260c0028e451da5 0x101c01c4005890e 0x409281770602 0x1374020802511de)) (q (w 0x5c277802d1232 0x24a000c8d7011a 0x103c0084017894e 0x604e80008023) (w 0x9600085fb0509 0x32c2016c49d0125 0x5bc23a8dc70c5a 0x10608581948073))) (q (q (w 0x2ac7ce4047822a 0x12627b8cfd039e 0x24544778c8111ad 0x12e87180931156) (w 0x1b5431c901d1625 0x274046804a809b 0xffc3178b888097 0x3040178ca10472)) (q (w 0xae000802a805f 0x2d6c49185670541 0x45408588750056 0x22ac00d88ef1236) (w 0x404684c711ae 0xae48f804b0126 0x2464052876f065d 0x23bc48f82110ab2))))) (q (q (q (q (w 0x228c48b88d71156 0x13e000804b011a 0x107c63f8255090d 0x31845bd80f3211a) (w 0x16e000808d0126 0x3cc0218b8d0471 0x402d80d11a66 0xae015804e80b7)) (q (w 0x246c491824508a9 0x13e45588ef123e 0x2fcc5f780b51f35 0x390a030c0010cde) (w 0x2b244da8261015a 0x18602d80610cde 0x235c4558a271231 0xac1298061122e))) (q (q (w 0x454520402b8096 0x23446b88ab11de 0x246a031c04b084e 0x235c45588ef008e) (w 0x11e000808d0126 0x21e460a407380c6 0x9d46dd8e511dca 0x12c046804d073e)) (q (w 0xac0398001003e 0x235c01d88ee809b 0x228c49b8075811a 0x12c0468073009a) (w 0x36ec2a78818809b 0x2f1c0bf8345073e 0x2e401f811313aa 0x7c36a89ef0896)))) (q (q (q (w 0x23401588a3122e 0x13c03980010096 0x1cc48b8093009a 0x3a8c11c402b811a) (w 0x3e4c48b81ef019a 0x4025848d0daa 0x2bc4dd403f8a9e 0x15e46d785171a12)) (q (w 0x189c46b803f1b42 0x23403988a301da 0xae025802b0002 0x12c04688a300e9) (w 0x11c0158073126e 0x31340b0402ba1c6 0x23bc48c8925022a 0x1dc2a788d71156))) (q (q (w 0x2bb45088c091a26 0xfe015804b011a 0x235c45581bf0121 0x23401f88a3122e) (w 0x84448c404d8096 0x13446b88ab123e 0x161201fc03f122e 0x189c45188d700d2)) (q (w 0x24c01f806b1aba 0xac000804b011a 0x404b402b808e 0x12e02a82ea807f) (w 0x248c0318019122d 0x22ac04688ef0056 0x2dec6fb4019808e 0x2340498043090e))))))))) (q (q (q (q (q (q (q (w 0x9e411c402b8002 0x34bc3038611002a 0x1e01580070856 0x5604e90e30031) (w 0x480285a30065 0x196c48c8b6d10f6 0x24aa00cc925123a 0x40ca85df0216)) (q (w 0x4404940338126 0x11e25c81de8023 0x12bc1c080770b11 0xc44359858b0e1a) (w 0x40208092809b 0x149446d8a368083 0x40c00a85711b5a 0x28c01c404f8002))) (q (q (w 0xeec081804f09da 0xe6000808d0126 0x26bc00e80cb0085 0x2dea027c00109ee) (w 0xb2031caf90152 0x245c46b805b0246 0x231c0164069809e 0x245c46b80690146)) (q (w 0xb44202402d809e 0x4031809318d6 0xb6046802d009f 0x3982034c4010259) (w 0x122039c001012e 0x2c64f81390ad6 0x427b81d50196 0x4940194049802a)))) (q (q (q (w 0x1cc0248075922e 0xfc47788d7005a 0x1d46e1402d811a 0x1ce23b80e88093) (w 0x1014005846f1b8d 0x314400e80fd1b16 0x1d600080150ae2 0x5bc72c8ec508e9)) (q (w 0x1b5c03a8093005e 0xbe00083bb037a 0x1af42698ad711e9 0x29c2a78077080e) (w 0x39646c584b3095a 0x2e6c20280bb0926 0x1d448b802f1976 0x235c1dd81bd0dae))) (q (q (w 0xbe000802d002a 0x24ac01980550219 0x40a680930986 0x39946e1891f002a) (w 0xb43208e650092 0x6c1264033805e 0x42b880690002 0x6e01780150066)) (q (w 0x246c019c1250081 0x15648b804991de 0x6e017801b11ae 0x13244b1818d140d) (w 0x20743ba809b0b0a 0x247c4928919024a 0x1a648b802f91de 0x247c32a84c700b6))))) (q (q (q (q (w 0x1d646b802d0126 0x248c48d82450301 0x24c320800111de 0x6e38a801b00ea) (w 0x12e48b804b0081 0x246c48c8925005e 0x6c46b809311de 0xb43208075123e)) (q (w 0x16c142401b811a 0x1904555814080eb 0x6c03a891b11de 0x245a03cc093005a) (w 0x246c03c80610066 0x6c016807511de 0x1ac02c403391ae 0x12a02cc0010126))) (q (q (w 0x246c48c89250092 0x164024c09311de 0x190401680330036 0x35e438d404b91ae) (w 0x1f9c4fa8abf1266 0x8ec1b787ab0f4e 0xc4432c862b0c12 0x193c22986bf0472)) (q (w 0x3a435a82a30d7a 0x2c2038543006e 0x7407e810f090e 0x407b809300a6) (w 0x24cc2168930803b 0x245c09285df1252 0x6c0168093003a 0x76477804b0066)))) (q (q (q (w 0x131c65a8d33000d 0x404980f7003a 0x122003c01b005a 0x1c019802d0c82) (w 0xd2003c08d11ae 0x398200dc0150002 0x349a00ec05b004a 0x456080a50166)) (q (w 0x277437f4025800e 0x26340c481fa805b 0x17fc5b4883301ea 0xe247bc88290be6) (w 0x143472e4033870a 0x21c44f189690f42 0xb7426684c90f2e 0xb4000803305ea))) (q (q (w 0x155c04982450c2a 0x287c72e4033824a 0x3f342f984df0bfe 0x47bc82311052) (w 0x91401683850712 0x2baa016c1250126 0xd609288530fea 0xad424588931321)) (q (w 0xb417a80351d36 0x1854019808500fe 0xb60498557024a 0xce33780210e61) (w 0x246c012802d1231 0x1c542778641003a 0xcc48f801b1246 0x23bc0038ac10106)))))) (q (q (q (q (q (w 0x8ac736401b91ae 0x8ec12186110ea6 0xbd407a401d8126 0xdbc16e826d0682) (w 0x6340c4801d1e9e 0x1ea4092800103a6 0x24c44089d708f2 0x262c74f81fc803b)) (q (w 0x398400e807703e2 0x24642d189c3141a 0x13bc477891f0072 0x96003801b124a) (w 0x24c01284ed00b1 0x9600380230002 0xde458c8dbd04a1 0x5403980a300c6))) (q (q (w 0x4049820d06a2 0x73400981ba805b 0x283c26684c9003a 0xb448c8e611046) (w 0x398c0118209123e 0x155c47781250036 0x1c27780251246 0x12f420881ba8027)) (q (w 0x2adc4118a0f0972 0x13bc2ab8125122a 0x32d47c2802a803b 0x13c48c801d10aa) (w 0x398c01289230026 0x169a009c00711de 0x137c59d86b90d7e 0x7f4042807f09a6)))) (q (q (q (w 0xd0400781fb0932 0x1ea47a7836f0622 0x281423c875b1012 0x127c01f89190b46) (w 0x6c49286410caa 0x246c12284ef024a 0x24c00388ef0026 0x36ac11c400f8002)) (q (w 0x9600a80010396 0x153c6608b9701d5 0x3c48f80d9004a 0x398c5608023002a) (w 0x1c47784ef024a 0x6c0d2400f8026 0x195a00dc00711de 0xb7c7a6828908a6))) (q (q (w 0x1ffc3fd879b0fce 0x13bc48a81271556 0x24c00388ef048a 0xe1403b8008804b) (w 0x1ea42038f4f096a 0x1a2c01284791046 0x3c49185570036 0x24c009891b048a)) (q (w 0x13bc4778e63016e 0x1e04688d7000e 0x330483c85b91625 0x400f80c50daa) (w 0xf4c5c34009802a 0x1cec41685550aa2 0x27c48b81250122 0x244928b1d1cc2))))) (q (q (q (q (w 0x1bc400a8001123e 0x264618007123a 0x31436a805d1981 0x3e31380150002) (w 0x242009c0010451 0x4c48b8125050e 0x89a004c0010012 0x4e03680010e6e)) (q (w 0x39842c280770019 0x101200dc0150002 0x153c64c8325168a 0x6c0078091093a) (w 0x1b40098917024a 0x24c00380010012 0x2f1c203804c8013 0x1f44ea8d570aea))) (q (q (w 0x134c48b8655024a 0x112c0898c770622 0x5400086d513de 0x24c48d8245000e) (w 0x143c230400f923e 0x1cec416843d0992 0x3c4928b1d0e7a 0x24743788001123e)) (q (w 0x2f4a007c8c3000e 0x30e42258da90aea 0x4e00080c1002a 0x153c087812509f5) (w 0x4c492873d0082 0x246c00088c3001e 0x49467e8916801f 0x1b40208013821e)))) (q (q (q (w 0x4004891b001e 0x20c2de8d088013 0x2600488ee801f 0x285c3168af70809) (w 0x2f45f784971982 0x1b5483c82391a9a 0x6e0008015003e 0x1a400a809f1cc1)) (q (w 0x1c00d80090126 0xc4028401b802e 0x112c05c80030ae2 0xe00a800113de) (w 0x1bc40018019123d 0xe00380090036 0x36a405c85711bad 0x5403389ef0896))) (q (q (w 0x27b200cc0010182 0xbac02081f50cfe 0x2464492891b0472 0x2e8400a81590126) (w 0x406080030032 0x6c02a80090036 0x1952001c8d711de 0x247c09f8001026e)) (q (w 0x88c60c40099246 0x15fc2c08071137e 0x2ba473d81f9119e 0x28442a7896500ee) (w 0x5426189151812 0x1e543ad891f1232 0x398409283288033 0x270c5068019122e))))))) (q (q (q (q (q (w 0xc00480031246 0x401200cc8ef0e2a 0x24730802f00be 0xc00c88ef0126) (w 0x2bc5f88c728013 0x44200cc0010152 0x4dc077849d021e 0x13dc00c8c070d72)) (q (w 0x127200cc0930002 0x131c00dc915008e 0x6604980191232 0x6a00fc923027e) (w 0x155c00f89190076 0x248c00c8917024a 0x23bc00480030126 0x2aac3fe80128013))) (q (q (w 0x1e543ad8001093a 0x58c60440198126 0xc02280150032 0x6c48c401991de) (w 0xc049801f9246 0x153c80240258032 0x2400c80251812 0x248c2ab9004804b)) (q (w 0xc01289170057 0x2647780090032 0x44200cc9eb16c5 0x64087801300de) (w 0xc4400084f70126 0x15c6468ada8027 0x246c1228013122a 0x427b80150126)))) (q (q (q (w 0x45a680fd135e 0x1044a440138012 0x4c48b8125035e 0x4e47780030012) (w 0x38448b803d11dd 0xc00380010026 0x28ac2af8d3a8027 0x247c2408b2b099a)) (q (w 0x48448b826705f6 0x127c439810f024a 0x91400d84790082 0x4491891b1232) (w 0x240038093002a 0x23bc38a80130006 0x6347d289f88033 0x43c17d82eb0902))) (q (q (w 0x1042af8563122e 0x2464802802b003e 0x449189251236 0xc0048093002a) (w 0x235c47780130032 0x37a46b24003811a 0x8c000800f0106 0x12ac04c84868013)) (q (w 0x5c7308027001a 0x45608e63002a 0x247a006c0930006 0xa435b86bd0832) (w 0x441b789150622 0x3448d8103048a 0x2494092891d0046 0x11e443989e30f52))))) (q (q (q (q (w 0x24c0008ac10012 0xc27788ef000e 0x23c1c0907c801b 0x10c5d889bd0296) (w 0x1afc35b83110172 0x247c730873b1f0a 0x8c1048015002e 0x11e43d48e63123a)) (q (w 0x3448c85a309de 0x2b044778009124a 0x3e00180070002 0x3e407f88eb0b99) (w 0x1af45bd8d2f0d7e 0x9141b783110d6e 0x3448c800f1236 0x2449284790f52))) (q (q (w 0x2b040118209002a 0x49400080931cc6 0x235c00188ef09de 0x31145fb847c8013) (w 0x33fc03280710016 0x20c2de810701a6 0x2b040368e63000e 0x2c62005c0010006)) (q (w 0x91404a400d8002 0x32007c91b0d7a 0x397426980c90b6e 0x278c00489230aae) (w 0x2b0427788ef08f2 0x3982005c0030016 0x2c4118407000a 0x13bc00380930aae)))) (q (q (q (w 0xc004892311de 0x846d2835a800b 0x23bc731800500ce 0x3c00080031582) (w 0x248c2ab8e5d09a6 0x278c3d481250012 0x13bc477809308f2 0x32000c0010006)) (q (w 0x246400e8bc30806 0x208c20380010016 0x248c2ab8e5d09a6 0x1c23c89e30012) (w 0x235c00188ef09de 0x9d011a 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h48 h55 h59 h61 h95 h96 h97 h112 h113
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u95 Z758 95),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,(R u82 Z1010 82),Z1905,Z2799⟩,⟨⟨Z489,(R (R Z4050 u32 32) u96 96),Z489,Z489⟩,Z1212,(R Z2112 u97 97),Z3111⟩,⟨Z624,Z1394,Z2285,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,Z808,Z1779,(R Z2670 u50 50)⟩,⟨⟨Z341,Z3917,Z341,Z341⟩,Z1059,(R u40 Z1959 40),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z529,(R (R Z4076 u32 32) u96 96),Z529,Z529⟩,Z1254,(R u98 Z2157 98),(R Z3201 u61 61)⟩,⟨Z651,(R Z1442 u96 96),(R u48 Z2331 48),Z3559⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3805,(R u1 Z195 1),(R u1 Z195 1)⟩,Z926,(R u40 (R u34 Z1812 34) 40),Z2700⟩,⟨⟨Z380,Z3945,Z380,Z380⟩,(R u82 Z1109 82),(R u40 Z2018 40),Z2966⟩,⟨⟨Z556,Z4132,Z556,Z556⟩,(R u18 Z1290 18),Z2205,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z670,(R u95 Z1485 95),Z2375,Z3596⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3841,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z967 u81 81),(R Z1875 u33 33),Z2761⟩,⟨⟨(R u1 Z421 1),Z3976,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1157 95),Z2080,Z3003⟩,⟨Z598,Z1341,(R u48 Z2236 48),Z3385⟩,⟨Z718,Z1545,(R u48 (R u40 Z2446 40) 48),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,Z777,Z1751,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z319,Z3884,Z319,Z319⟩,Z1023,(R u40 (R u34 Z1916 34) 40),(R Z2805 u114 114)⟩,⟨⟨Z498,Z4059,Z498,Z498⟩,Z1224,(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z631,Z1403,(R Z2302 u61 61),Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z828 u96 96) u112 112),Z1790,Z2679⟩,⟨⟨Z345,Z3924,Z345,Z345⟩,(R Z1071 u81 81),(R Z1984 u55 55),Z2932⟩,⟨⟨Z536,Z4104,Z536,Z536⟩,Z1265,(R u98 Z2163 98),Z3223⟩,⟨Z656,Z1455,Z2339,Z3575⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3810,(R u1 Z211 1),(R u1 Z211 1)⟩,Z937,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z391,Z3955,Z391,Z391⟩,(R u82 Z1119 82),(R u48 (R u40 Z2025 40) 48),Z2972⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3319⟩,⟨Z694,Z1506,(R Z2379 u112 112),Z3613⟩⟩,⟨⟨⟨Z277,Z3848,Z277,Z277⟩,(R u18 Z972 18),Z1882,Z2773⟩,⟨⟨(R u65 Z434 65),(R (R Z4019 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u95 Z1163 95),(R Z2089 u33 33),(R Z3013 u114 114)⟩,⟨Z609,(R (R Z1363 u31 31) u59 59),Z2252,Z3456⟩,⟨Z722,(R u127 (R u95 Z1592 95) 127),(R u48 (R u40 Z2453 40) 48),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3747,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u48 Z784 48),Z1764,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z329,Z3897,Z329,Z329⟩,Z1037,(R u98 Z1936 98),(R u40 Z2875 40)⟩,⟨⟨Z513,Z4063,Z513,Z513⟩,Z1235,(R u34 Z2134 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z637,Z1423,Z2320,Z3517⟩⟩,⟨⟨⟨Z173,Z3791,Z173,Z173⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1795 u97 97),Z2683⟩,⟨⟨Z350,Z3930,Z350,Z350⟩,(R u18 Z1077 18),(R (R Z2007 u104 104) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z543,Z4112,Z543,Z543⟩,Z1274,Z2179,(R (R Z3227 u125 125) u128 128)⟩,⟨Z660,(R (R Z1471 u31 31) u61 61),(R u48 Z2345 48),Z3582⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,Z951,(R Z1850 u104 104),(R (R Z2749 u113 113) u119 119)⟩,⟨⟨(R Z403 u104 104),Z3960,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1129,(R u48 (R u40 Z2031 40) 48),(R Z2990 u50 50)⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,(R u82 Z1322 82),(R u48 Z2224 48),Z3325⟩,⟨Z703,Z1510,(R u63 (R u48 Z2390 48) 63),Z3635⟩⟩,⟨⟨⟨Z288,Z3860,Z288,Z288⟩,(R u18 Z985 18),Z1892,Z2782⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1178 u119 119),Z2096,Z3071⟩,⟨Z615,(R u95 Z1368 95),Z2259,Z3464⟩,⟨Z726,(R u127 (R u95 Z1598 95) 127),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u48 Z795 48),(R Z1769 u33 33),Z2654⟩,⟨⟨Z333,Z3906,Z333,Z333⟩,(R Z1048 u17 17),(R u98 Z1949 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z522,(R (R Z4069 u32 32) u96 96),Z522,Z522⟩,Z1245,(R u98 Z2148 98),Z3196⟩,⟨Z646,Z1430,(R (R Z2326 u111 111) u125 125),Z3540⟩⟩,⟨⟨⟨Z186,Z3799,Z186,Z186⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1801 34),Z2693⟩,⟨⟨Z361,Z3937,Z361,Z361⟩,(R u18 Z1089 18),(R u48 (R u40 Z2013 40) 48),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z547,Z4127,Z547,Z547⟩,(R Z1283 u81 81),(R Z2195 u59 59),(R u63 Z3265 63)⟩,⟨Z666,(R u95 Z1476 95),Z2363,Z3591⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3835,(R u65 Z232 65),(R u65 Z232 65)⟩,Z963,Z1866,Z2753⟩,⟨⟨(R u1 Z408 1),Z3969,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1151 u31 31) u55 55),Z2070,Z2995⟩,⟨Z593,(R u82 Z1329 82),(R u48 Z2230 48),Z3335⟩,⟨Z712,Z1533,(R u63 Z2398 63),Z3642⟩⟩,⟨⟨⟨Z308,Z3868,Z308,Z308⟩,(R u82 Z1000 82),(R Z1899 u97 97),Z2789⟩,⟨⟨(R u65 Z450 65),Z4045,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1192,Z2103,(R Z3092 u59 59)⟩,⟨Z619,(R u95 Z1379 95),(R Z2271 u112 112),Z3470⟩,⟨(R Z748 u31 31),(R u34 Z1720 34),Z2598,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3735,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u95 Z764 95),(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z316,Z3881,Z316,Z316⟩,(R u82 Z1011 82),(R u40 (R u34 Z1906 34) 40),(R Z2801 u114 114)⟩,⟨⟨Z491,Z4053,Z491,Z491⟩,Z1214,(R Z2114 u97 97),Z3112⟩,⟨Z626,Z1397,(R Z2297 u61 61),Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,Z814,Z1780,(R Z2671 u50 50)⟩,⟨⟨Z342,Z3918,Z342,Z342⟩,Z1065,(R u40 Z1962 40),Z2912⟩,⟨⟨Z530,(R (R Z4077 u32 32) u96 96),Z530,Z530⟩,(R Z1256 u17 17),(R u98 Z2158 98),Z3220⟩,⟨Z652,Z1447,(R u48 Z2332 48),Z3560⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3806,(R u1 Z205 1),(R u1 Z205 1)⟩,Z934,(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z382,(R (R Z3946 u32 32) u96 96),Z382,Z382⟩,(R u82 Z1113 82),(R u48 (R u40 Z2019 40) 48),Z2968⟩,⟨⟨Z557,Z4153,Z557,Z557⟩,(R u18 Z1293 18),Z2211,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z671,(R u95 Z1487 95),(R Z2376 u112 112),Z3598⟩⟩,⟨⟨⟨Z244,Z3842,Z244,Z244⟩,(R Z969 u81 81),(R Z1877 u33 33),Z2762⟩,⟨⟨(R u1 Z423 1),Z3977,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1158,Z2083,Z3004⟩,⟨Z599,Z1344,(R u48 Z2240 48),Z3427⟩,⟨Z719,Z1546,(R u48 Z2448 48),Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3741,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z778,Z1752,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z320,Z3885,Z320,Z320⟩,Z1025,(R u40 (R u34 Z1917 34) 40),Z2859⟩,⟨⟨(R Z509 u66 66),Z4060,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1227,(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z632,Z1404,Z2307,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3786,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z829 u96 96) u112 112),Z1791,Z2680⟩,⟨⟨Z346,(R (R Z3925 u32 32) u96 96),Z346,Z346⟩,(R Z1072 u81 81),Z1997,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z539,Z4108,Z539,Z539⟩,Z1267,Z2166,(R (R Z3224 u125 125) u128 128)⟩,⟨Z657,Z1464,(R u48 Z2341 48),Z3577⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3813,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z940 u17 17),(R u98 Z1839 98),Z2736⟩,⟨⟨Z400,Z3956,Z400,Z400⟩,(R u82 Z1120 82),(R u48 (R u40 Z2026 40) 48),Z2977⟩,⟨⟨Z564,Z4157,Z564,Z564⟩,(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3321⟩,⟨Z695,Z1507,(R Z2381 u112 112),Z3620⟩⟩,⟨⟨⟨Z281,Z3849,Z281,Z281⟩,(R u18 Z974 18),Z1886,(R Z2776 u50 50)⟩,⟨⟨(R u65 Z437 65),Z4033,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1166 95),Z2091,(R Z3015 u114 114)⟩,⟨Z612,(R (R Z1364 u31 31) u59 59),Z2253,Z3460⟩,⟨Z723,(R u127 (R u95 Z1594 95) 127),(R u48 Z2458 48),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u48 Z786 48),Z1765,Z2647⟩,⟨⟨Z330,Z3901,Z330,Z330⟩,Z1038,(R u98 Z1937 98),(R u40 Z2878 40)⟩,⟨⟨Z517,Z4064,Z517,Z517⟩,Z1236,(R u34 Z2135 34),(R Z3123 u128 128)⟩,⟨Z638,Z1424,(R (R Z2323 u111 111) u125 125),Z3524⟩⟩,⟨⟨⟨Z175,Z3792,Z175,Z175⟩,(R u82 Z906 82),(R Z1796 u97 97),Z2690⟩,⟨⟨Z351,Z3934,Z351,Z351⟩,(R u18 Z1081 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2948⟩,⟨⟨Z544,Z4113,Z544,Z544⟩,Z1277,Z2185,(R Z3228 u125 125)⟩,⟨Z663,(R (R Z1473 u31 31) u61 61),Z2354,Z3585⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,Z952,Z1852,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z404 u104 104),Z3964,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1132,Z2064,(R Z2991 u50 50)⟩,⟨⟨Z584,Z4164,Z584,Z584⟩,(R u82 Z1323 82),Z2226,Z3327⟩,⟨Z704,Z1519,(R u63 (R u48 Z2392 48) 63),Z3637⟩⟩,⟨⟨⟨Z293,Z3861,Z293,Z293⟩,(R u82 Z997 82),Z1893,Z2783⟩,⟨⟨(R u65 Z446 65),Z4039,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,Z2097,Z3086⟩,⟨Z616,Z1370,Z2265,Z3465⟩,⟨Z729,(R u127 (R u95 Z1599 95) 127),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z798 u32 32),(R Z1770 u33 33),Z2655⟩,⟨⟨Z334,Z3912,Z334,Z334⟩,Z1053,(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z524,(R (R Z4073 u32 32) u96 96),Z524,Z524⟩,Z1247,(R u98 Z2151 98),(R Z3198 u61 61)⟩,⟨Z647,Z1436,(R (R Z2328 u111 111) u125 125),Z3543⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3800,(R Z190 u66 66),(R Z190 u66 66)⟩,Z917,(R u34 Z1802 34),(R Z2696 u114 114)⟩,⟨⟨(R u40 Z362 40),Z3938,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u18 Z1094 18),(R u40 Z2014 40),(R (R Z2962 u113 113) u123 123)⟩,⟨⟨Z548,Z4128,Z548,Z548⟩,(R Z1285 u81 81),(R Z2196 u59 59),(R u63 Z3266 63)⟩,⟨Z667,Z1478,Z2364,Z3593⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3837,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z964 u81 81),Z1867,Z2755⟩,⟨⟨(R u1 Z411 1),Z3970,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1153 u31 31) u55 55),Z2074,Z2997⟩,⟨Z594,(R u82 Z1331 82),Z2231,Z3337⟩,⟨Z713,Z1534,(R u63 Z2399 63),Z3644⟩⟩,⟨⟨⟨Z309,Z3873,Z309,Z309⟩,(R u82 Z1007 82),(R Z1900 u97 97),Z2793⟩,⟨⟨(R u65 Z452 65),Z4046,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1203 u32 32),Z2106,(R Z3093 u59 59)⟩,⟨Z620,Z1381,(R Z2275 u112 112),Z3471⟩,⟨(R Z749 u31 31),(R u34 Z1723 34),Z2604,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u95 Z767 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630⟩,⟨⟨Z317,Z3882,Z317,Z317⟩,(R u82 Z1012 82),(R u34 Z1910 34),(R Z2802 u114 114)⟩,⟨⟨Z492,Z4054,Z492,Z492⟩,Z1215,(R Z2115 u97 97),Z3113⟩,⟨Z628,Z1398,(R Z2299 u61 61),Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z826 u96 96) u112 112),Z1781,(R Z2673 u50 50)⟩,⟨⟨Z343,Z3919,Z343,Z343⟩,Z1069,(R u40 Z1965 40),Z2921⟩,⟨⟨Z531,(R (R Z4078 u32 32) u96 96),Z531,Z531⟩,(R Z1259 u17 17),(R u98 Z2160 98),Z3221⟩,⟨Z653,Z1452,(R u48 Z2333 48),Z3572⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3808,(R u1 Z206 1),(R u1 Z206 1)⟩,Z935,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z385,Z3949,Z385,Z385⟩,(R u82 Z1114 82),(R u48 (R u40 Z2020 40) 48),Z2969⟩,⟨⟨Z558,Z4154,Z558,Z558⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3317⟩,⟨Z674,(R Z1498 u125 125),(R Z2377 u112 112),Z3601⟩⟩,⟨⟨⟨Z275,Z3845,Z275,Z275⟩,Z970,Z1880,Z2767⟩,⟨⟨(R u1 Z424 1),Z3979,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u95 Z1160 95),(R Z2086 u33 33),Z3007⟩,⟨Z600,Z1349,(R u48 Z2241 48),Z3439⟩,⟨Z720,(R Z1547 u96 96),(R u48 (R u40 Z2449 40) 48),Z3683⟩⟩⟩,⟨⟨⟨⟨Z88,Z3742,Z88,Z88⟩,Z779,Z1754,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z323,Z3886,Z323,Z323⟩,Z1027,(R u40 (R u34 Z1918 34) 40),(R u40 Z2871 40)⟩,⟨⟨(R Z510 u66 66),Z4061,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1229 u96 96),(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z633,(R Z1415 u32 32),Z2309,Z3505⟩⟩,⟨⟨⟨Z139,Z3787,Z139,Z139⟩,(R u18 Z890 18),Z1792,Z2681⟩,⟨⟨Z347,Z3928,Z347,Z347⟩,(R Z1074 u81 81),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z541,Z4109,Z541,Z541⟩,Z1268,Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨Z658,(R (R Z1469 u31 31) u61 61),(R u48 Z2342 48),Z3578⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3816,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z941 u17 17),(R u98 Z1840 98),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R Z401 u104 104),Z3958,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1121 82),(R u48 (R u40 Z2028 40) 48),Z2978⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3323⟩,⟨Z701,Z1508,(R u63 (R u48 Z2385 48) 63),Z3632⟩⟩,⟨⟨⟨Z282,Z3854,Z282,Z282⟩,(R u18 Z981 18),Z1887,(R Z2779 u50 50)⟩,⟨⟨(R u65 Z440 65),Z4034,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1169 95),Z2093,(R Z3016 u114 114)⟩,⟨Z613,(R (R Z1366 u31 31) u59 59),Z2257,Z3462⟩,⟨Z724,(R u127 (R u95 Z1595 95) 127),Z2499,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u48 Z790 48),Z1766,Z2652⟩,⟨⟨Z331,Z3902,Z331,Z331⟩,Z1039,(R u98 Z1938 98),(R Z2881 u55 55)⟩,⟨⟨Z518,(R (R Z4067 u32 32) u96 96),Z518,Z518⟩,Z1239,(R u34 Z2137 34),Z3177⟩,⟨Z643,Z1428,(R Z2324 u111 111),Z3538⟩⟩,⟨⟨⟨Z184,Z3793,Z184,Z184⟩,(R u82 Z907 82),Z1799,Z2691⟩,⟨⟨Z352,Z3935,Z352,Z352⟩,(R u18 Z1083 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z2959 u113 113) u123 123) u125 125)⟩,⟨⟨Z545,Z4114,Z545,Z545⟩,Z1280,(R Z2191 u59 59),(R Z3229 u128 128)⟩,⟨Z664,(R u95 Z1474 95),Z2361,Z3586⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,Z953,Z1854,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z405 u104 104),Z3965,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1135,Z2065,Z2992⟩,⟨⟨Z588,Z4166,Z588,Z588⟩,(R u82 Z1325 82),(R u48 Z2228 48),Z3328⟩,⟨Z706,(R Z1526 u32 32),(R u63 Z2394 63),Z3639⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3864,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z998 82),Z1894,Z2787⟩,⟨⟨(R u65 Z447 65),Z4040,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1186,Z2100,Z3087⟩,⟨Z617,(R u95 Z1372 95),Z2269,Z3467⟩,⟨Z735,(R (R u95 Z1600 95) u96 96),Z2594,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,Z804,Z1777,Z2656⟩,⟨⟨Z335,Z3913,Z335,Z335⟩,Z1057,(R Z1955 u104 104),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z525,(R (R Z4074 u32 32) u96 96),Z525,Z525⟩,Z1248,(R u98 Z2152 98),(R Z3199 u61 61)⟩,⟨Z648,Z1440,Z2329,Z3547⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3801,(R Z191 u66 66),(R Z191 u66 66)⟩,Z922,(R u40 (R u34 Z1810 34) 40),(R Z2697 u114 114)⟩,⟨⟨(R u40 Z363 40),Z3939,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1103 82),(R u48 (R u40 Z2016 40) 48),(R (R (R Z2964 u113 113) u123 123) u125 125)⟩,⟨⟨Z551,Z4129,Z551,Z551⟩,(R Z1286 u81 81),Z2198,(R u63 (R u48 Z3267 48) 63)⟩,⟨Z668,Z1479,Z2365,Z3594⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3839,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z965 u81 81),Z1868,Z2756⟩,⟨⟨(R u1 Z417 1),Z3971,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1154 u31 31) u55 55),Z2076,Z2998⟩,⟨Z595,(R u82 Z1332 82),Z2233,Z3339⟩,⟨Z715,Z1535,(R u63 Z2401 63),Z3651⟩⟩,⟨⟨⟨Z310,Z3874,Z310,Z310⟩,(R u82 Z1008 82),(R Z1901 u97 97),Z2794⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,(R Z1208 u32 32),Z2109,(R Z3094 u59 59)⟩,⟨Z621,(R u95 Z1384 95),Z2276,Z3473⟩,⟨(R Z750 u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2615 u55 55) u59 59),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z772 u111 111),Z1746,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z318,Z3883,Z318,Z318⟩,Z1021,(R u34 Z1911 34),(R Z2804 u114 114)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1218,Z2117,Z3117⟩,⟨Z630,Z1402,(R Z2300 u61 61),Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z827 u96 96) u112 112),Z1789,Z2678⟩,⟨⟨Z344,Z3923,Z344,Z344⟩,(R Z1070 u81 81),Z1971,Z2922⟩,⟨⟨Z532,Z4103,Z532,Z532⟩,(R Z1260 u17 17),(R u98 Z2161 98),Z3222⟩,⟨Z654,Z1453,Z2337,Z3574⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3809,(R u1 Z207 1),(R u1 Z207 1)⟩,Z936,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z387,Z3951,Z387,Z387⟩,(R u82 Z1115 82),(R u40 Z2021 40),Z2971⟩,⟨⟨Z559,Z4155,Z559,Z559⟩,(R u18 Z1299 18),(R Z2218 u111 111),Z3318⟩,⟨Z681,Z1500,(R Z2378 u112 112),Z3603⟩⟩,⟨⟨⟨Z276,Z3847,Z276,Z276⟩,(R u18 Z971 18),Z1881,Z2768⟩,⟨⟨(R u1 Z426 1),Z3980,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1161,(R Z2088 u33 33),Z3010⟩,⟨Z606,Z1355,(R u48 Z2242 48),Z3445⟩,⟨Z721,(R Z1548 u96 96),(R u48 (R u40 Z2450 40) 48),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3745,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u48 Z781 48),Z1763,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z328,Z3896,Z328,Z328⟩,Z1032,(R u34 Z1922 34),Z2872⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,(R Z1230 u96 96),(R u34 Z2131 34),(R Z3121 u123 123)⟩,⟨Z634,(R Z1420 u32 32),Z2311,Z3506⟩⟩,⟨⟨⟨Z172,Z3789,Z172,Z172⟩,(R u18 Z891 18),(R Z1794 u97 97),Z2682⟩,⟨⟨Z349,Z3929,Z349,Z349⟩,Z1076,(R (R Z2006 u104 104) u111 111),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z542,Z4110,Z542,Z542⟩,Z1271,Z2174,(R (R Z3226 u125 125) u128 128)⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),(R u48 Z2343 48),Z3579⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,Z950,(R u98 Z1841 98),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R Z402 u104 104),Z3959,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1126,(R u48 (R u40 Z2029 40) 48),(R Z2989 u50 50)⟩,⟨⟨Z571,Z4160,Z571,Z571⟩,(R u82 Z1319 82),Z2223,Z3324⟩,⟨Z702,Z1509,(R u63 (R u48 Z2388 48) 63),Z3633⟩⟩,⟨⟨⟨Z287,Z3858,Z287,Z287⟩,(R u18 Z983 18),Z1888,Z2781⟩,⟨⟨(R u65 Z441 65),(R (R Z4035 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1172 95),Z2094,(R Z3017 u114 114)⟩,⟨Z614,(R (R Z1367 u31 31) u59 59),Z2258,Z3463⟩,⟨Z725,(R u127 (R u95 Z1597 95) 127),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u48 Z792 48),(R Z1768 u33 33),Z2653⟩,⟨⟨Z332,(R (R Z3903 u32 32) u96 96),Z332,Z332⟩,Z1043,(R u98 Z1948 98),Z2898⟩,⟨⟨Z519,(R (R Z4068 u32 32) u96 96),Z519,Z519⟩,Z1242,(R u98 Z2145 98),Z3195⟩,⟨Z645,Z1429,(R (R Z2325 u111 111) u125 125),Z3539⟩⟩,⟨⟨⟨Z185,Z3794,Z185,Z185⟩,(R u82 Z910 82),(R u40 (R u34 Z1800 34) 40),Z2692⟩,⟨⟨Z353,Z3936,Z353,Z353⟩,(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),(R (R (R Z2960 u113 113) u123 123) u125 125)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R Z1282 u81 81),(R Z2193 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z665,(R u95 Z1475 95),Z2362,Z3589⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3830,(R u65 Z231 65),(R u65 Z231 65)⟩,Z962,Z1860,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z406,(R (R Z3966 u32 32) u96 96),Z406,Z406⟩,Z1141,Z2067,Z2994⟩,⟨⟨Z590,Z4167,Z590,Z590⟩,(R u82 Z1328 82),(R u48 Z2229 48),Z3333⟩,⟨Z707,Z1532,(R u63 Z2396 63),Z3641⟩⟩,⟨⟨⟨Z300,Z3866,Z300,Z300⟩,(R u82 Z999 82),Z1898,Z2788⟩,⟨⟨(R u65 Z449 65),Z4044,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1189,Z2102,Z3091⟩,⟨Z618,(R u95 Z1373 95),(R Z2270 u112 112),Z3469⟩,⟨(R Z747 u31 31),(R u34 Z1719 34),Z2597,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,Z805,Z1778,Z2665⟩,⟨⟨Z336,Z3916,Z336,Z336⟩,Z1058,Z1958,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z528,(R (R Z4075 u32 32) u96 96),Z528,Z528⟩,Z1251,(R u98 Z2154 98),(R Z3200 u61 61)⟩,⟨Z650,(R Z1441 u96 96),(R u48 Z2330 48),Z3553⟩⟩,⟨⟨⟨Z194,Z3803,Z194,Z194⟩,Z924,(R u40 (R u34 Z1811 34) 40),(R Z2699 u114 114)⟩,⟨⟨(R u40 Z373 40),Z3940,(R u40 Z373 40),(R u40 Z373 40)⟩,(R u82 Z1107 82),(R u40 Z2017 40),Z2965⟩,⟨⟨Z554,Z4131,Z554,Z554⟩,Z1288,Z2200,(R u63 Z3269 63)⟩,⟨Z669,(R u95 Z1484 95),Z2374,Z3595⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3840,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z966 u81 81),Z1872,Z2757⟩,⟨⟨(R u1 Z420 1),Z3975,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1155 u31 31) u55 55),Z2077,Z3001⟩,⟨Z597,(R u82 Z1334 82),(R u48 Z2235 48),Z3341⟩,⟨Z716,Z1536,(R u63 Z2402 63),Z3661⟩⟩,⟨⟨⟨Z314,Z3875,Z314,Z314⟩,(R u82 Z1009 82),(R Z1903 u97 97),Z2795⟩,⟨⟨Z486,Z4049,Z486,Z486⟩,Z1211,(R Z2111 u97 97),(R Z3096 u59 59)⟩,⟨Z622,(R Z1391 u123 123),Z2283,Z3488⟩,⟨(R u95 Z756 95),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

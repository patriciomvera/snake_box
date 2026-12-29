import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2457481 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351925076026) (lf 90119) (lf 90119)) (lf 15906250925) (lf 133605361361107) (lf 1843393)) (node (node (lf 1237015) (lf 16644874360) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 123709622493337) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 15101305041) (lf 3219847)) (node (lf 8265006124671624773776) (lf 13490512009) (lf 64329148424243) (lf 10603749406))) (node (node (node (lf 221195) (lf 14630469699) (lf 221195) (lf 221195)) (lf 106114751783085) (lf 6241820693) (lf 3244303)) (node (lf 14429708439) (lf 66524816023605) (lf 121510733373595) (lf 3260747)) (node (lf 8117414157133615890572) (lf 35738222010417) (lf 958565) (lf 117657408552976)) (node (lf 1368103) (lf 1679437) (lf 68727597867061) (lf 1687587))) (node (node (node (lf 44533509398537) (lf 16913121404) (lf 44533509398537) (lf 44533509398537)) (lf 102816619602099) (lf 1540279456911474710) (lf 3522847)) (node (lf 119309428007061) (lf 136902151184537) (lf 68725987057741) (lf 3318163)) (node (lf 35736342749201) (lf 680003) (lf 136904835915977) (lf 13825671192)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 66528306077753) (lf 1425509))) (node (node (node (lf 1269911) (lf 136354072559706) (lf 1269911) (lf 1269911)) (lf 7852236853) (lf 53332287348761) (lf 3309875)) (node (lf 10404369013426366930954) (lf 102816283967642) (lf 139103322218653) (lf 3391859)) (node (lf 88521357598865) (lf 127008023060679) (lf 13429788191944442740780) (lf 10469531676)) (node (lf 128655344107691) (lf 114912858284177) (lf 1711436585663037532) (lf 15436529718)))) (node (node (node (node (lf 188423) (lf 117660629778496) (lf 188423) (lf 188423)) (lf 97318524510375) (lf 14698602707) (lf 3195139)) (node (node (lf 30238650327047) (lf 16242229362) (lf 30238650327047) (lf 30238650327047)) (lf 101167352135830) (lf 136903761928345) (lf 3522881)) (node (lf 103914386186381) (lf 106115557138589) (lf 15101206689) (lf 3441021)) (node (lf 417827) (lf 15638143177) (lf 1666395090623021106) (lf 123155906297886))) (node (node (node (lf 5033385995) (lf 16241279043) (lf 5033385995) (lf 5033385995)) (lf 106114751783057) (lf 16443416787) (lf 3375385)) (node (lf 48930482233367) (lf 106115288719541) (lf 120960977551514) (lf 3359063)) (node (lf 87971601793174) (lf 1441187618644951072) (lf 2007269) (lf 15436218384)) (node (lf 127005875314855) (lf 5436448781) (lf 139104933028083) (lf 1916963))) (node (node (node (lf 114910844559497) (lf 15369683030) (lf 114910844559497) (lf 114910844559497)) (lf 133603213615283) (lf 119311441649815) (lf 3260709)) (node (lf 7969822190145161576596) (lf 9150449853405299277976) (lf 123709890977997) (lf 3490145)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 130307900334251) (lf 15369175064)) (node (lf 15637815465) (lf 13960339658) (lf 1693419988130267192) (lf 16241770610))) (node (node (node (lf 1728667) (lf 15436873824) (lf 1728667) (lf 1728667)) (lf 12685090997) (lf 66526963769417) (lf 3424567)) (node (lf 12550643867) (lf 35738222026781) (lf 9298154428528259072156) (lf 3539315)) (node (lf 123705863954577) (lf 126458200129735) (lf 1135037413527748780) (lf 123155772080156)) (node (lf 3020251149) (lf 1008921229322191048) (lf 16980549869) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 15369502784) (lf 4764917767) (lf 4764917767)) (lf 11812593830) (lf 1744981) (lf 3318163)) (node (node (lf 10256777031044749778950) (lf 16644915320) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 35737953558581) (lf 9150593986187708924056) (lf 3260741)) (node (lf 103914386137229) (lf 139100905971869) (lf 13060808269526108487714) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 1486229663507824650) (lf 134156727894194) (lf 15704768542))) (node (node (node (lf 112710479126669) (lf 14631419994) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 14564368533) (lf 3375389)) (node (lf 84122774184073) (lf 106115288719513) (lf 53332555817037) (lf 3539287)) (node (lf 1318945) (lf 12953559217) (lf 127008828350631) (lf 138548129792016)) (node (lf 126456052383911) (lf 15906480331) (lf 139104664576181) (lf 12215238710))) (node (node (node (lf 936845489248239752) (lf 136353804124246) (lf 936845489248239752) (lf 936845489248239752)) (lf 16308953267) (lf 118761685926038) (lf 3211559)) (node (lf 1269787) (lf 1414163272303001626) (lf 121510733455517) (lf 3260771)) (node (lf 35736342700049) (lf 1745101) (lf 129758144512170) (lf 136349643374616)) (node (lf 1400875) (lf 6510223437) (lf 16712114393) (lf 105565330604086))) (node (node (node (lf 1243039680132481045) (lf 138553498501216) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 16443220149) (lf 136903762043093) (lf 3277113)) (node (lf 14698143899) (lf 68723570860061) (lf 53332555800609) (lf 3252619)) (node (lf 123705863938201) (lf 5973352521) (lf 860241) (lf 133051376877596)) (node (lf 7315267629) (lf 63227757764691) (lf 16980484285) (lf 117660227125306)))) (node (node (node (node (lf 109962438246537) (lf 136352327729216) (lf 109962438246537) (lf 109962438246537)) (lf 4362477613) (lf 6241853525) (lf 3482023)) (node (node (lf 100615985504407) (lf 138555109113976) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023607) (lf 1558296054712647706) (lf 3211591)) (node (lf 8117288054694580748428) (lf 9298023808194401632412) (lf 133056612303075) (lf 100065222246416)) (node (lf 1482925) (lf 129207314800843) (lf 68727597867123) (lf 1425443))) (node (node (node (lf 2080514059) (lf 1884366) (lf 2080514059) (lf 2080514059)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3359007)) (node (lf 119307280507017) (lf 136901614297241) (lf 68725718605901) (lf 3440987)) (node (lf 53328528793629) (lf 12953460897) (lf 127008761233574) (lf 100065759117336)) (node (lf 7046897705) (lf 14027432077) (lf 9298262528114529304756) (lf 1687726))) (node (node (node (lf 1237141) (lf 15369715802) (lf 1237141) (lf 1237141)) (lf 7852171315) (lf 53332287348821) (lf 3309867)) (node (lf 32437673615371) (lf 102816351084699) (lf 139103322218709) (lf 3285391)) (node (lf 88521357631641) (lf 1630279) (lf 1941613) (lf 11678220316)) (node (lf 129205167038635) (lf 6510223377) (lf 136904835801273) (lf 119858981978166))) (node (node (node (lf 14295441557) (lf 1917157) (lf 14295441557) (lf 14295441557)) (lf 1396146674501828646) (lf 123709622509721) (lf 3506491)) (node (lf 1286173) (lf 106115557187765) (lf 1585320401323098144) (lf 3449251)) (node (lf 106113677861009) (lf 7047028745) (lf 7315529777) (lf 11678236702)) (node (lf 11611234445) (lf 12470512453668838203458) (lf 2072801) (lf 15369453626))))) (node (node (node (node (node (lf 1161964990027087878) (lf 138550948364346) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 15906349229) (lf 14698586323) (lf 138555109933248)) (node (node (lf 30238650343447) (lf 16912449637) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 136903762026649) (lf 3440961)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 15101304993) (lf 3375485)) (node (lf 8265006124671490523280) (lf 14564335817) (lf 1666395641519816786) (lf 13825720350))) (node (node (node (lf 352267) (lf 15033172035) (lf 352267) (lf 352267)) (lf 97318524526737) (lf 7852433429) (lf 3178773)) (node (lf 14429905047) (lf 66524816023593) (lf 120410684874907) (lf 3342667)) (node (lf 1302559) (lf 1441187618913452080) (lf 1876195) (lf 119856431841296)) (node (lf 1324080283297005574) (lf 5436448843) (lf 112434528969722038816768052) (lf 14362001443))) (node (node (node (lf 97316510998665) (lf 119861129461846) (lf 97316510998665) (lf 97316510998665)) (lf 12282405043) (lf 1540279456911376406) (lf 3178789)) (node (lf 119309428007049) (lf 136901614182553) (lf 68725987057693) (lf 3375457)) (node (lf 53328528793617) (lf 811075) (lf 136904835915945) (lf 117657945423896)) (node (lf 15637749927) (lf 114912858300615) (lf 66528305946681) (lf 1876142))) (node (node (node (lf 1466519) (lf 138553095848026) (lf 1466519) (lf 1466519)) (lf 12416622771) (lf 66526426882121) (lf 3326259)) (node (lf 10671595675) (lf 1548349) (lf 139103053717661) (lf 3424627)) (node (lf 106113677910169) (lf 127008023109831) (lf 139104127639757) (lf 13825703964)) (node (lf 1417261) (lf 123709085573265) (lf 1711436585663037500) (lf 15704965174)))) (node (node (node (node (lf 319495) (lf 119859653066816) (lf 319495) (lf 319495)) (lf 96768768688294) (lf 16309215443) (lf 3227907)) (node (node (lf 47830836371463) (lf 16644882552) (lf 47830836371463) (lf 47830836371463)) (lf 101167352037526) (lf 9150593986187843240136) (lf 3547567)) (node (lf 121506572230797) (lf 106115557073053) (lf 1013430876934635680) (lf 3506557)) (node (lf 811043) (lf 14564270217) (lf 134706483716307) (lf 10604027934))) (node (node (node (lf 5033517067) (lf 16643981379) (lf 5033517067) (lf 5033517067)) (lf 106114751766673) (lf 14295916693) (lf 3490073)) (node (lf 48932092846101) (lf 101717107974297) (lf 120410617757850) (lf 3408215)) (node (lf 10738720922) (lf 11806208974138999439392) (lf 128108608643271) (lf 15704653840)) (node (lf 127005875364007) (lf 7315628109) (lf 136905641320661) (lf 16241279011))) (node (node (node (lf 114910844690577) (lf 15436791894) (lf 114910844690577) (lf 114910844690577)) (lf 16308936883) (lf 118211661586583) (lf 3309861)) (node (lf 7969822186296669536392) (lf 1531963) (lf 139103322218715) (lf 3514795)) (node (lf 35736342732817) (lf 1679561) (lf 130307900137643) (lf 15436283928)) (node (lf 12416524425) (lf 13960339654) (lf 1693419988130136120) (lf 16644423800))) (node (node (node (lf 1728691) (lf 15705309280) (lf 1728691) (lf 1728691)) (lf 12416622741) (lf 66526963769369) (lf 3506487)) (node (lf 14698127515) (lf 68723839311931) (lf 9298167940976408625308) (lf 3277173)) (node (lf 123708011454623) (lf 1646665) (lf 893033) (lf 15369207836)) (node (lf 7315234859) (lf 1008921229187940496) (lf 16980549853) (lf 105565599039546)))) (node (node (node (node (lf 4765048839) (lf 15436611648) (lf 4765048839) (lf 4765048839)) (lf 11745444006) (lf 5973385299) (lf 3326211)) (node (node (lf 10671562903) (lf 16913350780) (lf 10671562903) (lf 10671562903)) (lf 66524279136309) (lf 1794139) (lf 3293509)) (node (lf 121506572181645) (lf 139100905906333) (lf 133606435250403) (lf 85771570872336)) (node (lf 1417385) (lf 120410416455883) (lf 134156727763122) (lf 133051511095326))) (node (node (node (lf 112711552966797) (lf 15034073184) (lf 112711552966797) (lf 112711552966797)) (lf 32439284441139) (lf 16443482325) (lf 3391773)) (node (lf 101715094462613) (lf 136902151184567) (lf 68725987057755) (lf 3342681)) (node (lf 18144022470681) (lf 12953559201) (lf 127558852821190) (lf 85772107743256)) (node (lf 1384489) (lf 13758980237) (lf 134706483601589) (lf 12483674170))) (node (node (node (lf 936845490254913676) (lf 138552827412566) (lf 936845490254913676) (lf 936845490254913676)) (lf 16308986035) (lf 118761685827734) (lf 3309863)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 139103053766861) (lf 3309923)) (node (lf 53328528744465) (lf 1876173) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 1342096881098178570) (lf 53331750395921) (lf 16712114361) (lf 12214362166))) (node (node (node (lf 1243039680132513813) (lf 1884261) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 16443154581) (lf 119311441764505) (lf 3359035)) (node (lf 120409073901723) (lf 68723839311925) (lf 53332287299617) (lf 3375481)) (node (lf 106113677893777) (lf 7047094345) (lf 860209) (lf 136349911810076)) (node (lf 7315365933) (lf 63228026216531) (lf 16980353213) (lf 119859250413626)))) (node (node (node (node (lf 109962438312073) (lf 138551351017536) (lf 109962438312073) (lf 109962438312073)) (lf 3288702993) (lf 7852466261) (lf 3514795)) (node (lf 118208171548823) (lf 66524279136297) (lf 1558296054712582170) (lf 3342663)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 827491) (lf 102264245534736)) (node (lf 1876141) (lf 119860593524939) (lf 66528306159701) (lf 12214255651))) (node (node (node (lf 2080514055) (lf 1917134) (lf 2080514055) (lf 2080514055)) (lf 11289668611578937106466) (lf 1761367) (lf 3408159)) (node (lf 119309428007063) (lf 106115288703129) (lf 51133398229021) (lf 3490139)) (node (lf 18144022437905) (lf 869298094524989600) (lf 1908841) (lf 102264782405656)) (node (lf 7046766601) (lf 15906611405) (lf 9298276040562678857908) (lf 14362722390))) (node (node (node (lf 1269909) (lf 15436824666) (lf 1269909) (lf 1269909)) (lf 4094107701) (lf 66526426882133) (lf 3326251)) (node (lf 50029859659787) (lf 103366643826858) (lf 123709890928797) (lf 3375473)) (node (lf 88521357631633) (lf 1468213065706651654) (lf 8389501005) (lf 100066027552796)) (node (lf 129205167055019) (lf 123709085573325) (lf 1121530463204868280) (lf 123157516910646))) (node (node (node (lf 12147990677) (lf 16241279077) (lf 12147990677) (lf 12147990677)) (lf 1396146674501828630) (lf 136903762043081) (lf 3522875)) (node (lf 51129505521691) (lf 106115557187757) (lf 1585320401323032608) (lf 3506553)) (node (lf 123705863905425) (lf 14027399367) (lf 1657384043480219696) (lf 100066161770526)) (node (lf 15906218155) (lf 120410953392339) (lf 2072769) (lf 15436562490))))) (node (node (node (node (node (lf 73735) (lf 12885450816) (lf 73735) (lf 73735)) (lf 15906218125) (lf 16309199059) (lf 3162371)) (node (node (lf 47830836387863) (lf 16913309820) (lf 47830836387863) (lf 47830836387863)) (lf 828762948696850582) (lf 123709622395033) (lf 3473729)) (node (lf 86322065875085) (lf 139100906021037) (lf 15101272273) (lf 3391869)) (node (lf 319523) (lf 15638077641) (lf 1666395641519816754) (lf 117658348077086))) (node (node (node (lf 614411) (lf 1884227) (lf 614411) (lf 614411)) (lf 106114751783081) (lf 14564368595) (lf 3277077)) (node (lf 118209782210711) (lf 66524816023577) (lf 120960977617098) (lf 3277139)) (node (lf 1288047087694594070) (lf 1441187618913452064) (lf 1908965) (lf 123154966773776)) (node (lf 100617059377319) (lf 6241755211) (lf 112434676543674628493180980) (lf 14630469667))) (node (node (node (lf 114908697043081) (lf 123159664394326) (lf 114908697043081) (lf 114908697043081)) (lf 133602945179827) (lf 1540278906820018198) (lf 3195173)) (node (lf 6789122479188201341064) (lf 9150449853405433594024) (lf 105181121531399715324264476) (lf 3408225)) (node (lf 53330676293663) (lf 630857) (lf 1117020815994978472) (lf 119856968712216)) (node (lf 12416589993) (lf 114363102478534) (lf 66527500640313) (lf 1884334))) (node (node (node (lf 1728663) (lf 15033213024) (lf 1728663) (lf 1728663)) (lf 12685058227) (lf 66526426882073) (lf 3359031)) (node (lf 102815008792731) (lf 35738222026805) (lf 139103053652125) (lf 3473779)) (node (lf 123705863954585) (lf 117661570236615) (lf 139104127639725) (lf 117658213859356)) (node (lf 3288703019) (lf 123709085556881) (lf 1711436585662906428) (lf 133053121708086)))) (node (node (node (node (lf 581639) (lf 123158187999296) (lf 581639) (lf 581639)) (lf 96768768688294) (lf 16309248211) (lf 3260675)) (node (node (lf 47832447049751) (lf 16913318012) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 8265118743802991411352) (lf 3178821)) (node (lf 121508719730843) (lf 139101174472877) (lf 1859683) (lf 3539325)) (node (lf 368681) (lf 15638012041) (lf 134706483716275) (lf 15369224222))) (node (node (node (lf 42333143965709) (lf 16912449603) (lf 42333143965709) (lf 42333143965709)) (lf 106114751733905) (lf 14832836821) (lf 3522841)) (node (lf 84628054252200188107210772) (lf 136901614297269) (lf 1810525) (lf 3424599)) (node (lf 10738720918) (lf 12953559225) (lf 128108608643239) (lf 133050571571216)) (node (lf 100067236446375) (lf 14027432139) (lf 136905641320629) (lf 16643981347))) (node (node (node (lf 792721505079361672) (lf 15705227350) (lf 792721505079361672) (lf 792721505079361672)) (lf 12550856883) (lf 118761685926086) (lf 3326245)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 123709890977949) (lf 3539297)) (node (lf 53328528777233) (lf 1745097) (lf 129207851638955) (lf 15704719384)) (node (lf 15637881001) (lf 13893189830) (lf 1693419987324829752) (lf 16912859260))) (node (node (node (lf 945853788618670228) (lf 133055940280416) (lf 945853788618670228) (lf 945853788618670228)) (lf 16443187381) (lf 103971162662587912732344344) (lf 3522871)) (node (lf 120409073885339) (lf 68723570860085) (lf 1843297) (lf 3309941)) (node (lf 88521223381137) (lf 5436416071) (lf 893009) (lf 15436316700)) (node (lf 4094042157) (lf 1728595) (lf 16980549821) (lf 12482797626)))) (node (node (node (node (lf 92919001391241) (lf 15705047104) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 6241820755) (lf 3350935)) (node (node (lf 12282175639) (lf 136355683172466) (lf 12282175639) (lf 12282175639)) (lf 35737953558569) (lf 51133398278171) (lf 3342661)) (node (lf 121508719730829) (lf 9298023808194401697964) (lf 128658297356515) (lf 86871082516496)) (node (lf 1482921) (lf 129206509478091) (lf 133605831098546) (lf 136350046027806))) (node (node (node (lf 112161729937549) (lf 1687653) (lf 112161729937549) (lf 112161729937549)) (lf 63225610018867) (lf 14832803989) (lf 3490077)) (node (lf 119307817394327) (lf 101717107875993) (lf 53332555816989) (lf 3359067)) (node (lf 18144022470673) (lf 106115288670369) (lf 127558852821158) (lf 86871619387416)) (node (lf 3825541159) (lf 14832771277) (lf 139104664330421) (lf 12886327360))) (node (node (node (lf 936845490254913672) (lf 123159932829786) (lf 936845490254913672) (lf 936845490254913672)) (lf 1482805) (lf 118211594469526) (lf 3326247)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 121510733389981) (lf 3342691)) (node (lf 53330676293657) (lf 1876181) (lf 129758144315562) (lf 86871887822876)) (node (lf 102816082665643) (lf 6510223433) (lf 16712016057) (lf 13825916982))) (node (node (node (lf 10537345173) (lf 1884389) (lf 10537345173) (lf 10537345173)) (lf 9002857885867424759956) (lf 123709622509769) (lf 3391803)) (node (lf 14698373275) (lf 68723839311917) (lf 1585320401323098192) (lf 3408249)) (node (lf 123705863938193) (lf 5436416009) (lf 663601) (lf 138548935098396)) (node (lf 11879686315) (lf 12470404365078758056002) (lf 1139544861982818492) (lf 123157785346106)))) (node (node (node (node (lf 106507) (lf 1687619) (lf 106507) (lf 106507)) (lf 4362477609) (lf 5973385237) (lf 3547567)) (node (lf 118209782161559) (lf 66524279136281) (lf 1558295504352788506) (lf 3162443)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 860261) (lf 105562780467216)) (node (lf 1876149) (lf 128656686547147) (lf 68727329415253) (lf 12482723875))) (node (node (node (lf 148435143573510) (lf 16242032754) (lf 148435143573510) (lf 148435143573510)) (lf 11289920813158069854242) (lf 48934106587159) (lf 3440927)) (node (lf 101715094446217) (lf 136901614280857) (lf 68725718605853) (lf 3539291)) (node (lf 35736342749209) (lf 581699) (lf 8121032777) (lf 105563317338136)) (node (lf 11879653543) (lf 14832738445) (lf 2039929) (lf 14631157850))) (node (node (node (lf 1466517) (lf 15705260122) (lf 1466517) (lf 1466517)) (lf 3825639445) (lf 53332287348809) (lf 3162419)) (node (lf 50031738740763) (lf 103366643826842) (lf 139103322218701) (lf 3457393)) (node (lf 106113677910173) (lf 118211393167559) (lf 8389500973) (lf 102265050841116)) (node (lf 102266259734699) (lf 114912858316945) (lf 2072701) (lf 12214640694))) (node (node (node (lf 99516339658901) (lf 16242221170) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 119311441666201) (lf 3350935)) (node (lf 51129237069845) (lf 106115557187741) (lf 1585320401054597152) (lf 3539321)) (node (lf 123708011454617) (lf 14564270279) (lf 1990771) (lf 102265185058846)) (node (lf 12685025453) (lf 133605092925651) (lf 2040033) (lf 15704997946))))) (node (node (node (node (node (lf 2617319431) (lf 13825998912) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488486540) (lf 133605361377491) (lf 3187075)) (node (node (lf 47832447000599) (lf 1917158) (lf 47832447000599) (lf 47832447000599)) (lf 101167352135846) (lf 136904298930329) (lf 3506497)) (node (lf 103914386186389) (lf 139100906021021) (lf 15101272225) (lf 3416479)) (node (lf 352291) (lf 14027399305) (lf 1666395641519685682) (lf 119857371365406))) (node (node (node (lf 2885902347) (lf 1916995) (lf 2885902347) (lf 2885902347)) (lf 97318524493969) (lf 14832804051) (lf 3326231)) (node (lf 1253401) (lf 94300641436780481642561560) (lf 120960977617050) (lf 3342675)) (node (lf 87971601793174) (lf 1441187618913386528) (lf 1941733) (lf 15369109520)) (node (lf 127005338443943) (lf 6241787981) (lf 112434676557187076642734132) (lf 1884195))) (node (node (node (lf 114910844559501) (lf 14362124374) (lf 114910844559501) (lf 114910844559501)) (lf 12550840499) (lf 119311441748167) (lf 3227941)) (node (lf 7969714099905612644488) (lf 9150418326558640242840) (lf 123709890978005) (lf 3440993)) (node (lf 35736342732825) (lf 696393) (lf 130307900334283) (lf 123155503644696)) (node (lf 11879653513) (lf 114363102478534) (lf 1693419988130267224) (lf 1917102))) (node (node (node (lf 1466523) (lf 15369764960) (lf 1466523) (lf 1466523)) (lf 16443154611) (lf 66526963769429) (lf 3408183)) (node (lf 120407194837147) (lf 35738222026797) (lf 9298167940976811344076) (lf 3506547)) (node (lf 106113677910161) (lf 126457663258823) (lf 130307900154029) (lf 119857237147676)) (node (lf 4094009387) (lf 123709085524113) (lf 1711436585126035516) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 12885729344) (lf 2617434119) (lf 2617434119)) (lf 11812593834) (lf 1089990970954121427) (lf 3293443)) (node (node (lf 47832446984199) (lf 16242262130) (lf 47832446984199) (lf 47832446984199)) (lf 1515577) (lf 9150593986187843141784) (lf 3227973)) (node (lf 121508719763613) (lf 139101174472861) (lf 1594329250314862626) (lf 3383707)) (node (lf 434221) (lf 1663051) (lf 134156727894226) (lf 15436333086))) (node (node (node (lf 95118293082253) (lf 14362984534) (lf 95118293082253) (lf 95118293082253)) (lf 864788446778294416) (lf 16443449557) (lf 3244315)) (node (lf 84628054252200188107210760) (lf 106115288719529) (lf 53332555817045) (lf 3490135)) (node (lf 10671571094) (lf 106115557105825) (lf 128108608413863) (lf 136349106503696)) (node (lf 126455515512999) (lf 14832738507) (lf 139104664576213) (lf 16912449571))) (node (node (node (lf 936836693155217544) (lf 133055269191766) (lf 936836693155217544) (lf 936836693155217544)) (lf 133603213631667) (lf 972895731106496662) (lf 3162407)) (node (lf 7969822190145161560200) (lf 1414163272303001642) (lf 139103053766869) (lf 3162467)) (node (lf 53330676293661) (lf 1876169) (lf 129758144512202) (lf 133051108442136)) (node (lf 15637749897) (lf 1712209) (lf 16712114409) (lf 102266795671606))) (node (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 12685058197) (lf 123709622509781) (lf 3211577)) (node (lf 12550660251) (lf 68723570860077) (lf 53332555800657) (lf 3342709)) (node (lf 106113677893785) (lf 5973286983) (lf 892977) (lf 15704752156)) (node (lf 3288702989) (lf 50033618231379) (lf 16980484317) (lf 13825949754)))) (node (node (node (node (lf 110511187435657) (lf 133053792796736) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 7852433491) (lf 3449251)) (node (node (lf 14429659287) (lf 138554706460786) (lf 14429659287) (lf 14429659287)) (lf 35737953558553) (lf 1558296054712647754) (lf 3162439)) (node (lf 6936696433977169445004) (lf 9298023808194401697948) (lf 133056343867619) (lf 11678122000)) (node (lf 1876137) (lf 129207314784459) (lf 2007157) (lf 138549069316126))) (node (node (node (lf 112161730035853) (lf 1876174) (lf 112161730035853) (lf 112161730035853)) (lf 63225878454323) (lf 16443416725) (lf 3522845)) (node (lf 101715094462601) (lf 136901614297257) (lf 68725718605909) (lf 3391835)) (node (lf 35736342749213) (lf 12953526449) (lf 127558852591782) (lf 11678187544)) (node (lf 3825606697) (lf 15906513101) (lf 9298276040563618513108) (lf 1425475))) (node (node (node (lf 7674638256168252833928) (lf 14630559834) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825639475) (lf 1777753) (lf 3244331)) (node (lf 50031738724379) (lf 103916399583387) (lf 139103053766813) (lf 3309933)) (node (lf 53330676293649) (lf 125358554317000) (lf 129207784521898) (lf 10469269532)) (node (lf 129204361732267) (lf 53331750363153) (lf 16711884985) (lf 117659958689846))) (node (node (node (lf 12147957909) (lf 1917029) (lf 12147957909) (lf 12147957909)) (lf 1499191) (lf 136904298930391) (lf 3440955)) (node (lf 981886983952629915) (lf 68723839311901) (lf 12986944727638820388896) (lf 3424633)) (node (lf 123708011454621) (lf 7047159881) (lf 7315726385) (lf 10603487262)) (node (lf 12684992683) (lf 12470512451469814947906) (lf 2072825) (lf 12483076154)))) (node (node (node (node (lf 2885787659) (lf 14362001475) (lf 2885787659) (lf 2885787659)) (lf 4362477585) (lf 7852499029) (lf 3383707)) (node (lf 12282224791) (lf 35737953542169) (lf 121510733439179) (lf 3244363)) (node (lf 8117414155484147122316) (lf 1581121) (lf 893029) (lf 13825605648)) (node (lf 125356406571176) (lf 128657491853515) (lf 68727329415221) (lf 12885426211))) (node (node (node (lf 1187857) (lf 16644685944) (lf 1187857) (lf 1187857)) (lf 11289920815357093109794) (lf 1540279456911474758) (lf 3490079)) (node (lf 119307280490633) (lf 106115288604825) (lf 68725987057749) (lf 3277149)) (node (lf 53328528793625) (lf 614467) (lf 8121032745) (lf 10201096216)) (node (lf 12416524455) (lf 15906480269) (lf 66528306077785) (lf 15033811040))) (node (node (node (lf 1728661) (lf 133055537627226) (lf 1728661) (lf 1728661)) (lf 7852204085) (lf 66526963769431) (lf 3277107)) (node (lf 50031738707979) (lf 103366643761306) (lf 123709890863261) (lf 3359091)) (node (lf 123705863954589) (lf 127007486189767) (lf 68726792233005) (lf 105563585773596)) (node (lf 128654538801323) (lf 123709085573321) (lf 68727329366109) (lf 15369420854))) (node (node (node (lf 117108525703317) (lf 16643981413) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 136903762043033) (lf 3375425)) (node (lf 51131384569877) (lf 103916399665309) (lf 15101305049) (lf 3187075)) (node (lf 8264866511433774596240) (lf 15638012103) (lf 64329148555315) (lf 105563719991326)) (node (lf 11879686285) (lf 14430150867) (lf 2040001) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158244dc4070899 0x87c3da45618a3e 0xe0c1ab489d8e2e 0xf341e58395113f) (w 0x228e1e783c89143 0x22961e6837b0791 0x18e2453c40b0899 0x22ae33f88a98e1e)) (q (w 0x25c22848ad824a 0xe542a7858b115f 0x14a42d7835d06ae 0x1d2a458c4570bd2) (w 0x1c3c33f48b388d6 0x22de06e8124916b 0x1a2245cc3dd0791 0x22ee19486898c3a))) (q (q (w 0x22ce44588b310d1 0x17e42fb83631162 0x22f637c86f69163 0x22c445348bf8d06) (w 0x3743fa48a788ae 0x230628985329163 0x1132461c3850795 0x11f41ab48a19142)) (q (w 0x231e37c86c6918b 0x172c27e88c98dee 0x13f2466c1451197 0x102c45048cf828a) (w 0x1b0a450c5af0a52 0x1c3c37948d19152 0x235638786c291a7 0x1b0c339c70f0ce5)))) (q (q (q (w 0x1ca246cc2d311af 0xf6438a48db87b2 0x1a4c360864a91bb 0x23861a488df8322) (w 0x1ca446d815709f9 0x1bdc30b86c71172 0x222c3f082990b96 0xe541b185f70b2e)) (q (w 0x238e294835d06ae 0x23962e588bf0651 0x6fc0cf81d7035d 0x28c473c28d0512) (w 0x17a42aa836311c6 0x14a41ae8357072a 0xe542a7858d10d2 0x22841b1835d06ae))) (q (q (w 0x17a42fc8529114e 0x14ca450c5b10b5e 0x212c453c35f1186 0x153c1ca83571142) (w 0x230e29485af0bd2 0xf32469c8d30cc9 0xe6425248e38a9a 0x230c289884a91d3)) (q (w 0xd641e648a19142 0x23ae14782889187 0xe14476c1c30a89 0xd8c29c8533078a) (w 0x14a442688870bee 0x101c25248ef9142 0x23ce1d6889e91e3 0x23de22688f58796))))) (q (q (q (q (w 0x14a447b8363110d 0x23bc450884d0b5e 0x23e61d683ca91df 0x2284426840b11dd) (w 0xd8c47b83cc91df 0x213447785150b16 0x23be2d785291142 0x23de1ee83e106ad)) (q (w 0x192c0cf81e30321 0x1a4c14586110352 0xa8429e83490fc6 0x221c0dc828f0532) (w 0x172c2e383ef0102 0x1aa437b843f0886 0x1b0c363861f0c2e 0xf74395815709fa))) (q (q (w 0xf3c1bd83570742 0x209c3d485970a52 0x6e61ac845f10ee 0x254308c2510511) (w 0xf340dc83c891f7 0x16bc2f584a510ba 0x21ac2fb88910b62 0x4820dcc8ef0bf2)) (q (w 0x5b41ab83b300ea 0x1cac3b7835f0e9a 0xf6425a8887054a 0x1bcc27e84f90b96) (w 0x23f62cb85290d86 0xa3c14c86110fc5 0x23fe298828c8c23 0xca2480c2510b2a)))) (q (q (q (w 0x1bdc30b86830aea 0x240e2cb86110b96 0x185c37b86110b95 0x20448184fd0d8e) (w 0x23f430f86a90886 0x16bc2f685eb0b2e 0x21ac2fb889108be 0xd640dc88ef0bf2)) (q (w 0x1454033859491fb 0x129c1c9835706be 0x2416071812a9207 0x5140a787910ede) (w 0x240c42e88fd0262 0x21ac2d785eb0a52 0x172a47ec1b90bf2 0x184446649039192))) (q (q (w 0x129c07880610f22 0x23361e783ad073e 0x18443a680950fc5 0xf2a308c2a50532) (w 0x165c0dc88fd119a 0x17dc448845f0bd6 0x6e647785f910d6 0x14e40d3834b0a89)) (q (w 0x221c3e3839f0a66 0x1aa421f8359079a 0x18442e586f30c3e 0x117c2cb8529081a) (w 0x17e443585f71122 0x6e42c583ed11de 0x184630d86fa8373 0x84a320c61d0c81)))))) (q (q (q (q (q (w 0x93c14448cd83b6 0x12942c5854e91fb 0x241e2f585e90732 0xd5a484c3cf0795) (w 0x144c2a78395114e 0x242e2f485af0a52 0x53c3c789050ed9 0x13f2486c131028a)) (q (w 0x2434487c3290aea 0x1bdc30b86830d8e 0x94447346f78b96 0xa643a587e1012a) (w 0x21a422f86f7054a 0x17dc2cb85291116 0x239e48585b10bf2 0x514485c08d116d))) (q (q (w 0x244e030812a9223 0x76c3be4915825a 0x24c14449178ef2 0xa9414c874b0fc2) (w 0x246622f86f7051e 0x83c10981bd0361 0x165c48c888a9237 0x24662fc85f710d2)) (q (w 0x1d2c3f080950511 0x172c14782a50532 0x247e0408288923b 0x1bdc09287e1051e) (w 0x1e3c0a280dd1222 0x1bcc30f863910b6 0x21a4445845f123a 0x24643fd85f90bee)))) (q (q (q (w 0x1544289858d05b6 0x23bc2f6859711ce 0x6e60dc89070bd2 0xd5c45385fb1026) (w 0x20542f4854f072a 0x14a42d785fb0372 0xf640a984fc8b1b 0x163428988128bd3)) (q (w 0x6e62fd81b9102a 0xf322c6c0f1094d 0x734143463991ea 0x5140a087248def) (w 0x239e1f183ca914f 0x1972477c1690259 0x8f4321865d8dfe 0xa6413c48f58322))) (q (q (w 0x24661758322920f 0x178a48ec26d0b75 0x19fa490c5a105da 0x5ac09649238ce6) (w 0x1d8c1cc876e924b 0x6ac29a49278ece 0x1c1438386c49253 0x24b618382dc9257)) (q (w 0x1e22497c09b0259 0x187c381493182e2 0x24d636586c89267 0x24e627d89378d0e) (w 0x13ea30bc6170cd1 0x1c1c340466991a2 0x24f6193893b8e0a 0x1b0c49fc70f0d69))))) (q (q (q (q (w 0x250e30d86789283 0x18ec4a2c7070ce9 0x250e4a186ba928f 0x21c24a4c93f0e05) (w 0x24e4193494b89ae 0x189436c8648929b 0xd5a038c0710322 0xd8c1e2464987be)) (q (w 0x19262648648929f 0x137626e84d906ad 0xd5a462c4731189 0x1c3c332495187b6) (w 0x184630885ca92a7 0x19fa4aac8bf0b95 0x256613e895792a6 0x19aa4adc23105a1))) (q (q (w 0x18fc13e895d8c36 0x258637c86ac92bf 0x259622189638c7a 0x1bcc4b3c70f0d51) (w 0x25ae30b863c92d3 0x2142308c6110d5d 0x25b640487d70532 0xd5a4b7c1ab0519)) (q (w 0x117c3f344d389a6 0x1b0a4b8c7db0fae 0x1c1c382497392ce 0x25de30d863e92eb) (w 0x21ba354c8b50d51 0x25e63ed880d0532 0x64433787010c89 0x186c36484fa8cdf)))) (q (q (q (w 0x25ee2fc87e88c37 0xd224bec849033d 0x22140cf497f8d1a 0x64430a864c9303) (w 0xd2412e88de8c2b 0x237e04981288c9b 0x14a42c8498381de 0x261e49b8326930b)) (q (w 0x199a4c4c40908a1 0x9fc168898b928a 0x263e2898550931b 0x1ada4c8c1ab0421) (w 0x265635589938e0e 0x144c2ca49978932 0x266e1b183ca9333 0x84a4cec35d0795))) (q (q (w 0xfcc42d499f8356 0xba43ba49a19112 0xba43b649a385d6 0xba43ff49a58ff6) (w 0xbdc3e649a78ee2 0xbdc44949a98eb2 0x35442a49ab8ede 0x14a42c749ad8ed2)) (q (w 0x159c2a949af8a46 0x11422a9c39503ae 0x26ce23989b187fe 0x26d604a824d0511) (w 0xf341c183ad07d5 0x186436e49b78796 0x1eec22f87ca8c33 0x21c425e88548dbb))))))) (q (q (q (q (q (q (w 0xedc2b449b98ed2 0xd441f549bb8a4e 0x66416349bd869a 0x1be437149bf8326) (w 0x1b7a37cc6770dc7 0x270e33f89c18e1e 0x27160c981990589 0x271e2f2893b0649)) (q (w 0x1c1c33349c985ee 0x1b7a4e6c6e11397 0x38c09446df9266 0x98c13482dc9267) (w 0x1bd64ba86f4939f 0xb424e8c1d5041d 0x18124e9c3251246 0xc32189d58dfe))) (q (q (w 0x166c2e549d78322 0x276e23585ca93b3 0x1b824eec5990f29 0xe2c00c46e18e0e) (w 0x27764ee879693bf 0x181630386050005 0x161a303c37b06d1 0x262c13f49e18b32)) (q (w 0x234c2e649e3859e 0x181c1e449e584fa 0x7d40f04607879a 0xa5c14c875093cf) (w 0x27ae49182d293d3 0x27b63d882990f69 0x19ea4f7c3930799 0xa744ed461d8c3a)))) (q (q (q (w 0x276e050812e8cf7 0x145a4f8c081025d 0x19cc38145178a46 0x27d61cc83cc93e7) (w 0x84a4fbc8c90b99 0x83a4fcc1a103a2 0x262c13c49fb83b6 0x27f6032812e9317)) (q (w 0x16224ffc2990efd 0x133c2694a018472 0x113a501c4a509a7 0x129a227c8c5012e) (w 0x7f41074a0581ea 0x6f41074a0783ee 0x282e11c82d09413 0x1a72506c22d0099))) (q (q (w 0x1664420469d8dfe 0x19262638648941f 0x1732508c3990955 0x68413e4a138a76) (w 0x285e14e8818942b 0x11441ae846f06ad 0xd742294a1988aa 0x101c2554a1b88ea)) (q (w 0x287e1b183cc943b 0x1292510c4c906ad 0xbc43af4a238992 0x289e2168356944b) (w 0x4ba514c5030255 0x6641174a2b81e2 0x11bc23a8356945b 0x272e4e586b6945f))))) (q (q (q (q (w 0xd5a164c1930591 0x131c5104a31884e 0x19d438386aa9467 0x28d62cb85c88ceb) (w 0x254251bc1ad0a69 0x6fc0d743df87be 0x1c0c2f341af8512 0x1a3230fc61f12a3)) (q (w 0x27561a4800313aa 0xa3251cc23313ad 0x1844924a3b849e 0x3c409549258256) (w 0x28fe12782e0947b 0x290642180d70ec9 0x290e3d882970e6d 0x13e228ac5230a29))) (q (q (w 0xf6427e4987930e 0x291e2038450948b 0x129c524c4330b1d 0xe641e24a4b8802) (w 0x293e46884f8949b 0xebc2534a51824a 0x2140924a538956 0x295e127859494ab)) (q (w 0xa2252cc5310a2d 0x1c1c31d4a5b8486 0x12644e5827a94bb 0xb4a4e5c3f30472) (w 0x11dc2284a5f928e 0x298617b832488ef 0xb724aac9550649 0x187c35a4a6381e6)))) (q (q (q (w 0xe0400d461f892e 0x110c4b984fc94cb 0x297652e86b694cf 0x29a606e849b116e) (w 0x1216242848106ad 0x29ae133827105b5 0x492536c8d109f9 0x56c48a4a6f81a6)) (q (w 0x214230896494e3 0xfec1cd4a7394aa 0xd8c22a4a7586ae 0x29e6259849a94ef) (w 0x84a53dc1b90b25 0x17e418e4a099412 0xe3c1e44a7d8c02 0x12644a084f894ff))) (q (q (w 0x7ec4dd83c89503 0x14341c7854f0aae 0x1b9c35b8583093a 0x18ec36587070f8e) (w 0x172231fc0d10c7e 0xa2414783290ae6 0x1bcc37385870462 0x1aec38786cb0cfe)) (q (w 0x72c00c46b78d6a 0x142403f80c70192 0x1d641ef850507c6 0xe3c25e83c9114a) (w 0x1ec435b849d0932 0x49439b8081011a 0x1f2c2cc863f14aa 0x1efc2fc85fd0f9a)))))) (q (q (q (q (q (w 0x18fe06883f30f86 0xe44309867d0d45 0x158c2a746b78006 0x4b2542c3951507) (w 0xe4c45c4a8782c2 0x2a2e12785909513 0x178c179825f0649 0x3940954a8d85e6)) (q (w 0x2a46073812a951f 0x26c5434a9382b6 0x2a5e2d58544952b 0x1aba54cc161024d) (w 0x25ac13d495d92ba 0x1ab446384f89537 0x231e53681248d5b 0x2344b2c9650249))) (q (q (w 0x49e0b1812694db 0x1d6254ec13f0e6d 0x12cc25a87cd060e 0x1a5634a8348953f) (w 0x1cda550c0c90e6d 0x23543324aa3813a 0x235649d85e68ccb 0x1aba552c5fd0f7d)) (q (w 0x2d409546af8d96 0x4c409540b5825e 0x19b6345866c954f 0xf12554c12d0ef1) (w 0x1b72555c359079e 0x1c2c2f34aad8bee 0xb42364c6c90d96 0xf243dc4aaf85e2)))) (q (q (q (w 0x2ace35684429563 0x2a5c29a82510359 0xd442b485130326 0x163c2d785950f86) (w 0x77254bc7c50a26 0x144c2ca855704a6 0xd5c1d885670f8a 0x13ea54bc7c3152e)) (q (w 0x5143bc4ab59282 0x2ae61db83c8956f 0x1cda55dc08d0249 0x1bfc3464abd82f6) (w 0x187a346c3490d9e 0x1b043764abf871e 0x2b061a485a50d26 0x2b0e36389610881))) (q (q (w 0x1cda562c0650511 0x5140aa8779125e 0x159c0cf4ac78262 0x2b2621485ad06ae) (w 0xec42b381dd0aad 0x9142c84acb86ae 0x15c38b4acd8b5a 0x13d427c83d90262)) (q (w 0x178438287070d8a 0x10343de47058966 0x7040de8705159f 0x150c1db83bf0a6a) (w 0x16a456483570f9a 0x15643e185970852 0x6f63e28513152e 0x6f42d4c06b0b21))))) (q (q (q (q (w 0x2a9454b87c50a26 0x11643478348837b 0x1a7c3dd86f108ba 0xa43dc839106c6) (w 0x1c3c35a84970932 0x150c38183a10a66 0x10a456485e106ae 0x15643e087b70b2e)) (q (w 0x12cc3e2851307da 0x1f0c54b85f70f9a 0x16440358a968d1f 0x6f43e285130d1e) (w 0x6f654b8acf154a 0x14e2347c3650a65 0xb7234fc53311da 0x1ac2c885bb04e2))) (q (q (w 0xd5c565856300d2 0x1f143e18513152e 0x6f654b8405037a 0x1de2382c3cf14fd) (w 0x1c3e0508097153a 0x126a476c3950791 0xe5c5114a7f81a2 0x2a5e06e849a9447)) (q (w 0x2a76221897309e9 0x16ea349c6930691 0x2a962c7859504ce 0xc92564c5fb0f69) (w 0x280a565c2a5028e 0x23242e34acf872e 0x1aee36586ba95a3 0x9ea35ac8b50d69)))) (q (q (q (w 0x1fc21c48b5811a 0x2b4e46b82d08873 0x4ba56ac39b0a9d 0xbac1674ad781a2) (w 0x27b41528aa295b3 0x22fc1924aa38f6a 0x2b7626388e895b7 0x28da56fc2fd05b9)) (q (w 0x77412881930a8a 0x1132570c7c304a6 0x16ac5704ae386c6 0x144c2c78595131e) (w 0x1792570c7c5037a 0xe543dc4ae593e6 0x153c3e18ae106ae 0x2b860de87c50a26))) (q (q (w 0x6a573c2a512a9 0x14a42db4ae98382 0x16e629485b88b6f 0x16ea48ec5291239) (w 0x14942a245bb8a52 0x15a629385688a8b 0x74a575c31f1139 0x14842d241d3830e)) (q (w 0xe4619f83908b4b 0x168a2d3c5210b4d 0x62411f45a38a42 0x8f60c4823c847f) (w 0xfe211dc1890475 0xd041fa43f98682 0xfde1a083f687eb 0xd6a0d1c1850345)))))))) (q (q (q (q (q (q (q (w 0x62c287435b867a 0x14460c585108a1f 0x23d24d9c0971365 0xcfc35b48f58312) (w 0x183e30780028d6f 0xa309c6130005 0x182c00146098c12 0xe30680028c17)) (q (w 0x642306c6430321 0x191c0c846438c8a 0x64632581908c8b 0x18ca1a4c6910691) (w 0x1b2c31546338e0e 0x18d636586348c57 0x18da316c68b0c59 0x1bfc36746378d16))) (q (q (w 0x192e37f86968c8f 0x1822327c6ff0c9d 0x1c0432146098e02 0x182e378860a8c87) (w 0x1b42322c6f10c89 0x1b64350468b8db2 0xe36c80028d23 0x183a1a4c6d90691)) (q (w 0x1b04349460f8d82 0x189e33e86268d27 0x196a32ac67d0ca9 0x19f4331465b8cfa) (w 0x184e33e86128cc7 0x1442287c3430a1d 0x146c28745118686 0x144628d85108a1f)))) (q (q (q (w 0x29ca28cc5230a31 0x116c349467d827e 0x1a8621f869788c6 0xd5a360c3590789) (w 0x1a416e46cb880a 0x16ec0cc827103ba 0x17e42fe806b0b22 0x2b843e186cb06a2)) (q (w 0x1f140de8513131e 0x1b4606b8aae8d9f 0x1cdc3bc80dd14a9 0x1b66098817102be) (w 0x2982378c2e90649 0xa9419446ff854a 0x1c1e34483268e03 0x1102330c60f0cc1))) (q (q (w 0x46a4b4c5cb12d2 0x35455d4a7381ca 0x29262138a48955f 0x2bb62c884290b29) (w 0xc9a577c2f50c29 0x1f1a578c89d1352 0x252424d46cf8d9e 0xbc425e80d70bce)) (q (w 0x2bd61d783c895e7 0x173257bc99b0f71 0x164a45fc329117e 0x68429b4af987da) (w 0x2bf61ac8afb8a76 0x1c1a57fc0d10939 0x8c44754b01842a 0xbac07687b291d7))))) (q (q (q (q (w 0x298419287591607 0x26604c80c8960b 0x1102583c9490931 0x11940428499132a) (w 0x15ac2e44b0987e6 0xd6404084449617 0x14343bc869f0252 0x12642c180d101aa)) (q (w 0x1ee2586c7c307e6 0x270458687bb15c6 0x17943818967127e 0x180428187b51352) (w 0x1f2c2cc8759095a 0x10b43e686cf0f92 0x131c3de84db084e 0x1f143e1835709b2))) (q (q (w 0x140e043896889b3 0x179226cc5fd09b1 0x25a617880d7160e 0x259c49f89c11619) (w 0x160424c4b078e06 0xca2586c5e50da2 0xa9404284410d52 0x1ed439b877908ca)) (q (w 0x5dc0b8815f113a 0x1a82354c13102ea 0x143c34f86d306b2 0x35458446a18a1a) (w 0x5a40bd87790e6e 0xbdc58385e4961f 0x1f143e58599097a 0xd642224b078f6a)))) (q (q (q (w 0x2c4e4b38b11879a 0xb8c39b807f0235 0x2c561948327054a 0xe3c28685590a9d) (w 0x25d424b85830bc2 0x19fc340893f1382 0x50431f8b14962f 0xbac07287b28c7f)) (q (w 0x27b258ac327162a 0x1ecc48c828f0132 0x54439b807f151e 0x13b431f8779162a) (w 0x1c5c2fc87cd0f6a 0x266300850b07c6 0x12e42c186a10f89 0x19fc58b89671382))) (q (q (w 0x227458387590132 0x1f0428587b907c6 0x13643e183570f6e 0x1f342cc860107e6) (w 0x1f2c36787c90bf2 0x2c5c44e83268133 0x1d644d484bd161e 0x166404c81310d52)) (q (w 0x18042fc87b50f9a 0x1b3c3e487cb07e6 0x18fe49e85e48133 0x1a862cc84bd05ee) (w 0x1a8249ec1250ef1 0x7ec2b44b078296 0x153c58ac557161f 0x2b8c1e18517162f)))))) (q (q (q (q (q (w 0xa945504b19889a 0x2a863da828f1546 0xb8c3d98a730ef1 0xca419189190282) (w 0x14341b1869e94e7 0x19fc4e085830f8a 0xfb42158aa114e6 0x227458387591632)) (q (w 0x142c3dc83e30e2e 0x1eec26c87c306ae 0x166430087b50132 0x1b3c3e485f90f9a) (w 0x1bfc39b4a738f96 0x2274386817b0d12 0x12f417b86a10bca 0x1a8609885990f6a))) (q (q (w 0x14243dc899b0f89 0x1f1c04c87bb14e6 0x142604384408133 0x2aa237fc231123d) (w 0x259c2208081010a 0xa942cc85cb0de6 0x18042fc87b50f9a 0x120439b84570f96)) (q (w 0x26423787bb07e6 0x1b3c3e487c306ae 0x140e14e85028903 0x26604c85070901) (w 0x10fa240c3990951 0x23a43e345079186 0x247e1cc87c69187 0xd5c3dc84031185)))) (q (q (q (w 0x2643de84d90f86 0x114403084a68133 0xf22539c3fb09b3 0x247c25444a38946) (w 0x2952461c8c30946 0x12f44b4491f8276 0x15742ad88e092d3 0x2a864ba85e291c3)) (q (w 0x2c32554c399162d 0x262586c4bd01ae 0x12f424c40998bfa 0x1c0439b4b1781aa) (w 0x5dc0b887b5113a 0x1ae2380c1750262 0x12dc3494b198dc6 0x1f0c0cf4b1b8da6))) (q (q (w 0x2c7e0a78986963b 0xa3c118828913d9 0x14ec0d085349643 0x2c9604d84509647) (w 0x138e27184e506ad 0x13962a7850d0b11 0x1782593c3ed092d 0x1942264b2992ea)) (q (w 0xd842994b2b88a6 0x2cbe56387b4965b 0x153a598c5131549 0xd842294b338a26) (w 0x2cbe2fd8b2e966b 0x2cde2e6825f0b49 0x2ce62d783fd0b1d 0x14da59bcb370b8d))))) (q (q (q (q (w 0x16c42c84b3b86c2 0x2cfe0a78ac8967b 0x13e25a0c6d30a1d 0x13e25a1c5e51256) (w 0xd345704937926e 0x68a5a2c7c31662 0xd2c2b44b478ca6 0x2ccc2ab81bd03f6)) (q (w 0xdfc29a41bd8a26 0x2b0c27c4b498a72 0x2c7e1748b1e9587 0x2b525a5c2710b75) (w 0x2d362898b33075e 0x9ea334c6690249 0x8c412787b1053a 0x16c41248590969f))) (q (q (w 0x2d4e03a806c96a3 0x288c5aac0690951 0xa225abc4c9072e 0xa8c48c4b5980ce) (w 0x15dc2e44b5b843a 0x2d141c78b2696bb 0x2bc43da4b27837a 0x1d644d48aca95e3)) (q (w 0x2d1617185e49597 0x1d643da814b15e1 0x2b2c55e4af18e2e 0x2af638087b515e2) (w 0x1f0c0de849f1661 0x2b2e2868582893f 0xa1a578c3611655 0x13441ab4b5f849e)))) (q (q (q (w 0xeec5874b6189aa 0x74a587c54f0aae 0x4aa5b1c6450cae 0x1b2427d4b6582b6) (w 0x2d9e26182f10d93 0x26a25b4cb650eb1 0x23ca581c3271606 0x11c41ab48f3884a)) (q (w 0x1504299447b88f6 0x2cb62a08b2c96d7 0x2db6244848306ad 0x227e21683b5113d) (w 0xc925b7cb550949 0x3ac2534b7185d6 0x2dd6175832696e7 0x68a541c3971505))) (q (q (w 0x19c16f46518ca2 0x2145334b7785b6 0x22745ba4b79827e 0x9341464b7b8f6a) (w 0x2dfe098812c96fb 0x2625c0c0150199 0x24f25c1c34d06a2 0xa2a49ec081014a)) (q (w 0x90458e4b858a5a 0x28c14582890352 0xb9c306424183b2 0x17662ec8b84963b) (w 0x2e1612781d905b5 0x12925c3c0830249 0xd5a252c3bb0762 0x93c16e4b89876a))))))) (q (q (q (q (q (q (w 0x16b412485929717 0x1a363468510971b 0x2cb25c7c5a90b1d 0x191c3064b918a26) (w 0xe3c3604b938a22 0x2c361788b0c8d83 0x37406b8b690ef1 0x1b0424b4b6981a2)) (q (w 0x1b064b3893f087e 0xf225cacb0f16dd 0x227c5b74b978732 0x2e6e47683569733) (w 0x122639b84890906 0x23a25cec3630a65 0xe4c5b74b9f884a 0x1ecc1208a429743))) (q (q (w 0x22745bd85550652 0x1a241e283dd076e 0x1f1c3668363072a 0x11fc56384f90f8a) (w 0x115c3dc87c308f6 0xe541ab42418f6a 0x13e40aa84889487 0x115c3e186c10d86)) (q (w 0x1a6c1a2835a8913 0xa41a2c6130d6e 0x10fc24b84990022 0x259c49f8ac78882) (w 0x12241e784f50d86 0x9043dd83f30f8e 0x115c3dc87990f6e 0xf22120c7c90f6a)))) (q (q (q (w 0x1ef43e383991732 0x17fc2eb87cd0482 0x1efc3dc87c30bee 0x122605089b08483) (w 0x2ad24d8c1fb03b9 0xf341c784970e1e 0x2b8c1b183ed08a6 0xe42387c3cf0f7e)) (q (w 0x2dee4bf869d8d3a 0x160c2c482590b4d 0x1a4c37586d30a1e 0x441a24b998692) (w 0xd16014843f0882 0x23a25d1c02f022d 0x14225d2c4330852 0x1c3c4cd450988c2))) (q (q (w 0x9043dc87c50f7a 0x2e9e0148b7a8e1f 0x1ecc14a89b50f61 0xca45ba82f50c2a) (w 0x1cdc30f8a8d0d2a 0x11842b683d10aea 0x1f0427c84fb08ba 0x1af434487990f6e)) (q (w 0x24fc38189930d8a 0x1c5a4dac3f3092e 0x55c3ac877914e2 0x26d4546c14f028a) (w 0xe3c1ca83570822 0x1f0c2a085d51562 0x1f342ff87b50f72 0xa3c2ed49b58bee))))) (q (q (q (q (w 0x15d42cb8ba98652 0x1c0c27d856d0bc2 0x264c49f86890d8a 0xe3c24b8a8d0d7a) (w 0x17fc3da89b51562 0x1f1c1f985f70f9a 0x8c42b484e4936b 0x1ecc16f82dd03b2)) (q (w 0x156c2f382e305d6 0x117422c8b7b0742 0x126406883450052 0x24fc4e08975092e) (w 0x13ec36186c512ce 0x1e643db87c1151a 0x13ea014c3f30f9a 0x125c4c986c5151a))) (q (q (w 0xf3c1f98029071e 0x17fc3da89b50f8e 0x1c3c3dd87c50bee 0x1f2412087bf0f7a) (w 0xd161cc8a1e8053 0x1ee2272c3991729 0x2c0c3e6470f972e 0x15bc19085e6936b)) (q (w 0x26d63e68b05136a 0xf842a0889d1751 0xed42c183570b2e 0x12ac25483ed084e) (w 0x1a244e08975136a 0x13ec36686c30d8a 0x145c546870f079e 0x1f1c1cc84e50a1a)))) (q (q (q (w 0x17dc2ff87b50052 0x1f243df87b90f86 0x2d8425440298482 0x10fc008835a8483) (w 0x15ac2f040118882 0x2b1a387c5990b8e 0xd74595489d87e6 0x2ac62168b9e936b)) (q (w 0x1c3a563c35f0789 0x1b143638975117a 0xfb42834b0389ea 0x25c39b450791d2) (w 0x2c1622b846b08a6 0x2cae2e685730651 0x1ed41f68a771546 0x22f42fd8b2f092e))) (q (q (w 0x1b1c3e68689127e 0x13d458186cd0d86 0xf3c50f838f160a 0x1efc3dc836315ee) (w 0x1f243de80290f96 0x1f143dc83450f8a 0x17ec54687b49547 0x1c0c27c870f0f9a)) (q (w 0xfcc36086c30de6 0x128c2544a8d8f72 0x1792251c39911d2 0x2e5c3de492b9256) (w 0x1eec3dc87c9151a 0x141e1cc8506951b 0x1f3428388a509a5 0x1ef41cc87c31606)))))) (q (q (q (q (q (w 0x1b0c4b3893f113a 0x1edc3cc83cf09ea 0x1eec3e48a8d0f72 0x1f2c3df8aa30dba) (w 0x1e403640298052 0x2a362cc85e48f33 0x13e2551c3850d3d 0xa43e348c99192)) (q (w 0x86410e86148053 0x228a5cac329165f 0x1bd42e34b9f8732 0x2c0c2b685710bc2) (w 0x160413d4b038b32 0x1b061f986c09753 0x227649f89671139 0x2b842a0835f1181))) (q (q (w 0xe643de849707da 0x1ee43e281bd071e 0x2eae361893f0052 0xd7c365c6cb15c1) (w 0xe541e58ae18f86 0x2adc3da4bad837a 0xf3c5d687c4956f 0xa43df8bab09ea)) (q (w 0xf3c4cd4bab8f72 0x1a4c37685a2975b 0x1f2c5d587c68b47 0x2ebe1d78a269757) (w 0x2eae3e585f71755 0x144c4608aa315ed 0x1f1c3dc83630f86 0x17842cb8b8e9547)))) (q (q (q (w 0x1c0c27a856d1763 0x144c4c9893f0d8a 0x2ece3e387cd164e 0x1ef43e383990379) (w 0x2eac2de87b91766 0x2eae3e287bf0052 0x1ee45d9c1b9171d 0x17325dac7c70a26)) (q (w 0x2ed45d54afb95f6 0x1b2a5d5c7c50052 0xe5457088c10a82 0x1ee43e187c7037a) (w 0x106c2d141bd8f96 0x28c22846cb84c2 0x16ac2c74ae18816 0x179c36585e0976f))) (q (q (w 0xa40de87c48d97 0x1b720dec7cb0bee 0x2eac3e285bd1546 0xa60de87bf0052) (w 0x2d120dec3951171 0xe541e24aa38b2e 0x2eae2058450968b 0x9f25dcc8bb0d99)) (q (w 0x2943d8829d15f6 0x29dc04088b70ef2 0xd442454afb86c6 0xbac2f24bbb8696) (w 0x2efe12982e0977b 0x28c25e0c91d0511 0x22743614a31875e 0x2a8c2c9489d89f2))))) (q (q (q (q (w 0x2c9c3e24aa385ba 0x15b42f34b27927e 0x2f1611885889787 0x16425e3c6930dd9) (w 0x22dc3d94bc98462 0x13f25a7c085169e 0xd644844bcb88be 0x23a41cc8b54979b)) (q (w 0x12b43dc87c716ab 0x1efc01484b30f7a 0x259c2834bcf8f9a 0xf3c3df84fd0d86) (w 0x1ee401484ad0946 0x2f4620184a68a0f 0x13f25e9c3ed16e5 0x10345b94bd59212))) (q (q (w 0x2f563618bd497af 0x2bec2fa8a9f0f65 0x1a7c212842f0a8e 0x12b43e183830c72) (w 0x22f4366866d0c82 0xd8c1e687cb0d8e 0x2a7c4628736953f 0xd8c1e683950f86)) (q (w 0x2bee0328ae2953f 0x2a7c5ecc36308a6 0x1eec0148af70bee 0x1efc5e787bd0f72) (w 0x2a7c5d684fc953f 0x1f1c3df87b90f76 0x1a40308a76953f 0x2a7e54f87c495ef)))) (q (q (q (w 0xd8c2fb8b050f95 0x2a7c3dc87c50f7e 0x1a7a54fcbcf0f76 0x1c5a582c5330712) (w 0xa8414c823b16d2 0x243c24e8589148a 0x1a244c986e10d8e 0x4435886ab12c2)) (q (w 0x198c323864b0a1e 0x1edc3e0869512fe 0x204590466387e6 0x22f422085890b9a) (w 0x1b0c36389671382 0x14f434f84fd0a1a 0x1ed4331836b07aa 0x12bc25887c30bf6))) (q (q (w 0xf142fb87cb071e 0x1ef454f83f30f72 0x1efc0148bcf0f92 0x2b4656884fc921f) (w 0x42590c5f7179d 0xa22008c97f0c96 0x1a7c4f6850d178a 0x14f42e6828f0bf6)) (q (w 0x2c843e5801106d6 0x270445e84410102 0x13f436186c712ce 0x1f043e1890f079e) (w 0x12bc2588bcf0f6e 0x2a7c1f987bf0052 0x1ed2008c7bd0f92 0xf241c785fb0cc6))))))))) (q (q (q (q (q (q (q (q (w 0x13f41e783d51732 0x1aac4b086e10d8e 0x1f040088359087e 0x12bc25885dd0f6e) (w 0x2a7c1f987bf0052 0x2f3c3dc87bd0f92 0xdae35786e68023 0x1b72008c0110f89)) (q (w 0x2a7c21d80111642 0xd143dc40118f7e 0x34449e81ac8c97 0xd5a0d6c4a714ee) (w 0x6b41fd866393de 0x198a0d6c3630f86 0x1b0c27e845714e6 0xf3c1c281ad1152))) (q (q (w 0x2e7429c899b0386 0x1f0c1b1864b0a32 0x4401484ad0f7e 0x2ab428341ad8f72) (w 0x1eec5e780110f7e 0xd7c5b54011835a 0x1f1400887c6835b 0xfee1db83568023)) (q (w 0x1f145e78bb50021 0x141e4cd87ba8023 0x1de2325c3f30881 0x17ec3da814514e2) (w 0xa43de84b50eb2 0xa63df8011179e 0x198e38b81571591 0x1efc0088bcf0052)))) (q (q (q (w 0x1b761f9843e8053 0x1d642fd8a93156d 0x445e78029167e 0x443df86630f7e) (w 0xe543e34011979e 0xf241be80990053 0x1ee45c183df11ce 0x2552331c0110f86)) (q (w 0x198c28547bf8b32 0x5d43e18b8307be 0x1f12331c0110f72 0x443dc88e706be) (w 0x24f612982dc921f 0x198c26f890f0131 0x27c09446638022 0x125c4ca8444921f))) (q (q (w 0x28bc014894e93db 0x1f0c3dc8b8307be 0xe5428c40298022 0x27be1a5869f078a) (w 0x1c3c287853d1635 0x25d437985830b8e 0x1b7435589670dc2 0x15f41d089ef06b2)) (q (w 0x2392387c3f30b32 0x121439b8151054a 0x1f1401487bb0e1e 0xf7c3db87c108ae) (w 0x1ed43e187b91706 0x17f43e585990c02 0xf7c1e547c18022 0x1f0c3dc80111706))))) (q (q (q (q (w 0x264472c7c506be 0xf7c3e0850b09be 0x1c5c3e187b91706 0x4430087b515d6) (w 0x239436747c18f7a 0x198c3dc87c10f92 0x141a3e0c7cd0022 0x16642e587c508ca)) (q (w 0x1f0c3dc8b8307be 0x1ed42fe87cb054a 0x2a8a283c0110c02 0xfb43d980d1092a) (w 0x1aa436c891f169e 0x1f24367899d0f76 0x254c4ba88bd0a0e 0x19fc34086831152))) (q (q (w 0x5c438087790e6e 0x1ef43e0813102be 0x1f0c3dc8b8307be 0x1f2c33187170f9a) (w 0x230a283c0110bfa 0x2e0c1ef8507099a 0x141e3e187b90022 0x1eea331c94305a5)) (q (w 0xf7c22b80290d82 0x1f143e187b91706 0x2b2c58740298022 0x13a43dd83af07e6) (w 0x1f14014850b1336 0x17943e387031382 0xf7c3de84bd0d42 0x1d643e187b91706)))) (q (q (q (w 0x141c30087b51352 0x442fe87cb0b32 0xd7c28b40298f9a 0xf1458780990d43) (w 0x1f1c25183990992 0x2e0c1ef857d0052 0xa63e187b90022 0x1f1a04cc49f0f89)) (q (w 0xe241be87c51182 0x4401487c90d9e 0x19fc59387c6878b 0x13a425e850b157a) (w 0x1ee45c183df0f7a 0xd2c3ac87cd0f86 0x1f2c01487c90d9e 0x141c00886010bfa))) (q (q (w 0x26425143c5878a 0x17f43e18b8307be 0xa43e48011078a 0x1132014c7c70f72) (w 0x8c4143409986ba 0x442fc8028878b 0xa657a83568023 0x127e261814d1685)) (q (w 0x1a7a251c0d70931 0x2f0c27d45078a26 0xb8c16f87ce8d3f 0x85410787b08d53) (w 0xa945dc84fc8d83 0x1b6625685e48d9f 0x2ac20e825d00e1 0x40c08081b703de)))))) (q (q (q (q (q (w 0x1a2431b8325064e 0x271a038c2e90d9a 0x8f43f4825704b2 0x25c432f83f30bee) (w 0x104c59283490fae 0x126c24c83a307da 0x1f4c339893f05a2 0x2ae1b884570fba)) (q (w 0x7bc1d4841d0c99 0x7be0818101036e 0x19fc3188325064e 0x1e6c3e980d70156) (w 0x1dea055c3710fba 0x51438c875b14e2 0x1aa211ec157029e 0x114a12ec32716ea))) (q (q (w 0x164c3f2441388f2 0x261a318c597083b 0x1f9a31bc2f70986 0x18c44e3464d854a) (w 0x1aa604d87388c63 0x1fa2380c1db05c1 0x2dd238bc7e70bee 0x1f6239bc4b31272)) (q (w 0x1aa23d9c75b01ce 0x13b43f3897108d6 0x1ee628985568d53 0x1f6a3dec2290421) (w 0x1f0625a84bd12f6 0x179a3e1c5ff0fa1 0x74410747cb85e2 0x1f3630e87b105a6)))) (q (q (q (w 0x1f3c174821501a2 0x59c3e8815b0eb6 0x230e38c8061025a 0x13ec23584c30e2d) (w 0x130c2f3471789fa 0x1f6c2fb87e90af2 0x1d6c3e782e911de 0x4b40b387d102b6)) (q (w 0x230c386871900c2 0x23964fd87b08af3 0x13e42bc846b0fcd 0x3bc46186cd0e2e) (w 0x4c407887d90f82 0x58439c88ef0fb6 0x184096815b0eb6 0x11443eb45798e32))) (q (q (w 0x1f0458f845708c2 0x3bc03487d90f9e 0x1f4447787db01e2 0x1d6c0b0873902ce) (w 0x1c64030812d02b6 0x8543e645798af2 0xba427c8b1f0d9a 0x2ac03884fa8e2f)) (q (w 0x1f3c3e082e90e2e 0x3bc3ad81830fb2 0x1f743cd80e301e2 0x13b42bc803f01a2) (w 0x1eca055c915063e 0x238238bc4c30966 0x1f923d9c53d0a7e 0x1f5c4b88b31113a))))) (q (q (q (q (w 0x1f841e48a1f137a 0x1f4c3ef87e30faa 0x17fc276803f0f36 0x12641f6849b071e) (w 0x24fc06880f10fb2 0x15e41ec84fb0d86 0x1f442fd87e90e2e 0x23545ba403f8156)) (q (w 0x2c1c15286308157 0x19c03481650e72 0x1d6c3e082f7122a 0x1fa42fe87e701c6) (w 0x1f442bc821f0bf2 0x1f6401f87db0c02 0x18043ed403f81e2 0x52c0a687d10c63))) (q (q (w 0x15e401f80e30eb6 0x165c2cc841c807f 0x1f3c178849f083b 0xccc032806305ba) (w 0x1c643f385fb0fd2 0x4ac0ae875b02ce 0x4bc30087db0d52 0x1f5224fc5ff007e)) (q (w 0x10742e545798796 0x1f5c232806500c6 0xcac34188bd025e 0x1ce42fe87e7054a) (w 0x5a438c821f02ca 0x17e43f482f70262 0x57c3ad849f0fa2 0x4bc050803f0256)))) (q (q (q (w 0x16343ec432b807e 0xcac3ed84ad0966 0x107601f812f00ca 0x56c3ad47179566) (w 0xf644f68719096a 0x29ec3f28a6707e6 0xd6409581310102 0x18c032838f0796)) (q (w 0x11841e483990fb2 0xcac3ed80a10fae 0x4bc3f180930e72 0x1c5c3f447cd807e) (w 0x1ce43eb84610f9a 0xf2c1ac80930142 0x4ac098812f0102 0x1c5e19587db007e))) (q (q (w 0x2a8c2cb8bbd0f9d 0x127c3e8803f0b26 0x1f641cc87e28f9b 0x11041ac83f3079a) (w 0x25d43e687e514ce 0x1b0c36287d712ce 0x19403180a1083a 0x4c4097808109fa)) (q (w 0xcac3ed803f0256 0x1f5a20ec717079e 0x24c050873908c2 0x1f6c01f812f083a) (w 0xe643ec441d8656 0x14cc3f2851907e6 0x165c3f083cd0b26 0x17342e583590a76))))))) (q (q (q (q (q (q (w 0x22f41528a670882 0x1b1c39c87d712ce 0x19403180a10d86 0x1f9c35484fd0126) (w 0xf3c20e87e90bee 0x4c409780810e2e 0x127c3e8803f0256 0xfe3ea832b0fb6)) (q (w 0xc92195c0d90c25 0x179220ec2a105e6 0xbcc192849f84be 0xbac4f58b748d53) (w 0xb8c4ba8bc28e2f 0x8f412e82df0d02 0x230e0ed87b08f9b 0x126c06e87cf0f9a))) (q (q (w 0x1f3601f877b0d76 0x2dd412e88c30f9d 0x1f3611e87cd0d0e 0x1f3c34488c304b9) (w 0x1f3427d87370d9a 0x94c3f2425d847a 0xb8417185e50b32 0x230c362897505be)) (q (w 0x29e406e87cf01a2 0x1f64361893f071e 0x1f3601f877b0732 0xb7c17186c1064d) (w 0x1f4436686891186 0x1f343f48a7f0bf6 0x1b0c49f8a970f9e 0x1dec1c783990fb2)))) (q (q (q (w 0x85447246c1807e 0x1fa453c80d104ba 0x1f9c2ff85f70fa2 0x24fc54b87cf0d82) (w 0xe3c01f877b0d86 0x183a12ec3990fb2 0x136c1ab46c181b6 0x12d458f47cd89be)) (q (w 0xb9414f83249187 0xb7c13282e0853f 0x23963ef819e91ab 0x18e249cc5990b05) (w 0xdf41a6899d8fbe 0x12d454049a98faa 0x27be06882d2937b 0x29ce21784250b1d))) (q (q (w 0xb7a53fc54d041d 0x14142bc4a9383b6 0x2a8e2898a72953f 0x1ce24cec99d0fa9) (w 0x9743f3813f0906 0x115c25984f51606 0x9763f08aa30fca 0x83c36682e31601)) (q (w 0x153411e88cf0bea 0x17ec58287d10a8e 0x1ec412e87e90bee 0x267421783cd0fc2) (w 0xf3c22b8a9f0fb6 0x1f543ef8579113e 0x18e212ec03f0ef6 0x151e3ea87df1562))))) (q (q (q (q (w 0x1f8c2a3825d0fb1 0x151e049812e84bb 0x15e62ab85310425 0x50c4cec03f0ef5) (w 0x2ab625984f4953f 0x265e36e83f3132d 0x1afc45b81450989 0xe4435b86910116)) (q (w 0x127416983a50056 0x1f3c3e880dd132e 0x1e6c07c8307061e 0x1ac430e864107e6) (w 0x1fa436e86ab1326 0x15f452c44c585c6 0x122c2e88b8e8d23 0x2bfa35fcaa30a26))) (q (q (w 0x10c41e4811b071e 0xf3c245848f02da 0x13f42fb84c50e32 0x12bc3f4875b148a) (w 0x227425684b30f82 0xfc3bd879b0fa6 0x1b0c355899307e6 0x1afc3f286dd12ce)) (q (w 0x1f5c22b89a909da 0x9741ac87e106c6 0x123e2598b028863 0x17fc2fd87e70fd2) (w 0x1f94218823d0fa2 0x115c3f083630d7e 0x10c6276825d1352 0x261c45c821f0e31)))) (q (q (q (w 0x1f443ad823d05ee 0x17fc25684d50fd2 0x115c2458b6f0bee 0x2ac41ab839909da) (w 0x1f7c4d484310fb2 0x23a45678b0e847b 0x8f41b184470a2e 0x2ac41ab839904ba)) (q (w 0x1f7c4d484310fb2 0x2ccc20684a4847b 0x2ac41ab823d0fc2 0x1f7c21887d90732) (w 0x2a8c5cd423d9352 0x1f8428289a90fbe 0x172a218c23d0fb6 0x12143798739054a))) (q (q (w 0x1f7c36e870f12ce 0xd6422b87dd0fa6 0x1f5c30087d10a0a 0x166412e87e106c6) (w 0x17e43f484310fca 0x8f43ed85fd0fce 0x9745aa87d884bb 0x8f611e87db09fe)) (q (w 0x84a12ec42d1441 0x24aa218c21113ce 0x8f43f144a58b32 0x13160d38534847b) (w 0x4aa11ec23d0fa9 0x39607284d582be 0x125a35fc3ad073d 0x10fa387c4f91282)))))) (q (q (q (q (q (w 0x22e624e87c1932a 0xe6a495c24905b5 0x25062ab85510762 0x29924cbcbc7166d) (w 0x26a60278053038e 0x279e185830911c9 0x288608e805b0241 0x2ace59985131629)) (q (w 0x2ade12485ad0b21 0x83255ec5bf0bc1 0xbe44724ac9834e 0xafc4724acb85f6) (w 0xd7c1ab4acf8576 0x2bfe0a6875495d7 0x18e2580c2390b09 0x6844f24447888e))) (q (q (w 0x279629985390a76 0x2c1e1ab842d094d 0xc724f5c9eb064d 0x25641944b1584ca) (w 0x12a42138b8892b3 0xf341e4837b0956 0x1afe35f83ca86f7 0x23cc2294b1b879a)) (q (w 0xd8c4db48f38796 0x11441be8366963f 0x2c86204836788aa 0x2c1a592c4070b29) (w 0x8541074b0794a6 0xa2a59bc329164f 0xa5c4ac4b3f8356 0x2d0e050812c92b3)))) (q (q (q (w 0x2d3e174814b064d 0xb425b4c0750191 0x26c42a7498b9316 0x28409449b18aae) (w 0x2e0e1b1853896d7 0x161a5c4c36106ad 0x15642aa4b998472 0xed41f54b9b871e)) (q (w 0x2ed611c8278975b 0x148c2928b9d10e9 0x287c4798a76977b 0x109422348f386c6) (w 0x2f161b18536888f 0x2f1e1c4837f08a5 0x2f3e33f895304f1 0x2c1a5edc23113c1))) (q (q (w 0x2c1e22a845106c2 0x2f761ff842d08a1 0xa1a5efc0f113f9 0x1bd42f14be180c6) (w 0x2f8e03285928deb 0x2f9611982ed059d 0x2f9e1448067025d 0x155a5f4c3e30791)) (q (w 0x11025f5c5510762 0x50c38e4bed811a 0x13e25f7c80d0efe 0x8a440b4bf18986) (w 0x3cc1704bf38e5a 0x2fd607888de81e7 0x2fde3c689d1033d 0x186a5fcc78d033d))))) (q (q (q (q (w 0x1bd42e44bfb8966 0x2ff6408819e8deb 0x2ffe2c88aed1239 0x1614600c6df1519) (w 0x3016077812e9807 0x16644b44c078126 0x172a604c3f312d3 0x281c16f48c99192)) (q (w 0x98c14082c49817 0x2d241b24c0d837e 0x30462898538981f 0xb6a609c5130a69) (w 0x1a42c94c1584d2 0x7140df820c982f 0x306e1828b769833 0x307610981d70861))) (q (q (w 0x75c60fc5650aa1 0x302e0ea8c0a9843 0x1dd260ac2631829 0x4b2611c4b3096a) (w 0x38c5b54c2582ca 0x30a630087f4984f 0x2daa615c40b06cd 0x294c1ce4b6b81de)) (q (w 0x3bc4ed439d8956 0x30be1ff8356985b 0x218a618c063025d 0x308e61187670986) (w 0x1cb2507ca0f1079 0x192a619c7310b32 0xee401b46ad8d5a 0xd21dcc04d00aa)))) (q (q (q (w 0x30d608b811b077a 0x2be24a0c1db1281 0xd342744af98b2e 0x308c4dc4c378696) (w 0x305e60b893c9373 0xc8a61cc5fb0fd1 0xf9c1ab4c3b979e 0x5c0634c3d87ca)) (q (w 0x22ee10a88ba987f 0x1e1a620c3890a89 0x29dc3c74c438966 0xdf44604c458f06) (w 0x2ae45994c478712 0x69c4d84ab9872a 0x16542d6825317f2 0xd5a4d8c5130b1e))) (q (q (w 0x16a43c685ab1572 0x14d22d4c35f0a26 0x26c45fc8ab98a86 0xd5c1ca8b330ace) (w 0x16a42c785ab0b5a 0x159e1af85130f1a 0x126422d8463174d 0x259c49f843f092e)) (q (w 0x1d5425e85e10e06 0x10340348787023e 0xfb43c2878b0f02 0x2e3c2cb85bb04e2) (w 0x158c3cb8aa500be 0x2ccc2ac83bb077e 0x1e341a883a1072a 0x1d5222dc7950a26)))))))) (q (q (q (q (q (q (q (w 0x2bcc1028203023e 0x16a63cb85590ad2 0x75c3c5c545146d 0x72410849b18326) (w 0x2fe40ee81a70a6a 0x1df42d4898f1362 0xe3c129825100ce 0x10dc2d787871566)) (q (w 0x10142c788e90b66 0x116c1ab8a4915da 0x1e341b1835f0ace 0xa2221bc3590a26) (w 0x10dc3c1445b97fe 0x140e2328502886f 0x2aca2b3c5d50515 0x16a62d885450696))) (q (q (w 0x2e3a5d3c5ad171d 0x152c5fc8ba70b52 0x144c29c81c303f6 0x46a2d4c4371182) (w 0x12b425987551262 0x24c624e849701ae 0x3243c4817d0efd 0x172422b845f0532)) (q (w 0x24c435c88bd0b8e 0x1e1c3c285030e6a 0x245c206840b00d2 0xfb403282890ef6) (w 0x9cc2d88aa50f2e 0x16cc133827104da 0x2e9c5c787950b2e 0x230429d85130f1a)))) (q (q (q (w 0x16a4599838f086e 0x2fe40eb877882fb 0x144c29c81c302fa 0x141a0bec4371182) (w 0xd5a133c34d0b56 0x15941338aa50a82 0x1ac125858f17f2 0x230429c81c30f1a)) (q (w 0x5f45f58551086e 0x15942dd42678a26 0x16c42b4427397f2 0xd5c2a082730332) (w 0x2fac133859115da 0x14e40e1817d0aa2 0x1e3428984371182 0xc5c0cc831882fb))) (q (q (w 0x9ce1f989ec84cf 0x151218bc221041d 0x11943a34319870a 0x1184437443788be) (w 0x1d0a283c4370ea2 0x1cd22a0c84508d6 0x1504428456588d6 0x118441745078a0e)) (q (w 0x1b7c2f145a98e82 0x21ac230874c8dbf 0x1d3c230886c9263 0x31265f0828a93db) (w 0x83a625c3870031 0xc245fc4c4d83ae 0x5f43c94c4f8616 0x7240e1821098a3))))) (q (q (q (q (w 0x2e1e0998b8698a7 0x148c28a81a7033d 0x315e03182dc98ab 0x316625684a71371) (w 0x1e22351c65b0d45 0x229e453871502ae 0x239262dc1db14d5 0x33a62ec22b045a)) (q (w 0x165c13a4c5f80fa 0xb442f2806f0462 0x18cc4a289750202 0x53c4a6406f85e2) (w 0x11d412e4c6185d2 0xd2c1a8848c84bb 0xac61588ace891b 0x1502453c8a717dd))) (q (q (w 0x26bc5524437886e 0x168e29085a28a83 0x2dea4d7c46116f1 0x53c31b4aa5867e) (w 0x147e28f88e08c6f 0x305a3d9c51d0f65 0x35c03848e184a6 0x182c310803c80e3)) (q (w 0x2de6250839e959f 0x2dee43881390ee9 0x2fbe57685bb0b21 0x184636e85990c21) (w 0xc2403d80e31869 0x318e25684a6982f 0xdea632c271033d 0x7ec0f04c678732)))) (q (q (q (w 0xaa40cf41e18a96 0x2d9c4294c69855e 0x243a635c765108a 0x9441464c6d81c6) (w 0x281c6324c6f813e 0xd641c788b898cb 0x5243af4c718792 0x14d45a4854498e7)) (q (w 0x31de300878898eb 0x243e04f8b59121d 0x183a4a4c9491519 0x7742a84b59804a) (w 0x31ee1788a8c98f3 0x15a263ec3991149 0x67a63fc55117d6 0x67a640c221044a))) (q (q (w 0x303c29c4c839102 0x2f9e04f8be6981f 0x321642a864b1089 0x5ac4364c8790da) (w 0x213c2cc88529913 0xbec17c819e9917 0x323e03082dc991b 0x160a648c24f17fd)) (q (w 0x137c5174c9387e6 0x31a62918c68992b 0x220443e85991109 0x148c0cf4c97833e) (w 0x1dc425e885e9933 0x10ac21482749937 0x10ae2cc87e68853 0x32762ab8a590799)))))) (q (q (q (q (q (w 0x289a64fc06105c1 0x3286228845506fa 0x15421b5c36b0b0d 0x31d2651cc7f0402) (w 0x6941084ca58392 0x32a60518288994f 0x318a655c1ab050d 0x2be42f24c6387da)) (q (w 0x129427c4af98932 0x1e3c5648778894b 0x1de61988791122e 0x1de2656c2251591) (w 0xbec17c8bf90596 0x1e4c0be87908ef3 0x32c60ed8cac995f 0x1612659c23904f5))) (q (q (w 0x306464c46df8dbe 0xc0416e4cb5982a 0x32e63a4819e996f 0x2dda65dc879033d) (w 0x32645f74cbd83aa 0xace15982af197f 0x1d9a660c837033d 0x13da661c0dd01a6)) (q (w 0x21c230864b12e6 0x234041874289ef 0x35c06e8754998b 0x332606a875c998f) (w 0x331439c80850fad 0x4ec09f87249997 0x333e433819e999b 0x129a668c875033d)))) (q (q (q (w 0x32862038a531942 0xdfe1bf83891135 0xd5c21980630b25 0x129c5298ca106fe) (w 0x23413e437f880e 0x334e03184508713 0x307a66ac1db1411 0x174c54541d983b2)) (q (w 0x174c2c94a8b9922 0x32d40fe820c983f 0xa5c09e832499af 0x336e651820e99b3) (w 0x165c30a855d0bc5 0x143428885910daa 0xb4401381d28a23 0x2f8c1444cdd859e))) (q (q (w 0x18c5f14cdf84a2 0xefe1df856897c7 0x17925ccc3f31731 0x25d41688587092a) (w 0x33722c3c9450dc2 0x15bc10c85e313e6 0x24c0964ce185d6 0x1d2c09e878e99c7)) (q (w 0xb6c140820c99cb 0x339e12785928503 0xb22674c06b19a5 0x198c24d42c98332) (w 0x81410080528cc7 0x214428386ce99d7 0x2e4a367c743108a 0x7c42d0c5990b42))))) (q (q (q (q (w 0x1a4a5c9c5e50bce 0x157c2f34ced897e 0x33be1cc88428abf 0x33c62ac84b30a9e) (w 0x336a577c2f315dd 0xbac3f88cdb83b6 0x24543c24cf38bba 0x4c467bc14519eb)) (q (w 0x11a42cc868c99f3 0x1a362e685c908ce 0x53c3c28a8f0ec9 0x2dd2547c131028a) (w 0x12fc34a4cfb99f2 0xa8c2e44cfd8982 0x8dc2b5855d0c2a 0x25d42c388bd0bc6))) (q (q (w 0x166417586810d06 0x161e0d58c48846f 0x33fe48c828f12da 0x211c2728843046e) (w 0xc7c425850d0f46 0x143c36a884d0bba 0x20bc3f885fd10a2 0x33742cb8bc8846f)) (q (w 0x19cc2b5855d0b92 0x2f2634188bd0cfe 0xb3c0f181d118fd 0xa8c5e44d0199ba) (w 0x165c12a85e30a22 0x3404118859117de 0x19fc340867312ea 0x144617585dd0a1a)))) (q (q (q (w 0x212a5e4cbe1167d 0x33fe2fe831f19fe 0x211c11b8511109d 0x1b5432d884d0f46) (w 0x33fc2fe88510a1e 0x1eea11bc7bb0fe2 0x143411b851199b6 0x210a11bc84d0bba)) (q (w 0x15fc27285e50966 0x25f22bfc5dd0a1a 0xd5c29a8553034e 0x164457685cf0b5a) (w 0x6b4118857f109e 0x212441787bb1a02 0x21342ee884b0a1a 0x15fe28786d50cb6))) (q (q (w 0x178a2e7c4c119d9 0x33b62cc8a8d19e2 0x19cc4ba857f0c05 0x177418f867f0d02) (w 0x33ec2bfc2eb108a 0x8de3f88237108a 0x21342ee850d19b5 0x248211bc7bb046e)) (q (w 0x2cbc2d082a116ba 0x17f44288219043a 0x1b543d188470afe 0x1a044ba82370a1e) (w 0x1fc22bfc683117a 0x14342bf8b5d8a22 0x33822bfc84d0bba 0x33e4192825f04ae))))))) (q (q (q (q (q (q (w 0x211c2fe8845165e 0x97e175865b0f46 0x14d411886f70fad 0x18740d38d0117ca) (w 0x7440eb86fd12fa 0x15642bb85510b92 0x21342ee884b0a1a 0x1eec28786d50cb6)) (q (w 0x8cc3eb46f784aa 0x14ec30e89291a02 0x1bdc49086f50e1a 0x86459785a10542) (w 0x14343d1884716b6 0x196c42685dd1096 0x15fc12f885105d6 0x1eec28786d5046e))) (q (q (w 0x21342ee850d16ba 0x2a6054846c846f 0x264449481ab1949 0x3a412382dc84bf) (w 0x212c286825e88db 0xeac349457f8bee 0x13f427d846708d2 0x6340d145a18ada)) (q (w 0x8e45da800f19ba 0x63633989531966 0x63442788a1171d 0x25b43eb850d105e) (w 0x214c2fb831f0afe 0x196c32a884d046e 0xca433f850f0daa 0x17dc18f857f12da)))) (q (q (q (w 0x214c2fc884519f2 0x2ed42d246f7846e 0x17342e481a108ce 0x18540d9853f18ea) (w 0x22f437b82e705ca 0xca433f868312a6 0x212c28687a3108e 0x17e44228cf910a2)) (q (w 0xc7c2bf896d0fae 0x1b5411b88530bee 0x1bae287868b0dd6 0x9ec37bc00f0345) (w 0xc9433f8953120e 0x87459782e50466 0x143c36a86550dd6 0x33e442887a3108e))) (q (q (w 0x25b43eb85f9108a 0x214c2fb831f0afe 0x15fe3dd87f1046e 0x241c375c1a11199) (w 0x19fc16d89530462 0x25b42a883290be2 0x143412f81db0fae 0x17dc428831f1096)) (q (w 0x214c2fc8845151e 0x21342bf87bb046e 0x8544fd87ba846f 0x8de2bf884d046e) (w 0x15fe34683d10af5 0x228629a8c5318e9 0x14344258b5d8bfe 0x126404486c0994b))))) (q (q (q (q (w 0x210c09784b30f0a 0x16541f6840d00d2 0x9e442780810462 0x6ac3eb8bb504fa) (w 0x1e8c40f8ca50342 0x1b4c49f8953108a 0x17ec42987bb0a1e 0x212c11b88090c02)) (q (w 0x5bc5204cdd8a1a 0x1654138840d0676 0x8e4169884f171e 0x34040e882090462) (w 0x78c1778c7f12fa 0xa4c14e86150e86 0x69c0d587d70536 0x196c66e828f194a))) (q (q (w 0x213428787bb0daa 0x14343d188470ce6 0x214c2ff88511096 0x337611b88090bf6) (w 0x156e2bf855b0d19 0x173c2bfcabd09e9 0x156c29e85710ad6 0x211c40f850f0da6)) (q (w 0x17fc4288601108a 0x8dc40485fb10a6 0x1c0c37986db0d86 0x32943dd455b99ba) (w 0x17041ea857a8d1b 0x15742f385e30b9e 0xa4c30a45c185de 0x6ac3dd45cf8536)))) (q (q (q (w 0x173c3eb884b0d1a 0x143c36986d50b82 0x21143d18847103e 0x21442fd88530c02) (w 0x1b6c11b88090bfe 0x156e2ad8cdd0e06 0x17ec28685111099 0x156c3f882371012)) (q (w 0x165c5c78c8a8a23 0x17ec28685c90ab7 0x210a2e0c5ff10a2 0x1c8425981bd1552) (w 0x18540f6821b1726 0x1c0c49085c1036e 0x336c3f88cdd0de6 0x143c3dd882f0daa))) (q (q (w 0x211c2b78573109a 0x1804422850d0f46 0x17fc42885fb10a6 0x7b628882371012) (w 0x6ac2b385d517c1 0x212a10dc84b1252 0x33ba10dc21b04be 0x15642b6854f0e6e)) (q (w 0x13944214237905e 0x20bc11b85e70966 0x1a044ba88530fe2 0x214c66d8cf3064e) (w 0x17f44228cf90bee 0x7445f24237909a 0x156420c851f0aa2 0x17942e5853d0a7e)))))) (q (q (q (q (w 0x22f42ad85c90bc6 0x1a04341867312ea 0x33cc3f883230cfe 0x1f5c3d1881f19b6) (w 0x21342ee823710a2 0x63c0c685a48a23 0xeac2fa856105c6 0x1bb42cb841f095a)) (q (w 0x13ec32986590dae 0x15ac2b685a10b92 0x76c3f8818f8ab2 0x211c40f85590aa2) (w 0x24d434188bd0cfe 0x211467c83290d0e 0x107e42688530bf2 0x195432d818d109d))) (q (q (w 0x165c2338695171e 0x17242e683d107aa 0x159e423881f0af6 0xd5c427823115d9) (w 0xd7c5da8c3b0b83 0x14ec29a85330342 0x212c4a988490ace 0x210c1c78a968acf)) (q (w 0x29c45cb83c90f0a 0xf3c1ec84ef0e42 0x1756417857b0b9a 0xd7c5da85c104f1) (w 0x14ec29a85330342 0x159c17487650baa 0x19fc49f89531092 0x1a1430c8683117a)))) (w 0x20bc4268cf90652 0x5679096 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(8,174),(20,8412710709691397300424),(31,12215115830),(55,69289822828910869351608530264234631194),(56,58654213782778251633642296189116481565),(76,972895731106570441),(84,851731764531920181103364939799),(85,309517654212968340240143351840),(90,119307683184793),(114,123707608785053),(121,986391134678106271),(147,869282149592932502),(190,1094503917570736158),(198,1022628548270488859227864891447),(199,309077639437196224992458205345127696743352384243556384),(200,14905419600110310195234),(209,161630893957126),(214,1121523315976560841),(215,8486326530506415726742),(220,139104664576207),(222,129206509478033),(233,163830185680906),(236,1139539913509134509),(240,130305752514731),(246,14362107990),(247,212523165492200682788326650029407069528578917757329434),(269,1017931175812259926),(283,75263971163198516139401264),(285,1378133375436881971),(286,14564114486),(287,1378164162030895155),(288,8412701696994047139994),(302,8412728729038447386839),(303,1117019716348993711),(307,1135012671898730652),(313,34760011924705551143452694),(320,56826413437437686773571754),(335,11806208973589042167833),(344,869296444452053046),(345,623995229164649726271867469996),(356,1116998273120706712),(395,106114617548970),(396,136355079921832),(405,123615100291544634567647238),(418,1058472920723677391),(420,14794739153262386675778),(429,179225227747334),(435,1035946125889749142),(437,1544798451580682290),(445,1026941125456904346),(447,8966167083895043580058),(452,11437373169657520111647),(456,181424519471114),(462,1053962723422486682),(476,6494028621053070286984),(479,138554371309709),(482,101167352037427),(495,1026944424327389391),(506,1522266157846528083),(507,1522279351986061395),(508,1522279352254496851),(509,1067478470241165512),(521,1013428126947156118),(526,11806479223652350337056),(527,307650820095144343813303741352031977660464),(532,7859263338288086687922),(533,9150404784419448447030),(536,128655344132262),(539,1008923974476701785),(540,73752592536779443454320793),(547,1026940026482221263),(551,8412683686993852940441),(557,76171477315281164491440278),(566,103366643851421),(571,1121520016703504534),(573,1121521666105204940),(576,1058466873409659034),(578,1026944424662892697),(580,118761685950623),(582,1008925627905581208),(583,4612231017210728636504),(591,14020088496554242416693),(593,12765561280206010277917),(594,309521584070576447957808676896),(610,1044962122311000233),(617,1139536064883155144),(618,123705729720474),(620,990912329042026706),(622,1139536065151606984),(625,1139536064882999453),(626,1135036313882026191),(635,2332717292596215012942302222221337),(641,4464634531228745654297),(643,1117015867252736089),(644,12618009843415447429145),(647,2900067),(648,4584354463774673374458398191845424),(650,15705358563),(651,16242229475),(652,16242262243),(655,309517956149306867213540851746),(672,9298276039463033012434),(674,136355079848104),(675,10671571097),(681,8670987641972487217325),(685,9298176944321265049686),(687,14020088496555383291949),(688,1639378441399271468),(690,5829855740962542395422),(691,2520275523037813069820025534542145327190171696),(692,138554371571884),(700,8671010157221442347178),(703,7708187196958688130282974519984208),(707,127005942538415),(710,120960977617055),(720,1002837821757887123214851129376),(721,297140974714950986839901093940),(722,13724936101522781667380),(723,13724936103172250435636),(724,963883580156289113),(731,1135043461982863572),(732,1135041812513849524),(733,1135043461982617780),(743,123617129618052973334986786),(748,75264229494205337832972438),(756,1585320401054146577),(770,1751936541212622854),(771,126458200187082),(772,1769950939722104838),(773,1787965338231586822),(774,14315123789751604543522),(775,1823994135250550790),(776,309521584070549424160954171448),(777,1842008533760032774),(778,15089887040847405711394),(779,3449143),(780,3481969),(781,1932097572630560800),(782,3547451),(783,37782916774058281973399612),(787,3350807),(789,3514649),(790,3547417),(792,106115086680118),(793,3416349),(794,3514653),(795,4612122915974116933661),(796,1026940026280861894),(799,37783211921949166198456352),(800,3547423),(801,14499591230488700059682),(802,14647165183078376472610),(803,3187043),(804,8412728729038447321295),(805,12618090910408166268950),(806,9150404751430072582169),(807,3186983),(808,215506963718150),(814,3186995),(816,1382641371768242182),(817,27808651491857247890653210),(818,2892087),(820,29319845686869884500394006),(822,3547447),(823,11548112178695171801122),(825,3383611),(826,2810171),(829,13872496542762679066649),(830,3579060201952221806617),(836,3547457),(837,3285347),(839,8560329705974331457736),(840,124807925784691),(841,14942313105852063088706),(842,15052993570294320398402),(843,122408203798455938494070850),(846,213860112490506),(847,114860939934220949031190560),(848,1089995918286594247),(849,2711851),(852,114859759342597481028821024),(854,284755528881373903497283764246),(855,3514711),(858,2842945),(859,342314805647982598),(861,3514715),(863,1053962173465321670),(864,122407096840658888262115334),(868,37782916796576829731733536),(869,517249969341432039186687935647780430217282),(871,5030592243526353662436694458499104),(872,11585118278274758623261),(876,1711489362825216060),(878,12618090910408166268998),(879,37783212025555599678210098),(880,3416435),(881,3449203),(885,129205167054887),(888,11806208973589243494429),(890,37783396497499936803749944),(891,161630893957143),(892,3039547),(895,101167351095319),(896,1058448728716075162),(898,13892198475),(899,1950094376806252576),(903,29319845736440270149992480),(907,37781330205425513064038426),(923,309514329630138468605683433504),(956,869298644481982494),(965,74961924229792541808378024),(972,7859258829188887683222),(985,309521583849251543470790049826),(988,1094503917571096746),(990,106114617491601),(991,309521584070535900715876286496),(992,1562797455048327238),(993,136901411995702),(997,14020088505352482938909),(998,1026944424931295389),(1101,1094495120471548102),(1102,2332717292596215017449750878502944),(1103,125359158403281),(1104,1117019716348928166),(1105,13893189713),(1106,13893189833),(1107,1008911880251637793),(1108,3383583),(1109,2629919),(1110,1445673074652561430),(1111,118761685926041),(1112,8264979067335235330075),(1113,1117019166458708057),(1114,11437373169657520209951),(1115,10551947470165694996502),(1116,27506309415048039130251290),(1117,1950155949793017888),(1118,3449209),(1119,36573843362462369216593952),(1120,1094503917638443206),(1121,29319808829428677921341469),(1122,1026940026482163865),(1123,29319698112917294823981078),(1124,36574286124867380446691360),(1125,36574286124865180886564896),(1126,129205167055014),(1127,12986944725439260139551),(1128,2892063),(1129,3088695),(1130,102816485294234),(1131,2892091),(1132,1589803657770385434),(1133,126453501665361),(1134,711647912471961630),(1135,87971601793177),(1136,134156727582907),(1137,1058470720894976171),(1138,819754099772031030),(1139,123708951281809),(1140,1058466873409683663),(1141,100615380738099),(1142,129206576603341),(1143,123705729663121),(1144,1094495670428688586),(1145,1040456872678252694),(1146,34458075451054643992690728),(1147,1026937277300465809),(1148,113813212455110),(1149,133603012305049),(1150,1094477526137757846),(1151,8523418188582915293334),(1152,8966158066798841749654),(1153,1589837196700614712),(1154,10738720925),(1155,11437526296992653131814),(1156,13893156945),(1157,86441553801713007995387935),(1158,126450347286561),(1159,101167351988383),(1160,708131022280062442320593084447),(1161,10738720919),(1162,1310879),(1163,1058439931279917086),(1164,11806479192865622130736),(1165,126456052441258),(1166,1135043461982617785),(1167,10551929440373620023313),(1169,2629947),(1170,123708011446431),(1171,111610899939356),(1172,1044962122311065775),(1173,1094478076094881962),(1174,1139513522008596634),(1175,118208238706841),(1176,1053965468308283479),(1177,87971601817750),(1178,3514721),(1179,1445708812874612768),(1180,13651153631026661310546),(1181,3121473),(1182,133603280773274),(1183,3383643),(1184,8670987648019868377263),(1185,2842939),(1186,3416379),(1187,2580767),(1188,12802603403636021887036),(1189,8265136760946588352608),(1190,29319845686888028388589600),(1191,1040449725382910154),(1192,1855551773201891388),(1193,3383607),(1194,36574286084320138514333728),(1195,2629943),(1196,19647073926779507122053142),(1197,1414228693312036890),(1198,2810167),(1199,1292563883072208918),(1200,3449175),(1201,2810143),(1202,26599578080260235488083990),(1203,3383639),(1204,37783396492986989851140125),(1205,2547999),(1206,9150548936445525671993),(1207,1040432131183337622),(1208,9150593984536427307062),(1209,2892119),(1210,3416445),(1211,3514655),(1212,9150593972441799458873),(1213,123707272953910),(1214,963869287847886934),(1215,14315123807345938333762),(1216,1135006073687965820),(1217,102815075917977),(1218,133606032556210),(1219,29319845722916825407553568),(1220,120411020517526),(1221,18136064262251954405949466),(1222,18136064257745605194104854),(1223,1094504467595583658),(1224,127005875372207),(1225,3416411),(1226,2842967),(1227,511805285337479959051515661745160391819330),(1228,1094503917571162290),(1229,127008023118031),(1230,12214255646),(1231,127005875364010),(1232,1089997568291299411),(1233,1134992872366907451),(1234,1035930179346112573),(1235,8929061886975671803965),(1236,7674741838960152158348),(1237,1135035759427330109),(1238,8265123215508995563547),(1239,3579060207452397232153),(1240,614089292400864661346956189867),(1241,14430150809),(1242,118761685901513),(1243,1008925627435761808),(1244,1135030266030686301),(1245,138554371612844),(1246,29319808829438021958082586),(1247,1116994424628682904),(1248,3383667),(1249,3039553),(1250,1116998273120780461),(1251,37783211921949166198521888),(1252,37783211921949165929889821),(1253,2332704912893443004169322554933270),(1254,3039543),(1255,102816753819802),(1256,102816149790893),(1257,19647258443769736931311642),(1258,247613398103517356855681695750),(1259,247607957051759260403119505414),(1260,13872496542212319518776),(1261,14429708442),(1262,9298275992726473170974),(1263,119308287082633),(1264,13651153631026661179442),(1265,18136064257745605462638614),(1266,571996609764109550677930729494),(1267,7121294492848293650486),(1268,1116976274834137143),(1269,19647258443765338347929626),(1270,8929233021562488823895),(1271,1414215499172503594),(1272,10671570967),(1273,3121467),(1274,129207314800838),(1275,1589837195895308344),(1276,11744403495),(1277,129205167063215),(1278,14161272986),(1279,7084261359569871495198),(1280,13651108582383788974135),(1281,9335079442422691348680),(1282,120960977617083),(1283,12685009069),(1284,11745444009),(1285,11585073225236054728730),(1286,7121204408759574691976),(1287,1135040160829743221),(1288,1058466323049865370),(1289,1693481561116835896),(1290,1396207697464320022),(1291,9150449786876590481433),(1292,68917073721256414755258518),(1293,1013428127551529110),(1294,1094495120404332698),(1295,127008023109834),(1296,990895282853224588),(1297,1058469622188753101),(1298,7084252354570109820987),(1299,1026942225639637192),(1300,123709890486426),(1301,14698143894),(1302,864790646137094288),(1303,1026944424662982860),(1304,1026942225236975816),(1305,1026944424931451080),(1306,1693488158186733624),(1307,8560329705972183711912),(1308,16616688732438838669006218255830958086),(1309,1094477526070509718),(1310,14698152095),(1311,1094477526070542490),(1312,8043744272225300602907),(1313,8670996651920655474888),(1314,1585320401054203921),(1315,1094495120471548054),(1316,133605831188693),(1317,1094498968963555482),(1318,1058466322915647686),(1319,1292586425544015904),(1320,29319845722898681519357974),(1321,120410617782426),(1322,10551929440923711389721),(1323,1094498968359362743),(1324,133056142303399),(1325,101167352160406),(1326,2842911),(1327,1292566082363932698),(1328,11806479192865420607517),(1329,986391685037965471),(1330,109412682498185),(1331,29319698144468883111936022),(1332,27808651491856696322809878),(1333,134702725243050),(1334,26599578080272879938953242),(1335,10551803340134145040406),(1336,10671595665),(1337,133605831155925),(1338,68916704768358342830153928),(1339,1040449725517127830),(1340,12765709902292852490266),(1341,1139544310482067634),(1342,1013413832088191132),(1343,1058470720626360495),(1344,29319845736440270149648410),(1345,1139539913509396685),(1346,1139539913509298381),(1347,87421443293329),(1348,120410416455825),(1349,9298253512116429856951),(1350,14020088512500852293692),(1351,7896048690010092216353),(1352,120407261962397),(1353,1058449279075868826),(1354,118208171548817),(1356,716157013416132753),(1357,1292563883072307222),(1358,29319845722928921377816598),(1359,819708462119526417),(1360,1878069771875745852),(1361,1094503917571219669),(1362,3689727158897085054986),(1363,10671570977),(1364,9298217483321558556876),(1365,113813010128967),(1366,12987070831177367224400),(1367,86441553801710807428620317),(1368,1058466323519676623),(1369,9298253517067185127626),(1370,1562802403186180128),(1371,1121529913046163637),(1372,1121523315976249510),(1373,10551929453568162258970),(1375,61357597517900201402712124),(1376,2515308503280075497729613917339700),(1377,29319845722928921511723030),(1378,116010826260658),(1379,1040445877025063113),(1380,1040428282691272873),(1381,7121294495598012334134),(1382,1121529913046130869),(1383,297256268177948678),(1384,36574286156395326617550880),(1385,1589803657770450970),(1386,8707921672962785788108),(1387,10671538203),(1388,11585118263981107462186),(1389,1697892797673570336),(1390,8670983144970466771151),(1391,869297544366366874),(1392,133605160050871),(1393,1040450275608510671),(1394,1418702609883824188),(1395,36574286084320138514137113),(1396,109962371203209),(1397,8523422699330979070151),(1398,133605831123122),(1399,123617277192009961460531234),(1400,127008090284233),(1401,4612172457219889520669),(1402,121509995208909),(1403,127008023109787),(1404,7708172377343631389729685710012442),(1405,1040450275608486039),(1406,127000640020519),(1407,5829873742162616893457),(1408,13651113095330338922551),(1409,4612231017210728644696),(1410,9150625517433354133702),(1411,69823878784448976383066262),(1412,299616249518986732073845473305),(1413,1693419988130308152),(1414,940939013525403965817992208413),(1415,1135036313882042570),(1416,12618505302596712546326),(1417,15237942961063468875798),(1418,9298023808193931870364),(1419,12765709898993713274909),(1420,3039579),(1421,128657491878086),(1422,960671696029296940649682370594),(1423,8523404687681785553040),(1424,1035948325248549014),(1425,127008760471591),(1426,1094498968963571890),(1427,11745443889),(1428,1878069771875745884),(1429,113650833504966254321401888),(1430,1121523315976626377),(1431,15089887047994768236578),(1432,623996742166823858302160109778),(1433,1094504467595583690),(1434,1040450275608436886),(1435,11806704430571753766944),(1436,1139544311555875029),(1437,1044962121573015718),(1438,1139544311555596466),(1439,1040432681274695830),(1440,3309667),(1441,14429716639),(1442,1058460275534569670),(1443,222104033484806),(1444,127008761258150),(1445,1135043461982617789),(1446,73450951463264434129682638),(1447,11806208973588706598929),(1448,1139544311555645621),(1449,7748434238013682426006),(1450,129207382008015),(1451,129207717552333),(1452,1823999085200556038),(1453,11806479223652350386217),(1454,1040455771689967782),(1455,1094477526137757862),(1456,1026942225773822109),(1457,30225064149931420949954570),(1458,87421711761553),(1459,37782916796570231252451357),(1460,7969822190145430036630),(1461,118210050654367),(1462,1121521666105114777),(1463,14765744330),(1464,11806479192865622130720),(1465,120960977617053),(1466,11806479192865622065184),(1467,12617998506),(1468,1053963822531436699),(1469,9298167905236373741599),(1470,102816619479190),(1471,10671538209),(1472,65288783422205408773849233),(1473,1040455773166624934),(1474,8966176069101918019757),(1475,10551785325185745502233),(1476,8523422700980582056135),(1477,1094478076094898330),(1478,1121529911972421813),(1479,16376553698),(1480,9187573052624927908041),(1482,1012731669890651814708965031968),(1483,129207314809039),(1484,111829918476942290041921591),(1485,129204025663563),(1486,1044962122311327951),(1487,129207314800721),(1488,120960977592525),(1489,56825896815999337094086801),(1490,1103511116020621519),(1491,136905506963637),(1492,93696068076206599713513494),(1493,133605160050838),(1494,1008927826593251472),(1495,1026942225639629000),(1496,14020619994981913690204),(1497,139104530219215),(1498,11437499272096421175334),(1499,1121529913046376658),(1500,1589806406348177440),(1501,1117015867454570701),(1502,15369691343),(1503,133603213525146),(1504,76171477324280667164786838),(1505,1711436584052203580),(1506,1044962121573064870),(1507,128107534688406),(1508,1040432681274695846),(1509,12987052816778589241376),(1510,13892198471),(1511,1445686270402904102),(1512,120960977641626),(1513,120960977182803),(1514,15201049470717697654816),(1515,133605428519069),(1516,127008090284239),(1517,13651396827605965365330),(1518,121510465020054),(1519,14698569887),(1521,16376553623),(1523,12349530271),(1524,123708951314577),(1525,129207784546474),(1526,12617969311018801094687),(1527,9298276039463032750258),(1528,12987070831177165439005),(1529,8929021365024385925136),(1530,120407261962393),(1531,56523923687580202316316702),(1532,810742502202261534),(1533,15827869418528638107680),(1534,864790096045736000),(1535,9298276039463032791218),(1536,13688047119174080364604),(1537,309521584107551004197323767858),(1538,12550660246),(1539,12550660249),(1540,37783396492986990186684445),(1541,102816082665626),(1542,1116998273120755879),(1543,1040455773099507878),(1544,1094503917571063974),(1545,1094503917638443174),(1546,102816753819818),(1547,58337349292467648046801040),(1548,101716571013289),(1549,139100771688618),(1550,102266326851750),(1551,1121529911972405426),(1552,1139539913509036205),(1553,1135026963334570077),(1554,123705729687702),(1555,118208238706845),(1556,106115355115578),(1557,1094501167718318230),(1558,14429937823),(1559,1026938926702100680),(1560,12013789338),(1561,9298248963432396005392),(1562,56825859922511189674983568),(1563,1135028616763613340),(1564,106115086909494),(1566,1026944424327389329),(1567,65289410570967669760229521),(1568,136355079987368),(1569,8043492053604476100638),(1570,968389379210002462),(1571,1094503917571219657),(1572,12349530278),(1573,114910240571529),(1574,129204428857517),(1575,7121294485151041167390),(1576,1058472916629209118),(1577,15637799081),(1578,8634098642579275219111),(1579,103366643630231),(1580,9298167934925336166493),(1581,1103511113872875695),(1582,7121262966551994310710),(1583,65288783476248604570755208),(1584,29319845686888028321480733),(1585,120406858768467),(1586,1103507265716347048),(1587,1058471271456170138),(1588,1022423230701822124),(1589,5111721881941108017167564483813408),(1590,100616052662429),(1591,133602945056927),(1592,515045625596097268704669745178),(1593,7084252339176946802713),(1594,1117019716348870822),(1595,106113476067358),(1596,8707921672960638042284),(1597,114852565094406981989916701),(1598,129207314800841),(1599,1135036313881641130),(1600,1026926829993599151),(1601,1116991675178483832),(1602,846818694760842776950768074774),(1603,846824135148410040490903928854),(1604,8929093414924862767200),(1605,9298249001915302977622),(1606,1026926830597660840),(1607,103366643826839),(1608,76171477315281164759933111),(1609,13651113095330339184727),(1610,8412728729038313152669),(1611,76171477310752275358351477),(1612,124806650757288),(1613,8929206002164486258781),(1614,8929282591400865906855),(1615,102816283967639),(1616,8966144560948835467414),(1617,1135036313881682090),(1619,100617126535337),(1620,118209849516210),(1621,1040432681274720431),(1622,1040437628540108969),(1623,127004197142558),(1624,8671010152272834715817),(1625,11437499272096421175318),(1626,8375664084311025746090),(1627,1139513522210095258),(1628,810742502202212376),(1629,128654941454504),(1630,103366643802285),(1631,76171477315255875388407976),(1632,113261778665640),(1633,981870484633411611),(1634,963853886832238615),(1635,711654509138894875),(1636,6862891406993494630427),(1637,963870386016215063),(1638,1008885483583037465),(1639,1008905284121591904),(1640,126455918198952),(1641,118761685926067),(1642,129205167055017),(1643,68613513974664914764382374),(1644,11806208974138932191257),(1645,1135036313881764015),(1647,134156727550135),(1649,10738720921),(1650,1035914785914888225),(1651,1099011913835569335),(1652,14497276083),(1653,1067467472507240593),(1654,517268248376557117696711007272689551982652),(1658,117658482294814),(1659,7895927092820153212961),(1660,963823652343128097),(1662,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457481,get4 s2457481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c2a885f116ed 0x20bc54285670fe2 0x107c42685f9108a 0x21444b6851110a6) (w 0x202410d87d7046e 0x8de07684808437 0x237a10dc21b0f75 0xfb42c1441f81c6)) (q (w 0x210c25685df11d2 0x7b42b6873709f6 0x2dd43438935105e 0x12cc5aa88428903) (w 0x12042f38511895a 0xbac5ba868112ea 0x213c41789c10fe2 0x2c2c2f1456799f2))) (q (q (w 0x1a0c2e0c975117a 0xa3c2eac3230d02 0x322c2c28231050e 0x159c42285fd10a2) (w 0x27040f6885305d6 0x1fc4427884b0356 0xaac15a8c988acf 0x7ac1678231050e)) (q (w 0x15820f1c1e305ce 0x168427d86d70756 0xa3c5e443ab8ada 0x1b3434485618652) (w 0x15b436781e30756 0x23343f88847103e 0x6ac4228cf910a2 0xa320f1c84d1096)))) (q (q (q (w 0x16fc2c28231012a 0x7b42bd86cf09fa 0x211467c88510356 0x1a1c49a86850c32) (w 0x267c2a683c88757 0xeac2b045a1879e 0x211467c81e30b42 0x159c2ee85f90bee)) (q (w 0x144c0d5884f119a 0x2704339884b105e 0x10543d941e3909a 0x23321d5c5e30b92) (w 0x78c3dd45618356 0x12cc474884283c7 0x1a044ba85e7095a 0x211467c848116ea))) (q (q (w 0xfb464588510bfa 0xbac11c85890b0a 0x214c427882f03da 0x210c11b87648903) (w 0x8de25684b30986 0x159e19382e316ed 0x242427d86cd0d12 0x33e44668a59046e)) (q (w 0x212c289882f1012 0x175211bc1db0436 0x161411882db05c6 0x17f4428896d1916) (w 0x1fc40ed8237108a 0x20240f688530902 0x144c42787d71382 0x15ea11bc21b1096))))) (q (q (q (q (w 0xb52240c4fd0b7e 0x24406c821303a2 0x1734313861308d6 0xf441ea85710d2a) (w 0x684007859b0902 0x32cc5da818f0b0a 0x1e8c423881f0472 0x2704339895303da)) (q (w 0x17e442285dd0f76 0x25f2007c5f710a2 0x8c416d83050602 0x23340d081a7120e) (w 0x24d400787f103b6 0x1a1434388bd0c32 0x25b467c83290d06 0x17e42fb884510a2))) (q (q (w 0x212c289884f046e 0x1f5c3dd884d12a6 0x3e404821b03c6 0x2464278c8b1601) (w 0x25d445e83ab0bc9 0xb8c19186810d06 0x1614118823505b6 0x207c4278c8b0b06)) (q (w 0x63e42981ed0f46 0x28120f1c5310795 0x161c3dd4235881a 0xeae4b682379096) (w 0x202448c828f0bfa 0x1206429800f0cfe 0x4c42408cf71089 0x3c33f880916ea)))) (q (q (q (w 0x2a3c2b3448190a6 0x9ea2b3c7bb03b6 0x8c435984190152 0x19b416d86150bc2) (w 0xbd429f856b0a7a 0x172c37482e305e6 0x63c19183290b92 0x322c2b087d712da)) (q (w 0x159c42285fd10a2 0x212c3dd851303b6 0x86c40487a3108e 0x3c38186f30cfe) (w 0x213424087f110a6 0xca414783aa8153 0x3c33f880919f2 0x2a42fb85f9108a))) (q (q (w 0x12cc06e8662801f 0x2aa42a78843071e 0x17dc42985fd108a 0x63e29888e28153) (w 0x31ac53887850152 0x75c3f8856905d6 0x84410781d103b6 0x15d4425882f037a)) (q (w 0x87c39082150ade 0x211467c85f710a6 0x202400787bb0bfa 0x92c2c840a9909a) (w 0x1bd42a685971916 0x214c30182eb17d2 0x76c3f888511012 0x6345d9884e8437)))))) (q (q (q (q (q (w 0x211467c83250cfe 0x3741fa418d8bf2 0x233c16a858908ce 0x199c49a89450dc2) (w 0xbce5da82390cd6 0xbcc427824b1679 0xba43b28a710f0a 0x17e442281ed031a)) (q (w 0x195c327821b031e 0x2cbc322860d0d4e 0x25b43f8897d04aa 0x7440ed81d70fae) (w 0x83c0d081ab034e 0x15cc425882f0422 0x1e8c423856f0aea 0x1eec10e8219042a))) (q (q (w 0x2024007821f0e42 0x3e0548851109a 0x68a054c1bd1551 0x2f5c3b2418d8c9e) (w 0x12b425984c31086 0x33b4171833a8347 0x1d0c426882f02f2 0x1c0c5da867b051e)) (q (w 0x1ba44e0866d0de6 0x7b44278c8b0122 0x17fc4288601108a 0x86e00785fb10a6) (w 0x290406e8b650f09 0xe3c421866301a2 0x83c5598aa903a2 0x17ec42981a3037a)))) (q (q (q (w 0x20bc0078601108a 0x17fc12f87d70436 0xbce10881a1001e 0x19c02e8ba312f9) (w 0x5cc19d8bff04c6 0x17fc17182f10eca 0x69c17985fb10a6 0x17fc12f87d70436)) (q (w 0x86e10881a1001e 0x336c42642f3909a 0x3c2fd82f30fe2 0x4c40a18cf485e7) (w 0xfd625984fa8757 0x13943738bfb1085 0x120642981ed0122 0x16442cb8b0b0bc1))) (q (q (w 0x179229fc2790462 0x21442fd88530ab6 0x1d922adc00f0bfe 0xb8c178833b02de) (w 0xa3c14e87430ab6 0x22f45ae81a10a7e 0x1b14363866d12ea 0x12040d184fb0d9a)) (q (w 0x17ec429882f0756 0x17fc12f87d710a2 0x212c179872107b2 0x1fc40078601108a) (w 0x3c2fd884d19b6 0x824651884c85e7 0x212c179822518ea 0xbce00785fb0bfe))))) (q (q (q (q (w 0x63e3de818f041d 0x14fe00782f3105e 0x11a42e2851f0af5 0xeac27d84fd097e) (w 0x24d45da829b0526 0x1b94373866d0c32 0x6ac3eb80910dd2 0x1e8c40f82110342)) (q (w 0x21442fd885303da 0x1fc4289884f0bfe 0x180442283d913f6 0xbcc007853f0e42) (w 0x144427d453f909a 0xeac04886e7126a 0xf640f682370fae 0x18044178853108a))) (q (q (w 0xcdc2ff88510bf6 0x144c00782290e42 0x14460ed8b76846f 0x3c19882370fe2) (w 0x212c426853f05e6 0x1b144ba8bb0846f 0xeac24081a309f6 0xf64429856f105e)) (q (w 0x97c10d87d70e42 0x17fc4288601108a 0x8dc10a89fb0fe2 0x2ed20d1c00f0bf6) (w 0x19b4171833b051e 0x141c37486df02de 0x31ac56880910472 0x6840d583ab0fae)))) (q (q (q (w 0x20bc0c782110e42 0x7b42b785750ae6 0x1fc44298601108a 0x322c427821513f6) (w 0x17ec2ff88510a26 0x213411b800f0346 0x1a02007c7bb1096 0xa3c1e240919542)) (q (w 0x6ac218418f8356 0x7b62a684aa8347 0x2ae210dc0d90c09 0xbce2898237834e) (w 0x2b5a1d5c3950aa9 0x264c57c43c58102 0x69c108448192ea 0x156e2648ba08a7f))) (q (q (w 0x8440e881a113c5 0xf641fa4567841e 0x684040898c87eb 0x166e04486048af7) (w 0x108c004837113a9 0x13ec2f283a9003a 0x40c080812509f2 0x18d44bb89350e06)) (q (w 0x130c16886790ce6 0x19a200ec2f101a6 0x152080c0dd0966 0x12d425143a9802e) (w 0x105e20b85a68b43 0x282a2d3c15f0259 0xf222dfc67f0ce6 0x14a2e2c8a5175a))))))) (q (q (q (q (q (q (w 0x191c28745d5877a 0x161420b85888bbf 0x185432386ef0a1e 0x332c3c244178c1a) (w 0x12cc06e84808bc3 0x18662898c0e8be3 0x17c606e895b0be1 0x8060fa82010aa9)) (q (w 0xb42313c081116d 0x22a433988b70dfe 0x18d606e83270cfe 0x17242e6841b0b49) (w 0x99413482868837 0x19160eb899e8b4b 0x317a329c1a51891 0xe1c06346558556))) (q (q (w 0x1dc42cc87748caf 0x196e14c875a8cb3 0x2742330c661047d 0x7dc18e46638446) (w 0x382342c2dd05c2 0x1112070c60b0c5e 0x42317c33d0682 0x8540d0868d8422)) (q (w 0x19860c486608d67 0x5f63c8817d0f1d 0x1b3e0468a9b1575 0x83a36bc4b30bc9) (w 0xf6438f46db8446 0x1b9606a8a508dbf 0x14da376c3d909f5 0x12cc35645378a86)))) (q (q (q (w 0x27a432687388a87 0x27a450b873c8c9b 0x332c04387348deb 0x89c65346ff8876) (w 0xeae2b183aa8e43 0x1d0e55784b5149d 0x1e8e00a82c30195 0x333a3d9ca430a9d)) (q (w 0xd6a3ddc3050602 0x12d437246998d32 0x1f5e43e819e8dcb 0x214639782990e31) (w 0x233e39884b30e45 0x171a46fcc430f2d 0x1f6228ec5210a3a 0x472421c843011a))) (q (q (w 0x3743e748e3805e 0x256e00b804e9243 0x238a4b6c0310231 0x10cc08d43138626) (w 0x1f4188811a91c7 0x285e15a8b8093c7 0x312520c5310a29 0x55c3894a4380c6)) (q (w 0x92416e4a51829e 0xc0c17f8bf8951f 0x196e32d8772952f 0x2a6e3ea8299107d) (w 0x2a8647282991905 0x2abe11c83f30b11 0x2ae644984b310b9 0x68455ec08104f9))))) (q (q (q (q (w 0x2be606f860e95a3 0x1ece1ab85630f65 0x1d7a337c66f054d 0x12d43af4b018272) (w 0x2e060fa819e96bb 0x1c4a5c9c1390eb9 0x1e5a5d6c1390286 0x2bfc38a4b7b96f6)) (q (w 0x4e45374aff975a 0x2ec62938c78975b 0x1d0a5d9c1350ed1 0x4fc39e47438272) (w 0x55439a4bc9828a 0x4e43994be1828a 0x5243aa4be5827e 0x20fa5f2cbe50e6a))) (q (q (w 0x20025fdc74108d6 0x67a61dc86101ba 0x11ac4004c4390b2 0x31d6393819e98d7) (w 0x7ee3dc81fb1665 0x214a635cc6b0e75 0x1cd2645c75308c2 0x1c42652c14302a6)) (q (w 0x329e6528715027e 0x33760b9822b0675 0x310a670c3090fad 0x22da676c30b0612) (w 0x2272677c64b12c6 0x1e9c41288890966 0x32a2678c85b111a 0xc2c66e4cf384a2)))) (q (q (q (w 0x200c06e886299bb 0x33de582845299eb 0xaca67cc8a507d5 0x2ef467b42b38552) (w 0x2c1457d4cf786c6 0x14ca57dc363177a 0x5cc19d4cfb8a4a 0xd8c2294cff85fa)) (q (w 0x11541be84909a03 0xd8c31c449188a2 0x2e1428a8c909a07 0x32e41848be49923) (w 0x296e04a8a5a9a0b 0x129626182f10949 0x1db2506c0151419 0x1e9c4128873003a))) (q (q (w 0x1d9a683c7fb111a 0x67a684ca6f116e 0xf643894d0b8ed6 0x24c6498884c9a1b) (w 0x343e39d84610fe1 0x344639984610ec9 0x6a689c09f0259 0xe1e0268053070e)) (q (w 0xefa5bcc3af16f1 0x14941bf4205840a 0xefe17f846c86ff 0x1bfa236c159083d) (w 0x21d464046ff84ee 0x345e0318c8e9a2b 0x7260bc199182d 0x62451c401d8272)))))) (q (q (q (q (q (w 0x265e28e89969473 0x249268cc5130b1d 0x57460b492582d6 0x1b9609c86e4982f) (w 0x1c4a68dc0ef0255 0x26f268ec723096a 0x21453749bd81ae 0x348606b87749a3f)) (q (w 0x348e3f984bd0eb9 0x349617d82f90fad 0x207a693c3090675 0x80c63f462f8c5e) (w 0x2134232874c9a53 0x1db406b885a9a57 0x141c0988cf09a5b 0x117c3fa4d2f9096))) (q (q (w 0x33c442547f18fe2 0x34c422f884a9a63 0x1fd460487689a63 0x21c4422886d10aa) (w 0x139441c48459a62 0x34be28b8d2f1813 0x34c617d81db18fd 0x2bfc3928bb30f11)) (q (w 0x34ce1578cd09767 0x1d2c3b68d1f0f1d 0x214a68fc84b0ff6 0x1da2429c87108be) (w 0x8846264d358266 0x2bee57d8cf69a6f 0xbc467bc0d305a1 0x31ee25e8c7a9a73)))) (q (q (q (w 0x333a157c2af0ca5 0x34ee4be8c8308be 0x3741ac89f510b5 0x236c04288c7135e) (w 0x212c3a5878f10d2 0x1fc44004d3d9072 0x331c66187869a7f 0x350e1268ca89a83)) (q (w 0xcea6a2c1431489 0x27ec4434d47845a 0xcea6a5c3391a93 0x221c69881db1946) (w 0x17ec00885171a96 0x352e0ea819e9a63 0x4469883371a91 0xbe417d8cbe9a63))) (q (q (w 0x23f45af81a5191e 0xaca47ec5fb049e 0x93c47e832d1922 0xace0088d310bf6) (w 0x23f60d5824d050d 0xcb463481d50501 0xacc12f88fd066e 0x329438842818022)) (q (w 0x31fc44342b3827e 0x88414588fd8412 0x18c28b85fb0022 0x31a447e828698d3) (w 0x145c2fd80110442 0x9161228d1491fb 0x23ec0be82b31a79 0x180422f87fb013e))))) (q (q (q (q (w 0x914144800f0452 0x44443828111fa 0x91465442b39116 0x91600888fd0566) (w 0x4c4697816f1089 0x221c41c84e51116 0xace28b85fb0c02 0x47c0eb82050aa1)) (q (w 0x12441aa8bdd033e 0x5bc683411f82fe 0x19c1218c45023e 0x2f9c031806b00ba) (w 0x18042fd82b3110e 0xabc122833b0262 0x8c428b80110502 0x59c683878e823f))) (q (q (w 0x4c4118811f02e6 0xa042fd82450676 0xcec65482b2823f 0x47e08f8281048a) (w 0x23ec69e417f84a2 0x117c44387fb17ce 0xcec09882810c02 0x222c007811f048a)) (q (w 0x347a0bfc17f1952 0x316427c86cd0c82 0x1804283806500c2 0x59c128828902f2) (w 0x4c408f817f02e6 0x17ec14082450676 0x47e08f82511952 0x33c20bfc30b033d)))) (q (q (q (w 0x117c443883909ca 0x3c2fd888b0a2e 0x337c2948c64848b 0xcc41228211034a) (w 0x3342122c011023e 0x6946548265140e 0x47c19882450422 0x296c66842458022)) (q (w 0xc2c3b642819a0a 0x1e3c09f81390502 0x91408f8333121e 0x18044348011055e) (w 0x9162c38010823f 0x3134443411f823e 0xcdc15480111a66 0x7e41c34281823e))) (q (q (w 0x264414042a9841e 0x47e08f83370022 0xa065e48be10efd 0x28ea157c1530e39) (w 0x147a0d7c24f035e 0xa32159c7a9104e 0xe64303433780d6 0x13b408f860286ab)) (q (w 0x147e25a86ac8923 0x2b0a1e3c3e1078d 0x12ac25483ed095a 0xabe157873c8953) (w 0x211603a816d0189 0xc4c08d8311033d 0x1d400a801709c6 0x117c228800e8627)))))))) (q (q (q (q (q (q (q (w 0x2c043bf48fb88ae 0x243e1f688fa91fb 0x19fc34a829f1729 0x49446388a907aa) (w 0x2c061fe85929587 0xb825cac16d022d 0x2b0a5eec1db049a 0x37453484b1095e)) (q (w 0x181c1c7839910b6 0x27c3a5878f054a 0x20e44438081012a 0x2b0e43988250f4e) (w 0x12741ac893f17a9 0x94453d4bd59172 0x268641c83ed1342 0x2684303838f17a9))) (q (q (w 0x2f5641c885b01ba 0x2b0c097878f18ce 0x21d44098839001e 0x2b0e4438bdd0ff6) (w 0x1b1c34488bd1655 0x15c445f4b2b8d9a 0x22fe59584fd0aea 0x145c6748a851189)) (q (w 0xa9467982890e96 0x2b0c05188bf051e 0x21d44098839110e 0x145c4da87b2950b) (w 0x22cc0078ae11366 0x21d4542845708be 0x13b408f88871072 0x202a3d9c7c50922)))) (q (q (q (w 0x268454049b596ba 0x268642d884b08be 0x11441478457117d 0x1db425a89a11a86) (w 0x3d4074881310b6 0x1a403080d10922 0x1e3a542c7b3023e 0x12d43b680e317aa)) (q (w 0x23ec068885b1342 0x1fec3d9806900c2 0x12462488a851096 0x221c1aac3551071) (w 0xa3c45f44918922 0x23ec40984911952 0x47c033806100d2 0x5143aa44918f66))) (q (q (w 0x1e0a3d9c8fd029e 0x23f6403884b828a 0x268640981450f1d 0x277e06489df0189) (w 0x204c0a78c6d0ed9 0x268408f84910262 0x12464458491023e 0x6260c4818b0b11)) (q (w 0x2b120c5c45f001d 0x5b40644a8580d6 0x19c03485949587 0x55c0aa8710958b) (w 0x2d760a28bfc9657 0x1c725eaca4909cd 0x2946528875f029a 0x31163c681451021))))) (q (q (q (q (w 0x19e419288eb05a1 0x4f43a048eb8d0e 0x84c0e28d4a989b 0x66c5d84c658422) (w 0x16bc5804bb18a46 0xf7c1fe8a189603 0x102c2ca4c6987b6 0x30bc50c4c6d84a2)) (q (w 0xec45b74c2f9436 0x2c860518b20991f 0x160a582ccfb1609 0x1be45054c919386) (w 0x32960688a0a8df3 0x28ba654c6891231 0xe545174cbf8726 0x178637f85e099e3))) (q (q (w 0x1d9a37fc8d31965 0x2845d548d3998e 0x33ee206858c9757 0x341617b8599138d) (w 0x13c02a81ff006d 0x226e5c4889a83ff 0xf325c4c1a11769 0x39c26a4d07873e)) (q (w 0x1bd637a87d09a2b 0x1c4a68fcd2110c5 0x1262690c141026e 0x22dc52e8d2f81ba) (w 0x1d1c66687889a63 0x23f44194ca7994e 0x21ac0a2881491fb 0x34ce0a2880a999b)))) (q (q (q (w 0x1e1a69ec1570e55 0x33343c84d339a66 0x1e1c09b87669a87 0x1cf4099877e9a93) (w 0x4f43994d4d8ebe 0x20540aa874c9a9f 0x279614e89e49aa3 0x144c1dd8a4909d1)) (q (w 0x20c4564d53969a 0xd342734cd999b2 0x34f443544e78696 0x1d1c0a887249a7b) (w 0x34cc42a4b2b9656 0x144c1dd8bd49aab 0xfb455f4bd5969a 0x15645248541161e))) (q (q (w 0x12b441c8b4d0a26 0x292641d880705d6 0x292255fcbd51071 0x20c441d8abf0c02) (w 0x2f5429387cc9493 0x20ec5a68b911aa6 0x1ca2524c8391492 0x25142f84abf843e)) (q (w 0x292652488408be3 0x1c7a5c8c1371a9d 0x2f5640387830282 0x148c0cb8525146d) (w 0x35466a8886a9a9f 0x20343b481370f11 0x18c2ca4d578f66 0x257c0924d5988a2)))))) (q (q (q (q (q (w 0x1d404b80c692bf 0x20e42f78b4c9ab7 0x2032524ca491076 0x1d52157cb2b055e) (w 0x35345c88735028e 0x20ec6a988389657 0x1dd409b881a9a9b 0x1d8c58b87829aa7)) (q (w 0xb741248d4a962f 0x89c29f424985be 0x14de0d385368a7f 0x1fba6a5c0e91279) (w 0x4345df4a499492 0x20ec0ed8d4d1a96 0x1c52086c0111492 0x1e52524c7550296))) (q (q (w 0x1dea6a6c86f028a 0x20ea6aec7db028a 0x20e408685ef169a 0x17be0df8c64821b) (w 0x20fa524cd211491 0x27cc3684a0f941e 0x32545784b4d98f6 0x27cc5464c7b8f9a)) (q (w 0x28c14649f385a2 0xa3c11889d2992b 0x274e0d58b3f051a 0x42690c6410249) (w 0x17843bd4d5f841e 0x16b40cf45e19996 0x258c2224ccb971e 0x35864a184a292c7)))) (q (q (q (w 0x358e31d89930931 0x210441883f3162d 0x22dc6644b17905e 0x17f44364cc9824a) (w 0x359e33f8b749acb 0xc9c10a89910021 0x2da60b68b689ad3 0x194a6b5c21f0e59)) (q (w 0x10544ea4d6d838a 0x108621089d4882b 0x1dc24eac40914ed 0x5143c9814f1266) (w 0x1e4c3a780930262 0x244a6b7c14502aa 0x83c3e449138262 0x337411687d69ae3))) (q (q (w 0x2c4059807d009a 0xafc15d87d69ae7 0x340f58a389aeb 0xb4c24d85e7004a) (w 0x187449f897505a2 0x2a7436686c30d8a 0x217c06e84b309ea 0x115c3f284a7109e)) (q (w 0x2540328097079e 0x6cc00a8055019e 0xc3c08a87d7112e 0x1ffc17183090222) (w 0x20a443d8cff0676 0x960178d750102 0x1e4c01282290f91 0x28343eb40258ee2))))) (q (q (q (q (w 0x35cc08b830b0612 0x1cb40308771004a 0x4fc0a181390e9e 0x205c09889130f26) (w 0xf8441e40259ade 0x2f402b83b506ae 0x337408e8117086a 0x21f4115802f0616)) (q (w 0xd5c1ee883c823b 0x5406680570706 0x1fc03e87d7045a 0x6ce08e8d7510fa) (w 0x31408b801519c1 0x6ce08e8d750366 0x444489cd470fad 0x1f5a51ccd7500fa))) (q (q (w 0x31400a80431a4e 0x4746ba81b31472 0x50c09c872d0ee2 0x205c09881290f26) (w 0x31208ec0251ade 0x424082833b0086 0x6ce1e4883c820b 0xcec0908049175e)) (q (w 0x5400b87d70612 0x35d443e80c50192 0x41c03e89129473 0x4166ba81051472) (w 0x244e063889f00ad 0x35c400881d7111d 0x1cb43b881050456 0x205c09881430272)))) (q (q (q (w 0x41608e80251ade 0x41408ec12d0f25 0x472082c0250262 0x94082874f027e) (w 0x11c09040258262 0x47601b804e820b 0x9451cc60110d9 0x33fe06e885e99c3)) (q (w 0x21b21dbc3b70aa9 0x4c448a4d278bf2 0xf2c1af88889a8f 0x94436887d0f9a) (w 0x1e4c09b87710a02 0x21b467088171a8e 0x20f2280c83d004a 0x21f4242888f072a))) (q (q (w 0x4c428584850782 0x94436887d0a02 0x4dc67187928783 0x205c1e080310ee2) (w 0x1404285848519c2 0x94436887d0262 0xf041d881b28783 0x1404098850b090a)) (q (w 0x6ce012886d10fa 0x21b40d983e31079 0x2a9c3c94025804a 0x205c012872d0282) (w 0x52c3b880e319c2 0x9439681410f26 0x1e4a012cce1102e 0x943a7813d1a8e))))))) (q (q (q (q (q (q (w 0x1f5a012cce1102e 0xf2c1cd41b38556 0x2a9e2fd88168783 0x84c2a88a590795) (w 0xdf45264ce183b6 0x192c40543838706 0x327e1268c9e9adf 0xe7607a80650739)) (q (w 0x125a6b8c1db1235 0x1b3a6b9c6ab1326 0x25742214d7781a6 0x35ee1f9849c9af3) (w 0x127237cc6f91731 0x84c0084a5d94ba 0x1cf404387d09afb 0x7cc0f582d29aff))) (q (q (w 0x7ce32686f483d7 0x4237ac2391315 0x2c6424c498b919a 0x360e1f984989b03) (w 0x36163ff82730fe5 0x33266848cc90fe5 0x2cda66cc13d19b1 0x2a6c4034b3783b6)) (q (w 0x27e64fc82d49537 0x74e1c886a303a5 0x12740f3802b074a 0x1aec16a82d11a5e) (w 0x162437486e70c3a 0x144c41c439181ba 0x12f424046a39076 0x1b6e0eb86da9b0f)))) (q (q (q (w 0x426c4c1370ec5 0x137c4b64d8b966e 0x363e25984f89b1b 0x2e326c8c2fd05bd) (w 0x75418b4b8d80d2 0xf2c1c98aea862f 0x2932575c8f70792 0x126a6c9c35706be)) (q (w 0x1a2c32f4d95896a 0x1a2e4fb8bf08cbf 0x27de18182ff033d 0x2fb465985c31731) (w 0x258435e866d011a 0x1ae61f986b90dc6 0x365e22c845d0d29 0x192a6ccc0630e01))) (q (q (w 0x25ce23084fd12e6 0x25fa6cac0d71b29 0x2eba1e9c3d307ae 0xdf61e483cb06fa) (w 0xc9208fc5ff023d 0x145452b43d7915a 0x76c5af81ab00ca 0x1404139885a915b)) (q (w 0x3c040826d17c6 0xd7c1ae80c718be 0x12b43e684cd002e 0x1f46c684850a16) (w 0xd645f4838f033e 0x472280c3e30796 0x1b208ec3af002e 0x9d26cdc0c904c6))))) (q (q (q (q (w 0x99c6cd80b700c6 0x26cc1b48d1919c2 0x202a133c3cb073e 0x99c0274ce19a92) (w 0x10d40cf803704cf 0x28cc51883570866 0xebc1be811d0ad2 0x14041f18be90bf2)) (q (w 0x1b741f98d729b37 0xfb43e084969ae7 0x35cc012824b00da 0x22e407d876e8f83) (w 0x1b4125802481f7 0x1f0407d83ed07e6 0x338402780bf0172 0x2a241ca83b3033e))) (q (q (w 0x115c23c8485001e 0x4ac2808d9b0a16 0xf2c1ac8be9071e 0x12f43b740b987c6) (w 0x305406440fb9126 0x14060de81db090a 0x1e443b781371029 0x1840cf805b0a02)) (q (w 0x121428547c181ee 0x128625083931173 0x1b7422188430f0d 0x200414c87ea9513) (w 0x8f450583891b37 0x1ac4336861d0f22 0x6842c980251512 0xbfc52d843100d2)))) (q (q (q (w 0x30c171826504e2 0xe54018804f0242 0x13fc23c8485001e 0x3441e5835908ae) (w 0xf8c2fe8be90942 0x256c3e644ff80fa 0x13fc285810b8216 0x338c25087c1033e)) (q (w 0x2e65f483e30172 0x3dc030805b0a01 0x142c5bc819f0216 0x1e4207bc3e317d2) (w 0x296c11e810b94da 0x13c00780c3033e 0x11e424283950766 0x2fa406880f708ae))) (q (q (w 0x2e41f183cb06b2 0x217406a876e81ef 0x363411e810b0f22 0x30c05f819f14b6) (w 0xe541d9804f001e 0x2fa422b8479090a 0x2e41f183cb06b2 0x10d4133410b81ee)) (q (w 0x13a401b8a310866 0x2222133c3af023a 0xca433f89531966 0x13a6139880a8943) (w 0x12843f044ff902e 0x2f8c6c284ff0caa 0xa3c4e7826d0102 0xd7462f80c7001e)))))) (q (q (q (q (q (w 0x1f3403e801706be 0xebc0cf856904ce 0x3dc085850b095a 0xd645f4838f0bf2) (w 0x88c05c83e30796 0x2e61148215044e 0x142c266811d1465 0x3de1f18393090a)) (q (w 0x88c07b8ce30171 0x1dca05cc01117d2 0x203207bc819026e 0x1c04008410b9792) (w 0x172c2c08440823b 0x2e1c31e88bd12c2 0x99e23280830d9e 0x32ca1d7c9471a71))) (q (q (w 0x13fe22184a192ba 0x1406659895716e1 0x1cec3ff808712e5 0x213a32ac7f30fea) (w 0x256e04087c191e6 0x21f4040808d0f81 0x2de60b68c3e8f83 0x314064838b144d)) (q (w 0x289e07481168717 0x3bc5c3cd17025d 0x41602581049793 0x232261fc2150d19) (w 0x5e402b4c5f895a 0xdae1b5844099c7 0x1e3c434813f0e95 0x42e09e810a9b0b)))) (q (q (q (w 0x367614087470f12 0x367e193893b0dad 0x20226d0c3b3006d 0xeda6b7c8171ade) (w 0x237c3c443ad875a 0x31166228866876f 0x3a6d1c6df1065 0x76c2a84da586c6)) (q (w 0xf8c41b83569b4f 0x273c0cf4da987ce 0x21c2214dab837e 0x200a6d7c4611b5b) (w 0x23e41e645438a86 0xebe1d78a6e91f3 0x1b5a6d8c8f906ad 0x36ac14646d78b02))) (q (q (w 0x7dc1278be319be 0x339c0348b8b147e 0x327c0fb8d1699cf 0x36d60d580109b67) (w 0x1e0a593cb270021 0x36d441c4c4d989a 0x4f423289549b6f 0x28c3c18597105e)) (q (w 0x201c41b809f19ce 0x20fc68b82e3023e 0x330415a82b70e82 0x345c1348c9f03ee) (w 0x36dc51d8b5f051e 0x36ac64c8984905f 0x6fc1278a3f03ee 0x17b4545498584d2))))) (q (q (q (q (w 0x341a51dc24f0b22 0x281c0d789990a62 0x6fc1368c990b16 0xd44146898501ea) (w 0x339c2e985ed123a 0x162e12782890a46 0x3d40d785311635 0x162c5c58cbd170a)) (q (w 0x148c673826d1932 0x93c1468289037e 0x28ec5628b8a835f 0x6be1278289035e) (w 0x181a127c06514ad 0x6a40ef858b8a9a 0x327c0518b5f115a 0x339c1388db31932))) (q (q (w 0x6bc68b824f0a46 0x77c289858a8353 0x9c40d4828318ca 0x28c6738c9f1b66) (w 0x6bc68b824f0a46 0x117c27c41a9905e 0x8b415f833a835f 0x1dfc09a871c83bf)) (q (w 0x42a09aca490ebe 0xf946d4410b814e 0x77e0bc81de849f 0x3632141c2ab14b5) (w 0xeec647458b82ea 0x2e60bd80b8905f 0x1052456c18716c5 0x10ec54444158682)))) (q (q (q (w 0xaa60c982a8930b 0xaa251dc5bd0921 0x180443542a98446 0x232622f88c8947f) (w 0xc1618283011931 0x219a4ffc9ff0ef5 0x255c4834a578bf2 0x2a26359838894b7)) (q (w 0xfee45283fb0791 0x128a545c0d70ed1 0xfcc4f04b5f87e6 0x2e163c3879516c7) (w 0x2e2e5f28d350e8d 0xbac5ba85f10d01 0x4c408d8b2a98cb 0x3240bc8018991f))) (q (q (w 0xc1c6a540cb8196 0x13140e48ac882f3 0x327e3318010860f 0x1df43cb87370efd) (w 0x3743f74cc18f0e 0x19e2673c7831062 0x94c2ca461b8c36 0x353440c4d078816)) (q (w 0x35364ff87949a6b 0x16ea6c6cd9b0f9d 0xa645b84d9b885e 0x1dfc10f87149b53) (w 0x2112660ccc11b57 0x23146ad4db3812e 0x36e625988409b6f 0x268c3ae82f71005))))))))) (q (q (q (q (q (q (q (q (w 0x36e66dc88309b77 0x2052055c2eb0155 0x236427d4dbd9422 0x2f7c0788dbc91b3) (w 0x12744a182d49b7b 0x11126dfc3f30472 0x35ca4aec27f12ba 0xf241e5838f06b2)) (q (w 0x3706118896e9ae7 0xb541758239112d 0x326c44b4dc385a6 0x20340a587249937) (w 0x13620a5ca510ed2 0x7c430644d9880e 0xc940db85e70d52 0x79445641f1864e))) (q (q (w 0x1aa616882cf004e 0x2fe20f7c37103dd 0x77a528c223044e 0x69c3c74dc58ef2) (w 0x29444fd87909b8f 0x367417e8be49b93 0x371c54b4dcb8f12 0x2cac17f8a510422)) (q (w 0x37226e3cdcb0c02 0x3a45494dc9832a 0x371e6e38dcb8f22 0x371c5958be518ed) (w 0xcec15d8bf698ef 0xbe417d8bf897ef 0x2fde1148dc517ee 0x2fa43318da100a5)))) (q (q (q (w 0x355c3c18dc587c6 0x371e0988c7717ee 0x355c6e380b90f05 0x4c463b8bf70f1a) (w 0x372454b8dca97ef 0x1d45134a9797ee 0x1d545958a60944f 0x1dfc39a82a50efe)) (q (w 0x143c32f823a94c3 0xfcc5c289690b06 0x1e0a11dc7950f0e 0x8ec3c2809d1a02) (w 0x1c0c4e082770542 0x1dfc17b8795151a 0x15cc191465f823e 0x11e43c24b858b92))) (q (q (w 0x2e14150865f0476 0x1a244e088bd14c2 0x2a3438687030e12 0x1dfc17b827713ba) (w 0x1e543cb8755023e 0x197e0be87928477 0x13743e685fd0476 0x8ee256878d1466)) (q (w 0x2d32530c9431415 0x2fdc0084b4d8472 0x27243be8b859492 0x27743bf8d4d169a) (w 0x12b42fe86010f2a 0x13743cb8a330f0e 0x1dec3c687cd0eaa 0x1e3c0be87930476))))) (q (q (q (q (w 0x2fde15d833a8477 0x31a52ac8ab14a9 0xca2066c0cd04d6 0x331c3ae4c77826e) (w 0x1dac26e4dc781aa 0x371c3f944dd89c2 0x358c09244e19986 0x1d8c17488069987)) (q (w 0x1f440a087189ac7 0x202c0a087229b8f 0x248649087d89b93 0xa943ad811f0ebd) (w 0x31344034dcb853a 0x13ec0f784f8989b 0x19fc3618327064a 0xba431d88a90c66))) (q (q (w 0x192c4ca84a283df 0x372c39944a387e6 0x37362898ac49b97 0x373e1fe847308a1) (w 0xff45768a7319a5 0x1d1c0a7873c87fb 0x51c3b44a738e66 0x1f6c3678788828f)) (q (w 0x2ac41c1835699a7 0x1bae37587ea9563 0x190433688b704fa 0x13f42b885cc9ba3) (w 0x374436686fd1ba7 0x4440c87d103e6 0x13b4085881908d6 0x374639e87d10106)))) (q (q (q (w 0x19b413e8cb30dd5 0x2e5c40346eb8106 0x1bac36684fd079e 0x20642358dd11016) (w 0x13b408581f30fa2 0xdd4210410b8e7a 0x42e08580108dd7 0x2a3a572cae505a5)) (q (w 0xbe44954a8f85f2 0x371e6e3877a9257 0x37461f986b91a5d 0xd5a6eac5991731) (w 0x2dca551caa3188e 0x12725b9c40316c2 0x324c4234c4781ba 0x148428d885710f6))) (q (q (w 0x324e22f843e908f 0x1c8c3978b630e61 0x37266e4878696c7 0x375e3c988c710d9) (w 0x45a6ecc2a5117d 0x22da023c04b008e 0x842455cb711156 0x10dc57348bb9176)) (q (w 0x1940308a1095cf 0x1e3409b876a9bb7 0x26cc1ab4ddd9022 0x355c09a83e707ca) (w 0xf9608f8ddd1656 0x2c3c443899b1075 0x104c035828d14b2 0x142c04e84511462)))))) (q (q (q (q (q (w 0x11e41f285f91bba 0x47c6ab81311656 0x266c1e4810c9337 0x142c6ee8a331462) (w 0x11e41f2809d08a2 0x47c6ab81311656 0x30dc1b08b209337 0x142c2fc899b06ba)) (q (w 0xf9404e841308f2 0x47c5958d570262 0xd2c00b81fe86c3 0x47c09a8b2b0262) (w 0x355c473813483ff 0x13846c043e5823e 0x266e118824d13c2 0x33ac3e381f90aa1))) (q (q (w 0xa3452c896f00a6 0x240401283f31336 0x354c05c800f084e 0x17f407b84ad0bf2) (w 0x67c2858a3319c2 0x4d450b8d570506 0x47c6ee8b2b0262 0xd840ff83e506d2)) (q (w 0x7fc098850b0052 0xf9608f8ddd1aae 0x4c41f285d50909 0x4d405c809507c6) (w 0x47c6ee8b2b1aae 0x1b845ed82888bab 0x1b7430886ab051e 0x945d08ce107e6)))) (q (q (q (w 0x116a308c00f023e 0xda4308825111fe 0x2cac2fc809506b2 0x3dc473811f1aae) (w 0x175422b8485090e 0x17e46a983e503fe 0xd846ee8b2b012a 0x47c09a8d5707c6)) (q (w 0x1dbc68c876c83ff 0x421b0c433084e 0x1d8c6e8875d1b8a 0x13943508a4c86d3) (w 0x1dbc1b48d491466 0x4c401285fd01ee 0x17e405c83e3095a 0x1d6c5c8876b1492))) (q (q (w 0x1d5418f8d5703fe 0xea451943698ec6 0xea63b580b907c6 0xea42858ba10909) (w 0x14a1d4c76b07c6 0xf8c2428be90766 0xece3b587630172 0x142c61b83610051)) (q (w 0xf8c09883a90766 0x2e443b58a490bf2 0x1d8c3aa831f1aae 0xda41d9850a8053) (w 0x2e446ab83e30052 0x1d54098831f1492 0xa0c3ad40298ec6 0x1d543d1808d1a16))))) (q (q (q (q (w 0x2043b98a8700f2 0x9cc22b845f1a22 0xd8c1ab87651ae6 0x26e41c7835906be) (w 0x2e5c1e483cb0ece 0x1dbc3b681bd0db6 0x1da43b580110ec6 0x33cc2eb8ae080f3)) (q (w 0x4410a89d084e7 0xd8619283291b76 0xda600881ab0ed9 0xda41454287850e) (w 0x2dba143c28700c6 0xea624984ad124e 0x1a044ba82eb0d3e 0x1d7c5ba8687126a))) (q (q (w 0x17f43b487750bfe 0x282c3b843b38bee 0xecc3b384e118ca 0x1da45ba867f0ce6) (w 0xb2c143875b0bfa 0x1d7c2fb877505d6 0x25421d9c1230bfe 0xf9650586730ade)) (q (w 0x17c4362857509f5 0x26e427083e50ee2 0x1d6c2fe87690ece 0x1dd417582cb050e) (w 0x48c2ff875f0bee 0x25c23f8a4687cb 0xea42ba8668884f 0x1ccc2138765011a)))) (q (q (q (w 0x1d6c2fe876919b2 0x17dc3ba82eb050e 0xea61f285ff0ebe 0xea406889270955) (w 0xea61f28493081a 0x17dc3ba82eb0acd 0x1dc411c85ff0ebe 0x2622213c2870eb6)) (q (w 0x234399800f08fe 0xea421380810106 0x4410a82870eb6 0x4ba1d4c3b307ca) (w 0xb4c1d9c0d1157a 0xc9433f89530ce6 0x24540b08733052e 0x84410781a103a2))) (q (q (w 0x85410f80110e26 0x1dd417582870eb6 0x1d542ff875f0bee 0xecc38b43e58752) (w 0x84410781a103a2 0x19fc4a982870eb6 0x1d7c2fb877516ea 0x144c5d343b38bfe)) (q (w 0x1e43b7876d0ee2 0x88c113804b1a16 0x58439982970766 0x1d7c2fb85fd122a) (w 0xece143875b0bfe 0x1d9c2568bdf0b19 0xecc38983f50dda 0x24d42fe87690022))))))) (q (q (q (q (q (q (w 0x17dc3ba8b750d0e 0x1d541f285ff0ebe 0x24546ab43a98752 0x17f41d483b38262) (w 0x260c53943a98bfe 0x24da1f2c13102aa 0x194171832518b2 0x17dc688812f1a2e)) (q (w 0xa5c3b483e501de 0x1d7c143875b0e66 0x3bc4ed85ff0bfa 0x109e1d4875d180e) (w 0x1dbc3808b151525 0x121e2fb85ff1816 0x13861d4875d0022 0xf2c466853118fd))) (q (q (w 0x34343b1891b0cc6 0x17f43b485f7079e 0x29dc007456783b6 0x19a404687630eda) (w 0x159c3b745d58eb6 0x17f43b480110baa 0x18403489b9050e 0x355c27080d101ea)) (q (w 0x17dc2fe84270eaa 0xa1e1d4875d0bfe 0x24d427d88a30ec5 0x17dc1b083a98d0e) (w 0x17fc3af85fd0ed2 0x52a1b0c287051e 0x17fc2fe83610cc6 0x1dac2f78d0a86c3)))) (q (q (q (w 0x76c3b74427850e 0xa1c1b08427182a 0xea419243618022 0xa1c14785fd0ed2) (w 0xd842ff875f1b76 0x17fc2fe83b30bee 0x12b45b78c2286c3 0x17dc2fe876906c2)) (q (w 0x26e455a8a7886c3 0x17f43b480f50ece 0xd841c785f70eea 0x164c03c87708753) (w 0x17dc2fe806700d2 0xf3c68682870ba6 0x121c2fe87690752 0xf946ab40798022))) (q (q (w 0x17fc3af85fd0ed2 0x17dc61886848753 0xea403c80d1139e 0x1a121f2c5ff050e) (w 0x3444e785f7049a 0x17fc14383a900f2 0x22d4674800e884f 0x175c147867f12a6)) (q (w 0x273c2fb86850462 0xa1c1d4807901a2 0x1d6c1f287550bfe 0x27ec3b74079884e) (w 0x1e419482150022 0xa3c2ff875f0752 0x12cc34f4079850e 0x1a1c4ba8935124e))))) (q (q (q (q (w 0x17f43b483250d02 0xd84143828f0eea 0x17dc2ff875f1b76 0x17fc2fe83b300f2) (w 0xa1e0ca8a2c80f3 0xd86206824b0b29 0x163c25385eb0a81 0xea6562840d1496)) (q (w 0xece1478a850cb5 0x1d545f689951a5d 0x117c399875d024e 0x26e43b48503151e) (w 0x17ec300875b17de 0x1d9c5628773023e 0x1941f680790752 0x16442cb840b0eca))) (q (q (w 0x4a46ab412780d6 0x1e41d943e58262 0x4c409480288767 0x242c3aa44278ebe) (w 0x19fc06488a902ca 0x109c4aa8b7108ae 0x140c3ae8dbb0e66 0x116c5a5875b05ba)) (q (w 0x1dcc2fc877517fe 0xfb41d48767158a 0x1d94202805f00ca 0x16442cb80790816) (w 0x49c3af83b300d6 0x121e22f88be88b7 0x1dcc22d876907ca 0x102c3b28065158a)))) (q (q (q (w 0x49c3af83b300f2 0x163c0dc8762824f 0x196c36743b3824e 0x1d6c03c875f084e) (w 0x26c40d38d0a87cb 0xf94640820f0422 0x1db40978755198e 0x2b143b5876f0eb2)) (q (w 0x1d7412880630462 0xd341d4876704a6 0xecc2dd83fd0eca 0x1654125858f00f2) (w 0x73c2a24127824e 0x144c3b741cf871a 0x28ec0d84127824e 0x2a24194438d8382))) (q (q (w 0x1db21d9c6890cda 0x2dbc4dc4127824e 0x2f643b143e5895a 0x116e00784278eda) (w 0x1e43b984e188be 0xb8c2e0454188ae 0x2cdc5bb86810d06 0x27044f0456783b6)) (q (w 0x8e4280867f087a 0x1dbc2b3875d16e2 0x1d7c3ad865b0eb2 0x49c3b887750cb2) (w 0x18042fc84270eca 0x1dcc22b85410ed2 0x4bc469458f80f2 0xcdc03389d31422)))))) (q (q (q (q (q (w 0x2df4146875d1b76 0x1dbc3b687630eb2 0x1d7c2c7809506d2 0x109c3b284650e66) (w 0x15043b486010bf2 0xa3603c877308ae 0xa3409889150051 0x1da2146c45708b6)) (q (w 0xa343af860109c2 0xa3622b80790ee6 0x17c34289cf0191 0x1dc342436980d2) (w 0x178a03bc36900da 0x1db21b4c3230aee 0x4bc04f806712de 0x36ec3df4427813e))) (q (q (w 0x109c3ac445b8eea 0x1da46a388be884f 0x109c32d828d0ee6 0x36ea270c75f00f2) (w 0x245409887bf0ace 0x17e43ba86590ede 0x109c32d875909c2 0x1e43b981270ee2)) (q (w 0x116a213c75f051a 0x1dc445f87690bf2 0xa3403c8773024e 0x19642b3876e88b7) (w 0x22fc3b485f90eea 0xa3403c8773024e 0x1db222dc75f08b6 0x372c32d8095167e)))) (q (q (q (w 0x1e43b9845b051e 0x239a22dc7590ebe 0x1db43b180291b4a 0x109c22d8d57026a) (w 0xe641f244278ebe 0x2c0c3b1876f1372 0x1e43b986010ed2 0x1dc42fd8775051a)) (q (w 0x364a093c427024e 0x160c1f68add07be 0xa362ad84e50a1a 0x1b22213cd290aa1) (w 0x346222dc56f0aea 0x87c40a44e18ba2 0x20c45b45418e56 0xd8c5de8db08ab7))) (q (q (w 0x5fe184817e8acf 0x309a2bbc6bb092d 0x17fc448458f82ba 0x86a2e9c46b0b83) (w 0x205a2eac1250076 0x5de0bb81751ad6 0x76c6588d2516ed 0x1f922ebccdb0a2e)) (q (w 0x494040896f0f82 0xc9c33f883d1152 0x117c5f845eb902e 0x18462fb88948bdf) (w 0x269a32cc38f14f1 0x17ec40b8c0708da 0x1a860778a928cc7 0x19345ec8437117d))))) (q (q (q (q (w 0x17dc0d589b7112a 0x30844448a59107a 0x57c0ad886d045e 0x24543318025134e) (w 0x2824109820f063e 0xb8c3e486a10f92 0xa9423588be886f 0x57c43685f7112a)) (q (w 0x10da350c025134e 0x1d3c3e486a103b6 0x10de55389150cc6 0x98400282cd0cc1) (w 0x494057827b0042 0x20a4041829d0cf6 0x376440b42cd88d6 0x22f416687e5023e))) (q (q (w 0x1b1c320862d0cda 0xb3623584fd0d9a 0xa3c19b88fb117d 0x6ac40b8587012a) (w 0x17dc44a8025023e 0x213a331c7c91112 0x1a8622b845f17b2 0x28443ff88b710bd)) (q (w 0x2aec1f680d11526 0x1b263e4808d17da 0x17ec40b8299117d 0x1d3c33187e50d42) (w 0x225441e8025059a 0x1d3a166c8890bee 0x110c3f280850cc6 0x1bcc32089670d92)))) (q (q (q (w 0x104422f89970dfa 0xd7c1b18357109e 0x1cb40de83cb06b2 0xf641ea83d10ae2) (w 0x21f441482cd079e 0x20f401285dd05c6 0xb3644485f7112a 0x104621b87931a4e)) (q (w 0x223c03180610e01 0xa7413e44378f92 0x29bc3e0883c8cc7 0xb4c3f2867912ee) (w 0x83c10881d10356 0x34c17881310f92 0x1dc43ff88971112 0x8c42f546c98f26))) (q (q (w 0xc9c33f867305a2 0x34c17887c9063e 0x10a41ef45eb842a 0x130c4748b9710da) (w 0x8c403784ad1936 0x1f0453783af0c76 0xcbc3f2888f107a 0x205c08f8c81066a)) (q (w 0x21f436488890bd6 0x34c44b81310f92 0x1be3ff87710f26 0xc9c27d8c89102d) (w 0x24fc34486c3065f 0x2bcc24d856d0d7a 0x2e5c42f8c9b01ae 0xbc409883c9071e)))))))) (q (q (q (q (q (q (w 0x225c3b8888f042a 0x10a6633885e866b 0x17ae43e80d101ae 0x7a400f802d03a5) (w 0x264c08182d30936 0xcba00fc633128a 0xb609886810d8a 0x7c42f80f118cd)) (q (w 0x17ac098887d005a 0x2f7c4744103911e 0x1cb408184ad1936 0x223c19a83cf0096) (w 0x225c3b882f1042a 0x74e2f5888e8207 0x205c396821f0e2e 0x7a6098816b02d2))) (q (q (w 0x25143818bc30059 0x4c4169845b0ce6 0x7a443684c303a6 0x1f24081820f03a2) (w 0x225c3ff877105e2 0x11946d6402d80de 0x40e016883c80df 0x7ca0e9c2bd04e9)) (q (w 0x35a42fe850b090a 0x22241f181bd095a 0x15bc447872d0bce 0x205c192887d043e) (w 0x2401c89d683d3 0x1cb4092829f042e 0x5c40ba87930e9e 0x20a43d5810302be)))) (q (q (q (w 0x20f210bc2cb10f6 0xc940db821703d2 0x19cc4bb867f0e06 0x1c5c17582d30cf2) (w 0x7a62ee8601102e 0x12b42598b5510bd 0xa7e3e08124842f 0x190414f8c170f25)) (q (w 0x1f9410b84fb0d9a 0x130c46c432f823e 0x2224197877105e2 0x2fcc3eb83d9111e) (w 0x1f2411082250452 0xc7c41e81e910da 0x24d4381869e865f 0xcd616986790ce6))) (q (q (w 0x7e40e58d7514c9 0x15419d820f0796 0xf64396817300a6 0x2452319c7c9079e) (w 0x190414f879302ba 0x1dc431984fb0d9a 0x21b419a82e305e2 0xcbc08f87e503d2)) (q (w 0x319c447432f907a 0x1dc442f80eb10fa 0xcbc19ac4c30966 0x222441e81e910da) (w 0xbac19a845a865f 0x20f419788170e2e 0x74a197c1e910da 0x10444f541d380fa))))) (q (q (q (q (w 0x223c40b832f112e 0xcbc44b85fb042a 0x6ce15a81b2866b 0xad63e483d917e5) (w 0x1d3c3f281b3167d 0x1f240408085011a 0x18ce66a87d68367 0x7440ed81e90ffd)) (q (w 0x19143f241e98f92 0x1f246eb808d0366 0x98c4b746458246 0x1d3c23586108d93) (w 0x2cdc5b887fe8c23 0x1c4e14c80250f92 0x1c5e1e783cb1079 0x28ea399c1ab16f9))) (q (q (w 0x269c19347598356 0x1a2436184fb056a 0x365425a86bd127e 0x32741c7839910be) (w 0x85401287c90426 0x223c41e80f90596 0x2dd435a8a78856b 0x225432688be8597)) (q (w 0x2224308899f0bee 0x1f2401282cb112e 0x8a460b8c808597 0xe6442f82cb102e) (w 0x21f41098c9d071e 0x11b444782150f92 0xcd40e882b50ee2 0x301215ac83d004a)))) (q (q (q (w 0x24d452242cb886e 0x205c14b83290d0e 0x1dc45b2815d0e5a 0x854012812b0bd6) (w 0xb2c3ff82b501a2 0x213c4f6883d111e 0x24c05087e50e9e 0x34409784ed013e)) (q (w 0xad616587ff056a 0x24d4057804109f9 0x9f44f6866b0c56 0x2844ac8297109e) (w 0x94040809f0fca 0x8440d0874f09da 0x1cb440b87c9056a 0x4bc0958b6502ba))) (q (q (w 0x22f46e9404181c6 0x19e433b829d126a 0x17dc3f282d3112a 0x225c0d586110822) (w 0x1dc42f5832f1112 0x940ed87ff0082 0x84410781d10e9e 0x20f444782b50f92)) (q (w 0x205c10f89ea8083 0x4b401681630822 0x11b4012820f03a2 0x2a1c39682cb0ffe) (w 0x1043e482b50126 0xb641e80d1111e 0xb601685470081 0xa7a020c3b30d61)))))) (q (q (q (q (q (w 0x9443e8c6719fe 0x1f244fd87ff107a 0x1f94447802d0f26 0xb4c1668896856b) (w 0x217c06e82cb865e 0x7443ff883d18ce 0x1f2443e820f13f6 0x223c0168793004a)) (q (w 0x264415a863b128a 0x1ffa15ac8890f92 0x83c4fd81d10596 0x1f9414f863b128a) (w 0x1f24030806712de 0x222415a80d1004a 0x20f4447802d0f26 0x375c322895a853f))) (q (q (w 0x1e4c276802510fa 0xad6444883d005a 0x213c11181b312c9 0xf641ac83630e5a) (w 0x943e482b50e2e 0x20f414f802d0f26 0x6cc69042b59112 0x1cb4427870d0446)) (q (w 0xf642778bd90d96 0x20a42b683d107aa 0xb43c9802510f6 0x17dc44b8457053e) (w 0x20f415a86a1112a 0x19a20d9c8890f92 0xb43c98025042e 0x1a8444a85f7112e)))) (q (q (q (w 0x6cc444883d056a 0x1f9415c85868367 0x340442789ed011a 0x1a8444a81b30102) (w 0x20f444482b508ae 0xb43c984ed0f92 0x217c1cc82008367 0x7f454987ff01ba)) (q (w 0xa7c01687930f92 0x18ca10bc1b301a2 0x76c54982e104ca 0x85c0d980d10f92) (w 0x1ffc06e8428842f 0xb43c9887d042e 0xb641e81b301a2 0x1b0c2218bcd09f9))) (q (q (w 0x6ce31e88a912c2 0x24d425f83d309f9 0x2dd41758687130e 0xb6016888e842f) (w 0x28bc14fc3db1689 0x21f441e836317b2 0x223c427802d10da 0xb2e0168d26856b)) (q (w 0x28e2166c02d1ac9 0x22a448f432f805a 0x1d3c3c9867f01ba 0x5c40af8b750e5a) (w 0x94081817702ea 0x225c3ff802d10da 0x3440f482128207 0x21f44fa8c6714b2))))) (q (q (q (q (w 0xb443680250f92 0x5d641e889709ca 0x34406e812b0f25 0xcd64cf87c882ef) (w 0x1e4c1098ad10259 0x19fc45489531216 0xcd43f287130532 0x217c081817703d2)) (q (w 0x225c197881702ea 0x1f24016886d004a 0xb3444a87ff056a 0x96016886d0bf2) (w 0x8bc1c488ef0f25 0x233466a8a070342 0xa6433f895313f6 0x1f942fe88950e26))) (q (q (w 0x10dc15a802d10da 0xb2c2eb8817112e 0x2cfa016c0250f92 0x10dc01681ab19ae) (w 0x941658cdb03b6 0x1f2401285110f92 0x22da012c889111e 0x2c2432084ad191e)) (q (w 0x202c6b780dd0d62 0x202439e84650efe 0x7b4607402d804a 0x206468c802d18ce) (w 0x67c156826d0b4a 0x25402c8211038a 0x325404f806500c2 0x6ac408899f03ae)))) (q (q (q (w 0x20408f85610fd6 0xe42016ccab12de 0x2e044cf405987e6 0x35b401688110486) (w 0x1ed44c8811f0f6a 0xb608f8815023e 0x23b451741039026 0xf7c3a687410e92)) (q (w 0x5d623787490e82 0x5d43a58bd90e81 0x5de608802482eb 0x7a625784b112fd) (w 0xf7447c80311351 0x1d1c48a8be083db 0x2c9401242b58262 0x1d2c1a287408597))) (q (w 0x2d0c5f242cd8e9a 0x17c4012432f8262 0xd163258744866b 0x1e54397814310dd) (w 0x1cbc376886e87ab 0x1d14232886087bf 0x1046221844507e6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(7,1753174),(8,174),(14,2535548817783202240660741470543901),(15,8457992613195251348008216243159057),(18,1982578),(20,5829873736667206262812),(22,15503646784),(31,12215115830),(32,103668599058188042988945439),(35,63173310847859545213141137),(44,34760233285634434651275295),(55,12618117929805699014681),(56,58654213782778251633642296189116481565),(59,41875063343124737692696056433512489110),(60,16711385116),(72,1445724207648178236),(76,972895731106570441),(84,9298217483321558556817),(85,37782916774043986778521632),(90,119307683184793),(92,8412728721339046895761),(101,534850550383536977367725686932),(102,7969808679346279465096),(112,222849156487367541195838406662),(114,123707608785053),(121,986391134678106271),(123,9150449837458353037343),(125,1135035759427559515),(128,309514329630138465305336471574),(129,12886401088),(130,66498631664601462463430801),(133,5030619471559233034823523358998559),(134,1094496220117393614),(142,129205167079578),(143,1581239),(147,1277980),(154,864778000343892001),(163,8264843959344669401113),(165,1008911880117420065),(186,123709487775768),(187,1058472919313989746),(188,139104529899677),(190,16308748318),(191,1026926830597505181),(196,203417369329699),(197,117655865139289),(198,213857696276486),(199,1040432130981044275),(200,14905419600110310195234),(209,1053969318881452207),(212,16308986039),(214,1121523315976560841),(215,12987052816778924843040),(217,86748064946293707244830742),(220,139104664576207),(222,129206509478033),(231,16644907145),(233,75264635128894884081279129),(236,1139539913509134509),(239,869298093518168209),(240,130305752514731),(241,1040456322452676775),(244,117269494288334069109948482),(245,1414190210337841178),(246,7637875372410832879761),(247,390660774542806199975480254115423709274138),(248,64475265903537215234865257122017591328),(249,1116998272919207993),(253,1094503917571096749),(255,7637776292119451017247),(256,129206173704365),(258,16913375373),(267,528139004677211781937263213393462801203217),(269,117570471193471488694116358),(282,133605428519099),(283,1121523315976298665),(285,1013431425616298014),(286,14564114486),(287,1378164162030895155),(288,8412701696994047139994),(290,15503655095),(292,73450656103665879947215002),(295,123709286916241),(302,8412728729038447386839),(303,1117019716348993711),(307,20106906128769766346185588702034739225),(313,136905506873527),(320,864778000075071521),(321,12282405017),(323,105565264421008),(326,61481906554174121685688113220847304819),(335,1058469621383405766),(340,788225053284302993),(343,1008911879848984609),(344,869296444452053046),(345,70726772624412777812230184),(346,1008889883777048600),(356,1116998273120706712),(357,1017933926738837618),(358,120410952892440),(377,9187573052624927580329),(386,1139535512979595432),(387,1040455770481967273),(393,626466574553785706363132977289),(395,106115422871725),(396,136355079921832),(405,123615100291544634567647238),(407,968359691992965153),(410,1032479775902164654429017956383),(411,116010759012502),(418,846816878936697266070224044054),(420,14794739153262386675778),(426,129208053096662),(429,179225227747334),(432,133605831172277),(435,1035946125889749142),(436,940931148534666672970196811832),(437,35063091916325800731099158),(445,1026941125456904346),(446,1026942225639669967),(447,1094502817254269082),(449,1058466323519627465),(451,6494010606654292369548),(452,11437373169657520111647),(453,564567458592767445992035500180),(454,1035919732711039073),(456,34760233285631685872205855),(462,1053962723153895575),(468,136355751149787),(469,1139539912234213546),(470,129206643695786),(471,37781108803955435071840278),(473,130869429999517199419834399),(475,9298167939323516395550),(476,6494028621053070286984),(479,12550840477),(480,981899081667928262),(482,10670530583),(483,932356187030601873),(489,117269494288329120636485649),(490,9150593953747551846433),(491,19647258430245742634549270),(495,106394622720033416733753376),(498,1135030264956944477),(506,12987070831177366765585),(507,1522279351986061395),(508,1522279352254496851),(509,1067478470241149130),(510,133605831139541),(520,846825948315481241548315213846),(521,1013428126947156118),(522,247616118444883924500302872582),(523,61479310120983581664321861974965420066),(525,931043344219167655751412285492),(526,11806479223652350337056),(527,87971601817753),(528,2028471240184721324206693374050310),(531,1135036313881780394),(533,9150404784419448447030),(536,128655344132262),(540,73752592536779443454320793),(547,1026940026482221263),(551,8412683686993852940441),(557,4612122918172804653088),(566,10671595673),(571,1121520016703504534),(573,1121521666105204940),(576,1032515441575152628765896966170),(578,1026944424662892697),(579,4464548962834684772384),(580,118761685950623),(582,1008925627905581208),(583,4612231017210728636504),(584,136354878382177),(591,14020088496554242416693),(592,12654984380961251581974),(593,284754017687192385712879280150),(594,309521584070576445756839034909),(596,542278793642921171429886263318),(610,1044962122311000233),(617,1139536064883155144),(618,123705729720474),(620,1094495670428696791),(622,1139534415615557660),(624,9187573052624927924434),(625,1139536064882999453),(626,1135036313882026191),(627,1135030266232520905),(628,4422040697331161645130067583959062),(635,2332717292596215012942302222221337),(639,284752808613717738307371589654),(640,309519768837001462063827255318),(641,4464634531228745654297),(643,1117015867252736089),(644,12618009843415447429145),(647,2900067),(648,129205234262191),(650,15705358563),(651,16242229475),(652,16242262243),(654,206716307021912),(655,284755528844466903997535723542),(667,1121523314097250473),(671,127005338443921),(672,128655746531377),(673,41874454680166658051635680586850631702),(674,136355079848104),(681,8670987641972487217325),(685,86441553675610017862246425),(687,14020088496555383291949),(690,5829855740962542395422),(691,1040449725651345608),(692,138554371571884),(699,1932094823784398922),(700,8671010157221442347178),(701,50478224155869445255217178),(703,7708187196958688130282974519984208),(707,127005942538415),(709,8301958157414907936913),(710,120960977617055),(711,118210453299357),(717,117570471175457090184601610),(720,12765583798204147130397),(721,297140974714950986839901093940),(722,103916131229862),(723,123705729720470),(724,963883580156289113),(731,1135043461982863572),(732,1135041812513849524),(733,1135043461982617780),(735,11843327642267988451354),(736,15705055352),(738,1008927826459050128),(743,123617129618052973334986786),(745,1053948422187065369),(746,7890565457472423925014783756255249),(748,75264229494205337832972438),(751,3186787),(752,963870386419859479),(756,1585320401054146577),(759,106390084357094681826557981),(770,1751936541212622854),(771,126458200187082),(772,1769950939722104838),(773,1787965338231586822),(774,14315123789751604543522),(775,1823994135250550790),(777,1842008533760032774),(778,15089887040847405711394),(779,3449143),(780,8966176092743230144678),(781,1418687215110324256),(782,3547451),(783,37782916774058281973399612),(787,10552217703737335218207),(789,3514649),(790,3547417),(791,188030850195478),(792,106115086680118),(794,3732416480631746550397719739105311),(795,4612122915974116933661),(796,1026940026280861894),(799,37783211921949166198456352),(800,3547423),(801,14499591230488700059682),(803,3187043),(804,8412728729038447321295),(805,12618090910408166268950),(806,1116992773347090489),(807,3186983),(808,215506963718150),(809,101167352111273),(810,40213690672043000916755063430053290016),(811,65289705903524282327285908),(812,12766061198457352970266),(813,9150404801458388541468),(814,3186995),(815,10604134430),(816,34456821090472030252384262),(817,11437526291493953937430),(818,2892087),(820,29319845686869884500394006),(822,3547447),(823,2434136759790973803798492227059736),(825,3383611),(826,2810171),(829,13872496542762679066649),(830,3579060201952221806617),(834,76169411027718040785748122),(836,3547457),(837,309521583664748076135027572765),(838,1441958),(839,8560329705974331457736),(840,124807925784691),(841,14942313105852063088706),(842,15052993570294320398402),(843,122408203798455938494070850),(844,215509111463942),(846,213860112490506),(847,114860939934220949031190560),(849,16309313742),(852,777456570030584208179836887080),(854,284755528881373903497283764246),(855,3514711),(857,401447),(859,342314805647982598),(860,859166961513258265664530341919),(861,3514715),(863,1053962173465321670),(864,122407096840658888262115334),(868,8523229028602338467990),(871,26296202859679909463449626),(872,11585118278274758623261),(875,940872213031940002235445379123),(876,1711489362825216060),(877,129204361732241),(878,12618090910408166268998),(879,113259362132049),(880,3416435),(881,3449203),(882,3579078226246335963158),(885,16617236411973846406574649498386112518),(886,1585320401322639377),(888,11806208973589243494429),(890,34758831188952601950732314),(891,161630893957143),(892,287236849089221411937397956634),(895,13909362977973501091862),(896,1058448728716075162),(898,13892198475),(899,1950094376806252576),(903,29319845736440270149992480),(912,100617059377297),(921,1040434330542137494),(923,309514329630138468605683433504),(929,29319808829440772280672285),(940,824254950284402785),(956,869298644481982494),(965,74961924229792541808378024),(972,7859258829188887683222),(985,864778000343506977),(988,1094503917571096746),(989,9335061411529963667552),(990,106114617491601),(991,309521584070535900715876286496),(993,136901411995702),(997,14020088505352482938909),(998,1026944424931295389),(1016,8265105217604838694970),(1047,15906595021),(1057,8043744286519219970071),(1058,6789108968389319205000),(1059,1666464917665529957),(1061,927828391167008801),(1064,9150404794861318774800),(1065,9298167937122211668057),(1101,601708682971479263127449272524),(1102,2332717292596215017449750878502944),(1103,125359158403281),(1104,1117019716348928166),(1106,13893189833),(1107,1008911880251637793),(1108,3383583),(1109,309512515282083774287235506198),(1110,3689583026114675408906),(1111,118761685926041),(1112,8264979067335235330075),(1113,1117019166458708057),(1114,11437373169657520209951),(1115,10551947470165694996502),(1116,68917073743773313178796185),(1117,15975668589031089176608),(1118,3449209),(1119,4464548963384440586272),(1120,1094503917638443206),(1121,29319808829428677921341469),(1122,1026940026482163865),(1123,29319698112917294823981078),(1124,36574286124867380379582496),(1125,36574286124865180886564896),(1126,129205167055014),(1127,9298140877039728304144),(1128,2892063),(1130,102816485294234),(1131,2892091),(1133,126453501665361),(1134,711647912471961630),(1135,9298140884736309698590),(1136,134156727582907),(1137,74054565611136138632970388),(1138,819754099772031030),(1139,123708951281809),(1140,1058466873409683663),(1141,1059731987518848873676346228762),(1143,123705729663121),(1144,1094495670428688586),(1145,1040456872678252694),(1146,34458075451054643992690728),(1147,1026937277300465809),(1148,13893214406),(1149,945838393240854617),(1150,1008919579114848289),(1153,1589837196700614712),(1154,10738720925),(1155,11437526296992653131814),(1156,13893156945),(1157,86441553801713007995387935),(1158,126450347286561),(1159,675606471069343827),(1160,708131022280062442320593084447),(1161,37887480728195765903539943364824760456),(1162,1310879),(1163,1058439931279917086),(1164,11806479192865622130736),(1165,126456052441258),(1166,1135043461982617785),(1168,8043618185727237677083),(1169,2629947),(1170,15101075615),(1172,1044962122311065775),(1173,1094480824873951402),(1174,1139513522008596634),(1175,118208238706841),(1176,1053965472469549145),(1177,87971601817750),(1178,3514721),(1180,13651153631026661310546),(1181,3121473),(1182,133603280773274),(1183,3383643),(1184,8670987648019868377263),(1185,2842939),(1186,3416379),(1187,2580767),(1188,12802603403636021887036),(1189,8265136760946588352608),(1190,29319845686888028388589600),(1191,1040449725382910154),(1193,3383607),(1195,2629943),(1196,19647073926779507122053142),(1198,26297162157928486757777430),(1199,16926990787607296603275286),(1200,3449175),(1201,1292580927314640918),(1202,26599578080260235488083990),(1203,3383639),(1204,37783396492986989851140125),(1205,2547999),(1206,66498483964537087903039633),(1207,1040432131183337622),(1208,9150593984536427307062),(1209,284755528844462396549617623062),(1210,3416445),(1211,3514655),(1212,9150593972441799458873),(1213,123707272953910),(1214,963869287847886934),(1215,14315123807345938333762),(1216,1135006073687965820),(1217,102815075917977),(1218,846816880043695580120248672326),(1219,29319845722916825407553568),(1221,15772115110),(1222,18136064257745605194104854),(1223,1094504467595583658),(1225,3416411),(1226,2842967),(1227,62476231120297846563851675032787419202),(1228,1094503917571162290),(1230,12214255646),(1231,127005875364010),(1232,1035933478015475745),(1233,1134992872366907451),(1234,1035930179346112573),(1236,7674741838960152158348),(1237,1135035759427330109),(1238,8265123215508995563547),(1239,3579060207452397232153),(1240,614089292400864661346956189867),(1241,14430150809),(1242,8043645193034236928064),(1244,1135030266030686301),(1245,138554371612844),(1246,29319808829438023770046493),(1247,1116994424628682904),(1248,3383667),(1249,3039553),(1250,1116998273120780461),(1251,37783211921949166198521888),(1252,37783211921949165929889821),(1253,2332704912893443004169322554933270),(1254,3039543),(1255,102816753819802),(1257,4685689757393953241241532473016346),(1258,1040451924875927702),(1260,13872496542212319518776),(1262,9298275992726473170974),(1263,55616786528941771532173456),(1264,13651153631026661179442),(1265,76472675473257231524511897),(1266,571996609764109550677863374870),(1267,7121294492848293650486),(1268,1116976274834137143),(1271,1414215499172503594),(1272,10671570967),(1273,309521584070553912365539541018),(1274,129207314800838),(1275,1026924631440031901),(1276,11585343440663337033754),(1277,129205167063215),(1278,14161272986),(1279,7084369466306188484638),(1280,13651108582383788974135),(1281,9335079442422691348680),(1282,120960977617083),(1283,12685009069),(1284,11745444009),(1285,11585073225236054728730),(1286,7121204408760111603852),(1287,1135043461781241973),(1288,1058466323049865370),(1289,1693481561116835896),(1290,1396207697464320022),(1292,68917073721256414755258518),(1293,1013428127551529110),(1294,1094495120404332698),(1295,127008023109834),(1296,990895282853224588),(1297,1058469622188753101),(1298,7084252354570109820987),(1299,6936818032816577257612),(1300,123709890486426),(1301,14698143894),(1303,1026944424662982860),(1305,1026944424931451080),(1306,1693488158186733624),(1307,8560329705972183711912),(1309,126456119107681),(1310,14698152095),(1311,15705055328),(1312,128658095792295),(1313,6789208051429613404296),(1314,1585320401054203921),(1315,1094495120471548054),(1317,1094498968963555482),(1318,1058466322915647686),(1319,1292586425544015904),(1320,6641625099887354978334),(1321,120410617782426),(1322,11843201526083380002841),(1323,16980418656),(1325,11843354666614263267366),(1326,1292583126337929242),(1327,1292566082363932698),(1328,12802558334100885135386),(1329,986391685037965471),(1330,109412682498185),(1331,29319698144468883111936022),(1332,27808651491856696322809878),(1333,134702725243050),(1334,26599578080272879938953242),(1336,10671595665),(1338,68916704768358342830153928),(1339,1040449725517127830),(1340,12765709902292852490266),(1341,1139544310482067634),(1342,1013413832088191132),(1343,1058470720626360495),(1344,29319845736440270149648410),(1345,1139539913509396685),(1347,87421443293329),(1349,8264843959346414444571),(1350,14020088512500852293692),(1351,1094480824873951386),(1352,120407261962397),(1353,1058449279075868826),(1354,118208171548817),(1355,6899870500373311791134),(1356,716157013416132753),(1357,1117005970171936825),(1358,29319845722928921377816598),(1359,819708462119526417),(1360,74960116241692341310070841),(1361,8966176092744169758924),(1362,3689727158897085054986),(1364,9298217483321558556876),(1365,113813010128967),(1366,12987070831177367224400),(1367,111829881506892948957519927),(1368,8670996655769617293516),(1369,9298253517067185127626),(1371,1121529913046163637),(1372,1135035763588341853),(1373,10551929453568162258970),(1375,126453501403185),(1376,2515308503280075497729613917339700),(1377,65288783368158364753363089),(1378,16309305499),(1379,1040445877025063113),(1380,1040428282691272873),(1381,7121294495598012334134),(1382,1121529913046130869),(1383,297256268177948678),(1385,1589803657770450970),(1386,8707921672962785788108),(1387,10671538203),(1388,11585118263981107462186),(1389,1697892797673570336),(1391,869297544366366874),(1393,1040450275608510671),(1394,37783211921946417352228890),(1395,4543789635498434097596882393235481),(1396,109962371203209),(1397,8523422703179605336209),(1398,133605831123122),(1399,123617277192009961460531234),(1400,127008090284233),(1401,4612172457219889520669),(1402,121509995208909),(1403,127008023109787),(1404,122407096840672632358789126),(1405,1117019716349255887),(1406,127000640020519),(1407,711654512695975969),(1408,1139544310817661106),(1409,4612231017210728644696),(1410,1117019716349272262),(1411,69823878784448976383066262),(1413,1693419988130308152),(1414,940939013525403965817992208413),(1416,12618505302596712546326),(1417,15237942961063468875798),(1419,856730677555863171586124382323),(1420,3039579),(1421,128657491878086),(1422,960671696029296940649682370594),(1423,8523404687681785553040),(1425,127008760471591),(1427,1392689),(1428,1878069771875745884),(1429,864778000343957537),(1430,1121523315976626377),(1431,15089887047994768236578),(1432,623996742166823858302160109778),(1433,1094504467595583690),(1434,1040450275608436886),(1435,96722736381154319414001696),(1436,1139544311555875029),(1437,1044962121573015718),(1438,1139544311555596466),(1439,1040432681274695830),(1440,3309667),(1441,14429716639),(1443,222104033484806),(1444,127008761258150),(1445,1135043461982617789),(1446,37783396492986988307603485),(1447,11806208973588706598929),(1448,1139544311555645621),(1449,7748434238013682426006),(1450,129207382008015),(1451,129207717552333),(1452,1823999085200556038),(1453,11806479223652350386217),(1454,58035080944080237218766879),(1455,104576326562183576145059869),(1456,1026942225773822109),(1457,7505115550092362133623752429551632),(1458,87421711761553),(1459,37782916796570231252451357),(1460,7969822188495894134929),(1461,118210050654367),(1462,1121521666105114777),(1463,14765744330),(1464,11806479192865622130720),(1465,1026941125859541149),(1466,11806479192865622065184),(1467,12617998506),(1468,65289410557456870878118033),(1469,9298167906338033598497),(1471,10671538209),(1472,1026919682966642856),(1473,1040455773166624934),(1474,6899793938074766155806),(1475,103366643671194),(1476,11437733490063571353655),(1477,8264852999535111446559),(1478,1121529910428868763),(1479,16376553698),(1481,6862891410292029530143),(1482,56825306493165181198278796),(1483,129207314809039),(1484,111829918476942290041921591),(1485,129204025663563),(1486,1044962122311327951),(1487,129207314800721),(1489,56825896815999337094086801),(1490,1103511116020621519),(1492,93696068076206599713513494),(1493,133605160050847),(1494,10551974491763392094230),(1495,1026942225639629000),(1496,129207985717422),(1497,1008893188419747873),(1498,11437499272096421175334),(1499,1121529913046376658),(1500,1589806406348177440),(1501,1117015867454570701),(1502,15369691343),(1503,133603213525146),(1504,76171477324280667164786838),(1506,1044962121573064870),(1507,128107534688406),(1508,12617998495),(1509,12987052816778589241376),(1511,1445686270402904102),(1512,120960977641626),(1513,120960977182803),(1514,927847086958968865),(1515,133605428519069),(1516,127008090284239),(1518,1058448729051619482),(1519,14698569887),(1521,16376553623),(1522,711654513232846881),(1523,12349530271),(1524,123708951314577),(1525,129207784546474),(1526,12617969311018801094687),(1527,9298276039463032750258),(1530,120407261962393),(1531,7121289988699447361689),(1532,810742502202261534),(1533,1117005967486885977),(1534,864790096045736000),(1535,9298276039463032791218),(1536,13688047119174080364604),(1537,309521584107551004197323767858),(1538,12550660246),(1539,12550660249),(1540,1135036314150519003),(1541,102816082665626),(1542,1116998273120755879),(1543,1040455773099507878),(1545,1094503917638443174),(1546,102816753819818),(1548,101716571013289),(1549,139100771688618),(1550,102266326851750),(1551,1121529911972405426),(1552,1139539913509036205),(1553,1135026963334570077),(1554,123705729687702),(1555,118208238706845),(1556,106115355115578),(1557,1094501167718318230),(1558,14429937823),(1559,8412728725739107090582),(1561,9298248963432396005392),(1562,56825859922511189674983568),(1564,106115086909494),(1565,9150566947541339070491),(1566,1026944424327389329),(1567,1359921),(1568,136355079987368),(1569,981883686357368922),(1570,1031447472856350753),(1571,12765556771658043711519),(1572,12349530278),(1573,114910240571529),(1574,927847086959034401),(1575,7121294485151041167390),(1576,1058472916629209118),(1577,15637799081),(1578,8634098642579275219111),(1579,103366643630231),(1580,9298167934925336166493),(1581,1103511113872875695),(1582,7121262966551994310710),(1583,66797616168244988608970784),(1584,29319845686888028321480733),(1585,120406858768467),(1587,1058471271456170138),(1588,73450656270314461604733078),(1589,9150422813660022513722),(1590,133605831139511),(1591,133602945056927),(1592,515045625596097268704669745178),(1593,7084252339176946802713),(1594,810742502202146832),(1595,11806208971939439173661),(1596,8707921672960638042284),(1597,8523422706478744264861),(1598,129207314800841),(1599,1135036313881641130),(1601,1116991675178483832),(1602,846818694760842776950768074774),(1603,846824135148410040490903928854),(1605,9298122867041077305433),(1606,1026926830597660840),(1608,1445719259778662482),(1609,12618117935304398225478),(1611,76171477310752275358351477),(1612,124806650757288),(1615,12550774929),(1616,8966144560948835467414),(1617,1135036313881682090),(1618,11585253399457786454071),(1619,1008893188151312417),(1620,15975443353523980795952),(1621,1040432681274720431),(1622,1040437628540108969),(1623,127004197142558),(1624,8671010152272834715817),(1625,11437499272096421175318),(1626,8375664084311025746090),(1627,1139513522210095258),(1628,810742502202212376),(1629,128654941454504),(1630,103366643802285),(1631,68917073739274662092333259),(1632,41875103907943642026640147687741325342),(1633,27808651527870649867649046),(1634,963853886832238615),(1636,86446239720617418101612566),(1637,9187573048776301314216),(1638,1053965470992179231),(1639,1008905284121591904),(1640,126455918198952),(1641,4543710409148386094868209466605594),(1642,129205167055017),(1645,1135036313881764015),(1646,869295894763380881),(1647,134156727550135),(1648,8043645194137707954209),(1649,62871263855890825760309384),(1650,1035914785914888225),(1651,981897980947972123),(1652,14497276083),(1654,8043649714780571410522),(1655,284753715345052498618726211606),(1656,71032804631086303169601739),(1658,9298140900131283918875),(1659,11584825526706189361181),(1660,8265082711157144895632),(1661,133605428519071),(1662,123315045737123898500644930),(1665,8523422702080295076047),(1666,309521584070553915114117136413),(1667,133605831139515),(1668,86446239585456102966550550),(1669,810742502202245148),(1671,7896044216647773003834),(1672,7895909108658951888924),(1673,12282232991),(1674,123709756268701),(1675,12617998487),(1676,1099011915513651410),(1677,12550668447),(1678,8043483056850581823504),(1679,9298140883638609731611),(1681,8043618171438351753274),(1685,1053959970750406745),(1686,1035947771532107803),(1687,12765561280206010277919),(1688,27808651527885493341773846),(1689,8043645194133748531233),(1690,9150593972440189042721),(1691,129205569708205),(1692,11585118260681968443421),(1693,74961665921321318558793817),(1694,1053965467771215905),(1695,9150593984536695742522),(1696,981871590654828571),(1697,1053965470993203233),(1698,1585320401054195729),(1699,1302561),(1701,133603280773277),(1702,9150449851754554531870),(1703,127008962429102),(1704,1053965470993154081),(1706,8265123235304366096417),(1707,1008911880251736097),(1708,1094498968762245330),(1709,7969961801733878521992),(1710,8264961087019841667105),(1711,1441962),(1712,11621863147636018077725),(1713,927847086824071227),(1715,15200680102428179562528),(1716,11806956639297712128032),(1718,100617193644201),(1720,1058472368820109487),(1723,215419400557778545337688121373),(1724,1400667868462891030),(1725,12765664862997775466522),(1726,1392806),(1727,7084369463005371957271),(1729,12765664863547799822362),(1730,1035951070201970721),(1731,1032515441575152628214060523546),(1732,927827289507635231),(1733,11806974655895244832800),(1734,9150449853955188408377),(1735,12987070831177367224352),(1736,869297543829495962),(1739,123314123386405015691821122),(1740,1058448728514576535),(1741,1135043461982658740),(1742,1008911880251703329),(1743,309520072249192106574746091552),(1744,111611974221965),(1745,123159127916625),(1747,1062978719843836079),(1748,96718677800160054364004384),(1749,864777999537807390),(1751,12618009843414642122777),(1753,7932928700348474990728),(1754,15503646887),(1755,68916704736807853516595336),(1756,1135026966690013277),(1757,1135009371148263485),(1758,986402130733817920),(1759,284753715308100463677694885914),(1760,1040432130981806131),(1761,777502515926371432365142917146),(1763,7084369466307731963937),(1764,8043645194136902647841),(1766,133606435250331),(1767,1094492921246458006),(1768,299616249518986732075724759071),(1770,916113412467674390415538610231),(1773,129207314800791),(1774,1031429878388588577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a65228d1d09f1 0x10de3a38087190d 0x5d225fc3f3001d 0x165401241758106) (w 0x5d60ba8cc48a8f 0x3dc09c860110dd 0x2efc01240f78ee6 0x165661580248ac3)) (q (w 0x2bb449e85ed1695 0x175e1298ac50b22 0x14c10781f91b41 0x4d45f483e30172) (w 0x4440381311bba 0x33a0fccd571656 0x17ae0e78545039a 0x7e22f8cd89100d))) (q (q (w 0x5f4308c127026e 0x18ce15a873c82fb 0x88c1138b5d14a1 0x1ca40a088128c8b) (w 0x1e5c48c877c8d43 0x4f438846b58efe 0x50439a46cb8e2a 0xb420a8c6cb02a2)) (q (w 0x3262365c0dd05d6 0x16cc68c471185fe 0xa4435445b39662 0x920dbc1b70472) (w 0x165c62f46a9931e 0x15962b287948e27 0x92203c4070049 0x16b4012424b8496)))) (q (q (q (w 0x16c62d880248b5b 0x922c8c5910049 0x144c01245938b26 0x16de2be85b68a27) (w 0x922dcc57d0b71 0x15f428c425384a6 0x16be2d780248a33 0x920dcc1b90049)) (q (w 0x101401244018802 0x103e2be840e880b 0x92206c40d0049 0x16ac012440b8816) (w 0x94612880248b57 0x145a38bca1d0049 0x292c01245178afa 0x1d3e53d80248e5b))) (q (q (w 0x923b2cb310049 0x230401247719672 0x1e8e57680248f27 0x923d5cb330049) (w 0x2f5c01247b5971e 0x1f2655980248f83 0x923ebcab70049 0x238401247e5927a)) (q (w 0x20265ff80248fff 0x9240bc57d1865 0x15f464b482997de 0x213e59e8024907b) (w 0x9242fccdf0049 0xdfc012486d948e 0x21ee650802486ff 0x9243ecb510049))))) (q (q (q (q (w 0x2b34012488997c6 0x12062408024911f 0x923dcc7b90049 0xbcc0124235846a) (w 0x7ee0fd802485e7 0x9244acd190049 0x2c04012489798da 0x230663480249147)) (q (w 0x92469cac50049 0x352c012410d821a 0x23866ac802491b3 0x92476c8f10049) (w 0x226c01242498492 0x23c65d580249137 0x9247fc57d141d 0x307c012490199f6))) (q (q (w 0x249e6658024923f 0x9249bcb8d0049 0x15f432a493d9332 0x254660980248cab) (w 0x920d4c1a90049 0x2edc01249559b0e 0x5e60bc802492b7 0x370a26cc4d90049)) (q (w 0x341c01249898afa 0x26465478024931f 0x92495c92b0049 0x3734012436186c2) (w 0x266e55180249333 0x92423c57d108d 0x373c01243fd87fa 0x9ce1398024934f)))) (q (q (q (w 0x921d4c3a90049 0x31bc01244e189c2 0x186630c8024936f 0x9221bc57d086d) (w 0x5f4012457d8bae 0x175e351802482fb 0x1c72012c5b30049 0xa6468245b390a2)) (q (w 0x214622b85da8d47 0x27460788409160d 0x20324ebcd610da1 0x206449a84771b1e) (w 0x1b445a684570cf2 0x1a43af823908a2 0x202c09780e31332 0x1fac40d881113a2))) (q (q (w 0x11de40a80a1185a 0x32ca408c1311685 0x21824edc67f12a6 0x13ea4f5c85508be) (w 0x1dcc25a89bd00e2 0x21fc3d6886f1032 0x55415a40719002 0x1e4215acbfd199e)) (q (w 0x1f424f6c76f0272 0x17ec3e84a0f8c02 0x5ac0b281f2942f 0x1f0e0a287c282d7) (w 0x1f6a50ec13f1339 0x357450b4a2d953e 0x1dea50bc03f0bf2 0x180401f87db0272)))))) (q (q (q (q (q (w 0x10d41c54a318eb6 0x4dc4ce4a3986a2 0x28c63ad8a310fa2 0x8f40674a4780ea) (w 0x3572523c131148e 0x244c0904a498126 0xaec15f8c5d13ce 0x2ec51881310fbe)) (q (w 0x2a1c6ae4a4b8182 0x71413488e494a3 0x137c4e280570242 0x4c43ef85fd187a) (w 0x2ec52883511462 0x15e3e88a470182 0x1214060c12d1ab9 0x2ec09887df00ae))) (q (q (w 0x294202bc7d1148e 0x1f4402b8031090a 0x291c05d8a310fbe 0xac40178a4a80af) (w 0x15e5238a3100ae 0x4c40498075018d 0x142a05dca3100ae 0x1fc08984df987a)) (q (w 0x3744a484988227 0x3c3e783f305d6 0x1f6404b8d171112 0x142c2568115099a) (w 0x285c3f48c3d123a 0x1f9c01782b10fa2 0x1f7c5188113018e 0xf8c3ea41138262)))) (q (q (q (w 0x17f408984db0a16 0x1f4405d877b1aba 0x28c4098802f0562 0x13205dc057148e) (w 0x48413488e5038a 0x4c42fe84db138a 0x7f418a41139462 0xc7c0898a48862b)) (q (w 0x2ce52380b30176 0xaec026cc5d0099 0x30f452441138262 0x44c3e880b3009e) (w 0x2ec52381310fbe 0x13c61e80c08167 0x31c03f80bb0fbe 0x28c402b81310166))) (q (q (w 0x30402687d08183 0x15c05d80b3019a 0x9a4162404d8262 0x141403080c880af) (w 0x142a059c13100a6 0x15c0598049047a 0x4c42fe8015020e 0x180402680170f9a)) (q (w 0x137a024c7df1462 0x5c3e6807f017e 0xc402288b880af 0x462022c0170f9a) (w 0x15c02281210092 0x28c409887df0f9a 0x3572024c04d002e 0x4c44f387d1120a))))) (q (q (q (q (w 0x12402680151462 0x28c4098841e80af 0x10c03081168167 0x1f4405b80b10676) (w 0x4c402480b31aba 0x2c60268a3100ae 0xf3c4b8890309e9 0xac4115805308a2)) (q (w 0x1a421580c9051e 0x1f4450b87e9047a 0x1dec3e187e71aba 0x12b402487db0166) (w 0x15c51881170162 0x19c2c940b78262 0x14c1da83570866 0x4c43ef82b10456))) (q (q (w 0x32c51c848a8177 0x45c3ef80690176 0x2bd205dc1311462 0x4344d3835711ee) (w 0x1f0c00a80b70176 0x1f4402b87db0ef6 0x2d8402480b31aba 0x13400b87df1462)) (q (w 0xac41c540b78162 0x1f7c05b8031005e 0x35743e88a310262 0x2c605880490166) (w 0x1f405e8c5d0675 0xcea05bca310262 0x48401780430562 0x35743e880b70162)))) (q (q (q (w 0x13402480570166 0x28b2021ca310262 0x12602187190c02 0x10c024803f1b8d) (w 0x1dec09e8a0e8087 0x1260218739007e 0x1ce40248a1d0fb5 0x7cc5b840498086)) (q (w 0x2d62026c0490fa2 0x37445b8d7b0012 0x143c66d86d30f9e 0x1f641f985830a1a) (w 0x10ac5ec828d001e 0x27042fc85fd0fd2 0x1f4c3cd88a9127e 0xfc3bd80490fbe))) (q (q (w 0x1f8c3ea87e1047a 0x15bc2f140578f62 0x2ce1758b750163 0x1d40b880630191) (w 0x3a414781f30e02 0x10ac05987cf166e 0x18042fe87e90fa2 0x1f8c11e80490bf2)) (q (w 0x15c381867f0f62 0x1ce452a804c80af 0x86447a404d8092 0x1b2c5ba841d16b6) (w 0x18ec45489450cfe 0x2022059c0490fba 0x20445080c9181a 0x5c403a80b3116e))))))) (q (q (q (q (q (q (w 0xea43ec80dd009a 0x144c3d88bd9001e 0x1f4411e87e30fc2 0x1242fc86010fd2) (w 0x1f3c02b803f0ef6 0x1363ea85fd0fce 0x1f82059c38f0f91 0x1f8c3d88cdb0a26)) (q (w 0x2ee2898cda816f 0x15c02685f9016d 0x2e644e68cb2809b 0x2f626e85f4816f) (w 0x1fac3ae814f0fe9 0x1fc43a1877c817f 0x3c3ae87f30fea 0x32e54588548183))) (q (q (w 0x1722083c0d710c1 0x1dca086c29915b6 0x1bdc13c4107820e 0xafc0cf411384f6) (w 0x1c8a13cc38b0576 0x24d4642864b0bd2 0x5540a3428d8d5e 0x51c639880c828f)) (q (w 0x2f943c441478c66 0x1d9c09c885482ab 0x17e42fd8d568563 0x234c031887a858b) (w 0x107e3ef838b8596 0x101c5718ddb0a29 0x1f5411e886d083e 0x10ae629819e883f)))) (q (q (q (w 0x122e16e805d0235 0x1a3a207c425081d 0x140a212c34f0a4a 0x21c65944db8b32) (w 0x2ed44e68aae89bb 0x13d66008dd489bf 0x1092281c8cd0a31 0x29842d044258a46)) (q (w 0x16a62d488328b43 0x1abc49a84f9086d 0xdc1a58ae8886f 0x84415483870772) (w 0xee61f98508870f 0x6ac2fb850304bd 0x17dc28188a08a13 0x22fc64145038022))) (q (q (w 0xc043dd813117fa 0x2e1c095850703e6 0x17dc2fc80ef180e 0x142428181a70bf6) (w 0xa6419245038022 0x206c1f984da8a13 0x1a24284880b0e7a 0x2c6c1ac84110d62)) (q (w 0x259c498844289b7 0x26ac2f4c3270cfe 0x36f44dc84e88d1f 0x12c1e4838f0d1e) (w 0x854117816916ca 0x245409780810262 0x7241ac80ef180e 0x146410885350a72))))) (q (q (q (q (w 0xc941718a628393 0x254c357867f0822 0x4c40f9827d0cd6 0x4ac1238c070102) (w 0x20640778c83025e 0x1440c144118fce 0x43c01b83c30412 0x12ac0798a631452)) (q (w 0x299448a858d14a6 0x4bc03281a7180e 0x147c435403781de 0x9c42ed845710ba) (w 0x17f43428079139e 0x27dc10f872680a3 0x17f42f4805102b6 0x69c5e4813105c6))) (q (q (w 0x18c01b881501de 0x301c48a812f0102 0x1044297835901de 0x7240d381a106b2) (w 0x224c22d886a806f 0x1444ac874c80a3 0xfc25682e30102 0x298c263812f0262)) (q (w 0x91c6de8bdf140a 0x2c6c0778c07122a 0x1494215838506ae 0xdc29983cb11f2) (w 0xde28c81c90342 0x326403cc0ef11a9 0x76c4fd8cd51946 0x27c3994037806e)))) (q (q (q (w 0x43e28c88a081e7 0x136c33f85091b79 0x2e1c13e82e312a6 0x7cc08781a1007e) (w 0x245409885bd180e 0x3bc0978d990102 0xde079800f006e 0x24540778333170d)) (q (w 0xce468d4037806e 0x43e0b1898281e7 0x308c62184f71971 0x2b2c09881670dbe) (w 0x4ac41982fd05f2 0x2494077839d1792 0x84460281a7021e 0x27ec01b811f001e))) (q (q (w 0x20ea079c50301e6 0xe7442e410f93f6 0x1a044ba8a8d01f6 0x1c0441f8841064e) (w 0x9940878215100e 0x4c409782e305fe 0x3ee01b80ef0256 0x320c0cf8ae70e91)) (q (w 0x20ea087cbfd107a 0x3940ac810f19aa 0x4ac09880fb063a 0x2f2401b82e301de) (w 0x67a072c50301e6 0x20ec0ed8cd500f2 0x442818037084a 0x14fc0718386806f)))))) (q (q (q (q (q (w 0x289440d40798452 0x12f46c140f39b76 0x43e2768a5681f7 0xbac17480bd1109) (w 0x149c294834f05c6 0x14a429187b4817b 0x4449488748393 0x3342104c5250a46)) (q (w 0x369c00842659252 0x263411c87b48667 0x369c3fc80bd01ba 0x216429385290a46) (w 0x6740cd897d011a 0x2ff45ce8879032e 0x1f7c0cd819d032e 0x149429a81a10412))) (q (q (w 0x17f455043398a46 0xd3e0cd8197033a 0x20dc43a83391a9d 0x2ef441b43398412) (w 0x148c29a8874870b 0x20443c643878a4a 0x2f437a439d8672 0x39409587f901a2)) (q (w 0xd3c098839d0392 0x17f40cd819d17fa 0x68419c878d0fbe 0x149443a8a37070e) (w 0xe760cb82090a46 0x2f45da89570a11 0x1f7c0e480e50ff2 0x66c0ce8bfd069e)))) (q (q (q (w 0xce43c685fd1102 0x21d451b83870342 0x65c10485230a4a 0x21e205ec385073a) (w 0xd4c29188371552 0x2f605e810f0413 0x65c291819d04c9 0x121a087c5250336)) (q (w 0xe1442442658532 0x9942fb88808673 0x66c0ce819717fa 0x1daa1a7c0bd10ce) (w 0x53c62282b508da 0x2ff408787df069e 0x219c0cd819d032e 0x43e0088339017a))) (q (q (w 0x6740cd819719a1 0xce6071812e856b 0x204046876b0f1a 0x25f41f9895d13ae) (w 0x216441b84b3177a 0x24a43ef82390412 0x14cc0d083591762 0x219c29285230a6a)) (q (w 0x43c4c087f9017a 0xad40ce819b032e 0x21e205ec1c910f2 0x2f429385231b4e) (w 0x43e2fd80bd8022 0x2c0a104c5ff0179 0x21642598bbd1a76 0x13b41a985231552))))) (q (q (q (q (w 0x65c0ce819b1302 0x43c104888110f2 0x219a087c8370392 0x2f605e810f0c02) (w 0x43e45b80dd14b9 0x1faa0cbc8531131 0x13ea079c0f31b76 0x1dfa0cdc725119e)) (q (w 0x4fc3a2410b8216 0x11cc31c419d8f0e 0x2620e4c0bd0892 0x2d2c2c9409980ca) (w 0xad61cb8b6e8413 0x23121a7c0bd06ad 0x2f450c4353817a 0xe1605e84d286af))) (q (q (w 0x28ba1c3c0bd089d 0x2f453a439d817a 0x109605e86388823 0x1d92224c0bd0909) (w 0x2f40cf444f817a 0x11ce05e847a833f 0x2d8223dc0bd113d 0x2f45b64485817a)) (q (w 0x12ae05e84e2890f 0xdea269c0bd11e5 0x2f4501437b817a 0x138e05e8b0689b7) (w 0x1922223c0bd088d 0x2f45d744e9817a 0x140e05e8c8c89ef 0x90228fc0bd1a05)))) (q (q (q (w 0x2f44604241817a 0x149605e8c2e8a47 0x33c2293c0bd197d 0x2f41244529817a) (w 0x14d605e889a8493 0x1f3229cc0bd1465 0x2f4489458d817a 0x18e605e89268bd3)) (q (w 0x2e21bec0bd06f9 0x2f45c040b9817a 0x1a3e05e88f68c93 0x2baa1fdc0bd07f5) (w 0x2f463346df817a 0x1c9e05e899a8def 0x2dca0bfc0bd02fd 0x2f45584739817a))) (q (q (w 0x1d2605e8c7a8e87 0x2742012c0bd0049 0x2f41894765817a 0x11605e80448627) (w 0x9e23b5c0bd1b6d 0x2f41c54279817a 0x97605e825c8717 0x202205ec0bd0855)) (q (w 0x21c331442b84c6 0x1e36269800e8cc7 0xe9c05686eb015d 0xda61b485c8874f) (w 0xb8c3bf86eb8de6 0x160c5498d911382 0x76c66d850d01d2 0x443c885990bba)))))))) (q (q (q (q (q (q (q (w 0x2c23d8c7090d06 0x17743bf86b505d6 0x2c63be87090d06 0x16641f987b10c02) (w 0x2a5c23c81508d6b 0x1dfc0588b3717b2 0x1d5435a87850c02 0x177424984bd076e)) (q (w 0x1e3c3c887830b32 0x1e1a058c6830022 0x1e0c25680b116aa 0x8a401a40b18f22) (w 0x45c19d811b077a 0xb3c06882e300ea 0x5bc0e881d705aa 0x313c03e8c34806b))) (q (q (w 0x894114822117f2 0x2b2462746b582de 0x1844ef47098676 0x1ad635a8bf900fa) (w 0x1c2411282290442 0x15e44fa470982de 0x36ac19345798732 0x17844b947b18efe)) (q (w 0x18ba3dac7350f0a 0x24e23ddc81f011a 0x2f623e1c3410686 0xd0c50047cd88e6) (w 0xcfc62347df8682 0x2b5c3c047f18682 0xd0419f87f1093a 0x20de29d8a348ff3)))) (q (q (q (w 0x20f61a0833d1925 0x101c1cc8c7d09b5 0xd8c47c84729093 0x17dc66d485997b2) (w 0x764183819e90cf 0x144c05d81db10fa 0x26642068a108177 0x194031893c83b3)) (q (w 0x26543dd4307825e 0x18c4108a770ff2 0xc1c3c0893d1422 0x2094413881d1332) (w 0x1aac4c987f890eb 0x102c20687bb1042 0xc1c3c0887500ca 0x1f7c41388251332))) (q (q (w 0x26546bd46ab8dce 0x1e04410881f0f76 0xcfc07780f515ee 0x8c438080d1103a) (w 0x1b9c41280bb0b12 0x1fb441383410686 0x2082355c7b70d56 0x4bc06880f1093a)) (q (w 0x1eec31787810102 0x1aec3578341067e 0x4fc2ad47018d56 0x208441187ed0f02) (w 0x14a46cc80a10e7e 0x287c26981c913ea 0x2f6435589770f6e 0x20943808af706c6))))) (q (q (q (q (w 0xa7e14f839c8a53 0x34406b84d50ec1 0xcfc3f8849d0f02 0x14a440e433f8682) (w 0x6a43e944d5904e 0x144c12f452989aa 0x20943db88270ab7 0x1aae2de84d50fa6)) (q (w 0x6ac4478c1d033d 0x1edc413851305e6 0x14a426a87d3104a 0x134a294c6ab1056) (w 0x29626a87d3014a 0x1f4c3db809f12dd 0x1eda355c82509aa 0x20ac39f82b9167e))) (q (q (w 0x10fc41e808108c2 0xd0419e881f0c5e 0x207219ec4d50fa6 0x1abc412833d014a) (w 0x1aac11885890dce 0x208c29483410686 0x10fe1748cf6814b 0x19409280d11421)) (q (w 0x104425346ab8102 0x11ec4a74411872e 0xa3c59f470197b2 0x115c29d80a30b9a) (w 0x14ee0d58bd9178a 0x14ec41580a30bb1 0x20745c18bd9178a 0x270435786f3067a)))) (q (q (q (w 0xd0c11885890dce 0x6ac41185290682 0x13543e988250f6e 0x1ac4051833c8683) (w 0x25bc655828f1176 0x2943c081450682 0x6ac411811f100a 0x20943db84d50fa6)) (q (w 0x2f642378424814b 0xcfc052433d86c6 0x14a43e186e70d76 0xd060408dc0867f) (w 0x1fb4508833f1041 0x25bc399806b00ce 0x209429d862f0102 0x1abc3798827103a))) (q (q (w 0x20b43e186e71382 0x1f4c2fe85f91056 0x1edc052852909aa 0xd2c1e087c8814b) (w 0x17f42fc85450632 0x70e0bb87930386 0x1f2218cc40512b5 0xd7c1cd433f8696)) (q (w 0x144c5f587b9069e 0x64c3c543438386 0x9442b48ca3041e 0x1e8c1a68beb0d52) (w 0x17e42fe85130686 0xd7c1ca834e8327 0x113c20583648687 0x2b541a583658bfa)))))) (q (q (q (q (q (w 0x17e40e185130686 0x2f426243438f56 0x92c4d881dd033e 0x1e8c12985fd04a2) (w 0x64c2898343069a 0x17e41a887c8817b 0x7760c980bd0a96 0x7742fc83650385)) (q (w 0x152c2fc833e8387 0x70a19fc193017a 0x152c0ee833f07f6 0x363a05ec193017a) (w 0x1c44124419391a2 0x15243b8834e8387 0xe6438b41dd8ac6 0xd0e1ff8798867f))) (q (q (w 0x1dfa1b2ca5f0249 0x54439e871d0276 0x54646e8cc08277 0xf060ab8bb90dd9) (w 0x20ec5818afb0315 0x2b02212c519110e 0x12be05284b1095e 0xe72262c0a313a9)) (q (w 0x135620384d91446 0x2cd226cc8370b21 0x1142294c34f0e4e 0x69c0cf45458816) (w 0x26c22a4c9b118f2 0x228463c454b8696 0x151c12585490a96 0x17dc205898f112e)))) (q (q (q (w 0x14a41a58beb0ac6 0x113a1a5c5130ee2 0xff6289840b07fa 0xff42a2840b09c1) (w 0x204269434b8696 0x16c444a44e1801e 0x25ac0924025804a 0x2f1c59d452984f6)) (q (w 0x152635f8a1e8a8b 0x3222a5c3631609 0x11e40b88d5b0396 0xed45cb456380ea) (w 0x165428a874311d2 0x19c03082cb10da 0x11fc43643b580d2 0x2942ea83d28b2b))) (q (q (w 0x16c6444812e87a7 0x1ac03184e306cd 0xe1e1ae838686cf 0xa5c041813d0a01) (w 0x17663598b7489c7 0x129c15a8403069d 0x251c21f42b5890a 0x276c378462f975a)) (q (w 0x1afe1f989d68d67 0xd2a378c1631229 0x266418347118142 0x134c1ca8886860f) (w 0xf6e1ed871d8792 0x2e402a804500a5 0x2f441d404587c6 0x1b845cc47339072))))) (q (q (q (q (w 0x641c084128e7f 0x25c209cd5b0ac6 0x1d8611c85288e87 0x152e41d854b110d) (w 0x10ce21984ab0b75 0x363c12c8373095d 0x1b0c2e585cd09f2 0x14a431e88a9117a)) (q (w 0x1a5a257c125118e 0x29430545bb814a 0xe05280028c17 0x184a307c0a50c1d) (w 0x2941a44613814a 0x1a4e05286928693 0x1a5234bc0a512fd 0x2943024695814a))) (q (q (w 0x182605286088c0b 0x1b022d1c0a50b45 0x29444e46c1814a 0xcae052832a8ee3) (w 0x33f23c0c0a5132d 0x29400e478b814a 0x166e052859a803b 0x38210dc0a50435)) (q (w 0x29433040e1814a 0x1e660528af88cc3 0x365a210c0a50841 0x29456747ab814a) (w 0x7be05281ee8f6f 0x85a2eac0a50ba9 0x2940f44217814a 0x29605283a683d3)))) (q (q (q (w 0xe9e41c80bb1075 0x164c336823104f5 0x40a3dcc5970d9a 0x48c5c54103823e) (w 0x48c0ff415582aa 0x4ce099826683ff 0x10da072cc2d01c9 0x35b411742678876)) (q (w 0x258c55d4437823e 0x2343f1443b811a 0x1bb438c47bb8f22 0x17ec44947c38fb6) (w 0x1f4e20384a68f93 0x1a5a3efc29d0149 0x423f6c9d90c0a 0x2ea42e544318862))) (q (q (w 0x9c16847f18532 0x16fc1934027859e 0x1fe601188ac8b7f 0x179a402c0390b35) (w 0x13e20f5c2ef03d6 0x259c49a844118c6 0x38240ec67f0d0e 0x38601080af000a)) (q (w 0xdd400284b10841 0x2bc05684f909fa 0x84335862b126a 0x20c09f827b0a52) (w 0x1406d80a48843 0x2bc09284f909fa 0x4fc3158977126a 0x160454040058106))))))) (q (q (q (q (q (q (w 0xd2411f80db0962 0x188c312865d0c0a 0xde4003842300e6 0x96409f80af015a) (w 0xdcc3f6866080e7 0x13f406d800b0962 0x22a4366812509f2 0x96403986290c5a)) (q (w 0x19ac33d85cd04fa 0x20c21080050df6 0x1d02002c46b027e 0x2022039c83f053a) (w 0x15ac2bf40a58a26 0x172c2e484f309e2 0x254c49a89750de6 0x8fe5da866b0cce))) (q (q (w 0xa3c13180a50b32 0x6c439d83090676 0x8444fd81550342 0x47c0248747122a) (w 0x4c42fd8753032a 0x46a12cc7510c66 0x22f425680b101c6 0x166433d81271606)) (q (w 0x1e45b2437388d6 0x1e63ba87970e62 0xdcc3978a710f29 0x6c40528079024e) (w 0xa3c2fd811f032a 0xcb4131826b0576 0xcec2ff87910022 0x69c154819f189e)))) (q (q (q (w 0x1ef46c28229014e 0x329c0aa811f0092 0x13b40988d471b3a 0x4fc0a98149014e) (w 0x50c38f40798022 0x16da0a9cd470f06 0x9413a806111c6 0xaec4ef806500c6)) (q (w 0x329c098830900fa 0x1cc440b823e84d7 0x1aa41028116847f 0x68403a823f1332) (w 0xcec38d820d051e 0xc2c110831703ae 0x17ec395811f0092 0x50c2ff83d50e52))) (q (q (w 0x351c0988ca70022 0xafc63a420589da 0x9ac63a420d8576 0x20a40e78a42847f) (w 0x233a135c9510a26 0x16142f2850d09ca 0x19dc33986e30e06 0x9ac40b8239059e)) (q (w 0x74438d82e300ea 0x69c5648cb10676 0x83411f8195044a 0x17ec1ea8731040a) (w 0x50c39587290bfe 0x329c08f80490262 0x351c008815309da 0x143427283b6840b))))) (q (q (q (q (w 0x1b8c38185850bca 0x8e401a86770ce6 0xafc19d891705c6 0x27743c882251592) (w 0x17ec3cb85ff0cbe 0x7d435a40358022 0x7d662787090676 0x115c22f8bd90f09)) (q (w 0x75c2bc88df1606 0xd40fa82bb17f2 0x17fc2fd87950f2e 0x8143c8865f0f1e) (w 0x351c65381530022 0x47c02484ed0262 0xd46a38afe806b 0x52c23688a6806b))) (q (q (w 0x13b401a80790c66 0x229c098893282a7 0x2a1a0a5c0930296 0x18cc0a981f58126) (w 0x1df2102c4ed00f2 0x34d2106c7eb028a 0x115c22f80c9057a 0x206a11fc4ed0262)) (q (w 0x412135c797028a 0x4163d986450622 0x25c14780b7001d 0x5406380cf0102) (w 0x2e942da8d33033e 0x4c42cb85af085e 0x2de3d9828100fe 0x2dc0cf87210085)))) (q (q (q (w 0x27ec10682810b6a 0x69c4d040438db6 0x19d416a40b78422 0x3c11f82390dba) (w 0x287c03089991a66 0xf341ac81b116de 0x278c2fa80d103c2 0x12405b819f0622)) (q (w 0x10c2fb8d350eb2 0x1b6c107821103a2 0xa0403f84ed0262 0xfa43d989fb041a) (w 0x10e1a8834d09da 0x2de1618487019d 0x67a0d8c2310901 0x78612580671746))) (q (q (w 0x8fe16989431b05 0x2dda13ac9f104fd 0x32c418b8c9905f2 0x1e5a140ccdb03b6) (w 0x49c09987891606 0xe6407880eb07ca 0x49a154c0d1053a 0x1e0c09982bd81d6)) (q (w 0xaa407880d1053a 0x1fbc37f85ca8267 0x21c14e85bd11fe 0x180414081330dee) (w 0x2c8c2e641338bf6 0x259c33686f30cc6 0x27941ac84430d62 0xa7404381330a32)))))) (q (q (q (q (q (w 0x27941b1883a8267 0xa0628c8133001e 0xa0404089d51075 0x1d92140c133001e) (w 0xbac40342a98142 0xa7404185288587 0xd363648b3e8623 0xc421b9c9f9120d)) (q (w 0x248c28443118472 0x166c0f443799416 0xfa64fd801087cb 0x1faa210c6db0021) (w 0x229a211c80b01ba 0xd3a110c2230442 0x2e4c3be442f80fe 0x10240758a1088d7))) (q (q (w 0x92c2d68592890f 0x47c4df8cdc89e3 0x8440d3874a89e7 0x422bcc22d0022) (w 0x160619d857f8452 0x4c42bc8cb90612 0x2f9465385ff09e6 0x164a2bcc07909da)) (q (w 0x2c6a2cdc26d04c6 0x98c12c85911482 0x8440df82c704da 0xb3408f80110452) (w 0x17fc2768ca700f2 0x98e03c87410af2 0x37411c84b313e5 0xbf4187873b0ea6)))) (q (q (q (w 0x2f143a5426d85c6 0x6fc0e6874100f2 0x2f942ff84f31972 0xcec03c84ed194e) (w 0x13cc0988cb9045a 0x1d44131826d194e 0x1d145f287350bfe 0x12403c84ed059a)) (q (w 0x9643a641cd823e 0x17fc65380110452 0x73603c84ed039a 0x4c40e68c27065d) (w 0x8b62fd831a839b 0x2bea12ccb4d024d 0x7b43e68a1f14fe 0x21ac114883310d2))) (q (q (w 0x4c43008ca702aa 0x7360088811039a 0x36ca131c44b02ed 0x9b60e68015057e) (w 0x17a403480c308a1 0x67c0178a21172a 0xcec15d809700ea 0x5fc1368131039a)) (q (w 0x333a136c57f04da 0xb1e6858bf90272 0xb3600886db10d5 0x9b40ef82c70272) (w 0x49a197c601039a 0x1e42197c32f04da 0x77c163832f0842 0xcbe300826d039a))))) (q (q (q (q (w 0x13ce3ca89dd1805 0x13cc28685510f21 0x130c32f82390bfe 0x7dc1018b7b08d6) (w 0x47c024830d05f6 0x18043c4832f05c6 0x8b20fbc26d0eaa 0xcbc13681f70ef2)) (q (w 0x21a4658801083ef 0xc6c093813910d6 0xcbc0fb82c70bf6 0x49a116c60104da) (w 0xb340fb826d0272 0x2a20fbc601045a 0x13cc3c187870a1a 0x1e443ca823904b2))) (q (q (w 0x1df432f82f10986 0x49c08f80490f12 0x18042fd8b7b0bfe 0xd2c43440a984da) (w 0x4e40e6886b012e 0x9b430081270152 0x12b45aa8832845b 0x9644f9885510d6)) (q (w 0x34c178822d0472 0x2a409c87f510de 0x49c2ff85fb16f6 0x1804136811f0092) (w 0x2a417c85808153 0x73409881f70576 0x134c0e48bd88153 0x65404b89de8393)))) (q (q (q (w 0x734098807d0576 0x7de30080a91766 0x31411281c10421 0x7320e0c13113be) (w 0x7040e6422d812e 0x11420e0c22d0152 0x67c034803306a6 0xafc196811b0242)) (q (w 0x734098822d0382 0x7dc30080a91766 0xe0422940338022 0x121423e822d018e) (w 0x2a45d981cd0262 0x139a090c0330c02 0x704008426d8bf6 0x7341368019057e))) (q (q (w 0x48401986010152 0x11f427b85c48243 0x8b40908033018e 0x4c40e686010152) (w 0x81c0eb883a8383 0x70400881f7033e 0xd4c1de83bb057e 0x3141968033018e)) (q (w 0x734098822d0242 0x70611080108067 0x31415f8033199e 0x734098822d0242) (w 0x2a401a860103ee 0x1cc40a187968067 0x1d4019412190e2 0x18040548bb3039a))))))))) (q (q (q (q (q (q (q (q (w 0x126458c89e08067 0x73449780328153 0x268443440338262 0x73610687f48287) (w 0x84410981c50c91 0x81e01988fc83ef 0xf22106c26b10e1 0x115c5ec42138d1e)) (q (w 0x14c0e3801a8443 0x17c43c1401b809e 0x93c4d98c4c809f 0x312a116c8110066) (w 0x4c404b8d5b0ac6 0x8b45ea426b88f2 0x1caa116c0331022 0xb1e657826d8282))) (q (q (w 0x81e408822d040d 0x19ba105c20b0021 0x2f640a1422d836a 0x367445383dd06a6) (w 0xb3610388110066 0xf8c09d826b0269 0xb3410388110066 0x26604c8a1a840f)) (q (w 0x11e4135c50b0b1a 0x4c409d88a7026a 0x163430842cd8066 0x4c428580990476) (w 0x50c40882070066 0x50a17dc0331022 0x204417d84790066 0x7b41ce826a85f7)))) (q (q (q (w 0xb3417d8d9d1656 0x81c40880330262 0x6e018801a84d7 0x20e2166c475073a) (w 0x1a44b6426b84d6 0x1d44d98451069e 0xc5402942fb812e 0x324034811704d2)) (q (w 0x25c103813108a2 0x180a029c03300ea 0xc4029847f0066 0x26cc2c684ab069e) (w 0x9a623e8b7880a7 0x46423c8af711f9 0xd3c029803105f6 0x2044019813104d2))) (q (q (w 0x1d413589b3012e 0x229c23c841280a7 0x2044019813100a6 0x4dc11d4053812e) (w 0x11e457881270a16 0x4c40298d5703f2 0x9ac10388110066 0x1d24308823a80a7)) (q (w 0xcc098850b15e2 0x8ee13582071022 0x8ea134c6450021 0x3674595813b059a) (w 0x4c4408820700a6 0xbfc08b40538066 0xd741a7407d80fa 0xbc1818a26822f))))) (q (q (q (q (w 0x355c6ce80530262 0x17a2103c033114e 0x67c00a8db3038a 0x25c03a807d0232) (w 0x3674029813101d2 0x81c01988a71aae 0x67c123834280fb 0x1d45bc8015069e)) (q (w 0xd4c3b580e9012e 0x229c103807d0062 0xcc0988d9d1aae 0x5c2c6407d80a6) (w 0x17c28580c700ee 0x1144127806900d6 0xcc09880971366 0x1f423c85f900a6))) (q (q (w 0x1dc3a1813480ef 0x1f4019813108f2 0x14943a4883880ef 0x17c127858b0a16) (w 0x26a208cc45107fe 0x194226850b022a 0x3a467482dd0232 0x4ec03e813100a6)) (q (w 0x46601980771656 0x4ec08c83e31899 0x46603e80770066 0x11d41ce85050035) (w 0x1dc595813b0232 0x6e03e80330262 0xce2d981411a99 0x4c40298b6b0035)))) (q (q (q (w 0x114c22384548037 0x38c0498a9880a7 0x354469e814f0ede 0x1de27688151a86) (w 0xc2c1848a0d1975 0x13d203ec13100ee 0x129c2c9885d1572 0x22446cd806300ca)) (q (w 0xc406780c5016e 0x1f408a81110212 0x224c65d82bf002a 0xc3c184830b0ffa) (w 0x3c09882e305fa 0x1dc08f87e30036 0xc61e5883a802b 0x1f619d82290f8d))) (q (q (w 0x4c40178cbb0576 0xbe03b801503be 0x2de23d80c319c5 0x2dc2c98b790865) (w 0xaec4e58cbb0456 0x47c3f1828f0582 0x34403484ad03be 0x2174046807d172a)) (q (w 0x3ac03380610f22 0x28845ca87fd01c6 0x540178075144e 0x1f8c00d800f0262) (w 0x1d3200ac077023e 0x560a9801500f2 0x1d32017c45f0b81 0x534395814903ea)))))) (q (q (q (q (q (w 0x5600a876f13da 0x20ea03bc02f1099 0x2c6a03cc8870392 0x259c221807d86b2) (w 0x17ec4498d8f0d86 0x2134046885d002a 0x1e4408f87e300f2 0x15b459440b78de2)) (q (w 0x23448581010c76 0x213401780b68187 0x8b205bc83b00f2 0x7ac13f81af05da) (w 0x25d430b86c31416 0x18ec31e88a9128a 0x8e40468abb0d9e 0xbbc2af8348818b))) (q (q (w 0x426153866f0ce2 0x1174084825b093d 0x6bc27c81b508b2 0x185c3618cb304fe) (w 0x18ec31e88a912ea 0x11641b541098472 0x1eda088c3f10b3a 0x9fc27d800b07a6)) (q (w 0x1c34385866d126a 0x9fc005860e822b 0x1b34177866d0322 0x6bc14d8293151a) (w 0x36408481150b82 0x44418f80a7018a 0x1ff411c85fb1126 0x1e4403c884d011a)))) (q (q (q (w 0x5408f87e30de2 0x1702053c7a910ee 0x22d43358935035e 0x1ff411c8015014e) (w 0x1bc43c8811f0fc6 0x13fa053c079109a 0xf3c27783cb06b2 0xdb40068414818b)) (q (w 0x13fc5f6810989fa 0x1abc3678021011a 0x8e445a866b126a 0x5443b87a9005e) (w 0x1e4408f87e30ffa 0x130403c884d0de2 0x4462fd8893014e 0xc203bc07900ed))) (q (q (w 0x110c27e8359079e 0x18f445489610d86 0x18243284031802a 0x9fc0da800b022b) (w 0x42422141198cd6 0x464357893517da 0x1dc0188abb01b2 0x1e4426808d002a)) (q (w 0x21dc3d486f10f22 0x47c3f187fd0472 0x17ec44980a70982 0xdb427e40778222) (w 0x13043c587ab0886 0x122c25681ae814f 0x17fc17e80ed1122 0x1e4426801502de))))) (q (q (q (q (w 0x1702076c0b700ee 0x1b0c076876f0bde 0x213400a8abb1152 0x1bc43c8811f0fc6) (w 0x3b603c85fb1126 0x2344a9800b04fd 0x224c2de84248213 0x122a088c5c10bf6)) (q (w 0x130c3b7816f05fa 0x3b40688111095a 0x1de03b85fb1126 0x130c3b784ad0f81) (w 0x1f2405b807701db 0x46630486988223 0xc35283f9068e 0x110c00687a90042))) (q (q (w 0x1b343208abb00ee 0x259c22080b70926 0x44400a84f90d86 0x1e4408f87e3011a) (w 0xbc03c884d0de2 0x1d32001c079109a 0x2222010c0030ba6 0x2bdc4ea87d30e26)) (q (w 0x5441d88870502 0x17fc448829d0042 0x47c3f180030e9a 0x13e43dc88c8805f) (w 0x4cc449840d01da 0xa7401080150bf6 0x213404385ff1122 0x1f8c001874d005e)))) (q (q (q (w 0x7a2017c887023e 0xdd400381bb031a 0x2bc33181af0b9a 0x18b433686c30de6) (w 0x1bc53386b112ce 0x170403e829d010e 0xbc42e801510ee 0x1f8c001874d109a)) (q (w 0x2c6a001c83b023e 0xbc443807786c6 0xe010883b0006 0x1f1a010c66d04f5) (w 0x3fc50540038006 0x18ac4a280ad01fa 0xbe659866b0cce 0xc40a8015117d))) (q (q (w 0x1f611c827e80f3 0x202c431863710a9 0x335400840b78ece 0x3fe18b801081db) (w 0x42088c1d50021 0x14dc00841339816 0x53634986d28293 0x1efa085c10b1019)) (q (w 0x1284325414f85d6 0x22f45098792831b 0x22dc4b2863d06b2 0x12042c08501ba) (w 0x1fdc060877d01f2 0x1e02002c7cf0f3a 0x363c1f784b10ae2 0x1b0c1b6844109f2))))))) (q (q (q (q (q (q (w 0x19f446388bd12c2 0x22dc06e863d1152 0xa743ec87cf0ef6 0x1dec04287e08377) (w 0x7560dd87d90f9e 0x18f425788bd0a39 0x1e3a0efc8b701ba 0x6ec00281df18a2)) (q (w 0x1f7a002c00f03aa 0x2bc13e84f9000e 0x364316866d0d86 0x29b44d786b112ce) (w 0x3f427c40079b5e 0x18b436180ad01c2 0x29b400386b112ce 0x922003c29d1b5e))) (q (q (w 0x1dc2056c1c30606 0x1fc422040af8966 0x38645e861712c2 0x1fca05dc0bb0021) (w 0x12cc69840fd8a86 0x3f43fa41bb87e6 0x2cfc1a681f681fb 0x22c442a41c38356)) (q (w 0x6de19081b683ab 0x42419541df9966 0x2cbc5ba85bf0cfe 0x330a0f5c2eb0472) (w 0x117c448420781aa 0x21fc0f48cc28457 0x117404683f301ba 0x3c4b889eb08be)))) (q (q (q (w 0x18740ef8b74845b 0x1f20efc6890cda 0x117c445407d811a 0x1e546a688be8477) (w 0x234677425b8efe 0x205448887fc84d7 0x142a13dc85d0fc6 0x1343ad42818b1a)) (q (w 0xa9e175896906f2 0x2a9215dc2eb0df1 0xa3c2c342bf90fe 0x1f3c06088008583) (w 0x117c01582be8183 0xd941b883a307de 0x19a466186e514d2 0xcd431d402b896a))) (q (q (w 0x3ac5a942bf85d6 0xb362068251012a 0xc9c192821f0b65 0xbf60d7883e85db) (w 0x282a181c2e906f1 0x20643f3889905d6 0xc2e04089d28613 0x27604e833711f5)) (q (w 0x2514455818f0d95 0xde20c7c8b70c76 0xc2c0c7430d85d6 0x1a8a0c7c0dd05d6) (w 0x98c470430b9a46 0x115c42981a10696 0x21c428984af12be 0xd2c00742639106))))) (q (q (q (q (w 0x98a187c081011a 0xa6406e830f1156 0xc5603280c884c7 0x2102110c221001d) (w 0x1fbc41f87d51b52 0x2745fd4317900e 0x1c1c374409d907e 0xd4c04187508637)) (q (w 0xc7e22b886f118e 0x117c11c829919a5 0x31c41e5432192e2 0xd0e22f826a865f) (w 0x13820c7c18f0021 0x19e44bb88b71216 0xc2606e87e70612 0x1fa21a3c24b109d))) (q (q (w 0x70a131c89904c6 0xd0467740a38146 0x3c1f9845f0722 0x20fc12f850d0146) (w 0x1fbc41888330022 0x5b457882fa8683 0xf0401c83e485f7 0x12ac17d871f043e)) (q (w 0x210422b846915e2 0x14a43a08d63001e 0xde4132830d117e 0x1f5454d82390622) (w 0x37441a87a1107e 0x20c441983410fde 0xd062fc884085f7 0xd2617d87ef031e)))) (q (q (q (w 0x20fc3ea830d0681 0xbec1a487ef01ba 0xd062fc886285f7 0x34fa17dc2fb1061) (w 0x22fa1a4c45717b2 0x1fd400883490582 0x15344cf434d9002 0x2fa412f851906cb)) (q (w 0x160c29d84be86d7 0x19fc34189c1117a 0x87c2cc82c10652 0x17e4286871b1006) (w 0xd34008825f06d6 0xb0617d87f31002 0x19fc45486270385 0x31241478c3f0652))) (q (q (w 0x22da1a6c0110356 0x2f64007436d8366 0xdd622b845f06e3 0xa3c6244381917e) (w 0xd361a682c0873b 0x267c10881d7086d 0x34402343bb8356 0x34241e485a500f6)) (q (w 0x153462181b3024a 0x84436d89eb0102 0x3c0e1899f0e42 0x6ac12f83bb0146) (w 0xd3442a885d0022 0x172203dc2c105f6 0x8c42b58cab051e 0x25d445e85850bc6)))))) (q (q (q (q (q (w 0x19fc34086831382 0x87c175859916ea 0x17e4286872310c6 0x2184008825f06d6) (w 0xbec160807b069a 0x363445f87f480f7 0x22da051c3491002 0x105c3748641100a)) (q (w 0x14a2160c2390c1a 0xb0414a86cf09c2 0x87c2df82e705ca 0x8b2160c23901ba) (w 0xfcc13583910bbe 0x1f9c11c886f001e 0xd8c484831e845b 0x1cbc0de822d17b2))) (q (q (w 0xc2444885dd0582 0x37443f87ad0fce 0xc7e17d807b0146 0x12c449f86b71af5) (w 0x1dc4361803b0072 0x2f6400789711796 0x16cc3cd823d07b2 0x28c06e829912f2)) (q (w 0x88611088be869b 0xeee38c872504ca 0xc840468d450fb5 0x22dc04084d3001e) (w 0x19fc34388a9126a 0xd341dd821f0652 0xd3605180dd0246 0x1a3c3ad807f1585)))) (q (q (q (w 0x33bc19789bd0102 0x724007897107e6 0xa643268979047a 0x1d821ddc0dd051e) (w 0x2f64269823d0102 0x9ac45f87da877b 0xeec1de800f0642 0x28c06e831f069a)) (q (w 0xc7e03d82fb0246 0x1f6413282990441 0xbec18f886110aa 0x5d4294422180f6) (w 0x20042fc8308863f 0x2f641b1829e8613 0x4c2318118853f 0xe245f680db088a))) (q (q (w 0x3c1f98abb011a 0x22a44a98967053e 0x87c19487fd0cfe 0x10422240138f3a) (w 0xd6400783f3011a 0x1c6c1f183cb067a 0xc243e78d8d0026 0x4e17d807b0442)) (q (w 0x7c6bd84bb0d6d 0xe433f8681127e 0xba45a780418076 0x87c14f875b001e) (w 0x16cc3cd87e300ae 0x46606e83090532 0x8f423c8239063d 0x10463b431f97b2))))) (q (q (q (q (w 0x1c643ad821f05d2 0x10606e879b00ae 0x3c02082390d9d 0x10606e8119063e) (w 0xfcc21d82a712f5 0xcf4473800f06b2 0xc2400980dd0082 0x4e110807b05f6)) (q (w 0xcf442185010681 0x1fcc43087d90532 0xbec03d82210026 0x10609188fc8027) (w 0xa3c1b440578026 0x32ac34486f30e06 0xbac11886e91382 0x23fc42083910b06))) (q (q (w 0x20fc12f85f90a1a 0x3c1f987ef0022 0x20c402b80130036 0x23fc15d884080f7) (w 0x3c3f780dd0bf2 0x1ec02488310036 0x7da02bc01300ae 0x440d585870556)) (q (w 0x2c4203dc1231b3a 0x1274335838f0d5e 0x25e404686b91966 0x7541f9807b0092) (w 0x48c0e68d351aaa 0x4c00d8145001e 0x11439d407b80ae 0x7fc09881198e36)))) (q (q (q (w 0x8c404a896e83ff 0xdac286813b0722 0x48c0ff801104be 0x1ec02b813d0282) (w 0x4c00d800f07e6 0x32cc4e68b62812b 0x6c00780330bf2 0xa02019c0490472)) (q (w 0xcbc1e5845706be 0x46406e803307c6 0x254024808d0052 0x3c098812307e6) (w 0x6c09e81370282 0xce03d80570026 0x33846e480450e89 0x4f402b807b0066))) (q (q (w 0x4e09180130262 0x1cf41a181c9001d 0x203408187d10622 0x201c3f584231016) (w 0x18ec2e1873e8067 0x3c135890b0d9e 0x8e440a829f00af 0x201c01981030fa2)) (q (w 0xce3f584231016 0x205203dc0130205 0x83403f81050086 0x203425983c90426) (w 0x10e2568d9d114e 0x143c45a85cf0da9 0x1ba417783910cda 0x206c2cc8dd50df2)))))))) (q (q (q (q (q (q (w 0x441c780430bf2 0x8e435c8dd11af6 0xfcc403807b0092 0xcc00d800f03f2) (w 0x202c21187eb1032 0x48c009879f101e 0xce0e180108027 0x10e00885d704bd)) (q (w 0x5da03dc55b0021 0x23844af844b0342 0x20ec2eb830f0696 0x99445f800f08ae) (w 0x20fc41987d51536 0x4c021812319ce 0x2562fc889880ff 0x1fe009873300fd))) (q (q (w 0x20458d835912c9 0x8ac45f828f167e 0x1f1c03b800f10d6 0x1ec3fe80dd1122) (w 0x1ff203bc07f0026 0x4660098077017a 0x63c09dc5f91125 0x4c03b80bd0232)) (q (w 0x4c03d885c80ef 0x28c03f407780ee 0x46600980bd00ee 0x1eaa0a0c0970695) (w 0x12c452282e70c2a 0x21fc1ef872f05da 0x33a0bbc86f0f5a 0x196c03a816d0626)))) (q (q (q (w 0x266417582e904c6 0x151a0c7c64d051e 0x8c403a816d062a 0x63c01582d10cb6) (w 0x3c0bb81bd0e4e 0xa54148864d0282 0x2f443780dd051e 0x1b0c33f863b128a)) (q (w 0x1f9c18788b71152 0x144c03f811900ee 0x6f41a7402b8026 0x87c5a487a30e5e) (w 0x14a419481a10462 0x22a433f802b12be 0x1fc3f3830f116e 0x37400980770a26))) (q (q (w 0x2c74176402b8232 0x1b3401c86890c0a 0x1e6c3ee8719148a 0x2f2c47a8ad282db) (w 0x1d6a0bbc5750432 0x63c0bb88c316d2 0xdb4040808b02da 0x5040078971047a)) (q (w 0x25e415082a30fba 0x2f414782990c9a 0xac08c80dd00ee 0x22fa045c01300fe) (w 0x13620a0c7db12e2 0x18f41188951117a 0x257c48586cf0342 0x3742898141061e))))) (q (q (q (q (w 0xac57d808b001e 0x4c05e85130232 0x1ff4015c07700fe 0x204046878c8117) (w 0x5b60e4864c8233 0x115c0b688bf10d5 0xa643f1416d97b2 0x63e132886a82ef)) (q (w 0x5b400781770282 0xac03b807f1122 0x234455813a8283 0xcf400781770fc6) (w 0xac04581411122 0x3a015c07700fe 0x215457d808b84ca 0x217443080bd0a26))) (q (q (w 0x1fc03b802b0fb2 0x1de403802b8026 0xdb203fc02b0205 0x203457d800f08be) (w 0x4c05e8513061e 0x1dc40c87eb1016 0x2054015807f0fa2 0x2f447e402b8056)) (q (w 0x20ec01580130246 0x2d2421785ea80ef 0x1fe393851312a2 0xaa09dc01300f5) (w 0x1d320a0c13b199a 0xe7c1e4416d808a 0x9b41f1804503da 0x5f4098813b0282)))) (q (q (q (w 0x1dc01580130246 0x30841a3819e8277 0x8cc3fc41418a26 0x246436582d30432) (w 0x50410682eb16b6 0x199c4a989450cfe 0x1fc0d081a70712 0x21944bc8011037a)) (q (w 0x34d46aa88a703aa 0x4c405e8d9d039a 0x514009812302fa 0x3c09d804900ee) (w 0xb1a09dc02b0036 0x4ec666816d82da 0x5f4098813d00ee 0x4ee00981230056))) (q (q (w 0x1fc0d381410c05 0x36744538011037a 0x48c0be8131017a 0x205403b802b0026) (w 0x104412040138276 0x1de309878a8057 0x3a03fc36504bd 0x27641f845f013a)) (q (w 0x6ac04e839d117d 0x3ac015409d907e 0x2043b1854509ae 0x2ed4659843f0342) (w 0xae11c89530ce6 0x199c3708bd30b11 0x191c327850f0226 0xb946b1860d09ae)))))) (q (q (q (q (q (w 0xca42848219043a 0x994007802b0cfe 0x2743ea8a9b0472 0x20d43d0883f0022) (w 0xae30187ef0026 0x20ca089c25f0021 0x10e021802b8056 0x10c3ea838b0115)) (q (w 0xac289883f1066 0x34437b402b8026 0xcdc0338a108087 0x446ed81ab12de) (w 0x4ee009802b00cf 0x18bc3b98c7d0909 0x2dbc380800f011a 0x20043f3886f0472))) (q (q (w 0x23407041418732 0x5de63e838481c3 0x1b1c0708b030fd2 0x1c04007845f035e) (w 0xe645b78399095a 0x14044a5876881c3 0x1c04007808d1aee 0x1f6c4bc823916de)) (q (w 0x4ec0a080e10fea 0x764009802b0732 0x201c015c0130056 0x4ee015810281c3) (w 0x3444638aab14d9 0x3c22f808d0952 0x4ec3e8810b0392 0xac40688190246)))) (q (q (q (w 0xae00980e10732 0xe64015899906f5 0x1792015c01301c2 0x23fc4208d691276) (w 0x12b426684cb01e6 0x4c0158b6f0026 0x38403f801081c3 0x4342b585e280ff)) (q (w 0x210434082eb12ea 0x17e43ea831711fe 0x1fc41f802b0fde 0x144c4cc872c80ff) (w 0x17e4206844e81c3 0xac009807f01c2 0x14e42748ac680ff 0x42e1cc8b6f01c3))) (q (q (w 0x201c009802b00fe 0xae009802b0216 0xd7c1e340418082 0x4ee2428b6e80ff) (w 0x4c020839900fe 0x48c01588a71aae 0xf9c39c824e8083 0x313426684490a16)) (q (w 0x4dc093813117aa 0x4c0158b570246 0x49c2668b550082 0x4c0158041026e) (w 0x6ae26687c08283 0x13345aa8141100d 0xac020812303f2 0x1da015c1410026))))) (q (q (q (q (w 0x20ea020c8770f52 0x97c3e340778056 0x2d1c03e41418a32 0x3644a981090c1e) (w 0x8e419385bf0cfe 0x21ac22f80788213 0x2bec00788910532 0xac28c81410fc6)) (q (w 0x1e6015881500ee 0x217a0a0c02b1121 0x180c45f81b9051e 0x1dc262800f08be) (w 0x21ac0a0801300f2 0xb346ab41af8056 0x1e409181af1b3a 0x6cc55d41af8026))) (q (q (w 0x9f20e4c08d0387 0x12b40d084f90cca 0x2bdc1bf87d3178a 0x115c14c8a770102) (w 0x7665ec841f080e 0x6bc0f6c02b0fc5 0x1dc0ec800f04ca 0x4c03c8141035e)) (q (w 0xac6a1802b10d6 0xac40a40798246 0x17e403cc0790283 0x132412e8534835f) (w 0x68c3e341d9898e 0x23b20fcc02b0347 0x7e40f641ff8a4e 0x88601587fc83db)))) (q (w 0x224a119c2991121 0x23411082330a02 0x146457d800f03da 0x88601581af00ee) (w 0x7665ec81d903fd 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15705055329),(2,1440713445029063975020848317931392342578298385163396259862),(3,11053721301619393815416615307103829986468274839574),(7,1753174),(8,174),(9,9150625511933514039327),(10,15704268833),(13,1761313),(14,309515236545769524621889232925),(15,8457992613195251348008216243159057),(16,1950089428668399638),(18,9150643533480057020530),(19,1414163272303001611),(20,5829873736667206262812),(21,9150643533478849101855),(22,15503646784),(23,19109538921396585914690949577579896854),(24,10589484993954307563542),(25,15503646870),(26,106112536551457),(27,8523359635189951357043),(31,12215115830),(32,70726772570374530085765126),(33,129207314800667),(34,8301967166263631487121),(35,63173310847859545213141137),(36,12214255649),(38,123707273224246),(39,927847086959067169),(40,76170960720805032169447456),(41,118211393142934),(43,35559303343562255727295358687598862362),(44,34760233285634434651275295),(51,1058472920723611831),(55,12618117929805699014681),(56,41210611604508805926315721856813498400),(57,1117005967486558263),(59,9150625505336444272671),(60,9150625515232048922655),(61,1117021915707793522),(62,93695994163116321102151711),(63,1040445326933696657),(66,2620652001841269022544042651241805069601202201),(69,7895751452433276395552),(72,1445724207648178236),(74,136354542354552),(76,1013428677844263113),(78,614088082552514174498726486048),(81,41210753660610542191288864793415860256),(82,76171477279255116385763442),(83,67797768039999964398932169738355474454),(84,309521584070553929409513275418),(85,37782916774043986778521632),(86,68613440133636077340803186),(87,309519770017737215563647959072),(88,1039917390181825225978125156382),(89,9298217486069330231371),(90,119307683184793),(91,623989487689375270816709279792),(92,1013423727491358865),(93,129208119943282),(94,1058472921126355058),(95,8265006138415385100321),(96,5030592244737567328732507689680954),(97,20771540433841510380805340021481799711),(98,34396107108227596510252867912024383510),(101,8265123215508995792923),(102,7969808679346279465096),(112,8523409193480704614602),(114,74961924054138411774369907),(118,15772115113),(121,1135012671697158205),(123,1116978477548183583),(125,104576695600647841765367834),(126,41875225666774144392830268248814780438),(127,12953542829),(128,309514329630138465305336471574),(129,1499200),(130,344402313333372839851149252068897962336289),(131,9150566931048664883227),(132,156544345456591049029028168868616160411679),(133,1058472921126363343),(134,36574286156377732552253472),(135,27506087995559712257204246),(136,12550774955),(137,136354945843383),(138,180165427853344774),(139,968390482010407111),(140,1040445317067300887),(142,129205167079578),(143,1581239),(144,9298167906337228292129),(147,1277980),(153,12550774938),(154,864778000343892001),(157,120410080870557),(160,9150625497639459225631),(161,1035951072483721249),(163,1008911880117485601),(164,136904701427881),(165,8265006123571777503265),(166,1598832848935682120),(167,309521584070535900715809177632),(168,5111707020012651614580096152895518),(169,9664471073),(170,1008893188419813409),(181,9150598470542459920441),(182,318542681460431407608301385647217646510104),(186,1013393482733314071),(187,1139539913173852367),(188,139100771557490),(190,864778000343646241),(191,106115557032093),(196,203417369329699),(197,117655865139289),(198,284753715345052498620337020950),(199,70730425133784216629600288),(200,14905419600110310195234),(201,10588994101595125514272),(203,9298276029016866521177),(205,871585958248666644077842006032),(206,8043492068447883051041),(207,12081004712),(209,128658364121271),(212,12550856818),(213,123709756252274),(214,1121523315976560841),(215,9335169521011100434463),(216,1032479775902142136430881038362),(217,86748064946293707244830742),(219,777461104978174314382530895921),(220,139104664281202),(221,2535585955985303265378411156332566),(222,129206509478033),(224,1008903634921177121),(225,4198698974923095154236652523831318),(228,512536495962291888944903872538),(230,8265006138415519318049),(231,16644907145),(233,75264635128894884081279129),(234,8265123232001669980187),(236,8523409192380924551282),(238,76473302905780356982857842),(239,8782592878151301594139630334378006),(240,465519560400557409046023512178),(241,1040456322452676775),(244,14315123814493904920648),(245,4560672553392653797465530971283359852090621983),(246,9150625497639459143711),(247,47688082829932397421023843468236267546),(248,64475265903537215234865257122017591328),(249,1116998272919207993),(250,10671562897),(251,101716906598566),(252,9150625497639460200479),(253,1058472919582482546),(256,129206173704365),(258,105563787370529),(259,27808651527870649867673622),(260,76171477175660780352585842),(261,11812552870),(262,9298167925029865488417),(265,116562125734033),(267,64470093344386203849759068954793607185),(269,14351832620417824284678),(272,614088082036018818246244565023),(277,1117021356958621783),(278,337597330791548120343539741355466148806687),(281,1117021354810875959),(282,120960977428594),(283,1121523315976298665),(285,1117019157935366231),(286,14564114486),(287,284754017687187867269845041178),(290,15503655095),(292,6936818041063652671602),(293,12148170866),(296,12282388594),(297,12550824050),(300,47152719195987748139262007),(301,614076294640216583453972627486),(306,4464548962834684764192),(307,71284395073505132211378290059744043040),(308,58035080966592741019230241),(309,284753715345052498620269723679),(313,136903627563122),(314,11437697482706760646694),(316,547231159702156347152316678292),(317,5801348568476304855708753906556959),(321,12282405017),(323,105565264421008),(326,71284395073523871631597055878535258134),(335,1058472921126330575),(340,127008291610783),(343,1008911879848984609),(344,8265123215508592926751),(345,70726772624412777812230184),(346,1058466322378367130),(350,14698111004),(351,710615365687965782955581202463),(352,172873631210643075452992063638485656434165257928433681),(353,927847084743696443),(354,139098825392161),(356,1116998273120706712),(357,1017933926738837618),(377,9187537021625127215218),(382,106394622638942783038742560),(385,299616248522718419313334919194),(386,1139535512979595432),(387,129208119713906),(389,296757131670325759187838689644500419346461),(390,309521584070432314625576140826),(391,8671010108833265868823),(392,299616248301339463385859964953),(393,76470461755878696518033545),(396,136904366006386),(397,1670871199909281824),(405,15089702383366206349318),(407,62871779981883183280570394),(409,129758144512187),(410,1032479775902164654429017956383),(412,10671595670),(414,127008694264015),(415,8670956121173276180594),(418,846816878936697266070224044054),(420,74961924220789191112073274),(423,14228750536),(425,119311441690777),(426,129208053096662),(427,8302003222551797006486),(429,179225227747334),(432,124259512262770),(435,986406529720017050),(437,614088083253598540094027997299),(440,127008090218582),(441,6369444191265950461862153529212954),(442,1040445321497026649),(444,299616248522722925113529073690),(445,120410416431258),(446,121510599196879),(448,69823103579780236181962784),(449,1058466323519627465),(450,139103053766856),(451,7933045821430000328857),(452,11437373169657520111647),(454,1035919732711039073),(456,34760233285631685872205855),(467,113262248452210),(468,136354610241650),(469,1139539912234213546),(470,129206643695786),(471,37781108803955435071840278),(473,130869429999517199419834399),(474,1035948325248131186),(475,9298167939323516395550),(476,103367400765086945107173401),(479,12550840477),(480,3579082717203257491473),(482,10670530583),(490,9150593953747551846433),(491,19647258430245742634549270),(493,1013428127551561878),(500,15772115120),(506,12987070831177366765585),(507,1522279351986061395),(509,130306356666570),(510,9298276035065322070130),(512,120410819158130),(514,14295916658),(515,120410953375858),(517,14430134386),(518,14698569842),(519,981904030141407347),(525,931043344219167655751412285492),(526,11806479223652350337056),(528,15772000401),(531,1135036313881780394),(532,106393515609144217955926048),(533,9298276030114432458866),(536,15704998054),(540,73752592536779443454320793),(541,26297162157928485549760538),(551,76171477279255118197964914),(557,4612122918172804653088),(566,10671595673),(569,136903762043084),(571,623991603198879133623030046752),(576,1032495794575179479632694444058),(578,121510733349021),(579,1058466323385409693),(580,118761685950623),(582,1008925627905581208),(583,4612231017210728636504),(584,136354878382177),(593,284754017687192385712879280150),(594,309521584070576445756839034909),(596,542278793642921171429886263318),(597,139103053611165),(617,127008023109782),(618,8670983145520625279090),(621,1139531116342493384),(622,93695994163116321169399833),(623,284755831075917288663650066470),(625,37783174906860529969782809),(626,1135036313882026191),(632,136903292002418),(634,2535600816705977789725482202652727),(640,309519768837001462063827255318),(641,106115557187752),(643,1117015867252736089),(644,11806461178467179749408),(647,2900067),(648,129205234262191),(649,129208120270962),(650,15705358563),(651,15436898419),(652,15705333875),(655,1040450825364340943),(657,8302003222002040750194),(660,16926990841650492131721238),(671,127005338443921),(672,128655746531377),(675,124258908258418),(676,8634116677871190270150),(677,1117021365616713943),(681,8670987641972487217325),(688,102815746965618),(690,9150296712870456139806),(691,1040449725651345608),(692,138554371571884),(699,1932094823784398922),(701,50478224155869445255217178),(702,136354609979506),(703,12953460881),(711,118210453299357),(712,134155586650226),(713,134154512908402),(714,9187464955233519714418),(717,115461137539186),(720,2332717292293651395036583345496090),(721,36272091640008665385730100),(723,123705729720470),(724,1008923978100834393),(725,136905641074802),(726,136905640812658),(728,134151090159730),(732,1135041810500321395),(733,14942407690241203429452),(735,284745856294081232413839851546),(738,1008927826459050128),(746,963203790936997240536834424849),(747,15235399794),(748,11806479192865621991456),(752,963870386419859479),(770,213857293385734),(771,126458200187082),(773,218255339896838),(774,14315123789751604543522),(777,224852409663494),(779,3449143),(780,8671010163818981802098),(781,1418687215110324256),(782,3547451),(783,37782916774058281973399612),(792,106115086680118),(794,3732416480631746550397719739105311),(796,1121520563573293170),(799,37783211921949166198456352),(800,3547423),(801,14499591230488700059682),(803,3187043),(804,98967926169768),(808,215506963718150),(809,101167352111273),(810,37222805907830878543908830464879026208),(811,65289705903524282327285908),(812,12766061198457352970266),(813,9150404801458388541468),(815,10604134430),(817,11437526309087280939033),(820,29319845686869884500394006),(822,3547447),(825,3383611),(834,76169411027718040785748122),(836,3547457),(837,309521583664748076135027572765),(838,1441958),(840,124807925784691),(842,1837523629186318408),(843,1747451636638908488),(846,213860112490506),(847,114860939934220949031190560),(848,1035933477075427359),(852,1062978720179241074),(853,86446867058562757462065183),(854,284755528881373903497283764246),(855,3514711),(857,284745856257174233466464870422),(859,342314805647982598),(861,3514715),(863,309519769833269774274917711901),(864,14942272545964605792262),(869,94905288935630121780789279),(872,11585118278274758623261),(875,940872213031940002235445379123),(876,1711489362825216060),(877,129204361732241),(879,1040451924674601105),(880,3416435),(881,3449203),(885,8357293687853022903863283177455672),(886,1585320401322639377),(890,34758831188952601950732314),(891,129207314800794),(896,1040453024387555530),(898,13892198475),(899,1950094376806252576),(903,29319845736440270149992480),(904,1058472920454783090),(907,986406529451376754),(910,968388282987159702),(912,100617059377297),(915,1058472920589369458),(921,123709689544818),(923,309514329630138468605683433504),(935,1139526168338645106),(940,824254950284402785),(952,284755528881373903497283780640),(965,15053106169082507141192),(969,1058473471284658290),(972,14942272559708702466054),(984,96721149830542548432846878),(986,35560540677029360042707556189195206686),(987,18692771495942),(989,1053942378966736919),(990,106114617491601),(992,120960977182834),(993,106393737087166692446355488),(997,14020088505352482938909),(998,1121523315238363340),(1001,990912328974418034),(1003,1121520564580032626),(1010,103366643630194),(1023,134153036587122),(1028,9298276030114432434290),(1038,794823699591872109683300106262),(1047,15906595021),(1057,8043744286519219970071),(1058,6789108968389319205000),(1059,1666451723256750181),(1060,9335110967620418527346),(1061,927828391167008801),(1063,1139534962686836850),(1064,1121530463204606041),(1068,136904701567183),(1075,1121525514999652527),(1104,1117019716348928166),(1105,1139528917520367730),(1106,13893189833),(1107,1008911880251637793),(1108,3383583),(1109,309512515282083774287235506198),(1110,3689583026114675408906),(1111,118761685926041),(1113,1117019166458708057),(1114,11437373169657520209951),(1115,10551947470165694996502),(1118,3449209),(1119,4464548963384440586272),(1123,29319698112917294823981078),(1125,36574286124865180886564896),(1128,2892063),(1130,102816485294234),(1131,2892091),(1132,103366643654770),(1133,126453501665361),(1134,711647912471961630),(1135,9298140884736309698590),(1139,123708951281809),(1141,1059731987518848873676346228762),(1142,990912328974811250),(1143,123705729663121),(1144,118761685508210),(1146,34458075451054643992690728),(1148,13893214406),(1149,945838393240854617),(1151,1135043459364593779),(1152,120960977199218),(1157,86441553801713007995387935),(1158,126450347286561),(1159,675606471069343827),(1162,1310879),(1165,126456052441258),(1167,1121511768352768114),(1168,8043618185727237677083),(1169,2629947),(1173,869297544567799922),(1174,1139513522008596634),(1175,118208238706841),(1176,1053965472469549145),(1178,3514721),(1179,1121499123700424818),(1183,3383643),(1184,8670987648019868377263),(1185,2842939),(1186,3416379),(1187,2580767),(1190,29319845686888028388589600),(1193,3383607),(1194,1032495794575179479080858001434),(1195,2629943),(1196,19647073926779507122053142),(1200,3449175),(1202,26599578080260235488083990),(1203,3383639),(1208,9150593984536427307062),(1209,284755528844462396549617623062),(1210,3416445),(1211,3514655),(1218,846816880043695580120248672326),(1219,29319845722916825407553568),(1220,777502511240898437642916806682),(1221,15772115110),(1222,18136064257745605194104854),(1224,869297544567668850),(1225,3416411),(1228,129208119681138),(1230,12214255646),(1231,127005875364010),(1233,1134992872366907451),(1234,1035930179346112573),(1235,968391028141899890),(1238,8265123215508995563547),(1242,8043645193034236928064),(1243,100616455315570),(1244,1135030266030686301),(1245,138554371612844),(1246,29319808829438023770046493),(1248,3383667),(1249,3039553),(1251,37783211921949166198521888),(1252,37783211921949165929889821),(1255,102816753819802),(1259,37782326473739374294351901),(1262,9298275992726473170974),(1263,55616786528941771532173456),(1265,76472675473257231524511897),(1266,571996609764109550677863374870),(1268,1116976274834137143),(1269,9150593986729276547159),(1271,1414215499172503594),(1274,129207314800838),(1278,14161272986),(1279,7084369466306188484638),(1283,12685009069),(1284,11745444009),(1285,11585073225236054728730),(1288,1058466323049865370),(1290,1396207697464320022),(1295,127008023109834),(1301,14698143894),(1309,126456119107681),(1310,14698152095),(1311,15705055328),(1318,1058466322915647686),(1319,1292586425544015904),(1321,120410617782426),(1325,11843354666614263267366),(1332,27808651491856696322809878),(1333,134702725243050),(1334,26599578080272879938953242),(1336,10671595665),(1339,1040449725517127830),(1340,12765709902292852490266),(1342,1013413832088191132),(1344,29319845736440270149648410),(1345,1139539913509396685),(1352,120407261962397),(1354,118208171548817),(1355,6899870500373311791134),(1358,29319845722928921377816598),(1362,3689727158897085054986),(1366,12987070831177367224400),(1367,111829881506892948957519927),(1372,1135035763588341853),(1373,10551929453568162258970),(1375,126453501403185),(1388,11585118263981107462186),(1391,869297544366366874),(1394,37783211921946417352228890),(1399,123617277192009961460531234),(1400,127008090284233),(1401,4612172457219889520669),(1403,127008023109787),(1405,1117019716349255887),(1406,127000640020519),(1407,711654512695975969),(1409,4612231017210728644696),(1413,1693419988130308152),(1414,940939013525403965817992208413),(1417,15237942961063468875798),(1419,856730677555863171586124382323),(1420,3039579),(1421,128657491878086),(1423,8523404687681785553040),(1427,1392689),(1429,864778000343957537),(1430,1121523315976626377),(1431,15089887047994768236578),(1440,3309667),(1446,37783396492986988307603485),(1449,7748434238013682426006),(1450,129207382008015),(1455,104576326562183576145059869),(1459,37782916796570231252451357),(1463,14765744330),(1464,11806479192865622130720),(1466,11806479192865622065184),(1467,12617998506),(1469,9298167906338033598497),(1471,10671538209),(1474,6899793938074766155806),(1476,11437733490063571353655),(1483,129207314809039),(1484,111829918476942290041921591),(1485,129204025663563),(1487,129207314800721),(1497,1008893188419747873),(1498,11437499272096421175334),(1501,1117015867454570701),(1504,76171477324280667164786838),(1506,1044962121573064870),(1509,12987052816778589241376),(1511,1445686270402904102),(1512,120960977641626),(1516,127008090284239),(1518,1058448729051619482),(1523,12349530271),(1524,123708951314577),(1526,12617969311018801094687),(1530,120407261962393),(1531,7121289988699447361689),(1533,1117005967486885977),(1539,12550660249),(1540,1135036314150519003),(1543,1040455773099507878),(1546,102816753819818),(1548,101716571013289),(1549,139100771688618),(1552,1139539913509036205),(1553,1135026963334570077),(1554,123705729687702),(1555,118208238706845),(1556,106115355115578),(1558,14429937823),(1564,106115086909494),(1565,9150566947541339070491),(1567,1359921),(1568,136355079987368),(1578,8634098642579275219111),(1579,103366643630231),(1580,9298167934925336166493),(1581,1103511113872875695),(1584,29319845686888028321480733),(1589,9150422813660022513722),(1598,129207314800841),(1599,1135036313881641130),(1602,846818694760842776950768074774),(1605,9298122867041077305433),(1608,1445719259778662482),(1612,124806650757288),(1615,12550774929),(1618,11585253399457786454071),(1619,1008893188151312417),(1620,15975443353523980795952),(1622,1040437628540108969),(1623,127004197142558),(1625,11437499272096421175318),(1626,8375664084311025746090),(1627,1139513522210095258),(1630,103366643802285),(1633,27808651527870649867649046),(1636,86446239720617418101612566),(1645,1135036313881764015),(1648,8043645194137707954209),(1650,1035914785914888225),(1651,981897980947972123),(1654,8043649714780571410522),(1658,9298140900131283918875),(1660,8265082711157144895632),(1671,7896044216647773003834),(1672,7895909108658951888924),(1673,12282232991),(1674,123709756268701),(1679,9298140883638609731611),(1685,1053959970750406745),(1686,1035947771532107803),(1687,12765561280206010277919),(1688,27808651527885493341773846),(1691,129205569708205),(1692,11585118260681968443421),(1696,981871590654828571),(1698,1585320401054195729),(1699,1302561),(1702,9150449851754554531870),(1706,8265123235304366096417),(1707,1008911880251736097),(1711,1441962),(1713,927847086824071227),(1715,15200680102428179562528),(1720,1058472368820109487),(1724,1400667868462891030),(1725,12765664862997775466522),(1726,1392806),(1727,7084369463005371957271),(1729,12765664863547799822362),(1733,11806974655895244832800),(1735,12987070831177367224352),(1742,1008911880251703329),(1743,309520072249192106574746091552),(1745,123159127916625),(1748,96718677800160054364004384),(1749,864777999537807390),(1754,15503646887),(1756,1135026966690013277),(1757,1135009371148263485),(1759,284753715308100463677694885914),(1768,299616249518986732075724759071),(1770,916113412467674390415538610231),(1773,129207314800791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c3fe80d30edd 0x118c1ad40d381e6 0xcac5f684450d36 0x129c0c2800b07da) (w 0x254c4b380d10712 0x36a4175867f07ae 0x13343fe88911126 0x3c046823301a6)) (q (w 0x6bc11081ed03b2 0x1dc03c802b0026 0x228400840778282 0x25d433f86ea8283) (w 0x199c4a9859905d6 0x22443fe8cb31126 0x6c007808d0466 0x1dc2fc81f90092))) (q (q (w 0xac40a802b00f2 0x48c0d5817c835f 0x4c03c8077035e 0xdca03bc7fb0027) (w 0x1a5203cc9530ce6 0x15d459784fb0962 0x1e433f86c30652 0x21cc3d3846708d2)) (q (w 0xa641bc82e5117e 0x1f1451d87e10472 0x222c434885b01ba 0xf0203cc01300ee) (w 0xe1c1c241ab843e 0x22cc0078b6f0812 0x1f8414c88bf04ca 0x145c541888b1476)))) (q (q (q (w 0x1e443488390732 0x1e600988870026 0x34ba0d7c21b0c19 0x24fc4ba86cb0dae) (w 0xbac33f86810ce6 0x107415188ac83b3 0x271c3ee802303ca 0x367c1868ae503b2)) (q (w 0xbac2cc80dd0966 0x7b6175863483cb 0x216a0fcc0131475 0x4c44581f903ca) (w 0x79428b8c0883cb 0x1e400987fb111a 0x224c0f2c01310d2 0x4c445407980f2))) (q (q (w 0xddc044804083f3 0x53c28089c701b2 0x1f8c14c830d021a 0xbac0fc85991476) (w 0x4c0f287fd00f2 0x2232020c1e510d6 0x1e602080130bf2 0xc920a7c4cd16a9)) (q (w 0x2bcc09340918122 0x5ec5f4838f008a 0x1d2c0f6856f157e 0xa943f084e510b6) (w 0x177428b828f0532 0x5ee44388391116 0x24434188bd1615 0x1fec175817b16e2))))) (q (q (q (q (w 0x10403c888b0b32 0x4c40940418026 0xa2a020c04100f3 0x1bbc20d417b8eb2) (w 0x1b6c390819e83cb 0x7e65cf8bca83db 0x95c10c821d11e9 0x251433f86cb16ea)) (q (w 0x22ac45b863b1152 0x165c36c84d483ff 0x8c416585930a2a 0x101c4a2897505a2) (w 0x88604b8b528437 0x9062fc8a3b10d1 0x14c45183ab022d 0xb44169823103a2))) (q (q (w 0xf5c33f80810ce6 0x15cc0f24117864a 0xca443987a7165e 0x18f445488bd0cfe) (w 0x12ac2fa41e58532 0x14c48d835d03ba 0x6e40f281250102 0x45c17182e5134a)) (q (w 0x37444387c51072 0x21a404587e10532 0x4c3f080411116 0x90442d85f900ee) (w 0x4c44680131116 0x22e068881c80a7 0x1f8414786ab02f5 0x1b343208265117e)))) (q (q (q (w 0x17e443481f908be 0x1f144438849001e 0x14c009888b1072 0x14e009888d0082) (w 0x180a08bc59b033d 0x17320bdc0530bba 0x1a9c29e83f7087a 0x1814309849d0d2e)) (q (w 0x12e425b80230d6e 0x19cc24088bd05a6 0x2dc433f86810d06 0xa2435d828f0012) (w 0x1e9c0ff808111d6 0xbac13b825110e6 0x1c741a7400981ba 0x11e42918099134e))) (q (q (w 0x2040468175001e 0x243f082991156 0x20e442d888b02f6 0x14c03b80410026) (w 0x25dc03088ea8013 0xf5a011c0d1024a 0x8c508408b8116 0x12a2011c08100ca)) (q (w 0x2aea04cc12501a2 0x2f042c940438086 0x2dbc2068251098e 0x86a011c3990046) (w 0x3a0bac33f01a2 0x1a0445481750086 0x8c3f08da90cfe 0x20e4443888b02f6)))))) (q (q (q (q (q (w 0x14c2ee82eb0012 0x26020801300ee 0x12cc080870514d1 0x2600480788047) (w 0x240a2801310d1 0x1db40228ce48083 0x4dc09881230d42 0x2400980411072)) (q (w 0x126c5cd85e68013 0x4c00488128083 0xca2009c5f70013 0x194a022c295043a) (w 0x26642534053856e 0x6d40c2811480ef 0x45628983a880f3 0x8e4659807904fd))) (q (q (w 0x266468809880f3 0x5d65ec84710acd 0x2bdc3e9842d0a3d 0x180442a417b97b2) (w 0x77608f87e28373 0x1d6c26d84a50fd1 0x1bdc63e80eb00d2 0x1f9c4b881dd0732)) (q (w 0x19a20eec4ed023e 0xf3c0688b6f095a 0xc1cc8b970dee 0x77600781dd011a) (w 0x28fa0f2c11f0c61 0x251469c41ff83ba 0x121431d88710ed2 0x2dbc55d80e1070a)))) (q (q (q (w 0xe6437b8c7d01a2 0x7740f2823903fe 0xc51f40e1801e 0x386070811503bb) (w 0xe640fc845f0131 0x2343fe8c290133 0x3c07088010f9e 0x14642a540e1823e)) (q (w 0xd8c4fa80e117b2 0x386070817b01c2 0x351208ac11f0fa9 0x1e43db866b126a) (w 0x35e413f407981b2 0x171a006c00b001a 0x15c445e85fb11fe 0x1e455d88c70c7a))) (q (q (w 0x23411c800d0f42 0x20fa0bdc0e1107e 0x4540bd81f988be 0x3843f7800f01c2) (w 0x7fe300883282f7 0xea20bdc0e102f6 0x19b45c4421b8bae 0x172c6d186fd0f7a)) (q (w 0x88210ec4ed1196 0x88620480eb06ce 0x8840394241824e 0x21042528127043a) (w 0x5ec00885fb11fe 0x20fc10d811f0faa 0x74120421d81c2 0x20d43d0884117f6))))) (q (q (q (q (w 0x47c3ea82390bf6 0x38410d817b043a 0x3840ff80e10fde 0x1f640578c3881c3) (w 0x13b408f879b12e2 0x6cc03c8aba815f 0x234135800d0f4a 0x117c116400d8472)) (q (w 0x3c057800d13d6 0x2182006c4ed023e 0x22dc2c288630b32 0x19ac33389770dc2) (w 0x31045e281a104fe 0x20450f854d195a 0x8e400885fb09a6 0x2bec11e850d0a32))) (q (q (w 0x38408f800d17b2 0x17ec2478802801b 0x20043f9834900f3 0x3627680e1001a) (w 0x113c53c83510165 0x2a0436183ed127e 0x17ec3f484b31b1e 0x1f8c4b887d91242)) (q (w 0x2be27680e1023e 0x224c11581931215 0xd7c00c40b390ba 0x294196879303c2) (w 0x31c06481cf0396 0x1c9a00cc07502de 0x18c2a340a59776 0x26e452740c780ca)))) (q (q (q (w 0x27920bdc4ed1992 0x215c3a2800706b2 0x23461d80dd0f4a 0x2340bd80190386) (w 0x144c06384ed014a 0x3c05785fb0166 0x168a003c00d01c2 0x30c1e8833504c2)) (q (w 0x242c25981010c76 0x117c22c845d032e 0x2342fd800713d6 0x13b4070800f015e) (w 0x144c2a44007801a 0x384003836315f6 0x31c00c4007801a 0x1405285fb0e76))) (q (q (w 0x144c1878afb0182 0x1fcc3e787fd0692 0x47c00680071002 0x1627680e10246) (w 0x17ec6dc8b031081 0x1e0708005107e 0x2fec05483ed115d 0x17ec6dc883f1082)) (q (w 0x1c22b81f9001e 0x20c408a80dd0472 0x143f780e1000a 0x19046738aba800f) (w 0xff400782fd0d9a 0x17ec091883b1b72 0x3840028007022a 0x2bec11c8056800b))))))) (q (q (q (q (q (q (w 0x14643fe889101ba 0x10640a6400790ba 0xdbc28d850f074a 0x10ec1c8810f1a62) (w 0x6e406e83f304d6 0x29da006c239011a 0xc441f68747012e 0x21540ea886f0722)) (q (w 0x3c57d850d053e 0x7940038239001a 0x1461480e1000a 0x1f6c05e87e2800f) (w 0x1d1c14e8084801b 0x6c202bc86f0a0e 0x1da44dc83af05e2 0x18ec06380570032))) (q (q (w 0x21c4052890b0a26 0x17ec42a81d510d6 0x1c006800f011a 0x180408f80e1000a) (w 0x2bec2898a3e801b 0x360038005001a 0x343fe80bd0fe9 0x1e003800501c2)) (q (w 0x16003800503fd 0x3a003c7331065 0x17fc002400d90b2 0x15e336807c800b) (w 0x21aa042c4bd13ad 0x135c1624015802a 0x541cc84e516de 0x329c02f8656812f)))) (q (q (q (w 0xe0c03f8a11149a 0x4c424280eb06be 0x9e202fcddb0732 0x6f436d86df086a) (w 0x376c02f81551766 0x4c428c839916de 0x14091809700ff 0x2fda04bc6010022)) (q (w 0x8440d3819f19da 0xd40ce82290db6 0x36fa057c13110aa 0x15a40e8854f071e) (w 0x8a40de86db041e 0x47c024801b001e 0x1abc64240b38bf6 0x375425c86e70b76))) (q (q (w 0xf540a981211ba2 0x23409185fb0166 0xfcc1c8851b01ba 0x8e400d800f002a) (w 0x143c369811f0092 0x48c05783f30722 0x12411c801b001e 0x2dea059c015023e)) (q (w 0xac407b85fb04b2 0x47c02481230166 0xd2403c87f48167 0xac203cc8010fe6) (w 0x143402c8123015e 0x1e411c80150166 0x14024801b001e 0x17fc04b8011023e))))) (q (q (q (q (w 0xcb442240798c02 0x12b4253811b00ca 0x1d400b88411606 0x1d0422f82b50bf6) (w 0x4fc41f876301d6 0x20cc41d80350272 0x1400d800f0262 0x360a00bc5ff00f2)) (q (w 0x23fc6dc8b991632 0x47c02480dd0bf6 0x20cc418801b001e 0x1400b87ef0bfe) (w 0x164200bc60100f2 0x10ac125833b04e2 0x84436d81a7033e 0x17fc28985fb0452))) (q (q (w 0x329c00c8bb280f3 0x17fc06380a500f2 0x442fd80150a26 0x1400d81310246) (w 0x1740f04019802e 0x69c0bf833b1012 0x17fc2fd81270c32 0x4e401a80110452)) (q (w 0x642eb88331076 0x5c002801b0262 0xc43540058c02 0x1e2c376803c8007) (w 0x5e30586130c42 0x216a00cc005110d 0x34406e88390dee 0x2dba01ec019000a)))) (q (q (q (w 0x2e5c1fd89bb099e 0x1761cc85170a9e 0x20e41cc83b50e2d 0x3c046809880f3) (w 0x1742ff888b00f2 0x143f088391a6e 0x243c054405d823e 0x8e444684b31606)) (q (w 0x222c43480810bf6 0x1e608f87e10bfe 0x22b432180010ca1 0x282c16a827f03ce) (w 0xa6c14989450c2e 0x494294863b0c7a 0x8e443987a700f2 0x17fc445811f0fc2))) (q (q (w 0xf4434805d10b6 0x29e2000c0050032 0x1ca449f80390d6e 0x363c1d081bd0d86) (w 0x1e9c3a5888d06a6 0x20c205845111f6 0xe641c80810112 0x17ec01c80231119)) (q (w 0x222c08f87e11072 0x8ec0e440398bfe 0x42ff8039001e 0x21a43f0805d10b6) (w 0x1408f803d1072 0x600287c50032 0x6c00c800506a9 0x19641e640198002)))))) (q (q (q (q (q (w 0x2a743618359127e 0x223201cc4b3155a 0x1541e780390bf6 0x17fc445845f071a) (w 0x216c11480dd0422 0x4c401a88390f8a 0x6c007808d000a 0x6408f80010092)) (q (w 0x143fd800510d2 0x1e645a040018c02 0x1c6c1fa8802800b 0xfd43cb40198fe6) (w 0x2dba01ac7870e2a 0x62c58140398b8a 0xf65b784ad0e02 0x1e543c883990f1e))) (q (q (w 0x1e243cb85ff0cbe 0x15648a85fb0002 0x115c22f83710f1d 0x1e543cb83b71606) (w 0x1e242ff85fb0cbe 0x15648a80550002 0x28f402ec0010f05 0x2d3441f407980aa)) (q (w 0x163c09380899082 0x17ec3c188310fde 0x25e000805500f2 0x2e6204ccdb905f9) (w 0x1b0c4e0883111fe 0x25c00787ef0132 0x17fc02a80790bf6 0x22ba03cc0551066)))) (q (q (q (w 0x15441d40978812 0x402a87828133 0x19b4039827c814b 0x68436680810126) (w 0x3c60782fd0252 0x17ec6dc87111332 0x20e441985d70436 0x1e42ff80a500aa)) (q (w 0x408f899d0132 0xe640bb8b6e80ab 0x1e3c01e879480e7 0xe6403987970bfe) (w 0x159201ec0010f12 0x1e5412c8b0302de 0x1e658f8bd880e7 0x5bc0b988dd0f6a))) (q (q (w 0x24e3c78789023e 0x3c01a81bd0f99 0x275c33c83f3126a 0x1cc04987550da2) (w 0x1e3c2fd879711be 0x1e2411c803d0f0e 0xd602a80010efa 0x200c40084c31605)) (q (w 0x59c1cc8038807b 0x24e02a803500e7 0x21843a2829d09b9 0xf6635803c8133) (w 0x29622b8bd91165 0x187442d8b0d1119 0x25d4361893f0d9a 0x10a403c80a98d8a))))) (q (q (q (q (w 0x2d7a03cc127014a 0x19ac3618099127e 0x3c28382670852 0x49c01e8c2300f2) (w 0xf6432a800c807b 0x13ea03cc7fb0e36 0x308c46d876d0152 0x322c35f87448133)) (q (w 0x2966118d1108c2 0x2a63b387570ee1 0x9fc2cf81b51159 0x9c2f2855d1966) (w 0xbc43e58087059e 0x2d7c11c88630e8a 0x1c2c49f88470152 0x1b0c33586790dce))) (q (q (w 0x3c052842904ce 0x1e411c809910b2 0x24c2fd803d1846 0xd40ae816702c6) (w 0x34434402780aa 0x2d344eb886f07e6 0x21542fd88711372 0x1fd43b4823900e6)) (q (w 0x15401a815d004e 0x9e02e800d8006 0x232c252829d0ea5 0x23fc0938bfb107e) (w 0x58c2fd87ef0bfe 0x9c0b38da302ba 0x34419800d00aa 0xa742b5868a801b)))) (q (q (q (w 0x2234459874b16ce 0x222c3fd88db0eda 0x58c0b3815d060e 0x3402a80010cbe) (w 0x21a2013c5ff0bf6 0x40138789060e 0x186a006c003001a 0xee44314027879e)) (q (w 0x1bc3a640358ea6 0x694008403d9122 0x1760eb801080ab 0x42037c1db0021) (w 0x69c0084073844a 0x24e113801080f3 0x4204cc2230021 0x281c00840a58aa6))) (q (q (w 0x2be50480108153 0x42059c91b0021 0x250400840c19832 0x31e4cf80108187) (w 0x42070cc550021 0x32d400840f7997a 0x43e17980108203 0x4208acbdd0021)) (q (w 0x8dc008411b8492 0x48e28880108243 0x4209fcc210021 0x316c008414d952e) (w 0x55666d801082a7 0x420aec53f0021 0x219c00840e581ca 0x2b6056801082c7)))))))) (q (q (q (q (q (q (q (w 0x420b3cd710021 0x7dc008416f874e 0x5de656801082e7 0x42082c1050021) (w 0x7b4008407f80fe 0x14e029801082f7 0x420bfc36b0021 0x6c0074011813a)) (q (w 0x276000878e8037 0x320c5c9dd1731 0x27604e81939a8e 0xc657807f09c9) (w 0x2c0c65740038bf6 0x117c3c18003076e 0x43c487950f2e 0x17fc04e800d0036))) (q (q (w 0x144a001c1930bf6 0x2672006c50d155e 0x6001811f0002 0x2632001cafd0cc5) (w 0x1804000407f8342 0x276004878e8003 0x13d400d411f8002 0xbac3c383b7138e)) (q (w 0x440941938f2e 0x3444d28378832f 0x26c497812f02b2 0x99445f800f1166) (w 0xa6408f87fb10d2 0x222c08f81971a8e 0x115c478800e8137 0x21a414c88bf04ca)))) (q (q (q (w 0x351c08f81970136 0x2fd204dc88b023e 0x39c37b416182c2 0x1acc1e2837881cf) (w 0x67614c87751346 0x1bdc05981d113dd 0x9e5cb80270167 0x24520d2c5f90135)) (q (w 0x12f400f41a782be 0x2234394876d1a5a 0x2cc42d891502d2 0x142433f86810ce6) (w 0x204c41c81a71b76 0x69413b80010ff6 0x47c6a3809b023e 0x26e2fb801f9116))) (q (q (w 0x2ce290851b0b09 0x2aec0058185035d 0xe6409d400b80fa 0x5a622d85be8277) (w 0x116c055856d0e6d 0x61644682eb0966 0x2043398ca5025d 0xbac5b885010cfe)) (q (w 0x6160c2885a834b 0x21a4409883909ca 0x145c04d80010ff6 0x6bc0008142835f) (w 0x55c538871a8287 0x43fa87eb017e 0x6bc6a38142817f 0x1d2a0a1c01f0bfa))))) (q (q (q (q (w 0x234041800f0b2a 0x7bc3b640838102 0x3442568125090e 0x1e9c1cc833f11da) (w 0x2cbc053415790e6 0x1b0c1488b7508b6 0x22a41eb89610cfe 0x1bdc06881250c7a)) (q (w 0x21cc0418157001e 0x20e400f82eb0f4e 0x26c44681430cbe 0x1fec0cb8869030a) (w 0x20e00f85fd0136 0x39c01384c3024d 0x20e444682eb030a 0x443487fb1026))) (q (q (w 0x17f404182770136 0x2a440a34027803e 0x204a041c13117ea 0x9c0008869121a) (w 0x262200fc01f0bfa 0x1bdc31d80d1128a 0x9e40d87970086 0x26e40681bb1015)) (q (w 0x39e48589470d95 0x15441c785590c3d 0x23404d41438aae 0x21c07e409b8efe) (w 0x1fd4007873b1a1e 0xa5c043802081fb 0x8601a87530d62 0x3cc3ba8d1f0b41)))) (q (q (q (w 0x218c1f9802108da 0x8e4000881b10e2 0x35fc23086ac8043 0xd63af846d0e7a) (w 0x6240f883a30d39 0x1c0c24b84fb0166 0x1aec49a86e30cfe 0x19e433b867301be)) (q (w 0x50c0e882cf047e 0x214259803505d6 0x8440140b387e6 0x19fc2ec807c8043) (w 0x1f633b86730c2e 0x37e14b80870a01 0x50e19289571169 0x28e00080a30fd5))) (q (q (w 0x1e543c4845f04b5 0x51c07886f6828f 0xe645b78701001e 0x55e12d878881e3) (w 0x115c0ab80a109a5 0x3144b940a197b2 0x11b40f9873d1afe 0x202c22f8771136a)) (q (w 0x9dc3cf8819101a 0x55e1328860818b 0x19ac357828d0689 0x38c09780811966) (w 0x7cc283891502b6 0x38e13b800f08da 0x16fa0abc15710a9 0x41c03882e90aea)))))) (q (q (q (q (q (w 0xfcc00083750ee6 0x1dca038c00f02ae 0xfcc03889bd04ca 0xc0a038c00f02ae) (w 0x1c443787690196 0x3c0a380c501c6 0x7c01580a301e2 0x9dc050800104ee)) (q (w 0x1c6000801f0056 0x7c050c02b0f05 0x56461340a38002 0x32e5fd8832818b) (w 0x7cc06588bf107d 0x3164198277018a 0x49c17480d706f1 0x201c41880c5107e))) (q (q (w 0x1c43f780a30552 0x20fa051c01f0002 0x3c403883304ca 0x1c6051800100e2) (w 0x7c14f80010141 0x28e0af8c268143 0x28c09380891061 0x28415485f90fde)) (q (w 0x226038801f053e 0x1e5c0c589c31b51 0x3c0a787870bf2 0xc0c3aa40a18f2a) (w 0x1e0c050810b1a82 0xac3ca877d0efe 0x2240388001003e 0x28e2fc80708143)))) (q (q (q (w 0x42c051830b1005 0x7c3f781a70eba 0x1fac40080a100e2 0xbc25140a38002) (w 0x1d7c08584651016 0x5ac403873d1afe 0x206448a816502be 0x1d02017c277001e)) (q (w 0x204043812902ca 0x1d8c1bc86b301a2 0x345441f82991ac6 0x672062c00f0216) (w 0x69404a81a50bf2 0x21444c4095834e 0xfcc23685f90cb6 0x2544f4829910c2))) (q (q (w 0x28c11c802f018a 0x1c4000801f0142 0xbe13b8089001e 0xc8a02fc05f16a9) (w 0x74410a82cf1246 0x1bd2038cd7d0d1a 0x1c40d084df000a 0xdf406640058472)) (q (w 0x1d44f18313008e 0xf842558104808f 0x9a402380d1065e 0x11e03a801b0262) (w 0x2514369879905a9 0x2ed426f86670a1e 0x1a346af81a103a2 0x23c00282e3008e))))) (q (q (q (q (w 0x6c1f982390102 0x1e544ee8192800b 0x17c3c3818d000a 0x355c3c4845f0f06) (w 0xbc00d88a71b3a 0x1df413b879513fe 0x7c01587770efe 0x1b8c05840058002)) (q (w 0x1e5c0c582eb09ea 0x1e1c023c5f90f2a 0x1e544ff801b029e 0x2263c1877f04ee) (w 0x224085804719c1 0x1df43bf80050f06 0xac13b879513fe 0xbc00d8001003e))) (q (q (w 0xae1028832800b 0xbc09889150009 0x13ec46b81b6800b 0x1ac427402f98c2) (w 0x50403c819f004a 0x1400f8513027e 0x180c1d480bc804b 0x9400f80050a26)) (q (w 0x962fb80058002 0x201c27180970e81 0x21043f782a90f06 0x11cc3e680250002) (w 0x10a023c01f000a 0x10e000877d039a 0x13ec0798575064d 0x1bdc33f86c301d6)))) (q (q (q (w 0x1fac02181cd1152 0xaf2021c7f50002 0x203c3bf86f7003a 0x19cc6b3406b8f3e) (w 0x1ac17582cf08b6 0xbac03e82ce80d7 0x9c035880d0f12 0x17c6ab40278472)) (q (w 0x12b45158043004e 0x15540e88b6f1bb6 0x7c01280010732 0x7445938108804f) (w 0x50c1678295030e 0xbac11c814500fa 0x130c22d8c608087 0x11b40b081271b46))) (q (q (w 0x1e0c04180df0e82 0x1fbc40382eb0086 0x401388331082 0x11c013c00f004a) (w 0xe2021c0250ad2 0xe60218397037a 0x138c3a0847f012d 0x21043f788070f06)) (q (w 0x1400080478552 0xe40138025003e 0xc9a01cc043105e 0xf442ba869515de) (w 0x1dc427d845d08b2 0x732021c4b3008a 0x1a243618043040a 0xfcc24b86bd127e))))))) (q (q (q (q (q (q (w 0x1fd440187f30966 0x43ce87f70fd6 0x26c40d4045804a 0x218c67a8dbe80bf) (w 0x1ddc021406b8f2e 0x86400540438f0e 0x2c02187888017 0x211c5b88b75052a)) (q (w 0x24d430b86e30cfe 0x19e433b867312ee 0x17c03582eb059e 0x11411c80250002) (w 0x2cc405400b801e 0x29c44dc4043901a 0x15d410f85e70336 0x19fc3818b750ade))) (q (q (w 0xb3c33c8673126a 0x2c010804305d6 0x4840e8819f04aa 0x94002800118fe) (w 0x3c0228239003e 0x218a005c03904ee 0x422021c79700b2 0x1b340f580a708b6)) (q (w 0x77c14882950d62 0x1e1c3d288430286 0x8e413b800f10ae 0x116c18d405985d6) (w 0x3c02c84b3001a 0x39c42a406b85d6 0x17c021806b0f12 0x1ae2868239001e)))) (q (q (q (w 0x2bc117804b03c5 0x1ac6af89151afa 0x94000800b0a9a 0x3c1c78045003e) (w 0x250c167400b8072 0x1dfc1db82eb092e 0xfcc11c8dbf01ba 0x1b9c1db857680fb)) (q (w 0x1544286800d0722 0x8341f9807d03a2 0x4c448a82391aaa 0x41c780450016) (w 0x3c00f8039004a 0x13ec58986c28017 0x330c06d8aa507a2 0x7d467c407d811a))) (q (q (w 0x116403e877d0792 0x1e7407e877108ba 0x200c3fa84b30fee 0x3c3f983f3004a) (w 0x1f6002801f0f9a 0x1f4044c0bf0399 0x1f340078001008a 0x1a32022c005003e)) (q (w 0x229429883eb0096 0x12e1e683c9122a 0x1ba43bf861d15b1 0x35541f9800d0722) (w 0x8e4025804300d6 0x155428681d1008a 0x1f34007800b0a9e 0xe400f80050002))))) (q (q (q (q (w 0x5a2005c0250ad2 0x1e0c6dc82c301ba 0x20c44198841100e 0x3601287ef0002) (w 0x11cc5788489069d 0x1d042368126808b 0xfcc025c0df010a 0x20c411c8045001e)) (q (w 0x1fbc0068841100e 0xe400f80050002 0x1e0a022c00b004a 0x20cc4038145040a) (w 0x2e000800b008a 0x464334803b0d81 0xbd423681910efa 0x1a2439d832701e6))) (q (q (w 0x1b341488297052a 0x641ec81ab043e 0x200c3f9871b0966 0x1e743fb87eb0fea) (w 0x1e2200cc01f0002 0x7a022c00102a2 0x2152035c00510b2 0x1cc202cc86300b2)) (q (w 0x39c3d788830582 0x1ac007805f00b2 0x16f400f8001008a 0x6f400c8239000a) (w 0x11601280390016 0x3cc4dc823f016d 0x123405a846d01a2 0x7142dc85db08ae)))) (q (q (q (w 0x1a3410a822f050e 0x153c0e8852b0a62 0xf340de8001075a 0xd441fd88590792) (w 0x11442c800f072a 0xe401280050032 0x11600f800b037a 0x114453814b055d)) (q (w 0x2e0058001037a 0x1c419281a1179d 0x11654a8741052e 0x1146d1845b0e6d) (w 0x20cc4208db905d6 0x11611c84771062 0x20c41f9804b1081 0x8e4022800f100e))) (q (q (w 0x7c00087ef001a 0x4403400d804a 0x1144258832808b 0x4005800d0056) (w 0x8046af400b8072 0xae005805d0732 0x17c1f980850069 0x8e4259806b001e)) (q (w 0x1fac406881b1016 0xac01282770002 0x6404c8d5e806b 0xac005805d004a) (w 0x330c22e81e88033 0x374135808d0c8e 0x10c3cb83f30a1e 0xe611c888310c6)))))) (q (q (q (q (q (w 0x3c11c80e700b1 0x10c21081508087 0xd4007800b0072 0x94015806b0032) (w 0x10c3c440398002 0xac012803910e2 0xe60358019006a 0x19fc068895304e9)) (q (w 0x8540d08b750b7e 0x846af8d7d05d6 0x8e4035800f0072 0x17401580350032) (w 0x11c00cc00b004a 0x400f8005004a 0x1c34053869e8043 0x77c0f586b10d9a))) (q (q (w 0xa4404688350f42 0xd611c82eb0286 0x49c2ac8da316cd 0x1e0c236802702c2) (w 0x3c06f8741006a 0x201c41988410042 0x401280190fde 0x112006c019001a)) (q (w 0x20c3c140198056 0x400c8833028a 0x15a00cc02b001a 0x34bc10586bd0342) (w 0x12cc1f981c10efe 0x203440d880b122a 0x4c401280010fd6 0x17400c800d0036)))) (q (q (q (w 0x404440218016 0x1740e08d5e804f 0x1fc105402b840a 0x7043c4808d03aa) (w 0x2454013805d0036 0x8e4015887105d6 0x940008021004e 0x6400681310016)) (q (w 0xd3a005c0050bfa 0x43c18c8639014a 0x14006c513035a 0x2aa00cc01f0016) (w 0x12b4354855908b6 0xd840cf807700ba 0x20cc42082eb081a 0x1fbc403810f0a26))) (q (q (w 0x2c00285f70032 0x22da010c001003e 0x1c4188841057e 0x17dc00088070042) (w 0x643f7830f000a 0x1e00f800b195e 0x16a2010c0190fdd 0x13ac22d898708da)) (q (w 0x10344808a53095a 0x210417588331332 0xe6c1d886a8804b 0x9431c81fb00ba) (w 0x8440387110632 0x144c2fb8001021e 0x1c005801f000a 0x1e00285fd0032))))) (q (q (q (q (w 0x4002800d100d 0x20ca00cc00b003e 0x346578019028a 0x1c00f80050016) (w 0x644cc812a8033 0x1c098800b003e 0x22002c0050bfa 0x244ee40078bfa)) (q (w 0xbac3d8400b8002 0x1444340198f2e 0x140008814803f 0x9659681748043) (w 0x2bec007818f1121 0x7c002883b0a32 0x20ea015c0210bf2 0xaa012c519004a))) (q (q (w 0x4c3c8402b8bee 0xac09889150002 0x40034013800a 0x42405380508057) (w 0x77c0f586b10d9a 0xa443d4887710d6 0x8e41758143052a 0x9400787bb0bfa)) (q (w 0x7c13b87910012 0x20543fe80131126 0x2aa012c001000a 0x130c22d802f0ada) (w 0x21ac3a6846d0ede 0x69414b82eb10ee 0x20540098893004a 0x17f400287fd0002)))) (q (q (q (w 0x205401281a50466 0x1400088930ffa 0x1c3be40258026 0x180a013c001004e) (w 0x1c3c8402f8002 0x10c2003c001002a 0x4ac09680d10af6 0x20541758239000e)) (q (w 0x9409888930ffa 0x4e00280010026 0x960408a150861 0x21aa01ac0050ff9) (w 0x20ec44882990702 0x5400f80050042 0x10e2fb8039800a 0x134424184010871))) (q (q (w 0x224a022c6df0b56 0x20ea023c0050086 0xec00b404b90b2 0x36402289350e56) (w 0x2dc41eb80d30d0e 0x1ea441d82eb0002 0x3c04688770086 0x8400f80470096)) (q (w 0x1400980350072 0x164c118801c802f 0x1142d58401024e 0xcac55d401d8dbe) (w 0x19fc01d878b1152 0x15043958b750156 0x5c14a82b3003a 0x20ec000845d08b2))))))))) (q (q (q (q (q (q (q (w 0x12c00788770f52 0xe4010801f008e 0xee0028013006a 0x116175808b16e1) (w 0x1cac10b80310ba9 0x7643b801d0a82 0x117401d8291002d 0x1ea441d8001003a)) (q (w 0x11c025800f011a 0xd401c8021003e 0x359a00bc0050026 0x9ec55c88a908b6) (w 0xbac00282770002 0x1d3414b8044803b 0x23400e80171262 0x11c025800f0086))) (q (q (w 0xd401c8021003e 0x15b46304017800a 0xbac261845b0156 0x56c2a08958803b) (w 0x10c448a80870342 0x743b7846d0e9a 0x12c0078017195e 0xe401a80130002)) (q (w 0x14023801f0042 0x1400a800510d6 0x309200bc5f90027 0x1732012c005004a) (w 0x34ac3a6803d0006 0x22f40128003801e 0x19fc341895312ce 0x224c4488da9067a)))) (q (q (q (w 0x7c11987911076 0x4c01a80010012 0x17f400280170042 0x1400380138026) (w 0x146a38012800b 0x1e24287c0800b 0x47c01f849110d1 0x143f04013800a)) (q (w 0x7e002803e802f 0x1e241c0828f0489 0x143bd87950efe 0x8600980010012) (w 0x7c012c09f0065 0x67a009c0130042 0x357c144805d0486 0x8c10a828f0102))) (q (q (w 0x12cc0ec8b7516e2 0x1fec409888d10b6 0x139402980010f1e 0x5c00985f70a2e) (w 0x5ec0c1402190d2 0xce45f382b9055a 0x8400b809f025a 0x4a010c0130002)) (q (w 0x8444340238bee 0xc604f8a2a8043 0x1fec0cb818510d1 0x17dc13986070732) (w 0x221c00b80130042 0x1d6c00e87e88043 0x2dbc63e813b070a 0x763f187db0732))))) (q (q (q (q (w 0x12cc22d81d916e9 0x1f6401187e905d6 0x1f3c3ed877b003a 0x7600280010fa2) (w 0x1a3432482ad0489 0x8e6da8053018e 0x7c0098021003a 0x7600980210046)) (q (w 0x8400e800d0fc5 0x10c2019c0050026 0x840198db5001a 0x5ea006c013003a) (w 0x344c4538d9d0506 0x3402481310002 0x912009c887000a 0x229c6ce817b0556))) (q (q (w 0x1240d181311a26 0x340098001000a 0x4e08f85fd001b 0xd5a00ec5fd0139) (w 0x1c1c35e402187b6 0x181c1c78d7b157e 0x26940348021001e 0xc4000881310b6)) (q (w 0x34400688ef0b4e 0x4c00b809f025e 0xb240df81168043 0x17f45f389b700d2) (w 0x27c0978c250042 0x3400080170026 0x124689801c8027 0x1400080130262)))) (q (q (q (w 0xac0064013801a 0x324200bc005133a 0x14343c3801907e6 0x19c005877d02fe) (w 0x4004807b0226 0xa7c00785f9005a 0x8c0098017001a 0x4c0128013002e)) (q (w 0x5c6da8431002e 0x32a437440178026 0x14341228583051e 0x44c00583f31b56) (w 0x42c3c3879702fe 0x9c2fe800900f6 0x3400085f91a26 0x124016801b0262))) (q (q (w 0x10c40098005002e 0x4c00b80491b6a 0x27c5bf400b800a 0x4e20584f0801b) (w 0x2c00080090f05 0x5e01785f70013 0x6600580050fa9 0x6e00580231071)) (q (w 0x1f4200bc0170032 0x600280010206 0x400580111071 0x7c00b40018032) (w 0x4400d80008023 0x4600588388003 0x600580011065 0x2400f80250021)))))) (q (q (q (q (q (w 0x600085fd0013 0x2600485fd002d 0x24002800d0091 0x160b380018002) (w 0x457f81390299 0x2e12380008013 0x2006c2f90001 0xbfc00040118602)) (q (w 0x660378000802f 0x200dc2530001 0xb64000401d81ea 0x860778000803f) (w 0x2012c0e90001 0xb7c000402785b6 0xb616e80008057 0x2017c2e10001))) (q (q (w 0xb5c00040318222 0xd653580008067 0x201cc5610001 0x30c000403b8fae) (w 0xfe3ff8000807b 0x2021c98b0001 0x273c00040458266 0x12660a8000808f)) (q (w 0x2025cc570001 0x140c000405396ee 0x16665b800080af 0x202ec0f70001) (w 0xefc000405f8202 0x1ae11a800080cf 0x2037cc9f0001 0x23640004071822a)))) (q (q (q (w 0x1ee08d800080ef 0x203ec6850001 0x474000407f8246 0x21649b80008107) (w 0x2043cadf0001 0xfa400040898666 0x23607680008117 0x2047cd8b0001)) (q (w 0x6a4000409581fe 0x2661828000812f 0x204dcc070001 0x2644000409d9836) (w 0x2864958000813f 0x2051c1530001 0x15f400040a582aa 0x2ae46a8000814f))) (q (q (w 0x2058c1790001 0x30b400040b38fca 0x2f60728000816b 0x201bc0370001) (w 0x58c00040bf970a 0x2ee05d80008187 0x2062c24d0001 0x5bc00040ad815a)) (q (w 0x64968000818f 0x114057c0af033d 0x3e400440458156 0x1f4455d877e8197) (w 0x3363448641064e 0x34e2fd80b11aad 0x9a002c005110d 0x4405740d78036))))) (q (q (q (q (w 0x23e14c808e81b3 0x36e2638401094d 0x1f417185090099 0x30414240dd805a) (w 0x44030819f00aa 0x80c0528019004e 0x2240628071004e 0x6400280970a2e)) (q (w 0x1cc3464005910e 0x3402ac19f00f2 0x2052038c02d0062 0x1f8c4488073831e) (w 0x146457d800f00e2 0x21c09340718106 0x1c2043c86b0196 0x1c60418005002a))) (q (q (w 0x15ac08640898c02 0x224c14c85990122 0x17e43f188151122 0x246041802d05c6) (w 0xb8c060c0d507ad 0x6000802d0ede 0x22603880890121 0xa605f81370051)) (q (w 0x2460cf80790281 0x1464018800500ce 0x20c30088150052 0x2bec00780710112) (w 0xa60418519000a 0x27c19880e10d19 0x1c6053802d0106 0x217440a82990001)))) (q (q (q (w 0x51c3f188910f76 0x164c035840b001e 0x1c430185ed0be6 0x180a000c02d0106) (w 0x20c00080d3010e 0x36c20682088003 0x102c237820880d7 0x115c067407197b2)) (q (w 0xc221807502e2 0x5cc4a98359038e 0x1ac437e8b1b0d1a 0xa6406e83b30cfe) (w 0x197c44887bb102a 0x134056806700f2 0x3c30080a70106 0xe01685f900e2))) (q (q (w 0x217440a82990181 0x1f8c32f88910f76 0xb8c0418003024e 0x17e4038800f0c02) (w 0x4f40b64003805a 0x4c40be865f102a 0x17e4300806b0006 0x14014802d0002)) (q (w 0x20c41d80310106 0x2c0484001805e 0x6428c8031000a 0x6000801b0002) (w 0x2ac001c095033d 0x2722014c00502ee 0x4022402f897a 0x1360bb80568003))))))) (q (q (q (q (q (q (w 0x64346852f1635 0x3c03987e280af 0x146457d806b8bf2 0x1c600285fb0032) (w 0x224c42e899301f5 0x1f8c039cabb0c76 0x20e09380758f22 0x2244012801d00e2)) (q (w 0x14640028afb001e 0x1c600080d10032 0x1ae44885fb00d5 0x1c600c80711075) (w 0x2054043c019147d 0x49c0048791026e 0x40388019004a 0xbdc4aa863a80e3))) (q (q (w 0x2054449885d1576 0x1e5a044c0190fc6 0x1dfc6a68787005e 0x165c3a781dd0112) (w 0x1a401f8127001e 0x34403b801d15ee 0x64000801f0066 0x31a017c00500e2)) (q (w 0x21a017c02f00e2 0x1dc0be81270012 0x1804004886a810f 0x2260be8009824e) (w 0xbc0008033010d 0x27406c402f80e2 0x180a038c02f00fe 0x239c1174087809a)))) (q (q (q (w 0x1e4348808b0152 0x109c043804d1afa 0xbc002807f00e2 0x21e00e800080e3) (w 0x20fc4038a5b011d 0x8c402181a10faa 0xf42fd8099004e 0xbc038808d010e)) (q (w 0x2540068c98811f 0x1840348454801b 0x1c401e8d7d0d22 0x2460438001005e) (w 0x85406686bd162d 0x34048800f0116 0x21c01e80d105c6 0x4038808d004a))) (q (q (w 0xf60178053011e 0xf428c8afb00d5 0x3c0128083000a 0x4068800515f6) (w 0x20ec043803d0a32 0xbc6af403d807a 0xf8c34883ca80d7 0x1346ab81351afa)) (q (w 0x94162807f014a 0x94004404d800a 0x401e802f009a 0x4d405c8d5e8013) (w 0x240128d571656 0x2601e802f0002 0x15fc30080251765 0x29402f800d0676))))) (q (q (q (q (w 0x142fd8177012a 0x94027400d8262 0xf40178001001a 0x26004883b0012) (w 0x140bb80a10005 0x14c447386028007 0xd401385910022 0x1bc6be80af0496)) (q (w 0x1a42f68592801b 0x24017801b01ae 0x7f453e40118002 0x180c035828701ae) (w 0x4012800d0022 0x14004802f0006 0x1462000c009018e 0x40898db50086))) (q (q (w 0x60008097000a 0x2054028894d10d5 0xf3c1a7840318b2 0x14cc02b83cb11f2) (w 0x19c2fe85ff00b2 0x67c005802d05c6 0x40d680310242 0xe00c8519000a)) (q (w 0x176c1a7837d17a1 0xdec29783c30726 0x9c402380050d1a 0x4840cf800b005a) (w 0x1400081ad0062 0x1e444d689648013 0x259c04086c309f2 0x115c207898500da)))) (q (q (q (w 0x15c2ed400d801e 0xd8c00489b9001a 0x17f402c800306b2 0x9c41378067008e) (w 0x4840cf800b005a 0x1400080190a32 0x6441d40038062 0x64001883a8013)) (q (w 0x3606a80728007 0x1a1c4ba89350d3d 0x205443583270d02 0x1b7c2018c591126) (w 0x2c01682e300b2 0x6428c8121033e 0x4601880050002 0x443f1800d10b9))) (q (q (w 0x19c1438791024e 0x216400785ff0bfa 0x4840cf800b00b2 0x400182150062) (w 0x2400280190a32 0x17f40338d568007 0x6428c8121033e 0x42ff8031000a)) (q (w 0x2e00e80038006 0x22006c075001d 0x94093800d15ee 0x34400c85f70016) (w 0x2600080050006 0x17f400480251aad 0xe00080030bfe 0x2a418e4009808a)))))) (q (q (q (q (q (w 0x17dc2ff802500a6 0x2e00480030002 0x360c2968851016d 0x85406686bd0086) (w 0x17f44dc85ff0186 0x2bdc007808b0bee 0x28c03f804905c6 0x34400180050002)) (q (w 0x24005801d004a 0x2bdc041800e8017 0x17dc012801d0016 0x2406880050002) (w 0x24fc4ba80408017 0x116c193867f0d02 0x20c4420883305ee 0x49c4dc80d1100e))) (q (q (w 0x20ec2fb85ff0bfa 0x24005801d004a 0x355a001c0030002 0x2401285fd0bfe) (w 0x1a32001c0010006 0x165c31f40098126 0x12543468593042a 0x2e357844507da)) (q (w 0x2c3438c3f064d 0x21ac55c84808017 0x20540058abb0c76 0x1f8c449885d0f76) (w 0xb8c2ff85fd0f22 0xd7c1b18007001e 0x5241ac80790bee 0x1400180bb0002)))) (q (q (q (w 0x2cc00d831d018e 0x67c00185ff0bee 0x2e02280010062 0x1b0c3e1893114d9) (w 0x3242f081251152 0x247c2e887911372 0x16c01f801d0302 0x1dc007806100d2)) (q (w 0x17f42fb83630012 0x1e401980d10bfe 0xd6400180bb003e 0x31c00280010292) (w 0x2c0018031033e 0x2e054805c8013 0x17f400a8009015e 0x1400180bb0002))) (q (q (w 0x1e244d680cc8013 0x2dc24b870f0d7a 0x1a342ed821508ae 0x84c298852b071e) (w 0x2ec2d685ff1636 0x1ec171804707da 0x26e4009800f080a 0x2b42fe84f1081a)) (q (w 0xc004803b032a 0x3600280010bee 0x1e442f0820710b9 0x3e4dc818113be) (w 0x194007800d018d 0x17f42fb8013081a 0x13c41f680bb0bfe 0x49c03d826f008e))))) (q (q (q (q (w 0x2401d8195015a 0x21400280030002 0x3600180010012 0x2246ce801703a5) (w 0x2412585ad001a 0xc2fe85ff0176 0x40118001000a 0xc402a4001800a)) (q (w 0x27a001c029000a 0x140018199017a 0x69c30140038002 0xc405e80030162) (w 0x16c2004c001000a 0x2cc004807d0bda 0x1401880bd0036 0xaa001c0030002))) (q (q (w 0xc05a80370152 0xc01c80050002 0x9c44fe85928007 0x66405e824b00f6) (w 0x40028003032a 0xda001c0010042 0x1400080b50016 0x21746cf886a8013)) (q (w 0xb8c2cb8893102a 0x164c0c18215000e 0x26c34680630096 0x4ac09789fd06be) (w 0x1403c800102ba 0xc7423682af018e 0x67c0a4815d0166 0xc2ff85fd0bee)))) (q (w 0x400280090176 0x27f427840058062 0x40048003000a 0x401080090072) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h56 h59 h61 h67 h69 h73 h95 h120 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u71 := (R u7 Z300 7)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2815 55) 56) 63)
  have good : Claims4 f s2457481 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4063,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1115 82),Z2096,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,Z1369,Z2262,Z3615⟩,⟨Z694,Z1533,(R u128 Z2475 128),Z3868⟩,⟨Z827,(R u98 Z1829 98),Z2922,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4083,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1210,(R u34 Z2135 34),Z3385⟩,⟨(R u73 Z551 73),Z1407,Z2311,Z3666⟩,⟨Z723,Z1617,(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨Z917,Z1905,Z2978,(R Z3993 u39 39)⟩⟩,⟨⟨⟨Z372,(R Z4113 u39 39),Z372,Z372⟩,Z1262,(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨Z607,Z1439,Z2343,Z3756⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),Z2681,(R Z3928 u39 39)⟩,⟨(R u82 Z999 82),Z1955,Z3086,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4131,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u18 Z1306 18),Z2230,Z3560⟩,⟨(R Z643 u9 9),(R (R Z1499 u95 95) u125 125),Z2371,Z3835⟩,⟨Z808,Z1780,(R Z2778 u53 53),Z3947⟩,⟨(R (R Z1074 u69 69) u81 81),Z2044,(R (R Z3198 u61 61) u64 64),(R Z4044 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1156,(R u73 Z2103 73),Z3319⟩,⟨⟨Z529,(R Z4155 u51 51),Z529,Z529⟩,(R (R Z1390 u95 95) u123 123),Z2269,Z3619⟩,⟨Z705,Z1538,(R u128 Z2481 128),Z3876⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z3972⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4097,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1216,(R u98 Z2151 98),Z3432⟩,⟨Z572,Z1421,(R (R Z2326 u111 111) u125 125),Z3716⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),(R Z3912 u51 51)⟩,⟨Z952,(R u34 Z1918 34),Z2992,(R Z4007 u53 53)⟩⟩,⟨⟨⟨Z398,Z4117,Z398,Z398⟩,Z1268,Z2205,Z3493⟩,⟨Z614,Z1446,Z2357,Z3762⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2733,Z3933⟩,⟨(R u82 Z1009 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3093 u59 59) u64 64),(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R Z4135 u51 51),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u82 Z1325 82),Z2240,Z3575⟩,⟨(R u73 Z650 73),Z1503,Z2380,Z3841⟩,⟨Z812,(R (R Z1796 u67 67) u97 97),(R Z2805 u120 120),Z3952⟩,⟨(R u18 Z1082 18),(R Z2058 u120 120),(R u128 Z3214 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2117,Z3326⟩,⟨⟨(R Z534 u9 9),(R Z4160 u53 53),(R Z534 u9 9),(R Z534 u9 9)⟩,Z1395,Z2275,Z3637⟩,⟨Z714,Z1545,(R Z2513 u53 53),Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1875 u39 39) u53 53),(R (R Z2960 u123 123) u125 125),(R Z3976 u53 53)⟩⟩,⟨⟨⟨Z288,(R Z4104 u39 39),Z288,Z288⟩,Z1235,(R u98 Z2158 98),Z3451⟩,⟨Z593,Z1426,Z2331,Z3724⟩,⟨Z777,(R u128 Z1647 128),Z2636,Z3917⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1937 98),Z2998,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4122,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u73 Z1277 73),(R (R Z2219 u111 111) u123 123),Z3500⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2362,Z3771⟩,⟨Z794,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3938⟩,⟨Z1023,(R u56 Z2025 56),(R u128 Z3109 128),Z4035⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z4140,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u82 Z1332 82),Z2252,Z3585⟩,⟨(R u73 Z657 73),Z1510,Z2448,Z3854⟩,⟨Z816,(R u34 Z1810 34),(R u56 (R u55 Z2865 55) 56),Z3958⟩,⟨(R u18 Z1089 18),Z2067,(R u128 Z3218 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4077,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u56 Z1197 56),(R u34 Z2128 34),Z3335⟩,⟨⟨Z544,Z4167,Z544,Z544⟩,Z1401,(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨Z719,Z1550,(R (R Z2539 u81 81) u97 97),Z3901⟩,⟨(R u82 Z910 82),Z1892,Z2966,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4108 u39 39) u51 51),(R u7 Z302 7),(R u7 Z302 7)⟩,Z1248,Z2166,Z3460⟩,⟨Z600,Z1430,Z2337,Z3737⟩,⟨Z781,(R u128 Z1652 128),(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),Z3016,(R (R Z4022 u23 23) u39 39)⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4126,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u18 Z1297 18),Z2224,Z3524⟩,⟨Z632,Z1490,Z2367,Z3823⟩,⟨Z804,Z1746,Z2753,(R Z3943 u23 23)⟩,⟨Z1058,(R u56 Z2031 56),Z3117,Z4040⟩⟩,⟨⟨⟨(R u73 Z489 73),(R Z4144 u53 53),(R u73 Z489 73),(R u73 Z489 73)⟩,(R (R Z1363 u31 31) u59 59),Z2256,Z3595⟩,⟨Z671,Z1527,(R (R Z2458 u47 47) u64 64),Z3861⟩,⟨Z820,(R u34 Z1815 34),(R u56 Z2875 56),(R Z3963 u23 23)⟩,⟨(R u82 Z1108 82),(R Z2089 u9 9),(R u128 (R u127 Z3293 127) 128),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4064,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u82 Z1120 82),(R u73 Z2097 73),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,Z1375,Z2265,Z3616⟩,⟨Z695,Z1534,(R u128 Z2477 128),Z3873⟩,⟨Z829,(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),(R Z3969 u39 39)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4085,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1211,(R u34 Z2137 34),Z3412⟩,⟨(R u73 Z554 73),Z1412,Z2320,Z3670⟩,⟨Z724,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3908⟩,⟨(R (R Z940 u23 23) u51 51),(R u34 Z1906 34),Z2989,Z3995⟩⟩,⟨⟨⟨Z391,Z4114,Z391,Z391⟩,(R u73 Z1264 73),(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨Z611,Z1440,Z2345,Z3758⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),Z2682,Z3929⟩,⟨(R u82 Z1000 82),Z1985,Z3087,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4132,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u82 Z1316 82),Z2231,Z3561⟩,⟨(R u73 Z645 73),Z1500,Z2374,Z3837⟩,⟨Z809,Z1789,Z2787,(R Z3949 u39 39)⟩,⟨Z1076,Z2046,(R (R Z3199 u61 61) u64 64),(R Z4045 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4069,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1176 u71 71) u95 95),(R u73 Z2106 73),Z3321⟩,⟨⟨Z530,(R Z4156 u51 51),Z530,Z530⟩,(R (R Z1392 u95 95) u123 123),Z2270,Z3620⟩,⟨Z706,Z1540,(R Z2483 u111 111),Z3878⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z2946,Z3973⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4099,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1222,(R u98 Z2152 98),Z3437⟩,⟨Z581,Z1423,(R (R Z2328 u111 111) u125 125),Z3718⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z1632 u64 64),Z2623,(R Z3913 u53 53)⟩,⟨Z961,(R u34 Z1922 34),Z2994,Z4011⟩⟩,⟨⟨⟨Z399,(R Z4118 u51 51),Z399,Z399⟩,(R u73 Z1271 73),Z2211,Z3495⟩,⟨Z615,Z1447,Z2358,Z3763⟩,⟨Z791,(R u98 Z1735 98),Z2736,(R Z3934 u51 51)⟩,⟨(R u82 Z1010 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3094 u59 59) u64 64),(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),(R Z4136 u53 53),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u82 Z1328 82),Z2242,Z3578⟩,⟨(R u73 Z651 73),Z1504,Z2381,Z3847⟩,⟨Z813,Z1799,(R u56 (R u55 Z2860 55) 56),Z3954⟩,⟨(R u18 Z1083 18),(R Z2063 u120 120),(R u128 Z3215 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4073 u51 51),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3327⟩,⟨⟨(R u73 Z539 73),(R Z4161 u53 53),(R u73 Z539 73),(R u73 Z539 73)⟩,Z1398,Z2276,Z3639⟩,⟨Z715,Z1546,Z2525,Z3896⟩,⟨(R u82 Z906 82),Z1880,(R (R Z2961 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨Z293,(R Z4105 u39 39),Z293,Z293⟩,Z1236,(R u98 Z2160 98),Z3452⟩,⟨Z594,Z1427,Z2332,Z3732⟩,⟨Z778,(R u128 Z1648 128),(R (R Z2641 u119 119) u123 123),Z3918⟩,⟨Z970,(R u98 Z1938 98),Z3001,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4123,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u73 Z1280 73),(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),Z2363,Z3773⟩,⟨Z795,(R u98 Z1740 98),(R Z2749 u119 119),Z3939⟩,⟨(R (R Z1046 u23 23) u53 53),Z2026,(R u128 Z3110 128),Z4036⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z4141 u51 51),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u82 Z1334 82),Z2253,Z3589⟩,⟨Z660,Z1513,Z2453,Z3858⟩,⟨Z817,(R u34 Z1811 34),(R u56 (R u55 Z2866 55) 56),Z3959⟩,⟨(R u18 Z1094 18),Z2076,(R u128 Z3219 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4078,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u56 Z1198 56),(R u34 Z2131 34),Z3337⟩,⟨Z545,Z1403,(R (R Z2300 u47 47) u61 61),Z3651⟩,⟨Z720,Z1551,(R u34 (R u18 Z2551 18) 34),Z3902⟩,⟨(R u82 Z912 82),(R (R Z1900 u69 69) u97 97),Z2968,Z3983⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4109 u39 39) u53 53),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1256 u9 9),Z2170,Z3462⟩,⟨Z601,Z1432,Z2338,Z3739⟩,⟨Z782,(R Z1653 u95 95),Z2647,Z3924⟩,⟨(R u18 Z986 18),(R u98 Z1948 98),Z3017,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),(R Z4127 u51 51),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u18 Z1299 18),Z2226,Z3525⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),Z2368,Z3826⟩,⟨Z805,(R (R Z1769 u39 39) u51 51),(R u56 Z2767 56),Z3944⟩,⟨Z1064,Z2039,(R Z3121 u123 123),Z4041⟩⟩,⟨⟨⟨(R u73 Z491 73),Z4147,(R u73 Z491 73),(R u73 Z491 73)⟩,(R (R Z1364 u31 31) u59 59),Z2257,Z3596⟩,⟨Z675,Z1528,(R (R Z2459 u47 47) u64 64),Z3863⟩,⟨Z821,(R u98 Z1826 98),(R (R u56 Z2885 56) u64 64),Z3964⟩,⟨(R u82 Z1109 82),Z2091,(R u128 (R u127 Z3294 127) 128),(R Z4059 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4065,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1121 82),(R u73 Z2100 73),Z3317⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,(R Z1388 u95 95),Z2267,Z3617⟩,⟨Z702,Z1535,(R u128 Z2478 128),Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4091 u51 51),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1213,(R u98 Z2145 98),Z3417⟩,⟨Z557,Z1413,(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3909⟩,⟨Z948,(R u34 Z1910 34),Z2990,Z3997⟩⟩,⟨⟨⟨Z392,Z4115,Z392,Z392⟩,Z1265,(R (R Z2196 u47 47) u59 59),Z3489⟩,⟨Z612,Z1442,Z2355,Z3759⟩,⟨Z787,(R u34 Z1719 34),(R Z2699 u120 120),Z3930⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z3091,(R (R Z4028 u23 23) u51 51)⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4133,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R u82 Z1319 82),Z2233,Z3572⟩,⟨Z647,Z1501,Z2375,Z3839⟩,⟨Z810,(R (R Z1794 u67 67) u97 97),Z2788,Z3950⟩,⟨(R u18 Z1077 18),Z2052,(R (R Z3200 u61 61) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4070,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1177 u95 95) u119 119),(R u73 Z2109 73),Z3323⟩,⟨⟨Z531,(R Z4157 u51 51),Z531,Z531⟩,(R (R Z1393 u95 95) u123 123),Z2271,Z3632⟩,⟨Z707,Z1541,Z2488,Z3879⟩,⟨(R u18 Z890 18),(R u98 Z1841 98),Z2947,Z3974⟩⟩,⟨⟨⟨Z262,Z4101,Z262,Z262⟩,Z1225,(R u98 Z2154 98),Z3439⟩,⟨Z588,Z1424,Z2329,Z3719⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u128 Z1645 128),Z2624,Z3915⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1932 98),Z2995,Z4013⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4119 u53 53),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u73 Z1273 73),(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨Z616,Z1453,Z2359,Z3764⟩,⟨Z792,(R u98 Z1736 98),Z2745,(R Z3935 u53 53)⟩,⟨(R u82 Z1011 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3096 u59 59) u64 64),(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4138,(R u73 Z455 73),(R u73 Z455 73)⟩,(R u82 Z1329 82),Z2245,Z3579⟩,⟨Z654,Z1507,Z2435,Z3848⟩,⟨Z814,(R u34 Z1800 34),(R u56 (R u55 Z2862 55) 56),(R Z3955 u51 51)⟩,⟨(R u18 Z1087 18),Z2064,(R u128 Z3216 128),Z4051⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4074 u53 53),Z184,Z184⟩,Z1182,(R u34 Z2122 34),Z3328⟩,⟨⟨(R u73 Z541 73),Z4165,(R u73 Z541 73),(R u73 Z541 73)⟩,Z1399,Z2283,Z3641⟩,⟨Z717,Z1548,(R (R Z2537 u81 81) u97 97),Z3897⟩,⟨(R u82 Z907 82),Z1881,(R (R Z2964 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4106 u39 39),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1239,(R u98 Z2161 98),Z3456⟩,⟨Z598,Z1428,Z2333,Z3733⟩,⟨Z779,Z1649,(R (R Z2642 u119 119) u123 123),Z3919⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3010,(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4124,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),Z2364,Z3774⟩,⟨Z796,(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3940⟩,⟨Z1051,(R u56 Z2028 56),(R u128 Z3115 128),(R Z4038 u39 39)⟩⟩,⟨⟨⟨(R u73 Z486 73),(R Z4142 u51 51),(R u73 Z486 73),(R u73 Z486 73)⟩,Z1337,Z2254,Z3591⟩,⟨(R u73 Z663 73),Z1515,(R (R Z2456 u47 47) u64 64),Z3859⟩,⟨Z818,(R u34 Z1812 34),(R u56 (R u55 Z2869 55) 56),Z3960⟩,⟨(R u82 Z1103 82),(R Z2086 u9 9),(R Z3228 u125 125),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4079 u39 39),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u56 Z1200 56),(R u34 Z2132 34),Z3339⟩,⟨Z548,Z1404,(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨Z721,Z1552,(R u34 (R u18 Z2557 18) 34),Z3903⟩,⟨(R u82 Z914 82),(R (R Z1901 u69 69) u97 97),Z2971,Z3985⟩⟩,⟨⟨⟨(R (R (R u7 Z323 7) u23 23) u39 39),(R Z4111 u39 39),(R (R (R u7 Z323 7) u23 23) u39 39),(R (R (R u7 Z323 7) u23 23) u39 39)⟩,(R Z1259 u9 9),Z2174,Z3463⟩,⟨Z605,Z1436,Z2339,Z3741⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),(R u56 Z2664 56),Z3925⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z3071,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),(R Z4128 u53 53),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u18 Z1302 18),Z2228,Z3553⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),Z2369,Z3829⟩,⟨Z806,Z1777,(R u56 Z2768 56),Z3945⟩,⟨(R (R Z1070 u69 69) u81 81),Z2041,Z3177,Z4042⟩⟩,⟨⟨⟨Z497,Z4148,Z497,Z497⟩,(R (R Z1366 u31 31) u59 59),Z2258,Z3613⟩,⟨Z678,Z1529,(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨Z822,(R u98 Z1827 98),Z2912,Z3965⟩,⟨(R u82 Z1113 82),Z2093,(R u128 (R u127 Z3296 127) 128),(R Z4060 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z4067 u39 39),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1126,Z2102,Z3318⟩,⟨⟨Z522,(R (R Z4153 u51 51) u53 53),Z522,Z522⟩,(R (R Z1389 u95 95) u123 123),Z2268,Z3618⟩,⟨Z703,Z1536,(R u128 Z2480 128),Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4093 u53 53),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1214,(R u98 Z2148 98),Z3430⟩,⟨Z565,Z1420,(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨(R (R Z771 u71 71) u95 95),(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨Z950,(R u34 Z1916 34),Z2991,(R Z4005 u51 51)⟩⟩,⟨⟨⟨Z395,Z4116,Z395,Z395⟩,(R u73 Z1267 73),Z2198,Z3491⟩,⟨Z613,Z1444,Z2356,Z3760⟩,⟨Z789,(R u34 Z1720 34),Z2732,Z3931⟩,⟨(R u82 Z1008 82),(R (R Z2006 u71 71) u111 111),(R (R Z3092 u59 59) u64 64),(R (R Z4029 u23 23) u53 53)⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4134,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u82 Z1323 82),Z2235,Z3574⟩,⟨Z648,Z1502,Z2376,Z3840⟩,⟨Z811,(R (R Z1795 u67 67) u97 97),Z2789,Z3951⟩,⟨(R u18 Z1081 18),Z2055,(R (R Z3201 u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2111 u97 97),Z3325⟩,⟨⟨Z532,(R Z4159 u53 53),Z532,Z532⟩,Z1394,Z2274,Z3635⟩,⟨Z713,Z1542,(R (R Z2511 u51 51) u53 53),Z3881⟩,⟨(R u18 Z894 18),Z1852,(R (R Z2959 u123 123) u125 125),(R Z3975 u51 51)⟩⟩,⟨⟨⟨Z287,(R Z4103 u39 39),Z287,Z287⟩,(R Z1234 u120 120),(R u98 Z2157 98),Z3445⟩,⟨Z590,Z1425,Z2330,Z3722⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1646,Z2630,Z3916⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1936 98),Z2997,Z4015⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4121,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1274,(R Z2218 u111 111),Z3498⟩,⟨Z617,(R (R Z1469 u31 31) u61 61),Z2361,Z3765⟩,⟨Z793,(R u98 Z1737 98),(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨(R u82 Z1012 82),Z2011,(R u128 Z3108 128),Z4034⟩⟩,⟨⟨⟨Z459,Z4139,Z459,Z459⟩,(R u82 Z1331 82),Z2250,Z3582⟩,⟨(R u73 Z656 73),Z1509,Z2446,Z3849⟩,⟨Z815,(R u34 Z1801 34),(R u56 (R u55 Z2863 55) 56),(R Z3956 u53 53)⟩,⟨(R u18 Z1088 18),Z2065,(R u128 Z3217 128),(R Z4053 u39 39)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4076,Z185,Z185⟩,Z1196,(R u34 Z2125 34),Z3333⟩,⟨⟨(R u73 Z542 73),Z4166,(R u73 Z542 73),(R u73 Z542 73)⟩,Z1400,(R (R Z2297 u47 47) u61 61),Z3642⟩,⟨Z718,Z1549,(R (R Z2538 u81 81) u97 97),(R Z3900 u23 23)⟩,⟨(R u82 Z909 82),Z1886,Z2965,Z3980⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4107 u39 39),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1242,(R u98 Z2163 98),Z3458⟩,⟨Z599,Z1429,Z2335,Z3735⟩,⟨Z780,(R u128 Z1650 128),(R (R Z2645 u119 119) u123 123),(R Z3922 u23 23)⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3012,(R Z4020 u23 23)⟩⟩,⟨⟨⟨Z405,Z4125,Z405,Z405⟩,(R u18 Z1290 18),Z2223,Z3521⟩,⟨Z628,Z1481,Z2365,Z3816⟩,⟨Z797,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨Z1053,Z2029,(R u128 Z3116 128),Z4039⟩⟩,⟨⟨⟨(R u73 Z488 73),(R Z4143 u53 53),(R u73 Z488 73),(R u73 Z488 73)⟩,Z1341,Z2255,Z3593⟩,⟨(R Z668 u69 69),Z1516,(R Z2457 u47 47),Z3860⟩,⟨Z819,(R u34 Z1813 34),(R u56 Z2872 56),Z3961⟩,⟨(R u82 Z1107 82),(R Z2088 u9 9),(R u128 (R u127 Z3291 127) 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z4081,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u56 Z1202 56),(R u34 Z2134 34),Z3341⟩,⟨(R u73 Z550 73),Z1406,Z2307,Z3665⟩,⟨Z722,Z1606,(R u34 (R u18 Z2560 18) 34),(R Z3906 u39 39)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1903 u69 69) u97 97),Z2972,Z3987⟩⟩,⟨⟨⟨Z353,(R Z4112 u39 39),Z353,Z353⟩,(R Z1260 u9 9),(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨Z606,Z1437,Z2341,Z3746⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),(R u56 Z2665 56),Z3926⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3085,(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4130,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u18 Z1303 18),Z2229,Z3559⟩,⟨Z638,(R (R Z1497 u95 95) u125 125),Z2370,Z3833⟩,⟨Z807,Z1778,Z2773,Z3946⟩,⟨(R (R Z1072 u69 69) u81 81),Z2042,Z3194,Z4043⟩⟩,⟨⟨⟨Z498,Z4149,Z498,Z498⟩,(R (R Z1367 u31 31) u59 59),Z2259,Z3614⟩,⟨Z690,Z1532,(R u128 Z2473 128),Z3866⟩,⟨Z825,(R u98 Z1828 98),Z2921,Z3966⟩,⟨(R u82 Z1114 82),(R u73 Z2094 73),(R u128 (R u127 Z3297 127) 128),Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

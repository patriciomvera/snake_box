import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3506547) (lf 141838208024582) (lf 141838208024582)) (lf 100066833784966) (lf 1053962173263995018) (lf 129758144512202)) (node (node (lf 5436088337) (lf 113260301500446) (lf 5436088337) (lf 5436088337)) (lf 132503030833297) (lf 12470512453668838203410) (lf 2007157)) (node (node (lf 118209782145171) (lf 138555109113976) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 136903762043093) (lf 1056889)) (node (lf 1286173) (lf 1630279) (lf 5973352481) (lf 3260741))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 14027432077) (lf 13429788191944845393964)) (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 11289920813158069854226) (lf 1744981) (lf 139104933028021)) (node (lf 88520954929301) (lf 1116994424628740248) (lf 12765570287955625000986) (lf 3277079)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 57731273482311) (lf 3408215))) (node (node (node (lf 5033385995) (lf 131951059927056) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 13893189830) (lf 62129722695761)) (node (node (lf 7748434236364146507923) (lf 1917034) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107701) (lf 16443482325) (lf 136905641238713)) (node (lf 32437539397651) (lf 12550824107) (lf 6241869853) (lf 3195173)) (node (lf 2214846489) (lf 15638012103) (lf 66528037642343) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 138548666662936) (lf 112711552868493) (lf 112711552868493)) (lf 15906218155) (lf 132505178579089) (lf 1085497268139327664)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 31339772698647) (lf 118761685926086) (lf 14020102025498287898684)) (node (lf 102814874558603) (lf 139100906021021) (lf 995415378645057692) (lf 3506487)) (node (lf 160532187676712) (lf 12175256455500821782538) (lf 136905372803241) (lf 3457387)))) (node (node (node (node (lf 9799024774) (lf 3309941) (lf 9799024774) (lf 9799024774)) (lf 1384489) (lf 6241755211) (lf 1062978719843958954)) (node (node (lf 114910844559501) (lf 128653464518686) (lf 114910844559501) (lf 114910844559501)) (lf 131953275011216) (lf 133605361361107) (lf 68727597867093)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 136903762043033) (lf 3195139)) (node (lf 51131384602653) (lf 56630687948871) (lf 12987084340327048937504) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 8707854109071898132620) (lf 132507057873069)) (node (node (lf 5570256915) (lf 113262180548666) (lf 5570256915) (lf 5570256915)) (lf 133603213615283) (lf 6241853525) (lf 1117027414004367540)) (node (lf 119307280507017) (lf 33539064487963) (lf 121510733439131) (lf 3359007)) (node (lf 18144022454295) (lf 1035941177416278150) (lf 1612345848116297766) (lf 3359067))) (node (node (node (lf 13624254603) (lf 86871619387416) (lf 13624254603) (lf 13624254603)) (lf 128655344107691) (lf 5436465225) (lf 13577380161132188991568)) (node (node (lf 117108525703317) (lf 2064508) (lf 117108525703317) (lf 117108525703317)) (lf 12685058227) (lf 1761367) (lf 136905573990584)) (node (lf 50029859659795) (lf 1548349) (lf 6241820701) (lf 3326245)) (node (lf 2214797329) (lf 14027399305) (lf 66527500754985) (lf 3342691))) (node (node (node (lf 253969) (lf 1277980) (lf 253969) (lf 253969)) (lf 12684992653) (lf 1080978823225868432) (lf 63228563054643)) (node (node (lf 47832446984199) (lf 136354072559706) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501730326) (lf 1777753) (lf 139104597410012)) (node (lf 120407194820755) (lf 1135011022429913260) (lf 778331) (lf 3309881)) (node (lf 12081004712) (lf 129206509478091) (lf 1117020816129196200) (lf 3244397)))) (node (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (lf 3825606697) (lf 5436448781) (lf 62129722712141)) (node (node (lf 936836693155217544) (lf 138549069316126) (lf 936836693155217544) (lf 936836693155217544)) (lf 63225610018867) (lf 120410953375891) (lf 13724936103172250435636)) (node (lf 7896026205551489900678) (lf 136901614297269) (lf 977398781112287384) (lf 3326211)) (node (lf 86322065875085) (lf 12027664488512367419398) (lf 194620672491619) (lf 3342667))) (node (node (node (lf 900812294115631238) (lf 86871082516496) (lf 900812294115631238) (lf 900812294115631238)) (lf 7181017131) (lf 5436465223) (lf 139104396091597)) (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 7852433429) (lf 66528306077785)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 120960977617050) (lf 3490079)) (node (lf 10551960966121102983190) (lf 5973286983) (lf 128108608413863) (lf 3490139))) (node (node (node (lf 909820593553113227) (lf 113259898847256) (lf 909820593553113227) (lf 909820593553113227)) (lf 1417261) (lf 5436448785) (lf 132507057856721)) (node (node (lf 954862087519248530) (lf 131955220676686) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 12617996333166656897094) (lf 2072701)) (node (lf 50031738707987) (lf 68723570860077) (lf 139103053766869) (lf 3457327)) (node (lf 88521357598865) (lf 8560262142083443769480) (lf 13282196222757367775272) (lf 3506535))) (node (node (node (lf 647179) (lf 128653330300956) (lf 647179) (lf 647179)) (lf 401451) (lf 63228026200147) (lf 1666395090623021106)) (node (node (lf 118207768879251) (lf 133056342933606) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 8120901719) (lf 1139544861982818492)) (node (lf 120409073868947) (lf 12483739806) (lf 6376087639) (lf 3506491)) (node (lf 56628540153895) (lf 129206375243915) (lf 59930564976683) (lf 3375473)))) (node (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 15906480331) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 981902380739747986) (lf 139104664576213)) (node (lf 48932092846103) (lf 136901614280857) (lf 51133398278171) (lf 3514795)) (node (lf 121508719730837) (lf 113812943986823) (lf 15705358563) (lf 3162451))) (node (node (node (lf 221195) (lf 113259361976336) (lf 221195) (lf 221195)) (lf 7181000715) (lf 114363102478534) (lf 1080994218401956012)) (node (node (lf 14161207443) (lf 1687630) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 14295916693) (lf 13872528070710125199416)) (node (lf 7969822190145161560200) (lf 12685107371) (lf 1810525) (lf 3244321)) (node (lf 87971601793174) (lf 5436416009) (lf 1044962122311188646) (lf 3375457))) (node (node (node (lf 95118293049483) (lf 128653061865496) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 114912858316945) (lf 132506990739664)) (node (node (lf 47830836387863) (lf 119861129461846) (lf 47830836387863) (lf 47830836387863)) (lf 16443154581) (lf 119311441748167) (lf 68726792364093)) (node (lf 87421711769739) (lf 103916399665309) (lf 139103053766813) (lf 3359031)) (node (lf 88521290481808) (lf 58829979623499) (lf 132506789404841) (lf 3342697))) (node (node (node (lf 647199) (lf 138548935098396) (lf 647199) (lf 647199)) (lf 1450033) (lf 63227757748243) (lf 134156727894226)) (node (node (lf 100615582834823) (lf 136355146301546) (lf 100615582834823) (lf 100615582834823)) (lf 100617327796375) (lf 5973385241) (lf 8658067577)) (node (lf 8043618172539944263826) (lf 1679561) (lf 6376054815) (lf 3547567)) (node (lf 56628540137479) (lf 129207314768011) (lf 1630361895557480490) (lf 3506545))))) (node (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (lf 126456052383911) (lf 1053962173398212746) (lf 129758144512170)) (node (node (lf 5436219409) (lf 117658348077086) (lf 5436219409) (lf 5436219409)) (lf 132503030800529) (lf 120410953392339) (lf 68727597867123)) (node (lf 118208171532423) (lf 66524279136309) (lf 119311441764505) (lf 1056881)) (node (lf 33537319477275) (lf 47834058006599) (lf 12987084340327049003088) (lf 3293509))) (node (node (node (lf 891803995751907463) (lf 3408255) (lf 891803995751907463) (lf 891803995751907463)) (lf 15637815465) (lf 15906611405) (lf 13429788193594314162220)) (node (node (lf 3422740499) (lf 136351656640566) (lf 3422740499) (lf 3422740499)) (lf 11289920815357093109778) (lf 5973385299) (lf 136905641074869)) (node (lf 84122774184073) (lf 1116994424628641944) (lf 12765570287955624935450) (lf 3522841)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 57731273482279) (lf 3424599))) (node (node (node (lf 5033517067) (lf 136349106503696) (lf 5033517067) (lf 5033517067)) (lf 129204227498123) (lf 1712209) (lf 62129722695729)) (node (node (lf 86321931657363) (lf 1966192) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 14832803989) (lf 136904835801273)) (node (lf 32437539397643) (lf 12550824091) (lf 68725718605901) (lf 3227941)) (node (lf 2214846481) (lf 13490512009) (lf 62129454243913) (lf 3162467))) (node (node (node (lf 112711552966797) (lf 86871887822876) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 132505178546321) (lf 1990771)) (node (node (lf 30238650327047) (lf 126458467762266) (lf 30238650327047) (lf 30238650327047)) (lf 30239992635415) (lf 118761685926038) (lf 139104664527069)) (node (lf 120407060603019) (lf 139100905971869) (lf 1135028616763703452) (lf 3522871)) (node (lf 1417385) (lf 12175328513094859710474) (lf 132506789159081) (lf 3506539)))) (node (node (node (node (lf 1105927) (lf 3342709) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 7315497035) (lf 129207784521898)) (node (node (lf 114910844559497) (lf 131951999451166) (lf 114910844559497) (lf 114910844559497)) (lf 131953274978448) (lf 120410819158163) (lf 68727597867061)) (node (lf 7895918115861830975622) (lf 11511025036863824265240) (lf 136903762026649) (lf 3260675)) (node (lf 85837127663781805736280084) (lf 47834057990151) (lf 12987084340326780502048) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 1695823) (lf 139104127639757)) (node (node (lf 5570453523) (lf 117660227125306) (lf 5570453523) (lf 5570453523)) (lf 133602810945683) (lf 7852466261) (lf 1135041812513849524)) (node (lf 119307280490633) (lf 33539064422427) (lf 120410684874907) (lf 3408159)) (node (lf 2214846491) (lf 1035945575462789254) (lf 1612345848116068390) (lf 3391835))) (node (node (node (lf 11476885643) (lf 100065759117336) (lf 11476885643) (lf 11476885643)) (lf 128654404575370) (lf 7583965263) (lf 13577380161132188991536)) (node (node (lf 117110136316053) (lf 119860592590926) (lf 117110136316053) (lf 117110136316053)) (lf 12148170901) (lf 48934106587207) (lf 1121530463204868280)) (node (lf 32437673615371) (lf 33539064504349) (lf 8389369933) (lf 3309867)) (node (lf 10625473221738958618640) (lf 15638143177) (lf 66528037642313) (lf 3408231))) (node (node (node (lf 647185) (lf 113260167282716) (lf 647185) (lf 647185)) (lf 15906349229) (lf 1728595) (lf 1666395641519816786)) (node (node (lf 84023517546404981246148614) (lf 138553095848026) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1396146124410372118) (lf 5973401685) (lf 139104597409980)) (node (lf 102815008776331) (lf 1532087) (lf 778327) (lf 3359035)) (node (lf 1368103) (lf 113813212455051) (lf 1117024664621220008) (lf 3309933)))) (node (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 7315628109) (lf 62129722712109)) (node (node (lf 936845489248239752) (lf 102266795671606) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225878454323) (lf 133605092909203) (lf 139104933028083)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 1117012018828214424) (lf 3350935)) (node (lf 103914386186389) (lf 12027736546106405347334) (lf 194621209362531) (lf 3440975))) (node (node (node (lf 900812294652502150) (lf 100065222246416) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831877675) (lf 5302214727) (lf 139104396091565)) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (lf 837769598330101906) (lf 14564368595) (lf 66528306077753)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 120960977551514) (lf 3522847)) (node (lf 10805829787) (lf 7047028807) (lf 127008828350631) (lf 3244381))) (node (node (node (lf 86321394720907) (lf 117657945423896) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 7583965257) (lf 132507057856689)) (node (node (lf 1237015) (lf 133054732320846) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 12617996333166656897046) (lf 68727329366109)) (node (lf 50031738707979) (lf 68723570860061) (lf 121510733455517) (lf 3522863)) (node (lf 88521223381137) (lf 1663051) (lf 13282196226605859799080) (lf 3178857))) (node (node (node (lf 253959) (lf 131951865233436) (lf 253959) (lf 253959)) (lf 401447) (lf 63227623530515) (lf 134706483716307)) (node (node (lf 87421443301511) (lf 136354877866086) (lf 87421443301511) (lf 87421443301511)) (lf 12416639143) (lf 5973401625) (lf 1139544861982818492)) (node (lf 120409073868939) (lf 630857) (lf 6376087631) (lf 3522875)) (node (lf 3691307015) (lf 129207314800843) (lf 1630362445917470794) (lf 3408241)))) (node (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 13758980237) (lf 68727060930605)) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 1089988771796639890) (lf 139104664576181)) (node (lf 48932092911641) (lf 136901614182553) (lf 51133398212635) (lf 3547567)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 16242229475) (lf 3293523))) (node (node (node (lf 352267) (lf 119856431841296) (lf 352267) (lf 352267)) (lf 58827831861259) (lf 114363102478534) (lf 1135037413930401964)) (node (node (lf 12013756563) (lf 1753174) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 14832836821) (lf 13872528070710125068344)) (node (lf 1269787) (lf 12685107355) (lf 6241869909) (lf 3277089)) (node (lf 1318945) (lf 7047159881) (lf 127558852591782) (lf 3440993))) (node (node (node (lf 112710479093899) (lf 131951596797976) (lf 112710479093899) (lf 112710479093899)) (lf 7315365933) (lf 132505178595529) (lf 132506990739632)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 119311441748119) (lf 14020102025498824900700)) (node (lf 120407194837147) (lf 139100906021045) (lf 139103053717661) (lf 3408183)) (node (lf 88521156264080) (lf 58829979639883) (lf 136904835915977) (lf 3359083))) (node (node (node (lf 9961593097067841011718) (lf 100066161770526) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 7583703085) (lf 63228026183699) (lf 134156727894194)) (node (node (lf 118207768879239) (lf 138554169589866) (lf 118207768879239) (lf 118207768879239)) (lf 12282290327) (lf 8120901705) (lf 8658067569)) (node (lf 8043618172539944263818) (lf 1745097) (lf 6241853521) (lf 3178821)) (node (lf 127005875314855) (lf 1053962173398221003) (lf 130307900334283) (lf 3391859))))) (node (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (lf 126455112851590) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 97316510998665) (lf 119857371365406) (lf 97316510998665) (lf 97316510998665)) (lf 97318323159184) (lf 133605092925651) (lf 66528306159701)) (node (lf 118209782210711) (lf 31339772715033) (lf 136903762043081) (lf 3162371)) (node (lf 51129505521691) (lf 56630151028807) (lf 12986931216839938277408) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (lf 12416524425) (lf 14832738445) (lf 139104396091627)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 6241820755) (lf 139104664330421)) (node (lf 101715631349911) (lf 1531963) (lf 12765570287405265141786) (lf 3277083)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 57731273252903) (lf 3473751))) (node (node (node (lf 10403029131) (lf 138548129792016) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 5436465229) (lf 62129722499121)) (node (node (lf 117108257235091) (lf 1982578) (lf 117108257235091) (lf 117108257235091)) (lf 7852236853) (lf 16443416725) (lf 136905574121688)) (node (lf 50031738724379) (lf 12550758555) (lf 68725718605853) (lf 3260709)) (node (lf 2214830105) (lf 14564335817) (lf 62129454243881) (lf 3260771))) (node (node (node (lf 918828891648401546) (lf 100066027552796) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 1080978823360118984) (lf 64329148555315)) (node (node (lf 47830836371463) (lf 128657491050586) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828646) (lf 118761685827734) (lf 139104664395965)) (node (lf 120409073885339) (lf 139100905906333) (lf 1135028616763637916) (lf 3211577)) (node (lf 1482921) (lf 12175328519691929477130) (lf 136904835670185) (lf 3539307)))) (node (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (lf 3825541159) (lf 6241787981) (lf 1941613)) (node (node (lf 114910844690577) (lf 133051511095326) (lf 114910844690577) (lf 114910844690577)) (lf 1466419) (lf 133604958691475) (lf 13724918087124272185396)) (node (lf 7896026205551489900690) (lf 11511308765289616048152) (lf 136903761928345) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 56630151012359) (lf 1859683) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 44535523139655) (lf 139104127639725)) (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (lf 133603213631667) (lf 7852499029) (lf 1135043461982617780)) (node (lf 119307817394313) (lf 32439015923739) (lf 120960977617098) (lf 3440927)) (node (lf 2214846487) (lf 1646665) (lf 1612345298024710182) (lf 3440987))) (node (node (node (lf 13624369291) (lf 102264782405656) (lf 13624369291) (lf 13624369291)) (lf 1053944578930204810) (lf 5436465169) (lf 13577380161132188794928)) (node (node (lf 117110136348821) (lf 126457662455886) (lf 117110136348821) (lf 117110136348821)) (lf 16443154611) (lf 48934106587159) (lf 136904768684216)) (node (lf 50029859659787) (lf 68723570860085) (lf 8389369885) (lf 3408175)) (node (lf 88521357631641) (lf 14564270217) (lf 66528037642281) (lf 3424615))) (node (node (node (lf 253963) (lf 119857237147676) (lf 253963) (lf 253963)) (lf 15906218125) (lf 50033618231379) (lf 1666395641519816754)) (node (node (lf 87421443301523) (lf 128658296356966) (lf 87421443301523) (lf 87421443301523)) (lf 12416639155) (lf 66526426882133) (lf 139104597278908)) (node (lf 120407194820747) (lf 1532063) (lf 778319) (lf 3391803)) (node (lf 3691323431) (lf 129207314784459) (lf 1925227) (lf 3342701)))) (node (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (lf 7046897705) (lf 14027432139) (lf 68726792478797)) (node (node (lf 936845490254913676) (lf 1490998) (lf 936845490254913676) (lf 936845490254913676)) (lf 63225475784723) (lf 133605361344659) (lf 136905641320661)) (node (lf 1253401) (lf 136901614297257) (lf 1794139) (lf 3449251)) (node (lf 121506572230797) (lf 118211393167559) (lf 194621209395299) (lf 3457359))) (node (node (node (lf 1138699) (lf 102264245534736) (lf 1138699) (lf 1138699)) (lf 3959775243) (lf 12322848423588720623686) (lf 132507057627309)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (lf 1089971177462849682) (lf 14832804051) (lf 66527500640313)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 990912328639266970) (lf 3178785)) (node (lf 10805829783) (lf 5973352521) (lf 127558852821190) (lf 3293533))) (node (node (node (lf 95117487743115) (lf 119856968712216) (lf 95117487743115) (lf 95117487743115)) (lf 7315234859) (lf 7583965201) (lf 132507057660081)) (node (node (lf 17044108140563) (lf 136353267253326) (lf 17044108140563) (lf 17044108140563)) (lf 12685058197) (lf 12617996333166656798742) (lf 68727329366077)) (node (lf 85232590831888008332066826) (lf 68723570810909) (lf 139103053766861) (lf 3277107)) (node (lf 88521290514584) (lf 50033081294923) (lf 136905372803303) (lf 3211625))) (node (node (node (lf 5301854215) (lf 133051376877596) (lf 5301854215) (lf 5301854215)) (lf 352295) (lf 63228026216531) (lf 134706483585203)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 12416639127) (lf 66526426882073) (lf 1056863)) (node (lf 6862900449933387776138) (lf 696393) (lf 6376087583) (lf 3309885)) (node (lf 6912663591) (lf 120410416439435) (lf 1630362445917470762) (lf 3457393)))) (node (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 14832771277) (lf 68726792233005)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 63225878437907) (lf 1089990970819895442) (lf 134706483601589)) (node (lf 84628054252200188107210772) (lf 833265998702641304) (lf 50033349713947) (lf 3383707)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 16242262243) (lf 3342675))) (node (node (node (lf 614411) (lf 126453501706256) (lf 614411) (lf 614411)) (lf 10994736881380184383498) (lf 13960339658) (lf 1135039063399170220)) (node (node (lf 14161240211) (lf 1785946) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 16443449557) (lf 13872528070709319761976)) (node (lf 32437673631771) (lf 103916399648939) (lf 6241869901) (lf 3293473)) (node (lf 18144022470681) (lf 14027399367) (lf 127008761233574) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 133051108442136) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 114912858284177) (lf 132506990543024)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 31339772796967) (lf 119311441649815) (lf 14020102025498824900668)) (node (lf 102814874558611) (lf 103916399599773) (lf 139103053652125) (lf 3424567)) (node (lf 368681) (lf 50033081278475) (lf 136904835915945) (lf 3391851))) (node (node (node (lf 1187857) (lf 102265185058846) (lf 1187857) (lf 1187857)) (lf 7583703081) (lf 12470404365078758055954) (lf 134156727763122)) (node (node (lf 118209782161559) (lf 136355548954736) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 5973286937) (lf 1056893)) (node (lf 8043618171440365453450) (lf 1745101) (lf 6241853473) (lf 3195205)) (node (lf 127004935774343) (lf 981897982156300426) (lf 130307900137643) (lf 3424627))))) (node (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (lf 126456052375686) (lf 5436448843) (lf 129758144315562)) (node (node (lf 114908697043081) (lf 126454441230366) (lf 114908697043081) (lf 114908697043081)) (lf 131953275011240) (lf 118211795902611) (lf 66528306159669)) (node (lf 118209782145159) (lf 66524279136297) (lf 119311441666201) (lf 3187075)) (node (lf 51131384569883) (lf 56630687899719) (lf 12987084340327049003040) (lf 3162439))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (lf 15637881001) (lf 15906480269) (lf 132507057873101)) (node (node (lf 3422773267) (lf 1523770) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 7852433491) (lf 1135043461982863540)) (node (lf 101715094462601) (lf 33539064487979) (lf 121510733439179) (lf 3490077)) (node (lf 1302559) (lf 963883583378350214) (lf 1612345848116297798) (lf 3490135))) (node (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (lf 102266125508746) (lf 62127843434573) (lf 62129454063665)) (node (node (lf 99516339658901) (lf 2031736) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 9003002018649834406036) (lf 136905574121656)) (node (lf 32437673615379) (lf 846779546229620890) (lf 8389369941) (lf 3309861)) (node (lf 2214830097) (lf 15638077641) (lf 66527500755017) (lf 3309923))) (node (node (node (lf 918828892453707914) (lf 102265050841116) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 941365585509941392) (lf 64329148424243)) (node (node (lf 47832447049751) (lf 131956025983066) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828630) (lf 118211594469526) (lf 139104127525053)) (node (lf 102815008776339) (lf 851282596235411612) (lf 1135028616360984732) (lf 3277113)) (node (lf 1482925) (lf 120410416455883) (lf 1080992019110232232) (lf 3178861)))) (node (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (lf 7046766631) (lf 7315529805) (lf 68727060930667)) (node (node (lf 792721505079361672) (lf 136350046027806) (lf 792721505079361672) (lf 792721505079361672)) (lf 32439284441139) (lf 133605361377491) (lf 13724936101522781667380)) (node (lf 7896026202252887867526) (lf 101717107974297) (lf 1117012018962530504) (lf 3293443)) (node (lf 121506840682651) (lf 56630687883271) (lf 63229100089443) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 85771570872336) (lf 110512261177481) (lf 110512261177481)) (lf 3959791659) (lf 5436465227) (lf 130307900154029)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 6241820693) (lf 2039929)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 990912328639266970) (lf 3473695)) (node (lf 2080595991) (lf 5436416071) (lf 128108608643271) (lf 3473755))) (node (node (node (lf 13624500363) (lf 1245208) (lf 13624500363) (lf 13624500363)) (lf 128655344099466) (lf 7583965261) (lf 13577380161131920359472)) (node (node (lf 954862087250813074) (lf 128656685744206) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685090997) (lf 48934106488855) (lf 1121530463204868280)) (node (lf 50031738740763) (lf 33539064438813) (lf 105181121517887267174711324) (lf 3440943)) (node (lf 88521357631633) (lf 15638012041) (lf 13282160193960348811304) (lf 3457383))) (node (node (node (lf 5301854219) (lf 126454307012636) (lf 5301854219) (lf 5301854219)) (lf 8707709976289488486540) (lf 63227757764691) (lf 1666395641519685682)) (node (node (lf 100615582834835) (lf 131956831289446) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 5973401673) (lf 139104060407996)) (node (lf 120409073901723) (lf 1499295) (lf 778271) (lf 3473723)) (node (lf 6912548903) (lf 120410282221707) (lf 59930565173323) (lf 3285391)))) (node (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 14832738507) (lf 68726792478765)) (node (node (lf 936845490254913672) (lf 113261912113206) (lf 936845490254913672) (lf 936845490254913672)) (lf 32439284424723) (lf 1089990970954121427) (lf 136905641320629)) (node (lf 31338296188951) (lf 136901614297241) (lf 51133398278219) (lf 3482023)) (node (lf 121508719730843) (lf 127007486189767) (lf 133606435250403) (lf 3490127))) (node (node (node (lf 106507) (lf 1179664) (lf 106507) (lf 106507)) (lf 7181131819) (lf 114912858300615) (lf 139104127393965)) (node (node (lf 12013723795) (lf 138550948364346) (lf 12013723795) (lf 12013723795)) (lf 1089973376486105234) (lf 16443416787) (lf 13872528070710125199448)) (node (lf 7969822190145161576584) (lf 12685107379) (lf 120410617757850) (lf 3211553)) (node (lf 10671579287) (lf 7047094345) (lf 127558852821158) (lf 3318163))) (node (node (node (lf 112709673787531) (lf 126454038577176) (lf 112709673787531) (lf 112709673787531)) (lf 4094042157) (lf 132505178595533) (lf 132506789224625)) (node (node (lf 30238650343447) (lf 138552290541646) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 12617996332616565440534) (lf 68727329235005)) (node (lf 87421711769747) (lf 11658900734476825231388) (lf 121510733389981) (lf 3309875)) (node (lf 88521290514576) (lf 58829174317131) (lf 132506789404873) (lf 3309929))) (node (node (node (lf 647175) (lf 136349911810076) (lf 647175) (lf 647175)) (lf 166029477363750) (lf 50033618214931) (lf 133605898215603)) (node (node (lf 118208171548823) (lf 131957099724906) (lf 118208171548823) (lf 118208171548823)) (lf 12282388631) (lf 8120901717) (lf 25636634718)) (node (lf 8043492070650799079562) (lf 178126521466952) (lf 6376054863) (lf 3350935)) (node (lf 6912532487) (lf 129206509461643) (lf 1630362445917274154) (lf 3482023)))) (node (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 15906513101) (lf 13429734148749316948012)) (node (node (lf 1812111379) (lf 128655075131446) (lf 1812111379) (lf 1812111379)) (lf 11289668611578937106450) (lf 1089990970954113170) (lf 139104933028053)) (node (lf 84628054252200188107210760) (lf 1116994424628740264) (lf 12765570287955625001034) (lf 3211535)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 1892455) (lf 3359063))) (node (node (node (lf 2885902347) (lf 128652524994576) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 13960339654) (lf 1974385)) (node (node (lf 14161436819) (lf 1884262) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 14564368533) (lf 136905641238745)) (node (lf 50029859676187) (lf 103916399648923) (lf 8389369947) (lf 3178789)) (node (lf 2214846493) (lf 14564270279) (lf 1908841) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 136349643374616) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 132505178595473) (lf 132506722107568)) (node (node (lf 47830836371475) (lf 136353804124246) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796951) (lf 118211661586583) (lf 14020102025498824769596)) (node (lf 120407060603027) (lf 139100906021037) (lf 1135028616763703500) (lf 3473719)) (node (lf 434217) (lf 58829979607051) (lf 136905372803273) (lf 3441003))) (node (node (node (lf 3288604689) (lf 1294366) (lf 3288604689) (lf 3288604689)) (lf 7583703057) (lf 12470512451469814947858) (lf 133605831098546)) (node (node (lf 118208171532435) (lf 138554706460786) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 8120901657) (lf 8658034801)) (node (lf 8043618172539877081226) (lf 14228750536) (lf 6241787937) (lf 3227973)) (node (lf 127005875298439) (lf 1053955576194228362) (lf 129207851638955) (lf 3473779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20da481c48f09c1 0x15b421a490584fe 0xdfa484c44b120f 0xef421e490b878a) (w 0x1a441e490d8882 0x1ca64108728921f 0x216e47e84ff10b5 0x10f2488c14f0361)) (q (w 0x204c408491388b2 0x245e2cb85b4922b 0xdfa48cc3c7087d 0x204c3dd491b8a0e) (w 0x162c408c811123b 0x1ada490c6bb123f 0x1ca43dc49238b82 0x1c7440f86f68e53))) (q (q (w 0x2496410880e8e3b 0x1ee440fc821103d 0x162c494c6f7124f 0x1dae410876a9257) (w 0x7843c187b70e8d 0x1c5c3e7492d86ee 0x221a498c5ad125f 0x207c4074933921e)) (q (w 0x248c49ac6f7103f 0x1d664928758926f 0x1102492c3f30a59 0x8742f5493989be) (w 0x24f61d084409277 0x10fc49fc4151215 0xdfc1f580089283 0x10fa4a1c3950742)))) (q (q (q (w 0x11741bf4945882a 0xfac1bf494788b2 0x252e38d87329293 0x18843bf880d0fd1) (w 0x7d413b462186ee 0x253e3398600929b 0x1bda4a8c443087d 0x1c6c41549539052)) (q (w 0x10fa399c7330dee 0x117421f49558702 0x25664a3843892af 0x11024adc0fb09c9) (w 0xfd422049419282 0x257e158800892bb 0x1b724b0c2d30d59 0x258e37c868b069a))) (q (q (w 0x259613e85cd0c95 0x259e1de83c509c9 0xef41d4845706fd 0x25ae16382b292d3) (w 0x25b612f82610dd5 0x24fa4b7c6250cb1 0x142436649718966 0x25d6349867c92e7)) (q (w 0x4ba4bbc5df0d89 0x1efc3de49798626 0x1e563fb879492f7 0x1d723cbc7bf0f2d) (w 0x1ca42c4475d8e2a 0x25fe2b8888492fb 0x1ee43d4c8210f51 0x260e38c87709303))))) (q (q (q (q (w 0x1cac3b6c81d0ed9 0x260e4c187b0930b 0x261e0ab81590011 0x1bda4c4c39f0871) (w 0xfd445c4825904a 0x15541f385329317 0x246e281891a931b 0xba23a8c7170ea1)) (q (w 0x15ac45d498f85fe 0x5ec00381789323 0x5ee0b6800882f3 0x1d64174499382d2) (w 0x265e1468330932b 0x1e8a4ccc7190ec1 0x2676396899b9026 0x20843cf499f89aa))) (q (q (w 0x1cb63ae872c8f3f 0x1d4a4d0c0b50225 0x266c3c947538e36 0x26962aa837e9347) (w 0x269e44c84f11145 0x206a4d4c79f0f71 0x1c6439849ab903a 0x1cc628486c88e33)) (q (w 0x7843b288170e81 0xa8c3868754935b 0x1dec1bb470d8e8a 0x7843898748935f) (w 0x1d261fa85328e27 0x1b224d8c0b90a61 0x124427149b38d26 0x26de3b6875a936b)))) (q (q (q (w 0x180a4dcc6930cf5 0x20743d549bb8b2e 0x10fa3d0c7a1137b 0xe5421f49bf873e) (w 0x270e3e685aa9383 0x270a4e2c6930d89 0x175446d47158e2a 0x1c0446348db91ba)) (q (w 0x270e49787a491bb 0x3424e3c0f10269 0x272616a84c30332 0x220a4e5c3f100a1) (w 0x15d446c497f92fe 0x14b24bfc97f0af2 0x11d446249cd87ea 0x17042d549cf917a))) (q (q (w 0x274e2c7888893a3 0x27562ae83650345 0x140c4ebc48709c5 0x85c10e865e93b3) (w 0x20a63df882893b7 0x27761e283cb0cbd 0xf424efc7170fe9 0x181a4f0c45b0bae)) (q (w 0x18f24f1c25f04d6 0xdf423449e5883e 0x20843ed49e786f6 0x20861d1843e8fb7) (w 0x27a61a982370665 0xc8619181e50641 0x1ff2191c46b0a6d 0x11c04749eb9026)))))) (q (q (q (q (q (w 0x27b6306865a808f 0xa124f7c3a1087d 0xe8401149f1843e 0x27d611383d093e7) (w 0x27de08180ff0011 0x1cfc4fcc8150e09 0x8e44fdc1e10002 0x13fc35d49fd8462)) (q (w 0x2806341888e93ff 0x1f2a501c81d0ff5 0x2242502c7fb103a 0x1c140004a019402) (w 0xef41d547058e0e 0x1fce4d587f28e0f 0x19ba503c01f087d 0x1c1c21e4a098d06))) (q (q (w 0x20743a647078882 0x282e11b88b48e9b 0xdfa506c16f0a61 0x1c6c3b94a0f88b6) (w 0x1dce18489fe8e37 0x1b6a4ffc1f50b59 0x1dac40c4a118a72 0x1c5e38b875e9427)) (q (w 0x182a50ac3f70881 0x110250bc04b009a 0x9fc3274a1987e6 0x18943014a1b88aa) (w 0x287e34086e8943b 0x1a04510c3490dd9 0x26de4db82e49447 0x2692512c6250dd1)))) (q (q (q (w 0x289e29689a58aa2 0x28a60b884910a6d 0x1fea515c4bd0d51 0x183450f47fb8e9a) (w 0x1a043764a1f8cd6 0x14c2517c539145b 0x1fdc3f04a3182e2 0x1ba23b7c76f1467)) (q (w 0x1f3a51ac6ef05ae 0xa6419847178e2e 0x28de11b85f68f9f 0x28e62fb876f0665) (w 0x1f7251dc60d0dd1 0x28fe3ad8a3d903a 0x10fa520c4b70935 0x195431c4a4388b6))) (q (q (w 0x291e2c785f8948b 0x1f7a524c60d0ddd 0x17cc3fec7fd1026 0x1c6c1974a4b8cd6) (w 0x293e2eb8658949b 0x1bba3a6c74d0fb9 0x15b445c47dd8982 0x1e6640a879894a3)) (q (w 0x1a0435d4a538ef6 0x1e3640a878c94ab 0x1b8252bc3f30a6d 0x2f40bd4a598c1e) (w 0x1b1252dc52d0a66 0x110445c4a5d8b7e 0x298618488c694bf 0x21fa531c397087d))))) (q (q (q (q (w 0x299e2b78a6586de 0x14da534c39509c9 0x183c3264a6b891e 0x1f3640987cc94db) (w 0xdfa409c39f0881 0x15bc43f4a6f872a 0x29ce1a9886894e3 0x29d600e802109cd)) (q (w 0x138c53bc4bb06fd 0x14da53cc41d12ce 0x22f443f8a751326 0x29ee4c885690ade) (w 0x110253ec3950871 0x29fe2b688b90042 0x10f4220841d14dd 0x21fc2418a7f14b6))) (q (q (w 0x15b42b788bd1172 0x29ee4c88a7b0ad2 0x299c4c8839f040d 0x29c2103ca510042) (w 0x264424884e701fe 0x15a445e4a67840e 0x299e0048a6714e3 0x15a42b6898b1179)) (q (w 0x299e53d8a671317 0x264453a897109c9 0x299c00e820714f6 0x81e5288207087e) (w 0x17a24b8c06b1171 0x299e32c865d0446 0x29d652883e714e1 0x294652883f314e1)))) (q (q (q (w 0xe842b7899310fd 0x1004295899109ce 0x29440268a7507fe 0x29461d084e68a57) (w 0xf344f94a758012 0x250c1bf800909ca 0xf9c1fa84830922 0xdfc25d85309287)) (q (w 0x139c27183bf13e7 0xf9c29582071286 0xdfa103c56d1172 0x81c4c8452b877e) (w 0x182c460420794e2 0x29ee11b88a69287 0x297e103856d14bd 0x1aaa53fc4b506fd))) (q (q (w 0x2a0636286cd05a6 0xa22541c36f1129 0x29e2144c28b03c6 0xe54299841d14fe) (w 0x21fc1d08993087a 0x15b42b788bd1172 0x81c52f89910ad2 0x27dc4c58938840f)) (q (w 0x15b445c856f10fe 0x262c0b68537040e 0x81c2b7887f13ee 0xa2e293843a840f) (w 0x22fc4c5c58f1181 0x287e50f85f294bf 0xba253cc04d0879 0x1a043624a858e2e))))))) (q (q (q (q (q (q (w 0x2a26163831c950f 0x1b1436482270bcd 0x2a3611186cc9517 0x17da103c20714e1) (w 0xefc21f4a719466 0x81e1038990951f 0xddc00089f90ef5 0xa3c14b89fa8ef7)) (q (w 0x27e616b86ac9323 0xd243774a918dca 0x2a5625e86e89527 0xdfa54bc4b30a59) (w 0x1bf44644a99805e 0x158c1be85649537 0x159622a858a8ac7 0x6e454ec04d0881))) (q (q (w 0x1fe63df87f8953f 0x14ca550c48f09c5 0x256a551c55507da 0x130433c495b9236) (w 0x2a9e2448531154b 0x1b22554c3f30871 0x138a555c6c5044e 0x20ca556c4e7077e)) (q (w 0x1c340f04aaf80d2 0x6c439485868e1b 0x14dc20b85309563 0x15e406c81b09567) (w 0x2ade156867e956b 0x1aea55cc81d0e55 0x1a0c40fc6f7103e 0x2af649485869577)))) (q (q (q (w 0x147c55fc9bd1045 0x1bf429f8ac18dee 0xf743bd4ac38ad2 0xef42dd4ac587aa) (w 0x165c33c4ac7878e 0x14b402683fe9593 0x108c31d4acb8a62 0x17e41968670959b)) (q (w 0x137c26e84c6865b 0x16fc34086b689bb 0x2b4630785f2959f 0x2b4e00d83c30065) (w 0x175432f4ad5844a 0x1eae55c87aa95af 0x2ae623b846d0ef5 0x1fdc413c8270ded))) (q (q (w 0x19641338acc95b3 0x1efc4a94acd8cbe 0x1bec5604adb8f62 0x1f843fb87ae95bb) (w 0x1ebe1ed85f90a3e 0x6c23f0c7290b15 0x247c35e47f7827a 0x267a48fc5c109fe)) (q (w 0x2b7e55a80d909e6 0x148a570c39f09cd 0xf4c21e4ae38a7e 0x14844c0858695cb) (w 0x19ac3df880095cf 0x1ddc3c84ae98f62 0x2bae00083e30e22 0xfa4576c62b0c01))))) (q (q (q (q (w 0x1ef63fc87bc95df 0x1fe62e184530c91 0x161a4ccc9990f4d 0x6c23d1c7a3123a) (w 0x112c32447e18fc2 0x39c4cf81b0923b 0x7ec2ec85b6933f 0x2bce224858a95e3)) (q (w 0x1e9a57ac2170409 0x1354414c6f71052 0x2be6399891095ef 0x2af257dc8230ded) (w 0x14fc55e4afd8a9a 0x206c40e882295ff 0x207636d881b8dee 0x1b723c2c78506ed))) (q (q (w 0x1ccc0d848239032 0x2c0632886c48e67 0x2bda3d3c7bf0f4d 0x1c6c4154af781ce) (w 0x2c1637b83351607 0x20ac3b1c7790ec5 0xc24583c6f705ce 0x7c2714b0981b6)) (q (w 0x110c21c4b0b89c2 0x160a587c381161b 0xd4c1984b119252 0x2c563b182ea9627) (w 0x2c5e58583a909c1 0x2c1258cc3150d99 0x2b643fa4b1b829e 0x6c256cc6490feb)))) (q (q (q (w 0x17042d34b1d81ce 0x1eec4cd84d2963f 0x16dc10c86cc8f77 0xbb433d4b218bba) (w 0x17740fd85b69647 0x1a5c152867a964b 0x1dfe3bf8376964f 0xe9a588c44b1621)) (q (w 0x16d4594c5b70042 0x2cb61d185bc9657 0x24ee2da893b0b79 0x10f2597c5d50d89) (w 0x1a4c3744b3187ee 0x2cd61e986069667 0xcd259bc3e90879 0x53c2914b39829e))) (q (q (w 0x1e0e3c183769677 0x1bda59ec3ed0a59 0xb343564b3f8aea 0x1af25a0c6790cfe) (w 0x9643104935926a 0x204640886b69687 0x2d161f484570879 0x169c2d6820f0ba5)) (q (w 0x2d1e5a2837e841f 0x1b22529ca5306ed 0x1efc3d84b498a16 0x2d2e0b985368f63) (w 0x169a581cb030ded 0x39c1734b4d8b7e 0x2d4606484c6969f 0x1ba2581cb030661)))))) (q (q (q (q (q (w 0x13c1fe4b538aa2 0x16225aac6030c02 0x249e29f8b3f124e 0x2afe37b8abf0a41) (w 0x242259fc3890869 0x97c1234b578712 0x2d6e1cf84e096b3 0x2a425aec5d50cb1)) (q (w 0x1bfc4914a918982 0x276607889d89247 0x27824eac06313a9 0x1c043b949e1872e) (w 0x24462ba89108ee7 0x2592571c56915c5 0x1c0c2b249658dfe 0x2bfe2b48afe8acb))) (q (q (w 0x1f8256fc56f15bd 0x15a457347e18ade 0x249e2b7892695cf 0x248fc701123d) (w 0x1c44000470f8e1e 0x1c2638480008e23 0x782000c70b0001 0x1d040f0470b8e7e)) (q (w 0x1d063a181e08e7f 0x7823a1c74503c1 0x1df41bb41e18e8e 0xdde3c083768e8b) (w 0x1c9a37bc82b0ded 0x1de439147278f7e 0x1d1e40a87c28e47 0x1c223bcc8150f0d)))) (q (q (q (w 0x205c39f4709902e 0x1d1640b87448e7f 0x1dfa3a0c80d0e81 0x1fbc3e2477d901a) (w 0x63f780008eff 0xdda3a1c7ef0e85 0x1edc39e43778fde 0x1e063db879a8e7b)) (q (w 0x1c3a3c3c7b70f69 0x1edc3c1470f8f6e 0x1c463bb87108f07 0x2c723bbc41f1489) (w 0x1bf457f479b8af2 0x1ede0e08ade8f6b 0x249a3dfc57915ed 0xf6c59f47c38dfa))) (q (q (w 0x78c2f4865e8f8b 0x1fbe533863b04ce 0x25aa406c1451625 0x105c21e42f185e2) (w 0x126405f867a902b 0x20ae211865c902f 0x24b2493c63114cd 0x1932522c5c70b92)) (q (w 0xcac2fb4adf8fea 0x2bfe387875695ef 0x10f2589c13d0661 0x12d45524b1d87ce) (w 0x19ec25b867e954b 0x197c133863a967f 0x9ac31c4b5f8cb2 0x1a545974b618dda))))) (q (q (q (q (w 0xe2c1c1877a96c7 0x2d9e2428b5a96cb 0x19fa5b4c0b90931 0x1c443e44b6b8b1a) (w 0x2dbe235867c96db 0x34c0dc4b71851a 0xa342358b6a96e7 0x2ad609f8ab496d7)) (q (w 0x2b32509ca130665 0x183c56f4acd8baa 0x1764131828495bf 0x18c432c865d0dde) (w 0x2dde07e84e296eb 0x4ec5bcc46b0a61 0x1e4a5bec4d316f7 0x2b123c9c66b13d6))) (q (q (w 0x206c36f4b7f88f6 0x147c3d887d09703 0x1f461ed83890b4e 0x147c33585ef0db5) (w 0xeac21f4b839356 0x2e1e2008b858006 0x199c2904b89887a 0x1b7a5c5c6df101a)) (q (w 0x98431e46678cce 0x18045c7c60b171b 0x2e4e06d84d29723 0x2d525cac7830fad) (w 0x1e0c3f54b978c4a 0x187e12d861f1733 0x1e925cdcb6d0b21 0x163c26885f31466)))) (q (q (q (w 0x2e7623a83db0712 0x28620b7c16f0a65 0x18644964b9f8702 0x183c324492d8c36) (w 0x1c443c583929743 0x2d865b086e89747 0x1a7c3744ba58d3e 0x2ea61f98b90974f)) (q (w 0x1b225d5c46b09c5 0x5145c54bad8d02 0xb5c3774b8b8a8a 0x2ec616b86a8975f) (w 0x147a3d6c9eb0f59 0x2bc0674ae995d2 0x19625d9c1a50342 0x2ec43774bb58b7e))) (q (q (w 0x105c3004bb18dd2 0x2ee62218658976f 0x2b025ddca5308fd 0x8542e74ac187b6) (w 0x2efe07b84e2977b 0x2f062ad855d06fd 0x19c25e1c13b0371 0x12145a84bc58b1a)) (q (w 0x1c4c3f64bc78d32 0x2a5625d8a948fdb 0x84435c4bc99762 0x1b6a5e5c5cd0c9e) (w 0x2e424e4bcd8c1e 0xe6c5e7c4e509c2 0x2f4e2eb85b497a3 0xdec5e84bd58736)))))))) (q (q (q (q (q (q (q (w 0x2f5e2c6866c97a3 0x16d25ecc1b509c5 0x3f42724bdb8736 0x2f7e1cd84e497bb) (w 0x19625f0c59717a9 0x196a5f1c3c1077a 0x13925f2c65d078e 0x1e043e34be781ee)) (q (w 0x2d0223fc59308fe 0x3dc0dc47818b2e 0x18025f5c1cd17d3 0xb0c3474bed8b2e) (w 0x121433c4bef8d7a 0x2fce0fd85ba97e3 0x1ada5f8c69917e1 0xe6c2dd4bef97de))) (q (q (w 0x2fde34d867a97eb 0x18c45654bf9854a 0x102421a4bfb8c4a 0x343884bfd881a) (w 0x300621a803d17ff 0x134426a80a50901 0x30161fc85329807 0x98c32d4c0782c6)) (q (w 0x1adc5de86ba9813 0x1df43d9854e977b 0x302e3e385908f67 0x303631383ed0c01) (w 0xf92607c0fb09cd 0x242608c435007a 0x74c0484c138836 0x193c2098b42982b)))) (q (q (q (w 0x17ca60bc5c10c92 0x1f6260cc4130812 0xe6c2704c1b8e26 0x2f363418bcc983b) (w 0x8aa60fc16314d5 0xf042db4c218056 0x1eec2c34c238b7a 0x2ed65da85a68f77)) (q (w 0x253e312894f1449 0x165c5f6841716a9 0x309e1d284e4984b 0x6c2614cbe309c1) (w 0xf2c4b7497d92fa 0x18946148c2b878a 0x1a6c154867a9853 0x30be33986ea985b))) (q (q (w 0x2d52618c0c30181 0x2f424d4c2f985e 0x18343304c338a66 0x30de1c484d0986b) (w 0x18f261cc46b09a1 0x30ee30586010482 0x111c61ec6190c91 0xdec1de8bce888f)) (q (w 0x30d62df8c34987f 0x31061bc85d716bd 0x19ba621c0d31755 0xf4c2994c4588d6) (w 0x31263188bb0988f 0x1c05e83ff0a65 0x342625cacb0936 0x2b609b8139015a))))) (q (q (q (q (w 0x31362ab855306fd 0x180430584231719 0x313e0818c26971b 0x26ba628c9290b11) (w 0x1742629cc110f1a 0x9a404a4c55972a 0x3166010820098af 0x287a62dc6310dd1)) (q (w 0x14c4299846b07a6 0x16dc62c85b4943f 0xbfc27486c898b3 0x1b341798c5898bb) (w 0x1962179c5b71642 0x135a62fc62708c2 0x1802630c47901be 0x177c1bf4c638c4e))) (q (q (w 0x1414280837e98cb 0x18bc025824698cf 0x16d2317c6010c16 0x176c5ed4c698bb6) (w 0x31ae0838c2697b7 0x31b62a384eb0b05 0x31be2da83bf1655 0x31c6286850b06fd)) (q (w 0x2cbc639c4c11501 0x10744854c758baa 0x177c540490b8976 0x30cc2964c7786f6) (w 0x31e60af85309867 0xbf263dc5d505e5 0x1b1a63ec2ff051a 0x2bb263fc6a10622)))) (q (q (q (w 0xd6c3764aed87da 0x2a02641c6a11903 0x19aa642c37b078e 0x16d2643c82513d6) (w 0x16fc2d54c898b7e 0x1b22646c6c51917 0xb5c3554c8f8622 0x324e1b286ee9923)) (q (w 0x1a7c3624c958c5a 0x326610f86cc992f 0x326e31285e10cb6 0xa1264ec02b026d) (w 0x7943554c9f84ba 0x16343014ca18bce 0x32961e985249947 0x2425bfc47116fd))) (q (q (w 0x110c32f4ca78376 0x30de23a8c369953 0x1a5c64748299052 0x32ae24a867e991f) (w 0x1982179c59705e5 0xf146204cad8502 0x32be13586ec9883 0x2ec17683430565)) (q (w 0x10642964cb1858e 0x15545994cb38846 0x32de4bd87e2996b 0x32e62478cb318cd) (w 0x14b265dc41d06fd 0x112c5d04cbd8a72 0x319c65c8cb49743 0x32e62358b16996b)))))) (q (q (q (q (q (w 0x1baa65fc05d011d 0x18c45994cc18c66 0x12244d28cc386fe 0x205e40b8678998b) (w 0x2e2a663c59717b5 0xe7c4a04b8b86a6 0x332e1f9843c9993 0x2492666c39f0b69)) (q (w 0x13644a04ccf8966 0x334e1f38c3299a3 0x91a66ac3e906fd 0x163c2d34cd784c2) (w 0x1a7c5454cd98702 0xf4c2204cdb86f6 0x26bc3c683e299bb 0x19c415f86908f1b))) (q (q (w 0x12dc4924cdf8cd6 0x13cc5c94ce18982 0x2e965d2837e9727 0x169a669c37d19a5) (w 0xdfa671c5bf12aa 0x14ca5d3c9a5174e 0x4c1c94ce5989a 0x2f3a673c4d309a2)) (q (w 0x333a674c37b072a 0xfa46314ccf8976 0x31606280c098c7 0x1e22675c6830dbd) (w 0xdec2b04ced8e8a 0x17240f885a899df 0x33c61e0843e83e3 0x33ce3c188090d19)))) (q (q (q (w 0x16ea67ac41714ed 0x1ec42914cf78b7e 0x11ac5614cf992a6 0xb142558cf299f7) (w 0x124c08084e299fb 0x340634a867899ff 0x33f436d4d03890a 0xfa44894cfd8dc2)) (q (w 0x341e20c86589a0b 0x342622b85d51312 0x283a685c3e90871 0x177c5af4a0f88ae) (w 0x29f2686c37f08b6 0x124c2714a7d88b6 0xbce2ea82f29a1f 0x18946158a9506fd))) (q (q (w 0x344e10f865e9a23 0x143a68ac3bf1281 0x270268bc37906fa 0xb241594d1988b6) (w 0x341e6838b5e9a37 0x2d7a52aca550cf9 0x10fa68ec43f0782 0x105c53f4d1f88be)) (q (w 0x2c7622b8b1c94ff 0x202214fc755053d 0x16fc5af47558f06 0x10f41c083e70b4e) (w 0xe044a84b5f887e 0x34861d1844092a3 0x31e2596c1ff1659 0x12cc24e4d23892a))))) (q (q (q (q (w 0x349e1cf8a149a4b 0x2b82694c2170b75 0x24ea695c0bd016a 0x162a696c5b50796) (w 0xdf462448119022 0x177418d86cc9893 0x31a61cb8c689a5f 0x1b1a698c41f06fd)) (q (w 0x18e2699c5dd062a 0xe6421f4d3586fa 0x15943de864e9a6f 0x11d426947bd88aa) (w 0x34ee48d8be69a73 0x134269ec1570371 0x17043274d3f88ea 0x260e4c183329a83))) (q (q (w 0x1b226a1c6e30d89 0x12f43634d458d42 0x1ba448586c49a8f 0x352e35f86e89a93) (w 0xcca6a6c69b0dd5 0x108c32c4d4f8e36 0x20541bf4d5186fe 0x1c5e38b85a69aa7)) (q (w 0x352e3188d4b0cb1 0x35561bf84b31595 0x24b26abc70f1011 0x1926acc68b0d12) (w 0x51429040658836 0x35762cb893a9ab7 0x746afc0b90011 0x358e1d084e49ac3)))) (q (q (q (w 0x10026b2c5970c15 0x1b826b3c44108b2 0x12cc4a04d6986a6 0xe846b6c4e51ad7) (w 0x1e444b4d6f94a2 0x35ce22f843c9ae3 0x35d60a3814b0e21 0x35de0a4814d0e1d)) (q (w 0x1b326bcc40f0c45 0x2b565698ad50452 0x35ee25e84b30cf1 0x12cc24c4d7d8b2e) (w 0x360620f86069aff 0x14b26c1c03d15d5 0x10f26c2c533017a 0xd8c3764d878802))) (q (q (w 0x2da62598b689b13 0x147a6c5c4150801 0x13426c6c5871302 0x2fba3d0c5250f42) (w 0x88456947558eaa 0x692569c091012a 0x2e3a6c7c1a1015e 0xdfa5c7cbed0b2e)) (q (w 0x35f46378d918796 0x1a5c33d4d938b2e 0x1ac436d4d958552 0x365e1eb85f68d63) (w 0x27a26ccc2630cb9 0x29e40044d9b828a 0x367e1cb837e9b3b 0x226d0c1c710c5))))))) (q (q (q (q (q (q (w 0x24bc5da4da3816a 0x36964d28530976b 0x226d3c1eb0b79 0x1b126d4c101020e) (w 0x32845454c7398e6 0x116c21c4ca19502 0x36b6502866a9b57 0x226d7c6810d95)) (q (w 0x1d043c74db187ea 0x13846b084e48f1f 0x36d620e843c9b67 0x119a6dbc3950881) (w 0x2dc0044db9882a 0x14cc25a8cba9b77 0xb341594cbb8a6e 0x36fe33f86791b7b))) (q (q (w 0x11046c5cd8b087d 0x370e30b86dc9b83 0x139c27183bf0751 0x371e247867e9b8b) (w 0x123c33c82cd0cfd 0x372e12989fa9b93 0x123c6e482b30cfd 0x27ce55989f29b93)) (q (w 0x16d42de821d0401 0x35b66b68ae09b9b 0x13926e7c1590371 0x37461d08a510966) (w 0x374e5df84b90265 0x25a6eac58d0bf1 0xe6c6e64dd78506 0x26de4db83309bb3)))) (q (q (q (w 0x18026edc4230c79 0x16ea66bc60b19ae 0x2ab44f94ddd8796 0xe7c2de4ddf89c6) (w 0x378e1e181309bc3 0x32ea6f2c3810b59 0x379e220843d077a 0x37326f4c39b06fd)) (q (w 0x11ac3384deb873e 0x7dc0f789fa9bdb 0x1bac21185609bdf 0xa643374df18dda) (w 0x33b667683909be7 0x19ba234c41d08d1 0x1d4c13b4df59406 0x37e614c82e49bef))) (q (q (w 0x33426b6c39f1ad9 0x29a41bf4cd18966 0xf2c1e084e494d3 0x5a42488dde9bf7) (w 0x32463728c909bfb 0x139c271839b13e5 0x37fe4b389c093e7 0x38060ad85590a65)) (q (w 0x380e0018007021d 0x126a524ca490bed 0xe645214e05896a 0xdfc2448da49487) (w 0x347622d8d1c9c0f 0xcba704c5d50b6d 0x1b12705c28f069a 0xf041d54b4d969a))))) (q (q (q (q (w 0x383e1b78e029c1b 0x1962708c3bf0755 0x18b40f44e138bbe 0x25ac16383410c06) (w 0x205a70ac6c91556 0x182c376852718ce 0x19e433d8341066e 0x36443634e178d26)) (q (w 0x385470b8e1992d6 0x1a4c33d8679017e 0x182419e82b29c2b 0x1ba437584170592) (w 0xd7c375433d8c56 0x25ac16381e90c5a 0x3852304c6c91556 0x2fc19e86091af6))) (q (q (w 0xcf6349867b0cf2 0x78c10f865f0c79 0x24fc1e586c7063a 0x180c3058c7106fe) (w 0xcf470c83411b2a 0x35ec33d8679017e 0x180c20c860a8c13 0x373426c83a69c2b)) (q (w 0x179c12380031662 0x7941bc841f0c4e 0x38541a082b303ce 0xfc41234e17817e) (w 0x79c3638e170c02 0x38541a082b312d6 0x19ec33c80bf0c12 0x1ac03c88308683)))) (q (q (q (w 0x220403488388c13 0x24c304c6091c2f 0x386e07384d29c33 0x387643f81c3106d) (w 0x22a4440813d10d5 0x38862a685869c3f 0x222a711c6290c05 0x236e45088db0f36)) (q (w 0x228446d872d05c9 0x1e6c37d88908e5b 0x1d844ef87190c92 0x2b723b0c2e50ebe) (w 0x226c45288650a8a 0x236c3b088ba91b7 0x110c0f5872d12fe 0x241d1843f0b7a))) (q (q (w 0xf4c2df828d07ee 0xe9c6e6472d8b3e 0x23223b0c3fd0006 0x1d7c4ef86490df6) (w 0x21ca46dc8db05ca 0x236c473888b027e 0xf4c2df828d0e5a 0x7ac21f844312fe)) (q (w 0xfdc00483a30b7a 0x358400c81310376 0xfdc00483a30b7a 0xd0c18e81a30ec2) (w 0x2a9424484b906da 0xcf4545837f1a06 0x385471182ff08d6 0x9b4135860d0c16)))))) (q (q (q (q (q (w 0x7a44b582410c06 0x1b1455586c9058e 0x19ec33c80bf0682 0x2ea41b68e188e5b) (w 0x19e405f896b102e 0x270430447618cf6 0x37ec18e81250132 0x1d841e383cf06da)) (q (w 0x1cb41bd83cf078e 0x3854301826d04ce 0x25ac1208e23067a 0x2aac36482c703d2) (w 0x19e405f83410d8a 0x112c45c41258cf6 0x1c0c48e43418c92 0xf141e386ca8e5b))) (q (q (w 0x236e52686f68ec3 0x22e448ec07910fd 0x29364bd880092ff 0x2b7629484b50939) (w 0x197c31dc41f0c75 0x5ac0044d038cb6 0xbbc18f416782ce 0x8a177c219058e)) (q (w 0x165c2de4e198746 0x22fc1c488ba9c4b 0x38a62cb85b69c4f 0x1aa2715c4b50931) (w 0x32bc37447dd8fba 0x38b63168602995f 0x2342353c7dd0d4d 0x21e23eec44d08aa)))) (q (q (q (w 0x211a43cc53f0a82 0x2152468c87709fe 0x17a242ac8e909fe 0x115448f4e2f9bf6) (w 0x1504433491f8392 0x38ce312865a9c63 0x1c4c71ac7c90b25 0x38e61ed84349c6f)) (q (w 0x23aa71dc4931b89 0x21e643c886d0a9a 0x38f641d806b1195 0x1a0c3438a4511e9) (w 0x390634986ea9c7f 0x22723d1c7a31a71 0xf5455c4e438b1e 0x108c31c43dd87ba))) (q (q (w 0x39162df85b68c73 0x2dba723c02b012d 0x183c4444b6f8d02 0x1bac31c86ec9c93) (w 0x138c58581088c73 0x393613081e89c97 0x2f0420e89a50ac1 0x58c2994e4f8982)) (q (w 0x394e1be84669ca3 0x162272ac21f0cb5 0xb1c33d4e578896 0x17043254e5985a6) (w 0x16d41de89da9cb7 0x7a272ec5e30b6e 0x39861408e5f8506 0x10d2731c02d0261))))) (q (q (q (q (w 0x28924d1c4d11346 0x1bba5d7c625175e 0x196a727c6eb1c9e 0x18cc6cc4e658baa) (w 0x399e02681749b33 0x39a6350835b0dd5 0x1baa689c5e11a25 0xf6c2914e6b8c4a)) (q (w 0x39be231837e9cdb 0x169a738c1650a61 0x141d44dad9b5a 0x2b62739c49d179e) (w 0x35fa56cc6fb0c1e 0x2c8c0924e7598ce 0x8dc2fa4b238b2e 0x39e629f88849cef))) (q (q (w 0x39ee1e583bf122d 0x39f60f185eb18b1 0x2273fc04f048d 0xfe40044e818926) (w 0x19ec15281249d07 0x189c2eb837e9d0b 0x3a2629c86ee9d0f 0x1392745c04d02fd)) (q (w 0x1ca42c24e8d85f6 0x13cc37a8541156a 0x2f041b286f28deb 0x163c4988826956b) (w 0x33e60a28cf89263 0x217a747c3c70bd5 0x214a42fc4f109e6 0x13fc4244e9189fe)))) (q (q (q (w 0x19d405f82b69d27 0x28143384675859a 0x3a4446f4a058b4e 0x1fc432448df90be) (w 0x13841e08b169d23 0xf8e3c783e29d2b 0x36f23c7c0fd1105 0x138c33c80b705ee)) (q (w 0x36f659f8d7b090a 0x243268ec3791a39 0x340a74bc3790802 0xf043664d038bc2) (w 0xe0c62a4e9989c2 0xdac1b7887c8707 0x3a6e1e6809098ab 0x225a74eccf50879))) (q (q (w 0x19a44bc8a10896 0x10546c04e9f8092 0x3a86557887a9b03 0x1c42751c0c70271) (w 0xdfa752c78500da 0xf3c09c4ea78d4a 0x1dda2f4c5e90796 0x136c5b4477784ce)) (q (w 0x32462608c9096d3 0x19256ec0bd15b9 0x1a645a940658092 0x2cee2ba8b3a96a7) (w 0x384a536c6fb14d9 0x1be46754ea988b6 0x296637d8a5899d7 0x34e270dc5791c35))))))))) (q (q (q (q (q (q (q (q (w 0x140c5e34d398ae2 0x1f162b987c4978f 0x30fa636c56b18d9 0x15cc61b4c3f878a) (w 0x31862bc8c60986f 0x395a547c3c5151d 0x141474c4e578e06 0x2e863818ba09d33)) (q (w 0x1bd2414c5731051 0x78c68141bd837a 0xe0e1c483828deb 0x2aea49bc6ff126d) (w 0x15cc3d74abb8df2 0x2c463818b108f5f 0x1e825e5c6ff1795 0x1c0c1a047a18ae2))) (q (q (w 0x268e2bb89a28683 0x38fa408c7011021 0x15dc3e84d038d0a 0x43400281108fa3) (w 0x44638187f8821b 0x31b23fcc55b178d 0x1bec2234bc78dfa 0x2e4e2b58b92888f)) (q (w 0x33a2636c5711a7d 0x15b472b4d3f8a0a 0x2f3637f8bcc9c7f 0x2b02588c56d1621) (w 0x15dc5ce4ac18ae6 0x15de2bb871c973b 0x19ea60bc6ff182d 0x5d272bcb3f0d5a)))) (q (q (q (w 0x14c20bac003000a 0x165c5944eab8a72 0x163c2d44b29922e 0x3abe1f98de69d5b) (w 0xff2758c3890b55 0xe2447a4eb3882a 0xea42724eb591ae 0x232430785f49d6f)) (q (w 0x3aee02787069d73 0x10f41c083d30f41 0x3af60e288688f43 0x3afe2db8c230bd5) (w 0x3b0639f87650615 0x3b0e47a85c11201 0x1802762c05d0129 0x174273fc6031cfe))) (q (q (w 0xe1c55c4c1b9836 0x3b2616b86c69d8f 0x18f2765c3f31219 0x1bb2766c6031c2a) (w 0xfdc3834ecf86ce 0xf6c2924ed18006 0x3b561ed85f89da7 0x5da76bc4b709c5)) (q (w 0xf3c0194177816a 0x19e21380669db3 0x3302213c78f1091 0x13823c7c6330d4e) (w 0x12dc3554edb8a4e 0x3b7e34188a29dbb 0x1ae2650c4c11941 0x123c33c4ee18b82))))) (q (q (q (q (w 0x3b962478b0a9dc7 0x2dda773c1650a65 0xfe45a54b7788d6 0x376e6ed86069697) (w 0x1fce52c87f314d9 0x29da353c6a70dd5 0x3ba627184e7077e 0x18e43538d350d51)) (q (w 0x1a7c25d86c89a6b 0xf1c1e286cc9dd7 0x3aae2358eaa9ddb 0x206e37c881b19d5) (w 0x2dbe2908b6f0dbd 0x254c38e87b11032 0x3bc61c488809ddf 0x7a2173c29905cd))) (q (q (w 0x21b2779c311062a 0x1d3473b4ef5827a 0x1ff4336474d84ee 0x1ff614c858f1cee) (w 0x9da77bc5d518b1 0x1b1a3fdc66d0ff6 0x8dc51c4ef98d26 0x3bd60a78ef49473)) (q (w 0xb9277dc6c10dd5 0x163c0fa8e77147e 0x129c5ca4a3f8532 0xecc10985d30816) (w 0x16b42fc86710cda 0x8dc51f82770b52 0x28cc49787510b1e 0xb943ad8a030ebe)))) (q (q (q (w 0x16123afc1f50532 0x36c2798d391352 0x39c06b88528b0b 0x224c11b889e90a7) (w 0x28fe3808c509353 0x213438084ff1579 0x7144164b95840e 0x1c044954efd838e)) (q (w 0x5140a788629dff 0x3c0e09f88669e03 0x213443e80d91155 0x212c06c88989e0b) (w 0x1a443e484b90a6 0x1a44444853906a 0x3c1e1e985f69133 0x221244cc899107d))) (q (q (w 0x37dc37b4f0980d2 0x20ea785c1f51bef 0x117c32f4f099e12 0x377e2478dde9e1b) (w 0x3c3e1e083cb1205 0x3c461de83c51205 0x2dc00483f51d29 0x3b94481867d0b5e)) (q (w 0xdfc67a84c1154a 0x2acc6ef8a6b1e1e 0x209a789c48f0a62 0x39c1744f158df6) (w 0x9dc01d8dca9e2f 0x3c666dd84e29b97 0xbaa716c2411c59 0xb0c0f04f1b852e)))))) (q (q (q (q (q (w 0x3ec0044f1d841a 0x422790c0f11e3f 0x1c00183190622 0x2a6c35088dc9e47) (w 0x66c02f855e9e4b 0x11d46f94f27833e 0x241648288c29be7 0x39da794c21f050d)) (q (w 0x1c1594f2b8c1e 0x24411082869e5b 0x260c2914f2f812a 0x9b413380949e63) (w 0x3cd629c81a09e67 0x332a79bc5470f05 0x113c61e4f398886 0x3cee4aa85aa987b))) (q (q (w 0x1e1279ec2511d99 0x2bca79fc54b0a8e 0x152c79b4af389f6 0x3d063e385929e6f) (w 0x1c4a358c6b10b05 0x186c7a1c3070606 0x3d1e029819a9e8b 0x16a27a4c217012d)) (q (w 0x17ec21e4f4b83ea 0x28c624a8a309e9b 0x227a7c3f51bcd 0x28cc2fa4f5182c2) (w 0x3d5629f85889ea7 0x33b27abc3f31b09 0x31627acc4f709f6 0xfd46b04f5b842e)))) (q (q (q (w 0x3d7e1fa843c9ebb 0x1b1a7b0c14b0e09 0x3d4c78a4f638baa 0x353c37b4f658c1e) (w 0x27b62df89ec9a9f 0x189c7b3c3e90c0d 0x189c1f686069ed3 0x345668a837e9ed7)) (q (w 0x3db633f8b3f0931 0x2dbe4d589bd16dd 0x3d5637d84551ea9 0x1bda7b7c41f1995) (w 0x38c3824f71840e 0x341da877a9ee7 0x104401b84b1013a 0x6c42c385890dbe))) (q (q (w 0x25ec40c818d0316 0x1dc43b587270e32 0xd4c09e854d0662 0x197a01bc6fd0ade) (w 0x44a04ec3cf0792 0x2f944d2418b8186 0x104622e8d36831b 0x2bea258c5411ab5)) (q (w 0xcc43b68727840e 0xb2416686ec9eeb 0x31163408c44859b 0x1bb27bbc4bf0349) (w 0x11a421e4f798d26 0x1bfc7704469921a 0x3dee2a08c509dc3 0x322a7bec58d1ced))))) (q (q (q (q (w 0xecc2e94f7f8702 0xdfa7c0c5a90b5a 0x3e0e32e89dd0846 0x3e1618381ed05c9) (w 0x3d827c3c1af05d5 0x7cc0f6870b028e 0xcbc7058f8706a2 0x1bdc38d8763160a)) (q (w 0x3e2618389fa9ec3 0x16a27b9c0dd1ee5 0x13ec2c14f8b8b2a 0x236e11b88da9f1b) (w 0x3e3e38587470b21 0x283a7c8c63106fd 0x165c19e4f938d3e 0x3e5e3098e769f2b))) (q (q (w 0x7842c886870cd9 0x26943764f998f8e 0x1cc036870e9f37 0x3e7e11782769f3b) (w 0x1bb27d0c0bf0565 0xedc2e84fa38d32 0x95c12d864d0c96 0x3e96312865c8ba3)) (q (w 0x3e0a7d3c84b1105 0x3e740f04f838976 0x14fc0a78b6e9f53 0x182c0258de69f57) (w 0x3ebe1f98cd71f5b 0x265e0a789971f55 0x3eae12e82670c0d 0x197432f863518c9)))) (q (q (q (w 0x39be2308e6e8c6b 0x8dc19746358c6a 0xe1422484349f63 0xf963c8878507ca) (w 0x10d616982cf0dd5 0x14e47d9c3490de5 0x3ede07780089f6b 0x3be47bc83cb1781)) (q (w 0xf2c3644fb99366 0x3eee63f86a10bce 0x293a7dec59717f1 0x1fb43114fbf88c6) (w 0x3f061df85ba8fdb 0x1b3231cc6a10c71 0x3f0e18b85db0a1a 0x163c57d8a3d0bf1))) (q (q (w 0x32ae1578caa9f8b 0x2e1a51bc3db146d 0x2b942fb4b87951e 0x3f261878ea29f8f) (w 0x22f27e5c3c90261 0x3f3e4648fcd8f6a 0x16ea151caff0545 0x1c643cd4aff8702)) (q (w 0x3f4e2ec8f0c9fa3 0x386a7eac07911ad 0x29c1514fd788d6 0x3f661c489fe8547) (w 0x3f6e1bf85e50d99 0x3f7613582631cc9 0x21127efc0691081 0x112c4204fe180d2))))))) (q (q (q (q (q (q (w 0x2ac23eec7dd1072 0xf2c2884841827e 0x2ac636486c70976 0x197a5c0c53f1701) (w 0x3f8e22f85e10506 0x3f9642880791091 0x213a6b8cd7110f5 0x36c4244a6194c2)) (q (w 0x388a7f3c4c91096 0x25c441b4e238482 0x3fa603c885092e3 0x234e46980791119) (w 0x1a847f5c3190d91 0x3fbe0738aae9fdb 0x21fc7f8c069106d 0x3fd634988169fe7))) (q (q (w 0x14827b3c62b1ecd 0x18027fbc7b1099a 0x1fd43274ff999aa 0x101c0398ea48feb) (w 0x1484291847b0946 0x314455e89bd076a 0x3a9609f854115f6 0x2af44a98ff70e65)) (q (w 0x21062a088409fef 0x1ccc3d3851909a5 0x32a27fdc953157a 0x13140684ca98b7e) (w 0x14fc41d4ffd815e 0x39e44484fff908a 0x400638287e69cf3 0x1c12801c9f10d99)))) (q (q (q (w 0x10bc291851f0152 0x20ea802c07700e2 0x53c7fb500780d2 0x40260348ffe9fef) (w 0x22a6454807910f9 0x2c0a805c0691069 0x514435500d851a 0x85c32d500f9196)) (q (w 0x404e5f28db8a023 0x226a80ac5d50d99 0x187a46cc8d901ce 0x187e36d86df081e) (w 0x242762c2811d89 0x101c291501780be 0x2bec62889bd2033 0x7fc70c501b8a7a))) (q (q (w 0x68270cc02501f2 0x140bf501d80ba 0x117c762501f8006 0x408602880089d8b) (w 0x672811c02d0121 0xd9480e502580be 0x10a46c78e8aa03b 0x40a6064819ca04f)) (q (w 0x282c47c502b8aa6 0x3e2e3a38f8a9417 0x3272816c5d90cbd 0xd947204c9d8626) (w 0xa0c7e9502f8c5a 0x35dc06f87329fa7 0x3c32818c0731f3a 0x242819c2830bc6))))) (q (q (q (q (w 0x18a4137503580a6 0x68281bc05d0482 0xa645815027a04e 0x40e625d81309607) (w 0x14827c6c4491f19 0x1b225bfc52316fe 0x3ac281dc3190d2e 0x1a047f54eb183ea)) (q (w 0xc6c2ee86c69fd7 0x40fe1b181e8a07b 0x324099504186ca 0x2d72822c50b2087) (w 0x11d433850478c4e 0x14ec3c250498532 0x41361408842a097 0x413e1b482690339))) (q (q (w 0x19e433d80bf12d5 0x5440a9870ea0a3 0xe04644872ca0a7 0xdfc3158ff89913) (w 0x3f6e66d8fdaa0ab 0xc3282bc35f03d1 0x11ac29a49ad935a 0x11be237877a8a6b)) (q (w 0x6bc388901b0f09 0x41660368073035a 0xab445382371635 0x3b1c26a42ad851a) (w 0x171c5f74b1b89a6 0x14ec40487851d8f 0x1ed455e90310e22 0x1b458d81ad01be)))) (q (q (q (w 0x1c7440784f100e6 0x4062818c8251336 0x14f455e85830356 0x2bec3dc89bd2062) (w 0x21a280cc4f10e3a 0x8dc59c5031837e 0x416e2a088689673 0x142c6388a0f208d)) (q (w 0x411e18b85d50d9a 0x41760a683df0a49 0x88c82fc25d03d1 0x418e0df8866a0c3) (w 0x23b2832c1f51d59 0x221a833c8cf186e 0x1a441f506980f2 0x6fc0e1882ea0d7))) (q (q (w 0x41be1008ebea0db 0x22e04580850851 0x36868368da11061 0x2962836c1bf0fed) (w 0x163c73b50719032 0x222a83ac86f20e7 0x7044274fdf9fbe 0x13cc06c8ffaa0ef)) (q (w 0x7040df88469ff7 0x21240e28862a0f3 0x387c39941c5a0f2 0x235270fc0d900f2) (w 0x3bfa83cc85109fe 0x223c440888b0896 0x41f627f88b4a0f7 0x20ba83fc3111a89)))))) (q (q (q (q (q (w 0x20be77e88470392 0x2fb2058c0b1019d 0x2132423cd6504c2 0x153446b4efda0fa) (w 0x402473c507d90d6 0x41e4225885aa013 0x212242dc5870b12 0x20b2840c1c30392)) (q (w 0x20b684088310382 0x33a840c0791171 0x420e0cd81a10986 0x2094399899b16f9) (w 0x1e44664b7d81b2 0x2af429c8b7ca10b 0x1d525bec4f30382 0x189473f5087895a))) (q (q (w 0x422e225892aa113 0x1ab24b0cce112c1 0x105c02846ad99c2 0x3bf483688d0a11b) (w 0x41b669684e491a3 0x1a441d814f1069 0xdf4289508f8362 0x424e0b1852ea123)) (q (w 0x21da84ac4370a5d 0xde45a8901006e 0x161c2c5844b20f9 0x41b61cf906c9203) (w 0x2d6c5e88f5d1311 0x3334696893b1d1e 0x36a27aecebf073e 0xe7c27250979a4e)))) (q (q (q (w 0x426e122860aa133 0x1a4c4d98b690cf1 0x139c1df8512a13b 0x170449a509f89c6) (w 0x38c671888aca143 0x3b5e5158ed70d51 0x2c4438e86d31d21 0x3a4622585c1126e)) (q (w 0x421a851c27b03c1 0x24dc407844f08a6 0x170438e8eff157a 0x162c2bb87b8a10f) (w 0x170450d45778896 0xddc30d81109437 0x1a2c18587670e86 0x203c49189350d12))) (q (q (w 0x1c743f885c1187a 0x1fd62e087f4a14b 0x429e45788db11d9 0x42a61a982371a9d) (w 0x21b213fc27f0f79 0x287a3dec7f71222 0x8dc5234a1f8b1e 0x2072855c3d3148f)) (q (w 0x2e3461950ad8c1e 0x22aa857c37d07da 0x24da426c84d09e6 0x13438350b18d06) (w 0x2e565ca88b4a167 0xca85ac16d1bbd 0x42de04780950792 0x19a76cc2291db1))))) (q (q (q (q (w 0xb647fe406784da 0x3f9e16d8fe69ffb 0x12c271cc5731c71 0x15d482e44b18ad2) (w 0x30f637d8c3ca0bb 0x396a579c56d15e5 0x15a47aa4e5b8dfe 0x3e363808f8c9eab)) (q (w 0x286a81bc281206d 0x79c3c74a1b8dfe 0x15e62bc899e8f1f 0x25f2490c7011241) (w 0x15ac2c2456f8ade 0x7760ee85d08ad7 0x21022c2c6fd1701 0x15a43d145d18ad2))) (q (q (w 0x210637e8abc8f47 0x4012358c7010d61 0x15c458d497d8ae6 0x267e6658b5e8ae3) (w 0x3a924cbc569132d 0x1c045794b1b8ad2 0x2d7e2b68f8c95e7 0x39b25c0c35d206d)) (q (w 0xf146424e6d8ae6 0x2b7e37d8ade990b 0x161231ac2810c69 0x6fc2e845698ad2) (w 0x174660690ae8b0b 0x265a2b9c57316fd 0x15b41f249978dfa 0xab62ba82ac87cb)))) (q (q (q (w 0x394a2b6c1bf1635 0x41d4438457586f6 0x5144384b1b90ea 0x26f45018b8296ff) (w 0x394e2df86609707 0x17e2752cef1110d 0xabc7334ef18cd2 0x3e3633f85310a5a)) (q (w 0x3cac4b289631c6d 0x9ac7664e378c1e 0x22ae27888aaa00b 0xc214fc001053d) (w 0x13c4470409d813a 0x40de84388f491c3 0x17da83ac78b0721 0x2dc46ad50af8a36))) (q (q (w 0x2dc63b587a90662 0x3d72834d0691199 0x33346f0906d043a 0x41b6247852c9ebb) (w 0xdfa589c3531625 0x13a45d54c1d983a 0x3e345528b409757 0x8dc5824f8d891e)) (q (w 0x42ee45588b4a173 0x150471f89811cd9 0x70c2b250bd828a 0x19f425e909e8387) (w 0x124c67f82af0202 0x430608089b4a17f 0x812861d07710fd 0x42c446250c58436)))))))) (q (q (q (q (q (q (q (w 0x72441b50b19192 0x22fc85888c2a18f 0x20da864c8df2163 0x3f3481b50cb88aa) (w 0x41ec5be88509f9b 0x422c29c853307ea 0x22ec1b788df157a 0x237c33188c31f9a)) (q (w 0x387c7f44b7da192 0x5b40b1870720f6 0x3f3445d8b7d009a 0x4324331836b1186) (w 0x14e455e4b7d91be 0x81270fc4950a62 0x258435682fd03ca 0x1ab449489008d5b))) (q (q (w 0x166470f80b502be 0xabc24a867d0cfe 0x230c7e68b7d0012 0x1ab646f90c90cc6) (w 0x1ab6356836f2185 0x42c4480c4ff109d 0x258634185689253 0x14c4296804d0011)) (q (w 0x3f3429c848f217e 0x24a433188c3157a 0x130433e46ad8d5a 0x3ba42b382f71253) (w 0xdbc86186ac85ef 0x13c21e46ad9202 0x1ae40f58c7c96fb 0x17044e886830cde)))) (q (q (q (w 0x203c45f88c9118a 0x1f3457d8a030e3a 0xe0423588c3104a 0x22ec07e84e509c6) (w 0x1ab485884e909e2 0x23041168ca298fb 0x183430782770b52 0x24bc4b281ef04fa)) (q (w 0x3c5485289df0ea2 0x45445f88c90b82 0x33920f7c6ad05b6 0x7bc461496582c6) (w 0x7dc0a8870483df 0x30f44e88521135e 0x254c4ef892f0f62 0x170478a80350a7e))) (q (q (w 0x23244538009117a 0x33fc27d84f7117e 0x123c272838108d6 0x13c445d80fd09c6) (w 0xdac63e81ef09d2 0x10ea0f7c8c30d5a 0x137c4d286ad88ba 0x31f61fa85370a66)) (q (w 0x6fc434815d1ea1 0x1bc20b3c16710fe 0x15b44784ca38c1a 0x15b6443886f11c6) (w 0x387e1ca898d06fd 0x1d2645c85390e91 0x25fa2bbc577157a 0x20dc57c88bd18fa))))) (q (q (q (q (w 0x21fc2e084ff04fe 0x34c45f88a7109e 0x221c57c88e284ff 0x9fc0854c7d915e) (w 0x1c1b581ef06de 0x2be42bb88bc84ff 0x15de27888a710fe 0x14cc23585390f75)) (q (w 0x15dc45d47bb8a6e 0x34c13f80f501fa 0x114c82540f586d6 0x162c2c3871104ff) (w 0x3cba06ac4ff01aa 0x21a40e98053203a 0x161c22185390a82 0x9d458245778b16))) (q (q (w 0x33b482c89d10146 0x15dc27884f709f6 0x1e403980d5109e 0x406c3dc87cd106e) (w 0x2be438e882500d2 0x229c43f88bd029e 0x40722bbc035117e 0x3cbc0168f519782)) (q (w 0xdbc2bb4fcd8122 0x1d222bbc1ef06d6 0x25fa3a4cabd2116 0x138c27284831c3e) (w 0x1d2427484f11176 0x7bc07a836f0aee 0x2f04814837e81eb 0x14c7e6845d08b2)))) (q (q (q (w 0x21fc0df886912fe 0x286c41b836f2186 0x6ec45f871d0fe2 0x1d26863884e8aef) (w 0x3d60f7857701e9 0x13c47fb827f0b15 0x1c44000872101d6 0x1ee4039806d01aa)) (q (w 0x53c57c871d2036 0xfcc52388c081ab 0x421c29c853307a6 0x28f438e87b90b0e) (w 0x3f44da40eb95f6 0x13c427f88bb109e 0x3ac4bf427f89d2 0x21fc06a88bd04fe))) (q (q (w 0x229c36882db06de 0x67a075c0090136 0xb45e0901d207e 0xd940cd45778056) (w 0xc3c18981e900ba 0x21a40618577025e 0x387443f80ef037e 0x3ac0dd836f2186)) (q (w 0xdac0f788bf0012 0x74c09740eb81ea 0x336446040f58186 0x110c45c8b310876) (w 0x170477f90872116 0x305a390c8250f9a 0x14842bd86490bde 0x13ec27b85c10a4a)))))) (q (q (q (q (q (w 0x23142c78942936b 0x16344da88bd091e 0x138c1c0846b0b4e 0x22ec42780fd09ca) (w 0x1c8427484f109fe 0x20943f887b10f9a 0x1704368871d12a6 0x4ec026804b117e)) (q (w 0x21fc0ab88688e43 0x35604d80d50a82 0x24946c290ab1181 0x14e445c80d5117a) (w 0x1b4455e90872116 0x35657d8a3d017a 0x13a427884e31175 0x2d405e80d51287))) (q (q (w 0x229c16d87210012 0x2f0437840d5917e 0x2447978263005a 0x396c221860d012a) (w 0x1bc638e87f10fea 0x1bc413e827b1d81 0x24d449b82c30d02 0x20dc08a85c105b6)) (q (w 0x22fc38e87f11436 0x22ec5bb85208de3 0x1bc427484f10afa 0x21a40dd89530f62) (w 0x21a40b188bd037e 0xdbc861887f037e 0x1bc606a813b008a 0x5e407a90c505f9)))) (q (q (q (w 0x2d405d836f2186 0x26d6818887e8e43 0x20da523c16902be 0x1fc417f8a1b0e42) (w 0x250c523871d126a 0x1bc400480b5017a 0x35645f85c101aa 0x1bc657a90c50125)) (q (w 0x7bc1b580d501d5 0x234442440d59186 0x2152075c0d301fa 0x3f44248efd1222) (w 0x163c19641ef81a6 0x11ac247885910ba 0x14cc29883d307f2 0x212477e85590e66))) (q (q (w 0x1c6406980fd01d6 0x2bec5018a3d12a6 0x34c3998426865b 0x1c86242867c884f) (w 0x26d242ad05b1179 0xb2c0dd836f1e8e 0x134a15bc2b70592 0x14c242ec4f1139e)) (q (w 0x3d440f448d18ab2 0x22f476988b8939f 0x74c8114a479182 0x336601e878c96ef) (w 0x2eea769c2cb0345 0x2eac2904efd814a 0x2eae4a987b1157a 0x231a7a3c73301a6))))) (q (q (q (q (w 0x12cc75b40d581aa 0x1dea75bc49d06f6 0x31b407280df070e 0x24c44604f519a72) (w 0x22327e6c8bf118a 0x3d444404fe9a032 0x10fc8348f51986e 0x23c2814cc6d0702)) (q (w 0x110c1b790291fd2 0x2af477f853b0a7a 0x1e9c01a88bb09e2 0x1ed44644fe992a6) (w 0x229c57c887ea053 0x412e0698105206f 0x1e42fc8ae51171 0x230443f82370b1e))) (q (q (w 0x28f41b7905b914e 0x231477f844315f6 0x4140f7507b917e 0x429622f883683df) (w 0x231443f905b00d2 0x117c8048a3ea157 0x1fbe3f790098886 0x42ae57d8a3d2155)) (q (w 0x31f4443829d20b1 0x42ac85388af11e2 0xea43f786ed0692 0x12d41b7837b06fa) (w 0x250c272849d096e 0x13fc27b84fb03de 0x1c647f4907b09d2 0xdac06a800712a6)))) (q (q (q (w 0x31f664a908891e3 0x15b243ac8ff10ea 0x31b47a88eb518fa 0x110c1b78b3110ea) (w 0x14e429d85410a7a 0x1ed455e8eff0f4e 0x13c42cd803512a6 0x3adc6e2456d9176)) (q (w 0x110c598904b10eb 0x2cc263ec0071dfe 0x12d41b78a252012 0x250c43a849d096e) (w 0x1c6463e84ff03de 0x15b400380d512a6 0x15b606a836b11e2 0x2ae2478c0d3206d))) (q (q (w 0x135426983af0022 0x40644484c7d9176 0x2304156887e9d6f 0x402680c88889fd3) (w 0x1c144028ec7135d 0x315662a80e501be 0x3b1e47d8b391121 0x2c141a4851b1491)) (q (w 0x292629c823711b6 0x1c6c62a8ec72012 0x1ed457d8a3d0dee 0x14f429d8825122a) (w 0x31561b784f1157a 0x22bc4768b39110d 0xdbc7b6828d18aa 0x2af477f853d18fa))))))) (q (q (q (q (q (q (w 0x1bdc27887a70e36 0xd400388bb12a6 0x2922804c5990cc6 0x249c1bf4a49851a) (w 0x249c6ff88a8924f 0x292444c48a9916e 0x7a410f828305fa 0x196432f863315ea)) (q (w 0x40a45fc89271bf6 0x3bfc47884431152 0x166406a87b5157a 0x2992454cafb147a) (w 0x14fc524cbab029e 0x2be4051905894cb 0x1bdc38d8ec71122 0x3b1e6ff892695eb))) (q (q (w 0x2b04221814f1102 0x397a81bcc511756 0x2f8c32f8e170c66 0x25a44938dfb1bfe) (w 0x1e5c81b857b1c72 0x13a4272838112a6 0x249c0298b768af7 0x21c442c889912d2)) (q (w 0x299457a8bf90af6 0x139423588a70962 0x13dc27d81ef1286 0x36f445484e909fe) (w 0x254c38c87b106de 0xdac2b690090b32 0x7bc5244a6581aa 0x13fc29f89530e32)))) (q (q (q (w 0x229c3da84f11176 0xdbc75b4a4986d6 0x22445988fd496ef 0xdbc77f84431bff) (w 0x25a41b78dfe9c2f 0x7bc4a184e5090a 0x385c27484ff11c2 0x299406a89530e32)) (q (w 0x2386524836b0ada 0x110c5128acf12dd 0x2af477f89150a72 0x25a45be4a49904a) (w 0x2f8c1d483f70c0e 0x7bc4a184e5090a 0x13a427884ff1176 0x18944a98a490e32))) (q (q (w 0x15b453280d511c2 0x4174440456d86d6 0x11d461b90671ea2 0x276449348d391a6) (w 0x234c83448e19092 0x2312469c8bb0e0e 0xdbc532c8bf20b6 0x1c743dc858b0886)) (q (w 0x2b3e1b58afb147a 0x22344448a011705 0x2bd429f8bab029e 0x2384004488d95f6) (w 0x31445d58443029e 0xdfc243800891c3 0x238647085391892 0x4c409a81d313e1))))) (q (q (q (q (w 0x18cc32f80b31636 0xf0c24e8fe50c1a 0x30fc6748be31bf6 0x223447084e506f6) (w 0x250c23584b106de 0x13dc27d88bb03de 0x2b3c27484f109fe 0x1c643d88a3d114e)) (q (w 0x15b406a895315f6 0x2ddc47a488d86d6 0xe2480c888091c3 0x1d1421f87d5177a) (w 0x1a0426883ad0702 0x2cfc33d846b124e 0x238400482af0cfe 0x35431f88bb06de))) (q (q (w 0x162c22186630b32 0x1ee42c3853b0a7a 0x203c4a987a70f6a 0x2b3e2b6888d0e3a) (w 0x2c6e00484931681 0x2c6c4938e811559 0x2b3c1b78dbd11e2 0x15b406a858b0886)) (q (w 0x1c743dc888d0b32 0x33fc0044acf86d6 0x2b3c27484f11176 0x3ad2446c88d0ada) (w 0x23fc6368381087e 0x24ac3da87a70886 0x1e3a47fc4f112a6 0x2b3e8448a1d04be)))) (q (q (q (w 0x149445b814f1121 0xdbc66b83d31586 0x1ec40f7894308d6 0x23fc45d89530e32) (w 0x40a427f859b159e 0xdac2b6859b159e 0x238247fc0d5111a 0x13c452484f10f6a)) (q (w 0x223406a88bb0cc6 0x115c53348e191fe 0x371448d85070c4e 0x124c67f8101217e) (w 0x223447f800911c2 0x2c322b6c56d01aa 0x115c493488d87a6 0xf4c38348e186fa))) (q (q (w 0x15b62b688bc91ff 0x2c3650e825f2111 0x2c6e35b8c350db9 0x23025bbc3811a75) (w 0x27ac51e8a1f943e 0x209457d8a490a72 0x292645f88c5157a 0x220c6c6e70319)) (q (w 0x13441fc88bb0922 0x321c2c785a11182 0x14e4298853308d6 0x203c3418abd0d6e) (w 0x16864a987a70e3a 0x1804299860d1421 0x321c2c788c107f2 0x2407e894308d6)))))) (q (q (q (q (q (w 0x13fc13f88bb109e 0x1a0c2cd85a109e2 0x231438e88191192 0x3a0c29b45a1917e) (w 0x13a427888bb2182 0x16862d0856c9423 0x15b25c1c9db0409 0x292606a85a11492)) (q (w 0x387c1d4860d17c5 0x250c2728e770906 0x2304004832d0b1e 0x28f445f88a7118a) (w 0x3542cd8acf15f6 0x22ec1b784e92182 0x168452484ff09e2 0x3aa196c56d06d6))) (q (q (w 0x13fc29889430ab2 0x23122d0c4f11176 0x10fa50fc8bf143e 0xf0c09a4a49941e) (w 0x36c445c4c35877e 0x254c3d384d11c4e 0x22e2674c8bb09e2 0x123c6744cff9c4e)) (q (w 0x14c4299846b092a 0x2d02674c56d065a 0x41407585990aa6 0x22ec24784e31422) (w 0x13a427884ff0e32 0xcb41b58abd12a6 0x3ae67485390ada 0x123c27181050b41)))) (q (q (q (w 0x1c6427484f11176 0x33a429c8953157a 0x15b419680eb06d6 0xcb604a860881d7) (w 0x16862f18a9907a1 0x22ea2f1ca0f0871 0x13c427f894303de 0x21d41b787ee9423)) (q (w 0x12740f7837b06fa 0x13fc50888bb017a 0x254c38c8fcf09e2 0x1fbe07580d506d6) (w 0x5c60b881730011 0x2a66464854d10d1 0x37fe0b18ce9957a 0x33a6004815f19d1))) (q (q (w 0x42a44344dff9bfe 0x4ec45388c91182 0x22ec860800902c6 0x5c46ff84e909e2) (w 0x3aa0b8c0eb0fde 0x1fbe0b8859b142e 0x37fe17f8b8305f9 0x250c05e836f02fd)) (q (w 0x3ac3f78fcf1b46 0x285c67447ef86d6 0x43040044ce98b36 0x33a427484f11176) (w 0x3ac0b887ef142e 0x23c443a41718b36 0x110c0758e8b087a 0x22f41b5836f1256))))) (q (q (q (q (w 0x22f429d88d28fdf 0x1e9c3d8840d0fde 0x3a2c4a98abd1256 0x1fbe075836b06de) (w 0x29e422f90ab1265 0x13fc09d842710ea 0xdbc0bf84f11176 0xdac06a80eb0fde)) (q (w 0x231441488b88fdf 0x28f45324829917e 0x250c495844315f6 0x3ac3f780b5017a) (w 0x166c567836b06de 0x1fbe1b580d502e2 0x14b42358cff09a1 0x240268a7911a7))) (q (q (w 0x254c3d385391176 0x3ac55e892b0886 0x8dc7e248f18fde 0x22fc45388c51182) (w 0x2af429c8d8507a6 0x23c61b587ef11e2 0x2312499cc350755 0x230445f88a720e6)) (q (w 0x2bec61aca3d14cb 0x2b2c2418bb10c1a 0xd9a674cc491b3a 0x12f43768e17859e) (w 0x2e0c319909f05fa 0x57c8608bc91236 0x33a405d80b5017a 0x24ac29c84431892)))) (q (q (q (w 0x23c41b580eb157a 0x23c606a81710fde 0x120c5d8860d14c9 0x2bec2718a3d0a52) (w 0x13fc45d836f084e 0x4ec47884e909e2 0x5c43f7836b01d6 0x166c0b8836b159e)) (q (w 0x42e4476417181aa 0xa3463e8c55115e 0x198c0048f6d006a 0x266c09d901b0b32) (w 0x13c441288bd1256 0x2f433f44279176 0x166421387ef8176 0x109e1b5817101d6))) (q (q (w 0x40a45f8836f1151 0x109c0b8836b117a 0x2bd445b48a98b32 0xf0c60a889891db) (w 0x229c493857b1fca 0x23b45fc896914f2 0xdbc0bc817f008a 0x12145d584e50a7e)) (q (w 0x252c50881ef08d6 0x3ac09d80d50dee 0x5c445e84270b32 0x13dc27f84e906d6) (w 0x3ac3f788a909f6 0x234a0f7c59902e2 0x14e4004804d2166 0x13c44128abd1336)))))))))) (q (q (q (q (q (q (w 0x109e07581ef1176 0x3ba407e89011579 0x14b47c685390aaa 0x2adc004804d02c6) (w 0x1fbc213848f06de 0x3ac0b8859903de 0x207c2218dfe83df 0x389c61c44279256)) (q (w 0x266c29c907d0a5a 0x22ec2788825157a 0xbdc296457b9da2 0x1894313857b091e) (w 0x13402581630c0e 0x7bc06a80eb0012 0x109a0f7c56d02e2 0x2f433e89430d02))) (q (q (w 0x3540f780bb016a 0x22f2075c17101d6 0xf0c1d541719052 0x5c422f843f0122) (w 0x6ec70e89b500a6 0x13c407580d506de 0x378a0f7c0091176 0x117c21f83ab077e)) (q (w 0x3bc06184f102e2 0x430c70e89b51176 0x6ec06a81ef06de 0x398470e41ef81d6) (w 0xc3c15b82fc85ef 0x25437882f706d6 0x2443a805308be 0x3f44da8e1d0376)))) (q (q (q (w 0x2322213c36f2186 0xd2446288bd12c2 0x26d470e81bb1e4e 0xc4c28389ce8adb) (w 0x15dc07a8131061e 0x27642b680c301fa 0x26d40f784270186 0x3541b790c31c3a)) (q (w 0x4c20f7c0eb0376 0xeac1df83c3015e 0x117c859843f0012 0x2174278817101a6) (w 0x387486181bb1176 0x29e20b8c8251336 0x3874004887508be 0x3c321e1d0c301fa))) (q (q (w 0xc3c1898e2f05ee 0x371422f8b8305fa 0x3f41e180bb017a 0xdbc8618e1d02e2) (w 0x5c607580d503de 0x198c45e901910fd 0x37120f7c8bf1176 0x14841e9846b1ae6)) (q (w 0x3cd21e1c53f15c6 0x11ac6a785210692 0x3fa4460867f046e 0x53c57d89bd0b32) (w 0x117c598442790fe 0x14e41e9894e8adb 0x371423585210a4a 0xf0c46484270ada))))) (q (q (q (q (w 0x229c45e887f029e 0x109e0298afb137a 0x25ba2bbc45f1d8d 0x109a2bdc9271bf6) (w 0x35400481ef01fa 0x26d470e90c30376 0x10e2213c0eb06de 0x33fc0a7845f194a)) (q (w 0xe0445388bd10fe 0x124c45d84f109a2 0x3bc06180c108d6 0x266c4de8427055e) (w 0x26d41b5882515f6 0x3541b790c31c3a 0x291a213c17101d6 0x3fa42bb867f08d6))) (q (q (w 0x181a2bbc8bd0b32 0x23243fc85770c4a 0x3f406a88bd0786 0x24745804b03de) (w 0x26d470e90c30276 0x3ac0b38afb137a 0xf0e17f8a5483df 0xf0c17e90c5025d)) (q (w 0x2d405780bd1286 0x1c7440781ef0176 0x5c4213836f2186 0x3392057c0eb0376) (w 0x141c48d817187de 0x117c1fa843883df 0x206a1e1c38119fe 0x171c1858f3f069a)))) (q (q (q (w 0x1a0c55d86b7042a 0x2322185c71d101e 0x1c443b2830b11a2 0x135463080e50e12) (w 0x22ec24d84f10786 0x2314412899b006a 0xc3c17b430b914e 0x81471782fd0cbe)) (q (w 0x7bc2728c9d12d2 0xb6c43f830b01fa 0x40ac45f811501aa 0x26d40dd90c300a6) (w 0x3874004836b056e 0x7be07580af06de 0x166c2ac8acf143d 0x21c0428b1a840b))) (q (q (w 0x31340cf819d0692 0x2aec17f80f5005a 0x28f410288c90d06 0x2bec407881913d6) (w 0x231413f871d104a 0x30c0778e1d0376 0xdac1b789b52186 0x35407580af03de)) (q (w 0xfe42cc8b40810b 0x7be29885370ab2 0x20944cd83c309a1 0x123c45d84f11176) (w 0x14c81581ef08d6 0x26d470e90c30376 0xabc0778c3083df 0x2140f78009092a)))))) (q (q (q (q (q (w 0xdbc4da90c301aa 0x22042c0eb015e 0x2140f7c16302be 0x3ac057836f136a) (w 0x2be552855e810b 0x3ae43481c7106d 0x347a0e3c47908dd 0x21446342058702)) (q (w 0xade22f8f5e84ff 0x3b3a17bc2931bdd 0xe8c2cd430b995e 0xc1f98a1919ae) (w 0x374424e8a508787 0x1a643904427800a 0xabc249867e88df 0x1bc61f7852c8aef))) (q (q (w 0x14237bc4b90261 0xf041d4472182c2 0x1bc63788aca8753 0x1d9656583f90a59) (w 0x3e9a414cd270b39 0x34c570485d9fce 0x276c00c82009133 0x22a62eb85bb07a2)) (q (w 0x2a2a469c4171719 0x3fc68748ed9942 0x10f4001840091e3 0x253e41080089203) (w 0x30124b0d00f0665 0x37a4481496982da 0x21944f48892939f 0x17546374a11913e)))) (q (q (q (w 0x16dc10b86f4943f 0x110237acef70baa 0x165c6df4a558802 0x2de45044ab7962e) (w 0x4dc16880d095eb 0x298444a4b1b8262 0x235c73688ea96f3 0x105c1fd48eb91f6)) (q (w 0x2b6e56d8e6c9707 0x2eae37c86fb11f9 0x2fe6103814f0a41 0x11ac602c9110f56) (w 0x13fc49a4c1581a6 0x81c5bc88c7109e 0x41e40e48abc9873 0x20e6103883910a2))) (q (q (w 0x216422681c918a1 0x3d1a62ac207107e 0xd4c7984c7d829e 0x32861ed8207028a) (w 0x17dc736832b14b1 0x1c7451987b11032 0x183c37d8f1512a6 0x81c55e4ca5840e)) (q (w 0xf6c57b8e6c99d3 0x3bba57bc7db0f52 0x36fa687c207201a 0x2bec2358a3d1baa) (w 0x35ce0a28d0e9a4f 0x37461bc837b0abd 0x3ec42fc8b6b0a3d 0x1ea43b583db046e))))) (q (q (q (w 0x2cba3b5c2070fb6 0x349c56147a98d2e 0x8dc1b78207064a 0x23c445e88c107b6) (w 0x2ada3edc8b91536 0x9e47854ab791e2 0x181c32e88bf045a 0x157c20e8423184a)) (q (w 0x225455b84b514fe 0x2a6c6e8832506de 0x1f6e46487db040e 0x21fc460814f15b5) (w 0x1f6c29c88bd1172 0x2ba55bc2071536 0x2be61285970846 0x2fe256dc62903d1))) (w 0x14e457d89bd1972 0x21fc10380af1ba2 0x1f6e55b8a9b0fb6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(27,623996740063539188493866762271),(35,6494024117452704669832),(50,111611974123661),(51,130302598029450),(66,74961887142613322904313950),(69,71334740848004539675189385),(78,8892123369431062618246),(86,534854176828936409132123234440),(87,76171292811814381706494158),(88,954862089062776981),(98,64383048328715367900954771),(106,74962256289190918019350622),(117,10470162465),(122,55616380669045303061651592),(134,963870386419859607),(136,1657386792527913033),(146,9187577560622870315190),(179,102814740168737),(183,990912328102273183),(184,8080597252170094690443),(186,837756402579759239),(187,8043492070650799120522),(188,981886983952629915),(189,986375739971616902),(197,529893348768813499840763961478),(198,9335137990317962666160),(222,38991215381850356149624857),(225,12987016786332369543185),(226,86871888822305),(227,34759827421229969580310534),(238,911232676960712175905661231149),(240,222104838832168),(247,120407060603014),(248,13208413748962376736809),(258,132505043869767),(259,95),(263,891425031574052344718489616454),(319,9150620989088540393566),(324,16107577488),(325,8154447284910453022918),(335,17531416866987303042629638),(337,34456525915544701768908806),(342,73448995856134409284182047),(347,1085487920612253835),(358,139102986346675),(371,11437499272096421175318),(375,136351858450599),(376,837771247530205330),(377,9187573055923731357912),(379,284757341052438048398643445770),(389,9335151500564874297500),(400,136351858475160),(401,120410080493651),(406,7674773372954173751436),(414,9335174031210683580598),(416,1657437920154189928),(443,220457719136328),(449,297137346941367964621597106216),(468,1049465170840576134),(481,8929282597998271348871),(494,27506272503543844001349638),(497,262466865186226001313681178634),(498,8276050094276458821431119690956810),(520,113812943544455),(531,8929206034605582499975),(538,139104060121269),(547,13577366650333038239821),(564,1080985420496978064),(567,1139544310817661106),(575,34458149440711615975153682),(600,1558295504352665629),(622,73752592532275843088703636),(661,119311240364231),(666,990912328102002771),(689,138553297944732),(690,12987016786332369551377),(692,68727262109756),(693,284754017687187878264692801561),(694,1085496716705276043),(695,38689020788883260604366870),(696,6936839127603273488371326264623110),(697,856689267197407851383156326406),(698,117112015798416),(699,1094498968694874259),(700,26599578080272879938953242),(701,5132063720829809803317181830267030),(706,4722776358816328163350),(720,4888595568657767060404891605606545),(744,76171255918323485374070989),(753,1085484072322023622),(756,614088687900872197106937569428),(772,13825720464),(783,63140926257732844179407098236942032968),(784,37480722275689318188646444),(791,8670987640872774353051),(794,1121528812594897041),(796,76473745650166568704188588),(797,1135037413930442924),(819,940873120095320660024565923891),(826,134704335896755),(851,9335169527061367193780),(854,932356187030601873),(856,7708187196958688130282974318657616),(888,8634067138824709456011),(890,76171514199766513923932342),(891,65289853522512868277403784),(898,213856219643910),(899,1035945575932575878),(900,216055242899462),(901,213308745809960),(902,34456525915544702910005266),(903,222652312666118),(904,224851335921670),(905,224853617901608),(906,1896072624640409638),(907,1400676665629884486),(908,3514655),(909,3547451),(910,27717009502),(912,7453326872378002735243),(913,3547417),(915,3408000),(916,2892063),(918,1657386792527921231),(920,1121530462063755417),(921,4722789838828884672534),(926,3318049),(927,216057524879400),(928,218256548134952),(929,220455571390504),(930,216059672625224),(931,3187043),(932,10201727009),(934,32644945174211963858010150),(936,3481903),(937,3547439),(938,62476312257366017395436919340032163912),(940,3088695),(942,3449143),(943,297140370178357800864439533623),(944,1121530461661241528),(945,3547447),(946,8117553796213143863435),(949,1022611918641283308761683296315),(950,3416379),(951,2974011),(953,1693419988129865753),(955,130307833077937),(956,3187015),(957,3099395317538511470598),(958,218258695880776),(959,3285347),(960,76171477315286115515269330),(961,222656742391880),(962,224306009833544),(963,3318109),(966,32039633624114613744893962),(967,9335169527061702738093),(969,1508769654561849426),(970,3481935),(971,3514703),(972,3187027),(973,10551929453568162258970),(975,3383639),(976,515045625596097268704669745178),(977,316947410068982056475947171862),(979,3514711),(980,9187573055923462799541),(981,2842911),(982,3039579),(983,32342381650910976496230442),(984,3514715),(985,37480131907821365445066780),(986,68725584363552),(987,391851652568793113),(989,4442347877523953961508349472407574),(990,708167594684214036332414230550),(991,4722762847470307696671),(993,562999986569347103),(994,100949254004974105169363023),(998,3449191),(999,11585073225236054728730),(1000,2170475350252355925755882562535503),(1005,41875611089512437483223254212375437371),(1006,131955220938833),(1008,38688873214930670927953942),(1014,37480832969660159670714408),(1015,133605830647955),(1017,37783101309053563100954672),(1018,38690090848697360352673840),(1019,86441664356061815668711446),(1020,9335146994218279608473),(1021,35063091961341453757923366),(1022,35063092006408789804146743),(1030,11585118278274758623261),(1032,36574286156393677350109216),(1033,127008023109834),(1034,121509995208909),(1035,9003105606939157643476),(1037,4612231017210527318076),(1038,4722929496601989464156),(1039,4722911482202540408888),(1040,127007553347719),(1041,15200693646216236204092),(1042,28186771550),(1043,28455207006),(1044,8929264587998345420939),(1045,1085489020191482032),(1046,86871620321313),(1047,85772108693537),(1052,74961001559291693955252302),(1056,563001636642553888),(1059,1094503917571096749),(1061,963870386016215063),(1062,963872585039945786),(1065,102265185763386),(1066,14631010397),(1069,7140022271288023457899419649409056),(1070,7896026205551489114135),(1071,136349643120727),(1082,599232500292500697545736077446),(1084,138553096110173),(1094,113812741693515),(1099,1080977172481056822),(1100,1040449725517127703),(1108,72846304000435343800713398),(1109,963872582959571002),(1128,1139531116342124698),(1129,9298240006267967611085),(1132,8043744286519219970071),(1133,4722848419710847377458),(1134,2031745),(1135,136353804386393),(1136,76473708761179823164465352),(1141,856730678146176996341057290266),(1142,623997044361407791259945992392),(1144,1094493471136538771),(1151,1035945575932018763),(1152,8634058125577939419271),(1153,1094495120471548102),(1154,16107307057),(1155,1504246261309063238),(1156,1504264403250921542),(1157,14832836817),(1158,13893189833),(1159,126453501706271),(1160,10551947470165694996502),(1161,113813212446865),(1162,3449209),(1163,1094503917638443206),(1164,128106997817542),(1165,119311441690777),(1166,1294415),(1167,36574175471425633317494801),(1168,36574286111354382004453408),(1169,13872496542763753201752),(1170,1058466873409683663),(1171,76473708761179823500034248),(1172,1094496219781808306),(1173,576512435256164384),(1174,37783101318056363772248104),(1175,3481959),(1176,38689869460746878073749542),(1177,569517102945257196904988704902),(1178,4722911475605470642232),(1179,4464634545523806421080),(1180,968389932254576791),(1181,9150666051479267770566),(1182,118211393175687),(1183,119311240405195),(1184,119311240388806),(1185,115458788237401),(1186,113813212455110),(1187,116562259992721),(1188,954876934080757899),(1189,3547423),(1190,1360143716006101034),(1191,1040445877024604298),(1192,13892198471),(1193,28723642462),(1194,13960339527),(1195,113812943978641),(1196,954876934013632657),(1197,968386083359498375),(1198,120410416398475),(1199,1094477525801844870),(1200,777492238729148972721857060906),(1201,14020088512500382261301),(1202,986399382491603083),(1203,118211527385238),(1204,1058466873409265803),(1205,837771247731761298),(1206,139104596893867),(1207,1139543212648366288),(1208,1687696),(1209,1121523864993988761),(1210,1139547611231568050),(1211,1121530463808848073),(1212,55314591967526261657600136),(1213,3514721),(1214,14353125185400743796815),(1215,1687710),(1216,2892123),(1217,1562782060006162458),(1218,2580767),(1219,87421711769734),(1220,1040449725382910154),(1221,128650578813027),(1222,1139531116141191322),(1223,1396217593001721878),(1224,17833685210871661313736710),(1225,120407194820742),(1226,1697887849535553558),(1227,1032536902406527517464153514015),(1228,2810167),(1229,3449175),(1230,2810143),(1231,886441239347285044675279118434),(1232,7896026205551691227270),(1233,26599578134329822517215302),(1234,139103053766856),(1235,1117010367546597430),(1236,1053944579600334891),(1237,3416445),(1238,4427475311459307946008),(1239,213310893555784),(1240,990912324880752787),(1241,1139547611231617208),(1242,10604478497),(1243,18136064262251954405949466),(1244,1139547611231699122),(1245,1094504467595583658),(1246,3416411),(1247,127008023118031),(1248,118211460325577),(1249,2941271),(1250,1139547611231748312),(1251,65289927187888124550340744),(1252,121508719665298),(1253,8670893046035924484235),(1254,990912328639307915),(1255,73450766923757856256327884),(1256,13208413754460270542886),(1257,8633787858466026315806),(1258,9334975834338937225364),(1259,972895731307430035),(1260,118211795427475),(1261,132505111175335),(1262,132505715417264),(1263,3481969),(1264,8892371093803075444872),(1265,129206173802669),(1266,1135039063399211180),(1267,131955691233424),(1268,11585118287070851473434),(1269,3449203),(1270,132502963200105),(1271,118211460325511),(1272,101716705247376),(1273,8523382168583801094294),(1274,65289669010057027776749704),(1275,118208171532426),(1276,1135043461982617789),(1277,1918659564040838266886),(1278,3947837442596651810822),(1279,1612345298024710199),(1280,9298275992726473170974),(1281,3416435),(1282,34760454700612563551961138),(1283,114363102060679),(1284,13651153631026661179442),(1285,1117021362931564587),(1286,990912328639144095),(1287,132505379938511),(1288,777497073694674804765800972314),(1289,1715904447336759322),(1290,129206509420683),(1291,129207784136843),(1292,129207314800838),(1293,1657391190909968401),(1294,1139543212648317098),(1295,75264524642109967430238414),(1296,139104597278781),(1297,139102985822269),(1298,1139544862318485724),(1299,1139531116342493384),(1300,986406529451647123),(1301,1117027414004408500),(1302,139102986403957),(1303,139100838338653),(1304,1094495670428459155),(1305,3481963),(1306,139104060407989),(1307,13355929156955451023419),(1308,3984978645767349035034),(1309,139104597278829),(1310,3416427),(1311,544987238133006368),(1312,1103514963975757970),(1313,132505044328583),(1314,36573880323514957748928556),(1315,104580717454789894455574554),(1316,132505379922118),(1317,35063092006408789468790858),(1318,3039585),(1319,1085497268072218825),(1320,968389382498336903),(1321,186372858675272),(1322,8634058125027982229642),(1323,1058466323049865370),(1324,14020088508102268911676),(1325,990912328102043782),(1326,136905573990505),(1327,128658296430691),(1328,136349642858551),(1329,127007553347785),(1330,13356532709133836042348),(1331,9150670557827942711496),(1332,7969961830324536705174),(1333,1094495120404332698),(1334,13577366650333239574576),(1335,968390482010407111),(1336,1914089222441615402),(1337,85770296074299),(1338,7933045821426375999626),(1339,121510599164104),(1340,114363102093451),(1341,12483125291),(1342,1085485721589465289),(1343,121510196502728),(1344,9298280542513307254996),(1345,1302582),(1346,1616823056242884630),(1347,136904768684149),(1348,833265998635532440),(1349,9187577558973267247304),(1350,1121515066820534441),(1351,14564319433),(1352,136355885326525),(1353,139104060407869),(1354,139104060383445),(1355,990912329109119178),(1356,16912711773),(1357,2064513),(1358,113812742299787),(1359,7637843847213575487627),(1360,1094495120471548054),(1361,1139539913039519898),(1362,133605831188693),(1363,1094498968963555482),(1364,1058466322915647686),(1365,136905573990569),(1366,118211594494102),(1367,100065222246431),(1368,9187577548526832779416),(1369,120410617782426),(1370,9335151509361906786461),(1372,27506272503542194532073478),(1373,4612231017210527285304),(1374,576512435524665376),(1375,4722789871818260496410),(1376,4722848418613416312911),(1377,68725584314442),(1378,27506161805062804009533446),(1379,127007620407462),(1380,1099011915513651410),(1381,8634067138824709456076),(1382,76171514199766513923891408),(1383,76473708765689471985008826),(1384,13356005721448725102666),(1385,7674741838960152158348),(1386,1121515067826962569),(1387,1121528813870252208),(1388,4612194984016132948048),(1389,1085497818096238760),(1390,133055739748507),(1391,4612194984015461744688),(1392,1040449725517127830),(1393,1558314196654440474),(1394,13960339531),(1395,38689020838453646253621274),(1396,287236849347507371761057022026),(1397,32039412254177976394006534),(1398,1139539913509396685),(1399,1139539913509298381),(1400,1085494518957400233),(1401,1585333594590093344),(1402,916142128071627735384957280306),(1403,1022571117394871315027036971067),(1404,38689094625413994817773590),(1405,27918336094),(1406,4722929484506018873373),(1407,127558852329543),(1408,9187577559523492823249),(1409,38689869402176441069002778),(1410,4722789853673566847002),(1411,4722789852024635015190),(1412,38690090763120168722120729),(1413,118761685926023),(1414,9335137998015013822650),(1415,113813010128967),(1416,62128581705807),(1417,11585118260681968443421),(1418,1950088878576943126),(1419,8486475169637500305608),(1420,1121523865061089449),(1421,534854175943384603354314457224),(1422,132505849684173),(1423,13208413754460270772294),(1424,1121523315976634537),(1425,9187577560622870356153),(1426,1121523315976364201),(1427,1121529913046130869),(1428,73450914556265487358607560),(1429,8560329705974331457736),(1430,1040455772629557383),(1431,1121530463808970968),(1432,129206576603275),(1433,1139547611231781084),(1434,129758144053323),(1435,129206576603341),(1436,11585037213481465954335),(1437,12765561280205473407007),(1438,1058466873409683661),(1439,133605831123122),(1440,9298276039463033012434),(1441,37480722275689318188646449),(1442,132506923425997),(1443,1085496717041328328),(1444,1121530461929537689),(1445,1058466323049701515),(1446,108208048433055081740124230),(1447,11437373169657520209951),(1448,73752592536779443454320793),(1449,1139544312226996437),(1450,8707921672962785788108),(1451,12322934004626561294410),(1452,103916332474506),(1453,1040450275608510671),(1454,1121528814205984976),(1455,1585333595462557769),(1456,9335151511563212128460),(1457,9187573055923462799573),(1458,26297235985448724523532298),(1459,8966158070098450620623),(1460,119861331779735),(1462,195164521971718),(1463,69290938346567771454956415572857290778),(1464,68626344792006845190309010120823250970),(1465,87971601793047),(1466,76473450461721297466007696),(1467,968386080742252615),(1468,136351656902713),(1469,120960976576539),(1470,114363102224523),(1471,8633778846318163615771),(1472,8892389092256384262289),(1473,1053963823470985419),(1474,8486466158589753491595),(1475,4746653365567026173940073724739787),(1476,579425459663930110651060027592),(1477,63145348290971402350547985950191345693),(1478,9298240006267967611082),(1479,76171292834334579537576138),(1480,9298240006267967471818),(1481,1540278906819895321),(1482,9150422813659686715424),(1483,76473450479738995181469900),(1484,200666509836360),(1485,3911169165215450349574),(1486,284758853980834210783664201807),(1487,129207314800711),(1488,13577366650333239771215),(1489,30830486416546749686562822),(1490,76473745650166570851860680),(1491,9335174027361318961352),(1492,76171182131347190535807180),(1493,136355549028477),(1494,136903694680181),(1495,1139543212648267957),(1496,9335169527061367455956),(1497,544757697290793403921059741836),(1498,128457260727661745998151750),(1499,1062978719844114637),(1500,132506990739537),(1501,34457559077345613054541842),(1502,7627077366491404415415201427030088),(1503,972895731106177177),(1504,139103053611165),(1505,87971601760283),(1506,1666456664415027250),(1507,1585335794150318160),(1508,9335169527061367455961),(1509,113652604392412726822567977),(1510,114852565094406983399596124),(1511,8929206035155875692742),(1512,8929264583050610270409),(1513,1085494518957547718),(1514,1085494518957662409),(1515,1666456664482406450),(1516,972895731106193567),(1517,1121523315976626377),(1518,972895730301067417),(1519,1040450275608436886),(1520,8966203116541158547657),(1521,132506990485703),(1522,132506990485680),(1523,972895730300870809),(1524,968361891486449817),(1525,968361341596418201),(1526,1094504467595583690),(1527,7627107077052457967525339046019156),(1528,1139544311555875029),(1529,1044962120432017577),(1530,1044962121573015718),(1531,1139544311555596466),(1533,76473450488742895968469198),(1534,12322848430735546228806),(1535,224851671531530),(1536,1012735900909727103666564030482),(1537,6937420966373282454330931436748870),(1538,27808651527885493341773846),(1539,1058466873409249419),(1540,1085497268139172013),(1541,222108463186019),(1542,1085496717980950733),(1543,968389381894381703),(1544,6775141880085588885621298107613254),(1545,7674768884197953249416),(1546,63776408315763146707173407),(1547,61147003124512628533347499552801423432),(1548,1630361895557636173),(1549,36271648864101102147436584),(1550,8523368657785053659340),(1551,8966104026352293486731),(1552,70124486732194071539032209),(1553,127008761258150),(1554,73450951463264434129682638),(1555,1040450275608019079),(1556,9335137998014275797193),(1557,1139543212648243401),(1558,1139544311555645621),(1559,5132051339918259620950751416254652),(1560,63475173277808086433841299),(1561,8929215044004330766538),(1562,15385674557241886720108),(1563,103367400792108542938767439),(1564,1116992773347606632),(1565,76171182131347189529133243),(1566,1657393389933232205),(1567,1089990971021205705),(1568,9298244509318174679241),(1569,118761684885527),(1570,1666466566462398514),(1571,120960977158219),(1572,9335169527061703000269),(1573,599233709292125307270466224332),(1574,121510733349021),(1575,1040450275608092807),(1576,576512435524599840),(1577,55497418992198156086805039802011418694),(1578,70727768906242936623824975),(1579,7674696811761380884625),(1580,1044962122311057576),(1581,1139544862318362829),(1582,136905572950073),(1583,1085496718383489169),(1584,12618090908207934595091),(1585,1085496717980852429),(1586,1121528814004502732),(1587,136903762043084),(1588,1121523315976560841),(1589,1040450275608289415),(1590,12618090910408166268998),(1591,8560329705974532849870),(1592,136903761952921),(1593,9298280542513307295960),(1594,76171514204273961841959128),(1595,9298280542513911234761),(1596,990912328638898323),(1597,1121528813870399704),(1598,532352905987343453395066552351),(1599,1139547610493149365),(1600,1139544860908806325),(1601,1139547609687875765),(1602,1135044011537080521),(1603,4722888963654916227154),(1604,111229698818183583326920775),(1605,1612416766616059942),(1606,108208048433055081739894822),(1607,1121529912375042229),(1608,134706416558269),(1609,1139540462862180509),(1610,1139539913106366621),(1611,1139547610493419733),(1612,1121523865061040297),(1613,9335174030111171870889),(1614,65288746528717261354746001),(1615,97318256050320),(1616,309517351981630540618521722909),(1617,1139544860908814445),(1618,309519165923766794971609907259),(1619,936828446482432033),(1620,132502963167313),(1621,1094498968963309715),(1622,8892393620597372199057),(1623,139104597278893),(1624,12416606363),(1625,130306826453197),(1626,9335174031209609765079),(1627,2974049),(1629,986403230916870298),(1630,120410617757789),(1631,6494033124652764766344),(1632,1139544862318100653),(1633,76473745663681218024734920),(1634,76473745663681217957617864),(1635,9187573052624927908041),(1636,1040450825364340943),(1637,129207314809039),(1638,1044962122311327951),(1639,1058466323519676623),(1640,119311441748175),(1641,8929215044004330725581),(1642,1058462474557808840),(1643,1058470170803519626),(1644,3911088088881178435656),(1645,9335174029561080512725),(1646,13893156939),(1647,921139219441970303187357958226),(1648,1103511116020621519),(1649,13208918209852317950050),(1650,986399382491603098),(1651,6937391252185562137352696987500616),(1652,70374918914080),(1653,14020088512500852293692),(1654,25995004526041467670028294),(1655,995415378108162204),(1656,128107064975561),(1657,36272091640008665385730100),(1658,121510599155912),(1659,127006881923177),(1660,38689094629935189449990173),(1661,116006866083914),(1662,63140926257734053179022696360545189960),(1663,126458200178759),(1664,1121529913046376658),(1665,623991297499098549949783703596),(1666,129206509478033),(1667,9298244509318241714379),(1668,9187564043225576104141),(1669,1058460275534569670),(1670,76171514199766512648708300),(1671,601677549331022881359477039130),(1672,1139543212648243404),(1673,1121528812326559913),(1674,119311240388812),(1675,136354006221005),(1676,132505581248713),(1677,851282596369686674),(1678,1135039612953682121),(1679,132505044304017),(1680,127007486197895),(1681,1094495670428213395),(1682,1089990971155439762),(1684,1044962120431968425),(1685,1040449725315375251),(1686,9150666051479267909830),(1687,1121523315305160857),(1688,130306356682952),(1689,1121530463137489065),(1690,626472622208523650349258932396),(1691,114363102470279),(1692,12618090910408166268950),(1693,968386083359547545),(1694,720663362091008147),(1695,9187568539678377894089),(1696,111225898316026437949849648),(1697,9335174027911947329752),(1698,1139547609419415733),(1699,1121523865128444088),(1700,9335174031760506552529),(1701,76473745654662473696542925),(1702,1139544312226742453),(1703,4722789854223926640666),(1704,8892375600151817486536),(1705,995412079841763528),(1706,70730278001255868154872008),(1707,205060126621702),(1708,37783396502006285545832488),(1709,104575551798932480008347677),(1710,74962367014719950362837190),(1711,116008611299462),(1712,116009685147786),(1713,972895730904776839),(1714,1094503917571096746),(1715,70730204169238078947467402),(1716,114852675792881974466011165),(1717,119311173279942),(1718,127008023109782),(1719,118211392749703),(1720,113261912768566),(1721,601677549331022881359477039133),(1722,1842004685268148230),(1723,1824007878944710662),(1724,13429788193594314203180),(1725,133605831155925),(1726,1094503917571219669),(1727,981904030141407378),(1728,129206643695786),(1729,3911061066183835009030),(1730,120960977551507),(1731,8634058125577939419274),(1732,1139544860908757149),(1733,8634058125027915120778),(1734,316941063208429079672444764192),(1735,8117414157133615882380),(1736,128107668996300),(1737,73450914551754191149842636),(1738,1121529913046163637),(1739,13355929156954645700650),(1740,1139543210836074669),(1741,11585118287072999202845),(1742,936862532349608070),(1743,1040448076048335047),(1744,86871888756769),(1745,85222285721734),(1746,1139531116342476954),(1747,127008761233447),(1748,118209782145162),(1749,1085481323207401670),(1750,35063091988392191936053318),(1751,1121523865061097589),(1752,986402131471908998),(1753,972895730300936330),(1754,121509928083658),(1755,118211393175753),(1756,941365585442832528),(1757,98416425255046),(1758,1094498968695120058),(1759,8966135548799832473746),(1760,1053962173465280650),(1761,114852675792886373519163437),(1762,8486470663288824971398),(1763,1094498968963571890),(1764,73450582456316567458594962),(1765,747734221765796387574675292166),(1766,1040455772025569414),(1767,720663362091008139),(1768,138553297944777),(1769,534855084593230290777869066390),(1771,8892267485169968095368),(1772,8523413693780588937350),(1773,76171182131344440615600298),(1774,1040450824424702118),(1775,1094495120403939478),(1776,1040455773166624934),(1778,1612398074918617126),(1779,120410416431258),(1780,1040449725651321031),(1781,8523413693780991590534),(1782,1666447868322136114),(1783,3800263490556664102922),(1784,9335151499467107565724),(1785,111829918476942290041921591),(1786,1878064824006098994),(1787,576512432571498534),(1788,11437499272096421175334),(1789,128107534688406),(1790,986406526565662867),(1792,1139531115805270173),(1793,963870386017198219),(1794,1089992620221554834),(1795,9335146996416699236506),(1796,1121528813870399654),(1797,11585118260682304167978),(1798,1049465171377447046),(1799,963857741633478795),(1800,1035947225669755014),(1801,1121528814205796553),(1802,129207784546474),(1803,851282596570955932),(1804,8523328107792261324935),(1805,12617969311018801094687),(1806,10604380193),(1807,76472638732920062094139546),(1808,106390195055571873393016861),(1809,1085496717980688557),(1810,1094503917571063974),(1812,1094503917638443174),(1813,995415378779332754),(1814,1139539913509134509),(1816,981886983817895994),(1817,1139543212648366256),(1818,224308023312483),(1819,517290349550174368700421426915617247027244),(1820,12322906976431257542726),(1821,73450730012249808406995078),(1822,119860593033306),(1823,1585329197416046624),(1824,1139547611231781052),(1825,8486321992267675230262),(1826,127008760971369),(1827,7674638261117061898385),(1828,8633787863964255625246),(1829,65289927304997658451706002),(1830,130304208887976),(1831,1139540462124204220),(1832,990912328102027403),(1833,1085497266528452713),(1834,1085497268139139241),(1835,9298276039463032750258),(1836,133605830893749),(1837,13577348635934797389872),(1838,1085494518957547689),(1839,1085466478122467473),(1840,132503232192657),(1841,65289410570967669760229521),(1842,1121528814205984944),(1843,7490215850328657715346),(1844,1139547610761617589),(1845,1139544862318485692),(1846,12765628834750780792858),(1847,132505379938449),(1848,990912328639144093),(1849,4908912642396202648349303235002568),(1850,9187460452737296728210),(1851,1630362445917470779),(1852,1135026963468754974),(1853,1094503917571219657),(1854,74962256293718161576345773),(1855,1062978719843827884),(1858,9187577560622870315189),(1859,8892398125847945208020),(1860,139104060145757),(1861,8043694749126906568850),(1862,972895730301067431),(1863,1117024664621293736),(1864,316950433453541336762647511119),(1865,711652312129151006),(1866,8597218685024632193230),(1867,1053962173465305226),(1868,1121514518809747640),(1869,8006823787224095662220),(1870,995414828620832968),(1871,918845935957803149),(1872,100066162507830),(1873,65288783476248604570755208),(1874,8486430102296889712670),(1875,1139545409590984885),(1876,1121528814205788361),(1877,120406858768467),(1878,13208386729564038815782),(1879,129207314800794),(1880,13208337187767973437495),(1881,981899631557959818),(1884,13356577678601401155626),(1885,8486466158037581258886),(1886,10469253145),(1887,9150666051479267508390),(1888,2103172047373022330904),(1889,9298276032309361516649),(1890,8892262983769364078737),(1892,1121523863249158325),(1893,129207314800841),(1894,9298240006267967209642),(1896,1058472370632253579),(1897,66497856869826268782346380),(1898,13355924648408021327914),(1899,9150688575523980214422),(1900,128103306305670),(1901,8154447287659701821638),(1902,1135041812513841332),(1903,9150404784419448447030),(1904,13872496542763753201720),(1905,1099011914909573335),(1906,1094495120471548039),(1907,990912328102273181),(1908,995413729243398294),(1909,1139547609755197624),(1910,136903225057464),(1912,109412029908191688335450154),(1913,136901614297260),(1914,981870484633411611),(1915,9187564043226314096808),(1916,1139547611231748280),(1917,9335174027362258354361),(1918,34457559077345613054541847),(1919,544987237864570912),(1920,711654509138894875),(1921,6862891406993494630427),(1922,7896044219949998620695),(1923,1630414672786972714),(1924,119857371807834),(1925,4722830405312002261034),(1926,1085495067438088337),(1927,1094502817254269129),(1928,1094495120404390089),(1929,1094502817254269082),(1930,233104854622302),(1931,11437373169657520111647),(1932,7969961829223145488518),(1933,11437247068317056942099),(1934,1819518574713471015),(1935,968358042658816138),(1936,118207768879242),(1937,9187311814154826997899),(1938,16443154561),(1939,5111707026057354508643886771110033),(1940,131953811923116),(1941,13356005721448725102651),(1942,837769598330101899),(1943,8855373998671816433804),(1944,232760536037143348928926007322),(1945,1067467472507240593),(1946,6936696433977169379421),(1947,222659493994568),(1948,129207314800721),(1949,13208805619304965660710),(1950,9298240006267967193133),(1951,224308761436232),(1952,222109000056931),(1953,1842038771873669164),(1954,123617277286611945135743031),(1956,7674606734820158611592),(1957,1612345848116297783),(1958,1067482319538487503),(1959,120410416038027),(1961,1914089222441812010),(1962,12987070839973459787793),(1963,1058466873409659027),(1964,36573289951140106843250694),(1965,8560329705972183736487),(1966,74962330121229603585056975),(1968,316950432457173936011221483551),(1969,1121530463808970936),(1970,4612194984015730294826),(1971,1139539912234213546),(1972,1085496716705767594),(1973,1085496717511073962),(1974,8966135553199758000274),(1975,1067482319001608397),(1976,3539072),(1977,1751930493697449994),(1978,576493741612089370),(1979,66498926925102680015872140),(1980,1139547611231649980),(1981,4722789871267766075421),(1982,1630427866926506043),(1983,1612416773058781222),(1984,891425031574052344718489354278),(1985,1085489020795486384),(1986,1396182408629731369),(1987,11437229051169768464411),(1988,299598718729367594470465421318),(1989,117581244339748101895807014),(1991,3911169165217732329512),(1992,1139543212782420168),(1993,9335174032310597722319),(1994,9335174031210683621558),(1995,13355951674954057474093),(1996,8195009592078595304595239553302568),(1997,1139544860841803964),(1998,27179343890),(1999,1360119526280503334),(2000,950361788171845811),(2001,1139544311153205436),(2002,1139543212648169648),(2004,234211372563685394),(2005,129206173704365),(2006,8670987648569691422859),(2007,1058470171944542394),(2008,1414189110893436978),(2009,1139544861982818365),(2010,1139544861981777981),(2011,824242854582894726),(2012,9335174031207529119901),(2013,626472924366146514227314466984),(2014,9335147005214604058805),(2015,1085497268072161425),(2016,1044962121707233446),(2017,1121523314298642585),(2018,38689869460746878073782314),(2019,13356379571894910541866),(2020,65288746582760457151651976),(2021,65289705903524282327285908),(2022,73148646198809850488078374),(2023,138553095553056),(2024,15827698258649094021146),(2025,1085494517682217105),(2027,12618523254323059023903),(2028,13208332681419566997559),(2029,626472924366146531820909822121),(2030,1121528813870096557),(2031,131951999713392),(2032,138548129792031),(2033,1121528812259319953),(2037,1121515066619011189),(2038,1139547609419391129),(2039,819734302857355287),(2040,1179679),(2041,1294480),(2042,76473745663672971553325268),(2043,316941063208429079121145102367),(2044,8707921672962383143112),(2045,38689094625429387980562457),(2046,134700644655253),(2047,1135026962529230864),(2048,200662080110598),(2049,9187523502580042137744),(2050,76171182140359338062487722),(2051,119856431841311),(2053,102264245534751),(2056,1085497268139008167),(2057,72846488436349784127045776),(2058,1121528813870317752),(2059,7674768860558251925640),(2061,4722789871267564748826),(2062,76472675437228434505547921),(2063,981886983952621703),(2064,7453250302387506217094),(2065,7674750846159474008204),(2066,66498483964537087903039633),(2067,321263112565330333312722423503567937839244),(2069,66196547657538609962229900),(2070,1085494517749383337),(2071,9335174031210683146397),(2072,10469253151),(2073,1085481323140030609),(2074,7674566196924947456136),(2076,66801010567343725257851016),(2077,1121529912375025817),(2078,1121530463137374361),(2079,1139514621117661341),(2080,139100905865373),(2081,65289853400915678606860438),(2082,75263491412736369298186390),(2083,75264524660127114047447193),(2084,111829881506892948957519927),(2086,9150670525388523765776),(2087,5111711970866114490478215791067284),(2088,9003105606937009922230),(2089,1824007880823758854),(2090,9335110971468507898056),(2091,1139514622124392616),(2094,12765628834200420605963),(2095,98967926169768),(2096,128105185681579),(2097,837755296490463263),(2098,13208386729564038815799),(2101,128652524994591),(2102,1094495670428688586),(2103,74962256293718160368271494),(2104,15200680128819680215100),(2106,15052930516600733884422),(2107,10200817695),(2111,1139547609419407541),(2112,1687583),(2113,465519862336850895076083253388),(2114,126457662455839),(2115,2596455474971368998528150510698528),(2116,9335137998015013798060),(2117,4722875441310490812448),(2118,8154384211972057038987),(2119,708167595791243879977809338390),(2120,1117012018358452376),(2121,8117553796212875042955),(2122,66499000698579723998519450),(2123,8671010164368804864151),(2124,1040450275608486038),(2125,1058470170803527819),(2126,76473745663672971553079447),(2127,9150553451042148909206),(2128,38690090848697360352739384),(2129,1819516375354712104),(2130,132505178595344),(2134,38690238436166247341867100),(2135,109411771653780155100643355),(2137,8486466158036507517062),(2138,8966104026349407748235),(2139,53198934889711963091337350),(2140,4722848419710780194842),(2141,1117010367815032890),(2142,34156102417216048789192733),(2145,10604445729),(2147,9663946777),(2149,9664602193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f2415c41d1055 0x81c85c47db8fb6 0x10742118a66956f 0x105c7d5882a96d7) (w 0x2c662f08b189057 0x2bec4de8e6d1181 0xf6c6524bf9840e 0x32e646188c1194b)) (q (w 0x22e25fccbf91171 0x22f465cc5391972 0xd4c6b94d278fb6 0xf8c5af8d589ae7) (w 0x54c58b846b0a3e 0x81c30c861b0d16 0x112c13e864e87c7 0x230c1f185cd1172))) (q (q (w 0x26f468786e10dbe 0x254c4bd8afb1356 0xf8e103871d0fe2 0x13dc49686d51795) (w 0x112c5888b5f0e5a 0x22e446188bf0b82 0x1fc440783e3069a 0x81c4a9871d12f6)) (q (w 0x374405788c71756 0x349c2f687db0a72 0x1b7c16086b887c7 0x16a41058d59125a) (w 0x13dc4d787470b2a 0x3a443968b5f0c9e 0x203c3e684470896 0x20944d5897b0fe2)))) (q (q (q (w 0x14e457d89530e3a 0x170446585ed0cc6 0x2eac69380af11c6 0xf8c47487db11ce) (w 0x1f6c65c420b840e 0x2e32223c0af07c7 0x147c1e98a8b0ce6 0x26f429c8b1708d6)) (q (w 0x111c6e883e315f6 0x82e10387db0416 0x2e8410983bb1835 0x1ee43f88a6d0b06) (w 0x23043078af70896 0xd341a888b91186 0x2dc17843e3840e 0x82c37d88c2888f))) (q (q (w 0x1db44cb420b8fb6 0x1b142d786788b9b 0x238e724888a8fb7 0x22f2496c7db09c1) (w 0x21fa105c8c90416 0x2fe409d814f17d6 0x2bc2b185391536 0x82c25d8dd10a26)) (q (w 0x41c44614997917a 0x22f41f188c10ed6 0x265c3578acd1172 0x107429c859f015e) (w 0x2a6c10584bb0abe 0x230c74888be815f 0x81c54d88c714ce 0x108c20e84e91172))))) (q (q (q (q (w 0x82c25d855f1ba2 0x33ec33c43e3815e 0x1dac40c86df0d02 0xb2c058499787b6) (w 0x11ac41b8f270cfe 0x2b040dd81c90276 0x213c54d884117f2 0x265c1a482071182)) (q (w 0x166445c8a9b1182 0x142405784bb0ac6 0x14e410584e907c6 0x2c4446140b1917a) (w 0x8b478588948393 0x3e0c303836f04f2 0x22e40e48207117e 0x2c429c84e91536))) (q (q (w 0x10742118417015e 0x2be10584bb0abe 0x2bc058d0c31579 0x14e454d83e30a12) (w 0x2be103820b09d2 0x2b42105c60f146d 0x2bc46442cb87b6 0x2b046ad8870815f)) (q (w 0x4146df43e3840e 0xf8a2b1c8f109c6 0xf8e1038afb137a 0xe6c2dd8e8d1151) (w 0x301444049978bae 0x305474a4acd9196 0xe744ad4af79bf6 0x2eae103871c9743)))) (q (q (q (w 0x22f25e5c8dd1871 0x2f2c5df846b07c6 0x107421186590b7e 0x22525e5c53911ba) (w 0x2fae1038b79160e 0x138c5df828d01a6 0x2f2c2b084b508de 0x2f2e45c88dd06de)) (q (w 0x265c69d84631071 0x157429c8bc10736 0x8dc3d788bc9073 0x34ec2c6846318aa) (w 0x2f041cd8bd5132e 0x14e460e846b1072 0x2f2c2ad855d11ba 0x2b044604839815e))) (q (q (w 0x237429c88bd132f 0x16642b1846b1172 0x20e619288390ac7 0x5141c0890910e5) (w 0x1e5c2358e6d09c2 0x2bec4a983e3137a 0x22f4460820707b6 0x21aa5e5c8dd1172)) (q (w 0x2f2a435c8cb0962 0x265a41cc8390a72 0x307423588dd0a72 0x22f445c855d0ab6) (w 0xc942b180af1072 0x36fc05b867e8ac7 0x25fa4cbc4e31073 0x3c409845638ac6)))))) (q (q (q (q (q (w 0xdbc6ec4bcb8186 0x313c2118bf106fe 0x30125fccc250b2e 0xe6c23584e501a6) (w 0x2fc41bf887f183a 0x14e461285970846 0x18945f24c15815e 0x108c5f88560983b)) (q (w 0x21ca62acc250b2e 0x22e46ad8e3f124e 0x2bec4a989bd12f6 0x11ac25a8561083a) (w 0x81c46e8539162e 0x33be1bc8cee9973 0x31546778cb91179 0x15ea65cc0af0ac6))) (q (q (w 0x13fc461884f01ee 0x110c45c88c70896 0x237429c8abd18a2 0x158c1038bf90ab6) (w 0x226a2bdc0af1972 0x3a343e080d3162a 0x38fc14684e503d6 0x239c33d839b1846)) (q (w 0x189437188cb1782 0x14e46128597182a 0x2bdc43f48e7815e 0x81c63e4af792de) (w 0x2204225888a982b 0x110c57b8c1518fb 0x22f457bc20718a2 0x2bc46e85391782)))) (q (q (q (w 0x158c65c857b11ce 0x2dac25a85608af7 0x18946128cef162e 0x1cb45a1864e91cf) (w 0x112c58885c109ee 0x21dc439886f16be 0x1fc43d88d5b10d6 0x81c38e89530f72)) (q (w 0x12d42b08405117a 0x31546778b1708d6 0x17b4368853911ce 0x21ae057856311ba) (w 0x88414181390e91 0x6641b281e9043e 0x30a460e8c2f06c6 0x15740dd862506fe))) (q (q (w 0xb475141998ab6 0x245c10e82ef03d2 0x1b8c33d8e1d2186 0x2fe41cd85bd0c5a) (w 0xbbe0dd8c250b2e 0x7d461c8b770b55 0x231c46188950b82 0x20943e6855d117e)) (q (w 0x2f0417788dd06de 0x158c2bd886b0332 0x1882437c207015e 0x193c59d825907aa) (w 0x1fc43d884f70e5a 0x254c2258b110b82 0x21fc46388c30e3a 0x21bc45c88bf040e))))) (q (q (q (q (w 0x23742f686d10a72 0x6645e082ef075a 0x2bc2b1857b10d6 0x3dc18e4199917a) (w 0x16bc6f884e5059e 0xdbc4b589b908de 0x1a4c55586c51366 0x25ac33d42ef91e2)) (q (w 0x23c4177859906de 0x4082177c9b30d26 0xf56212831d18d6 0x218c44490bd1115) (w 0x34c56688bd180a 0x25ac4dc85af09ca 0xd9c4b683d5062e 0x12d42b08df1059e))) (q (q (w 0x1754496846b0926 0x1b144d98b831556 0xbbc0bc85390d26 0xf5619280af0332) (w 0xd9c0ea82630659 0xb1c20e8425062e 0x124c2b08df112d6 0x166458b8bf10cf6)) (q (w 0xbbc34989b307aa 0xc94057819919de 0x66419282ef136a 0x124c17841d5815e) (w 0x37ec2cc8e950cf6 0xc940ea8bc10bb6 0x66434986c51366 0x1a4c59141d5815e)))) (q (q (q (w 0xb3c4f1836685df 0xc946778df114fe 0xbc625a89b30d26 0x3144196c7031185) (w 0x14c3a482070fba 0xd8c16881590336 0x40c0da831d0012 0xf562498d3b020a)) (q (w 0x109645e832d15ed 0x430c18c902f03d1 0xf046fd83d5084a 0xbc42ae8bc10bbe) (w 0x14e40ea82ef1d2a 0x1a4c3628aab1366 0x299a0ccc0af0332 0x41340f441d59c9e))) (q (q (w 0x19e4340869b0d6e 0x19642df85d90b5e 0x12ec2748f83124e 0x113423584e71216) (w 0x203c2c188b907c6 0x13a44a9871d12f6 0x14e42b0842311ba 0x12ec677851301ee)) (q (w 0x26d41038199015e 0x66446e84e9157a 0x2daa177c2070a72 0x22f2178ccef18aa) (w 0x12ec2b082f105de 0x3ba2177c0af0332 0x17e4235858d1072 0x8dc45c83db1582))))))) (q (q (q (q (q (q (w 0x28f429c83251182 0x23741b7820715f6 0x13a429c891b0162 0x2bc10388dd0aba) (w 0x344445e82ef0332 0x66405782ef0aba 0x7260e488b88163 0x66405884e90a72)) (q (w 0xd9c1318f828163 0x2d742cc89b90592 0x2bc3498df1064a 0x12ec2b08423083a) (w 0x2582177c1990162 0x1f043dc871b0ed6 0x112c46142f1846e 0xcb42c183c19172))) (q (q (w 0xbc446043d5840e 0xd2427482ef07aa 0x2c434984bb1be2 0xbbe29c80af0332) (w 0x22f2178c14516e1 0x14140578bc105de 0x356a177c1990162 0x11ac43481451306)) (q (w 0x7a411682c90cfa 0x25bc2f0860713c6 0xf8e10383490d26 0x1ee4434820705e1) (w 0x1a4c27483e307aa 0x105c45e82f18692 0x37c42b0841d0846 0x2bc17786930976)))) (q (q (q (w 0x2f040cc80b10a72 0x2bc0cc80b10a0a 0x20f40fa8832815f 0x66625a89288163) (w 0x229a177c20718a1 0xdb44bf43d5815e 0xd2479343d587aa 0x1096125834687c7)) (q (w 0x2c5a2b1c58d19ad 0x22822bdc4b50976 0x213a310c8ef03ea 0x81c55f471d977e) (w 0x75631281d48ed7 0x1f061af835b03d1 0x39ca3eec5e10cb1 0x20e61ea8b170af6))) (q (q (w 0x6c201bc037111d 0x81c26841b1840e 0x162e103858a89a3 0x148a2c3c2070b0d) (w 0x81c2904523840e 0x147e103851e8a43 0x160a2c4c2070b11 0x81c26a4583840e)) (q (w 0x135e10384d689ab 0x1492269c20709a5 0x81c2b24525840e 0x21ae1038aba8acb) (w 0x2c1a3fbc2070fed 0x81c584486f840e 0x207e103881e91cf 0x254a412c2071049))))) (q (q (q (q (w 0x81c41348f1840e 0x24a61038ae8904f 0x3002496c2071821 0x81c5824953840e) (w 0x260e1038c0292c3 0x2e2a399c2070e65 0x81c5fe4abb840e 0x2afe1038c52957b)) (q (w 0x24aa566c20719cd 0x81c67c492b840e 0x2bde1038d5a95d3 0x24c256cc20715b1) (w 0x81c6434931840e 0x2046103881095f7 0x247a490c2071241 0x81c49b491f840e))) (q (q (w 0x2076103881c926f 0x3cc240dc2071035 0x81c77f4b05840e 0x28fe1038a3e960f) (w 0x3d92584c2071e29 0x81c46d4b23840e 0x2b7e1038ade91b7 0x3d825a1c20716dd)) (q (w 0x81c3584b6b840e 0x2dbe1038f7a8d63 0x21025b8c2071f89 0x81c6fb4841840e) (w 0x2e0e1038ff696ef 0x353a5c5c2072035 0x81c42d4bf9840e 0x2ff61038ffa90b7)))) (q (q (q (w 0x421a581c2071605 0x81c8504c01840e 0x301610390ac9807 0x1ef2608c2071d21) (w 0x81c84747bd840e 0x30961038e20982b 0x2bf249ac2071269 0x81c0424afd840e)) (q (w 0x30be1038fcc810b 0x352523c207148d 0x81c84540d5840e 0x1fd610387f49873) (w 0x1eea57cc20715f1 0x81c0e147bb840e 0x31461038d8c8387 0x1ba2103c20704fd))) (q (q (w 0x1e9c26a427f9602 0x212c42e887a98a7 0x2176176896a9097 0x330a62acd070879) (w 0x19724bbc69312ee 0x19f2635c6291f56 0x1a5425a86c91512 0x229c1a98fb09513)) (q (w 0x321e46488c110d2 0x392a4cec99d09ad 0x10f41d58401000e 0x24447814cb9887e) (w 0xf9c4c449118362 0x40541698edc9987 0x14c0ce4ce7965e 0x13e427e878499f3)))))) (q (q (q (q (q (w 0xb4e169831c89f3 0x358a27ec10113ad 0xdac33a49d7820e 0x179a33ac6c905fa) (w 0x1c08545e79bf6 0x2a43bd410b8006 0x83413b4cfb894a 0x12bc04f877a9a1f)) (q (w 0x12be2488ae0813f 0x7ec2ec83131841 0x308634f8b2e8627 0x349e5ae826715ad) (w 0x1ee269dc6291cc9 0x13c42c18d4f9756 0x242c09c4d5b8e02 0x242c04c4d63833a))) (q (q (w 0x110c6ad4d8d8262 0x6560ca80909bab 0x242044c0890349 0x2626ecc1a50256) (w 0x378e02f819d0256 0x37de02981590339 0x12026ffc1e50bd5 0x120626a84d709d6)) (q (w 0x31a410c8d4706fd 0x10ea6a3c5dd0b6e 0xefc5544e21877e 0x1c0c5fe4e27878a) (w 0x392669c88bc9c5f 0x1eb633887ad0a49 0x392e84e8cb51365 0x1fb2740c4750ed5)))) (q (q (q (w 0x1492182c301060a 0xb3c3764e8388ea 0x1b22746c6a10d92 0x1eac2924e91886a) (w 0x1f462c787d08f57 0xff275ad0010c45 0x1240334eb7882e 0x342033c43d0126)) (q (w 0x2efc07b81350166 0x2cc271413583b6 0x55c0f480ff13aa 0x3b3e1f38e009d8f) (w 0x3b1c767849d17b1 0x271a09aca9b026a 0x10a41f580090186 0x4d40eb81d900c6))) (q (q (w 0x3c940f489ef102a 0x6846c78d9c80c7 0xc143fe41358aba 0xdb444a88a70ebe) (w 0x2304462884f06de 0x101431f86d1117e 0x166c54d8a1d04a2 0x99409a80ad1fe6)) (q (w 0x7a412e80631b32 0x3c944f7837f0062 0x177c2f086530d02 0x1b3480a86c9141e) (w 0xc654d86af1366 0x18cc3628f2503d1 0x2a6c75485df00c7 0x4d621a81e8815b))))) (q (q (q (q (w 0x87c056837f0c62 0x76646e80311536 0x7646cc88150de5 0xdfc31886590d82) (w 0x283c54d821f015a 0x3e42018c8dd0062 0xc432f865d0bbe 0xcb454d88dd141e)) (q (w 0x366421b89e28063 0x12d437581e909c2 0x2aac3128a25086a 0x237454d869f0d92) (w 0x2efc1b841d9865a 0x12d427182f5063a 0x1b2416781e906be 0x2a6c46e869f1556))) (q (q (w 0x23143af8894860b 0x1ba221bc8bf1182 0xb3c0f48633060a 0x237434f86c91556) (w 0xc1654d8031065a 0x237434f84b50dd9 0x1c5c17346c19536 0x230446288950b1e)) (q (w 0x3fb465c4717917e 0x19441b689a503d2 0x229c37586ed1982 0x16fc5558a9b0e2e) (w 0x34c36482ff0d8a 0x1384585838105ea 0x2fc418286c109c6 0x308436481d90b32)))) (q (q (q (w 0xdf419688dd0d3e 0xc654d803106f6 0x319c54d881518b5 0x76650786590d7e) (w 0xa12182c3811281 0x14040ec46c19b32 0x319c3188031065a 0xc6018832d1536)) (q (w 0x2a6c73490570dd5 0xc601888dc83b3 0x1c5e32b8c97141d 0x1d7e12e8b7d0495) (w 0x1d7c14487171535 0x1a7c4b6471791ba 0xc75d475f9536 0x17840ec424d849a))) (q (q (w 0x93458088158cb6 0x308434f80310ebe 0xcb454d8717141e 0x18c46c3424d91ba) (w 0x934196865d16fa 0x7a2126ca9b0e2e 0x1d7e3648717859e 0xc6c4e3c31903d1)) (q (w 0x1bac555875e93c7 0x3aa45a34bd992da 0x2d1c34f8bd8968f 0x2a6c196862511ba) (w 0x195c362424d849a 0x21fc0de886897b3 0x10dc18b836f109e 0x3bac55282ff0d5e)))))))) (q (q (q (q (q (q (q (w 0x22ec31f86e91782 0x229c2cc88bd0062 0x110c54d869f102a 0xdfc34f8bd91842) (w 0x237422d8a9b08ae 0x20bc2a0856a902b 0x15ae4348895109e 0xdfc34f8b011029)) (q (w 0x2a6c46e845b08ae 0x7d40a289b6902b 0xbb4453889510d2 0xd2417f81d9051a) (w 0x12d47758c9b0cfa 0x28942cd8e4f1782 0x22fc40a8a1d0c4a 0x22f41bf869f1842))) (q (q (w 0x237454d845b08ae 0x177c5c441d9849a 0x197456b865f0c62 0x366438b42ed9f4a) (w 0x194c77d48159536 0x18c32c482f85da 0x2a6c0188815105e 0x18e46e81d91a26)) (q (w 0x20be75485df1a85 0x7a24dbc6530d99 0x2a6c3778a351b32 0x287420084171713) (w 0x10f42cd85e1170a 0x26dc7548b5d0cb2 0x76417680631366 0x93446e80311536)))) (q (q (q (w 0x32bc38b4063865a 0x15443768aab0d92 0x26920ecca9b0d3e 0x344c366424d905e) (w 0xdfc2ef80ad105f 0x9344bb8c3307ce 0xcb40ec8a9b141e 0x25de5be805083b3)) (q (w 0xc446e81d900c5 0x2374689881480c7 0x26de547806283b3 0xf4c19d8a39114d) (w 0x1bb41a48a950c1a 0x26942598da50276 0x18c46084bd1536 0xfcc4db83e706fe))) (q (q (w 0x12cc662849a8677 0xc44d28a271b0a 0xcec54d89b700c6 0x3ec219dc8dd065a) (w 0x16344538e770ede 0xd24306828d066e 0x3de4599867d0cf2 0x3bda3b7c8c11536)) (q (w 0x3f743794b7d8622 0x351c5be81e90c66 0x242c7b1876f0b3a 0x12f454d84571a22) (w 0x2df60318a0f0966 0x18c54d86331529 0x54c0098d5697b3 0x34e46368cdf02a2))))) (q (q (q (q (w 0x1c6c4cd89eb0666 0x299411b87e50fbe 0x11d454d86d1114e 0x2304462858f1176) (w 0x28d40f44013917e 0x2a6c36385e10ca2 0x4c1b0856a8ca3 0xd2446288bb1536)) (q (w 0x87c18a865b0c1a 0x1bb435782cf03d2 0x13a45ec86510d86 0x242c221833b117a) (w 0x128422b8c711a22 0x10f45be8a0f097a 0x237454d803100c6 0x12cc5be85990cf2))) (q (q (w 0x115c5078d11097a 0x18c54d88dd087a 0x1b04379456b865a 0xbb432c86bf0bc2) (w 0xc454d84570c62 0x1ba2328c33b00c6 0x10045c28a9b0caa 0xdfc25e80310676)) (q (w 0x15ac4db8cf50ca2 0x19e4009465580c6 0x178432a865b0c1a 0xd841b1836503d2) (w 0x13a454d81a30692 0x1243578599117a 0x100400180312166 0x12cc25e84a10676)))) (q (q (q (w 0x33d4328837f097e 0x4e031856b136e 0x6f443f8e0f153d 0x110c00981db10d2) (w 0x213c0018b851c22 0xcb43288c710802 0xcec45e80311176 0x26dc031856b19ea)) (q (w 0xcb2009c8dd0bda 0x18c54d83e91a22 0x4c46040318ad6 0x76437640138062) (w 0x18c41bf84bd1ec6 0xcb45be8b5d19ea 0x26dc0318a9b11ba 0x2dfa009c0130ad6))) (q (q (w 0x28e2018c8e51f62 0x18e30685310276 0x11ac259830509a1 0x18c5c341bd89d2) (w 0x17cc3ef899b037a 0x319c45d843d07a6 0x320c45386310c1a 0x26e4462858f0692)) (q (w 0x189446082cd0b32 0x1bb40ec8f63117e 0x2e2431981e91e4a 0x4c1968fe31536) (w 0x1bb40ec86c911ba 0x2e2431981e91e4a 0x4c46e832d1fc6 0x117c19640639536)))))) (q (q (q (q (q (w 0x3c9474841bd8026 0x2a6c32e828103d2 0x4c1968fe3037a 0x194c03341d991ba) (w 0x10fc3628fed15aa 0x76431986e303d2 0x18c54d80ad1782 0x4c1968fe3037a)) (q (w 0x18c468a401391ba 0x18c00984bb1536 0x3a72033c32d037a 0xcb400980671d52) (w 0x4e0de806311ba 0x10fc63389011c21 0x19e00988b880c7 0x30dc3068bb50f49))) (q (q (w 0x2b62c78389173a 0x1f2c51e82371da9 0x6f62c780670b4e 0x76623d829d0f59) (w 0x76e11d82331d69 0xc161998fb51cd9 0x1f943f1871b0f62 0x1b440ec81db1daa)) (q (w 0x12b4335433b87b6 0x11c43ef87af13d6 0x1c140ed89af1daa 0xe3419d815302a2) (w 0x2a6c36881bd070a 0x163c033832d0c7e 0x337c2568a4a837b 0x17cc3ef89eb0a32)))) (q (q (q (w 0x54c11d83048677 0x7660a881d88477 0x11c4292833b0a3d 0x764388880b0f0a) (w 0x169c00a83850476 0x1c6c3e687b10b52 0x17cc3f287df0fc6 0x19642df86bf037a)) (q (w 0x22ec63384050c62 0x2a6c368858f015a 0x2374357832d09d2 0x316a056c06707b6) (w 0x35ec40b8c67015e 0x22f405688c50d26 0xcb446e80131536 0x21741e586c6815b))) (q (q (w 0x26e433c8cc5017e 0x31fc21b40af8d26 0x18cc17f821f03d2 0x1abc32c865f0d8e) (w 0x230405680af0c7e 0xcb41928599117e 0x35520deca9b11ba 0x6f20ecc9a51a96)) (q (w 0x384c2828c4b0dc6 0x7641bc837b0796 0x23042cc80ad015e 0xcb446e80131536) (w 0x166a056c325117e 0x1bac30088bd05e2 0x14e42ae8417134a 0x18944b78d4b0d7e))))) (q (q (q (q (w 0x2a6c0568c2b1a22 0x2b619688dd0026 0x19c057c36d1239 0x1a4c3718c4a837b) (w 0x2b40de88a683b3 0x229c11b874c815b 0x92c6bf8529068e 0x7ac1008003000a)) (q (w 0x19f41bf83bf0b76 0x7a437682c70976 0x3be410f8ef3102a 0x31bc2c6859d0d26) (w 0x183431888c118ce 0x2d74693896f04f2 0x2a6c05685d515ae 0x2b619688dd0026))) (q (q (w 0x2fc0f4831512d5 0x2a6c4dc8679058e 0xa643fd40bf91ba 0x4c4b841bd83ea) (w 0xbc650f88be8477 0x2c3419982371181 0x229c1968a9b0692 0x18345ce82f0860b)) (q (w 0x140445d806709d2 0x344456588bd1182 0x2314009890b08c2 0x39bc25984bd0cf2) (w 0x2a6c46e832d015a 0x2a6c0568e6f152a 0x1dbc2ce42f1865a 0x12f42598d1105e2)))) (q (q (q (w 0x2a6c11d8e6f08c2 0x2b4485832d11ba 0x213c06d8894815b 0x96c12a833285e3) (w 0xe1614c82ea8677 0x11d43e2858f0f25 0x16b417f8a848797 0x2c5c0fa858f1d32)) (q (w 0x23042ce8c7b117e 0x13841c086630026 0x10de05684e301a6 0x2cbc23dce950d89) (w 0x2c5c7278b5c8ad7 0x10da328c56b0dca 0x2a6c32884379852 0x138c0828013112a))) (q (q (w 0x10dc54d4651815a 0x39bc4f84437912a 0x2d7480a8e651fba 0x1a7c3778437162e) (w 0x41454d80130ad6 0x195632880ad09c6 0x41432a84371f21 0x22ec2b584e30d3e)) (q (w 0x4c54d847511ba 0x416235832d015a 0x20ac303800707f9 0x28944b6836d10ba) (w 0x166416381e90c4a 0x19e42f085d50cfa 0x23144d989c50d26 0x10de05680131536))))))) (q (q (q (q (q (q (w 0x11ac28a810511ba 0x18d48094105865a 0x1a7c1b38d9904c6 0x2a6c3748a350dde) (w 0x28340ad8bfb0026 0x2a6c009852d0a62 0x3c9421a86ce86cf 0x6f232fc0ad1536)) (q (w 0x31ec11b88bf0b1e 0x2314056859d1182 0x384c231823a837b 0x22f4360c367134a) (w 0x11ac08288dd1536 0x26942ef8d43065a 0x41446e88bd06ce 0xcb40568a9b08d6))) (q (q (w 0xcb436088dc820b 0x26942ef8d431536 0xcb40568a9b06ce 0x163c525436791ba) (w 0x2f5436288bf0d02 0x2304306837b0936 0x2b44e2859d118a 0xffc00383d311ba)) (q (w 0x4c54d86250c62 0x1b0464b837e8d83 0x2a6c46e80ad0c62 0x1bb470b86ce8d83) (w 0xdfc4d2869f02de 0x2a6c70088dd015a 0x237405686c48d87 0x22fc3fe88948e9b)))) (q (q (q (w 0x5bc5ea8b19114e 0x1a8437181d903d2 0x1b0c1bd874d0d02 0x2714462859d0d82) (w 0x183446e80ad0026 0x189446086310c66 0xa64502416f9536 0x225445d88a70712)) (q (w 0x120c4628c830b1e 0x33140f488bf06de 0x17842ea837f134a 0x23040b785bf0bbe) (w 0xcb431986310c4a 0xd9c54d88dd020a 0x29c02082f682df 0xc1419785a90bf2))) (q (q (w 0x1ffc38d892f1466 0x229c33582371006 0xd241af858f04a2 0x231434088c103d2) (w 0x316c6068a350dde 0x2694662859b117e 0x177c2f085d5174e 0x76654d88dd0b7e)) (q (w 0x155417bcc090ddd 0xbdc54d43059536 0x1b0637286c485ef 0x225413c8fab0379) (w 0x1bac340836f17ca 0x2e9c17b85270d82 0x237405689c5060a 0x2f920dec8a71536))))) (q (q (q (q (w 0x6f40f489a51932 0x237454d865f015a 0x8ee737823a837b 0x6f4374869f0cb2) (w 0x4141b3816f03b2 0xdb454d88dd065a 0x19645f18e4e82df 0x125c3628bcf0dca)) (q (w 0x237405689c5096a 0x39bc80141bd9536 0x1ba4377869f04c6 0x196432d8a9b015a) (w 0x5bc46e832d037a 0x7667398496837b 0x2a6c59986e90d3e 0x177c0b780ad0026))) (q (q (w 0x237419681bd0baa 0x26cc40a8e4085ef 0x12d41bf841d03b2 0x177c2f085d505ee) (w 0x2b40098a9b037a 0x6f60b788dd065a 0x2b454d80bf1365 0xe3482940bf91ba)) (q (w 0x1ec440485a70a4a 0x1f7c3f186910f9a 0x23142c785f31496 0xae464188a7017e) (w 0x1664250869f096a 0x17541bf81e9117e 0x1b442df85df0bc2 0x2374357832d1536)))) (q (q (q (w 0x292a05fc8c107b6 0x23141ed858f150e 0x2a6c46e80ad138a 0xdfc1cd849685ef) (w 0xbdc45f8c210b6a 0x230405f89c50b3a 0x183431986310c4a 0xcb40568a9b037a)) (q (w 0x5bc45e88dd020a 0x18942ce8c7a817f 0x6f411d8b5c837b 0x5bc05f84370cc6) (w 0x2b454d88dd1842 0x1f745c441bd865a 0x18045cb8415082e 0x8ee46e80131536))) (q (q (w 0xe241318e531b59 0x28d445d868103d2 0x2a6c32a86ef0dd2 0x8ec460858f020a) (w 0x6f445f86630b36 0x5bc46e80bf086e 0x1a041e54305865a 0xd9e32a86e91176)) (q (w 0x22f454d83050886 0x166c11d88c1117e 0x2fc21b8663037a 0xc16196816f11ba) (w 0x22fc45e83671535 0x6f42cd823b1182 0x237405f84370cc6 0x17845dc832d02de)))))) (q (q (q (q (q (w 0xc1619688dd060a 0x22ec3408a5d0fa1 0xc1429c86511252 0x8ec46083db0b1e) (w 0x22fc45e8105015a 0x10dc33181bd0b36 0xcb40b788dd017e 0xe242b588ba8477)) (q (w 0x1a043ef87cd0b4e 0xbdc52585f30b7e 0x189446083db0b1e 0x6f445f823b0c1a) (w 0x5bc45e80bf086e 0x2b40098a9b11ba 0x384a009c105065a 0x175459540ad8c66))) (q (q (w 0x4e009891c817f 0x324a082c69f1601 0x740c5416f8c66 0x25cc1158139026e) (w 0x2c64141831b0056 0x326c2ce418b8bc2 0x6f62f089c51642 0x7a2009c01300cd)) (q (w 0x1a8445c8a0f1a4e 0x19e5978c21037a 0x18cc68986a103d1 0x8ee32c86cd0d8a) (w 0x8ec2f0863303d1 0x8ec2f081e885ef 0x1bbc34f8d52860b 0x366411d85df0dd6)))) (q (q (q (w 0x109217bc2f7060a 0x3ba41b68f2302ee 0x194c6f884b505da 0x9345e086310c4a) (w 0x8ec2ef8c831cd2 0x1b2416782c703ce 0x1c9a0bbc2f70d42 0x18943068013186a)) (q (w 0x1a84364843502ee 0x2f046f8417785ee 0x3e6c0bb8f791512 0x3fb436482cf0622) (w 0x177c2f082f70d42 0xbba033c0670476 0x110c70e81778026 0x283a11dc06708be))) (q (q (w 0x22b2082ce4f020a 0x9fa126c7bd1222 0xbb629c827f9f26 0x1b3a11dc0670476) (w 0x1b943af85e11caa 0x3ac17742f78dce 0x117c00982f706ca 0x116c08242f78886)) (q (w 0x1894727410585ee 0xbb4082827e85ef 0x10545aa406780ce 0x97c37741058c02) (w 0x9fe3198a1d1056 0xbb633689eb1049 0x16d2182c0671171 0x209a196cb2b077a))))) (q (q (q (q (w 0x15146b9436793be 0xf2e3d384d6871b 0x135a212cdf50e4d 0x197221bc5250866) (w 0x29c4413449788be 0x19460128ca68ad7 0xa601480f912f1 0x23c232ac53f0b0d)) (q (w 0x6c438c865f8026 0x17c23080988d83 0x1b3e1678ec88d87 0xa1a372c5af0d89) (w 0x1b32373c1e503ce 0x209a169c6c505a6 0x2eac411474d9466 0x26ca3afc60f0df6))) (q (q (w 0xf9c6cf476f98e2 0x1e4e4a3843d087e 0x2a9a3d2c4550b11 0x117453147ad8276) (w 0x1ef6225858a8f5f 0x14923e5c5410a45 0x79c31c47d18cd2 0x1f763cb88f08c73)) (q (w 0x8a3efcf4d16b9 0xf6c2b547e5804a 0x128c01e877a8ad7 0x2e2c57b8b3b014a) (w 0x1ccc478800d0f62 0xbbc67483b5027a 0x1fee58f88be8947 0x1ff627584ef0f09)))) (q (q (q (w 0xbba3e2c7dd0f89 0x1f2a3ffc6fd0a9a 0x314c47847cb828a 0x1a0c40e48038712) (w 0x10fc1df8cf4902b 0x399c2984817887a 0x4c39348238a5a 0x1d363a685f890bb)) (q (w 0x31b426a88d91109 0x239658a8f7091bb 0x2c4a480c29912c1 0x1bec4784911930a) (w 0x25e668883049253 0x2d1a4c2c01316ed 0x97c30149b78c4e 0x183c7834a058dde))) (q (q (w 0x26946708a24941b 0x3eb251ac45b141e 0x10546094a4b87e6 0x26c605a89b094c7) (w 0x25ba532c1d31cc5 0x242538cfa50446 0xde45d04a8588ca 0x2a2607c8fb6950f)) (q (w 0x2a567d28c1d05ed 0x4bc09983cd14ed 0x2a6e0ae819a94ef 0x2220c7c18f0329) (w 0x14ac3664089811a 0x3e0a046c6c70d3e 0x163c17641959216 0x14ae2258ade85db))))))))) (q (q (q (q (q (q (q (q (w 0x266c6748eab09a5 0x1c443fe4a9f904a 0x106e20d8e9e95ab 0x197a57bce491175) (w 0x12dc24e4b1398a6 0x2c7e69286c9162b 0x33e2595c3f10c0d 0x6ec4da8e1d02c2)) (q (w 0x6ec0478e1c9677 0x20a64148de0968f 0x2df60018055216d 0xc725bfc53f1705) (w 0x1a545b18f630a16 0x2e160f181e70c6a 0x3d8a52ac37d14a9 0x14425c3c3110d2e))) (q (q (w 0x3d8c80a84bd13ba 0xebc1d986488a23 0x2e2606d84d493bb 0xc8594b9d89e6) (w 0x25164a284409743 0xdfa488c9110fed 0xbb44624bb5928a 0xbb600988c1117e)) (q (w 0x248a5dcc55519a5 0x251c21f492389e2 0xdec34f8f9a97b3 0x3026278858697f7) (w 0x304e1bd84831b49 0x19a60ec1071add 0x19f2033c42b18ce 0x26d2610c6990912)))) (q (q (q (w 0x1a4c33c4c2b91a2 0x30de08a9076986b 0x3122612c6fd1849 0xa0c1894c498aaa) (w 0x312e0e78df68627 0x19523d2c7030f49 0x1c0c3de46558dfa 0x21638080848f7b)) (q (w 0x1d92378c9cd0de1 0x15146504765939a 0x27360f18b7c8a8b 0x15ea2e8caed0ba1) (w 0x4c103457b86f6 0x2df60e08bfc840f 0x2bf25fec6fb1809 0x1bfc3fa46fd8dfa))) (q (q (w 0x16861bd85a08feb 0x1bba0c5c1d30315 0x74c6f14afd8c62 0x237626488dc980b) (w 0x3042629c37b08c9 0x4c5f54c118e06 0x216357808497d7 0x30ba37fc6ff1805)) (q (w 0x1be440a4c038026 0xc461888fba8df3 0x1682381c7031871 0x70471745a188c6) (w 0x20561be8c528383 0x3b92156c0130559 0x2e1431d4c2f8a12 0x390231dce6515ae))))) (q (q (q (q (w 0x225c2c6ed0846 0x377c2738169074a 0x10f261cc48f216a 0x370a629c90d1a62) (w 0x4ec79a4c7b86a2 0xfea649c5250a3e 0x39e417743fb882a 0x111e223867c85df)) (q (w 0x2d523edc6950fb5 0x418432c4c978c7a 0x385431381050cba 0x5e402281a49933) (w 0x413c0cf417982fe 0x176480885b69937 0x329e184881e9943 0x19fa65ccf2d048d))) (q (q (w 0xa8a669c4930562 0xa8e17582e90576 0x7a266fc53f17f9 0x344e7bc8b3304d6) (w 0x34560dd81a11369 0x2e5a2a0c5410945 0xc2448f4d319932 0x223c424888b1062)) (q (w 0x2cca418c88710f6 0x3d2424cf7904d6 0x246c5e5491f81e2 0x350e29f88d69797) (w 0x3026a3c0131a9d 0x1a6c6c440c181e2 0x5e60bc819e9a9f 0x13426a1cd431195)))) (q (q (q (w 0x381429b4d538712 0x39343054d558a66 0xfd44b24d738c02 0x10ec1c085aa92cb) (w 0x110c4a681f50c8e 0xbac4cc84d68877 0x14fc51288c89333 0xdbc70e4d878a72)) (q (w 0x2d665ac86069b3b 0x354625d890b1aa1 0x307a6d6c0e71175 0x2c846b94c1f87f2) (w 0x1a5c7424dc38b2e 0x138c6d185309bc7 0x41b42478b0b07f2 0x940e881309b47))) (q (q (w 0x241c2048abe9beb 0x38166f18d729bef 0x161c2c584491e7d 0x2f0457e837e9c1f) (w 0x3a407089fa95fb 0xe042684e2f860e 0x2a6e0618a9a9c93 0x31d2509ca130dc1)) (q (w 0x19d272ac5d51aa2 0xc5c27284e30b62 0x350446345b181fa 0x19d600988c3117e) (w 0x33c632c8cf114cd 0xb4609b82d10261 0x22b409f8f0110cd 0x1a4c5554d419dea)))))) (q (q (q (q (q (w 0x399e11b8bf89cc7 0x1db43e78a231be5 0x398c0f44a239406 0x33561ca8cd49ce7) (w 0x31da71dc0051c75 0x38478d4c778cc6 0x101c20785f29d0b 0x85410685a8880f)) (q (w 0x28163168a049d23 0x1b224dbc37d136d 0x1224667867d1962 0x116c5078cbb0d2a) (w 0x398c38b4cb187e6 0x1fba38bcf791366 0x140c27149b38b2e 0x36cc6114e99890a))) (q (q (w 0x36ce2cb839b1cf6 0x121459f8d7b1e31 0x3a7e2ad8fa29d3b 0x3262755c9bf07a9) (w 0x41443644c99981a 0x3aee75e884e9d6b 0x3af6458858f115d 0x24aa721ce43113d)) (q (w 0x8dc4a64ec789e2 0x333c713837e9d93 0x3b960098f709d9f 0x3c03683b9013d) (w 0x6c408f811d05d2 0x3b944a587230ec6 0x4c2c58587081a 0x351c06b8c3709fe)))) (q (q (q (w 0x2de444a88c7109e 0x4764248716813f 0x47e3128bb7172d 0x382473282171ded) (w 0x24d426782e8842f 0x16a42ca87c91e86 0x3dc43b18827125e 0x1c5e2e090648773)) (q (w 0x1c8e349876f1561 0x2ac66be8e7b06fd 0x356a5dbc2f712dd 0xf6c5824d478a7e) (w 0x39ee27f8b06960b 0x3bbe46380f7109e 0x682779c0f30371 0x1c02980cf05aa))) (q (q (w 0x13cc65b858a819f 0xf4c11b90c30bf2 0x208422088a70886 0x16f42c6801306d6) (w 0x386442783a303fe 0x32de626892485ab 0x166445e82ad1ed9 0xdfc1f483e71182)) (q (w 0x251c69b8821087a 0x22f270cc36f10fe 0xa341568ab70f5a 0x230416a8599167e) (w 0x229c1b7887f0026 0x32dc0ba42ad86d6 0x1eb61bd8eaf0912 0x5e4187826903d1))))) (q (q (q (q (w 0x3240978029033a 0x407c07c802503a6 0x1edc4a887e08053 0x213c86184f301b2) (w 0xa2134c87f0026 0x940e980c92072 0x22f40a7826901f2 0x128a014c87f114e)) (q (w 0x21fc00989b510aa 0xa407cc869117a 0x22ec70c82ad0f5a 0x9a61b588a706de) (w 0xb5411b8b71117d 0x3abc6aa88c107a6 0x22ec009817501f2 0x9a446288a706de))) (q (q (w 0x340c46340f986d6 0x2a2c5b0833b15f6 0x11ac25b84b30b4e 0x14b41c0845f0276) (w 0x102c220843d1aaa 0x163c5b88e7707a6 0x22fc4978a330eda 0xb5411b88270e4e)) (q (w 0xa41e18c4d1182 0x22ec009837b06fa 0x9a446288a706de 0x2dc2014c0f906d6) (w 0xf4c1f488c1046e 0x208421e837f117e 0x231401489471a6e 0x4c1b588a704d2)))) (q (q (q (w 0x1a443f40298012 0xa6014883706de 0x3e6461890514d9 0x4c20bac3670c9d) (w 0xe6448c42698966 0xb563fa88be855b 0x24aa187c6931709 0x128e22183678026)) (q (w 0xdfa3dbc3e919ad 0x246677686c9098a 0x140018c1d0051 0x20dc2b288c29257) (w 0x9a625c82688acb 0x2692083c10714a1 0x2d452b4a519d96 0x15c4bb40b58172))) (q (q (w 0x17aa02bca7907d6 0x180a114c3cf0452 0x3e747a043cfa00a 0x3ea24bbc237129a) (w 0x25dc13d8a6d84fa 0x2a4433e49779e56 0x282c5824b859a36 0x36fa47cc8b511f2)) (q (w 0x16da505cdcd09be 0x746b74b059eb6 0x2d9a65bcde11bd6 0xf547558a0f1216) (w 0x138c22386c896cf 0xdfc223c4850d2a 0x20be2f0882e9a07 0xdec2808485162d))))))) (q (q (q (q (q (q (w 0x40c07f817a9a6f 0x38662478c391566 0x346e1598d1b1da5 0x2ed2755c1cf1b9d) (w 0x260428f4bb5873e 0x2d6c2428bb49303 0x1b9637284e09d97 0x319c1bf87db09c1)) (q (w 0x13842d789968fb7 0x16bc05b84e69da7 0x334a776c6790cfa 0x1afc2708ed30b5e) (w 0xa947b64ed39dda 0x3cfc57983e09ddb 0x3bd63c8853f0a96 0x3f1a612c4f11849))) (q (q (w 0x3b9a77dc8271466 0x18cc3774eff8ab2 0x2942924f0186be 0x23c43d881490e66) (w 0xe2427884d48e67 0x3c1e1e98ae29e07 0x1ffa785c30905d1 0x13d45c44f158896)) (q (w 0x3c660c68a249713 0x10da28bc517120d 0xcb221bc47701be 0x36aa78dcd270baa) (w 0x88c6944dab872e 0x34a60a288688447 0x1df414a84730ce1 0x1fb43f387e90e0a)))) (q (q (q (w 0x96410986430c46 0x2ddc1d9803d0022 0x280c413892f1d5a 0x163c3a6840b0e4e) (w 0x102e2c68d2c852b 0x1d7a239c3531035 0x1f7471c47278d06 0xb2e2c782ca8ebf)) (q (w 0x1bee37d83531ee9 0x364a3bec60d1ef9 0x23123eec597181a 0xf7448347e79c4a) (w 0x200c26b84ef0b02 0x23c43d387970712 0x15f426685208fd3 0x241c2bf852296ef))) (q (q (w 0x147c03b8ac4920f 0x2b1627784eb0afa 0x34b629d853d135d 0x2b1426b80a116ed) (w 0x1fa2050c3891aa6 0x1ec405084cd00ee 0x160a050c8f10f4e 0x25f44d745178a2e)) (q (w 0x145c22484450afe 0x11b432f87b112f6 0x33c62545178712 0x312c25f80ce8fd3) (w 0x11142c140cf82b2 0xc3c46248f18a7a 0x25f66338d02861f 0xdfa562c05f15a5))))) (q (q (q (q (w 0x23124e0c9471382 0x8dc5b5433d867a 0xa3c14b897696d7 0x2dac3a98a330532) (w 0x273a147cf71104e 0x25de2ab855318ce 0x10925b5cdc71189 0x2dde14c890116f6)) (q (w 0x23125bdcab11b45 0x1c042c545cd8b9a 0x1d3c4cd85708e03 0x240c21f83d48e9f) (w 0x19fe33f88c49a07 0x364e32e8be51c9d 0x19fa6e3c991065d 0x3896235858d0cd2))) (q (q (w 0x2312511c5391445 0xf54599497592ea 0x3c8e6338fda9c73 0x3512792c5db1f81) (w 0x38ec4624d4598ce 0x1dac40c86669c77 0x199e0098bab1eea 0x1ea669387a903d1)) (q (w 0x8a42f582270271 0x5d60098174844f 0x3cae13282631765 0x4c2a186191039) (w 0x10de0a484368a87 0x2b223fdc7fb1185 0x424a34ec7810d3a 0x239240ec3f5189a)))) (q (q (q (w 0x4c480829904ea 0x26ee4dd88c491cb 0x1b32796c5971bc5 0x28bc6744f319916) (w 0x28be00984ff194e 0x2312653ce93111d 0xa94462448f891e 0xaa615488c4854b)) (q (w 0x2312155c2ab1189 0x1a6c46246978d2e 0x19ee33d88c48d37 0x231233cc6791189) (w 0x165c462467d8cfa 0x1aa633186a88b2f 0x2312355c6630d55 0x198c2ce495f92be))) (q (q (w 0x19de33b88c48b3b 0xad2339c6731189 0x198c24e42b58cc6 0x162e009858a893b) (w 0x23122c3c0130b0d 0x1a6446246938d26 0x1aee00986ba8d33 0x1ada35ec0130d79)) (q (w 0x4c35c46b78026 0x121624288c48d73 0x2312244c4891189 0x198c24d448d891a) (w 0x127e331849e8937 0x231224ac4951189 0x4c32644938926 0x192600986488c9b)))))) (q (q (q (q (q (w 0x1b8236dc0130db5 0x4c32546e18026 0x1b7600986dc8c97 0x160a2c4c0130b11) (w 0x4c36f45838026 0x1a5634a88c48dbf 0x2312158c2b11189 0x4c32742af855e)) (q (w 0x29ae53588c48c9f 0x166a520c6631481 0x198c515459b8cc6 0x2a063318a809457) (w 0x2312674c01319d1 0x2d044624aa7954e 0x21be009886e9683 0x239a599cb331189))) (q (q (w 0x4c3f048e78026 0x2b9e0098ae68fc3 0x23123dfc0130f7d 0x198c5d847818f02) (w 0x2f3e3318bce9763 0x23125b1cb631189 0x2f844624bf197e2 0x245e48b88c497c3)) (q (w 0x207a5d5c0131755 0x4c5de481f8026 0x1fe63fc88c4977b 0x209a412c0131049) (w 0x4c56048278026 0x2fbe0098bee9583 0x23124b0c01312c1 0x2cfc4624aa5954a)))) (q (q (q (w 0x2d4e5a988c4967f 0x31d255dc0131575 0x331c4624c758cc6 0xbce17988c4998f) (w 0x2f425f6cbed1189 0x4c67e4bd18cc6 0x240e48188c499fb 0x30ca65accb51189)) (q (w 0x198c6424c338cc6 0x30fe3318c3e990b 0x2312662ccc51189 0x198c5e44c8f991e) (w 0x35766ae88c49793 0x34fa6bdcd7b1189 0x35f44624d3f8cc6 0x348e69188c49afb))) (q (q (w 0x23126e4cdc91189 0x2e3c4624125824a 0x36566ca88c4971f 0x1d52703ce071189) (w 0x198c63947558026 0x32463318c9098e7 0x2ba256ec66315b9 0x4c4984ae98026)) (q (w 0x2bee0098afa9263 0x231272cce591189 0x395c46249b99372 0x2ca659488c49caf) (w 0x15ba749cee31189 0x198c3c7456f8026 0x390672088c48f1f 0x23126decdbd1189))))) (q (q (q (q (w 0x198c3534bf797ee 0x34d63318d348d4f 0x2312771cef91189 0x4c7ba4dbf9b7e) (w 0x3c4e78988c49df3 0x2312788cf111189 0x30b44624ddf9bbe 0x3c3e78788c4985b)) (q (w 0x231246dc01311b5 0x3ee44624f359ef2 0x3d1e7de88c49e83 0x2312593cb271189) (w 0x2d0c4624f4d9eda 0x3e544624b438026 0x2dbe0098b6e9ea3 0x23120eec01303b9))) (q (q (w 0x28c44624d659aca 0x2dc60098b709463 0x16125c1c0131705 0x4c30f45858026) (w 0x2e2e0098b8a8c3f 0x1e8a5fcc01317f1 0x4c42d47a38026 0x2df60098b7c90b7)) (q (w 0x2c0a423c8471189 0x4c6004b038026 0x3d6e3318f5c9803 0x231276bc6631dad) (w 0x4c49a4ac99592 0x35a60098d68926b 0x300a2e8c6630ba1 0x4c06a4c038cc6)))) (q (q (q (w 0x15de2bb88c481ab 0x2312655ccab1189 0x198c567446f88de 0x2be60098af8959f) (w 0x31223ddc0130f75 0x198c2134c498cc6 0x21d63318874884f 0x31421e1c6630785)) (q (w 0x1fbc4624c518026 0xf561ea88c48fdf 0x23124cbc9971189 0x40bc4624f5da0da) (w 0x273e4e788c49ebf 0xe323b5c0130ed5 0x23b21c6c8c50026 0x198c67348ed8cc6))) (q (q (w 0x3a060098e8099cf 0x23120ecc66303b1 0x30d44624f619fea 0x27164e288c4986b) (w 0x3b72725ce4b1189 0x1dbc4624edd8cc6 0x240600989008edf 0x200a714ce291189)) (q (w 0x4c3a648038026 0x15ae009856a8e9b 0x1f122a0c0130a81 0x4c60447c58026) (w 0x2a7e0098a9e9813 0x23125bfc01316fd 0x18ec4624b87970e 0x2c7e3318b1e8c77)))))))) (q (q (q (q (q (q (q (w 0x2772176c66305d9 0x198c5dc49dd8026 0x34963318d249773 0x2312617cc2f1189) (w 0x4c2124c399872 0x308661088c4884b 0x2c52414c6631051 0x4c63d4b158cc6)) (q (w 0x340668088c498f7 0x23126aac6631aa9 0x39cc46248499092 0x368e6d188c49ce7) (w 0x23126e1cdc31189 0x378c4624d4f9a9e 0x344e68988c49bc7 0x284a55bc013156d))) (q (q (w 0x398c4624a138026 0x383e0098e0e9cc7 0x2312177c01305dd 0x32c44624c1f983e) (w 0x334e66988c49963 0x2312702ce051189 0x3a7c4624b6796ce 0x36ce6d988c49d3f)) (q (w 0x3952391c7231189 0x3bb446246638cc6 0x399e0098e669cab 0x23124d9c9b31189) (w 0x2e144624ab19562 0x1f6e3ed88c4970b 0x2312505ca0b1189 0x4744624ecb9d96)))) (q (q (q (w 0x111e22388c4823b 0x231274ece9d1189 0x3a644624aa19542 0x3ad675a88c49d33) (w 0x231269bcd371189 0x1eb44624e199c32 0x3b4e76988c48f5b 0x1cca776c0131df5)) (q (w 0x4c1dc47338026 0x3b1e0098ec68773 0x231214ac0130529 0x4c3af41998332) (w 0x1f763ee88c48ebf 0x145a050c0130141 0x4c47845178026 0x25f64be88c491e3))) (q (q (w 0x2312147c013051d 0x4c5bb497792ee 0x2dde5bd88c48027 0x23125bdcd031189) (w 0x38e44624d039a9a 0x1ea63d488c49a9b 0x231271cd03b1189 0x3cb4462469d8d3a)) (q (w 0x229c59c88c0918b 0x8a77dc8bd10fe 0x427c28984d9079a 0x19d61e086748a27) (w 0x27ca796c46b148d 0x2a4a4f9c1690922 0x18c47534a938a72 0x3d4a753c6ef0dda))))) (q (q (q (q (w 0x23a27a9c8270b1e 0x199436e4f6589e2 0x22e42a288689edb 0x166459345459182) (w 0xb142124f71970e 0x3b9438d82931f62 0x363c0bf81a09eeb 0x21de25888769b1f)) (q (w 0xc427bcc5c11d59 0x4194449431183ca 0x33a27bdc8b1115e 0x18dc55a4f7d8a72) (w 0x225414c82ec8c6f 0x3e3683288949f07 0x23027c8ce3119d1 0x21ba7c6c8bf1f1a))) (q (q (w 0x6fc4444f958532 0xa6455b4f9b90e2 0x19f4340881e9f47 0x25ec5af85729f4f) (w 0x42422b9c65f0f62 0x15342394b5f86f2 0x2a5e54b8c3288e7 0xdf41f685551865)) (q (w 0x3eb6059849a9f53 0x34e47d8c99b1049 0x3ede3dc858a9f6b 0x29da57fcaff09a9) (w 0xda2261c37d0986 0x3ca27dcc26306da 0x3eee04780911cde 0xda205dc0bb0cf9)))) (q (q (q (w 0xa3433e4fbd84c6 0x20bc2ef82d29f83 0x3f1e1e98b8e9f8b 0x5da7e6c53f02ed) (w 0x13c44634fd58da6 0x3f960758ce91fb7 0x22ec1408a4f1782 0x1a645b38d93141e)) (q (w 0x2a463498a910a72 0x212472082630319 0x19627f3c633031b 0x20da787cf0f1e22) (w 0x13c440888b9089a 0x3f92408c6590b7e 0x2f942ac85390502 0x3c3c4d286331176))) (q (q (w 0x231a787c633134a 0x4cc5bc88df1242 0x1e6c43f81b70366 0x1a04299813b1ffa) (w 0x78c0f3831f195e 0x22ec0b780eb0886 0x39bc6dc8f5d0a1e 0x2f9416d8d99141e)) (q (w 0x2d4c78786ef04c6 0x634772894b0c66 0x110c709418d8c66 0x18cc29c89a502ee) (w 0x118e2318cac8367 0x177c23180eb0365 0x6ce2ac8633134a 0x2c0c337813b0a69)))))) (q (q (q (q (q (w 0x366420a88a70532 0x2e9c41289eb0d02 0x18cc37783490bbe 0x6cc657818d1e02) (w 0x6cc37782630cb6 0x236c46041b38c66 0x6cc3c783490532 0x1e3c1af88a7031a)) (q (w 0x229a20ac18d0366 0x12dc6d2813b1606 0x2f9420a8f1906fe 0x1e3c1a4835f04c6) (w 0x18cc0c681b31892 0x22d4455881e831b 0x33ba0d9c86f0532 0x18cc3c78bb106ca))) (q (q (w 0xa64212441586f6 0x6cc45584cd0a6b 0x6ce45d88c7103e 0x110c65785391ab5) (w 0x3ac46382810cba 0x1a0445d8633156a 0x6ce0c684150366 0x1a9a20ac3650f1d)) (q (w 0x6cc266c1e706be 0x13c435d41b38c66 0x1a0445d8825122a 0x196e46386330dd6) (w 0x19be14086331b25 0x3aea48ac26318ad 0x2e1433e80b70986 0x39bc34c86e9096a)))) (q (q (q (w 0xd9418f80eb122a 0xb6c0d9865b06be 0x6ec31981e303ce 0x6ec48d8dd28367) (w 0x118475d8e6f01ee 0x6ec07589b5122a 0x78c0f3831f06ca 0x283c678431f85b6)) (q (w 0x1bac1ea8b670d32 0x196e319878f0dde 0x6ce0c681b3063e 0x246e7866f01d5) (w 0xf6c574466f8376 0x22f4460886910aa 0x22e4127826f00ba 0x18cc1408497152a))) (q (q (w 0xdb44538007031a 0x275453b819e9243 0x248407580c302ae 0x6ec0d98a6105fe) (w 0x22e42268d5a82af 0x5bc29c8bc11486 0x22ec41b80eb118e 0x5f2490c18d0cb6)) (q (w 0x3bcc0128cbf06da 0x19bc00189210502 0x6ec530818d02ae 0xb472741578366) (w 0xa0402a808f012a 0x2046ad40558c66 0x56402c81a10a72 0x15441b80eb118e))))) (q (q (q (q (w 0x55c07980ed0012 0x63432d88bb14c2 0x1d320abc1bb0366 0x3ed41ed866f8b26) (w 0x230411688030e8e 0x2a5413788b90e16 0x39c183830309e2 0x22f402e8281092e)) (q (w 0x26d470e887f118e 0x196c45d863304a2 0x55e0ab81b3031a 0x3ac48a88551ba9) (w 0xd940dd818d118e 0x55e0ab831f1176 0x22fc25880a10a2d 0x22ec050c8bd10d2))) (q (q (w 0x26f441387951a9a 0xc20d9c8b910ba 0xa645818b0d11b6 0x1c6c45381b30b36) (w 0x18cc07584971dca 0xd947ee8349031a 0xc60ab835f04c6 0x28445d891b1071)) (q (w 0x18437788b919de 0xdb4453824f04de 0x1e544da81bb00aa 0x3aec42e89bd104e) (w 0xa0454a84971cca 0x6340ab803101d6 0x177c23140558c66 0x1845e0816e80c3)))) (q (q (q (w 0x4ec55b40618c66 0x1ac18240a18342 0x213c41b855d18e2 0x55c02a8061218e) (w 0x2841328e648367 0x325434088c11f06 0x229c14c81b30de6 0xdb43198e4105b6)) (q (w 0xc402a80611c3a 0x3bda018c1bb02ae 0x2b45e0405583c6 0x14e40bb406182de) (w 0xc403084430143 0x2f8c5e9406182de 0x55e0308414815b 0x22ec1ea839516f5))) (q (q (w 0x33a4604844309d2 0x1ee474f8afd02ee 0x55c37785391756 0x63401883650c66) (w 0x5da030c061118e 0x3d2c45f41578886 0x6ce2df88250f9a 0x16a4127c92f104d)) (q (w 0x22d44558f9084cb 0xc7e43b88e884df 0x9fc5cb842b12f1 0xc144858658882b) (w 0x1bbc7c685bf015e 0xb6c20a88a706be 0x20943e6859b0c66 0x133445340af831a))))))) (q (q (q (q (q (q (w 0x3e0a057c0af0c66 0xd2450e86eb0d02 0x5144808b03045a 0x63431982db117a) (w 0x18443480af0b36 0x1a045eb8054815f 0x51631986eb0f1e 0x1f3c20acd291179)) (q (w 0xb6c14c81450692 0x3b9438d80af00c2 0x5160c6882513d6 0x16745db8cef0ddd) (w 0x18cc02a85d51fba 0x13340a288a688c7 0x18cc16d80af08c6 0x1972057c061031a))) (q (q (w 0x21240a2c53902ae 0x21540bb44638c66 0x110c0308031031a 0x23e2266c6330cba) (w 0xc9445c8e3d1022 0x14e414080311522 0x299c5b388bb1056 0x2bc6778e41083a)) (q (w 0x63437584c10ac2 0x18cc26682630dde 0x1840c6841500c2 0x145e7f288ba899b) (w 0x393c53385df96ce 0x1bbc6c98cef0502 0x18cc453885506be 0x13340578061031a)))) (q (q (q (w 0x39041318462899b 0x2bc0188633099a 0x13364bd858888c7 0x18cc37482630289) (w 0xc423186811982 0x23841ea85168063 0x107432e82810a72 0x33bc37584c10ac2)) (q (w 0x390403086ef031a 0x2bc31980310692 0x197414085390bbe 0x1bac2608561083a) (w 0x390403086ef031a 0x2bc31980310692 0x18630e86e08063 0x3ed2057c44f0b05))) (q (q (w 0x3d445d84e901a6 0x10d4681891f1d46 0x5161b1802d0376 0x118e45c8ac11181) (w 0x11ac23a82ab0cf9 0x51431286e308c6 0x22ec2ac88bd0a72 0x38745e0802d1796)) (q (w 0x5162ae90c30376 0x100471089e10e0d 0x156400380050c4a 0xb45e5855b1cde) (w 0x17a2231cbc10aba 0x19647548281026a 0x40cc2318fbf092e 0x38747378bc10376))))) (q (q (q (q (w 0x51486180c30ab6 0xa0402e8098826b 0x5146eb81e8828b 0x2f04737802d026a) (w 0x156c0dd8e1d2186 0x6ec04b4135936a 0x118e70e90c3005a 0x22fa28bca8f2101)) (q (w 0xba41cd85df83ea 0x3b9400f87630226 0x10d4069865307a2 0x4e4098889505fe) (w 0x7a406385171f92 0x51409a84630506 0x26d470e90c3005a 0x38741bf8e6f0376))) (q (q (w 0x21fc4da855d0ab6 0x7d46118886826b 0x13c437f414583d6 0xc6f48dcc8737) (w 0xefe1df8ddc87a3 0xb9c45e811b1f69 0x118e3b18ee4886b 0x22ec16d82f1086a)) (q (w 0x156442788a71506 0xdb48614435a186 0x158c4604435886a 0x2ab42358ac10ce2) (w 0x22f429c8eb713ee 0x145e41289eb1172 0x24456983cd09c1 0x1c029849d0bd3)))) (q (q (q (w 0x30fc44a82990a2e 0xdb445389c106de 0x430c427837f218e 0x15742ac855b0376) (w 0x21b221acebb086a 0x7cc1754517837e 0x1fbc05b8dde8c3b 0x1f8205bcdc916d6)) (q (w 0x1a047e0465b8886 0x13e638884f88dc7 0x34b43bc84751599 0x1e3e0a989008dff) (w 0x143a3e7c9eb1049 0x32e09781370196 0x2002097c46305d5 0xf2c32f450f899a))) (q (q (w 0x200623a84248797 0x2fe05f8a1f18ed 0x1092408ca731191 0x11d45818e810dae) (w 0x26ac42e482b8532 0x3d4a43bca5910db 0xa3446d48ab8c1e 0x23e6495800891d3)) (q (w 0x23e248acfb109a5 0x13c448a48f98216 0x1622441c883111e 0x25242f149219302) (w 0x110c32645e39a32 0x30540a787aa9293 0xdac3d5c83b106a 0x1a41e9800907ea)))))) (q (q (w 0x2b1c765483b88d6 0x387441d49819052 0x21fc26d89d70882 0x81a41dc0d30172) (w 0x121417d8b1f1302 0x275c05c843f128e 0xfd441d82f509b6 0x136c4eb80090882)) (w 0x2e447c42f58172 0xdfa17dca8905ea 0x25142ce8ac70912 0x20ee2de8a19140e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,66499000275189672045895722),(20,963884131992879242),(24,139104395567159),(27,623996740063548215489028571168),(35,6494024117452704669832),(42,9187564043226314096813),(43,936862535705043083),(48,14020088496555383291949),(49,616564870211051010642616639692),(50,111611974123661),(51,9335174030109829619916),(66,126456119214201),(68,66498631664601462463430801),(69,71334740848004539675189385),(70,9335174025161289031864),(78,8892123369431062618246),(79,136351656902687),(80,14831714336),(86,1085497268072366281),(87,1585329197416120397),(88,1035927979517337616),(90,1058466322848080019),(91,8338914727845095194738),(93,1098993768202395762),(95,623997044324473768516387455091),(96,64987511238522682488291475),(98,64383048328715367900954771),(101,5030567480495508605686662747570312),(103,544759207414955676838015410315),(106,1117024664419754118),(117,10470162465),(122,55616380669045303061651592),(124,13577884581334025592912),(130,8707921672962785812686),(131,968389382498607239),(133,963857191877664907),(134,963870386419859607),(136,1657386792527913033),(142,1139547609688113266),(143,76473450479738995382894798),(146,9187577556224219463794),(151,30239925518358),(154,1139543211708235809),(162,8338833631706928701470),(171,14026506272),(179,102814740168737),(183,1139543211641249949),(184,8080597252170094690443),(186,62129386946608),(187,6174670880),(188,4462669911486872350414054800654482),(189,986375739971616902),(197,616566985314505793359047762065),(198,1139543211574140983),(199,8154397715624180719752),(202,132505983983792),(204,121510330515570),(216,1288047087694594070),(217,128108540477495),(222,9335174030110903435433),(224,508956791510655001),(225,1585329197147217937),(226,86871888822305),(227,34759827421229969580310534),(228,131955220512856),(234,76473708761182573486997692),(236,569518312498392242719450267763),(237,2515296122368783587787465577086982),(238,111234457600773039487164461),(240,222104838832168),(247,120407060603014),(248,13208413748962376736809),(258,132505043869767),(259,136354878382214),(261,109412398870107955571318843),(263,891425031574052344718489616454),(267,9187564045975429071030),(273,127006882013353),(275,614090803631881119930512515220),(276,136355549880457),(285,76473745654660274001789006),(294,86446239720617418101612566),(295,359),(306,57181517660198),(308,7859263322892843270280),(311,74961444560395731504414752),(319,9335137998015013953709),(324,16107577488),(325,8154447284910453022918),(327,4612194984013112729631),(330,307043890381960378622180409382),(335,17531416866987303042629638),(337,6287829244992428595538186706436102),(338,100617462112370),(340,102816485367922),(341,99517816004722),(342,128106997817479),(343,100617327632498),(344,102816350888050),(346,819754100241612915),(347,1085487920612253835),(357,896306371617738378730550288463),(358,139102986346675),(360,7969808679346279465096),(361,9187523502580377649304),(362,1035894442332651568),(371,11437499272096421175318),(374,1053968764427460658),(375,9298140884735168348190),(376,100065759387671),(377,9187564045425673175154),(378,64987548262639410370298007),(379,9335137998013873062076),(381,63778474828531546857857162),(386,1139547611097399374),(389,9335151500564874297500),(391,1139547608681250930),(392,9335174029561080242357),(393,8892371075658583056529),(399,104581233963596472277155899),(400,136351858475160),(401,120410080493651),(406,8560329705974331482318),(413,1414190210337841178),(414,9335174026812032729202),(416,1657437920154189928),(435,5906235424),(443,220457719136328),(449,297137346941367964621597106216),(450,11437499272096353927190),(454,563012631691485213),(461,544997684231725112),(468,1049465170840576134),(476,20106885893416393068330141798646513702),(479,127008157278374),(480,16107814993),(481,8670956116773820227699),(485,47834259308566),(487,9298240006267967348906),(488,69823804979456633365512331),(490,995415378846400626),(494,27506272503543844001349638),(497,5111707026056321477463310483988541),(498,8276050094276458821431119690956810),(509,1053962173599563979),(515,1630361895557537869),(517,9150666051478663774307),(520,113812943544455),(522,119857236893723),(525,111611974221965),(530,63779392602162),(531,8043748803866770071667),(538,1139532211961094177),(539,104584701379487241093767187),(541,7261850416460390540085381659287594),(547,9187451444438664429682),(561,311),(564,1080985420496978064),(567,1139528917520367730),(569,563016481592795165),(573,75264635318065312367788238),(575,34458149440711615975153682),(576,846853145309220564801958363154),(578,118211795902578),(580,120410819158130),(582,117112149532786),(583,120410953375858),(585,118211661160562),(586,120410684416114),(587,1085497266461343889),(589,963886882650996851),(590,981901281160478835),(591,981902380672106611),(593,14026473504),(599,8523382168583599734931),(600,1558295504352665629),(609,8154420248466060157078),(614,235851418828832),(616,1540279456911474758),(617,1540279456911474710),(618,1540279456911376406),(619,1540278906820018198),(622,73752592532275843088703636),(636,3283862732437083734022),(638,972895731307700371),(647,203965581623328),(648,75264524642103368145567896),(649,614083851644317516068470046855),(651,981870486713802783),(655,1558296054712647754),(656,1558296054712647706),(657,1558296054712582170),(658,1558295504352788506),(661,563012083009577008),(666,522480784196984887),(672,409860003831472157),(673,563013732679770189),(674,70729761208644442509500458),(689,1058456975589851235),(690,1585399019894145056),(692,68727262109756),(693,486447589735653418),(694,1085496716705276043),(695,3394561215127013769238),(696,6936839127603273488371326264623110),(697,36574249208860684530696198),(698,117112015798416),(699,1017931725567844466),(700,26599578080272879938953242),(701,1035949424760234190),(705,193520221225040),(706,409875946682949654),(707,193520221224992),(708,193520221159456),(709,193519952724000),(715,129208120270962),(717,15436898419),(718,15705333875),(720,72845750544066088493457553),(728,75264229494199290384801945),(742,126035128894303908177338399),(744,8670987648570161209459),(751,15435489319),(753,8892299034010014236811),(755,8855486620552029077654),(756,532377693172994132397702389900),(772,13825720464),(782,1396146124410241031),(783,7707625169460437423097580949741640),(784,1080990366620844071),(791,8670987640872774353051),(794,1121528812594897041),(795,9335151492319476555933),(796,9335174029561348718773),(797,5111783787106199814651092227203186),(804,1657386792527921232),(805,1657386792527921200),(806,1657386792527724592),(807,1657386792259289136),(808,7674534665130150518817),(810,1585335794418778144),(813,7711135357172067811350),(815,428),(817,76171514199764863985188979),(819,37783175028475312430604314),(823,13060808273374600577066),(825,134705409843314),(826,13577920662914649931824),(827,124808731189362),(828,134155586912370),(829,134155586650226),(830,134154512908402),(831,124258908258418),(841,139104933027954),(842,136905641074802),(843,136905640812658),(844,139104664330354),(845,139104664068210),(846,76171477279255118063509618),(851,9335169523759611019379),(852,1117027411990839411),(853,1135041810500321395),(854,932356187030601873),(856,940940819941246109653683372112),(859,1693419988130267224),(860,1693419988130267192),(861,1693419988130136120),(862,1693419987324829752),(864,17594266632214),(865,72845344589573134576918664),(871,136904768463029),(877,1711436585663037532),(878,1711436585663037500),(879,1711436585662906428),(880,1711436585126035516),(881,115456573587507),(882,75264635322574959376261330),(883,16107610289),(888,1053963273782313099),(890,76171514199766513923932342),(891,65289853522512868277403784),(892,563016481593196636),(893,4612194957624229470234),(894,68725382578205),(895,6936868841488946826899891111444552),(896,1585333595194130464),(897,62128313196576),(898,213856219643910),(899,1035945575932575878),(900,216055242899462),(901,213308745809960),(902,34456525915544702910005266),(903,222652312666118),(904,224851335921670),(905,224853617901608),(906,1896072624640409638),(907,108203325485551235583762487),(908,3514655),(909,3547451),(910,972895731106177048),(912,7453326872378002735243),(913,76473745564587181741637746),(915,4612231017211802509372),(916,2892063),(918,1657386792527921231),(920,1121530462063755417),(921,409868250168680467),(926,3318049),(927,216057524879400),(928,218256548134952),(929,220455571390504),(930,216059672625224),(931,3187043),(932,10201727009),(934,58830449360938),(935,6145825153060858341837383464468486),(936,3481903),(937,3547439),(938,7626493056676983223126425174900808),(940,3088695),(942,3449143),(943,481935193277063238),(944,1121530461661241528),(945,3547447),(946,990912328639283339),(949,50583642456090),(950,3416379),(951,9335174009766783688818),(953,1693419988129865753),(955,130307833077937),(956,3187015),(957,3099395317538511470598),(958,1630433372470599739),(959,3285347),(960,76171477279255118197964914),(961,222656742391880),(962,224306009833544),(963,3318109),(966,32039633624114613744893962),(967,4243160996958571937803),(969,1040451924674601105),(970,3481935),(971,3514703),(972,3187027),(973,10551929453568162258970),(975,3383639),(976,515045625596097268704669745178),(977,34760011924706101771370518),(978,1585329197415661585),(979,3514711),(980,75264524642104469267742834),(981,4422025850815033419321468602466320),(982,581898015011997952938223919218),(983,127007486189713),(984,3514715),(985,37480131907821365445066780),(986,68725584363552),(987,8670987641972487307402),(989,66196141802109452939427862),(990,1585329197147611168),(991,396364600662482975),(992,139100906021032),(993,562999986569347103),(994,3948067152569081397327),(997,1558295503815794717),(998,3449191),(999,371),(1000,104576326593708772664172570),(1005,75264155635162102235725938),(1006,596758131850837821648973447282),(1007,75264524660127115389829327),(1008,3246987262537337356310),(1010,7305658334849832984711),(1011,1058472919313989746),(1012,4462655047742924050855373231497355),(1014,37480832969660159670714408),(1015,124255217016946),(1017,37783101309053563100954672),(1018,544997684231667760),(1019,10551803340134145040406),(1020,9335020892325443477618),(1021,13208949747138566045766),(1022,224306345467980),(1023,68724845707293),(1024,522480784801194034),(1025,463919145969901590),(1030,11585118278274758623261),(1032,138548934582331),(1033,127008023109834),(1034,131955691233486),(1035,121510599196879),(1037,563016481593065532),(1038,8080619774019407945867),(1039,66528238829624),(1040,127007553347719),(1041,66499000698567076326113426),(1042,420),(1043,424),(1044,8523364149784292188275),(1045,37783175023969513712836634),(1046,86871620321313),(1047,1121528812863619241),(1048,614090803521047510010643480606),(1052,69521389070625237620080840),(1053,571994494623927941041799487623),(1056,68725651472416),(1059,1058472919582482546),(1060,1139547609687761010),(1061,963870386419859479),(1062,963872585039945786),(1065,102265185763386),(1066,14631010397),(1069,106394622792125097779626016),(1070,416),(1071,136349643120727),(1077,563016481593032760),(1078,381),(1079,30790016974870),(1082,569518312461471699435135221875),(1083,563012083009683516),(1084,138553096110173),(1089,9150548917747116654614),(1094,113812741693515),(1099,1080977172481056822),(1100,1040449725517127703),(1108,72846304000435343800713398),(1109,4612203994514123972650),(1122,1121525515335147634),(1128,1139531116342124698),(1129,9298240006267967611085),(1132,8043744286519219970071),(1133,58827899101234),(1134,846816880043695580120248672326),(1135,136353804386393),(1136,76473708761179823164465352),(1137,8855491084563197567006),(1138,517946396431826966),(1139,544983387359035417),(1140,98413471825979),(1141,856730678146176996341057290266),(1142,623997044287575774020696080499),(1144,1585317102519705677),(1151,1035945575932018763),(1152,517946396431958042),(1153,986407080079966322),(1154,16107307057),(1155,856755455849084218238610710554),(1156,1504264403250921542),(1157,14832836817),(1158,13893189833),(1159,126453501706271),(1160,37781108803955435071840278),(1161,113813212446865),(1162,48384350765078),(1163,1058473471284658290),(1164,9187451441139525550229),(1165,119311441690777),(1166,1294415),(1167,64986551913254707258335368),(1168,3394610782213994266656),(1169,13872496542763753201751),(1170,1058466873409683663),(1171,76473708761179823500034248),(1172,28723617905),(1173,13893034119),(1174,827043686533867342118183862342),(1175,3481959),(1176,517972787932479526),(1177,569517102945257196904988704902),(1178,66527433523256),(1179,544999334170386520),(1180,968389932254576791),(1181,9150666051479267770566),(1182,118211393175687),(1183,119311240405195),(1184,119311240388806),(1185,115458788237401),(1186,13893214406),(1187,116562259992721),(1188,1657439569421631536),(1189,3547423),(1190,1360143716006101034),(1191,1040445877024604298),(1192,13892198471),(1193,123624987840968476690931730),(1194,13960339527),(1195,113812943978641),(1196,954876934013632657),(1197,968386083359498375),(1198,120410416398475),(1199,842271545871089778),(1200,32438948806682),(1201,14020088512500382261301),(1202,986402131270672523),(1203,118211527385238),(1204,1058466873409265803),(1205,837771247731761298),(1206,139104596893867),(1207,1139543212648366288),(1208,1687696),(1209,1121523864993988761),(1210,1139547609016713330),(1211,75264155662188648540119154),(1212,9335174030111171772494),(1213,3514721),(1214,9187446934790850691186),(1215,1687710),(1216,69823436044573510108233867),(1217,846853145309220565352855535686),(1218,3221569574),(1219,87421711769734),(1220,1040449725382910154),(1221,128650578813027),(1222,1139531116141191322),(1223,1396217593001721878),(1224,17833685210871661313736710),(1225,120407194820742),(1226,1697887849535553558),(1227,68312278770055771986509938),(1228,26297162157928486757777430),(1229,3449175),(1230,1292580927314640918),(1231,886441239347285044675279118434),(1232,7896026205551691227270),(1233,26599578134329822517215302),(1234,139103053766856),(1235,1117010367546597430),(1236,1053944579600334891),(1237,3416445),(1238,4427475311459307946008),(1239,213310893555784),(1240,120960977133715),(1241,1058472916428152946),(1242,10604478497),(1243,1121528814138679501),(1244,1139547610090455154),(1245,1062978720179241074),(1246,3416411),(1247,127008023118031),(1248,968390482010407057),(1249,2941271),(1250,1139547610493419634),(1251,1121498023584923801),(1252,121508719665298),(1253,8670893046035924484235),(1254,6494033124652429222027),(1255,69823546729544850863652978),(1256,13208413754460270542886),(1257,8633787858466026315806),(1259,972895730905047175),(1260,118211795427475),(1261,132505111175335),(1262,1657386792527667271),(1263,3481969),(1265,136901614207129),(1266,1135039063399211180),(1267,131955691233424),(1268,11585118287070851473434),(1269,3449203),(1270,132502963200105),(1271,118211460325511),(1272,101716705247376),(1273,8523382168580378509459),(1274,65289669010057027776749704),(1275,118208171532426),(1276,1135043461982617789),(1277,1918659564040838266886),(1278,3947837442596651810822),(1279,1612345298024710199),(1280,9298275992726473170974),(1281,3416435),(1282,1139539913509404845),(1283,114363102060679),(1284,13651153631026661179442),(1285,4685796232327918672635962653196402),(1286,13356357008817132494890),(1287,132505379938511),(1288,777497073694674804765800972314),(1289,37782916774041237999403034),(1290,129206509420683),(1291,129207784136843),(1292,129207314800838),(1293,1657391190909968401),(1294,1139543212648317098),(1295,75264524642109967430238414),(1296,139104597278781),(1297,8458391237142673787398800298926106),(1298,1139544862318485724),(1299,1139531116342493384),(1300,986406529451647123),(1301,1117027412326383731),(1302,139102986403957),(1303,9334899244551123501081),(1304,990912327095312498),(1305,3481963),(1306,9335137998014544224463),(1307,13355929156955451023419),(1308,3984978645767349035034),(1309,139104597278829),(1310,3416427),(1311,66526628151328),(1312,1103499570611110003),(1313,132505044328583),(1314,36573880323514957748928556),(1315,12766200861180406939674),(1316,132505379922118),(1317,1058470171944542347),(1318,3039585),(1319,1085497268072218825),(1320,1139539913173852367),(1321,186372858675272),(1322,8634058128326718439562),(1323,1058466323049865370),(1325,990912328102043782),(1326,136905573990505),(1327,128658296430691),(1328,136349642858551),(1329,923349534779777160),(1330,65289410557456870878118033),(1331,9150670557827942711496),(1332,7969961830324536705174),(1333,986406529451376754),(1334,4169198374779969855506),(1335,968390482010407111),(1336,1139543212648169641),(1338,7933045821426375999626),(1340,114363102093451),(1341,12483125291),(1342,1085485721589465289),(1343,121510196502728),(1344,9298280537014675341427),(1345,1302582),(1346,594273486063865075323710308488),(1347,118210990121095),(1349,9187577558973267247304),(1350,1121515066820534441),(1351,14564319433),(1353,139104059367485),(1354,1139543212648005808),(1355,8117553800061971415155),(1356,16912711773),(1357,56826413324833400894414988),(1358,113812742299787),(1359,8080367507011749019670),(1360,986407080079573106),(1361,1139539913039519898),(1362,124259646742642),(1363,1017933926604423282),(1364,1058466322915647686),(1365,136905573990569),(1366,118211594494102),(1367,100065222246431),(1368,1058472920589369458),(1369,120410617782426),(1371,58827831918618),(1372,27506272503542194532073478),(1373,940939013525403965817992208413),(1374,1504253408134668358),(1375,6774587278111916776881606179225670),(1376,481935743771099215),(1377,68725584314442),(1378,62871706681335235315171473),(1380,1099007517198532722),(1381,8634067138824709456076),(1382,846849518089030855946956030024),(1383,76473708761182573218447475),(1384,13356005721448725102666),(1385,7674741838960152158348),(1386,3283912300070531317766),(1387,1121528813870252208),(1388,563012083009781840),(1389,1085497818096238760),(1390,121510196109427),(1391,563012083009585200),(1392,1040449725517127830),(1393,1558314196654440474),(1394,13960339531),(1395,3394610785512663023642),(1396,414381198463688733),(1397,32039412254177976394006534),(1398,1139539913509396685),(1399,1139539913509298381),(1400,1085494518957400233),(1401,1585333594590093344),(1402,916142128071627735384957280306),(1403,12618554848791562485782),(1404,409860003831472150),(1405,63779392733266),(1407,103371717906723774963310614),(1408,9187577559523492823249),(1409,517946946456313882),(1410,1044962122311057585),(1411,66526359715872),(1412,28455182449),(1413,118761685926023),(1414,9335137998015013822650),(1415,113813010128967),(1416,62128581705807),(1417,48384350666774),(1418,1103501769634365555),(1419,8486475169637500305608),(1420,1121528812863414441),(1421,534854175943384603354314457224),(1422,132505849684173),(1423,9187460449436949430387),(1424,1121523315976634537),(1425,563012083009732650),(1426,1121523315976364201),(1427,1121520564311597170),(1428,71032952232058840738758770),(1429,1062978718434410635),(1430,1040455772629557383),(1431,1121530463808970968),(1432,129206576603275),(1433,1139547610761887858),(1434,129758144053323),(1435,129206576603341),(1436,11585037213481465954335),(1437,8117409652433872838689),(1438,1058466873409683661),(1439,124259109585010),(1440,9298276030116244635762),(1441,1032495794575179479632694444058),(1442,132506923425997),(1443,792720405232156705),(1444,1121530461929537689),(1445,1058466323049701515),(1446,108208048433055081740124230),(1447,11437373169657520209951),(1448,73752592536779443454320793),(1449,1139540462795399282),(1450,8707921672962785788108),(1451,12322934004626561294410),(1452,8707921659766699933834),(1453,1040450275608510671),(1454,1121528814205984976),(1455,136354006147224),(1456,9335151511563212128460),(1457,9187564043225643262066),(1458,26297235985448724523532298),(1459,8892371096552592826482),(1460,119861331779735),(1461,1017933926738837618),(1462,195164521971718),(1463,50033148035101),(1464,517972787932512298),(1465,87971601793047),(1466,76473450461721297466007696),(1467,71032915289033846801662066),(1468,136351656902713),(1470,50033617788953),(1471,4612095893826194112543),(1472,8892389092256384262289),(1473,3394610784961363705887),(1475,9187564043223428407410),(1476,12618117929805699014681),(1477,50032946708506),(1478,9298240006267967611082),(1479,76171182131349938308202610),(1480,9298240006267967471818),(1481,1540278906819895321),(1482,9150422813659686715424),(1484,200666509836360),(1485,3911169165215450349574),(1486,1540278906014588953),(1487,129207314800711),(1488,1035945575932190859),(1489,30830486416546749686562822),(1490,76473745650166570851860680),(1491,9335174027361318961352),(1492,76171182131347190535807180),(1493,413),(1494,136903694680181),(1495,1139543212648267957),(1496,9335169523761758765171),(1497,544757697290793403921059741836),(1498,1040449725651345608),(1500,9335038907277064642675),(1501,34457559077345613054541842),(1502,931039717331005828323848421448),(1503,972895731106177177),(1504,139103053611165),(1505,87971601760283),(1506,1666456664415027250),(1507,1585335794150318160),(1508,9335169523761758806131),(1509,64987289796530653948436616),(1510,114852565094406983399596124),(1511,8043753311868605218931),(1512,8523377665534265466995),(1514,1085494518957662409),(1516,116562125701265),(1517,1121523315976626377),(1518,972895730301067417),(1519,1040450275608436886),(1520,8892389116448459006066),(1523,972895730300870809),(1524,968361891486449817),(1525,1116992773346967574),(1526,1062978720179503218),(1527,931043344219167655751412547668),(1528,1139534964968824946),(1529,1044962120432017577),(1530,1044962121573015718),(1531,1139534962686836850),(1532,32989308600346),(1533,1139547609620979900),(1534,563013732679901276),(1535,224851671531530),(1536,37481165033591828967522336),(1537,1053968764359983142),(1538,4462667441652123926058495919726737),(1539,1058466873409249419),(1540,1585333595462623264),(1541,222108463186019),(1542,1085496717980950733),(1543,968389381894381703),(1544,4612231016111619637327),(1545,1139531116678127770),(1546,86446239720610821031845910),(1547,61147003124512628533347499552801423432),(1548,1630361895557636173),(1549,36271648864101102147436584),(1550,118211393020039),(1551,8670956121169920614514),(1552,1139531116543623282),(1553,127008761258150),(1554,12987070844371237863453),(1555,1040450275608019079),(1556,9335137998014275797193),(1557,9335038905074752634913),(1558,1139534963089514610),(1559,9187464955233519591538),(1560,63475173277808086433841299),(1561,8117553798412569755763),(1562,1139547610090717298),(1563,2214846489),(1564,8523382168580378509426),(1565,76171182131347189529133243),(1566,1657393389933232205),(1568,9298244509318174679241),(1569,118761684885527),(1570,1666466566462398514),(1571,120960977158219),(1573,8117283551094550700171),(1574,121510733349021),(1575,1040450275608092807),(1576,3394610785512663367712),(1577,130306356666570),(1578,9298244509318241714383),(1580,1044962122311057576),(1581,1139544862318362829),(1582,136905572950073),(1583,1085496718383489169),(1584,12618090908207934595091),(1585,1085496717980852429),(1586,1121528814004502732),(1587,136903762043084),(1588,1121523315976560841),(1589,1085496716772851885),(1590,12618090910408166268998),(1591,8560329705974532849870),(1592,136903761952921),(1593,9298280537015010918515),(1594,76171514199764863985320051),(1595,9298280541962477576307),(1596,990912328638898323),(1597,14020088509751536082989),(1598,1080977170870444062),(1599,1139547610493149365),(1600,1139544860908806325),(1601,1139547609687875765),(1602,1135044009322422387),(1603,11585690314051039756338),(1604,111229698818183583326920775),(1605,1612416766616059942),(1606,108208048433055081739894822),(1607,1121515066753458290),(1608,134705007009907),(1609,856711332602670283501880361034),(1610,1139539913106366621),(1611,623994324019996184319509495980),(1612,8892389113699075989684),(1613,623988277582909994478114914452),(1614,65288746528717261354746001),(1615,97318256050320),(1616,1085497268072366249),(1617,1139544860908814445),(1618,37783101309053563839307835),(1619,1116979579207753758),(1620,132502963167313),(1621,1017933924591100018),(1623,139104597278893),(1624,75264524660120517112094834),(1625,130306826453197),(1626,9335174018015335997554),(1627,1040455773166624950),(1628,6863008549520195027115),(1629,986403230916870298),(1630,120410617757789),(1631,6494033124652764766344),(1633,8523382168583667310797),(1634,76473745654661923538010226),(1635,9187537021627811831922),(1636,1040450825364340943),(1637,129207314809039),(1638,1044962122311327951),(1639,1058466323519676623),(1640,119311441748175),(1641,1017931725836279922),(1642,8670938105125499658439),(1643,1058470170803519626),(1644,3911088088881178435656),(1645,9335174029561080512725),(1646,13893156939),(1647,563013732679901275),(1648,1103511116020621519),(1649,13208918209852317950050),(1650,986399382491603098),(1651,76171514199764863649734771),(1652,6174736416),(1653,14020088512500852293692),(1654,25995004526041467670028294),(1657,36272091640008665385730100),(1658,121510599155912),(1659,127006881923177),(1660,66496823744058005491163275),(1661,28110587807869520008265734),(1662,7707625170669437038695704552898632),(1663,126458200178759),(1664,1121520566325100658),(1666,129206509478033),(1667,9298244509318241714379),(1668,9187564043225576104141),(1669,1058460275534569670),(1670,76171514199766512648708300),(1671,1360118426768850985),(1672,1139543212648243404),(1673,9335174018562608398450),(1674,8117414156033902870561),(1675,136354006221005),(1677,544749839051600474697813344396),(1678,1135039612953682121),(1679,132505044304017),(1680,127007486197895),(1681,990912325082046578),(1682,981904029939548275),(1683,1121528813870252205),(1685,1040449725315375251),(1686,213311497658440),(1687,1121523315305160857),(1688,76473450479738995181469876),(1689,1121530463137489065),(1690,626472622134709627167352127603),(1691,9187514494833447780466),(1692,12618090910408166268950),(1693,9187564045425672847533),(1694,720663362091008147),(1695,9187460451637516640371),(1696,8043618172539943247899),(1697,1135026966689980494),(1698,9335174015815440072885),(1699,563016479982411856),(1700,9335174031760506552529),(1701,76473745654662473696542925),(1702,76473745632143375913828466),(1703,1139531664151781490),(1704,1085495068377948360),(1705,12618036865563303231567),(1706,8080637785666051260531),(1707,205060126621702),(1708,37783396502006285545832488),(1709,66526628208720),(1710,74962256311735308865028210),(1711,116008611299462),(1712,116009685147786),(1713,4239479217460481894408915371786376),(1714,1058472919582457970),(1715,70730204169238078947467402),(1716,14020088505352482938909),(1717,119311173279942),(1718,127008023109782),(1719,118211392749703),(1720,113261912768566),(1721,1058470170803470504),(1722,1842004685268148230),(1723,1824007878944710662),(1724,13429788193594314203180),(1725,124259378307186),(1726,1058472920589443186),(1727,981904030141407378),(1728,129206643695786),(1729,3911061066183835009030),(1730,120960977551507),(1731,1099010816000893019),(1732,1139544860908757149),(1733,8634058125027915120778),(1734,4482848325663525781442146834940040),(1735,4462669911486872350414054800588938),(1736,128107668996300),(1738,1121520564580032626),(1739,13355929156954645700650),(1741,11585118287072999202845),(1742,12282101793),(1743,1040448076048335047),(1744,86871888756769),(1745,8670960626972531286130),(1746,1139531116342476954),(1747,127008761233447),(1748,118209782145162),(1749,1085494517682487497),(1750,117651435413527),(1751,1121523865061097589),(1752,986402131471908998),(1753,8671010164368401842290),(1754,121509928083658),(1755,118211393175753),(1756,941365585442832528),(1757,98416425255046),(1758,1017931727581429874),(1759,8338874179505261527154),(1760,1053962173465280650),(1761,75264303281175584350568562),(1762,8486470663288824971398),(1763,6368825186185023938097789209231366),(1765,747734221765796387574675292166),(1766,1040455772025569414),(1768,138553297944777),(1772,4462667441651496664702395689869452),(1773,76171182131344440615600298),(1775,986406526230118514),(1776,1040455773166624934),(1777,1121525514999603314),(1778,1612398074918617126),(1779,120410416431258),(1780,1040449725651321031),(1781,8523413693780991590534),(1782,1666447868322136114),(1783,3800263490556664102922),(1784,9335151499467107565724),(1785,111829918476942290041921591),(1786,65287861012938631364616327),(1787,6774587279018832520536411041497158),(1788,11437499272096421175334),(1789,128107534688406),(1790,986406526565662867),(1791,1117024664621220021),(1792,1139531115805270173),(1793,963870386017198219),(1794,9187537018878160076914),(1795,9335038901779036323954),(1796,1121528813870399654),(1797,11585118260682304167978),(1798,1049465171377447046),(1799,15054128499941211496480),(1800,1035947225669755014),(1802,129207784546474),(1803,851282596570955932),(1804,8523382168583465590898),(1805,12617969311018801094687),(1806,10604380193),(1807,76472638732920062094139546),(1809,1085496717980688557),(1810,97863179329587),(1811,1058466323519627465),(1812,1058473471284396146),(1813,995415378779332754),(1814,1139539913509134509),(1815,299607785746815195682787483658),(1816,981886983817895994),(1817,1139543212648366256),(1818,224308023312483),(1819,517290349550174368700421426915617247027244),(1820,1121515066619011186),(1821,8486470661086043594866),(1823,1585329197416046624),(1824,1139547610761625714),(1825,8634112154473641828406),(1826,127008760971369),(1827,7674638261117061898385),(1828,1540340479873966162),(1829,76473745587105728291856498),(1830,130304208887976),(1832,990912328102027403),(1833,1085497266528452713),(1834,68312352552513623454531698),(1835,9298276030114096889970),(1836,124257230561394),(1837,13577348635934797389872),(1838,1085494518957547689),(1839,1085466478122467473),(1840,132503232192657),(1841,1139547609419292786),(1842,1121528814205984944),(1843,58827899101210),(1844,1139547610761617589),(1845,1139544862318485692),(1846,12765628834750780792858),(1847,132505379938449),(1848,990912328639144093),(1849,9335174016363585175666),(1850,9187460452737296728210),(1851,1630362445917470779),(1852,1135026963468754974),(1853,66525822451737),(1854,74962256293718161576345773),(1855,1062978719843827884),(1856,517964540790104090),(1857,12765664862997775466522),(1858,11437373171306787553299),(1859,8892398125847945208020),(1860,139104060145757),(1861,8043694749126906568850),(1862,1139547609688113333),(1863,1117024664621293736),(1864,1612345298024603689),(1865,1099002568590942322),(1866,8597218685024632193230),(1867,1053962173465305226),(1868,968391028141899890),(1869,8006823787224095662220),(1870,8338896712343852466290),(1871,1139527816330846322),(1872,100066162507830),(1874,8486430102296889712670),(1875,9335137989766931775669),(1876,1121528814205788361),(1877,716158662482206859),(1878,13208386729564038815782),(1879,129207314800794),(1880,13208337187767973437495),(1881,981899631557959818),(1882,75264635300050911911919730),(1884,13356577678601401155626),(1885,10470228001),(1886,8634112156672665083962),(1887,9150666051479267508390),(1888,2103172047373022330904),(1889,9298276032309361516649),(1890,8892262983769364078737),(1891,66526292607008),(1892,11142315362309506523184),(1893,8523368657784718033010),(1894,9298240006267967209642),(1895,1058466323519627468),(1896,1058472370632253579),(1897,616564568016476080483823935602),(1898,13355924648408021327914),(1899,9150688560678224183411),(1900,128103306305670),(1901,8154447287659701821638),(1902,1135041810433212531),(1903,9150404784419448447030),(1904,13872496542763753201720),(1905,1139547610493157490),(1906,432),(1907,990912328102273181),(1908,995413729243398294),(1909,1139547609755197624),(1910,936862529195171882),(1911,9150553421901130760224),(1912,109412029908191688335450154),(1914,1010265462141227396799683362826),(1915,9187564043226314096808),(1916,32989308665882),(1917,11585609240461654081586),(1918,34457559077345613054541847),(1919,1139531115805499549),(1921,12618117938602933084182),(1922,7896044219949998620695),(1923,1558357079889764378),(1924,119857371807834),(1925,11437526291493953937430),(1926,1085495067438088337),(1928,986406529921523826),(1929,1049459124130234482),(1930,563012081130143773),(1931,11437373169657520111647),(1933,75264524642109967228846253),(1934,1819518574713471015),(1935,968358042658816138),(1936,118207768879242),(1937,626472924366146531271154008233),(1938,1121523315372531878),(1939,5111707026057354508643886771110033),(1940,131953811923116),(1941,544757696995631995089851752600),(1942,12766200861180743499802),(1943,8855373998671816433804),(1944,108208048306936699987476518),(1945,1067467472507240593),(1946,1139547609687883890),(1947,222659493994568),(1948,129207314800721),(1949,13208805619304965660710),(1950,9298240006267967193133),(1951,224308761436232),(1952,9335174000970690699378),(1953,1842038771873669164),(1954,123617277286611945135743031),(1955,9335110974215340597362),(1956,7674606734820158611592),(1958,8338910223695174844530),(1959,120410416038027),(1960,9335174026812368273522),(1961,517973337956999210),(1962,12987070839973459787793),(1963,1058466873409659027),(1964,36573289951140106843250694),(1965,74962256293718162583183475),(1966,990912328974811250),(1967,9335174026808475754610),(1968,76473745587107379573063794),(1969,1121530463808970936),(1970,1117012560395837527),(1971,1139539912234213546),(1972,1085496716705767594),(1973,1085496717511073962),(1974,114852565067381536404766771),(1975,1067482319001608397),(1976,9187564044872695849074),(1977,1751930493697449994),(1978,517972786523103285),(1979,66498926925102680015872140),(1980,108203325485551235583762470),(1981,886435798775119776134854410298),(1982,14831779872),(1983,1612416773058781222),(1984,891425031574052344718489354278),(1985,8634112154473709068347),(1986,1396182408629731369),(1987,11437229051169768464411),(1988,299598718729367594470465421318),(1989,117581244339748101895807014),(1990,13208922725544895602792),(1991,3911169165217732329512),(1992,8043618171435868438560),(1993,9335174032310597722319),(1994,517946396499173398),(1995,13355951674954057474093),(1996,8195009592078595304595239553302568),(1997,1053929184693141537),(1998,27179343890),(1999,1360119526280503334),(2000,950361788171845811),(2001,517972784979566618),(2002,1139543212648169648),(2003,7748434218219788238904),(2004,9335110967620351402099),(2005,129206173704365),(2006,963886882651021427),(2007,1058470171944542394),(2008,343),(2009,1139544861982818365),(2010,517963990832963606),(2011,226505301557280),(2012,1135011022027235487),(2013,64079894509589725363404936),(2014,1135011022429913265),(2017,1121523314298642585),(2018,75264524574546076341026968),(2019,76171182131349938307481675),(2020,65288746582760457151651976),(2021,65289705903524282327285908),(2022,68725584298016),(2023,138553095553056),(2024,15827698258649094021146),(2025,1085494517682217105),(2026,563014282167058464),(2027,12618523254323059023903),(2028,13208332681419566997559),(2029,16643727447),(2030,1121528813870096557),(2031,131951999713392),(2032,138548129792031),(2033,1121528812259319953),(2035,9335174030110097776754),(2037,1121515066619011189),(2038,1139547609419391129),(2039,819734302857355287),(2040,1179679),(2041,1294480),(2044,8707921672962383143112),(2047,1135026962529230864),(2051,119856431841311),(2053,102264245534751),(2058,1121528813870317752),(2059,7674768860558251925640),(2062,76472675437228434505547921),(2065,7674750846159474008204),(2066,66498483964537087903039633),(2067,321263112565330333312722423503567937839244),(2069,66196547657538609962229900),(2070,1085494517749383337),(2072,10469253151),(2074,7674566196924947456136),(2078,1121530463137374361),(2079,1139514621117661341),(2080,139100905865373),(2081,65289853400915678606860438),(2082,75263491412736369298186390),(2083,75264524660127114047447193),(2084,111829881506892948957519927),(2089,1824007880823758854),(2090,9335110971468507898056),(2094,12765628834200420605963),(2095,98967926169768),(2097,837755296490463263),(2098,13208386729564038815799),(2101,128652524994591),(2103,74962256293718160368271494),(2106,15052930516600733884422),(2111,1139547609419407541),(2112,1687583),(2113,465519862336850895076083253388),(2114,126457662455839),(2116,9335137998015013798060),(2118,8154384211972057038987),(2121,8117553796212875042955),(2122,66499000698579723998519450),(2123,8671010164368804864151),(2124,1040450275608486038),(2125,1058470170803527819),(2129,1819516375354712104),(2130,132505178595344),(2135,109411771653780155100643355),(2139,53198934889711963091337350),(2141,1117010367815032890),(2145,10604445729),(2149,9664602193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38740298a9d0339 0x67247cc9b50376 0x23e24eac049009a 0x257471584990972) (w 0x278629288bc91f3 0x9346a0872b137a 0x74c03487aa94b3 0x34c1e98a5913aa)) (q (w 0x21fc08588f908d6 0xdac24c84b91c56 0x110405c82f505f6 0x33e2085c2fb12ba) (w 0xf2c45d42f583a6 0x137c1c080d308d6 0x20fa085c10b05f7 0x1eae419883d20ca))) (q (q (w 0x21ec4449065110d 0x1f3452e87ab00d2 0x29040868c71104a 0x44c00f89451432) (w 0x2a2a47cc10b0172 0x29041bd88f908be 0x4346388a070936 0x2e4089801f128a)) (q (w 0x2b7c42248f98216 0x211683580691fbe 0x230a4aec90510fe 0x283c4ae4a5995be) (w 0x23e4244811d128e 0x251450c810d18e2 0x11042938a070886 0x42c05c8113003e)))) (q (q (q (w 0x23e676388c6821b 0x22ea408c811114d 0x197c3d384d31fb6 0x22ec23580d3021a) (w 0x44c00f801d1076 0x1622086c10b0172 0xf4c490495d9ffe 0x7c50384410886)) (q (w 0x224408e88829243 0x220e06988851586 0x14f40a6814915a9 0x1ec4269851f0a4a) (w 0x2c069865f0f4e 0x7c22083d31106 0x11ac08581131176 0x4346bf8e2b093e))) (q (q (w 0x43608688bd0172 0x43424284df17b1 0x29761fb80089107 0x2e4539c0fb0882) (w 0x3c2253bc10d09be 0x20c4416885315f2 0x8ac71681e89063 0x20c461682890642)) (q (w 0x14fc4904853867a 0xbbc7848a899fc2 0x1f043754a91905a 0x17ec14483210456) (w 0x271442988310ce6 0x220c23580d31522 0x110400e87e7002e 0xdfc1e38a0f0886))))) (q (q (q (q (w 0x27bc24284df128a 0x2e40858a770212 0x248200bc10d09b6 0x401a115c8851cf2) (w 0x279c512822b1512 0x11ac084882d13de 0x12d405c8b150216 0x136c26f8017179e)) (q (w 0x137c05c8a73021a 0x2e478f4289821a 0x13e44304321821a 0x147c1b387c30a7a) (w 0x1ec401c88bd0e66 0x2c069865f0d82 0x11041e989ef0886 0xc84084822b09be))) (q (q (w 0x11ac08680b90216 0x37842fd86e88457 0x27c43f44f999b6 0xd9c04f8ca68f87) (w 0x117c220822b09f2 0xc8408489ef0886 0x12d405c8b150216 0x136c26f8017179e)) (q (w 0x5e6b08289021a 0x43400b8f1f2185 0x43426f8a150172 0x5e08684df1432) (w 0x210a04fc9390219 0x3de42df8afb1b5e 0x1a441f87ab0b1e 0x263c0fa88250f9a)))) (q (q (q (w 0x2abc772876303ea 0x11ac0698fdf121e 0xfd46b08de109b6 0x42c00b859d013e) (w 0x137c524810d091e 0x137c5ec810d0906 0x2242115c10d0906 0x17cc34088e316c2)) (q (w 0x274c51e8a4315f6 0x2224004888710ba 0xdfc6b08de10456 0xf4c29383e707ea) (w 0x123c241859d013e 0x5c08680b908d6 0x8ae26f8dc0813f 0xa2614681f505d5))) (q (q (w 0xc860dd89d51369 0x93660a82f50499 0x38c227cc9d50881 0x350428b852111ca) (w 0x9340dd889509f2 0x197c38c87b1153a 0x11ac06980030212 0x12d425c80b910fe)) (q (w 0x27c26d84df179e 0x2f3a126c10b021a 0x43426d84df14aa 0x27c126801709f3) (w 0x5c04f84f8849b 0x21e428f88bc89f3 0x10fa28bc65f0f62 0xf4c28b8b61214a)))))) (q (q (q (q (q (w 0x20da3d5c44100d2 0x4ec03487ab05ea 0xc0848b3b0d82 0x12e425a824d09f2) (w 0x34c5e78b1506fa 0x136c08580b908d6 0x5c086809f09be 0x2c4151424d90fe)) (q (w 0xd4557806900e6 0x1a44ae44f9864a 0x110c02481a306c2 0x1d8c27c843f1026) (w 0x2eac77286c10f72 0x34c0b082f502c2 0x43426f887f013e 0x2e408580030212))) (q (q (w 0x1d8c27c41a3849a 0x80227ccee50d82 0x26041e481390432 0x75c21f80031d96) (w 0x34c0d18bd909f2 0x934242887f09b6 0xc084810d09be 0x16ea0d1c0b90216)) (q (w 0x10fc71c82011d1e 0x3445ec81e509f2 0x34624285e30006 0x230a1e4c9051089) (w 0xf261b083c92196 0x68402c80650881 0x58424285e30792 0x1644a3903480b3)))) (q (q (q (w 0x68c090812301a2 0x5c26f84db01a6 0x434126848510fe 0x2e408580030212) (w 0x74c8118a7e80b3 0x1964a3895900a6 0xf440278677068d 0x157c1b084f91026)) (q (w 0x584242843f083a 0x10e2032c48500ca 0x1942b083eb083a 0x21fc04f80d300b2) (w 0x43426f824d090a 0x2e408580030212 0x1960ab843e80b3 0x3052068c1232069))) (q (q (w 0x12144a3865f0e32 0x27c0698059087e 0x43426f824d10fe 0x12144a38e1c80b3) (w 0x16602c810d049a 0xfac024902306fd 0x16421f404992b2 0x12202cc10d09be)) (q (w 0x5c1154049928e 0x5e0868059013e 0x5a02cc79f1f6d 0x149c715409f86de) (w 0x16622180588213 0x43c46f8a0709a6 0x2e423580d31176 0x2b0c464410b813e))))) (q (q (q (q (w 0x110c45e8eef060a 0x137c4fb843f07ea 0x10ac1e9846b09b6 0x164503410d802e) (w 0x22ec08784f31726 0x11ac4278895021a 0x357a02cc09f0172 0x392a086c0170206)) (q (w 0x2b0c46480b9163e 0xba445e82ff16f2 0x22542ef846b01a6 0x27c2cc88250eba) (w 0x8643b08eee8243 0x16743398ecb0402 0x26fc4c084431bd6 0x136c081809f0242))) (q (q (w 0xfd41fb8017021a 0x362a086c3d3021a 0x380c00f801d1076 0x43405c809f021e) (w 0x68e56f88c08243 0x23240d18a5911ed 0x122408e8947120a 0xdec54541a38886)) (q (w 0x35ac0d1849b1482 0x7c084843f0216 0x16409080b9021e 0x27c0868e030802) (w 0xdf41f384988243 0x12dc545810a8347 0x127c24c87e706f6 0x68c09083f31ad6)))) (q (q (q (w 0x434087801d003e 0x7e04f80b900b2 0x297202cc31f1169 0x5c00f80f30172) (w 0x134c27880588217 0x16632f87a70f62 0x21e42cc85af00c9 0x16408e86c51d6a)) (q (w 0x12dc1b681b513aa 0x127c24c84010972 0x22ec23580d316d2 0x3dc0d18109013e) (w 0x42c05c8017003e 0x2e400f80f31b62 0x6dc6f3401f802e 0xbec2204059802e))) (q (q (w 0xe041e5401f803e 0x197c3d38b9280cb 0x40c07988bb109e 0x225400b846b1abe) (w 0x12e44ea4109813e 0x3aec22e89c114fe 0x110421f89450e92 0x6ec04f8e0309be)) (q (w 0x145a04fc109003e 0x2754075845f16c2 0x6ec22083d307ee 0xdf425c84b700ca) (w 0x11ac06984991c56 0x3dc45d81090172 0x7e00f8017013e 0x10fa02cc3f500b1))))))) (q (q (q (q (q (q (w 0x22ec02c801f00ca 0x34c084809f01ee 0x138400bc01708d6 0x16624e83d4803f) (w 0x16e02d908d0341 0xba204fc5e112e5 0x155c02c40b988c6 0x318c64c410986fa)) (q (w 0x43606d8f0a8217 0xa34269846b12e9 0x36c32f886f0f4e 0x10b407484d4821f) (w 0x11243b5852307ba 0x197c3d887a70afe 0x68e29c811c8243 0x42620dac4d91c21))) (q (q (w 0x319c115cb5b002e 0x246a17dcd09049b 0xc7e115839f128a 0xf26626815f033d) (w 0x2ac21e8c5390add 0x2dda1eec59718c6 0x3034749837f0982 0xf2a231c59717c2)) (q (w 0x28d4665449f81ce 0x145e0fe87e689f3 0xfcc5d48f6f0c01 0x177e2cb8fae8adf) (w 0x8ac1cf894518cd 0x178e2a88ba48bc3 0x7a233bc4891a01 0x1d866358b19191e)))) (q (q (q (w 0x1f723cfccb11995 0x1f7617987ab87ba 0x3d1c50e905f1f49 0x2622418c59715e2) (w 0x30ea41dc22b1216 0x210e2cb8bed083e 0x22422c48d1a01 0x2ca2429cb3f055e)) (q (w 0x17ac010800907ee 0x165c31e81e31d7e 0x7941528c588bd7 0x7ec15942a58b2e) (w 0x165c71482a51ae6 0x3ed43408c5c854b 0x1d32430c42510de 0x2472441c5ed14be))) (q (q (w 0x2a4c733488586de 0x1454434841515d2 0x36f4737865c91bf 0x23de10989fa91c7) (w 0x238c45d8eb11d0a 0xc941058e0b1186 0x1c444185ed0b32 0x1dc215897107b6)) (q (w 0x28f4772871b0ec6 0x183441287cd10ba 0x261413c856b04b2 0x221444a823703ea) (w 0x110c729420b917e 0x238c45d87c51d62 0xd241ea86ee91c7 0x9f43e28dc71176))))) (q (q (q (q (w 0xc9447188c30c8a 0x1c42f685990a2a 0x1c6c03b842b12e2 0x183441287cd1dca) (w 0x261413c856b04b2 0x22fc442889503ea 0x8dc441820b1192 0xf6c46f420b87b6)) (q (w 0x17b411b85451192 0x1ec43e545458856 0x15143068a370fc6 0xdfa2a2c86907b6) (w 0x319c366456b87da 0x139c1ca8e3a8c8b 0xfcc53547c58926 0x31624380c48f97))) (q (q (w 0x134a243c4ff19d1 0x1a0c66f47e399f6 0x231c45e88c91182 0xe7c3df88ba910b) (w 0x40425748df8702 0x12be2cb8e568203 0x165c5508aed1561 0xdfc5588bde91c7)) (q (w 0x314429f88c8921f 0x327c32e491d917a 0xf4c48e81bb14c6 0x35743138bed020a) (w 0x492082c5971c2a 0xce458646bf8d7e 0x357408286250dde 0x11ac24780590d7e)))) (q (q (q (w 0x38540ff801903fa 0x332448b87e709ce 0x36cc2748d7d1562 0xc0028c27074a) (w 0x9fc73e41058b2e 0x334c2bb8e7f06f2 0xfa41f88d4d0012 0x238c487862b17da)) (q (w 0x9fe082859717e2 0x1c2498e9d0f01 0x37fc15243e98b2e 0x79483742a58566) (w 0xde420c82a51cae 0x165c6df8485121e 0x138a152c10507d2 0x2ac448786bf890a))) (q (q (w 0x106484d82a491c7 0x238c2cb86270012 0x25fa152c10507d2 0x107c59882a506de) (w 0xfa4004804f17da 0x165c4718e15020a 0x2c9459381e8854b 0x378c6e143e98b2e)) (q (w 0xfa46e68dbf09b2 0x1c1f88243048a 0x165c4718e15020a 0x32e2121c27f054a) (w 0x38a4155820103c6 0x334c2bb8ed30cfe 0xa9412180090926 0x165c4718e15020a)))))) (q (q (q (q (q (w 0x1c4382424384fe 0x73c69e427f80ee 0xaae4468522854b 0xb1615e82c51001) (w 0xe40a480111745 0x3ed436083cb09de 0xec435b43e988ea 0x2eba26cc5c70b4e)) (q (w 0x1a6c564411f823e 0x1a0433d45778d3a 0x13c438045a7851a 0x1a76279858a8b8f) (w 0x2fd208fc11f1a61 0x107402b47019bf6 0x2cc22b0c3d50ac2 0xe943f3488d928e))) (q (q (w 0x24d2082c105003a 0x6fc44548e399ee 0x39c360487390e6 0x19f434086de921f) (w 0x2444395828d1356 0x1cae1a980e70fee 0x6e23fbc0f11dd1 0x7440dc49118376)) (q (w 0x248607f8242923b 0x37ac49cc46b1789 0x26060fa810c92b3 0x138a4c7ca6506fd) (w 0x124c06049e781e2 0x228431080b893df 0x207c371886e8173 0x1b8e0d38d408c43)))) (q (q (q (w 0x3caa02cc0591c55 0x6fc2a04a0783ce 0x15060398710837f 0xdbc24487931fe5) (w 0x1c4250ac48f1742 0x243251ac00d01be 0x13343b84a5587ea 0x26d409d88a70662)) (q (w 0x110c51388110a72 0xdfc260867d051a 0x29541fa843d083a 0xdac00381631046) (w 0x13367a78a1506de 0x2a642748ce72125 0x23e40bb858b0cc6 0x22ec6ce865f12f6))) (q (q (w 0x243421e88130886 0x1dc615b84cd07ea 0xfd400184c90e0d 0x120c65e81769047) (w 0x283c241881d01d6 0x29f415b843d0886 0xfd43b888231176 0x110c138864c8ee3)) (q (w 0x23043038ccb0c1a 0x2c245fc8e6713be 0xfd446188a71192 0x12c09d88110ee2) (w 0xfd400187068ee3 0x1dc63b88f4e9047 0x20761fa8db71039 0xe5421cc9670871))))) (q (q (q (q (w 0xfd440e801712ca 0x1c6aa481d9046 0x1dc40b184cd07ea 0xfd43b8881d1026) (w 0x1dc40b98f4e8ee3 0x269470f84388ee3 0x14dc2998c13002e 0x13341fa80071aaa)) (q (w 0xf1427044398ee2 0x2b744d28395087e 0x29e44a38ff2903b 0xfd440e852d0906) (w 0x10e43b8836f099a 0x32c42f836692cb 0xadc4da809d03ae 0x16cc7d78b610eee))) (q (q (w 0xb2483f82cf05fa 0x1ba4376830b03ca 0x2ee40b1836f0006 0x12dc1bd8a971176) (w 0x5c5d084411866 0xdac4b287710a5a 0x110c21c83f5099a 0x269204ec43914f2)) (q (w 0x1dc41fa809d121a 0x229c5818894813b 0x39c4ce879a8197 0x368451f803683af) (w 0x79c4f282b71602 0x66429c828d0566 0x3d746678ce10aa2 0x3b442cd8c530886)))) (q (q (q (w 0x1c52586071996 0x58c025809d07ea 0xde7a7816d02e6 0x66643187ff1121) (w 0x20fc05889311079 0x120c513819900d2 0xe042218a0f016e 0x3684486843d0e0e)) (q (w 0xfd400182b70882 0x5b40b98163013a 0x2c601b85991e9e 0xdc2cc80b71741) (w 0xc2e04e8f4f02e6 0x1d343c8861107c1 0x26a444987111cee 0x37c721889f1142))) (q (q (w 0xf8642e8a3d01ce 0x18341a4881d0ddd 0x224c73b8333114a 0x390c44f89a91422) (w 0x3b9438d81630276 0x3d3c0b9885d147a 0x24c2199c037013a 0x7d438885c320ea)) (q (w 0x3e8c45988af1ef6 0xccc06e88c10873 0x1f3400683e11176 0x10ac18588250d82) (w 0x2c409d80350a2a 0x2747a78173006e 0xe3c00684808667 0x22ec38589910f32)))))))) (q (q (q (q (q (q (q (w 0xa5c12b87a704fa 0x197c4c280b7057a 0x7d47d189611cce 0x221c43e888b046e) (w 0x166428a887b1112 0x120614d82ea87c3 0x22c403981f50872 0x3b943b188e5115e)) (q (w 0x13240d688250f9a 0xccc44a830b1046 0x10ac01b80b107c2 0x5cc09d809d006a) (w 0x418a01bcf4f02da 0xadc6d040b191ca 0xade7a7816d02c6 0x58c0b9813b0161))) (q (q (w 0x204c45d889501ce 0x2747a783f5006e 0x130c4b5867c8163 0x1e4c24486f10982) (w 0x58c0038da1038a 0x27440989a102e6 0x35940dd800302da 0xdc7a7804b07ea)) (q (w 0x16346f68a26838b 0x1bec4f58a4b1122 0x3e8c14c88251112 0x714058886310fa) (w 0x4ec44a82b710e6 0x24340b6817302c6 0x2c604e8f4f07ea 0x7167a7816d10fd)))) (q (q (q (w 0x4ec3c98fef0d81 0xfd401b88131176 0x714058809d1e9e 0x23ec3958870856f) (w 0x22da185cab7113e 0x1b2c18590bb1082 0x130433e828d12d6 0x1bc42d785391216)) (q (w 0xadc2448a271b7e 0x5cc0b1813b000e 0x22ec21e8441121a 0x714058809d1026) (w 0x3d3c02583f51aca 0x28845fc42b7806e 0x29040eb89a91126 0x1c51389a508d6))) (q (q (w 0x11041c0890d0276 0x204c45d81c50162 0xadc04e83f5006e 0x2fe215bcf4f02e6) (w 0x219444988a506a6 0x4ec15b890f1352 0x714058817302c6 0xfd401b88131176)) (q (w 0x249215bc09d1e9e 0x39c0eb846b07a2 0x110c22083810276 0x22ec0e280b1087a) (w 0x3d3c1fa82b71026 0x1b1445141c5806e 0x3b3c67081c51d8e 0x181c6c085af18a6))))) (q (q (q (q (w 0x110c05882b71496 0x204c220843d1176 0x2747a7804b006e 0x3d5c004403787ea) (w 0x1834326409d806e 0x71603787108163 0x6e215bc48f0a61 0x93c756430b942e)) (q (w 0x254c55e87fc8667 0x192a1e8c0e1099e 0x2eac4c287f10b46 0x5ac0ac881087c3) (w 0xcbc01f833082d7 0xfd66b688ba807f 0x10e61a8833b0dc1 0x12de4e28e630bcd))) (q (q (w 0x351a261ca7b1181 0xe5c45441218242 0x15462cb8dbe899b 0x1e8a076c0ed0549) (w 0xa547a946f18a7e 0x34e42be8e808df7 0x27ca395c1ad0356 0x168c336477181fe)) (q (w 0xd8c5e08ea68b47 0x1dde2298d2c86c7 0x229a3ccc2832059 0x34b23d1c8bd029e) (w 0x14fc37c48138e0a 0x3ec01282d0903b 0x208e064837e85a3 0xbaa223c501088d)))) (q (q (q (w 0x45e14c8df9022e 0x2106117823513f5 0x2fe411782351321 0xcc6772871b0662) (w 0x1e2242fc59718b1 0x1bdc27147898e12 0x34c17446f79636 0x21964d28b3c90c7)) (q (w 0x21c67c28f8f0cd9 0x1fc2439ca0f137d 0x222e326887d9756 0x139a05dc4930175) (w 0x25c2449c4e51a4a 0x291a450c1031ade 0x3eac458c65f0f62 0xdfc7dd808f14c6))) (q (q (w 0x11ac134819102b6 0x2efc6fa81370dee 0x2a1c0dc813b000a 0x40c6b788a1004a) (w 0x189c33a41918376 0x229c76488c10c0e 0x2eac3f8894d045a 0x19d644a8ee50ea6)) (q (w 0x1bde04b8421011d 0x9e45318675117d 0x142448d81bb0dee 0x941b6836f0322) (w 0x6460818d6f1142 0x4ec61c82431161 0xe94273846b0372 0x40c0dd81911ade)))))) (q (q (q (q (q (w 0xd2451688108ceb 0x229c14c8b03084a 0x19d44498add02b6 0x6441d284e708d6) (w 0x6e444a836d0276 0x40c00281bb06de 0x6e40ad8eba8323 0xe9444981910376)) (q (w 0x22c233ac0050206 0x90c235813b1ade 0x40c1d284e7091e 0x40c0dd81b90cea) (w 0x229c7d188c08ceb 0x4ec1b6836f112a 0x22860dd81030372 0xff2459c1910e91))) (q (q (w 0x56c4498eb3158a 0x228466b88b31d76 0x166c0dc836d1ade 0x40c00280030376) (w 0x2782450c6750322 0x17c56984e708d6 0xc1e98eb307fa 0x56c32f87b10276)) (q (w 0x35bc0dc81911d76 0x1b1a459c1bb0206 0x189c32985991cb2 0x281c0f482870d2e) (w 0x24404a8429004e 0x80a013c05f16be 0xdfc28983cd1e92 0x19d400280271cea)))) (q (q (q (w 0x3aec0ad83d506de 0x6ec6b781b90322 0x139427384b31166 0x2eca013c1031142) (w 0x181c123825f03ce 0x119402f841f1162 0x12cc0138e6f12ce 0xc27284e708d6)) (q (w 0x3aec0ad83d50276 0x35bc0dc819106da 0x22cc45081030376 0x80e73388c0804f) (w 0x2ecc303825f8692 0x1bdc50386e7048e 0x11941be805f083e 0xa1e4538ebb0376))) (q (q (w 0xa344b0827505c9 0x2c2c5bc84bd0cfa 0x3b943b18485088e 0x244737828688cb) (w 0xe74232837f00be 0xf5445980270036 0x4ec75d88a702b6 0xdb40dc88951ade)) (q (w 0x40c00181bb06de 0x6443a488a10322 0x7a41ce89f4804f 0x64602f805d06fe) (w 0x430c01386511c39 0x9c8614287804e 0x4c40648190873b 0x387401282d1026e))))) (q (q (q (q (w 0x6ec143839d01f6 0x64601389b5004e 0x26d470e8025202d 0x64401381bb1236) (w 0x38720c8c0272186 0x948614287804e 0x2302143c027050e 0x1bbc4648adf0c0e)) (q (w 0x9e420f8a630886 0x87c0f4826320be 0xdfc37b82d1026e 0x32473788c3150e) (w 0x430c14380fb0262 0x6ec70e8191136a 0x2c2c1bf8109004e 0x3244a38005150e))) (q (q (w 0xa1c0dd80fb0262 0x9c70e89b52186 0x9e43fa41098322 0x6ec1d286f7117e) (w 0x142446382870886 0x140c73788c31236 0x64470e90c30212 0x303c8614131804e)) (q (w 0x304446442d1804e 0x22e428488c709d2 0x140c73788c3128e 0x64470e90c30212) (w 0x3ef437b439d804e 0x6ec0bf819d018e 0x387421089b5050e 0x242c20f86e90006)))) (q (q (q (w 0x42448d80050322 0x2bea0bfc0272186 0x5fc7ae86830816 0x1ba4464839d117e) (w 0x242c09882d108d6 0x107c49f8509118e 0x4242818e6f1236 0x9c0c88e1d2186)) (q (w 0x2eac40786b68263 0x13a40fe85b90b7e 0x430c0848509118e 0xe942738673004e) (w 0xd940f48937117e 0x1a0416b89f90d52 0x13a407d89b50262 0x39bc4618509118e))) (q (q (w 0x387486181090a06 0x8a098c0270322 0x304445f83a503fa 0x142446384e9050e) (w 0x251c45c8e6f1186 0x64408485031c3a 0x430c07d83611192 0x4c41ac835d03d2)) (q (w 0x324a011c027136a 0x23041ed865f0f62 0x139c235849d1086 0x22f460888bf074a) (w 0x143778ee71192 0x142446384e901f6 0x39bc461841f127e 0x387428189471172))))))) (q (q (q (q (q (q (w 0x10840dd890b0046 0x4244da81911236 0x229a07dc0272186 0x7fc23588950a6a) (w 0x16fc1d285bb05a2 0x1a0c60886b7117e 0x1bcc5d588c9101e 0x3ec6c78f5d1456)) (q (w 0x230c01181a5018e 0x24fc210841f1172 0x246c4638e6f128e 0x13a448585090a06) (w 0x430c4da8e1d0212 0x6ec00180270322 0x6841a487268047 0x14c60381631182))) (q (q (w 0x9e70e89b50376 0x3ee248815f0a5d 0x8c07d8e510011 0xdc4bf40fb936a) (w 0x2992084c0230012 0x3c40618c4d1236 0x430c07d85570212 0x232207dce1d136a)) (q (w 0x26d4248815f1856 0xa640a2812e8213 0x34c07e889500f2 0xb4047821f026e) (w 0x167448d837f03d2 0x31c06488b9203a 0x58c1fc83ef056e 0x15640298321006e)))) (q (q (q (w 0x6ec08488c90012 0x38744da90c30046 0x3ef2084c0fb114e 0x14c17a81a1018e) (w 0x23c1de8edb025f 0x246c1bf802d0122 0x6ec02983ef2056 0x1b4470e89b52186)) (q (w 0x31340168bca8263 0xb2464d41458aae 0x12440608145033e 0x6ec09880090186) (w 0x38744da90c30046 0x3ec08481ef0da2 0x37f2060c023136a 0x8c00440fb81fe))) (q (q (w 0x2fa2084c0c101f6 0x2eb453041318376 0xa647ca842505fe 0x176c5598a84828b) (w 0x1b3480a846b1db2 0x3e5453082ff028a 0xefc62680ce828b 0x7ac0fa88bf028a)) (q (w 0x14c7728763022e 0x213c3a48eab01a6 0x273a0a2c0370376 0x31342cc8f111d36) (w 0x2dc60f85530aae 0x14c44a8145056e 0x4c43a488a706de 0x3040dd80230212))))) (q (q (q (q (w 0x4245f48eba8213 0x3ec0bd80c10376 0x2302060c0230182 0x3ee45e89b30a8a) (w 0x1a0435482b910e1 0xd2440888c71be2 0xa647d18b03045e 0x1d8c4f580fb1202)) (q (w 0x37142cf8ee5104a 0x229c06080231172 0x3aec4ec88950276 0x204458140fb817a) (w 0x205c20c87ef1792 0x251c21e8d050b32 0xdfc28480fb1ada 0x225455689d9177e))) (q (q (w 0x3dc07588a706de 0x5f405e813b1d76 0x3dc0dd81b90182 0x246c5df40fb9d76) (w 0x12c4303846b0c56 0x5ac3d888691182 0x12c0268b030cbe 0x10f2084c13b1f46)) (q (w 0x1b844754131928e 0x204443c88190f62 0x189c3188bab0cbe 0x10a43068f331e5e) (w 0x516048802d06fe 0x80a0b1c25f0ddd 0x107c30381631022 0x4c40a2896706fe)))) (q (q (q (w 0x22f40848e990ac2 0xdbc44a88a70182 0x12c022804d0276 0x3dc07580fb0372) (w 0x8aa022c1bb1d76 0x9744e6404d89d2 0x14c07b80510492 0x2442028c1591d56)) (q (w 0x11407dc023130e 0x51615280088213 0x2b4a084c9f70211 0x405458f84e1102a) (w 0x2fac17f88bf18ce 0x45c14c82e703ea 0x58e1be88950376 0x312c68d84c50cf9))) (q (q (w 0x1d8c0b183d5090a 0x3dc42788a71dca 0x564755805301a6 0xdbc0608109000e) (w 0x13fc3104109808a 0x58e2238b79118e 0x7ac0fa8829117d 0x3b943b18163022e)) (q (w 0x5c4fb884f114e 0xdbc44a80d301ee 0x3aac0a241098212 0x1140118109022f) (w 0x45e01181168213 0x27dc4a380571381 0x8840194145822e 0x1fa2019c091012a)))))) (q (q (q (q (q (w 0x1074019416382b2 0xf5421a855f1ba2 0x3dc4fb805302c6 0x51408b80230376) (w 0x42602280c10212 0x4243a480f701f5 0x142408e4045808a 0x42624284e081f7)) (q (w 0x1e3208bc04512fd 0x170427d8ad9187a 0xae410689ac828b 0xa34159886f05d6) (w 0x51446386950cfa 0x1d8c57185830872 0x25ec3b689ab0fe2 0x21745d58ee50f62))) (q (q (w 0x14fc01a88950cbe 0x23240698f2101fa 0x1fe42428e9913b2 0x229c4da842b0886) (w 0x251c2508115117a 0x21fc06087a3117e 0x116448d822b1186 0x11470e845f2186)) (q (w 0x23b40bc4035822e 0x232429f86670692 0x229c0dd8cdb13b2 0x26d486180c9117a) (w 0x11443f80c10f46 0x221459a8ae2828b 0x2f2a0b5c8bd1192 0x2f040bc81a5010e)))) (q (q (q (w 0xd24306822d02d6 0x225406586491202 0x51446380d50b82 0x2eac32f87f10f62) (w 0x21fc3d188c3006a 0x110c06080230376 0x32422e845f114e 0x8ac45f89b5128e)) (q (w 0x430c70e84591236 0x19f201ac045022e 0x4ec48040878d2a 0x8c042837081ab) (w 0x124c2714117808a 0x45e08b88c6828b 0x2420b5c5c10681 0x1a045fe417b8246))) (q (q (w 0x3b144648a8b1186 0xac01681e91782 0x6ec59890351182 0x14e470e89b52186) (w 0x24078814482fb 0x8c1ea8e3902fa 0x271a0a2d0c30a12 0x30c4ec81330c6a)) (q (w 0x1cc20bfc50901e2 0x15c68686a30632 0x5fc0048b3102fa 0x34fc5e088ed1fc6) (w 0x142470e89b50046 0x5f60a281bb2186 0xbfc0bfcf951129 0x21d436680d301fa))))) (q (q (q (q (w 0xb45e78bcb0752 0x5f441c857b06f2 0x38744da8023028a 0x5160dd90c30a12) (w 0xbfc58f8e9512e5 0x34c07e88951f2a 0x5f6284802310ea 0x27646e28a6503b1)) (q (w 0x8c0be80f10186 0x430c2848e1d136a 0xdfc05e902482fb 0x3c406189d909c6) (w 0x2c541c08b4c8323 0x3ef20ecc4e309ca 0x1cc40bc82d72082 0x1f340ec81270246))) (q (q (w 0x2304015858f104a 0x14c5989035012a 0x5f469f81910012 0x22fc70e89b50046) (w 0x229c0a290c30a12 0x11401a81170376 0x22c1bf41278182 0x69474582670192)) (q (w 0xb47de812f03d2 0x14c81a80950056 0x26d486181bb0012 0x1f140c8408b9c3a) (w 0x3ef404a417d81e2 0x7be029817903b3 0x47471c817d0115 0x3040118145024e)))) (q (q (q (w 0x14244538e1d136a 0x1140dd80352186 0x20ec4bf408b822e 0x1141bf8417022f) (w 0x2992093c08b13b2 0x129423f41458a0e 0x28f429185250be6 0x183432f885d0f62)) (q (w 0x230420183db0852 0x26c003859f1366 0x26e45c88bd0276 0x207446486311e5d) (w 0x5f60dd860d04d6 0x197c3cb87b1120d 0x26c0be842907a6 0x231c27388b90702))) (q (q (w 0x4ec05e8d2b117a 0x6440ce81a50a12 0x5141bf812700be 0xd406081bb0992) (w 0x30c04589d901e2 0x1144da80451c3a 0x231c03a85728137 0x16bc302412790fe)) (q (w 0x192427083d30c1a 0x1fc423588c10a46 0x1dac652822d0f62 0x2254480865f1756) (w 0xf0463985bf0b62 0x1e8c09386631186 0x2f445e088c910fe 0x229c4da853907aa))))))))) (q (q (q (q (q (q (q (q (w 0x8ac45c80c1117a 0x138a093c0450116 0x32424e90350246 0xb3c82081ee8247) (w 0x1274064813302f2 0x6ec07e8c9d09c6 0x38744da80350182 0x8c022809b0012)) (q (w 0xd245814145824e 0x48c0ce81790276 0x229c01a80c10376 0x8c04d800900a6) (w 0x49c0228e1d136a 0x422091c145112a 0x183451c414589ba 0x5141bf842902fb))) (q (q (w 0xf6c16b82cf0266 0xb413188c103d2 0x24404a8d650056 0x5e409d804b0692) (w 0xd40dd819d0642 0x22e406088bd114e 0x24029808b0456 0x38744da80230136)) (q (w 0x12e0918127008a 0x14c01a81bb02f5 0x3874011809b0012 0x48e02289b50096) (w 0xac04c821f026d 0x26482081d88133 0x14c01a81bb0246 0x3874011809b0012)))) (q (q (q (w 0x1144da804b018e 0xdfc13390268247 0x254015802d03d2 0x31c06481230122) (w 0x2402981270096 0x8c0dd89b51c3a 0x26c01a80450182 0x26d40dd8dd88097)) (q (w 0x33d408b41239c3a 0x22c01a81230a0e 0x8c04d800900a6 0x1140258e1d136a) (w 0x2f0467588c8822f 0x2302091c9b50a72 0x4bc306862b146e 0x26ac0918429180a))) (q (q (w 0x229c0dd885d147a 0x48e70e89b500a6 0x4ec21483db02f9 0x90c17a83211182) (w 0x26d402988bd07aa 0x2072093c8b91c3a 0xc84214412f8c1a 0x51670e89b500a6)) (q (w 0x51467a81970245 0x41044648127025e 0x22e401581290256 0x45c1a48bb50122) (w 0x241bf88c700a6 0x26d470e88a7117a 0x12c28185070a12 0x30401181bb0136))))) (q (q (q (q (w 0x430c0458035008a 0x3c4481a4035808a 0x1fdc6268009005a 0x59424782b71566) (w 0x26d486180230376 0x682022c0351c3a 0x584446805307aa 0x27ba025c0350376)) (q (w 0x244af815d0186 0x26d486180350046 0x12bc16a88c28117 0x24647378279118e) (w 0x2447dd808f0886 0x14c48d8e1d0376 0xd8444683d51676 0xd741ac81e90056))) (q (q (w 0x387486180450096 0x272c01a808b136a 0x22c0b0824500a6 0xcdc70e8035136a) (w 0x22c70e80450096 0x376a025c035136a 0xf541ae83f70ada 0x3243fc8b3b0336)) (q (w 0x430c0dd82450096 0x14c01a8161008a 0x12e70e89b50116 0x22c02987210069) (w 0x66a04dce1d136a 0x2322060c0c706b2 0xd241b08e790fe6 0x22e41ea8d1500f2)))) (q (q (q (w 0x230c6b180c9128e 0x9e4141821f0886 0x7a401580470122 0x12c4608045047e) (w 0x58470e80530182 0xd486189b50116 0x3246b140c78376 0x23c1fd821f128e)) (q (w 0x12208bc02b0122 0x16c1ea80c914de 0x7a41ae81a10336 0x304063809b022e) (w 0x22c0b080530096 0x430c01a81bb008a 0xd1a022ce1d136a 0x12e1b58049856a))) (q (q (w 0x2a6c0048161047e 0x6ec0f3805d06ba 0x26d486180350046 0x12a02dc0451c3a) (w 0x12e0dd80350182 0x22f2045c2830d85 0x23040b88b2b025e 0x231c04588c30e4e)) (q (w 0x6ec28385091236 0x7a40158161008a 0xd2470e90c300b6 0x26d401a83611192) (w 0x183443686dc8137 0x1a0c39388c11656 0x31c55588c6818f 0xac04588c3008a)))))) (q (q (q (q (q (w 0x387402d81e92186 0x3272045c1bb136a 0x1aac04540c781fa 0x22e02288c906fa) (w 0x324435580c91675 0x3f64da83612186 0x6ec09c821f168d 0x45e70e90c30056)) (q (w 0xdfc1de80d10131 0x26c04581170192 0x7a4025834906c2 0x3874022800700b6) (w 0x430c4da81610182 0x22f204cc1bb006a 0x114013881b0a7e 0x179436540279186))) (q (q (w 0x168401388c70636 0x3244e4837f0132 0x26c04580fd022e 0x12c1a483611192) (w 0x7a400380451c3a 0x430c4da81610182 0x9e02d81bb006a 0x232445f8eff17a1)) (q (w 0x22544c28adf03ea 0xd40dd83c5018e 0x11470e89b52186 0xce468a40458886) (w 0x324022837f083a 0xa0c10f8d631186 0x11c460809104f2 0x9c1168245009e)))) (q (q (q (w 0x58406081e90056 0x26d486180350376 0x3632013c05b1c3a 0x7a4015891f043e) (w 0x3c406180c1033a 0x6ec013800902ba 0x26d486180350046 0x312013c05b1c3a)) (q (w 0xac1bf81e9054e 0x57407880c314ca 0x17c004891b1796 0x387402d802700a6) (w 0x8c0dd90c3136a 0x8e01a836d006a 0x317a013c27f0e15 0x181c2d483fd0b7e))) (q (q (w 0x422431282470b1a 0x158a015c1f50062 0xe0429285ad07a6 0x40c58584e508d6) (w 0x20943e6865f0f62 0xd9c01583c0806b 0x230401a84e91f9e 0x7d4412820b0f9a)) (q (w 0x167c44a88b9117a 0x35bc1b6836f0046 0x40c0dc815b0276 0x3cb2015c009039e) (w 0x1ec444984e7020a 0x40c45f865f074a 0x6e409d815b0056 0x240818d6f039e))))) (q (q (q (q (w 0xd63158b328057 0xae1b6802b114d 0xae01580ff0549 0x33a019c5e90065) (w 0xb4a022c1cf1216 0x11e76c86cd044a 0x244141865705a5 0x2e52025c047011e)) (q (w 0x34c01185391f2a 0x3aac1b780f716f2 0x13e1b68a830056 0x73c62584b902c5) (w 0x13c247805880b7 0x1c00b805b096a 0x13e0158eab01ee 0xda2045c0230141))) (q (q (w 0x2460e78fb9139a 0x24451283fb00a1 0x14c40d084c5019a 0x39bc22f808b1896) (w 0x73c02780330886 0x14c0ac800306da 0x13e0158eab01ee 0x73c26d80450065)) (q (w 0x3aac07b80530006 0x73c025804e8067 0x3dc029800306de 0x11601580331d56) (w 0x3cbc37382632105 0x156402c404b812a 0x1c00b805b102a 0x222c05c404f9d56)))) (q (q (q (w 0x2054374822b0c1a 0x2f046258163098a 0x3ef402784e1077a 0x110c01980d304f2) (w 0x564841836f0096 0x73c75580f7000e 0x5fc453404b80a6 0xbc5e0816308de)) (q (w 0x273485b808f06d2 0xc15990830096 0x1c0ac805301a6 0x3aac07b8b79039e) (w 0x1b9c85b402f86de 0x3ca4546404b83ca 0x23c7de82632082 0x12c841802f008e))) (q (q (w 0x14c07b8033008a 0xc0038eab02b2 0x73c1b7836d0056 0x139466884e68057) (w 0xee438a8824805f 0x15fc12b86e08067 0x1e0c324864b03c2 0x1163448c3d1ab2)) (q (w 0x114c6ad86d30c91 0xc1c18186b7008a 0x24d44d587f1101e 0x116278885d1756) (w 0xc41083a31acd 0x12e46f843e808f 0x13e3608c430ed5 0x1d9c1a8806106ed))))))) (q (q (q (q (q (q (w 0x1b7a028c30d135a 0x14602882c10586 0x1664d787790725 0x138a02dc13b153d) (w 0x35d2030c49101fe 0x32a449a407580ea 0xe04798408b86ce 0x5c17484e105fe)) (q (w 0xafc437408f81a6 0x2463c188090d1e 0x24c204cc1490d81 0x343a04dc00f0022) (w 0x176c4d240a18422 0x30608e89c50173 0x3163d18e811179 0x3892063c7830f8d))) (q (q (w 0x7d47ec82eb051a 0x33e2cb811e819b 0x34645c8803117d 0x4401c840d0fc5) (w 0x1b0467487a7075e 0x3c61b3865f1626 0x3f645686f1116d 0x1e9c63683af0dfd)) (q (w 0x3fe32f8ce906ce 0x151c2248a531305 0xd9c4cd8795157a 0x40e412882719d2) (w 0x3f745b184bb1eed 0x22b202ec05d0c6a 0x3a0a08bc29908ea 0x197c3d88b8b1b06)))) (q (q (q (w 0x48e4cd8af6823f 0x16fc35e87591bf1 0x4a60738384824f 0xfa45c58a350ff9) (w 0x1c0c477412b81fe 0x1e0c78e412f919a 0x51622983668273 0x1120a4c4f11801)) (q (w 0x56646180458b82 0x22e20aec379074d 0x57c61841618a56 0x58e24a82af01de) (w 0x5c671f8c0911a9 0x2ae20bccb6d0b29 0x10bc291417b829a 0x4ac45d417d82ee))) (q (q (w 0x2be4069806d1ada 0x229c0a7812b8b3e 0x26fa0bfd08100f2 0x64611584e90946) (w 0x3b5a026c04d1175 0x2f545e086ed06c6 0x66e3d0843e832f 0x6761508f9d0ead)) (q (w 0x7a20d0c5d917e5 0x22620ecc16f1a9e 0x219c573858508d6 0x6840ec86e31c62) (w 0x8ac2748b67073e 0x42040bf81a706e2 0x302429c81d88343 0x25ec41a8fd304de))))) (q (q (q (q (w 0x22ec45a865f00d2 0x80e58682f683df 0x2f045078a8f0999 0x6840f7421f8ab6) (w 0x80a0d0d08102fe 0x7be418859708b6 0x80e15e80a30339 0x230455b8e6715f2)) (q (w 0x42040bf82db03de 0xdc20d0c1a1029e 0x6860d081ef834e 0xfdc72a884703d1) (w 0x402a110c597000e 0x896840839f1a3e 0x2eac3dc90bb0ca9 0x8960d088b7044a))) (q (q (w 0x121457080d30fc1 0x53c4df8443141e 0x5fc840822b09d2 0x364427417f844a) (w 0x22ec5bf88c8847f 0x22f40d0822502fe 0x13a40f5812682ff 0x49e1158de1199a)) (q (w 0x11d422f84f10335 0x1e8c46380231176 0x22e40d38e1d117a 0x7620cdc17f00f2) (w 0x10f20d0cfd3026a 0x232432f87b11e0e 0x40c40cd87a30342 0x69c70e845f117a)))) (q (q (q (w 0x5fe03c817f1172 0x35b20cdcf730e15 0x10ac09541a1a12e 0x8ac45d412b829e) (w 0x89627484f103b3 0xec400884ed00b1 0x102403c83cb1f6a 0x11d432f87b10a4a)) (q (w 0x22f202cc1ad1d02 0x4204453812b8256 0x1e8c2cf80588493 0x22f412480231176) (w 0x1c4c3fe4059918e 0x34c07383f48493 0x10fc069865a84af 0x8ac1cf84e91ada))) (q (q (w 0x23e43bb8b8284bf 0x1cc03680df0e0a 0x22f412f88bb15f2 0x5fc46188a70f46) (w 0x208c113425fa102 0x2ac42cb8e291846 0x116402b87b6844f 0x1bc5b284d484c7)) (q (w 0x23c42c1853b035a 0x2eac3dc844b09e2 0x197c3d387b1086e 0x22f445c80231176) (w 0x97c463817f1186 0x3bc061898e84cf 0x7ec110800910a6 0x24ac1318ab1044e)))))) (q (q (q (q (q (w 0x165c4da80230376 0x24ea0fdce1d2186 0x2254131c8df12ae 0x165c70e84f103f6) (w 0x231c0bf8059034e 0x99c12f80231176 0x134c23b819c82ff 0x2adc73381ad057a)) (q (w 0x1e9c01188bb05b6 0x14e44ea419d8cbe 0x251c20085830192 0x10fc22089450886) (w 0x13c40ce889511be 0x26d40dd90c31c3a 0x2eac3dc88c1117a 0x5fc01188bb034e))) (q (q (w 0x1e8c45388c704ce 0x162202cc05904be 0x1d2a064c4450a96 0x285c789417f8e1e) (w 0x2dac17c8dbb1c52 0x6762cb8243020a 0x3d5a0fdc13b1d5d 0x22ec01484f11efa)) (q (w 0x420401b88c70342 0x2c3c2bc41a180b2 0x39c3dd813b0fc2 0x1f0c18f88bb09e2) (w 0x231c0d381a1112a 0x68602c908107e6 0x3afc2f581e31cfd 0xfb40ff87e71846)))) (q (q (q (w 0x32ac0ce8cd70012 0x26cc2a8419d8b2e 0x97e2cb8aa70912 0x9a2133c3970d59) (w 0x30cc00b8269804a 0x99c6268925013a 0x2bb4113426f87e6 0x6762cb819d03fe)) (q (w 0x6ec02c826f2101 0x387486189b50046 0x245a0ffc1a70342 0x197c74387a71c92) (w 0x11ac2938bed171e 0x154c2ac85570f02 0x231c01188bb09e2 0x398465f81e884df))) (q (q (w 0x1542143c3131f92 0x1e9c14388951fae 0x13c40dd87ab0cbe 0x9446380231176) (w 0x9bc6918c070012 0x387402c81ff136a 0xa1e0d381a12186 0x15442358fb11c35)) (q (w 0x24143819d112a 0x1641378c071a46 0x69c86189b50376 0x68401188bb09e2) (w 0x23f20cec1ff118e 0x383a0b8cc0902e2 0x322455e41a18ffa 0x11cc46441ff8826))))) (q (q (q (q (w 0x2f5462689a510d2 0x229c29c8c091176 0x1e1427b8e0e84df 0x22143c0c915e6) (w 0x40659680370202 0xa863c984a10f65 0x4ec1e98ef1156d 0x11ac11b8da5144e)) (q (w 0xa9c63c8a98854f 0xe041cb84d108d6 0x110c674826f087e 0x13c43dc87a7147a) (w 0x2eac32f885d1d8e 0x2cb408080091176 0x230445380370b3a 0x246c2218cc284df))) (q (q (w 0x49c2748b7906ce 0x110c02541278456 0x49c45d88f909e2 0x42040ce859d00b2) (w 0x9bc44a88c7114e 0x67446380592102 0x9be1a48e668097 0xe5c26a83c90352)) (q (w 0x197c3d3843f0702 0x6a601188bb0376 0x117c41080090186 0x430c4da8e1d09e2) (w 0x69c02580231176 0x229c02c9081006e 0x12e0ce88c1118e 0x1344072806d038d)))) (q (q (q (w 0x113c21f838109aa 0x13c447c844308a6 0x39632f87a7118e 0x24ec626848b2129) (w 0x57c0d4845d128e 0x39486189b50186 0x3d6c01b81a70052 0x13c40e188370b3a)) (q (w 0x230c5d587b9118e 0x369c09440e59182 0x1d8c072889511be 0x3d6c45d8ee509e2) (w 0x420445388c70096 0x12e0ce80590b3a 0xdc2478da915c1 0x6a62c6867a81cb))) (q (q (w 0x31ec30b86810bea 0x16c36041c38466 0x58e0b1800880b7 0x71e1cb845b1151) (w 0x3022153c4f100b5 0x14dc29c815f136a 0x1d344bd83d31b0a 0x1254655858d0cbe)) (q (w 0xdc07280291176 0x16402582372102 0x230446388a7034e 0x1d4360404b833a) (w 0x38c06e871080b3 0x12c0f7405980b2 0x1d634d867c8097 0x2b3a072c58d0e99)))))))) (q (q (q (q (q (w 0x4a0f7c04b0b36 0x3b1c45d40138d02 0x10f422084430742 0xc52188e10802) (w 0x307404242b5810a 0x37e06f811e857f 0x1fc427b84fb182d 0x2bcc27b8c16823f)) (q (w 0xb3e22587031c7e 0x26ba168c59b1f5d 0xb56399870508e2 0x1ed427b84fb0c3d) (w 0x2eac40c853f1f9a 0x8cc30b85f485af 0x39dc12d87ec8467 0x229c42784871832))) (q (q (w 0x3a4442e8a3d118e 0x12c45f88250f9a 0x66c76042e78582 0x10c19582530d82) (w 0x1f3474885f31ea6 0x28fa0cdc2c1104a 0x96c3f684070826 0xb0417381150336)) (q (w 0x217451e88c7114e 0x22fc41287cd1d22 0x311c3d1419b8096 0x229a160c8830276) (w 0x297c42e8a3d1cee 0x7dc6ba42e79182 0x1ad43c283331cce 0x33a420383b509ee)))) (q (q (q (w 0x28f445f88a702ee 0x7de4608a5f10ba 0x229c12a82c10675 0x1a1c14982ec8583) (w 0x14e460c82c10fda 0x3a440cd82e703ee 0x229c0f78a5f1182 0x18fc46488bf118e)) (q (w 0x3b9438d88250f9a 0x66e025885d147a 0x7842e489430d79 0x1a1c23580a50e1e) (w 0xbb433880d3001a 0xcac12983270d82 0x229c2f98f530086 0x27ac5d5880f117e))) (q (q (w 0x297c42e8a3d104a 0x13dc5cc40439182 0x33a420383b51af2 0x96c74481f782ee) (w 0x18fc1a480430c1a 0x297c42e8a3d1192 0x156443440439182 0xcec16087a3027a)) (q (w 0x12845d8425b914e 0x229c0a7813d0a9e 0x76a160c5391192 0x2fe477c800d053a) (w 0x1fac3c382c10d82 0x96c0fb8c190c46 0x229c02182e70c1a 0x3b9438d863f118e))))) (q (w 0x297c0cd885d147a 0x23240f788c10096 0x19242098f588087 0x110c47c8a3f160e) (w 0x16a41c08015087e 0x231c46185c10ff6 0x1f345d587f1117e 0xac8b9104a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(9,74054824005140013426073642),(10,9150666050920921022496),(11,14161666199),(15,972895730905170071),(17,1761313),(19,355812960817709074),(20,963884131992879242),(21,118208171581585),(23,118211393142934),(24,139104395567159),(25,2454453844411180794473893188698150),(26,9335174026811630264434),(27,14698537099),(31,1414163272303001611),(33,74962292984488244965277727),(34,37783396483986388001677345),(35,8634116677870652891271),(36,465521978768795551508016021619),(37,136354945515551),(38,127007485272150),(39,65289926773522866186215450),(40,63140865398117378243453527212329074712),(42,9187564043226314096813),(43,936862535705043083),(44,123615579906902095955222538),(45,8080070268882895757334),(46,616566985867926131068355354738),(48,986407080079646867),(49,616564870211051010642616639692),(50,109407246106646),(51,9335174030109829619916),(58,1139526166593814642),(66,126456119214201),(67,1121513419297931378),(68,66498631664601462463430801),(69,8892123343588780605472),(70,9335174025161289031864),(71,59489240974911546821687636308655530022),(72,2515308503279485165888258095636502),(76,409845160357314579),(77,63229100089351),(78,1058466873409659014),(79,9187564034427402395801),(80,166030081343529),(86,1085497268072366281),(87,1585329197416120397),(88,1657454962584191024),(90,1058466322848080019),(91,8338914727845095194738),(92,9335174025712856965339),(93,1098996516981465202),(95,623997044324473768516387455091),(96,9335174024612539990130),(98,8043618148896148742175),(99,195168951697480),(100,1585335793613381664),(101,837769593967050778),(102,886458763679773548575596142614),(103,76473450479741743960539250),(104,1035941169899167766),(106,698121168120897578),(111,19109802600157536914409200847297896454),(114,124801751007274),(117,10470162465),(118,716158662683549841),(120,396364598112149526),(122,55616380669045303061651592),(124,13577884581334025592912),(125,9335174018564957085810),(126,5111707018196643132216373019934742),(127,34760380859587575962779680),(128,8523413695980551921847),(129,309519467528014383525246058528),(130,1058472920454586482),(131,968389382498607239),(132,972895731307823218),(133,1085496717980836020),(134,11437526309087280939033),(135,626472919716927443170583044121),(136,1657386792527913033),(139,65893319875754501448589363),(142,1139547609688113266),(143,8356659802408406473915824998129744),(144,2535600809452275280066320586252314),(145,15533140412437671641110),(146,9187577556224219463794),(147,2765606863079965477694527868339474559001878560),(148,93695994163116321102151711),(149,69823509795469320947761183),(151,8855473096551423475744),(152,116562125734033),(154,1139543211708235809),(156,35364179619045444489150503),(162,62128313147424),(164,37481165033591828967514144),(171,14026506272),(172,72540161407888363469856801),(174,963883583713894534),(176,927810250299236400),(177,66195440839381188409868402),(179,102814740168737),(181,13577731446301505978471),(183,1139543211641249949),(184,106394622792125093753053216),(186,62129386946608),(187,6174670880),(188,4206335084793312657414),(189,225331384349017657608155389958),(190,12765561280205808730138),(191,164378196393990),(197,616566985314505793359047762065),(198,1139543211574140983),(199,8154397715624180719752),(200,127008023109664),(202,132505983983792),(203,42041866001036592835380773137134305395),(204,9297870667658014490654),(206,1117021915707818015),(208,123323420671517854823710752),(209,1139547609418842205),(212,134152364900451),(216,1288047087694594070),(217,128108540477495),(218,1035947225468428422),(222,9335174030110903435433),(223,50031738740765),(224,508956791510655001),(225,940943844211168035737010921517),(226,1842015680384352262),(227,8892371093803075444918),(228,131955220512856),(234,76473708761182573486997692),(235,26297162157928485549760538),(236,127008090218582),(238,111234457600773039487164461),(240,222104838832168),(248,13208413748962376736809),(253,129207314800667),(255,911224822743391341560090714189),(257,4206132398073284124695),(258,132505043869767),(259,136354878382214),(261,1035886744274853947),(263,891425031574052344718489616454),(267,9187564045975429071030),(271,76473450461721847154524317),(272,4766938251050645703121184612245618),(273,127006882013353),(274,127007485534297),(275,41210936229538909918150507829535121522),(276,136355549880457),(277,127008090284239),(281,13356005718149585920045),(285,76473745654660274001789006),(287,83568722436119),(289,1058472920454709362),(292,3283912300072813297704),(294,1121523315238363340),(295,359),(299,1040445317067300887),(303,71032915284526946693070962),(305,5030631862748276191061864819908639),(306,57181517660198),(307,1040445326933696657),(308,64383085141138172070207623),(311,103911029956634),(319,26105995282),(323,15054128499943426088992),(324,1396214297688203286),(325,8154447284910453022918),(327,4612194984013112729631),(330,307043890381960378622180409382),(335,17531416866987303042629638),(336,38385900738543649946240151957885485084),(337,6287829244992428595538186706436102),(338,716158662482223249),(339,8080218887670598983702),(340,102816485367922),(341,104579721240475249228259354),(342,128106997817479),(343,100617327632498),(344,102816350888050),(346,42041866001037499677332957944678916128),(347,990912328974418034),(351,1035946125688234105),(354,517963990765641781),(357,896306371617738378730550288463),(358,139102986346675),(359,7464798281412636652810498506088480),(360,8671005662968200773747),(361,9187523502580377649304),(362,19109498344203116817389008955421835270),(363,37783396497502135961477152),(374,1053968764427460658),(375,9298140884735168348190),(376,100065759387671),(377,9187564045425673175154),(381,1121528813870309583),(386,1139547611097399374),(389,8670987616130876752011),(391,1139547608681250930),(392,9335174029561080242357),(399,127008023109785),(401,120410080493651),(406,8560329705974331482318),(408,2213875031462415384582),(414,9335174026812032729202),(416,1657437920154189928),(433,1139543210299138205),(435,5906235424),(443,220457719136328),(449,297137346941367964621597106216),(454,563012631691485213),(461,544997684231725112),(480,16107814993),(481,8670956116773820227699),(485,47834259308566),(487,9298240006267967348906),(488,826972057051852366034575482903),(490,995415378846400626),(494,8892389116448593272946),(496,4169450606049607680042),(497,5111707026056321477463310483988541),(498,8276050094276458821431119690956810),(500,284757040001736913736574427158),(515,1630361895557537869),(520,113812943544455),(522,119857236893723),(525,111611974221965),(530,63779392602162),(531,8043748803866770071667),(538,1139532211961094177),(540,114859537981668596111482906),(541,7261850416460390540085381659287594),(547,1121514519010951282),(561,8892389116448727556210),(564,1080985420496978064),(567,1139528917520367730),(569,563016481592795165),(573,75264635318065312367788238),(576,11437499269896189689875),(580,120410819158130),(582,117112149532786),(583,120410953375858),(586,120410684416114),(587,1085497266461343889),(589,963886882650996851),(591,391858252256043039),(593,14026473504),(599,76171477279255116050219122),(600,1558295504352665629),(603,626472924366146531821647741042),(609,15704997931),(616,1540279456911474758),(617,1540279456911474710),(618,1540279456911376406),(619,1540278906820018198),(620,113652235457531251960594505),(636,1139543212648259791),(638,972895731307700371),(647,203965581623328),(648,75264524642103368145567896),(651,8671010155020405497970),(655,1558296054712647754),(656,1558296054712647706),(657,1558296054712582170),(658,1558295504352788506),(661,563012083009577008),(672,224852208402442),(673,563013732679770189),(674,702620371849437243),(680,71032915243979706371031154),(690,1585399019894145056),(692,68727262109756),(693,1058466323184050376),(694,1085496716705276043),(695,9298240006267967594703),(696,6936839127603273488371326264623110),(698,117112015798416),(699,9150643533480057020530),(705,193520221225040),(707,193520221224992),(708,193520221159456),(709,193519952724000),(715,129208120270962),(717,15436898419),(718,15705333875),(721,111829918476949987696984103),(723,124252666609715),(739,1585333595127021600),(742,126035128894303908177338399),(744,8670987648570161209459),(751,8671010166567828144242),(752,136904701567183),(753,626472924366164547869290889416),(755,8855486620552029077654),(772,13825720464),(782,1396146124410241031),(783,7707625169460437423097580949741640),(784,63473070155292609173970966),(791,8670987640872774353051),(794,1121528812594897041),(795,9335151492319476555933),(796,9335174029561348718773),(797,5111783787106199814651092227203186),(802,1121523864994152632),(804,1657386792527921232),(805,1657386792527921200),(806,1657386792527724592),(807,1657386792259289136),(815,428),(817,76171514199764863985188979),(823,13060808273374600577066),(827,1121520566727778418),(828,134155586912370),(829,134155586650226),(830,134154512908402),(831,124258908258418),(841,139104933027954),(842,136905641074802),(843,136905640812658),(844,139104664330354),(845,139104664068210),(846,1585314902959194137),(851,9335169523759611019379),(853,1135041810500321395),(856,940940819941246109653683372112),(859,1693419988130267224),(860,1693419988130267192),(861,1693419988130136120),(862,1693419987324829752),(863,972895731307430002),(864,17594266632214),(871,136904768463029),(877,1711436585663037532),(878,1711436585663037500),(879,1711436585662906428),(880,1711436585126035516),(882,75264635322574959376261330),(890,76171514199766513923932342),(892,563016481593196636),(893,37480943641132247355310118),(894,68725382578205),(896,1040449724912812182),(897,62128313196576),(898,213856219643910),(899,1035945575932575878),(900,216055242899462),(902,34456525915544702910005266),(903,222652312666118),(904,224851335921670),(905,224853617901608),(907,108203325485551235583762487),(908,3514655),(909,3547451),(910,972895731106177048),(913,76473745564587181741637746),(916,2892063),(917,12618090910408098717727),(918,1657386792527921231),(921,409868250168680467),(926,3318049),(927,216057524879400),(928,218256548134952),(929,220455571390504),(930,216059672625224),(931,3187043),(932,10201727009),(934,58830449360938),(935,6145825153060858341837383464468486),(936,3481903),(937,3547439),(938,7626493056676983223126425174900808),(942,3449143),(943,481935193277063238),(944,616566986015693764833307975794),(945,3547447),(946,990912328639283339),(949,50583642456090),(950,3416379),(951,9335174009766783688818),(952,1040451924875534483),(953,1693419988129865753),(956,3187015),(957,3099395317538511470598),(958,1630433372470599739),(959,3285347),(960,76171477279255118197964914),(961,222656742391880),(962,224306009833544),(964,179771359182854),(967,4243160996958571937803),(969,1040451924674601105),(971,3514703),(972,1085494517749325969),(973,10551929453568162258970),(975,9187564045424867795058),(977,119859249930267),(978,1585329197415661585),(979,3514711),(980,75264524642104469267742834),(982,581898015011997952938223919218),(983,127007486189713),(984,3514715),(985,37480131907821365445066780),(986,68725584363552),(987,8670987641972487307402),(989,66196141802109452939427862),(990,1585329197147611168),(991,396364600662482975),(992,139100906021032),(993,136351656951960),(997,8670956121173276180594),(998,3449191),(999,371),(1000,104576326593708772664172570),(1005,75264155635162102235725938),(1006,75264524660127114853007474),(1007,75264524660127115389829327),(1010,7305658334849832984711),(1011,1058472919313989746),(1015,124255217016946),(1021,13208949747138566045766),(1022,224306345467980),(1023,68724845707293),(1024,522480784801194034),(1025,463919145969901590),(1030,11585118278274758623261),(1032,138550948626493),(1033,3431504264859693957126),(1037,563016481593065532),(1039,66528238829624),(1040,127007553347719),(1042,420),(1043,424),(1045,37783175023969513712836634),(1046,86871620321313),(1047,1121528812863619241),(1053,1040453024387555530),(1056,2176950011520534855686),(1058,1121520566324584562),(1060,1139547609687761010),(1061,963870386419859479),(1062,963872585039945786),(1066,14631010397),(1069,106394622792125097779626016),(1070,416),(1071,8671014676762847412338),(1072,616528899539132577154924429334),(1073,1396198901371297830),(1074,9335110967620082966728),(1077,563016481593032760),(1079,30790016974870),(1080,503669413082284390307364254105614068105260),(1081,1085494518219440335),(1083,563012083009683516),(1084,138553096110173),(1086,369),(1089,1035891143395065898),(1099,1080977172481056822),(1109,4612203994514123972650),(1122,1121525515335147634),(1128,1139531116342124698),(1129,9298240006267967611085),(1132,8043744286519219970071),(1133,58827899101234),(1134,846816880043695580120248672326),(1135,8523328116583991533599),(1137,8523287566047618203704),(1138,517946396431826966),(1139,544983387359035417),(1140,98413471825979),(1147,31736221446968253834412038),(1148,136345280970784),(1151,1035945575932018763),(1152,517946396431958042),(1153,986407080079966322),(1154,16107307057),(1156,1504264403250921542),(1157,14832836817),(1160,87421510402081),(1161,113813212446865),(1162,48384350765078),(1163,1058473471284658290),(1165,119311441690777),(1166,716157013416132753),(1168,8671010164365583343730),(1169,13872496542763753201751),(1170,1058466873409683663),(1171,76473708761179823500034248),(1172,28723617905),(1173,13893034119),(1174,827043686533867342118183862342),(1175,3481959),(1176,517972787932479526),(1177,569517102945257196904988704902),(1178,66527433523256),(1179,544999334170386520),(1180,1666456670857748530),(1181,9150666051479267770566),(1182,118211393175687),(1184,119311240388806),(1185,115458788237401),(1186,13893214406),(1187,116562259992721),(1188,1657439569421631536),(1189,3547423),(1190,1360143716006101034),(1191,1040445877024604298),(1192,13892198471),(1194,13960339527),(1196,7505063546636816165178097359806514),(1197,968386083359498375),(1198,106394770266964405961097232),(1199,842271545871089778),(1200,32438948806682),(1201,14020088512500382261301),(1204,1058466873409265803),(1206,139104596893867),(1207,1139543212648366288),(1208,1687696),(1210,1139547609016713330),(1211,75264155662188648540119154),(1212,9335174030111171772494),(1213,3514721),(1214,9187446934790850691186),(1215,1687710),(1216,11437526317885521584153),(1218,3221569574),(1220,1040449725382910154),(1221,128650578813027),(1222,1139531116141191322),(1224,17833685210871661313736710),(1225,120407194820742),(1226,1697887849535553558),(1227,68312278770055771986509938),(1228,26297162157928486757777430),(1229,3449175),(1231,886441239347285044675279118434),(1233,26599578134329822517215302),(1234,139103053766856),(1235,1117010367546597430),(1237,3416445),(1238,4427475311459307946008),(1239,213310893555784),(1240,120960977133715),(1241,1058472916428152946),(1242,10604478497),(1243,1121528814138679501),(1244,1139547610090455154),(1245,1062978720179241074),(1246,3416411),(1248,968390482010407057),(1249,2941271),(1250,1139547610493419634),(1251,1121498023584923801),(1255,69823546729544850863652978),(1256,13208413754460270542886),(1257,8633787858466026315806),(1259,972895730905047175),(1260,118211795427475),(1261,132505111175335),(1262,1657386792527667271),(1263,3481969),(1265,136901614207129),(1267,972895731106128019),(1268,11585118287070851473434),(1269,3449203),(1270,132502963200105),(1272,101716705247376),(1275,118208171532426),(1277,1918659564040838266886),(1278,3947837442596651810822),(1279,1612345298024710199),(1280,9298275992726473170974),(1281,3416435),(1282,1139539913509404845),(1284,13651153631026661179442),(1285,4685796232327918672635962653196402),(1286,13356357008817132494890),(1287,132505379938511),(1289,37782916774041237999403034),(1291,129207784136843),(1292,129207314800838),(1293,1657391190909968401),(1294,1139543212648317098),(1295,75264524642109967430238414),(1297,8458391237142673787398800298926106),(1298,1139544862318485724),(1299,1139531116342493384),(1300,986406529451647123),(1303,9334899244551123501081),(1304,990912327095312498),(1305,3481963),(1307,13355929156955451023419),(1309,139104597278829),(1310,3416427),(1311,66526628151328),(1314,36573880323514957748928556),(1315,12766200861180406939674),(1316,132505379922118),(1318,3039585),(1319,1085497268072218825),(1320,1139539913173852367),(1323,1058466323049865370),(1325,990912328102043782),(1326,1058459725509836934),(1327,128658296430691),(1331,9150670557827942711496),(1332,7969961830324536705174),(1334,4169198374779969855506),(1335,968390482010407111),(1336,1139543212648169641),(1338,7933045821426375999626),(1344,9298280537014675341427),(1345,1302582),(1349,9187577558973267247304),(1351,14564319433),(1354,1139543212648005808),(1355,8117553800061971415155),(1356,16912711773),(1360,986407080079573106),(1361,1139539913039519898),(1362,124259646742642),(1363,1017933926604423282),(1364,1058466322915647686),(1365,136905573990569),(1367,100065222246431),(1368,1058472920589369458),(1369,120410617782426),(1371,58827831918618),(1373,940939013525403965817992208413),(1375,6774587278111916776881606179225670),(1376,481935743771099215),(1377,68725584314442),(1380,1099007517198532722),(1381,8634067138824709456076),(1382,846849518089030855946956030024),(1383,76473708761182573218447475),(1384,13356005721448725102666),(1387,1121528813870252208),(1388,563012083009781840),(1389,1085497818096238760),(1392,1040449725517127830),(1393,1558314196654440474),(1394,13960339531),(1397,32039412254177976394006534),(1398,1139539913509396685),(1399,1139539913509298381),(1401,1585333594590093344),(1402,916142128071627735384957280306),(1403,12618554848791562485782),(1404,409860003831472150),(1405,63779392733266),(1407,103371717906723774963310614),(1410,1044962122311057585),(1411,66526359715872),(1412,28455182449),(1413,118761685926023),(1414,9335137998015013822650),(1416,62128581705807),(1419,8486475169637500305608),(1422,132505849684173),(1424,1121523315976634537),(1425,563012083009732650),(1426,1121523315976364201),(1427,1121520564311597170),(1428,71032952232058840738758770),(1431,1121530463808970968),(1432,129206576603275),(1433,1139547610761887858),(1435,129206576603341),(1436,11585037213481465954335),(1437,8117409652433872838689),(1439,124259109585010),(1440,9298276030116244635762),(1441,1032495794575179479632694444058),(1442,132506923425997),(1444,1121530461929537689),(1445,1058466323049701515),(1447,11437373169657520209951),(1448,73752592536779443454320793),(1449,1139540462795399282),(1450,8707921672962785788108),(1451,12322934004626561294410),(1452,8707921659766699933834),(1454,1121528814205984976),(1456,9335151511563212128460),(1457,9187564043225643262066),(1458,26297235985448724523532298),(1463,50033148035101),(1464,517972787932512298),(1465,87971601793047),(1466,76473450461721297466007696),(1468,136351656902713),(1470,50033617788953),(1471,4612095893826194112543),(1472,8892389092256384262289),(1475,9187564043223428407410),(1476,12618117929805699014681),(1477,50032946708506),(1478,9298240006267967611082),(1480,9298240006267967471818),(1481,1540278906819895321),(1485,3911169165215450349574),(1486,1540278906014588953),(1487,129207314800711),(1489,30830486416546749686562822),(1490,76473745650166570851860680),(1491,9335174027361318961352),(1493,413),(1495,1139543212648267957),(1500,9335038907277064642675),(1501,34457559077345613054541842),(1502,931039717331005828323848421448),(1504,139103053611165),(1505,87971601760283),(1507,1585335794150318160),(1510,114852565094406983399596124),(1517,1121523315976626377),(1518,972895730301067417),(1523,972895730300870809),(1527,931043344219167655751412547668),(1528,1139534964968824946),(1531,1139534962686836850),(1533,1139547609620979900),(1534,563013732679901276),(1535,224851671531530),(1536,37481165033591828967522336),(1537,1053968764359983142),(1539,1058466873409249419),(1540,1585333595462623264),(1541,222108463186019),(1542,1085496717980950733),(1545,1139531116678127770),(1547,61147003124512628533347499552801423432),(1549,36271648864101102147436584),(1552,1139531116543623282),(1553,127008761258150),(1554,12987070844371237863453),(1556,9335137998014275797193),(1558,1139534963089514610),(1559,9187464955233519591538),(1562,1139547610090717298),(1563,2214846489),(1564,8523382168580378509426),(1566,1657393389933232205),(1568,9298244509318174679241),(1570,1666466566462398514),(1574,121510733349021),(1575,1040450275608092807),(1577,130306356666570),(1578,9298244509318241714383),(1580,1044962122311057576),(1581,1139544862318362829),(1584,12618090908207934595091),(1585,1085496717980852429),(1586,1121528814004502732),(1587,136903762043084),(1588,1121523315976560841),(1590,12618090910408166268998),(1591,8560329705974532849870),(1592,136903761952921),(1594,76171514199764863985320051),(1595,9298280541962477576307),(1597,14020088509751536082989),(1598,1080977170870444062),(1599,1139547610493149365),(1600,1139544860908806325),(1601,1139547609687875765),(1602,1135044009322422387),(1603,11585690314051039756338),(1605,1612416766616059942),(1606,108208048433055081739894822),(1610,1139539913106366621),(1611,623994324019996184319509495980),(1613,623988277582909994478114914452),(1616,1085497268072366249),(1617,1139544860908814445),(1621,1017933924591100018),(1623,139104597278893),(1624,75264524660120517112094834),(1625,130306826453197),(1626,9335174018015335997554),(1627,1040455773166624950),(1629,986403230916870298),(1634,76473745654661923538010226),(1635,9187537021627811831922),(1637,129207314809039),(1641,1017931725836279922),(1642,8670938105125499658439),(1643,1058470170803519626),(1644,3911088088881178435656),(1645,9335174029561080512725),(1646,13893156939),(1648,1103511116020621519),(1649,13208918209852317950050),(1650,986399382491603098),(1651,76171514199764863649734771),(1652,6174736416),(1654,25995004526041467670028294),(1657,36272091640008665385730100),(1661,28110587807869520008265734),(1662,7707625170669437038695704552898632),(1663,126458200178759),(1666,129206509478033),(1667,9298244509318241714379),(1669,1058460275534569670),(1670,76171514199766512648708300),(1672,1139543212648243404),(1673,9335174018562608398450),(1674,8117414156033902870561),(1675,136354006221005),(1678,1135039612953682121),(1679,132505044304017),(1680,127007486197895),(1683,1121528813870252205),(1686,213311497658440),(1687,1121523315305160857),(1689,1121530463137489065),(1690,626472622134709627167352127603),(1691,9187514494833447780466),(1693,9187564045425672847533),(1695,9187460451637516640371),(1697,1135026966689980494),(1698,9335174015815440072885),(1699,563016479982411856),(1700,9335174031760506552529),(1701,76473745654662473696542925),(1703,1139531664151781490),(1704,1085495068377948360),(1705,12618036865563303231567),(1706,8080637785666051260531),(1707,205060126621702),(1709,66526628208720),(1712,116009685147786),(1716,14020088505352482938909),(1718,127008023109782),(1720,113261912768566),(1721,1058470170803470504),(1723,1824007878944710662),(1725,124259378307186),(1727,981904030141407378),(1730,120960977551507),(1731,1099010816000893019),(1732,1139544860908757149),(1735,4462669911486872350414054800588938),(1736,128107668996300),(1738,1121520564580032626),(1739,13355929156954645700650),(1741,11585118287072999202845),(1743,1040448076048335047),(1745,8670960626972531286130),(1749,1085494517682487497),(1750,117651435413527),(1751,1121523865061097589),(1754,121509928083658),(1756,941365585442832528),(1759,8338874179505261527154),(1763,6368825186185023938097789209231366),(1765,747734221765796387574675292166),(1766,1040455772025569414),(1775,986406526230118514),(1778,1612398074918617126),(1779,120410416431258),(1780,1040449725651321031),(1781,8523413693780991590534),(1783,3800263490556664102922),(1785,111829918476942290041921591),(1787,6774587279018832520536411041497158),(1788,11437499272096421175334),(1789,128107534688406),(1792,1139531115805270173),(1794,9187537018878160076914),(1795,9335038901779036323954),(1796,1121528813870399654),(1797,11585118260682304167978),(1798,1049465171377447046),(1799,15054128499941211496480),(1802,129207784546474),(1803,851282596570955932),(1804,8523382168583465590898),(1805,12617969311018801094687),(1806,10604380193),(1809,1085496717980688557),(1811,1058466323519627465),(1812,1058473471284396146),(1813,995415378779332754),(1814,1139539913509134509),(1815,299607785746815195682787483658),(1817,1139543212648366256),(1818,224308023312483),(1819,517290349550174368700421426915617247027244),(1820,1121515066619011186),(1823,1585329197416046624),(1824,1139547610761625714),(1825,8634112154473641828406),(1826,127008760971369),(1827,7674638261117061898385),(1830,130304208887976),(1837,13577348635934797389872),(1838,1085494518957547689),(1839,1085466478122467473),(1840,132503232192657),(1841,1139547609419292786),(1842,1121528814205984944),(1843,58827899101210),(1844,1139547610761617589),(1845,1139544862318485692),(1846,12765628834750780792858),(1847,132505379938449),(1848,990912328639144093),(1849,9335174016363585175666),(1851,1630362445917470779),(1853,66525822451737),(1855,1062978719843827884),(1856,517964540790104090),(1857,12765664862997775466522),(1858,11437373171306787553299),(1862,1139547609688113333),(1864,1612345298024603689),(1865,1099002568590942322),(1866,8597218685024632193230),(1867,1053962173465305226),(1868,968391028141899890),(1871,1139527816330846322),(1872,100066162507830),(1874,8486430102296889712670),(1876,1121528814205788361),(1877,716158662482206859),(1879,129207314800794),(1880,13208337187767973437495),(1884,13356577678601401155626),(1885,10470228001),(1886,8634112156672665083962),(1889,9298276032309361516649),(1891,66526292607008),(1892,11142315362309506523184),(1894,9298240006267967209642),(1895,1058466323519627468),(1896,1058472370632253579),(1898,13355924648408021327914),(1900,128103306305670),(1902,1135041810433212531),(1903,9150404784419448447030),(1904,13872496542763753201720),(1905,1139547610493157490),(1906,432),(1909,1139547609755197624),(1910,936862529195171882),(1914,1010265462141227396799683362826),(1915,9187564043226314096808),(1916,32989308665882),(1917,11585609240461654081586),(1918,34457559077345613054541847),(1919,1139531115805499549),(1921,12618117938602933084182),(1922,7896044219949998620695),(1923,1558357079889764378),(1926,1085495067438088337),(1928,986406529921523826),(1930,563012081130143773),(1931,11437373169657520111647),(1933,75264524642109967228846253),(1934,1819518574713471015),(1936,118207768879242),(1937,626472924366146531271154008233),(1938,1121523315372531878),(1939,5111707026057354508643886771110033),(1945,1067467472507240593),(1946,1139547609687883890),(1947,222659493994568),(1948,129207314800721),(1949,13208805619304965660710),(1950,9298240006267967193133),(1951,224308761436232),(1952,9335174000970690699378),(1953,1842038771873669164),(1954,123617277286611945135743031),(1958,8338910223695174844530),(1960,9335174026812368273522),(1961,517973337956999210),(1962,12987070839973459787793),(1963,1058466873409659027),(1965,74962256293718162583183475),(1966,990912328974811250),(1967,9335174026808475754610),(1968,76473745587107379573063794),(1969,1121530463808970936),(1970,1117012560395837527),(1971,1139539912234213546),(1972,1085496716705767594),(1973,1085496717511073962),(1974,114852565067381536404766771),(1976,9187564044872695849074),(1977,1751930493697449994),(1978,517972786523103285),(1982,14831779872),(1983,1612416773058781222),(1984,891425031574052344718489354278),(1985,8634112154473709068347),(1986,1396182408629731369),(1987,11437229051169768464411),(1988,299598718729367594470465421318),(1989,117581244339748101895807014),(1990,13208922725544895602792),(1992,8043618171435868438560),(1993,9335174032310597722319),(1995,13355951674954057474093),(1996,8195009592078595304595239553302568),(1997,1053929184693141537),(1998,27179343890),(1999,1360119526280503334),(2000,950361788171845811),(2001,517972784979566618),(2003,7748434218219788238904),(2004,9335110967620351402099),(2005,129206173704365),(2006,963886882651021427),(2007,1058470171944542394),(2009,1139544861982818365),(2017,1121523314298642585),(2018,75264524574546076341026968),(2019,76171182131349938307481675),(2021,65289705903524282327285908),(2022,68725584298016),(2023,138553095553056),(2024,15827698258649094021146),(2025,1085494517682217105),(2026,563014282167058464),(2028,13208332681419566997559),(2030,1121528813870096557),(2031,131951999713392),(2033,1121528812259319953),(2035,9335174030110097776754),(2037,1121515066619011189),(2038,1139547609419391129),(2040,1179679),(2044,8707921672962383143112),(2058,1121528813870317752),(2070,1085494517749383337),(2072,10469253151),(2078,1121530463137374361),(2079,1139514621117661341),(2080,139100905865373),(2081,65289853400915678606860438),(2082,75263491412736369298186390),(2083,75264524660127114047447193),(2084,111829881506892948957519927),(2089,1824007880823758854),(2090,9335110971468507898056),(2094,12765628834200420605963),(2098,13208386729564038815799),(2112,1687583),(2114,126457662455839),(2116,9335137998015013798060),(2125,1058470170803527819),(2129,1819516375354712104),(2135,109411771653780155100643355),(2145,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e09d8eaf0f45 0x10fc1c0827313a1 0x170472d86490886 0x1e8c3e8896083b7) (w 0xf4c1f9822d117a 0x1ec445386010c06 0x18340ed41ef8cbe 0xb3c45c801503de)) (q (w 0x22fc46388c30b36 0x1f345d587f10f72 0x17b40258043104a 0x337411b888283b7) (w 0x1fec1c088a72102 0x297c46088250f9a 0x12c463804303b6 0x14c429c881a8087))) (q (q (w 0x2bec336846b0652 0x4ec41289eb0d06 0x14e41948af483b7 0x4ec34186f90dba) (w 0x2c103889483ef 0x22e4143871100b2 0x76c0fb860d03de 0x229c2cd814b028e)) (q (w 0x20643dc8043118e 0x12c41289eb1756 0x22e40e28e0e828f 0x11ac05282d11286) (w 0x2eac3dc868315f6 0x2f720e2c00d01a6 0x83444a85ab0702 0x3cfc42781e11e86)))) (q (q (q (w 0x13ec27f88bb1e6e 0x1ae435b84e909e2 0x152c2a38351148a 0x229c37c86dd12c6) (w 0x2eac40c880f0d06 0x1c420edc8250f9a 0x2584143806f053a 0x180c0f7822d1172)) (q (w 0x340e281db0c1a 0xb5c45e81470d82 0x1a0c45f88a70b36 0x2eac3dc88c70086) (w 0x51e31f85ed0096 0x225404289d72101 0x22ec30d87851e86 0x76c61e84f709f6))) (q (q (w 0x3b842e087f11246 0x24dc2748bab101e 0x1a0c02588bf1186 0x51e0a388c70086) (w 0x52c1948cfb1035 0x1adc2a38a448297 0x1b0406989430b0e 0x21430a800b0296)) (q (w 0x203c3dc88bf03b6 0x2eac40c868318f6 0x3e0c23588a70526 0x1f3440784d91182) (w 0x297c57d88bf104a 0x2eac341814705da 0x12c45388c70086 0x161c1da861e8017))))) (q (q (q (q (w 0x275c04240438b12 0x2d14537802e828f 0x29241ca89268297 0x7162cc8bf1141e) (w 0xe5468886bf06fd 0x76e0e2802f168a 0xa342fd8fb31df1 0x11ac34c867d0cf2)) (q (w 0xe041cc84d106fe 0x110c59b843d087e 0x13c460485c70a72 0x2eac3dc82bf1176) (w 0x216042865f0f4e 0x7be3128c2914cd 0xdc24781070011 0x14e46d141079956))) (q (q (w 0x7de3de8e3f09d2 0x13c478187bd11dd 0x96e79c85c6841b 0x13a15fc4431f99) (w 0xb0629f87b509d2 0x29ba0a5ce990295 0x29a2017c02f1d32 0x4ec3dd42e79236)) (q (w 0x7ec3cd42f58362 0xbe66d6889485ef 0x2be4069808503b6 0x231c45e87a32102) (w 0x2324025800b114e 0x197c3d8817c810b 0x13ec77e417d9172 0x1ed45c5876b0d12)))) (q (q (q (w 0x14fc57c8b7f05ae 0x17b43d188bd114e 0x2c46380850c7e 0x13c3a38d2c810b) (w 0x22ec27484fb0b2a 0xb3c0a48c01002a 0x22f445f88c70016 0x1ee446185ed0f46)) (q (w 0x12c0428bab0fe2 0x13ec27b8cd8802b 0x14fc3da8ae31c7e 0x1e8c4638b8b002a) (w 0x1ee445e88c30bda 0x21432f87b11756 0x2bcc0528812802b 0x22e4523817d00de))) (q (q (w 0x1ee445e8af9001a 0x13e32f87b11756 0x2c0e282b505f1 0x5402788bd15f2) (w 0x12c45388c70f46 0x13dc77e876a810b 0x3f3c29f8b7f09f6 0x22f45c58af91192)) (q (w 0x11ac82e8f7282fb 0x51c4cb89af112a 0x22ec27484fb09ee 0x21446181491802) (w 0x2e2c027817d0da2 0x1e8c45f88c70016 0x22f457c88c10b32 0x5432f87b1114e)))))) (q (q (q (q (q (w 0x47c51f40158096 0x22027cbab0e06 0x1eb467087070176 0x21675783f3006e) (w 0xa423581d71129 0x3d747ab89251176 0x214507894708d2 0x2864665813b0702)) (q (w 0x69c01b83f31d5e 0x12c0059081010b 0x41c05b40bb802a 0x22546558028820f) (w 0x22ec278805b01ce 0x1e445c8037020e 0x16640058015118e 0x305a005c0bb0096))) (q (q (w 0x192200ac373081a 0x200a05dc611081a 0x8c45d8107835a 0x51e1348008823f) (w 0x18945388b531cdd 0x22ec278811e82fb 0x24ac103411f8046 0x75e1558d5a835b)) (q (w 0x75c29e806d0ae1 0x39c3df8381071e 0x47c45c81ad112a 0x1e8c32f87a70f62) (w 0x13c402588bf117a 0x2c01188bb118e 0x13c408388be823f 0x8c45c88bb118e)))) (q (q (q (w 0x353c0be81e8820f 0x41a0bec55902de 0x2d82083c00b0096 0x232450c845f0ab2) (w 0x1a04341843f128a 0x229c09485a50d6e 0x69c70e88bf136a 0x8c45d88c709e2)) (q (w 0x12c00581ad112a 0x2ec46041d78702 0x15643aa8925015e 0x170449b88c9094e) (w 0x75c68f88c302b2 0xe041c38e1b08d6 0x1fc440787a70eba 0x197c41287bf0f72))) (q (q (w 0x387445f89b51756 0x22ec46384f1034e 0x6b444a811f0046 0x2e025800b020e) (w 0x39ba025c4e906cd 0x18944b78d490d3e 0x2b5c4f890148177 0x17541968f1b143e)) (q (w 0x2d545908ada820f 0x23142cb810b1562 0x56641787a8823f 0x6b634b83190d8d) (w 0x3ea0ebc69f06fd 0x319c08e40fb87aa 0xb0446b41db806a 0x141463a420781f6))))) (q (q (q (q (w 0xfb463342698cc6 0x9a4298853319ce 0x3f9c69981e88557 0x14ca15acb870d26) (w 0x14144e742cf971a 0x2a5217cc37906f6 0x2c3450e908904ba 0x120c2808b168627)) (q (w 0xcae2828c768643 0x123c3498cb508f5 0x1b240c98e16865b 0x304c24184c70c5a) (w 0xdfc5d3869f17f6 0x64e5768bdb134a 0x1b94282886518cd 0x19b4338868108d6))) (q (q (w 0x64a199c58d0b3a 0x220c9caed18ce 0x2c2c26089b10eca 0xcee24186e509c6) (w 0x2a041b2c5db06fd 0x26cc298433b8676 0x1bc02c43699b7e 0x13942418de880b3)) (q (w 0x7a2037c91b09c6 0x128c21f41fd83fa 0xe121c3c4e9070b 0x1ca417a438591be) (w 0xe4e34a8b4885eb 0x238a1c2c4f10709 0x11ac566439983d6 0xe7e2358a56873b)))) (q (q (q (w 0xfcc12d84f105e9 0x175c72e885e85eb 0xea668b8ab0874f 0x8ac57084b310e5) (w 0x31e06385908773 0x198c7678ce71249 0xefe1f98dab136e 0xb0c52b884101a9)) (q (w 0x7cc0f6846b08f2 0x27ac09486710cda 0xa64412886f0eba 0x250409b43c581ce) (w 0x373400e8019208a 0x2cc7e540198b7a 0x99c52b8aa9105a 0x31340af83971c4e))) (q (q (w 0x7605a83f30376 0xe9a1e4c46b1f4d 0x30341bf43a78b2e 0x18821f7c59704be) (w 0x7d409443f588d6 0xfee38787748253 0x100e13e827b1321 0x10265bf82c11175)) (q (w 0x19c433684a708f9 0x104e2278cfc8817 0x1f340fc801113a1 0x540bb41f9904a) (w 0x81c4284015889e 0x7d46f242079196 0x51627d81448843 0x22ea214cb9f0b59))))))) (q (q (q (q (q (q (w 0x236a022c023008a 0x1b02217c293069a 0x80e55b8e670406 0xe4221bc5930465) (w 0x39c07180dd0f12 0xa6c14889fc88cb 0x1d74175807308d3 0x15f45fe4471904a)) (q (w 0x11ee23586811c36 0xe40fa80730545 0x2eac3f880148547 0x246c00f82e6802b) (w 0x6c200fc37f072a 0x6c64a587630546 0x3403d87090e3d 0x3a45cd904880f7))) (q (q (w 0x2b8421389588547 0x167c06982a31176 0x39459f42e78532 0x10ac03d8793007a) (w 0xa5c146823700fa 0x33a4604804c81cb 0x27fa026c65f12f6 0x1a046514295852a)) (q (w 0x146428d84250bee 0xe5642e8a3d0a72 0xb5a041c0831d91 0x11d456142d78d06) (w 0x41248298c0a884f 0x13c43da447d9056 0x3dd428e833488ff 0xa4e772871b0526)))) (q (q (q (w 0x269c19ac44302b1 0x120e674817709d2 0x112c71f83891bed 0x1c0a225c4ef09d6) (w 0x8b406a448589e2 0x5b41fc8d5481ab 0x31f41774487800e 0x127624889e68927)) (q (w 0x124624889b109c5 0x9a14ac2951ced 0x3e8c1a5834f0282 0x26ba013c29911b6) (w 0x51460084f7002a 0x1294038877a802b 0x354c22280e101d2 0x3b1c0b8820d025e))) (q (q (w 0x25ec57987a709e2 0x3341e5412f8cbe 0x1c4742817901d2 0x17b40fa83891fb2) (w 0x20943e68ee50ec6 0x2b2c29c885a82e3 0x166461c8e1901ee 0x293a106c0b7091e)) (q (w 0x18341e98a271e22 0x16342cc8e770e9a 0x28f411b80b7091e 0x1f1c337434b90ba) (w 0x40c79b842d0712 0x2bcc76384f11812 0x272081c65f12f6 0x35a21a7cd2114a2))))) (q (q (q (q (w 0x1286307842d8a9a 0x128e4dc8fa11869 0x161c1b38f3910f1 0x27b225ec65f12f6) (w 0x3b248328f5304f2 0x168c35c44c1846e 0x131614c86831bf2 0x33ca263ca231d01)) (q (w 0x8c45d44c986aa 0x136e5cf89fe899b 0x6e04b801b1c19 0x249226ec47510c1) (w 0x3be2270cfaf1272 0xcba0c2c189030a 0xc0c438822f06a2 0x21ac3b1871b13d6))) (q (q (w 0x62614c8ee5104a 0x13b62ed81d70d91 0x13841f982671899 0x2adc0c188da8a03) (w 0xd4447481c28307 0x71e62081c68387 0x165a281c1c31c6d 0xff2282c58d2092)) (q (w 0x57666b8dcd02ba 0x76627484f303b1 0x13a1ccc3810731 0x21fa1cdc39b099a) (w 0xe044e843fd8016 0x1924221843f03ea 0x141e2e086030c1a 0x7d450d807b05d5)))) (q (q (q (w 0x8b4480815302a2 0x1fc43b187cd0a0e 0xa645d58ee5104a 0x229c45f88c3117a) (w 0xb44215859b0016 0xf4717407b918e 0xc0c12c8b571e06 0x1e5c3d3872d099a)) (q (w 0x13c0ba839b0fe2 0x22e45d5865f0b82 0x17b445f88c30782 0x2b3c463807b0da2) (w 0x1f347c5404f8b36 0x562e08825002a 0x9da03dc6d10bda 0xcc3a9822f04f6))) (q (q (w 0x13340fa85c11dca 0x231c46181f500f6 0x229c02785ed117e 0x1ee2c684288067) (w 0x283c2e381091175 0xe042df896f0886 0x25ec3e689ff0b52 0x2d14688865f104a)) (q (w 0x22fc0fa83130b1a 0x13a40848e6e84b3 0x25bc2218b0712e2 0x16a41c08cff0b7e) (w 0x7d441287cd13fe 0x13c4638259117e 0x42601983130b1a 0x283c6ad86991b0d)))))) (q (q (q (q (q (w 0x9942df896f0886 0x96645f84f9117a 0x96445c824f1fb1 0x13c45f88c703ea) (w 0x133401983130b1a 0xafc45e40338212 0x16ac1c08a19087e 0x2c242e0892f03ea)) (q (w 0xcc45f88c31192 0x7dc7a284c4809f 0x1d8c4f58f3f0c92 0x277c45d87b9101e) (w 0x3b944128145147e 0x2c2445e812f1756 0x232445c85c11f9a 0x229c45f88c30782))) (q (q (w 0x2322027c04f0066 0x22fc022c8c3008a 0x13e463804f0066 0x3f3c25e815b0f95) (w 0x34c017884f09fe 0x203c26282e9168a 0x27ac77287631756 0x7d445388c9104a)) (q (w 0xb5c7d788bc8213 0x52a097c5ed0b36 0xb6c0848b7901ee 0x13c412d8fce8213) (w 0x1ee409781091176 0x13c31f83fd1756 0x42601988c9117e 0xb9417480a317fd)))) (q (q (q (w 0x1c40fa8ee50ec6 0x1dc14b8710825f 0x3d0c1178351065e 0x1c6c1438071025e) (w 0x22e45d58ee50f72 0x229c45f88c90212 0x11440e541098066 0x291439f86b10e6e)) (q (w 0xd441a986d50dae 0x34c0748bc30662 0xba42e486890d16 0x13c40dd8935103e) (w 0x2eac40c87b903ea 0x133477287631302 0x117c0ad80ea825f 0x3cea0a5cccb1d5e))) (q (q (w 0x351c2b484430d66 0x7d4266814b117a 0x52e45f88250f9a 0x152c36b8a450d6d) (w 0x72c0408d5b178e 0xd441a9873f0e6e 0x203c3dc84cd09e2 0x8bc197424f9756)) (q (w 0x1c407482df13f6 0x93c0a588b91006 0x3a1409783070606 0x3b943b1871b1302) (w 0x229c45f88c903ea 0x13c01983fd0016 0x231c08484cd09e2 0x13e2d382e48067))))) (q (q (q (q (w 0x2eac4078ee11bf2 0x16a42c68ee50ec6 0x20943e685c103ea 0x4be0cd879a8213) (w 0x1b343648c451d29 0x3d7c71c8e728297 0x76c19683d48337 0x2cdc20e803483b7)) (q (w 0x31c42ae8034849f 0x4bc43f40358336 0x66e16d8370825f 0x34fc6338cdb06fd) (w 0x1c14402869084b3 0x147c25682c301d2 0xb941758e8502a6 0x7d426384751be6))) (q (q (w 0x229c45f88bd0532 0x3b943b1885d0da2 0x20944f5865f0f62 0x22ec7688cd707a6) (w 0x166c7d78aef04b2 0x2712168c0330d5e 0x16a41c085bf070e 0x1f3445f81f513fe)) (q (w 0xb4419e858d104a 0x22ea16bc03305b6 0x13a41e882ff0296 0x1c0c71f82e505d6) (w 0x22e41e0829903ea 0x1ee445388bf1186 0x1e5c77287631756 0x52e41289eb0cbe)))) (q (q (q (w 0x229c45f81711171 0x52c0ed88bb065b 0x5fa0a5c03305ae 0x34129823d0146) (w 0x37e417282e90076 0x213a0bfc1f5129a 0x13a463882ff021e 0x43e26689c51dc6)) (q (w 0x43a16bc1f504c9 0xcf4127858d0366 0x52c01982db05a2 0x34c1858cd68367) (w 0x2d5c17583d312fe 0x230c45c829903ea 0x3b943b188a7117e 0xb462cd865f0f2e))) (q (q (w 0x6cc0a584cd0376 0xcc619684cc8617 0x52e0a581b30616 0x16ac21285bf1b5d) (w 0x1394271838108d6 0x3b943b182eb01a6 0x22f20d9c8250f9a 0x7ee57c86c103f6)) (q (w 0xc2e0d98509109d 0x22ec0fd82e101ae 0x3b944a58299025e 0xbfc43f88bf0066) (w 0x4bc0fa8df8825f 0x229c7728763117e 0x94004412f92fe 0x3aac152884f026e)))))))) (q (q (q (q (q (q (q (w 0xbfc0698119039e 0x37e41758869106e 0x7d455d84e91eaa 0x230c4648fcf117a) (w 0x52c7d78299117e 0x20643dc88a70b36 0x3b9438d87631756 0x22ea08cc65f0f62)) (q (w 0x13a422582ff0366 0x7d43818fcd1bf2 0x230c46488b90782 0x2eac3dc8299117e) (w 0x197c3cb8ee50ec6 0x17b4453812f0232 0x21fa08cc14b0066 0x133445e882b029e))) (q (q (w 0xf4c66b412f9192 0x3b4445e84751586 0xb4419ec59b1f5e 0x8c0dd814b1192) (w 0x21fa08cc119099a 0x22ea094c8bf0252 0x2a8445d41f783ee 0x163426d88be85a3)) (q (w 0xe1e41287cd1f5e 0x230c19681f71171 0xe1c5d587b90232 0xe0432085aa83ef) (w 0x114c227843f19fa 0x7d47e6853f0886 0x230c4648fcf117a 0x1f345d58819117e)))) (q (q (q (w 0x3f3445e439b904a 0x107646483c107ab 0x52c35781f70736 0x10820fbc1190066) (w 0x1ec7d7439b8b1a 0x26b419380a080f7 0x3c5c21c82eb069a 0x14fc0d580e70b9a)) (q (w 0x206442e84cd10fe 0x1c6c3b187531756 0x430c08a81f51dca 0x5c445c807b117a) (w 0x22fc45388c903ea 0x133408c814b0d5e 0xcc41287cd03ee 0x4641c3832c80f7))) (q (q (w 0x220b8c1f7099a 0x31c43628a8b055a 0xb6c06982f1054a 0x5c5e142a5899a) (w 0xab61468b430cfa 0x5e41618e911359 0xfc17280db01d2 0x1a0430d82ad05d6)) (q (w 0x206442e85690dc2 0x20943e6871b1756 0x1d8c0fa8e850a7e 0x3c1c09840db9dca) (w 0xa9448e86950276 0x133416d80d305e2 0x46c21d858282f3 0x28457189ad07a6))))) (q (q (q (q (w 0xbac17483270652 0x1d8c3a98bab0f72 0x1f3432f87b11dca 0xd4429f81f5104a) (w 0x34140bc411b869a 0x193a0bcc0231da2 0x241422a8dcb0b8a 0x46c0748179106e)) (q (w 0x3a1443480db069a 0x232445e81f5071a 0x1abc2f688bf1186 0x2eac3f884cd0376) (w 0x1ec477287630ea6 0x4640a588a70cbe 0x5c403d803303ee 0x7dc2668119065a))) (q (q (w 0x6cc19e88ba80f7 0x3f3c6fc84e905fe 0xc4c7d781f51192 0x1ec45388bf0532) (w 0x166c0198ee50ec6 0x10ac577897881b7 0x46e11a878e8233 0x32c47d7839b1551)) (q (w 0xcc03d88250f9a 0x2d144bc88c88297 0x5c6019807b0856 0x25f4507801f1f89) (w 0xb5a0bcc44718ce 0x1b1409285bf0b1a 0x13a427580430d02 0x52c45e8fcf0a7e)))) (q (q (q (w 0x1ee431f85ed117e 0x10ac4bc8bab1032 0x2d140bc88bb02e2 0xb6c019807b01b6) (w 0x36e1d0895a8087 0x31c41c98c650d99 0x4be09788a68297 0x5c645b84271159)) (q (w 0x2324011833d0999 0x1ec021859b0232 0x11ac04341798066 0x2f0c754876b06fe) (w 0x7a4069828d0c52 0xc6c18c82e905ca 0x1d8c0fa814b05fe 0x2e720fbc8bf1dca))) (q (q (w 0x7dc4278749040a 0x22f429f865f0f4e 0x25e426681bb1192 0x2d141b8879f0856) (w 0x1ec16d804302f2 0xc841bf40438066 0x1c920bccc6718ee 0x38407481550002)) (q (w 0x1c6c4378ef9007e 0x1c440d041559dca 0x6860648e8501d2 0x13a46338c0d1f9d) (w 0xbfc0d088bb0366 0x7d403882eb1bf2 0x22fc45c88c90532 0x1d8c5d587b9114e)))))) (q (q (q (q (q (w 0xc4c01980431dca 0xf920d0c07b0b36 0x72c1b98375101a 0x43ec873b0ba6) (w 0x3a1410a80e90e22 0x69c5ce8df905d6 0x7d4038806b1d62 0x4a44648cff0532)) (q (w 0x1d8c45388bf1172 0x1e9c3cb8ee50e36 0x8c41287cd0cbe 0x166c18981a1099a) (w 0x1abc03d863f0086 0x2aca000c5ed0066 0x240c2738c67036e 0x123c2c689ff0702))) (q (q (w 0xdc441287cd016e 0xac41b407b85b6 0xe3422688690253 0x232403d88bd1f9a) (w 0xcb445c88bb03b6 0xdc402188a7117e 0xcc416d80330002 0x3fa000c0430002)) (q (w 0xce46388bd09e2 0x231c46184851171 0x7600e8f568087 0xac2b2822512e1) (w 0x1c0c12d803280f7 0x230c46384f10086 0x25c41d287e48343 0x269427089690012)))) (q (q (q (w 0x1c0441289eb0ee2 0x2dbc02683c0836f 0x76e43488bd10aa 0x138442783c11cf5) (w 0x7ac38089a5036e 0xa644378df901a6 0x20944f58ee50ec6 0x76c43484731192)) (q (w 0x45d587b900f6 0xfb406a8606836f 0x3dc037862b1546 0x23240ed81b716f2) (w 0x22ec03d886908e6 0x231c5d587b90342 0x67443f859f05b6 0x134a037c8a70002))) (q (q (w 0x1564298846b16e6 0x46c15140d582b6 0x8c45e8af701c2 0x3ce40e4411b899a) (w 0x13c443481851ab6 0x1a0c0c44185899a 0x3540dbc8c90343 0x17b4278811b030a)) (q (w 0x197c3d38299099a 0x231c0dd882513d6 0x67443f859f114e 0x32a037c06f0002) (w 0x2f044d28349082a 0x1a046148a251cd6 0x1634338866d08d6 0x20944f588a70626))))) (q (q (q (q (w 0x11ac274871c830b 0x1a0c50481890ee6 0x17b416d81851192 0x203c14c80010b3e) (w 0x20944f588a71756 0x29c45d781e8830b 0x110c29c81b70062 0x22ec47c84f11812)) (q (w 0x17b45d587b9030a 0x231c453806f0b3e 0x616000819d10fe 0x18720c4c15b19c9) (w 0x3e147cc41b781d2 0x8bc0db870f118e 0x39ac1a4832f007e 0x19c433684790d02))) (q (q (w 0x20943b1871b13d6 0x13342cf85ed1dca 0x229c189858d0532 0x1be000806f030a) (w 0x17b446484f10341 0x229c03788c7099a 0x1be0c280010b3e 0x41412189211415)) (q (w 0xe7456441858b2e 0x34b43d386810ef2 0x197c0a28ce9103e 0x167c2158faf117a) (w 0x230c02184f10b2e 0x61445d85970626 0x4037819d10fe 0x3e7c7a141a185b6)))) (q (q (q (w 0x1d543c281eb0c8e 0x203c3a981cd044e 0x76c674853b0a7a 0x3b1c5d58ee5028a) (w 0x1b447d78aef117a 0x13c42cb83131186 0x67443f81851176 0xb6c5bc800100de)) (q (w 0x13541c08dcc83ef 0x10a079c0d301e6 0x165c18981a103ee 0x67443f81851176) (w 0x229c03782db0002 0x177c02141a1918e 0x61445d84f11f9e 0x674037887f05b6))) (q (q (w 0x7de46381a10002 0x13c47e783a707dd 0x12ba113c1851176 0x125462c81e50566) (w 0x97c1f787810bae 0x89c43f422f8b2e 0x403781f7033a 0x410a0d0c1a105b6)) (q (w 0xa344068869039a 0x68446341f7967e 0x207c3b1804e8343 0x16fc714404f9dca) (w 0x165c027893503d6 0x38a410d8c58809f 0x4da10dc5970452 0x1e9c17f8b7901e6))))))) (q (q (q (q (q (q (w 0x231c278865f009e 0x13340dd819d10fe 0xea42cb83130436 0xb6c00081a10046) (w 0x30c24c422780de 0xe340fb88690f02 0x4cc10d822f117a 0xbfc5bc80f3026e)) (q (w 0x13c438d87a7009e 0x231c4648ee50cbe 0x13340dd8597114e 0xea40ce887f044e) (w 0xb6c00081a10046 0x1c0c45c404f80de 0x3fb2037c4e91d9e 0x2e416940f398e2))) (q (q (w 0x2bbc12640b99d1a 0x4de3168ba68267 0x67663884ed0d99 0x64a0d0c3f3069d) (w 0x5045b241938666 0xf4447280710f66 0x242427784eb03fe 0xf041e987031c7e)) (q (w 0x1b447d78cd71172 0x2eac3f887b90a2a 0x64c45d865f0f2e 0xa64461882513d6) (w 0x7de000804f114e 0x2e434e8ecf0781 0x4dc0f480f3109e 0x1bc3628aab0bb6)))) (q (q (q (w 0x7dc2c6866d0d02 0x64c45d8fa9090e 0x2eac41287b913d6 0xb6c45388c30532) (w 0x2d62037c04f0002 0x15541f686ef12d2 0x31bc59040b98c56 0x1bc0cd41378bba)) (q (w 0x281474681e880df 0x38fc27485391642 0x54c17341938e06 0x22ec26384dd02a2) (w 0x27ac0c988b90266 0x2eac412885d0f72 0x229c46188bd0532 0x13c00085ed05b6))) (q (q (w 0x16d410c808c8267 0x25b2046c5dd0b6e 0x180c20b85db03ae 0x18b45028d7318b2) (w 0x4ca0c9c1e703c6 0xac42a413380de 0x1b942748ce90aca 0x19b445d846b0d02)) (q (w 0x1ee44f585050ce2 0x22f414c8bab104a 0x16340278001114e 0x1be0cd806f0266) (w 0x110c4f8804b2029 0xc4719896f0176 0x4027806f0baa 0x18341a088c28097))))) (q (q (q (q (w 0x176c5d58ba70fe2 0x2347d78c590b7e 0x1922037c0230ba2 0x229c461811b0b02) (w 0x1fc4000859f0bda 0x27ac32f87a71756 0x23462c85bf104a 0xb6c73f860d0c56)) (q (w 0x1bc0c9804f0002 0x12c000804f05b6 0x3aec21a8d8880df 0x3aea046c6a101e6) (w 0x2aac2748c7101aa 0x229c14c866d0d02 0x1e9c2c684cd0376 0xdc441289eb0cbe))) (q (q (w 0x3ea402782db00de 0x10d206ac04b0046 0x3ce65786c518e2 0x19b408dc299114d) (w 0x2e9c2ed80f30d02 0x23406a81e90c5a 0x27ac2c680231f52 0x4025806f104a)) (q (w 0x141445e408d809e 0x133406ac001114e 0x19b408b8afa81e7 0x3ca08bc82513d6) (w 0x1bc41289eb011a 0x2e408b406f8096 0x41c4f8858d033a 0x38743a486811f26)))) (q (q (q (w 0x38cc4b780bb1a92 0x1bc2ea80310c4a 0x13c0258023099a 0x18f473f404b8002) (w 0x22046c04b00df 0x319c1558491142e 0x16d405f802104d2 0x2342ea8e09077e)) (q (w 0x86000804b009e 0x30341f6862f059d 0xc8a010c04b0042 0xa6448086710276) (w 0x17fc046c82513d6 0x181a05cc58d045a 0x2ee01b83f3048e 0x2c42079cc670675))) (q (q (w 0x1c42658b650a96 0x232446188b91212 0x19b433884a708f2 0x181c1e988a70532) (w 0xdc405d8487048e 0x197c412879713d6 0x3cc45d863d0b1a 0x4027804b0042)) (q (w 0x31d429640bb85b6 0x2044065410799ce 0x12fc29880890276 0x1b3c3518b2f0966) (w 0xa0c331837f03d2 0x2d747328c8508ce 0x2ec1df85d505b6 0x226000804f0096)))))) (q (q (q (q (q (w 0x8040c780051aa9 0xf344ed82850ace 0x242c0ca84bb1e4a 0x17ec0838a971aa2) (w 0x2ec2ea80f30112 0x4025804f05b6 0x2e445340898042 0x2241f680210c0e)) (q (w 0x27ac08d86708173 0x2e4659846b104a 0x8604480210b1a 0x312044c5b3087d) (w 0x7ea05cc87f0a7e 0x229c000887f04ae 0x208407680088177 0x31641b884f1662))) (q (q (w 0x3d540ec88690886 0x22f47e7880d1f9a 0x1ee438d88c91186 0x229c14c8bab1dca) (w 0x3ce02580010176 0x192083c04b025d 0xf4c0dc844101a6 0x11d474081710276)) (q (w 0x6ec45b88ad0a7e 0x11f445e4065899a 0x1d8c4f581b71192 0xa642668ee5104a) (w 0x3cc0838065022f 0x12c000859f0bda 0x194025841c80cb 0x41e08b88a681e7)))) (q (q (q (w 0x42cf85ed01e6 0x271a08bc0210096 0x46e63890151a5e 0xb4a097c04b1191) (w 0x20bc80a81e90632 0x3f343da844309d2 0xb6c09785d5117a 0x45c010804f0002)) (q (w 0x117c3ef8b04825f 0x26dc08d87491e1a 0x1f3c06a41338baa 0x8c2668133017e) (w 0xb6c0108117025e 0x86025804f0002 0x110c2708a4d0b15 0x8ac4c4883b09d2))) (q (q (w 0x264c1cf40bf87e6 0x27ac43f86710786 0x3ebc2c68825078a 0xa6405f88bb0532) (w 0x1960008065114e 0x22f406a853f0a1d 0x15405fc8bb1192 0xefc69382fb0886)) (q (w 0x402782db00ca 0x24b2032c0210096 0x3563c887850762 0x1860308c4f0011) (w 0x22ec33884ef018d 0x56c298806108d6 0x301c06a805910fe 0x1e5c4f585390a96))))) (q (q (q (q (w 0x5dc43484e90952 0x3c54381865f104a 0x232446188b90782 0xa6428a859f0bda) (w 0x1940258001114e 0x142405f405981e6 0x2a043558f63063a 0x97423385751ed6)) (q (w 0x110c64280550502 0x1642ea8d271a76 0x402782db00ca 0x840f181e70096) (w 0x26d43e7850080ab 0x5a448840599c3a 0x1641e18009016a 0x1544538299006e))) (q (q (w 0x8540ba40598002 0x2afa028c0510422 0x133c0f68c1b187a 0x55443782e5069a) (w 0x2c4427784f300a2 0x3b943b188190fe2 0x1ee45e3865f0f2e 0x12e47d640519756)) (q (w 0x14429c85311936 0x1abc2f6818102b6 0x6ec010825103ce 0xa6445c85150046) (w 0x12c464897f034e 0x1542668059114e 0x146000859f009e 0x50438886190ff9)))) (q (q (q (w 0x32c01f86e10392 0x1444088a9910d2 0x20643b1871b036e 0xf0414c8bab1dca) (w 0xb6c45388c91186 0x16402a84cd0096 0xa046dc8faa807f 0xfc6938d3b190a)) (q (w 0x12c000804f00b2 0x17b408340218042 0x15402580010b3e 0x2ec4bf40218042) (w 0x11540ec80c4807f 0x3f347e788690886 0x232446188bd071a 0x3d4445385970ade))) (q (q (w 0x8416d8001009e 0x35840dc404b807e 0xda460381cd0fce 0x14e4427815b0702) (w 0x2f1c43484ef157e 0x32471f8fcd0d3a 0xf0420e8f150e06 0x17b446488c31172)) (q (w 0x1e5c5d587b90b2e 0x12c0c288bb0cbe 0x13c0108f51007e 0xdfa01fc2db0002) (w 0x12e00388450f6e 0x12640f3837d00dd 0x12c2a88f4d0566 0x165c7a8856f18d2))))))))) (q (q (q (q (q (q (q (q (w 0xfe40b682ce80a3 0x217c0f1806e80ab 0x335c1f6837f0bb6 0x165c7a8825f00aa) (w 0xdf40f38c9680ab 0x15447a684990566 0x1c0ae40598b2e 0x1662cb8059000a)) (q (w 0x14402c805506e1 0x13c7a8803f0046 0xfe01082db0002 0x2ac41bf83bd02b1) (w 0x49448b810b0d2a 0x165c01f85d5118a 0xb6c000804f0042 0x861bd85e28003))) (q (q (w 0x39da01fc5090939 0x297c7c68ec90c86 0xb6c45f88c31182 0x1f347728753114e) (w 0x442e8a3d104a 0x17bc04688bc809f 0x24243af83d30be2 0x1fc41dd83b10e5a)) (q (w 0x230c32f87971756 0x15606984dc80a3 0x1665dc89a51749 0x21a42ac80130dd9) (w 0x4f477d88c90692 0xa3c11b8fa311b6 0x230c460887f0532 0x4772871b114e)))) (q (q (q (w 0x61c15080328027 0x2c1c2b280ff081a 0x3d6c112804d1176 0x2eac3dc859f0856) (w 0x18646188c7028a 0x9c45d807b10d1 0x3e1403088b90086 0x1ee4027859d118e)) (q (w 0x66c77287631756 0x446088db1f46 0x2e92030c8a70532 0x2472032c9a5131a) (w 0x8ac42788bb00aa 0x1e9427481d9106e 0x19445e839519d2 0x2eac3dc859d18d2))) (q (q (w 0x1be09d88c11186 0x61c3d986111b2d 0x38fc02884a9072a 0x1bc45c83c10f7a) (w 0x2eac3dc804f00c2 0x1b440cd885d147a 0xd247d182371186 0xa6400088c111b6)) (q (w 0x126c4684051914e 0x1c4c77a406197f6 0x3e2037cf85179a 0x236461883708aa) (w 0x10f4221818907a9 0x9f412440b598d2 0x22e40b080c90f7a 0x23401588bb016a))))) (q (q (q (q (w 0x13c2ce806f118e 0x2eac40c87f10f72 0x1c6c643819b0ec6 0x236c1a8842f1dca) (w 0x17dc02083d30532 0x230c02888c90c1e 0x3e8c42e8a3d046e 0x10600088a71182)) (q (w 0x146c235852f1179 0x4ec5e68a090a72 0x30c24d405187a6 0x1564468819f0972) (w 0x1a141d789ae80df 0x31b46ad80af0e0a 0x54c1ca81511be6 0x239c427806f117a))) (q (q (w 0x1e9c5d587b909e2 0xa6441289eb0cbe 0x7741ab40b58276 0x414c16287750fae) (w 0x184059819e8177 0x2ec45e855911a2 0xd2409d86d1118e 0xd2443480b510d2)) (q (w 0x3e8c46d8183036e 0x230c4608299046e 0x1fc4027859f114e 0x477287631756) (w 0x10426680230376 0x2e7439e81ca809f 0x84c1c181e100c3 0xd0429583d7178e)))) (q (q (q (w 0x183c26688b90782 0x2ce046807d1186 0x379c0dc80551179 0x2eac3f887b90166) (w 0x13340dd865f0f4e 0x14446383d3034e 0x183c09d83510bee 0x3e8c46d8183085e)) (q (w 0x4c4648299046e 0x206445388c31182 0x28f441289eb1756 0x13c020800110ba) (w 0x128c16486388027 0x4c00082db1372 0x33a4255868c8083 0x176c087404f97fa))) (q (q (w 0x410479a8bc10aba 0x2f9a028c693207a 0x2de427488bb0702 0x424600814913a2) (w 0xb6c45f88c703ea 0x4c41287cd0da2 0x230c005887f114e 0xb7c25384d280ab)) (q (w 0xe44058ab70d1e 0x9ec1c789fb1e86 0x274474283070606 0x4244918ec909e2) (w 0x1b4445f88c703ea 0x1d8c3a98bab101e 0x1f3432f87a71dca 0x229c2668013104a)))))) (q (q (q (q (q (w 0x230c00080551182 0x30e401b89f680ab 0xb6c03d81db041a 0x25ec1fe80550026) (w 0x1ee46380010cbe 0x134432084a50ea9 0x10fc1e983810bee 0x3024221844f087a)) (q (w 0x22ec2788ec70086 0x231c11b814500f6 0x1b4445380131182 0x203c32f897b0f4e) (w 0x442e8a3d1756 0x106448940439186 0x1ebc5e08b610dd2 0x2ce20c8c5280f7))) (q (q (w 0x356c32685391475 0x1ec48288370102 0xfac4a7407b899a 0x251c3d780ed06fe) (w 0xb8457f40b58262 0x2d4482898503d6 0x1aec35b884f0b7e 0x1ec34086990ee6)) (q (w 0x1e9c5d5880f0fe2 0x13c446082370cbe 0x164c7cb407b899a 0x1cd439c87470e82) (w 0x17dc1eb87b2816b 0x9fa05dc237146e 0x184404889af01c2 0x207c2e584ad0176)))) (q (q (q (w 0x24642e8a3d126a 0xc2418180b50395 0x2c4403580910142 0x1d4c0c0807b1172) (w 0x8dc42e8a3d1dca 0x1b442cf88c110fe 0x22f2035c4cd09e2 0x1e9c25884d301ca)) (q (w 0x1ada03dc65f0f62 0x1a044c28e770c86 0x19fc33e82dd0b1a 0x28f45d5880f1f4e) (w 0x246146823710ba 0x22e44c280710805 0x134c03d80e905c6 0x21a40c1809108d6))) (q (q (w 0x1334278806b01d6 0x230411b865f0f4e 0x15400588a7118e 0x230c00080430026) (w 0x13a40d187a48087 0x8aa02ac565106e 0x16bc6a4406b8a12 0x18341e9843d0882)) (q (w 0x230411b8e770bf2 0x28f42cc858d0d26 0x10400988a710ba 0x22f2048c0010086) (w 0x2c441ed84e90182 0x14e404888c31172 0x28f473b860d1666 0x230411b885d0e9a))))) (q (q (q (q (w 0x10c020858d0b32 0x10645380130002 0x5ac2fb83d30875 0x231c2e0860f15b2) (w 0x1d4c3f888bf1192 0x28f441287cd1dca 0x230411b88c310ba 0x229c00080411756)) (q (w 0x232428188c68087 0x230c46080430b3e 0x21743f88819147a 0x10445380131756) (w 0x12245a840438002 0x1e4c34a85530a16 0x3cdc403804e8123 0x9f413d81e10e86))) (q (q (w 0x1c6c1f081111c16 0x2eac7728b230fe2 0x10c3578013117e 0x230c02088c90c1e) (w 0x446088a7046e 0x22f41d68188816b 0x201c027853f1e6e 0x1f1c3bf886907a6)) (q (w 0x164c2508e0b0bee 0x206438d8a3d10fe 0x3b9442e828f1646 0x167c11b860f1756) (w 0x1abc4538013016a 0x446088c30086 0x182027c0411192 0x9ec4fd81e1071e)))) (q (q (q (w 0xf84742803d04fa 0x3b943b184cd03ea 0x33ca030c65f0f4e 0x3cdc5fe80af094e) (w 0x13cc5c98b9d13ba 0x164c3e3873d0396 0x382c2fb807d00c2 0x1e9c51e808d0942)) (q (w 0x1ee43f888190e36 0x197c42e828f1646 0x13c2668bab1dca 0x2304464860f046e) (w 0x10445380131186 0x4e02186af0002 0x1ba020c3991711 0x22f44348127039a))) (q (q (w 0x22fc0268395030e 0x21fc46382db0982 0x3b943a982370016 0x4ec2ce88250f9a) (w 0xa6446d83491f46 0x446088a70026 0x13e07b81968087 0x1bc60483951179)) (q (w 0x22fa030c13b1176 0x734030804f0982 0x10c45c802710d2 0x25ec11b800b10fe) (w 0x20943e687530cbe 0x3b943b18f850b3a 0x236c1a48fa3118e 0x230445380130532))))))) (q (q (q (q (q (q (w 0xf643c240278002 0x1a146ad8711075e 0x5440a98c6d0a3e 0x22f423a8df3072a) (w 0x13c40db886900de 0x6ec01184cd0306 0x1e9c11b88c7004e 0x3b943b1865f0f62)) (q (w 0x3e8c09d882513d6 0x229c14c88db0692 0x22fa013c0011182 0x7ac0fa89351c8a) (w 0x2de44278df909fe 0x229c16d859d004e 0x47728763118e 0x82c0e288b8804f))) (q (q (w 0x25c2021c8bd1182 0xac07b80430772 0x21fc45382db0696 0x4c00088c10016) (w 0x391c41b404f804e 0x110c764808304f2 0x19643be85b680c3 0x18445f85d913b6)) (q (w 0x110c29c8d4f03d2 0x13c45d8ec71812 0x231c4538031039a 0x197c4bd800b10fe) (w 0x217451e8ee50ea6 0x9c00080131182 0xee42a288b8809f 0xd2c07b88bd0086)))) (q (q (q (w 0x21fc453801305b6 0x9c00088c10016 0x9420d8a5a8087 0x20dc0e88097012a) (w 0x110c764808304f2 0x2424a8530804b 0x18641080371326 0x173c5de81df0d1d)) (q (w 0x1d143aa88070faa 0x18445c8af306ee 0x21542a48025117e 0x3024221840d0a72) (w 0x10c45d84f11d8e 0x1b4431f804f10d2 0x21fc46388a70062 0x203c32f897b0016))) (q (q (w 0x230477287531756 0x9601380010026 0x3c3422f801b087d 0x1cd413f88b90037) (w 0x9e403f88370396 0x22fc0fa8ec91d0a 0x10e26680230376 0xf9c030845b1c0d)) (q (w 0x13e700855902b6 0xd2430690af1ccd 0x8dc34c8e9f0dd2 0x88a03ec85d147a) (w 0x283c8168b751b3e 0x20dc0408d5b00fa 0x87c6a781e91fa6 0x13e266804f117a))))) (q (q (q (q (w 0x7a42c6860d1941 0xf4c6a7874d0bee 0x217451e8e010ab2 0x32841b181e880fb) (w 0x3b54306858d015a 0x22e403e88bd146e 0xb6c0c08043009e 0x1d4c11b887f0062)) (q (w 0x217451e8ee50ec6 0x354c16f83c88087 0x9e400d88b91006 0x230446388bf1d92) (w 0x11ac03a404f851a 0xc47e9807b03d2 0x10cc2684075851a 0x19f42c6846b0e9a))) (q (q (w 0x1e640f4869b17ee 0x151445e8c211cde 0xa3402780751172 0x10c07588690306) (w 0x6ec01184cd09e2 0x231c0188115004a 0x1e9c45382370016 0x230477287530cbe)) (q (w 0x9601380010026 0x133417883f51725 0x1c42021c4ff05b6 0x1e1414b8039001e) (w 0x12b446d8e6704ee 0xd2413c840d076e 0x28bc0458b0719d2 0x13fc3b989350086)))) (q (q (q (w 0x9c0128b79109e 0x229c11b88c705b6 0x2eac407865f0f4e 0x4c4608ee50ea6) (w 0x73c00d400f8002 0xa340d440258056 0xd2430688db1cee 0x1c8a013c6ed0dd2)) (q (w 0xb24166830f1a8a 0xae4dc84a3058e 0x8640ce8c670a21 0x3bdc5828631037a) (w 0x10e2ea85b7042e 0x297c11b81f50529 0x28f43e688c1117e 0x4027c82510ba))) (q (q (w 0x166401588a70da2 0xae007800105b6 0x28f44608f7d004d 0x1a4c4e284e910ba) (w 0xac2ea80430b3a 0x4c00082db114e 0x16740214027801e 0x4c007800105b6)) (q (w 0x354462d40758056 0x2714087807b86f2 0xac2ea80750d26 0x3e009800f004e) (w 0x13c46d86d51ced 0x28f446082ed14be 0x4453829910ba 0xe046458d06804f)))))) (q (q (q (q (q (w 0xae5078a49087a 0x6a027cb1d1a19 0x21a445c8837039a 0x3094081884f0106) (w 0x2dc45d898111f2 0x166400982db0a2a 0x1d8c5d587b9004e 0x3b2413c88c90336)) (q (w 0x230411b8ee50ea6 0x400788bf114e 0x4a445d4075918e 0x366c278808310d2) (w 0x1d445e8fcf1f9a 0x3b9438d8753118e 0x4460819b114e 0x1d600788c9117e))) (q (q (w 0x1c4758807711ed 0x3a1433b802b1172 0xb6c05b81c31176 0x1d8c5d588190b32) (w 0x217451e88250f9a 0x382c0fa87531d92 0x8dc4648ee50e36 0x3c45f88a71182)) (q (w 0x1f601380130002 0x22e44348025106d 0x3f341058d9b0106 0x4c03a807d117a) (w 0x9e4464819b0e36 0x229c46088bf1d92 0x40078ee50ea6 0x84c0e189fa804b)))) (q (q (q (w 0x22e40388eb100ee 0x3a1403f88370036 0x3b240fa8e0b04f2 0x229c45f88c9046e) (w 0x2eac40c80270026 0x3b9438d87630ea6 0x217451e88250f9a 0x133401181bb001e)) (q (w 0x6e01280011182 0x2ef2012c677009d 0x89458386b7076e 0x1c4c3ec82871172) (w 0xa643418f8518f6 0x6c2cf80130c7e 0x2eac40c880f0f72 0x1c6c11b8e0b0ec6))) (q (q (w 0x3c46488a71dca 0x14e42218060804f 0x8940268fcf160e 0x218a026c01b001e) (w 0x1c4c7a18c3903da 0x145408181c31176 0x217451e87631032 0x3b9438d82371c16)) (q (w 0x1865d587b9050e 0x2b045dd80a91cd9 0x3f3c29f84f709e2 0x3245798061117a) (w 0x6c013804d1172 0x197c3d88bab0f72 0x231c00788c9114e 0x4460800b10fe))))) (q (q (q (q (w 0x31ec01c89fa804f 0x28240548f85036e 0x20647d182990d06 0x20944f587631756) (w 0x1c6c46082371c16 0x232445380011dca 0x9c26688c7001e 0x24d410989848073)) (q (w 0x1d02026c30703da 0x1cd439c8747086e 0x3a41d784d480c3 0x371c34481e10f06) (w 0x356c36f86170c2a 0x15344f4842d0286 0x1e9c5d5881906a6 0x3b9438d8e0b0cbe))) (q (q (w 0x1c611b84f1009a 0x1d8c18480410219 0x10632f87a71dca 0xf4c3898e350e99) (w 0x14e40ad85330386 0x2046a38d5b117a 0x1c443480410396 0x13c401c804d00c2)) (q (w 0x2eac40c801b0b3e 0x9c266885d147a 0x382c463800b10fe 0x3b9438d88c1046e) (w 0x3c46488a70002 0x9e27a80408017 0x5dc2c187fd0999 0x7cc3898dc70db2)))) (q (q (q (w 0x9e413b803d03da 0x18545ae8e650886 0x8cc73b874d0c1a 0x1bd411b858d1c16) (w 0x1ee43a9871b147a 0x23245d58ee510ba 0x4c16d88a71182 0x2c00d8001001e)) (q (w 0x22f43d184088003 0x12da005c8a71192 0x444209400f802e 0x14e40ab8cca8027) (w 0xdf4010401b813a 0x21fc11f81fa8043 0x319c27e837e8073 0x123404340418656))) (q (q (w 0x1860008894809b 0x186030836f07f9 0x22ea038c0011505 0x34577825901be) (w 0x1e8c45e86c10016 0x17b4030842b10fe 0x22ea006c59b1f5e 0xc547918c710072)) (q (w 0x34147af81e91ce6 0x22f402a81bf10d2 0x3432f808512f6 0x1841b88311114e) (w 0x159a01cc87f1186 0x13452b815f1b6a 0x27400482af092a 0x184495803707e6)))))))) (q (q (w 0x156005887e809b 0x3401c8371009a 0x229c095887e801b 0x13618b819c8073) (w 0x6e1b8892b0035 0x6e00d80390019 0x2c9c0258a5d1ae5 0x6c2cb8b2518d2)) (q (w 0x1841b8892b001a 0x251c685837e801b 0x30c822802d1266 0x3b4400480ef01ea) (w 0x26d401181bb1256 0x6e86183171c3a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(5,1135026965347303455),(6,8855495615104953860128),(7,5132066196407472388682942389018738),(9,517290344743230911118925582303423395209297),(10,307045703955184264552217100320),(11,14161666199),(12,41376907165035417053895283467183431833),(13,75264303276667035645624353),(14,581901642010817710317032857633),(15,968390482010407065),(16,9335174029561348972757),(17,1761313),(18,623997044324487279315605119090),(19,1040398040214986777),(20,963884131992879242),(21,886441239347352600868712931366),(23,7933032308978427805810),(24,139104395567159),(25,74961444114493184276021280),(26,9335174026807401980018),(27,14698537099),(28,69823509795508360255004704),(31,1121516718168154259),(32,623997044324401698825640763507),(33,9335174030110903517366),(34,9298239943587549077537),(35,8634116677870652891271),(36,465521978768795551508016021619),(37,616565172294882412767007105138),(38,9335174024611533086873),(39,76171514199766513118511311),(40,626472924033776341080682717217),(42,1135026965348335648),(43,936862535705043083),(44,5132066196407619976145780923236467),(45,8080070268882895757334),(46,616566985867926131068355354738),(48,2031802),(49,616564870211051010642616639692),(50,626472924366164547868888203418),(51,9335174030109829619916),(53,1121523315238363289),(55,5131991912145547659635698408038515),(56,1523871),(61,9335151512112833700045),(68,1040456322452676775),(70,1657456613932376171),(71,59489240974911546821687636308655530022),(72,616563963110808357464184070258),(76,409845160357314579),(77,63229100089351),(79,9187564034427402395801),(80,166030081343529),(88,1657454962584191024),(89,130306356666573),(92,65893320069430178294227031),(96,9335174024612539990130),(102,886458763679773548575596142614),(103,76473450479741743960539250),(104,1035941169899167766),(109,968387733029593223),(120,396364598112149526),(125,76473745551076932749303922),(126,5111707018196643132216373019934742),(128,8523413695980551921847),(130,1058472920454586482),(133,1085496717980836020),(140,9335174030111171952847),(141,9187564043224837619865),(142,1139547609688113266),(143,75264524660127114785833074),(144,2535600809452275280066320586252314),(145,15533140412437671641110),(146,9187577556224219463794),(149,69823509795469320947761183),(152,116562125734033),(154,1139543211708235809),(155,9187519004480456212649),(156,35364179619045444489150503),(162,66528037380128),(163,527426233476203905599208038538),(165,9187564028380088311922),(177,66195440839381188409868402),(179,102814740168737),(183,1139543211641249949),(187,6174670880),(188,5111783787106052186673450977951859),(189,225331384349017657608155389958),(190,76473450479735142796632178),(191,6288294727676274688678202649796656),(197,616566985314505793359047762065),(198,1139543211574140983),(200,127008023109664),(202,132505983983792),(204,9297870667658014490654),(206,9335174024611533095065),(208,1139539913844941007),(214,1121523862712033394),(216,1072090532207288853195393327126),(217,5050854846392788943917650935169062),(218,1035947225468428422),(223,50031738740765),(224,508956791510655001),(226,626472622171603138406864511090),(227,76171219020334486301253814),(234,76473708761182573486997692),(236,127007485272089),(240,222104838832168),(247,626472622171607642006491906256),(248,13208413748962376736809),(252,544997684231462919),(254,1040430481513177223),(257,34458333727990772299718682),(258,132505043869767),(259,41376643466475583386916034032106160152),(263,891425031574052344718489616454),(272,4766938251050645703121184612245618),(285,76473745654660274001789006),(289,1058472920454709362),(295,9335174026810757849202),(300,5132066196407472397690141375299699),(305,5030631862748276191061864819908639),(306,57181517660198),(307,1040445326933696657),(311,103911029956634),(324,1396214297688203286),(325,8154447284910453022918),(329,34760565327021164353462314),(335,17531416866987303042629638),(339,8080218887670598983702),(340,102816485367922),(343,100617327632498),(344,102816350888050),(346,76473745654668521144508530),(347,990912328974418034),(351,114907354456096),(352,7932662951678455308314),(357,896306371617738378730550288463),(358,139102986346675),(360,986407075717202006),(362,19109498344203116817389008955421835270),(374,1053968764427460658),(375,9298140884735168348190),(377,9187564045425673175154),(378,581898014790249660051473293334),(379,708172734943746073946409402399),(380,9187519000632232583282),(381,1121528813870309583),(386,1139547611097399374),(389,5050852361140989566391968971669528),(399,127008023109785),(410,9187564043225642451025),(434,1121524415823773900),(435,5906235424),(450,69823103579774737952538655),(457,1121513417552896114),(467,8892389116447519326322),(479,623997044324491785664011559027),(480,16107814993),(485,47834259308566),(487,9298240006267967348906),(494,8892389116448593272946),(497,5111707026056321477463310483988541),(500,284757040001736913736574427158),(509,174273801043974),(515,1630361895557537869),(517,916177787546131378791088799762),(520,113812943544455),(530,63779392602162),(561,8892389116448727556210),(562,23576710133417695275835402),(564,34760565164878382554742790),(567,1139528917520367730),(568,284758549830647679442032517142),(573,56829466532606527905631145723624169503),(575,563016479982411808),(576,11437499269896189689875),(577,596756922297662218694423920672),(583,120410953375858),(585,76171182054774997659156510),(586,120410684416114),(587,1085497266461343889),(590,986407080079597715),(591,391858252256043039),(592,14020088508102268641309),(609,15704997931),(612,2535598341431173753980246311804957),(614,704545),(617,1540279456911474710),(619,1540278906820018198),(620,113652235457531251960594505),(622,75259875432023017860251670),(651,8671010155020405497970),(655,1558296054712647754),(656,1558296054712647706),(657,1558296054712582170),(658,1558295504352788506),(672,224852208402442),(673,563013732679770189),(692,68727262109756),(693,1058466323184050376),(694,1085496716705276043),(695,9298240006267967594703),(699,9150643533480057020530),(715,129208120270962),(717,15436898419),(718,15705333875),(752,136904701567183),(755,8855486620552029077654),(772,13825720464),(784,63473070155292609173970966),(794,1121528812594897041),(795,9335151492319476555933),(796,9335174029561348718773),(797,5111783787106199814651092227203186),(802,1121523864994152632),(804,1657386792527921232),(805,1657386792527921200),(807,1657386792259289136),(815,428),(827,1121520566727778418),(829,134155586650226),(830,134154512908402),(831,124258908258418),(841,139104933027954),(842,136905641074802),(851,9335169523759611019379),(862,1693419987324829752),(864,17594266632214),(871,136904768463029),(877,1711436585663037532),(878,1711436585663037500),(882,75264635322574959376261330),(890,76171514199766513923932342),(893,37480943641132247355310118),(894,68725382578205),(899,1035945575932575878),(902,34456525915544702910005266),(904,224851335921670),(907,108203325485551235583762487),(908,3514655),(917,12618090910408098717727),(921,409868250168680467),(934,58830449360938),(935,6145825153060858341837383464468486),(936,3481903),(937,3547439),(942,3449143),(944,616566986015693764833307975794),(945,3547447),(949,50583642456090),(950,3416379),(951,9335174009766783688818),(962,224306009833544),(972,1085494517749325969),(973,10551929453568162258970),(975,9187564045424867795058),(977,119859249930267),(979,3514711),(984,3514715),(986,68725584363552),(991,396364600662482975),(992,139100906021032),(993,136351656951960),(998,3449191),(1005,75264155635162102235725938),(1006,75264524660127114853007474),(1011,1058472919313989746),(1015,124255217016946),(1022,224306345467980),(1023,68724845707293),(1024,522480784801194034),(1037,563016481593065532),(1040,127007553347719),(1042,420),(1043,424),(1047,1121528812863619241),(1060,1139547609687761010),(1061,963870386419859479),(1062,963872585039945786),(1070,416),(1071,8671014676762847412338),(1079,30790016974870),(1083,563012083009683516),(1086,369),(1089,1035891143395065898),(1099,1080977172481056822),(1109,4612203994514123972650),(1128,1139531116342124698),(1129,9298240006267967611085),(1132,8043744286519219970071),(1134,846816880043695580120248672326),(1135,8523328116583991533599),(1151,1035945575932018763),(1154,16107307057),(1162,48384350765078),(1163,1058473471284658290),(1169,13872496542763753201751),(1172,28723617905),(1173,13893034119),(1175,3481959),(1176,517972787932479526),(1179,544999334170386520),(1181,9150666051479267770566),(1182,118211393175687),(1187,116562259992721),(1188,1657439569421631536),(1189,3547423),(1190,1360143716006101034),(1192,13892198471),(1194,13960339527),(1198,106394770266964405961097232),(1199,842271545871089778),(1207,1139543212648366288),(1210,1139547609016713330),(1211,75264155662188648540119154),(1212,9335174030111171772494),(1213,3514721),(1215,1687710),(1218,3221569574),(1221,128650578813027),(1222,1139531116141191322),(1226,1697887849535553558),(1228,26297162157928486757777430),(1229,3449175),(1231,886441239347285044675279118434),(1233,26599578134329822517215302),(1235,1117010367546597430),(1237,3416445),(1239,213310893555784),(1242,10604478497),(1243,1121528814138679501),(1244,1139547610090455154),(1245,1062978720179241074),(1246,3416411),(1248,968390482010407057),(1249,2941271),(1250,1139547610493419634),(1255,69823546729544850863652978),(1256,13208413754460270542886),(1257,8633787858466026315806),(1260,118211795427475),(1263,3481969),(1265,136901614207129),(1269,3449203),(1277,1918659564040838266886),(1278,3947837442596651810822),(1279,1612345298024710199),(1280,9298275992726473170974),(1281,3416435),(1286,13356357008817132494890),(1287,132505379938511),(1289,37782916774041237999403034),(1291,129207784136843),(1294,1139543212648317098),(1300,986406529451647123),(1304,990912327095312498),(1305,3481963),(1310,3416427),(1316,132505379922118),(1327,128658296430691),(1331,9150670557827942711496),(1334,4169198374779969855506),(1338,7933045821426375999626),(1349,9187577558973267247304),(1351,14564319433),(1354,1139543212648005808),(1356,16912711773),(1362,124259646742642),(1363,1017933926604423282),(1367,100065222246431),(1369,120410617782426),(1371,58827831918618),(1380,1099007517198532722),(1384,13356005721448725102666),(1393,1558314196654440474),(1394,13960339531),(1397,32039412254177976394006534),(1399,1139539913509298381),(1405,63779392733266),(1422,132505849684173),(1425,563012083009732650),(1426,1121523315976364201),(1428,71032952232058840738758770),(1436,11585037213481465954335),(1437,8117409652433872838689),(1439,124259109585010),(1440,9298276030116244635762),(1442,132506923425997),(1445,1058466323049701515),(1447,11437373169657520209951),(1454,1121528814205984976),(1456,9335151511563212128460),(1457,9187564043225643262066),(1464,517972787932512298),(1468,136351656902713),(1470,50033617788953),(1472,8892389092256384262289),(1480,9298240006267967471818),(1489,30830486416546749686562822),(1493,413),(1495,1139543212648267957),(1502,931039717331005828323848421448),(1504,139103053611165),(1527,931043344219167655751412547668),(1531,1139534962686836850),(1534,563013732679901276),(1536,37481165033591828967522336),(1537,1053968764359983142),(1542,1085496717980950733),(1553,127008761258150),(1558,1139534963089514610),(1559,9187464955233519591538),(1562,1139547610090717298),(1563,2214846489),(1574,121510733349021),(1578,9298244509318241714383),(1584,12618090908207934595091),(1585,1085496717980852429),(1587,136903762043084),(1588,1121523315976560841),(1592,136903761952921),(1599,1139547610493149365),(1600,1139544860908806325),(1601,1139547609687875765),(1606,108208048433055081739894822),(1610,1139539913106366621),(1611,623994324019996184319509495980),(1621,1017933924591100018),(1624,75264524660120517112094834),(1625,130306826453197),(1627,1040455773166624950),(1629,986403230916870298),(1634,76473745654661923538010226),(1635,9187537021627811831922),(1641,1017931725836279922),(1642,8670938105125499658439),(1645,9335174029561080512725),(1646,13893156939),(1649,13208918209852317950050),(1650,986399382491603098),(1652,6174736416),(1654,25995004526041467670028294),(1657,36272091640008665385730100),(1663,126458200178759),(1666,129206509478033),(1670,76171514199766512648708300),(1673,9335174018562608398450),(1674,8117414156033902870561),(1678,1135039612953682121),(1679,132505044304017),(1683,1121528813870252205),(1687,1121523315305160857),(1689,1121530463137489065),(1690,626472622134709627167352127603),(1691,9187514494833447780466),(1697,1135026966689980494),(1698,9335174015815440072885),(1699,563016479982411856),(1701,76473745654662473696542925),(1703,1139531664151781490),(1704,1085495068377948360),(1707,205060126621702),(1709,66526628208720),(1718,127008023109782),(1720,113261912768566),(1723,1824007878944710662),(1725,124259378307186),(1727,981904030141407378),(1730,120960977551507),(1735,4462669911486872350414054800588938),(1736,128107668996300),(1738,1121520564580032626),(1743,1040448076048335047),(1745,8670960626972531286130),(1766,1040455772025569414),(1775,986406526230118514),(1779,120410416431258),(1781,8523413693780991590534),(1783,3800263490556664102922),(1789,128107534688406),(1794,9187537018878160076914),(1795,9335038901779036323954),(1796,1121528813870399654),(1802,129207784546474),(1805,12617969311018801094687),(1806,10604380193),(1809,1085496717980688557),(1812,1058473471284396146),(1813,995415378779332754),(1814,1139539913509134509),(1820,1121515066619011186),(1824,1139547610761625714),(1825,8634112154473641828406),(1830,130304208887976),(1837,13577348635934797389872),(1839,1085466478122467473),(1840,132503232192657),(1841,1139547609419292786),(1843,58827899101210),(1844,1139547610761617589),(1847,132505379938449),(1848,990912328639144093),(1849,9335174016363585175666),(1857,12765664862997775466522),(1864,1612345298024603689),(1865,1099002568590942322),(1867,1053962173465305226),(1868,968391028141899890),(1871,1139527816330846322),(1872,100066162507830),(1874,8486430102296889712670),(1879,129207314800794),(1884,13356577678601401155626),(1886,8634112156672665083962),(1889,9298276032309361516649),(1894,9298240006267967209642),(1895,1058466323519627468),(1900,128103306305670),(1902,1135041810433212531),(1903,9150404784419448447030),(1904,13872496542763753201720),(1906,432),(1909,1139547609755197624),(1910,936862529195171882),(1919,1139531115805499549),(1922,7896044219949998620695),(1926,1085495067438088337),(1931,11437373169657520111647),(1934,1819518574713471015),(1936,118207768879242),(1939,5111707026057354508643886771110033),(1945,1067467472507240593),(1946,1139547609687883890),(1950,9298240006267967193133),(1951,224308761436232),(1952,9335174000970690699378),(1953,1842038771873669164),(1958,8338910223695174844530),(1960,9335174026812368273522),(1961,517973337956999210),(1965,74962256293718162583183475),(1968,76473745587107379573063794),(1969,1121530463808970936),(1970,1117012560395837527),(1971,1139539912234213546),(1972,1085496716705767594),(1974,114852565067381536404766771),(1976,9187564044872695849074),(1977,1751930493697449994),(1983,1612416773058781222),(1984,891425031574052344718489354278),(1987,11437229051169768464411),(1988,299598718729367594470465421318),(1990,13208922725544895602792),(1992,8043618171435868438560),(1993,9335174032310597722319),(1997,1053929184693141537),(1998,27179343890),(2007,1058470171944542394),(2017,1121523314298642585),(2019,76171182131349938307481675),(2022,68725584298016),(2023,138553095553056),(2024,15827698258649094021146),(2026,563014282167058464),(2030,1121528813870096557),(2031,131951999713392),(2033,1121528812259319953),(2037,1121515066619011189),(2040,1179679),(2044,8707921672962383143112),(2058,1121528813870317752),(2072,10469253151),(2078,1121530463137374361),(2079,1139514621117661341),(2080,139100905865373),(2082,75263491412736369298186390),(2083,75264524660127114047447193),(2090,9335110971468507898056),(2098,13208386729564038815799),(2112,1687583),(2114,126457662455839),(2125,1058470170803527819),(2129,1819516375354712104),(2145,10604445729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ac01b801d0011 0x1841b8801b136a 0x15c64a8246803b 0x1342ae8f6708b2) (w 0x2e4464402d80c2 0x26d486184cd005a 0x1841b8801b1c3a 0xb6006801d117a)) (q (w 0x31a402582210011 0x740168597164a 0x1841b8892b0036 0x20da006c00d0046) (w 0xf4c03480210262 0x297c455874d1192 0x22fc43f88c10986 0x7603088c3001a))) (q (q (w 0xa741ab807307f5 0xa4c0df83df0c26 0x1d347a98e67156e 0x130c52f87a3117a) (w 0x230c45f887f1182 0x1b4400e800d114e 0x8400e80548043 0xdc6558008803b)) (q (w 0xb62cc892b0043 0x229c46087a30405 0x35ec66d404b8002 0xb6016804a80eb) (w 0x1de6f78a6d04ed 0x74006802d06e1 0x31346c2401d90fe 0x12842fb886907a6)))) (q (q (q (w 0x16401488c90c1e 0xe46348101006e 0x229c00e83710b3a 0x28f426188c11186) (w 0x184006885d1356 0x234459188c8803b 0x2465584950b1a 0x4ec09e803710d2)) (q (w 0x400e82030096 0x230c45383711256 0x600684c31182 0x766bf8e2b0239) (w 0x24157849512e9 0x367a014c92b006e 0xb64a3843f00ae 0x2dc2000c00110fd))) (q (q (w 0x8c49588bf11fe 0x229c460823706e2 0x363a01cc001001a 0x22f402b814f04de) (w 0x1645e0845900be 0x18401c8c69009a 0xdc481880230376 0x23044538e1d2186)) (q (w 0xe6000800d0b3a 0x2407790450261 0x38740dd892b006e 0x22f2026d0c3062e) (w 0xe446484cd0172 0x283446140578002 0xe44648057009a 0x40c4030885d147a))))) (q (q (q (q (w 0x34460823706e2 0x3d8201cc001114e 0x1da014c02900ea 0x14fc1ef876b08ee) (w 0xaf41a888c315c6 0x22f40a78b391cce 0x1d4c01488c90042 0x2174772876d137a)) (q (w 0x8c4958599117e 0x864608237099a 0x3f0c6998637207d 0xc5c3498f410ede) (w 0x430c01b81628053 0x251c04487ee809b 0x30c82282fd1e4e 0x6ec00482af01de))) (q (q (w 0x430c01483171c3a 0x1844958001009a 0xe4c016405786e2 0x430c18b8e1d00ae) (w 0x15e1b880610002 0x8dc307853f1425 0x53c02b83491186 0xa4464804d117a)) (q (w 0x229c46080390042 0x34030892b2186 0x21fc1b880012062 0x3ebc08c800a8003) (w 0x362cd80610002 0x31c445d8f0500b5 0x33a429c8d4b18ce 0x1a84379402189d2)))) (q (q (q (w 0x5bc820863103d2 0x3f8c0108f9100c6 0x1a42218539106a 0x13a4006836719d2) (w 0x10ac03080010476 0x216406c805a8043 0x352c6338c711176 0xd9c67484430a72)) (q (w 0x2dc442b402989d2 0x10f402d83d301b2 0x352c6338c711176 0x33a41b385390886) (w 0x184000823b09d2 0x3401482370856 0x10ac03080010476 0x352c03140218042))) (q (q (w 0x33a41b385390886 0x184000823b09d2 0x86010800d0856 0x1a441a845f133d) (w 0x8400088af1d7a 0xa600688250f9a 0x24ac22b80410e0d 0x220c00483d3133e)) (q (w 0xdc49588bf14be 0x230411b88250f9a 0x18400083710052 0x840058021001a) (w 0x10ac4db89788017 0x3f747c986f2801b 0x2c940f486331a4e 0x2a3c6a8800d0b3a)))))) (q (q (q (q (q (w 0x1754215823b18fe 0x9e478688368043 0x7ac261898500d2 0x1842ea859d1c12) (w 0x2c01083bf0053 0xe603083710002 0x22ec782884d01f9 0x8401c90470256)) (q (w 0x400582fb06e2 0x4005802900c2 0x18400680008017 0x35ec0da8a48801b) (w 0x8ec0068599186a 0x1841b8892b0856 0xfcc3b0400d8002 0xdc40308cb11d9e))) (q (q (w 0x3402a40218002 0x2c0008b450042 0x12c2cc80248043 0x4005800d0042) (w 0xf74179400d80c2 0x283c6598b5c8043 0x125433e86951a1a 0xdc00482b5055e)) (q (w 0x841b8804b1256 0x2c0308001001a 0x2b945b8400b90fe 0x9631a81e8801b) (w 0x8dc00683931ee2 0xc5c45f801b1182 0x38747f1845f2186 0x17c36781a4801b)))) (q (q (q (w 0x354408d81e905b2 0x349c7e190151ec6 0x117c7f1800d0baa 0x26d470e88a7062e) (w 0x18400083712186 0x25fc038800b0376 0x7461a400180e2 0x3619280008017)) (q (w 0x6e4618e5b118d 0x200ec2a90001 0xd64000402986b6 0x10612080008073) (w 0x2025c2450001 0x5cc000404d92be 0x15e0b2800080ab 0x202cc33f0001))) (q (q (w 0xd840004061868e 0x1c6006823c80c7 0x203ac36b0001 0xd0c000407786da) (w 0x1fe1a2800080fb 0x2040c3370001 0xac400040838672 0x21e1af8000810b)) (q (w 0x2044c35d0001 0x3654000408b9906 0x25e7348000812b 0x204ece710001) (w 0x30b400040ad9696 0x2d65188000815f 0x205bcb810001 0x426c00040b982ce))))) (q (q (q (q (w 0x2fe59d80008177 0x2062c7c10001 0x3438640c79c5a 0x32e71180008193) (w 0xa7a06accd30001 0x28a400040d9801a 0x38677f800081bf 0x2072cc810001)) (q (w 0x340d840018092 0x2947218670801b 0x3cd2024c0dd0146 0x19aa02cc0590a52) (w 0x28e72188a51dbe 0x225c44d8fcd1149 0x1ec474188d8814b 0x3a645d865f0d82))) (q (q (w 0x3dcc23287d3041d 0x163c6718c5481d7 0x26e402c8c3481db 0x3be34a8a8a80b3) (w 0x127a02ac0550011 0x23747b289a708ea 0x3ce32f87a71176 0x120a07aceb91181)) (q (w 0x3de45d865f1fa2 0x23d447d8ec320c9 0x3abc4bf40f9914a 0x13c4073812281fb) (w 0x22ec463889501ff 0x11042fe86a68203 0x25fc0fa89d10702 0x24bc45f88c7112a)))) (q (q (q (w 0x40e4618083104e 0x20c35382611a69 0x15bc4bf41038206 0x2644fd41078b36) (w 0x3b841d8830308ca 0x1b44e8827b126e 0x7d44a6868303f2 0x231c44a88c9117a)) (q (w 0x1d445d5880f117e 0x10ac4618827125e 0x21fa084c87f12fe 0x42401188250202) (w 0x1040f48209020e 0x22ac45f4101845a 0x24bc46088c301f2 0x40c1168101104e))) (q (q (w 0x16ac4a8864881f3 0x231c44a85c103ea 0x24bc5d587f1117e 0x40630688c3104e) (w 0x6a081c97f0c06 0x22fc13886030c1a 0x40a00dcbab0fe2 0x230207cc0f90b36)) (q (w 0x22fc46388950e2e 0x3e44618827125e 0x994332892281f3 0x39c0fa85c105d6) (w 0x203c43f88bf118e 0x40e412875d1756 0x41e4618895099a 0xc32086c3cf00c1))))))) (q (q (q (q (q (q (w 0x8243b4829116fa 0x3c5c0f48d7705d6 0x22ec063879b01ce 0x3abc6828259117a) (w 0x1abc2cd897f00e6 0x1d7432f871901f2 0x22fc0fa887f104a 0x1424272410f912a)) (q (w 0x35c073884f1176 0xe0437d847101a6 0x23047c68c030b8a 0x1a40fa8837021e) (w 0x3e443f88bf112a 0x230c413892f0da2 0xc0418580e8821f 0xa441728f8705fe))) (q (q (w 0x261413e827b03c2 0x3a60fa88250eba 0x3a41168f3d00e1 0xf4c3998f9d0e96) (w 0x15bc68288bd1722 0x1a441b897f00da 0x1c62f6859b117e 0x113c1e982d50a3d)) (q (w 0x2e447e6853f08a6 0x35c42b78d051136 0x1a4419807300da 0x1ec42cd8071114a) (w 0x102a074c87f0cbe 0x1c4416582910f3a 0x38c073846513fa 0x171411c84710092)))) (q (q (q (w 0x7d445589310b86 0x23244608f8d14be 0x446413892f117e 0x21745018a3d112a) (w 0x43c46180e910fe 0x1cac26640e981f2 0x1bc45e865f0f4e 0x430c01189b500c6)) (q (w 0x428a037c87f0376 0x1d444c280a11f3a 0x432050c1f5104e 0xa6c14880a1045a) (w 0x7d478b82eb051a 0x20943ae859b117e 0x21fc44a84cd01ce 0xe3c23440a19186))) (q (q (w 0x22ac49885c505d6 0x23244608f8d03ea 0x225426680e7117e 0x20943ae8827125e) (w 0x1bc050887f01f3 0x1a9a074c0e91186 0x166c50e86250106 0x1a1c176410d81d2)) (q (w 0x12407189fd0522 0x172449886fb08e2 0x22544608f8d03ea 0x24bc43f88bf118e) (w 0x12641289eb104e 0x25e2086c6d1021a 0x43e085887f00f2 0x8e47c08f730fa5))))) (q (q (q (q (w 0x7a437d820908e2 0x297c0fa803113fe 0x21fc45f88951182 0x209c49786d10c7e) (w 0x27e18d809e822f 0x1a441e8fe32109 0x45a08dc1e90233 0x166c08686af021e)) (q (w 0xb0445e410d81d2 0x15b4004410f835e 0x20dc06d801f13b2 0x43c174411796f2) (w 0x1a46318eaf022e 0x43e412875d03ea 0x3abc08780ff1175 0x20942cd80e912fe))) (q (q (w 0x22fc463810d1192 0xb9207fc89510fe 0x300a087c2910606 0x25fc08bc837040a) (w 0x47645f81f500d2 0x26c30b803d13f5 0x27f201ecf530e9a 0xa6c008c03d0022)) (q (w 0x7c44ff866d021e 0x222444889d303ea 0x4744438a01111e 0x27ac3ae8827125e) (w 0x3cfc40d409b904a 0x1b406c8711057a 0x19b426c80ab00e6 0x229472188a31dbe)))) (q (q (q (w 0x26c44e887b0146 0x2094407892f13d6 0x3a407f8bab104e 0x319c0d9409b821a) (w 0xbac17f80e71176 0x20943ae81f505ca 0xe4410a8f168147 0x27fc2d48f810766)) (q (w 0xe0464640ab83ea 0x319c27184e51dba 0x7d406980e71176 0x110c22f895c81b3) (w 0x16fc32288ba81ff 0x209c49785ab0796 0x3abc07f843e821f 0x43c1c0897f023b))) (q (q (w 0x1f5c3c580ab0cd2 0x1abc31f8f9d0e22 0x197c4bd806d00e6 0x28c14d807900d2) (w 0x24bc06c82e905fe 0x7d4412875d104e 0x42c065810d0236 0x21fc2cd80e90136)) (q (w 0x20fc102810e8237 0x1e2c055858f0cd2 0xbfc7ce87110fae 0x36405182e90536) (w 0x1abc31f802b06fa 0x20943ae8827125e 0x1b403c807303ea 0x27f401e40d980d2)))))) (q (q (q (q (q (w 0xbac05382bb1d22 0xecc07586c105d2 0x235c2c790651262 0x1e403680d9119e) (w 0x1abc31f81f500e6 0x20943ae8827125e 0xeac24e8400807b 0x140038ed9025a)) (q (w 0x9b479980010126 0x19741be826b1c9a 0x18d421e843f18aa 0x7a468e845f0502) (w 0x1a408c88cd107a 0x2bea000c03d00f2 0x154c7ea853108d6 0xf4c17781990be6))) (q (q (w 0xac07684410886 0x22244138a33125e 0x1e44389d31122 0x1984230817905dd) (w 0x10c445d85f30c1a 0x22047528e610866 0x16fc1c080070c12 0x274c0fa906513fe)) (q (w 0x28cc00088871112 0x43408d8827125e 0x35c2000c0e90136 0x7a403488331fc6) (w 0x3b2003c87b0196 0x35c4557802b88be 0x209c4978007113e 0x26c000889d10f6)))) (q (q (q (w 0x6074859b021a 0x3abc21f838101e5 0x387403c88b908be 0x347c45c40078046) (w 0x19a408783811c3a 0x1c443eb878b0156 0x1cc03c806d1f3a 0xa6c00386af0216)) (q (w 0x1d7417482eb05fe 0x7d44138825125e 0x133444a80e70c7e 0x22fc074859b0002) (w 0x1a408b88b88003 0x22fc44a81f500f2 0x643f80e90002 0x270435281010dd5))) (q (q (w 0xa4482897f15de 0x2614116801a807b 0x7d4000859b007a 0x22ec08188c28037) (w 0x179a00dc8bf0036 0xbfc36282e901a6 0x1a840f28d4518ce 0x1b1c6c886c8807b)) (q (w 0x22ec78b82ff1dd6 0x20943ae81f5007a 0x18ac45f86a10116 0x6e000801b012e) (w 0x230a01ec1e71d99 0x24e0f6898504fa 0xf411680fd0211 0x230a04bc59b0002))))) (q (q (q (q (w 0x8b4049809700e2 0x42cd801b007a 0x119200dc89510fe 0x18e4024403d8766) (w 0x442038c6d10052 0x20944f588271466 0x225443f80711186 0x261200dc0010036)) (q (w 0x3db4464407183ea 0xd243c587d90156 0xa3414d80610e22 0x180c70a860d0146) (w 0x20642cd8071045a 0x1d74413892f1756 0x1b403c8073104a 0x3dfc08e40978d5e))) (q (q (w 0x26e4bf88371e1a 0x6c31f809704f2 0x24bc32f897b03ea 0x25e45f8069104e) (w 0x94c0bf87331f11 0x1a0c75786dd117a 0x2eac40c88c712fe 0x20943ae88270ea2)) (q (w 0x17b4464806d00e6 0x182c30683d300e2 0x28e038822d0c06 0x197c4bd81f50135) (w 0x9e40348827125e 0xae400d80970146 0x25e45f859b0002 0x21fa04dc0dd0901)))) (q (q (q (w 0x9e40384097812e 0xa450e8a95045a 0x42cd88bf012e 0x3e7204bc8950036) (w 0x2aa051c2730136 0x1c443c587d91316 0x18fc04d807300f2 0x21fc01d86af03ea)) (q (w 0x230401588368077 0x209c497806912fe 0x22fc04b801b10fe 0x1c401d80488057) (w 0x20943ae8827125e 0x654182403b8da2 0x9e443f808b00f2 0xac368803b0092))) (q (q (w 0x25c00d8001117e 0x17e413a89308057 0x10f421f83d30702 0x28cc6b88aaf08be) (w 0x390c43d889d104e 0x6c04b802b113e 0x3abc74188bc8037 0x1ec430588b907a6)) (q (w 0x197c11681ab00f2 0x13342cd88bf00e2 0xae00d889510fe 0x117c01c80ed1f35) (w 0x1e414688b900c2 0x7d403882eb045a 0x13340738e1d117e 0x20943ae8827125e)))))))) (q (q (q (q (q (q (q (w 0x6c44a802b10fe 0x30dc186402b8002 0x3c5c10880a30ed2 0x1c41286af0eba) (w 0x133415c88bf03ea 0x21fc000801b112a 0x4446440078056 0x84452f8c031182)) (q (w 0x22fc0fa8f170136 0x21fc412875d099a 0x415c802b000e 0x92a003c01b112a) (w 0x39403082d9017e 0xa409a8baf059a 0x6c00081e7000e 0x1c050801a800f))) (q (q (w 0x6a008c01b00de 0x230c43f801101f2 0x18e4083402b800e 0x1c008802b0052) (w 0x22000c0010036 0x33426b400793b2 0x36c003801e8023 0x285c41b884f1a0a)) (q (w 0x22ec36080d700d2 0x4ec32f87190f36 0x21fc000859b12fe 0xf44984007912a) (w 0x209c49788c120ca 0x1e403688bf03ea 0x443f813b0d82 0x22e2003c895000e)))) (q (q (q (w 0x1e6c06988bb1ada 0x3b944a580790d82 0x7e2f08f5a8037 0x11c403082090189) (w 0x1d8c175828d045a 0x428c13b402b9dca 0x3e7415d802b0126 0x1d8c04d82eb05d2)) (q (w 0x3bb2015cee50ea6 0xe65d587f11292 0x20040ce898d1179 0xc0c78e884f118e) (w 0xa4443782ff0602 0x1cc0368f9d13f6 0xee0f681af0276 0x109425583b10271))) (q (q (w 0x2a4630886f09a6 0x184c308803b014e 0xac13982750072 0x6bc09d865f0f4e) (w 0x167400f88bb1186 0x420446080070036 0x237c27888ba8057 0x117c410843f1bd6)) (q (w 0x10c0348837118e 0x1c01590810b3a 0x22f2015c89510fe 0x167c0d0803987d2) (w 0x178445d80e70856 0x25fc43f80070056 0xf618f87c28077 0x10e4bf80070076))))) (q (q (q (q (w 0x10ac2cf81a10065 0xec4bf80070056 0xae44a80431176 0x1c4bf85e10079) (w 0x22ec21580388067 0x4ec0d78eaf0066 0x1c4bf859f0036 0xba410a864a8067)) (q (w 0x17dc13a827108e2 0x379c46083d30c1e 0x3b943b1842b0072 0x217451e8bab0fe2) (w 0x22ec09d81af1186 0xcc2ce801f0036 0xac4bf88c90b3e 0x2645d1401b800e))) (q (q (w 0x3c40798f650762 0xa9c463401f9176 0x167465b88bb01ce 0x7a01cc59d0dea) (w 0x1b445d80e70856 0x1bd42cf803900e6 0x167465b802b0036 0x21fc003897f0066)) (q (w 0x18e2003c075112a 0xfdc05d401b8052 0x15c1338ce4803f 0x122c00b81468053) (w 0x6ec626837f013a 0x430c4da8e1d006e 0x1d42ce8dcc8057 0xac1cb845d1042)))) (q (q (q (w 0x420401483f307ce 0xa600389b51c3a 0x15c01480750001 0x182014c007136a) (w 0x19aa015c0410112 0xce2c681e91fd6 0xac01989e30031 0x6ec69784dd051a)) (q (w 0xe0444a882513d6 0x6626684750796 0x197c3d88cdd0a49 0x16740238dcc8057) (w 0xe04015813b0032 0x39c70d83cb09d2 0x26d470e9081112a 0x1e9c45e84752186))) (q (q (w 0xa400384cd0cbe 0x6ac015401980ea 0x11d401180f30702 0x6403a84cd117a) (w 0x668408029000e 0x373449d80031d2d 0xf2c1c0802a8007 0x225400080e70276)) (q (w 0x22f423a80192102 0x1d400384cd0052 0xe24008400190fe 0x461f980de800f) (w 0x15aa000c0770001 0x4dc42f8e050bb6 0xa60068ee48033 0x1dc4bf402b81ae)))))) (q (q (q (q (q (w 0xde42ee8b288067 0x2540208c9703d2 0x335421f40398b2e 0x7f46e6403b887a) (w 0x31c82a83971846 0x1d42cb8bf7167e 0xe8c28b403d8002 0x7c063804d03d2)) (q (w 0x42cb803d015e 0x39040418f68807b 0x106000862500ce 0x25bc0f780171bf5) (w 0x11ba00bc62514ce 0x116c50781d50102 0xf40008041002e 0x213c5be88bc802f))) (q (q (w 0x644019404190fe 0x225401588be8087 0x403a887f109e 0x1262f080328057) (w 0x16a033c5970add 0x22ec43f884f03b2 0xcc03a80491096 0x230c0e088bc80df)) (q (w 0x22ec037887f109e 0x1bc02040498092 0xcc02482fb1176 0x43cf40338056) (w 0x1260d782c08083 0x231c02180271175 0x213c03a88950066 0x2cfc6cf40278056)))) (q (q (q (w 0x403a804d1b9a 0x7410e81e88057 0xe8c7a689170fce 0x22002c02b000a) (w 0x430c013401d927a 0x4c7e6402780ee 0x1fc40008fcf0a7e 0x183c45e8bab1032)) (q (w 0x2332009c8c91182 0x47728079001a 0xfcc008801c801b 0x40144011806e) (w 0x123c55987da803b 0x273a014c00105f2 0x14246d1846311a6 0x42cb8677004e))) (q (q (w 0x1f7403380188067 0x1d47a886770066 0x2cfa00cc0010b2e 0x25fa019caa700fa) (w 0x19c4bf4043807a 0xdfa033c0010086 0x165c0198c0d074e 0x1d403380338002)) (q (w 0x3143168e4080cf 0x471c8e631ce6 0x2b4004406f804e 0x9c617848f007e) (w 0xdec07740718002 0x181c4ef80b080fb 0x3abc17b807f0e5e 0x251c482887f07e6))))) (q (q (q (q (w 0x19c03888bb00fa 0xfcc000843d0886 0x1fc303407192fe 0x31c4286841f1976) (w 0x1c47ef407f804e 0x19c03f807d128e 0x25fc1f98001087a 0x1fc03e89471d42)) (q (w 0x44bf83f3087a 0x1044bf406780ce 0x231a020c07500ce 0x4445d80e705ea) (w 0x1044bf887f112a 0x22ec073800c8023 0x4603a80108083 0x3812033c0571d5d))) (q (q (w 0x34bc1bf800907e2 0x1424663810501aa 0x1c60008597004e 0x4dc70a836510bd) (w 0x49434a80710072 0xe60008f510b2e 0x31a47fc80b306fd 0x165c09286950072)) (q (w 0x25fa01cc0010022 0x40378c71049e 0x6bc103406f804e 0x408a8079001a) (w 0x362498d71004e 0x124c00680410149 0x3603780390022 0x232445e82bf0075)))) (q (q (q (w 0x142403e806f0022 0xe4013800d0002 0x1be073801c801b 0x22ec038c895117e) (w 0x3601c800d10fe 0x113c3fe814d0a81 0x3f343da86c10132 0x230c46488bd01ce)) (q (w 0x1f645d8039912a 0x444bf8cb7007a 0x1fe000859710fe 0x231c45f81f50029) (w 0x1fc2f68001112a 0x72006c6d1001a 0xe400ac8bb0092 0x225445f88bd1192))) (q (q (w 0x1fc461800d10fe 0x33a006c0750022 0x22ea01cc001007a 0x22fc4bf801700de) (w 0x340088039112a 0x8408f401790fe 0x9430440218002 0x142404f8d371c72)) (q (w 0x340108001004e 0x3401080410022 0x52012cd710022 0x22fc45e88c900e2) (w 0xa0424b4015912a 0x1a4314883d0073 0x3a6401d403d83d2 0x7d4047806901fe))))))) (q (q (q (q (q (q (w 0x25ec3ae87cd007a 0x27c010865f104a 0x401385091c72 0x20f201dc011001a) (w 0x7a43148039003a 0x52c18d831900d2 0xec45d89b701ce 0x340108025004e)) (q (w 0xee00880170002 0x20bc0f486290071 0x13a422188331c72 0x22943da8fcd00d2) (w 0x94013803b1136 0x4400b8001001a 0x350c36d402590fe 0x1d6c4d5807911ae))) (q (q (w 0x176471481eb05d6 0x1a040f4828d0c1a 0x2b242bb867f1376 0x373400484df0096) (w 0x90c08280d501a6 0xe600085970196 0x232c46b847f11a9 0x4401c88bb00f2)) (q (w 0x35c40128017001a 0x318c00f8004804b 0x165c0658025196e 0x1600680110002) (w 0x1400b80110029 0xd2002c07510fe 0x268a006c0270002 0xf4c45c83c119fe)))) (q (q (q (w 0x3840be8eaf08d6 0x8c02b8559013a 0x231c26684f11c3a 0x1400089b5001a) (w 0x5e4ca86bc8023 0x11dc2d489c31c35 0x7843e48f9d0b2a 0xc0c18380011e86)) (q (w 0x5e07381f5002e 0x954207874f1299 0x9ec43e8e5b0c9e 0x1704039806d002e) (w 0x1bba00bc4f101ce 0x22f200fc625026a 0x10c45f8011002e 0x3446384cd0bda))) (q (q (w 0x26d4031801f1186 0x3643f8895000a 0x6ac6828fc70a45 0x14fc42e89bd12fe) (w 0x38740008019117a 0x46002800d1192 0x400887dd0041 0x25fa008c0050046)) (q (w 0x165c44a8e1d04c6 0x4446384f10002 0x5ea00bc005099a 0x245422284490716) (w 0x22e40908d470f7e 0x6626684f101ce 0x15b463188210055 0xcc45e801908be))))) (q (q (q (q (w 0x165c00888c7002e 0x232444a8e1d0002 0x150a008c005001a 0x11dc575867d0d02) (w 0x148c039806d08d6 0xbac14681ab0a42 0x24a441287b10eba 0x10ac03388bd0a7e)) (q (w 0x23244da85ed12fe 0x7d426680e7001a 0x1444a8011117e 0x38e40f440178002) (w 0x7e01380010316 0x13a46388b4501a1 0x5c46180b7003e 0x39c70e89b5004e))) (q (q (w 0x440028895099a 0x22540068044802f 0x25543df400d800a 0x13c4006897f08be) (w 0x4445f8017118e 0x1426688951c3a 0x344a002c07510fe 0x1a4c638903d0aaa)) (q (w 0x9c000801b0182 0xd542278cf2801b 0x21dc0bb84ef09d6 0x22ec073805b17fa) (w 0x232454c908100d6 0x9c00088c3001a 0x21a400288c10d5e 0x1a4c03d8c708023)))) (q (q (q (w 0x175401380010182 0xfc02a8028802f 0x7e0008027185e 0x16c0bb84e90669) (w 0x2a6400f88bb01ce 0x460008011002e 0x15c0008977056d 0x1fc4048808c803f)) (q (w 0x344648bab12fe 0x1446080270002 0x2c745b1837e801b 0x16c4bf84e9038e) (w 0x22ec073800d002e 0x140008011003e 0x27141e3828a801b 0x26642868b610702))) (q (q (w 0x25fc0738065131a 0x3a4c146846b1176 0x1a4c4dc8c3500b2 0x142cc80270002) (w 0x1322008c8bf03ea 0x21dc1da844f0956 0x2a6437e87ff17fa 0x446180111192)) (q (w 0x21a400288c10d5e 0x39cc2868cc48023 0x254013818d186a 0x39c16840178002) (w 0x1bf400e84e901a6 0x21a400880171192 0x22fc00285990002 0x39c6ef88ba8023)))))) (q (q (q (q (q (w 0x4402b801d01a6 0x36000800d117e 0x18ec0e9805d1cbd 0x9c00085d5035a) (w 0x18c2ac8f348023 0x360068894802f 0x22ec14680e710dd 0x2a9425a86e512ea)) (q (w 0x271417f85db06fe 0x39042118c71033a 0x40f40f48849010e 0x4013801b0d26) (w 0x9c035897e8037 0x1400d800d00fa 0xc481e81e88037 0x42ea81ad0d26))) (q (q (w 0x1ac07b401f804e 0x4434813f12fe 0x3445e853f004e 0x447f840219192) (w 0x1400d801f0042 0x142400780fa8037 0x26e461a80850016 0x22fa005c0270002)) (q (w 0x1abc00588c30026 0x14006801b0b32 0x2142848d7e8017 0xc44dc8c351ce6) (w 0x540008095004e 0x6c00285990016 0x2e43f8895001a 0x9c03c831f1171)))) (q (q (q (w 0x22ec1c2897e801b 0x225400588c7001a 0x3e7378798801b 0x4e46384f11f9d) (w 0x22e401b8f2114e9 0x4247802700f2 0x142cc800101aa 0x744794015801a)) (q (w 0x5445d80e7054e 0x5644a800b001a 0x5144e884f719d9 0xbc46184051802) (w 0x39c07188bb038a 0x7421587cd01a6 0x22fc0fa897f104a 0x140138001118e))) (q (q (w 0x2254368800b001a 0x5347b989ae8037 0x34c01782c1080a 0x7427b84fb1176) (w 0x22f47e7801312fe 0x446388c9117e 0x6c005800d004e 0x1d443f8895002a)) (q (w 0x1442cc8f608017 0x400b80631d3e 0x25fa006c023004e 0x26d470e80270122) (w 0x230a009c00b0002 0x13c33d867f08f6 0x1c17588b9051a 0x166445f867703ea))))) (q (q (q (q (w 0x232407388c10026 0x20943e6899b0eba 0x1400089b5001a 0x1e00584cd112a) (w 0x1842c6822d01e9 0xbfc82240138cf6 0x1345a78113005a 0x2e4009828d010a)) (q (w 0x2ff402383490d02 0x44461897f10ee 0x230401181bb004e 0x1d7442e8a3d1c3a) (w 0x22f429f84cd104a 0x225400688c9000e 0x2c0028001136a 0x30c1f185688023))) (q (q (w 0x2cfc7a68681017a 0xbac146867b0cfe 0x442cc88bf03ea 0x20943ae8007117a) (w 0x6ec013800d1192 0x1470e89b50046 0x225426680e70002 0xffa003c87f0016)) (q (w 0x17c0048e070822 0x38405a8d1500a6 0x387400280630ab2 0x400589b500ae) (w 0x1e143448bbc8013 0x101c1188f430fb2 0x2d042c6874d15a2 0x203c000859f0c42)))) (q (q (q (w 0xa2433f400d9756 0x34008c599117e 0x31341e98d5b075a 0x27429b85390aa6) (w 0x23042788e1b08d6 0x28f40738007118e 0x20944cd875d10ba 0x15c2668895000a)) (q (w 0x244648001136a 0xf7c6ab40098016 0x27f42df874d17de 0x203c0f581f30b76) (w 0x2612006c0011756 0xbac064827b0462 0x25fc001858d001a 0xe043ae88c11186))) (q (q (w 0x22f423684770f7e 0x188418183070012 0x20944cd8e1b08d6 0x39c002800109e2) (w 0x1c4638895099a 0x3c0f440038016 0xc409a8d4f1d3e 0x1b4444a8e1d0006)) (q (w 0x400589b500c6 0x13c470d846b0022 0x1d740738007118e 0x225400288251336) (w 0x6000800b099a 0x351c221843f0031 0x44648009117a 0x231c27887bf0702))))))))) (w 0x2c44a84cd000e 0x3b807510fe 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h32 h48 h55 h59 h61 h95 h96 h97 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3840,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z964 u81 81) u87 87),(R Z1903 u97 97),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u7 Z362 7),Z3969,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1224,(R Z2089 u33 33),Z2965⟩,⟨⟨Z554,Z4167,Z554,Z554⟩,Z1397,Z2252,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z671,Z1746,(R u48 Z2453 48),Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),(R u98 Z1944 98),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z417 1),Z4046,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1259 u17 17),Z2117,Z3004⟩,⟨Z592,(R Z1443 u96 96),(R Z2299 u61 61),Z3427⟩,⟨Z721,Z1790,Z2597,Z3718⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3914,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2871⟩,⟨⟨Z455,(R (R Z4074 u32 32) u96 96),Z455,Z455⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3112⟩,⟨Z624,(R u95 Z1484 95),(R u48 Z2333 48),Z3489⟩,⟨(R u48 Z784 48),(R u98 Z1828 98),Z2652,Z3764⟩⟩,⟨⟨⟨Z289,Z3939,Z289,Z289⟩,(R u82 Z1109 82),Z2053,(R Z2911 u128 128)⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,Z1349,(R (R Z2217 u111 111) u123 123),(R Z3201 u61 61)⟩,⟨Z652,Z1536,(R Z2377 u112 112),Z3578⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1874 u33 33),Z2691,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3848,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z970,(R u34 Z1910 34),(R Z2751 u125 125)⟩,⟨⟨Z395,Z3976,Z395,Z395⟩,(R (R Z1232 u87 87) u96 96),Z2096,Z2977⟩,⟨Z559,Z1404,Z2259,Z3319⟩,⟨Z687,Z1763,(R u48 Z2459 48),Z3644⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,(R u82 Z1012 82),Z1955,Z2783⟩,⟨⟨(R u1 Z424 1),Z4053,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1268,(R u34 Z2128 34),(R Z3015 u114 114)⟩,⟨Z600,Z1453,Z2309,Z3460⟩,⟨Z725,(R Z1795 u97 97),(R (R Z2616 u55 55) u59 59),Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3919,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1071 u81 81) u87 87),(R u48 Z2016 48),(R Z2880 u55 55)⟩,⟨⟨Z498,(R (R Z4078 u32 32) u96 96),Z498,Z498⟩,(R u82 Z1319 82),Z2170,(R (R Z3120 u123 123) u128 128)⟩,⟨Z631,Z1500,(R u48 Z2342 48),Z3496⟩,⟨(R u48 Z795 48),(R u98 Z1838 98),Z2656,Z3774⟩⟩,⟨⟨⟨(R u23 (R u7 Z308 7) 23),(R (R Z3946 u32 32) u96 96),(R u23 (R u7 Z308 7) 23),(R u23 (R u7 Z308 7) 23)⟩,(R u82 Z1119 82),(R Z2063 u112 112),Z2932⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,(R (R Z1366 u31 31) u59 59),Z2223,(R (R Z3224 u125 125) u128 128)⟩,⟨Z657,(R Z1548 u96 96),(R u63 (R u48 Z2385 48) 63),Z3586⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1881,(R Z2697 u114 114),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z981 18),(R u34 Z1918 34),Z2756⟩,⟨⟨(R Z401 u71 71),Z3980,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1239,Z2103,(R Z2991 u50 50)⟩,⟨Z563,Z1424,(R Z2271 u112 112),Z3327⟩,⟨Z702,(R Z1768 u33 33),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3670⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3897,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u23 Z1027 23),(R u7 Z1965 7),Z2793⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,(R u34 Z2137 34),Z3085⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3465⟩,⟨(R Z747 u31 31),(R u34 Z1801 34),Z2630,Z3739⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3928,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1076,(R u48 Z2026 48),Z2897⟩,⟨⟨(R Z510 u66 66),Z4110,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),(R Z2191 u59 59),Z3177⟩,⟨Z637,Z1509,Z2361,Z3540⟩,⟨Z808,Z1850,(R Z2671 u50 50),Z3791⟩⟩,⟨⟨⟨(R u23 (R u7 Z316 7) 23),Z3956,(R u23 (R u7 Z316 7) 23),(R u23 (R u7 Z316 7) 23)⟩,(R u23 (R u7 Z1132 7) 23),Z2070,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z542,Z4155,Z542,Z542⟩,Z1370,(R u48 Z2229 48),(R Z3228 u125 125)⟩,⟨Z663,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u63 Z2394 63),Z3595⟩,⟨Z926,Z1888,Z2710,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),(R u98 Z1937 98),Z2767⟩,⟨⟨Z405,Z4039,Z405,Z405⟩,Z1248,(R Z2112 u97 97),Z2997⟩,⟨Z575,Z1436,Z2283,Z3337⟩,⟨Z716,Z1779,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3697⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3906,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u23 Z1039 23),(R (R Z2005 u111 111) u119 119),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z447 65),(R (R Z4067 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u98 Z2152 98),(R Z3093 u59 59)⟩,⟨Z617,(R u95 Z1475 95),Z2329,Z3471⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1812 34),(R Z2644 u123 123),Z3758⟩⟩,⟨⟨⟨Z281,Z3935,Z281,Z281⟩,(R u18 Z1089 18),Z2041,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R u82 Z1334 82),Z2198,Z3197⟩,⟨Z646,Z1532,Z2365,Z3572⟩,⟨(R (R Z828 u96 96) u112 112),Z1860,Z2680,Z3800⟩⟩,⟨⟨⟨(R u23 (R u7 Z320 7) 23),Z3960,(R u23 (R u7 Z320 7) 23),(R u23 (R u7 Z320 7) 23)⟩,Z1182,Z2080,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z546,Z4160,Z546,Z546⟩,Z1381,(R u48 Z2236 48),(R u63 Z3265 63)⟩,⟨Z667,(R u98 Z1735 98),(R u63 Z2401 63),Z3620⟩,⟨Z937,Z1898,(R (R Z2726 u55 55) u61 61),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z965 u81 81) u87 87),(R Z1904 u97 97),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u7 Z363 7),Z3970,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1227,Z2091,Z2966⟩,⟨Z556,Z1398,Z2253,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z674,Z1751,(R u48 Z2456 48),Z3639⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3882,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1009 82),(R u98 Z1948 98),(R Z2779 u50 50)⟩,⟨⟨(R u1 Z420 1),Z4048,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1260 u17 17),(R u34 Z2119 34),Z3007⟩,⟨Z593,(R Z1445 u96 96),(R Z2300 u61 61),Z3439⟩,⟨Z722,Z1791,Z2598,Z3719⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3916,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1059,Z2011,Z2872⟩,⟨⟨Z486,(R (R Z4075 u32 32) u96 96),Z486,Z486⟩,(R u18 Z1303 18),(R u98 Z2161 98),Z3117⟩,⟨Z626,(R u95 Z1485 95),Z2337,Z3491⟩,⟨(R u48 Z786 48),(R u98 Z1829 98),Z2653,Z3765⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,(R u82 Z1113 82),Z2056,Z2912⟩,⟨⟨Z529,Z4127,Z529,Z529⟩,Z1355,(R (R Z2219 u111 111) u123 123),Z3220⟩,⟨Z653,Z1545,(R Z2378 u112 112),Z3579⟩,⟨(R u82 Z906 82),(R Z1875 u33 33),Z2692,Z3808⟩⟩⟩,⟨⟨⟨⟨Z88,Z3849,Z88,Z88⟩,(R u18 Z971 18),(R u34 Z1911 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z398,Z3977,Z398,Z398⟩,(R (R Z1233 u87 87) u96 96),Z2097,Z2978⟩,⟨Z560,(R Z1415 u32 32),Z2265,Z3323⟩,⟨Z694,Z1764,(R u48 Z2460 48),Z3651⟩⟩,⟨⟨⟨Z184,Z3886,Z184,Z184⟩,Z1021,Z1958,Z2787⟩,⟨⟨(R u1 Z426 1),Z4054,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1271,(R u34 Z2131 34),(R Z3016 u114 114)⟩,⟨Z606,Z1455,Z2320,Z3462⟩,⟨(R u7 Z726 7),(R Z1796 u97 97),(R (R Z2619 u55 55) u59 59),Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3923,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1072 u81 81) u87 87),(R u48 Z2019 48),(R Z2881 u55 55)⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,(R u82 Z1322 82),Z2172,(R Z3121 u123 123)⟩,⟨Z632,Z1506,(R u48 Z2343 48),Z3524⟩,⟨(R Z798 u32 32),(R u98 Z1839 98),Z2664,Z3786⟩⟩,⟨⟨⟨(R u23 (R u7 Z310 7) 23),Z3949,(R u23 (R u7 Z310 7) 23),(R u23 (R u7 Z310 7) 23)⟩,(R u82 Z1120 82),Z2064,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z536,Z4132,Z536,Z536⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2224 48),(R (R Z3225 u125 125) u128 128)⟩,⟨Z658,(R u127 (R u95 Z1592 95) 127),(R u63 (R u48 Z2388 48) 63),Z3589⟩,⟨Z917,Z1882,(R Z2699 u114 114),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z983 18),(R u34 Z1922 34),Z2757⟩,⟨⟨(R Z402 u71 71),Z4034,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1242,Z2106,Z2992⟩,⟨Z564,Z1428,(R Z2275 u112 112),Z3328⟩,⟨Z703,(R Z1769 u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3683⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3901,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1032,(R u7 Z1971 7),Z2794⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u81 81),(R u98 Z2145 98),Z3086⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3467⟩,⟨(R u95 Z753 95),(R u34 Z1802 34),Z2636,Z3745⟩⟩,⟨⟨⟨Z275,Z3929,Z275,Z275⟩,(R u18 Z1081 18),(R u48 Z2028 48),Z2898⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,(R u82 Z1329 82),(R Z2193 u59 59),Z3194⟩,⟨Z638,Z1510,Z2362,Z3543⟩,⟨Z814,Z1852,(R Z2673 u50 50),Z3793⟩⟩,⟨⟨⟨(R u23 (R u7 Z317 7) 23),Z3957,(R u23 (R u7 Z317 7) 23),(R u23 (R u7 Z317 7) 23)⟩,(R u23 (R u7 Z1135 7) 23),Z2074,Z2946⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,(R u95 Z1372 95),(R u48 Z2230 48),(R Z3229 u128 128)⟩,⟨Z664,(R u34 Z1719 34),(R u63 Z2396 63),Z3596⟩,⟨(R u23 Z934 23),Z1892,(R (R Z2721 u55 55) u61 61),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),(R u98 Z1938 98),Z2768⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,Z1251,(R Z2114 u97 97),Z2998⟩,⟨Z584,Z1440,Z2285,Z3339⟩,⟨Z718,Z1780,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3704⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3908,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1043,(R (R Z2006 u71 71) u111 111),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z449 65),(R (R Z4068 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),(R u98 Z2154 98),(R Z3094 u59 59)⟩,⟨Z618,(R u95 Z1476 95),(R u48 Z2330 48),Z3472⟩,⟨Z777,(R u34 Z1813 34),(R (R Z2645 u119 119) u123 123),Z3760⟩⟩,⟨⟨⟨Z282,Z3936,Z282,Z282⟩,(R u18 Z1094 18),Z2043,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1341,Z2200,(R Z3198 u61 61)⟩,⟨Z648,Z1533,Z2374,Z3574⟩,⟨(R (R Z829 u96 96) u112 112),Z1866,Z2681,Z3801⟩⟩,⟨⟨⟨(R u7 Z322 7),Z3964,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u23 Z1186 23),Z2083,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z547,Z4161,Z547,Z547⟩,(R u95 Z1384 95),(R u48 Z2240 48),(R u63 Z3266 63)⟩,⟨Z668,(R u98 Z1736 98),(R u48 Z2446 48),Z3632⟩,⟨Z952,(R Z1899 u97 97),Z2732,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z966 u81 81) u87 87),Z1905,(R Z2749 u119 119)⟩,⟨⟨Z391,Z3971,Z391,Z391⟩,(R (R Z1229 u87 87) u96 96),Z2093,Z2968⟩,⟨Z557,Z1402,Z2257,Z3317⟩,⟨Z675,Z1752,(R u48 Z2457 48),Z3641⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,(R u82 Z1010 82),(R u98 Z1949 98),Z2781⟩,⟨⟨(R u1 Z421 1),Z4049,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,(R u34 Z2122 34),Z3010⟩,⟨Z597,Z1447,(R Z2302 u61 61),Z3446⟩,⟨Z723,Z1792,Z2604,Z3721⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3917,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,(R u48 Z2013 48),Z2875⟩,⟨⟨Z489,(R (R Z4076 u32 32) u96 96),Z489,Z489⟩,(R u18 Z1306 18),(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z628,(R u95 Z1487 95),Z2339,Z3493⟩,⟨(R u48 Z790 48),(R u98 Z1836 98),Z2654,Z3771⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3944,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),(R Z2058 u112 112),Z2921⟩,⟨⟨Z530,Z4128,Z530,Z530⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3222⟩,⟨Z654,Z1546,(R Z2379 u112 112),Z3582⟩,⟨(R u82 Z907 82),(R Z1877 u33 33),Z2693,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z972 18),(R u34 Z1916 34),Z2753⟩,⟨⟨Z399,Z3978,Z399,Z399⟩,Z1235,Z2100,(R Z2989 u50 50)⟩,⟨Z561,(R Z1420 u32 32),Z2269,Z3324⟩,⟨Z695,Z1765,Z2488,Z3661⟩⟩,⟨⟨⟨Z185,Z3895,Z185,Z185⟩,Z1023,Z1959,Z2788⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1274,(R u34 Z2134 34),(R Z3017 u114 114)⟩,⟨Z609,Z1464,(R (R Z2323 u111 111) u125 125),Z3463⟩,⟨(R u7 Z729 7),Z1799,(R (R Z2620 u55 55) u59 59),Z3737⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3924,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1074 u81 81),(R u48 Z2020 48),(R Z2883 u55 55)⟩,⟨⟨Z504,Z4108,Z504,Z504⟩,(R u82 Z1323 82),Z2174,(R (R Z3122 u123 123) u128 128)⟩,⟨Z633,Z1507,(R u48 Z2345 48),Z3538⟩,⟨Z804,(R u98 Z1840 98),Z2665,Z3787⟩⟩,⟨⟨⟨(R u23 (R u7 Z314 7) 23),Z3951,(R u23 (R u7 Z314 7) 23),(R u23 (R u7 Z314 7) 23)⟩,(R u82 Z1121 82),Z2065,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z539,Z4153,Z539,Z539⟩,(R u95 Z1368 95),Z2226,(R (R Z3226 u125 125) u128 128)⟩,⟨Z659,(R u127 (R u95 Z1595 95) 127),(R u63 (R u48 Z2390 48) 63),Z3591⟩,⟨(R u23 Z922 23),Z1886,Z2700,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z985 18),(R u98 Z1932 98),Z2761⟩,⟨⟨(R Z403 u71 71),(R (R Z4035 u32 32) u96 96),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1245,Z2109,Z2994⟩,⟨Z565,Z1429,Z2276,Z3333⟩,⟨Z706,Z1777,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3684⟩⟩,⟨⟨⟨Z194,Z3902,Z194,Z194⟩,(R u23 Z1037 23),(R Z1979 u55 55),Z2795⟩,⟨⟨(R u65 Z443 65),Z4063,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1285 u81 81),(R u98 Z2148 98),Z3091⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),(R Z2327 u125 125),Z3469⟩,⟨(R u95 Z756 95),(R u34 Z1810 34),(R (R Z2641 u119 119) u123 123),Z3747⟩⟩,⟨⟨⟨Z276,Z3930,Z276,Z276⟩,(R u18 Z1083 18),(R u48 Z2031 48),Z2901⟩,⟨⟨Z513,Z4112,Z513,Z513⟩,(R u82 Z1331 82),(R Z2195 u59 59),Z3195⟩,⟨Z640,Z1519,Z2363,Z3559⟩,⟨(R (R Z826 u96 96) u112 112),Z1854,Z2678,Z3794⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3958,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u23 (R u7 Z1141 7) 23),Z2076,Z2948⟩,⟨⟨Z544,Z4157,Z544,Z544⟩,(R u95 Z1373 95),Z2233,(R u63 Z3235 63)⟩,⟨Z665,(R u34 Z1720 34),(R u63 Z2398 63),Z3603⟩,⟨(R u23 Z935 23),Z1893,(R (R Z2722 u55 55) u61 61),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),(R u98 Z1942 98),Z2773⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1254,(R Z2115 u97 97),Z3001⟩,⟨Z588,(R Z1441 u96 96),Z2294,Z3341⟩,⟨Z719,Z1781,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3912,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1048 u17 17),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z450 65),(R (R Z4069 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),(R u98 Z2157 98),(R Z3096 u59 59)⟩,⟨Z621,Z1478,(R u48 Z2331 48),Z3473⟩,⟨Z778,(R u98 Z1826 98),(R (R Z2646 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨Z287,Z3937,Z287,Z287⟩,(R u82 Z1103 82),Z2044,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z524,Z4120,Z524,Z524⟩,Z1343,Z2205,(R Z3199 u61 61)⟩,⟨Z650,Z1534,Z2375,Z3575⟩,⟨(R u18 Z890 18),Z1867,Z2682,Z3803⟩⟩,⟨⟨⟨Z353,Z3965,Z353,Z353⟩,(R u23 Z1189 23),(R Z2086 u33 33),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z548,Z4163,Z548,Z548⟩,(R Z1391 u123 123),(R u48 Z2241 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z669,(R u98 Z1739 98),(R u48 Z2448 48),Z3633⟩,⟨Z953,(R Z1900 u97 97),Z2736,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z969 u81 81) u87 87),(R u34 Z1906 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z392,Z3975,Z392,Z392⟩,(R (R Z1230 u87 87) u96 96),Z2094,Z2969⟩,⟨Z558,Z1403,Z2258,Z3318⟩,⟨Z681,Z1754,(R u48 Z2458 48),Z3642⟩⟩,⟨⟨⟨Z173,Z3884,Z173,Z173⟩,(R u82 Z1011 82),(R u98 Z1950 98),Z2782⟩,⟨⟨(R u1 Z423 1),(R (R Z4050 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,(R u34 Z2125 34),(R Z3013 u114 114)⟩,⟨Z599,Z1452,Z2307,Z3456⟩,⟨Z724,(R Z1794 u97 97),(R (R Z2615 u55 55) u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3918,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1070 u81 81) u87 87),Z2014,Z2878⟩,⟨⟨Z497,(R (R Z4077 u32 32) u96 96),Z497,Z497⟩,(R u82 Z1316 82),Z2166,(R (R Z3119 u123 123) u128 128)⟩,⟨Z630,(R Z1498 u125 125),(R u48 Z2341 48),Z3495⟩,⟨(R u48 Z792 48),(R u98 Z1837 98),Z2655,Z3773⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3945,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),(R Z2059 u112 112),Z2922⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3223⟩,⟨Z656,(R Z1547 u96 96),(R Z2381 u112 112),Z3585⟩,⟨(R u82 Z910 82),Z1880,(R Z2696 u114 114),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z974 18),(R u34 Z1917 34),Z2755⟩,⟨⟨(R Z400 u71 71),Z3979,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1236,Z2102,(R Z2990 u50 50)⟩,⟨Z562,Z1423,(R Z2270 u112 112),Z3325⟩,⟨Z701,Z1766,Z2499,Z3665⟩⟩,⟨⟨⟨Z186,Z3896,Z186,Z186⟩,(R u23 Z1025 23),(R u7 Z1962 7),Z2789⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,(R u34 Z2135 34),Z3071⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3464⟩,⟨(R u7 Z735 7),(R u34 Z1800 34),Z2623,Z3738⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3925 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1075 u81 81) u87 87),(R u48 Z2025 48),(R Z2884 u55 55)⟩,⟨⟨(R Z509 u66 66),Z4109,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1325 82),Z2179,(R Z3123 u128 128)⟩,⟨Z634,Z1508,Z2354,Z3539⟩,⟨Z805,(R u98 Z1841 98),(R Z2670 u50 50),Z3789⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3955,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1126,Z2067,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z541,Z4154,Z541,Z541⟩,Z1369,(R u48 Z2228 48),(R (R Z3227 u125 125) u128 128)⟩,⟨Z660,(R u127 (R u95 Z1598 95) 127),(R u63 (R u48 Z2392 48) 63),Z3594⟩,⟨(R u23 Z924 23),Z1887,Z2706,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),(R u98 Z1936 98),Z2762⟩,⟨⟨(R Z404 u71 71),Z4038,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1247,(R Z2111 u97 97),Z2995⟩,⟨Z571,Z1430,Z2281,Z3335⟩,⟨Z707,Z1778,Z2525,Z3686⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3903 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u23 Z1038 23),Z1985,Z2799⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1286 u81 81),(R u98 Z2151 98),(R Z3092 u59 59)⟩,⟨Z616,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3470⟩,⟨(R u95 Z762 95),(R u34 Z1811 34),(R (R Z2642 u119 119) u123 123),Z3756⟩⟩,⟨⟨⟨Z277,Z3934,Z277,Z277⟩,(R u18 Z1087 18),Z2040,Z2904⟩,⟨⟨Z518,Z4113,Z518,Z518⟩,(R u82 Z1332 82),(R Z2196 u59 59),Z3196⟩,⟨Z645,(R Z1526 u32 32),Z2364,Z3560⟩,⟨(R (R Z827 u96 96) u112 112),Z1855,Z2679,Z3799⟩⟩,⟨⟨⟨(R u23 (R u7 Z319 7) 23),Z3959,(R u23 (R u7 Z319 7) 23),(R u23 (R u7 Z319 7) 23)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2077,Z2958⟩,⟨⟨Z545,Z4158,Z545,Z545⟩,(R u95 Z1379 95),(R u48 Z2235 48),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z666,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2399 63),Z3613⟩,⟨(R u23 Z936 23),Z1894,(R (R Z2724 u55 55) u61 61),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),(R u98 Z1943 98),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z411 1),Z4045,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1256 u17 17),(R Z2116 u97 97),Z3003⟩,⟨Z590,(R Z1442 u96 96),(R Z2297 u61 61),Z3384⟩,⟨Z720,Z1789,Z2594,Z3716⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3913,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2859⟩,⟨⟨(R u65 Z452 65),(R (R Z4073 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R u98 Z2158 98),Z3111⟩,⟨Z622,Z1479,(R u48 Z2332 48),Z3488⟩,⟨(R u48 Z781 48),(R u98 Z1827 98),Z2647,Z3763⟩⟩,⟨⟨⟨Z288,Z3938,Z288,Z288⟩,(R u82 Z1107 82),Z2047,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1344,Z2211,(R Z3200 u61 61)⟩,⟨Z651,Z1535,(R Z2376 u112 112),Z3577⟩,⟨(R u18 Z891 18),Z1872,Z2690,Z3805⟩⟩,⟨⟨⟨(R u7 Z361 7),(R (R Z3966 u32 32) u96 96),(R u7 Z361 7),(R u7 Z361 7)⟩,(R u23 Z1192 23),(R Z2088 u33 33),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z551,Z4166,Z551,Z551⟩,Z1394,(R u48 Z2242 48),(R u63 Z3269 63)⟩,⟨Z670,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u48 Z2450 48),Z3635⟩,⟨Z963,(R Z1901 u97 97),Z2745,Z3839⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

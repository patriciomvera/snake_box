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
private def s2571455 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 97318524510375) (lf 14832836821) (lf 3408169)) (node (lf 12147990677) (lf 101167352037526) (lf 1810525) (lf 3391859)) (node (lf 121508719730843) (lf 9298023808194401697948) (lf 136904835915945) (lf 1425454)) (node (lf 1482921) (lf 6241787981) (lf 1135043461982617780) (lf 1482921))) (node (node (lf 352267) (lf 97318524493969) (lf 118761685926038) (lf 3350935)) (node (lf 100615985504407) (lf 136901614297269) (lf 121510733455517) (lf 3416479)) (node (lf 10738720922) (lf 12953460897) (lf 129207784521898) (lf 136351925076026)) (node (lf 7046766631) (lf 663631) (lf 16980549869) (lf 7046766631))) (node (node (lf 5301854219) (lf 12550856883) (lf 103972048106303450790821912) (lf 3342667)) (node (lf 119307280490633) (lf 1414163272303001626) (lf 1585320401054597152) (lf 100065759117336)) (node (lf 53328528777241) (lf 126457663258823) (lf 1990771) (lf 1687630)) (node (lf 10994736874783114616842) (lf 114912858316945) (lf 3195139) (lf 10994736874783114616842))) (node (node (lf 7674638256168252833928) (lf 12685058197) (lf 8265118743802991411352) (lf 3318163)) (node (lf 10671595675) (lf 68723839311917) (lf 6913024071) (lf 128653330300956)) (node (lf 123705863954577) (lf 15638143177) (lf 66528306159669) (lf 1835104)) (node (lf 11879686315) (lf 14698586323) (lf 3391773) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 11812593830) (lf 16443416725) (lf 3309875)) (node (lf 1237015) (lf 35737953558569) (lf 53332555816989) (lf 3309941)) (node (lf 121508719730829) (lf 35738222010417) (lf 7315742763) (lf 123157516910646)) (node (lf 56628540153895) (lf 14027432139) (lf 1693419987324829752) (lf 56628540153895))) (node (node (lf 5033517067) (lf 864788446912544936) (lf 53332287348821) (lf 3506497)) (node (lf 14429708439) (lf 101717107875993) (lf 123709890928797) (lf 3383707)) (node (lf 18144022470681) (lf 1679561) (lf 68726792233005) (lf 119859653066816)) (node (lf 89464347826477860678582280) (lf 114363102478534) (lf 16980353213) (lf 89464347826477860678582280))) (node (node (lf 1187857) (lf 1089973376620331187) (lf 123709622509769) (lf 3342675)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 15101272225) (lf 119856968712216)) (node (lf 35736342700049) (lf 7047028807) (lf 1666395641519816754) (lf 123159664394326)) (node (lf 129205167055019) (lf 123709085556881) (lf 3350935) (lf 129205167055019))) (node (node (lf 1728661) (lf 1499191) (lf 51133398278171) (lf 3490145)) (node (lf 14698127515) (lf 106115557187741) (lf 128108608643271) (lf 102265185058846)) (node (lf 123705863938201) (lf 120410416455883) (lf 13724936101522781667380) (lf 128658296356966)) (node (lf 11879686285) (lf 16309215443) (lf 3408159) (lf 11879686285)))) (node (node (node (lf 92919001391241) (lf 35737416622121) (lf 1540279456911474710) (lf 3506487)) (node (lf 47832447000599) (lf 66524279136281) (lf 53332555767837) (lf 3424633)) (node (lf 8117414157133615939724) (lf 1441187618644951072) (lf 7181262891) (lf 138550679928886)) (node (lf 127005338443943) (lf 14832771277) (lf 16711884985) (lf 127005338443943))) (node (node (lf 112161729937549) (lf 63225878470707) (lf 53332287348761) (lf 3195205)) (node (lf 1253401) (lf 136901614280857) (lf 139103053652125) (lf 105562780467216)) (node (lf 18144022437905) (lf 1630279) (lf 130307900154029) (lf 1572928)) (node (lf 15637749927) (lf 1712209) (lf 2072801) (lf 15637749927))) (node (node (lf 114910844559501) (lf 3825639445) (lf 119311441666201) (lf 3490135)) (node (lf 32437673631771) (lf 35738222026805) (lf 133606435250403) (lf 1245208)) (node (lf 88521357631641) (lf 5436416009) (lf 134706483716275) (lf 123159932829786)) (node (lf 3288703019) (lf 1728595) (lf 3383707) (lf 3288703019))) (node (node (lf 1466523) (lf 1396146124410372118) (lf 1558295504352788506) (lf 3342691)) (node (lf 120409073901723) (lf 103916399599773) (lf 127558852821158) (lf 119857371365406)) (node (lf 106113677861009) (lf 119860593524939) (lf 136905641320629) (lf 1917034)) (node (lf 15906218125) (lf 7852433491) (lf 3178789) (lf 15906218125)))) (node (node (node (lf 106507) (lf 11215841098488869093392) (lf 119311441649815) (lf 3391803)) (node (lf 47832446984199) (lf 66524816023577) (lf 123709890977997) (lf 3187075)) (node (lf 2080595991) (lf 12953559201) (lf 129758144512202) (lf 123157785346106)) (node (lf 126455515512999) (lf 15906480269) (lf 1711436585663037532) (lf 126455515512999))) (node (node (lf 3154370577) (lf 133602945179827) (lf 53332287332377) (lf 3342661)) (node (lf 84628054252200188107194376) (lf 9150449853405299277976) (lf 1843297) (lf 1179664)) (node (lf 53328528793617) (lf 127007486189767) (lf 876591) (lf 117661569302606)) (node (lf 12416524425) (lf 53331750363153) (lf 1843393) (lf 12416524425))) (node (node (lf 936836693155217544) (lf 12685058227) (lf 123709622395033) (lf 3391835)) (node (lf 32437673615371) (lf 68723570860085) (lf 1892455) (lf 102265050841116)) (node (lf 88521357598865) (lf 13490512009) (lf 134156727763122) (lf 136354072559706)) (node (lf 3288702989) (lf 1522279351986061395) (lf 3277077) (lf 3288702989))) (node (node (lf 1220629) (lf 100617327796375) (lf 990912328639266970) (lf 3309933)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 66527500755017) (lf 1294366)) (node (lf 8265006124671490523280) (lf 5436448843) (lf 1135043461982863572) (lf 2031736)) (node (lf 401455) (lf 7852433429) (lf 3309861) (lf 401455))))) (node (node (node (node (lf 73735) (lf 96768768688294) (lf 16443449557) (lf 3244331)) (node (lf 14295474325) (lf 100617260679318) (lf 53332555817045) (lf 3424627)) (node (lf 121508719763613) (lf 9298023808194401632412) (lf 136355079848104) (lf 105565330604086)) (node (lf 1482925) (lf 7315529805) (lf 2039929) (lf 1482925))) (node (node (lf 614411) (lf 106114751783057) (lf 118761685827734) (lf 3375425)) (node (lf 118208171548823) (lf 106115288719529) (lf 139103053766861) (lf 3441021)) (node (lf 10738720918) (lf 869298094524989600) (lf 1941613) (lf 138550948364346)) (node (lf 3825606697) (lf 647243) (lf 16980549853) (lf 3825606697))) (node (node (lf 3154370567) (lf 133603213631667) (lf 123709622509781) (lf 3211601)) (node (lf 119309428007049) (lf 1414163272302936090) (lf 15101305049) (lf 105563317338136)) (node (lf 35736342732817) (lf 126458200129735) (lf 64329148424243) (lf 136353267253326)) (node (lf 102816082665643) (lf 123709085573321) (lf 3227907) (lf 102816082665643))) (node (node (lf 1237141) (lf 16443220149) (lf 9150593986187843240088) (lf 3375457)) (node (lf 102815008792731) (lf 68723839311901) (lf 6913024039) (lf 1277980)) (node (lf 123708011454623) (lf 14564270217) (lf 68727597867093) (lf 133055940280416)) (node (lf 12684992683) (lf 16309199059) (lf 3490077) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 11745444006) (lf 9003002018649834406036) (lf 3359031)) (node (lf 17044108140551) (lf 35737953558553) (lf 68725718605909) (lf 3342709)) (node (lf 6936696433977169445004) (lf 1441187618913452080) (lf 59930564976683) (lf 128655075131446)) (node (lf 30239724199943) (lf 14832738507) (lf 16712114393) (lf 30239724199943))) (node (node (lf 42333143965709) (lf 864788446778294416) (lf 48934106603545) (lf 3522881)) (node (lf 14429905047) (lf 136901614297257) (lf 123709890863261) (lf 83572547584016)) (node (lf 18144022470673) (lf 1745097) (lf 1639370194860736556) (lf 123158187999296)) (node (lf 11879653543) (lf 13960339658) (lf 139104664395965) (lf 11879653543))) (node (node (lf 44533509398537) (lf 1482805) (lf 136904298930391) (lf 3359063)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 1013430876934635680) (lf 123155503644696)) (node (lf 53328528744465) (lf 4899528713) (lf 1666395641519685682) (lf 128657222615126)) (node (lf 102266259734699) (lf 123709085524113) (lf 3449251) (lf 102266259734699))) (node (node (lf 1269911) (lf 1396146674501828646) (lf 1558296054712647754) (lf 3514795)) (node (lf 120409073885339) (lf 139101174472891) (lf 128108608413863) (lf 105563719991326)) (node (lf 106113677893777) (lf 129206509478091) (lf 13724936103172250435636) (lf 1884262)) (node (lf 15906250925) (lf 16309248211) (lf 3440927) (lf 15906250925)))) (node (node (node (lf 110511187435657) (lf 35737416622097) (lf 1540279456911376406) (lf 3522871)) (node (lf 30238650327047) (lf 35737953542169) (lf 53332555702301) (lf 3449251)) (node (lf 8117414155484147122316) (lf 12953559225) (lf 130307900334251) (lf 105565599039546)) (node (lf 127005875314855) (lf 15906513101) (lf 136904835801273) (lf 127005875314855))) (node (node (lf 112161730035853) (lf 1378164162030895155) (lf 66526426882121) (lf 3227973)) (node (lf 48932092846101) (lf 106115288604825) (lf 9298167940976811344076) (lf 113259361976336)) (node (lf 35736342749209) (lf 56630687899719) (lf 138554371571884) (lf 133053792796736)) (node (lf 12416589993) (lf 53331750412361) (lf 2072769) (lf 12416589993))) (node (node (lf 114910844559497) (lf 7852204085) (lf 136903762043033) (lf 3539287)) (node (lf 50029859676187) (lf 35738222026797) (lf 15705358563) (lf 136349643374616)) (node (lf 88521357631633) (lf 14027399367) (lf 133605898215603) (lf 126458467762266)) (node (lf 4094009387) (lf 50033618231379) (lf 3211529) (lf 4094009387))) (node (node (lf 1728667) (lf 101717107957927) (lf 121510733439179) (lf 3359079)) (node (lf 14698373275) (lf 139100906021037) (lf 127558852591782) (lf 123155906297886)) (node (lf 123705863905425) (lf 128656686547147) (lf 139104664576213) (lf 136355146301546)) (node (lf 1433647) (lf 7852466261) (lf 3195173) (lf 1433647)))) (node (node (node (lf 2885787659) (lf 106114751783085) (lf 118211661586583) (lf 3440955)) (node (lf 10671562903) (lf 94298575369917379513745432) (lf 139103322218715) (lf 3219847)) (node (lf 1288047087694594070) (lf 106115288670369) (lf 129758144512170) (lf 128655343566906)) (node (lf 126456052383911) (lf 1695823) (lf 1711436585663037500) (lf 126456052383911))) (node (node (lf 5301854225) (lf 12550840499) (lf 66526963769417) (lf 3211591)) (node (lf 119307817394327) (lf 1531963) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 53330676293663) (lf 127008023060679) (lf 843855) (lf 119860592590926)) (node (lf 15637881001) (lf 12396644407632502292552) (lf 138555109933248) (lf 15637881001))) (node (node (lf 936845489248239752) (lf 16443154611) (lf 136904298930329) (lf 3440987)) (node (lf 50029859659787) (lf 68723570860077) (lf 57731273482311) (lf 105563585773596)) (node (lf 106113677910169) (lf 14564335817) (lf 133605831098546) (lf 138553095848026)) (node (lf 7315267629) (lf 133605092925651) (lf 3293461) (lf 7315267629))) (node (node (lf 1243039680132481045) (lf 828762948696850582) (lf 120960977617050) (lf 3342701)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 66527500754985) (lf 136350046027806)) (node (lf 434221) (lf 6241755211) (lf 1135043461982863540) (lf 2064508)) (node (lf 3154468903) (lf 14564368595) (lf 3326245) (lf 3154468903))))) (node (node (node (node (lf 188423) (lf 96768768688294) (lf 16443482325) (lf 3326251)) (node (lf 99516339658901) (lf 1515577) (lf 53332555817037) (lf 3506547)) (node (lf 103914386137229) (lf 9298023808193998979228) (lf 1925227) (lf 117659958689846)) (node (lf 12081004712) (lf 5436448781) (lf 1693419988130267224) (lf 12081004712))) (node (node (lf 2885902347) (lf 106114751766673) (lf 118211594469526) (lf 3408193)) (node (lf 118209782161559) (lf 106115288719513) (lf 121510733389981) (lf 3506557)) (node (lf 10671571094) (lf 630857) (lf 68726792478797) (lf 113262583201856)) (node (lf 7046832169) (lf 647239) (lf 16980549821) (lf 7046832169))) (node (node (lf 5301985311) (lf 16308953267) (lf 136903762043093) (lf 3244369)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 15101305041) (lf 113259898847256)) (node (lf 53328528777233) (lf 1646665) (lf 63228563054643) (lf 138552290541646)) (node (lf 129204361732267) (lf 114912858284177) (lf 3293443) (lf 129204361732267))) (node (node (lf 1269909) (lf 16443154581) (lf 9150593986187843141784) (lf 3408225)) (node (lf 120407194837147) (lf 106115557187765) (lf 6912794663) (lf 138548935098396)) (node (lf 88521223381137) (lf 1663051) (lf 68727597867061) (lf 136354475212896)) (node (lf 15906218155) (lf 133605361377491) (lf 3522845) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 1450033) (lf 1761367) (lf 3408183)) (node (lf 30238650343447) (lf 66524816023607) (lf 68725718605901) (lf 3252619)) (node (lf 8117288054694580748428) (lf 1441187618913452064) (lf 7181459531) (lf 1490998)) (node (lf 10847144907794660253702) (lf 15906480331) (lf 16712114361) (lf 10847144907794660253702))) (node (node (lf 95118293082253) (lf 1466419) (lf 53332287348809) (lf 3547567)) (node (lf 118209782210711) (lf 136901614297241) (lf 139103322218653) (lf 85771570872336)) (node (lf 35736342749213) (lf 1745101) (lf 139104127639757) (lf 126456722931776)) (node (lf 12416524455) (lf 13960339654) (lf 1139544861982818492) (lf 12416524455))) (node (node (lf 97316510998665) (lf 3825639475) (lf 123709622509721) (lf 3408215)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 1859683) (lf 126454038577176)) (node (lf 53330676293657) (lf 5973352521) (lf 1666395090623021106) (lf 1753174)) (node (lf 128654538801323) (lf 1008921229322191048) (lf 3514795) (lf 128654538801323))) (node (node (lf 1466519) (lf 1396146674501828630) (lf 1558296054712647706) (lf 3539297)) (node (lf 12550660251) (lf 103916399665309) (lf 127008828350631) (lf 113260301500446)) (node (lf 123705863938193) (lf 129207314784459) (lf 139104933028083) (lf 133056342933606)) (node (lf 12684992653) (lf 1744981) (lf 3490079) (lf 12684992653)))) (node (node (node (lf 109962438246537) (lf 35737416605713) (lf 1540278906820018198) (lf 3211577)) (node (lf 47830836371463) (lf 35737953443865) (lf 68725987057693) (lf 3506553)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 130307900137643) (lf 113262180548666)) (node (lf 127005875364007) (lf 14027432077) (lf 1121530463204868280) (lf 127005875364007))) (node (node (lf 2080514059) (lf 102816619602099) (lf 48934106505241) (lf 3260741)) (node (lf 84628054252200188107210772) (lf 136902151184537) (lf 9298154428528259072156) (lf 123154966773776)) (node (lf 53328528793625) (lf 12027736546106405347334) (lf 876647) (lf 136352327729216)) (node (lf 11879653513) (lf 53331750412305) (lf 2040033) (lf 11879653513))) (node (node (lf 114910844690577) (lf 7852236853) (lf 123709622493337) (lf 3211609)) (node (lf 32437539397643) (lf 35738222026781) (lf 16242229475) (lf 138548666662936)) (node (lf 106113677910173) (lf 14564270279) (lf 134156727894226) (lf 128657491050586)) (node (lf 3020251149) (lf 63228026200147) (lf 3244303) (lf 3020251149))) (node (node (lf 1728691) (lf 101717107957911) (lf 121510733373595) (lf 3211625)) (node (lf 981886983952629915) (lf 139100906021021) (lf 127008761233574) (lf 126454441230366)) (node (lf 8264866511433774596240) (lf 128657491853515) (lf 139104664576181) (lf 138554169589866)) (node (lf 26941189349415) (lf 5973385237) (lf 3227941) (lf 26941189349415)))) (node (node (node (lf 5033271307) (lf 97318524526737) (lf 118761685926086) (lf 3506491)) (node (lf 12282175639) (lf 106115288719541) (lf 123709890977949) (lf 3375485)) (node (lf 87971601793174) (lf 12953526449) (lf 1062978719843958954) (lf 1523770)) (node (lf 1384489) (lf 5436465227) (lf 1711436585662906428) (lf 1384489))) (node (node (lf 5301985297) (lf 133603213615283) (lf 53332287234073) (lf 3342663)) (node (lf 101715094462601) (lf 33539064487963) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 18143888220177) (lf 127008023109831) (lf 843823) (lf 123159127523406)) (node (lf 1400875) (lf 12396576851988690042896) (lf 3162371) (lf 1400875))) (node (node (lf 936845490254913676) (lf 12685090997) (lf 136903761928345) (lf 3490139)) (node (lf 50031738740763) (lf 68723570860061) (lf 7047274567) (lf 119857237147676)) (node (lf 123705863954585) (lf 15638077641) (lf 2007157) (lf 126458870415456)) (node (lf 7315365933) (lf 14430150867) (lf 3490073) (lf 7315365933))) (node (node (lf 1243039680132513813) (lf 101167352135846) (lf 120960977551514) (lf 3285391)) (node (lf 103914386186381) (lf 139100905971869) (lf 1621353597059530792) (lf 138549069316126)) (node (lf 160532187676712) (lf 7315497035) (lf 1117027414004367540) (lf 160532187676712)) (node (lf 385067) (lf 14832804051) (lf 3162407) (lf 385067))))) (node (node (node (node (lf 319495) (lf 11812593834) (lf 14832803989) (lf 3211569)) (node (lf 117108525703317) (lf 35737953558581) (lf 68725987057755) (lf 3539315)) (node (lf 121506572181645) (lf 1581121) (lf 7315742795) (lf 119858981978166)) (node (lf 1368103) (lf 7315496973) (lf 1693419988130136120) (lf 1368103))) (node (node (lf 5033385995) (lf 106114751733905) (lf 1777753) (lf 3440961)) (node (lf 12282224791) (lf 136902151184567) (lf 139103053766813) (lf 3539325)) (node (lf 1318945) (lf 178126521466952) (lf 68726792478765) (lf 117660629778496)) (node (lf 7046897705) (lf 114912858300615) (lf 16980484317) (lf 7046897705))) (node (node (lf 9961593105863934033926) (lf 16308986035) (lf 119311441764505) (lf 3162451)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 15101304993) (lf 117657945423896)) (node (lf 53330676293661) (lf 5436416071) (lf 1666395641519816786) (lf 119861129461846)) (node (lf 129205167038635) (lf 123709085573265) (lf 3326211) (lf 129205167038635))) (node (node (lf 1466517) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3440993)) (node (lf 12550643867) (lf 106115557187757) (lf 13208337187768711561254) (lf 100066161770526)) (node (lf 106113677893785) (lf 12175328513094859710474) (lf 13724918087124272185396) (lf 138553498501216)) (node (lf 12685025453) (lf 14698602707) (lf 3359007) (lf 12685025453)))) (node (node (node (lf 9740205152083120300038) (lf 35737416622125) (lf 1540279456911474758) (lf 3424567)) (node (lf 47830836387863) (lf 66524279136297) (lf 68725718605853) (lf 3375481)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 7181459499) (lf 136351656640566)) (node (lf 100617059377319) (lf 13758980237) (lf 16712016057) (lf 100617059377319))) (node (node (lf 112710479126669) (lf 32439284441139) (lf 66526963769431) (lf 3178821)) (node (lf 963870386419859607) (lf 106115288703129) (lf 139103053717661) (lf 86871082516496)) (node (lf 53328528793629) (lf 14228750536) (lf 139104127639725) (lf 128655746220096)) (node (lf 11342766217) (lf 13893189830) (lf 2072825) (lf 11342766217))) (node (node (lf 114908697043081) (lf 7852171315) (lf 136903762043081) (lf 3424599)) (node (lf 1269787) (lf 1548349) (lf 194620672491619) (lf 128653061865496)) (node (lf 53330676293649) (lf 7047094345) (lf 134706483716307) (lf 136353804124246)) (node (lf 128655344107691) (lf 1008921229187940496) (lf 3547567) (lf 128655344107691))) (node (node (lf 1728663) (lf 1396146674501730326) (lf 1558296054712582170) (lf 3162467)) (node (lf 14698143899) (lf 139100906021045) (lf 127558852821190) (lf 117658348077086)) (node (lf 123708011454621) (lf 129207314800843) (lf 136905641320661) (lf 138553901154406)) (node (lf 15906349229) (lf 6241820755) (lf 3522847) (lf 15906349229)))) (node (node (node (lf 109962438312073) (lf 35737416572945) (lf 119311441748167) (lf 3359035)) (node (lf 47832447049751) (lf 66524816023593) (lf 123709890978005) (lf 3539321)) (node (lf 1302559) (lf 12953559217) (lf 129207851638955) (lf 119859250413626)) (node (lf 100067236446375) (lf 15906611405) (lf 2072701) (lf 100067236446375))) (node (node (lf 2080514055) (lf 12282405043) (lf 66526426882073) (lf 3293509)) (node (lf 84628054252200188107210760) (lf 136901614182553) (lf 9298167940976408625308) (lf 128652524994576)) (node (lf 35736342749201) (lf 118211393167559) (lf 876623) (lf 138551351017536)) (node (lf 15637815465) (lf 53331750395921) (lf 2040001) (lf 15637815465))) (node (node (lf 792721505079361672) (lf 12416622771) (lf 136903762026649) (lf 3359067)) (node (lf 50031738724379) (lf 68723839311931) (lf 16242262243) (lf 86871887822876)) (node (lf 123705863954589) (lf 15638012103) (lf 134156727894194) (lf 1785946)) (node (lf 4094042157) (lf 63228026216531) (lf 3178773) (lf 4094042157))) (node (node (lf 945853788618670228) (lf 101717107859607) (lf 120960977617098) (lf 3244397)) (node (lf 1286173) (lf 106115557138589) (lf 1908841) (lf 128653464518686)) (node (lf 8265006124671624773776) (lf 1679437) (lf 134706483601589) (lf 1982578)) (node (lf 3288719399) (lf 6241820693) (lf 3260709) (lf 3288719399)))) (node (node (node (lf 221195) (lf 106114751783081) (lf 972895731106496662) (lf 3522875)) (node (lf 14429659287) (lf 101717107974297) (lf 139103053766869) (lf 3391869)) (node (lf 87971601793174) (lf 12953526433) (lf 129758144315562) (lf 133053390143546)) (node (lf 3288670247) (lf 5436465223) (lf 1711436585126035516) (lf 3288670247))) (node (node (lf 3154370571) (lf 16308936883) (lf 66526963769369) (lf 3162443)) (node (lf 119309428007063) (lf 1414163272303001642) (lf 1585320401323032608) (lf 86871619387416)) (node (lf 35736342732825) (lf 117661570236615) (lf 647215) (lf 126457662455886)) (node (lf 32438747504683) (lf 123709085573325) (lf 3187075) (lf 32438747504683))) (node (node (lf 936845490254913672) (lf 16443187381) (lf 9150593986187843240136) (lf 3539291)) (node (lf 50031738707979) (lf 68723839311925) (lf 7047274535) (lf 123155772080156)) (node (lf 106113677910161) (lf 14027399305) (lf 68727597867123) (lf 128657893703776)) (node (lf 7315234829) (lf 133605361361107) (lf 3522841) (lf 7315234829))) (node (node (lf 10537345173) (lf 101167352135830) (lf 120410617757850) (lf 3359091)) (node (lf 121506572230797) (lf 9298023808194401697964) (lf 136904835915977) (lf 123156980039726)) (node (lf 1417385) (lf 5167996941) (lf 1135041812513849524) (lf 1417385)) (node (lf 385063) (lf 16443416787) (lf 3309863) (lf 385063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcba3bec3e50839 0xeb41b5877f86b6 0xec41d54781875e 0xebc1a983aa8f07) (w 0x1e1e1f4841c8f0b 0x1dac3c4c53d0e01 0x19ce35486728f17 0x188c3c6c6a90bcd)) (q (w 0x10823c8c11b0f1f 0x14642a78793813e 0x15cc19b832f06d6 0x188a3cac4270b42) (w 0x1e3c18747978d52 0x10fc36847998236 0x46a3cdc7790ec2 0xf041d5479d81ba))) (q (q (w 0x18ae2e7862a8f3f 0x1e543cd47a18622 0x1a423cac5b10b5e 0x1e9631387a38d26) (w 0x1e5621387950f0d 0x13ba3d3c35b08cd 0xd741d647a989a2 0x1e063c0841c8f57)) (q (w 0x199a3d6c451065d 0x1ec634887af8d26 0x13023d9c5870982 0xfa43c047b58276) (w 0x1e3433147818ae6 0x1ee635486168f6f 0x19842fc47bb8cc6 0xc9c3dec17d0c6e)))) (q (q (q (w 0x120c10a82d10f7f 0x12f4188830d0772 0x1ae40ce814f0982 0x1e2c0e2879f030a) (w 0x1a442e586270cce 0x1c3438e828d0b0e 0xddc2ae87790eae 0x147c19e85af06d6)) (q (w 0xdac2d184770b42 0x1e2a3e0c337065e 0xcf43e087c38392 0xcdc197836b0a3e) (w 0x7140cc47c18b42 0xa0c13f81ad030a 0xcf43e080ab0f8b 0xcbc1b585a10a3e))) (q (q (w 0x153c2a88761066e 0xcdc197836b0a32 0x16842d887950f02 0x13ba3c0c5750ae6) (w 0x11da3cac3390f56 0x1e043a647ab86de 0x1f06142827e8f03 0x1dc23e3c1b10a05)) (q (w 0xe243bf47818f02 0xeb23e5c3ad0f93 0xf1419747cd8712 0x91413f43c58782) (w 0x17ba3e8c09d0f9f 0x72410545ef8b9e 0x1f56121827e8fa7 0xdbc23b854f0a31))))) (q (q (q (q (w 0xeb22d1c5a30b42 0x122437147d78762 0x1e5419747d98eae 0x15cc268851906d6) (w 0x9143e247958b42 0x1e543b547db813a 0x1c343ed86d08fbb 0x1e542ba8299051a)) (q (w 0x1de23edc5af0ef2 0x25c3ce47df8b5e 0x1b8a3f1c13b0fc3 0x38416187e585aa) (w 0x139420947e7819e 0x1f9c092808904de 0x1e723f3c7e30df2 0x29c36886f9029a))) (q (q (w 0x9143e28089013a 0x1d5c38e87e70e1a 0x1ac09047c5837a 0x1f0c3e247e78246) (w 0x179c30586170c96 0x10bc2c3868f0ba2 0x15d42ae87db0fbe 0x1d843ee87950b46)) (q (w 0x6ac0cd46178b62 0xc423cac2070416 0x172c09387c38c4e 0x81c34887e7041a) (w 0x6b414281990b0e 0x1f16053828304fe 0x10bc3e287950f15 0x16bc3b0855d0ef2)))) (q (q (q (w 0x27413f47c58b62 0x172c10687c28fb7 0x161c0cc8691040e 0xa0c13f8285035a) (w 0x1f8c08d870d0112 0x1a4606e813b085e 0xa3436887db0e19 0x1a3c2c382850532)) (q (w 0x10bc34885e70ba2 0x1d843bc87570df2 0x1f1438e85b10b5e 0x146c2688551058e) (w 0x1e042d2855d0c2e 0x1cc43b885a30b42 0x14d43b545518b66 0x168e077847a8b43))) (q (q (w 0x1ad22f3c7cb075d 0xeb230bc13b026e 0x5840914691878e 0x1f0e05681248f03) (w 0x15523e2c28d04d5 0x1f2e1ed84210806 0x16023edc2d70615 0x1ee431147dd84be)) (q (w 0xb5c18682bf0fbf 0x58c09147e38276 0x1fae0ca84f08fd3 0x19922b6c56d0ab1) (w 0xb223f6c69f0d42 0x28c09147ef85ea 0x1fce2e8869c8fe3 0x18a4334c66b0cd1)))))) (q (q (q (q (q (w 0x183a3fbc4bf0feb 0x1edc25f45cb8b96 0x1a7c35086248c1f 0x195a3fdc30f0ff3) (w 0x1ffe33187fd8d52 0x1862400c5cd0c39 0x200e2f486198d42 0x1a72400c8010cb9)) (q (w 0x1fdc18748058ffa 0x176433e85f6900f 0xcba2fbc07b02fa 0x1eb2404c4990786) (w 0xefc19747ad888e 0x182e354860a9017 0x188a3d2c7a50b0d 0x8b4160480d8c16))) (q (q (w 0x20462e68610901f 0x17ac409c6930c9d 0x192a40bc413102b 0x206e34788198d52) (w 0xa0a40ec5cb0bd5 0x128c197481f832a 0x208e40c86629043 0x33234fc6a10d3d)) (q (w 0x17342f64825856a 0x17b63cb864a8b9b 0x17ea325c62f064d 0x1ef22e4c17d0b92) (w 0x47a2fdc32704a2 0xbac16447bd8136 0x209e3fa830e85d7 0x48a414c1c90a3d)))) (q (q (q (w 0x1864306482b815a 0x20be268851a905b 0x822418c0ef023d 0x1a8432c4833832a) (w 0x156a41bc64d106b 0x654105483989a2 0xb5c16a86e49077 0x1b7c0698750907b)) (q (w 0x714298851c907f 0xf74210451d86d6 0x1dc2420c4470a63 0x8d416348438a6a) (w 0x90413f484585ca 0x1c02424c09d108f 0x21363b8884b8a72 0x1bfe37f85390ebd))) (q (q (w 0x1b7c3b3848f0ea1 0x21461c98532909f 0x822429c2130621 0x1a4c3414855841a) (w 0x19fa349c61b0d07 0x54408f46a98d52 0x16743fc830c90af 0x183242cc2e30ff3)) (q (w 0x1fcc33f485b8d42 0x1fce070811e8cff 0x217612b825d0591 0x217e18687df0581) (w 0x17c4430c6990b79 0x1bea431c17d0002 0x1a8434048658abe 0x219e1b180148d03))))) (q (q (q (q (w 0x2432c8650df9 0xd0a2dec5bf0b7a 0x16fe1d783ab06a6 0x1b4a434c1e1039d) (w 0xb0a435c28b051a 0x21be186886d8fbe 0x4922e7c5cf0c3d 0x224092461f8152)) (q (w 0x21ce053812490e3 0xeba43ac7b90d39 0x724103487786de 0x21ee037812490f3) (w 0x208243ec28d0dd5 0x21fe23b8821893e 0x107e3d6809f083d 0x81a440c0f308f5))) (q (q (w 0x81a441c1e303ce 0x8c416041ab8356 0x221e1138056910b 0x191e31786990c8d) (w 0x47a31fc6990c7d 0x125c404488982c6 0x222e1b7847e9013 0x1c04109c2130d71)) (q (w 0x223e0c3826e911b 0xeb2448c2910e69 0x110c19748938672 0x22562128421066e) (w 0x225e22483370845 0xeba44cc3e508fd 0x1264197489b867a 0x126624c8476913b)))) (q (q (q (w 0xcba44fc2dd0db5 0x131c09048a18802 0x228e0778124898f 0xcba452c1830455) (w 0xcba453c40306c6 0x1962454c4430892 0x5fc15c485b90b6 0x22b61fe832e9157)) (q (w 0x161a457c4971139 0x65c27848b1886e 0x202e1e1880a9167 0x22d613f81ad0331) (w 0x1a742cf48b78506 0x218431745d18ba2 0x1602317c3270002 0x22e62d5886184c6))) (q (q (w 0x1fa245dc2430505 0xb323f4c12100d6 0x209c25e48bd8486 0x22fe1f28420904f) (w 0x128e251836d08f9 0x11ec460c4050aa9 0xdbc1d448c387be 0x10941aa8420918b)) (q (w 0x834103888c918f 0x23263db84bc911b 0xe2c23d48cb8236 0x23c08d48cd88fe) (w 0x2346121855a919f 0x9fa469c4ed09a9 0x1a842f448d5846e 0x11b442d826c91af))))))) (q (q (q (q (q (q (w 0xb0a42dc3d70462 0x112c21048d99006 0x236e1b984768897 0xc3246ec2e30619) (w 0x3c416447a58f4a 0x11ac2e8865691bf 0x11fc28b82cc8ba3 0x238e1ac801691c3)) (q (w 0x239620988230981 0x1e7432cc8d70cb1 0xcba46bc0dd08de 0x130222ac45908aa) (w 0x34408d44598f6e 0x1d9c2d7876491cf 0x23c218881691d3 0xcf421248eb919e))) (q (q (w 0x23be243846e91db 0x82a478c5510ab1 0xd941d541ab8356 0x11b43ff84bc91e7) (w 0x171c310864091eb 0x146247bc00106ce 0x48a47cc36b0a5a 0x90c2ab48fb82b2)) (q (w 0x38e071812091fb 0x39409048ff82a6 0x28e05188fa9203 0x19420acc1590239) (w 0x207413648119022 0x193c3d784bc9207 0x116622c811a8c9f 0x1ebe04b88170235)))) (q (q (q (w 0x4721d9c3b30981 0x18e4193411d82b6 0x194633586508c73 0x205e336862b11b9) (w 0x2ee09280bb0241 0x132a309c62d0c25 0xb74160490582e6 0x24260af8122920f)) (q (w 0x1072485c4dd0825 0x66413e490d8682 0x244604b811a921f 0x1a222e8c3650ba1) (w 0xc9c2b486370cc2 0x199c40984108ad3 0x2456037827e9227 0xc9a48bc0750aad))) (q (q (w 0x1f1c27a46338c66 0xec447947c789de 0x24661b583aa91e7 0x167224cc36d0931) (w 0x208c25d491b8aba 0x18dc193491d8826 0x156c12d85808c6f 0x191c193425b8aaa)) (q (w 0x1976335865c8c8f 0x9b232bc7970cad 0x205c25e4797812e 0x247e1b88518902f) (w 0xafa050c0a10245 0xba4164492185ae 0x22ce28188b29247 0xcf420e492582fe))))) (q (q (q (q (w 0x22e620288b8924f 0x1e72420c09f1081 0x171400049298262 0x171e2e380008b8b) (w 0x22e0c5c10001 0x17c40be40018b86 0x17c62f9817c8b87 0x5f22f9c5f502f9)) (q (w 0x18040d4417d8bf2 0x17d631883268353 0x1782193c635064d 0x19ac2ee45e18d42) (w 0x178e33585e28bbb 0x17922efc62d0bbd 0x1a6433745e58c5a 0x17f634c85fc8bf3))) (q (q (w 0x17c22e0c69b0b81 0x1a6c2fa45f18d36 0x634680008beb 0x18ca2f9c68d0be5) (w 0x19f419346018d1a 0x176e33085da864f 0x18da2e2c6610b89 0x1884302462d8cc2)) (q (w 0x171e31085c68c0b 0x241a310c13511d5 0xb54186463181ae 0x13e427d87be8c67) (w 0xb240f181cc8c6b 0x17143044637859a 0x161c40d84108c13 0x19ae06781208cc3)))) (q (q (q (w 0x2442337c7a30b11 0xff4460467d81a6 0x155c1ff855a8d1b 0x1a6e2e386708d33) (w 0x13ca350c3d10ab1 0x13de19884f7030e 0x230612280a704fd 0x11ea3e0c22d0f81)) (q (w 0x23ae20880cf07a2 0x1982483c80508d9 0x241c2ce46618122 0x1052483c2dd01ae) (w 0x1fec2ce492b8662 0x24b60f285328ff7 0x244208492f8a42 0x24ce04481229263))) (q (q (w 0x19e2330c2910cc1 0x7760ee852b0c5a 0x13f62f8867509f9 0x151a33ac69b099d) (w 0x1ac23d44e189c2 0xdf447b469b8842 0x241e2478906926b 0x11b249bc63d0669)) (q (w 0x196a49cc0d3091e 0x51c413465b8d06 0x191e32383d89277 0x12be25784b1065d) (w 0x107249ec14d0619 0x14aa49fc42300de 0xcec27746778cee 0x250e268825a9283)))))) (q (q (q (q (q (w 0x108a4a2c4d10a31 0xf6c2aa49478676 0x1fb425e49498ae6 0x1fd425e494b8b3a) (w 0x17fc0c6494d861a 0x13d41ab84f0929f 0x15642d582c886af 0x244e48984bc92a3)) (q (w 0x247a49dc2d51275 0x254e26889450716 0x155a307c60f0235 0x11f24aac575047a) (w 0x1c413f495780e6 0xb9c0e382ca92b3 0x257619d893e92b7 0xc324afc24304f9))) (q (q (w 0x12841974961850a 0xe5c4964963894a 0x702496c5190a42 0x482301c5f30c06) (w 0xfec3e4496582a6 0x113c222832e8f93 0x259e27f84ee888b 0xcba4a0c4ff1281)) (q (w 0x1dfa4b4c45d08ae 0x11da3bfc4010722 0xb5c186447792ae 0x25ae074847a92af) (w 0xb2a4b6c2d7061d 0xa0a4b7c2c700e2 0x25ce05589718482 0x209a4bac2630afd)))) (q (q (q (w 0x71c163497785ae 0xfac2ad49798486 0x25f6046811a92f7 0xb224bfc391065d) (w 0x8f42ac49818486 0x245c2aa49838ae2 0x25062688940922f 0x11da08cc11908d9)) (q (w 0xdbc1d54985925a 0x262619e84ee930f 0xcba4c5c3fb0f55 0xc9419a498d86d6) (w 0x9c2e388f70c7a 0x103c235846d0016 0x2a4298400b8822 0x7960f281ca804f))) (q (q (w 0x86610c85f10c0d 0xc96325863f06cd 0x1eaa303c02d0215 0x24c21ffc40507fe) (w 0xdbc4c2463d8862 0x2e1eb800a9263 0x262a49fc337127d 0x1fb42ce49858802)) (q (w 0x262e2af859c8fdb 0x1e0a3d8c7b10979 0x150c136498f86de 0x18b434485669323) (w 0x26561c588a09327 0x95612a83f31325 0xfce1f480ab0841 0x16622b7c56f0aa9))))) (q (q (q (q (w 0x1e7a12ac59f04aa 0xfa4210499786d6 0xca4196845e9333 0x266e12382cc88bf) (w 0x22b24cec7dd04fd 0x1ff400548ad8716 0x2e25e86631032 0x1f5a4cfc42f0981)) (q (w 0xf8423d49a18662 0x26963eb84c09347 0x26924d3c3eb12d5 0x1bc49349a58cc6) (w 0x26a619e8423124f 0x26ae039806b11d9 0x1f1e27783610f8d 0xcba4b3c33912cd))) (q (q (w 0xf5c20849ad8726 0x26c61eb840e935f 0x1e924d9c36b1099 0xcdc3c349b58abe) (w 0x26de12382c88f0f 0x10524dcc0a7023d 0xb0a4ddc46b106e 0xcdc20e49bd9002)) (q (w 0x2706116827c937f 0x252e24a81451295 0x11b24e1c38f0061 0x121c4bb49c581ae) (w 0x271e240859c92ef 0x2cc1fa82510bed 0x3ec07c81a303b2 0x18ac2f2830d061e)))) (q (q (q (w 0x17ea059c2d50cda 0x68c0ec838507ea 0x108a0ecc0fb01f2 0x125440b43f5889a) (w 0xb8c24a88268bef 0x205e14c870e8bf7 0x25b24e4c1c90599 0x14824e5c4870fee)) (q (w 0x6f410349cd89a2 0xa644a649cf8586 0x3642e3494d887e 0xc34129859c93a3) (w 0x21b44b6425385be 0x145c10542df85ae 0x275606d85c493a7 0x12a625584a9065d))) (q (q (w 0x275e16882930619 0x846107821102f9 0x276616582590599 0x15524edc48911e9) (w 0x13444eec40307f6 0x278604d812493bf 0x1ed24f1c4870975 0x150446947b59046)) (q (w 0x2276200889c93cb 0x21a610488690415 0x13c23f6c55f0fd9 0xe241ba49e78322) (w 0x12f43ff846a93d3 0x11c441b840e8fff 0x146c1c68370881f 0x11924f5c521106f)))))))) (q (q (q (q (q (q (q (w 0x43a231c4630656 0x6d4471446581ce 0x6124f6c05900ba 0x11924f7c2f905ee) (w 0x19408a40818102 0x6c40cd41118222 0x2514268892e88cb 0x8f42b88556925f)) (q (w 0x27ce0c8820493e3 0x27d617382e50309 0x43408781ed0061 0xabc159818493ef) (w 0x27ee19c832e93f3 0x11ea4fec1450dad 0x105c2f349ff9042 0x28062ae8594882f))) (q (q (w 0x280e197840108f5 0x1fe2502c86d061d 0xff44bf4a0785ae 0xeac1a9847f08fa) (w 0xab413f4353875e 0x27a64f483ac92ff 0x1f242114a09875e 0x2a441847c9875a)) (q (w 0x10841aa83409063 0xf942ad4a0b884a 0x280e4668a02941b 0xc44507c20d040d) (w 0x284e0ca82809423 0x13bc27a81b1032d 0x218e27d8862832f 0x48a50ac14d0d91)))) (q (q (q (w 0x1fc0644a178152 0x14840f285189433 0x47e054811e83cb 0xcba50dc36109e5) (w 0xdbc2904a1d8676 0x2886118854a943f 0x23b2511c23104d5 0x1f2619e889b0f92)) (q (w 0x9aa20bc3fb082d 0x21ba512c6230c16 0x16ac4ba486f8516 0x108419d8a028b57) (w 0x10042104975884a 0x3bc43d4a0387ba 0x28a6036827c944f 0xafa515c06f0ab1))) (q (q (w 0xeea117c22f05b2 0x4921ddc5f50c86 0xeaa321c27f00e2 0xe342904a2d878e) (w 0xec37c45218a36 0xf402286ae945f 0x1bb401c86b29463 0x25c2084a339462)) (q (w 0x1bac09c86b0946b 0x3443714a378e56 0xb3251cc71d0df2 0x3bc3de40f181e2) (w 0x155c34c87dc9477 0x19fe33f898a947b 0x26c51fc0ed0249 0xf5c2af89069483))))) (q (q (q (q (w 0x1ec63d88586920f 0x11fa521c8830595 0xd5c19f4a4580ea 0x292626884f4948f) (w 0x1562525c25d058d 0x6b41024a4d80e6 0xbcc4b74a4f8366 0x14be297851a94a3)) (q (w 0x292a521c1c31485 0xed43a04a4b84ae 0x121c24486e4876b 0x29560ae812294a7) (w 0x282a52bc0e1023d 0x3b408f4a5987d2 0x11fc4668372823f 0x187e076861e86e7))) (q (q (w 0x262252dc48711e9 0xcba2c9c9a90b26 0x1b409243dd87ba 0x1b7424a875a94bb) (w 0x193c4d74a5394a6 0x27ae0e489ea8c9f 0x12d2350c55d0d41 0x213a52fc3290656)) (q (w 0x29344db484f94a6 0xf241e5832e949b 0x294e00980c68797 0x11ea3d0c20d0f41) (w 0x121c3784a6181d6 0xd841aa87a894c7 0x299e28084f094cb 0x22ce0bf81c51165)))) (q (q (q (w 0x64427881b70411 0x29a645981850396 0x1982535ca3d04fd 0x60c1814661886e) (w 0xf5c4dd43018602 0x29b610d82068607 0x1b2a537c35d0a05 0x1d92538c42f086e)) (q (w 0x1b4e53886d30862 0x1d3c3a4843f0d8d 0x134c2ad46d38da6 0x1d9651482808e9f) (w 0x282101c1bd0405 0xd7c00a4a2982b6 0x29c60e2820686bf 0x29ce0db81b10411))) (q (q (w 0x29d619483750f09 0x6124bec12912f9 0x29e62698a778322 0x213a53dc06d0591) (w 0x190253ec48108f6 0x53c3794a7f8c0a 0x61230bc6170d5e 0x332540c225044e)) (q (w 0x15741334a83810a 0xb042ce8079045a 0x178430c869f01f2 0x51c4034a8585ba) (w 0x112444e480785aa 0xca41968460913b 0x16ae20285aa88c3 0x20230bc617146d)))))) (q (q (q (q (q (w 0x51c2fd408185da 0x28de227893e8bf7 0x2532526c2471499 0x35c059494d829a) (w 0x57c0b880ae8167 0x42ea8046950f 0x11e23a83748003 0x17563b3812f0dc9)) (q (w 0x2a2634c85810aad 0x11ea545c36f1459 0xcfc3d44a8d8902 0x2a461318184951f) (w 0x1192549c36f06a5 0xa740c2446589d6 0x3844dc4a958546 0x29c1228282952f))) (q (q (w 0x282453a83429533 0x2a464418a9094eb 0x140a54dc1410db5 0xa6a1abc4f106ae) (w 0x26e214dc5f10c2a 0x240230ac0a712b2 0x72c28d490182aa 0xae62da82b892b3)) (q (w 0x14ca54ec2dd1315 0x61254fc51b0a42 0x13d2550c21b043e 0x29c3214a47948e) (w 0x1d444d787488c87 0x2a962dc87609547 0x201649c88050b39 0x211249cc06b0591)))) (q (q (q (w 0x9fa422c183039a 0x90c51e4aa7814a 0x2aae25588a89553 0x1dda556c2350309) (w 0xb22557c77b0abe 0x171a522c0f3148a 0x3ac23e408b8116 0x2ace03582cc9563)) (q (w 0x108421283551141 0x2ade21b89ae956b 0x2ae654f81eb0a35 0x82255dc1b706ad) (w 0x2ac13f4abd831e 0x2b060ca827c957f 0x9fc14081931559 0x11b4350859c9587))) (q (q (w 0x1fb63f684bc8d43 0x9b2562c21f13e5 0x293c0c24ac78462 0xbbc1644ac99496) (w 0x2b360e1896e9597 0x80a567c2a30309 0x2343634203830e 0x23c38246c7812e)) (q (w 0x12ea363c6c70d82 0x2ad423d4705887e 0x2b4e1f28ad1919a 0x2b562d885b50af1) (w 0x25f256bc09704dd 0x1b4210497d81a2 0x2b6e0e481aa95b3 0x23f2297c1c70a5d))))) (q (q (q (q (w 0x2b3a47ecaa90b1a 0x2b76189829d12f2 0xc3256fc4030fb9 0x81a570c28b0266) (w 0x28ac13f4ae39572 0x1b45154ae5848a 0xe661cc85329457 0x12ca2bcc4030af1)) (q (w 0x2b9e087810b005e 0x48a510c3d71441 0x84c3984ae98136 0x2bae0d982288427) (w 0x17402c81b50451 0x1b3409986f48453 0xb1c13982048d9b 0xb8c247880495db))) (q (q (w 0x2bbe1218558900b 0x22aa578c07515b1 0x26f423741838306 0x1f603e80b89157) (w 0x24f205cc6790a55 0x14a42cf493d8532 0x26f60e48ae28a53 0x2a7a571c1950ec9)) (q (w 0x1bc3ea4af3837a 0xeca57acaa911a2 0x65455d43b38876 0xb2255dc8330fd6) (w 0x2be60738af78476 0xd5a004c0090319 0x1ef2539c4f114e6 0x22408d4afb81c2)))) (q (q (q (w 0x2bfe27683ac95fb 0x1f9a580c3eb1101 0x7244b74b0382c2 0x65414289c0960b) (w 0x2c1e0ca88689383 0x299a584c0d90b79 0x2c2e2688a678322 0x147a2f9c5f30ced)) (q (w 0x142c237467786d6 0x20d4350450b8b3e 0x64410446a18d3e 0x273e2e789ce961b) (w 0x12a2587c0930b79 0xd343174b118026 0xe1400c83f9000a 0x46c25e84bf0b3a))) (q (q (w 0x19a434e80fb01f2 0x18743dc85e30b9a 0xb7406884950582 0x374243860e8033) (w 0xfe60f4810a870b 0x15aa589c4891389 0x17f42e143f187e2 0x188c3dc88848ad7)) (q (w 0x1ce602287388bfb 0x15324a5c2dd1295 0x133c1f8c54907e2 0x17242fc868b8d16) (w 0x19c43454b158b86 0x1a2e36386ee8ce3 0x1bbe24380dd0d41 0x291a050c1270141))))))) (q (q (q (q (q (q (w 0x203c3774b1789a2 0x195422046ef81ba 0x7ac28f44418bea 0x4c06541eb83c2) (w 0x1956122897a8197 0x2a0a407c18f0ec9 0x210c3b4497b853e 0x182411947698b42)) (q (w 0xb340f183048467 0x1143a246098592 0x18b41c1859e9633 0x1cf2108c2870422) (w 0x824380473d8076 0x8340c381f71637 0xa2410b831083ef 0x25c4818910842f))) (q (q (w 0x2c76243859c9207 0x1ae258fc21d040d 0x14dc3a04b218072 0xed61da86b89647) (w 0x1cfe29f853d0e7d 0x1de2465c0d31195 0x13ca592c4bd085e 0x121c3274b278a02)) (q (w 0x21ac40b86c09653 0x21ac44886c28d83 0x1b1c04886be902f 0x88455e486b881a) (w 0x19de29686769123 0x19f633e84891191 0x61255ec98d0a31 0x232a179c2f305de)))) (q (q (q (w 0x14fc3a048cb8912 0x2cb602286f89657 0x1dea531ca630df9 0x1d5a597c6e305c6) (w 0x18e2598c6e301a6 0x12462e384930922 0x7ee13881fb0589 0x124e38a80450dd1)) (q (w 0xb7a374c1930ec9 0xb7e06e81f903fa 0x1c1e3a380970e0d 0x16642ce838303b9) (w 0xc444068ad683bb 0x134442647478276 0x121c3bd47658f16 0x2cd600980589667))) (q (q (w 0xef259bc02f0219 0xd1c24286010c8a 0x104420984bd07de 0x17ac3c688130cc6) (w 0x374217879d08b2 0x51c0a786ac87df 0x2cee11e82c89673 0xbc459ec2ed0309)) (q (w 0x115c04380c8967f 0x8c41eb854c88af 0x1dd424387549683 0xbfc0f6810c9687) (w 0x37e06f85c4968b 0x2af6197852d1579 0x6125a3c12f0db5 0x1143784b4983c2))))) (q (q (q (q (w 0x4e43564b4b8e76 0x2cb43a04b4d825e 0x17562ea86fc965b 0x27f65a689fd0d5d) (w 0x1b7a5a6c12f11cd 0x172c0fd4b4f8256 0x7ee2f485eb0c32 0x1be233ec12f0cf9)) (q (w 0x5343984b519642 0x4d43614b538da2 0x53435f4b558276 0x4bc35e4b578276) (w 0x50436b4b59826a 0x1d0a5accb590d7e 0x1b8a362c6c5087e 0x6125adc77b092a))) (q (q (w 0x1e6c25e4b5d844a 0x52c35f4b5f8972 0x9cc1ab4b618272 0x1b440a086e296c7) (w 0x9fc2f48afc96cb 0x1e72542c0d1150a 0xc8a464c4871192 0x213257ec16b044a)) (q (w 0x2cac0f983b1130e 0x23c47588ce96cf 0x198c40c866d0bde 0x12045b386f90982) (w 0x2d9e09a86f891d7 0x21dc42648eb91d6 0x20640f984130662 0x23ac04784bd0cc6)))) (q (q (q (w 0x21de5b386f91656 0x1c5638a88c90e75 0x4d443b8b19008a 0xfba39dc08f0862) (w 0x1de43ab871d0072 0x4d443b873b0736 0x16cc2db808f0862 0x26bc40a879c87df)) (q (w 0x20562688af48e77 0x243a43bc2e712f1 0x2134121881515ba 0x20561f781f30b6e) (w 0x2ab456182e51271 0xb9c52248c9830a 0x1162464c36f1192 0x6144ad80cf0f06))) (q (q (w 0x24c426a88c9053a 0x7cc595884d06de 0xfbc0478431026a 0x121c00543ef902a) (w 0x1d4e3a9876f0eda 0x1dec3ab8b290eed 0x4d440a83ef0edb 0xfbe2d9808f0862)) (q (w 0xa8c0f986e90f15 0x9e450643ef87de 0x13441ab89430f96 0x91455f476f87ca) (w 0xcac201890c8f07 0xfbc3c1874c902b 0x23ae4ee84669193 0x282a40ac8150fb9)))))) (q (q (q (q (q (w 0x205640a855904ea 0x101446d495b87ca 0x156246dc7dd065a 0x1dbc46d8a45848a) (w 0xa9c3a683e512b6 0x1ce2464c3ef1192 0x1b414048db87de 0xa8c3c188da92b7)) (q (w 0x256c48748c99192 0xffc3ee48db8332 0x16dc3b788db148a 0x2ac476476f87ca) (w 0x1f2c0368a0c91b7 0x236c3e5c4d304b6 0x1dbe1f2876f0b6e 0x1f2c57283ff0b01))) (q (q (w 0x60415185b711b6 0x23243a683e50ede 0x2d2a1ffc3ef03e6 0x19b42f784930f3a) (w 0x124e25c884f16be 0x198c3fe81191695 0x12e4427849316be 0x1d1436287148233)) (q (w 0x9fc0448715808a 0xfbc1f487388edf 0x232617c8afc8f97 0x236e14084ed0849) (w 0x124c4adc8c91465 0xcec47544938b6e 0x224212842111b6 0x1dbc11c81850926)))) (q (q (q (w 0x28ca3b7c5b70972 0x5c1e6c3cd00be 0x15643ee832b065a 0xcb41e648db8972) (w 0x108419d88e308ce 0xc7446d8275084a 0x12e43e5876f063e 0xfbc1ff87390162)) (q (w 0x61213ac5b7026a 0x4d4058811912b6 0x22424941198b6e 0x4641e88a0b030a) (w 0x2c40f9890f0472 0x4d41f783ff0e72 0x1f2c40a411984ea 0x1ce42db82750232))) (q (q (w 0x16dc38a411987de 0x46415187cf0112 0x4661ff81350162 0x9d639180dd0eb5) (w 0xeb453787651311 0xf360f9890f067a 0xcf42798a6f0759 0x7cc1e682790f16)) (q (w 0x16dc1f781190e9a 0xffe3e38422879b 0x124e476833d0aa6 0x9fc14085b70332) (w 0xfbc0f9874d079a 0x7cc42641998232 0x29ac26888b6879b 0x2ac15383cd048a))))) (q (q (q (q (w 0x7cc0cc83ef0e9a 0x13ce0f9878a8333 0xfbc2a9c0ab0e99 0x9fc249878a8e2b) (w 0xa8c08c81f30e2a 0x16dc1f7874d0332 0x2a5455f874c8233 0x10920ccc24310ee)) (q (w 0x2ac45d84ed07d2 0x1d342db8a8909a6 0x4641218199108a 0xffa08cc3ef03e6) (w 0x1f1c4934199867a 0x37452d43ff867a 0xfec3d388c50eae 0x23b419e83d10846))) (q (q (w 0x2cac3bd871d0f36 0x1d3409a80b10972 0xf3438a85b707de 0x25ba249c1f30f16) (w 0x1e9c18983a90a2e 0x108c26b83fb108e 0x1d3419e819911da 0x12e42db8b2b0aa6)) (q (w 0x124c08c83ef0162 0x119a08cc1f30f16 0xea6210842506aa 0x28f208cc5b30231) (w 0x46437c43ef96c6 0x25e42698aa88233 0x61417b8b5887f7 0x124e29c86ce88cf)))) (q (q (q (w 0x1b8a2a9c1190da1 0x1c563bd871d0032 0x261a39cc7d10aa5 0x121c08a875700a2) (w 0x69c14d40518902 0x262c2c2858705b6 0x1994333869f0f46 0x92c0428051097a)) (q (w 0x1ddc5578b2116ba 0x2cac3bd871d0ef2 0x59c37489ef0646 0x46439c85b70da2) (w 0x2352028c269060e 0x1ae45ae81a7813a 0x27bc19180510272 0x46436886e902ce))) (q (q (w 0x125416e87ec80a3 0x1de43bb86e3025e 0x1ce4028877b0e3a 0x1460f9884d0b6e) (w 0x10bc3a68af1154d 0x1442a984270ef2 0x4444340518b6e 0x7cc028878a8497)) (q (w 0xa9436840518df2 0x1462d9811900a2 0x4660c981b709e1 0x154c152884900a1) (w 0x1b44218874c80a3 0xec41d683b48537 0x1ba646080508aa7 0x1ce60288155152d))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c557894b0d71 0x1dbe3bc877b0e3a 0x2bc413f47a78b6e 0x1e9c21386d3015a) (w 0x14437485b70972 0x57c30a40ad8e72 0x14451480ad00a2 0xfba18fc31f015b)) (q (w 0xa8c15381f30eca 0x26e21f7c4f3015a 0x29c09146e981de 0x1b4c54b876e8e73) (w 0xa9402884b91056 0xc7c1f780ad054e 0x2b40af8738815b 0x22451f40ad80a2))) (q (q (w 0x11e1c58046854b 0x2be20f8c1f10731 0x54457d42a785da 0xc7e134886a82a3) (w 0x621ccc06d1271 0x13442aa4019825e 0x1dbe0ad87f087df 0x232a3d3c1630fd1)) (q (w 0x51c2fb47c7825e 0x1f2e12082c88bef 0x2b407680ad0632 0x2abc45847cf80a2) (w 0x1fa636887790e9a 0x2b402880ed0241 0x35c4ed40518f9e 0x1462d98050815b)))) (q (q (q (w 0x151a3e1c0710f85 0x1e8c4d8858509b6 0x1a7435188190d52 0x1443b044db87ae) (w 0x23c47340518b72 0x1a8e06b86e48a8f 0x1f3e37c81290dc5 0x2a7a40ac1fd0585)) (q (w 0x10dc367482b83de 0x2a7438e474b8e96 0x1a7c3bb877b0dc6 0x211642784bd0cca) (w 0x1be4368808f0ed9 0x1b4c093884502aa 0x10bc3a6476d8e9a 0x241c36f4845908a))) (q (q (w 0x1d243b187510e32 0x1d0238cc8450ece 0x24c43a4c76b0a76 0x2a7a3b1c4d50eda) (w 0x1b8a173c2e70392 0x151e36886f90a8e 0x27f435a8b4f0de5 0x1b8c54286f88edb)) (q (w 0x1c72422c77b0e3a 0x1b422a3c74d0a8e 0xec3a047cf8f9e 0x21de01d86b890d7) (w 0x662443c21b14e1 0x344160419987fe 0x2a721ffc2dd01a3 0xa8c40748cb891e))))) (q (q (q (q (w 0x235654987568547 0x23c4678929019e 0x1d34217876091b7 0x1cf435a48eb8ef2) (w 0x241e0c388688e7b 0x1c02487c241157d 0x21e43b4405180a2 0xc8a494c321124f)) (q (w 0x1da417381c91572 0x16cc02884d51252 0x24a60e1818485cf 0x144173831d124d) (w 0x63c4fa893885cf 0x1f5612187d512be 0x1f5418983fb1529 0xb9e02882e70b66))) (q (q (w 0xfee0ca824104f9 0xc4c54a81c315d9 0x14417383fb063a 0x4d45b086aa85cf) (w 0x80454f87688627 0x14410d828107f7 0x1f5603684d50b66 0x86c3ea83fb04f9)) (q (w 0xfee26a85b300a2 0x211211cc2391541 0x1be40858313109e 0x270c3e8806b00c6) (w 0x1d242df80a706de 0x9fc11183210b72 0xb9c1fd8239030a 0x87c10d85b30ed2)))) (q (q (q (w 0x8e455f431380a2 0x8e602883fb0626 0x49c3b181670e31 0x1da43a489310ef2) (w 0xc4e26a85b30b72 0x44c0e281f10a35 0x5d41d48a03030a 0x44c0b387148227)) (q (w 0x19c03882370df2 0x1da4321806d00ea 0x49c2dc85b30626 0xb9c15182390646) (w 0x44e11684d500a2 0x5ac0af87150df1 0xc8c093822d0226 0x44e17385b30472))) (q (q (w 0x8e41918abf0625 0x914089c11305ce 0x204c485858482eb 0x1ae446d85eb0f46) (w 0x1be42ae86d10ed6 0x1c743218ae50fa2 0xb9c21787690e92 0x44c11c8323024e)) (q (w 0x1d340ba827f0112 0x5d60ba8abf0ef2 0x12f433685ef0a8d 0x1b4c037806b14fa) (w 0x91413f81710b72 0x44c0ba816b02be 0xb9c11c8323024e 0x44c1228abf0b66)))))) (q (q (q (q (q (w 0x1d5c26d8b1c8227 0x1d4c3bd8aaf0eee 0x16843a489310736 0x1354167842f0ed2) (w 0x1d3408985b30ef2 0x63c5488ae482eb 0x44c18b81750412 0x220c0c2417580a2)) (q (w 0x8240c78abf04b2 0x144089831702ea 0x119c0d3818482eb 0x7c417c86e283e3) (w 0xc6430a86f9025e 0x14415181750226 0x142089c5b90ec2 0x1da2089c11315c6))) (q (q (w 0xa740288acf14e2 0x19ba0bac113063a 0xea20f8c5eb09ba 0x91405585590806) (w 0x5d211cc3e907e6 0x44c18e80511066 0x2d545ab86ea80a3 0x5d60a586b08227)) (q (w 0xa8e12188b51175 0xb9e12080ab116d 0x28609d80a10df1 0x16fa189c0750505) (w 0x1442dd431d86de 0x9e410543218972 0xf44240891284f3 0x1b0a1fdc47f08fa)))) (q (q (q (w 0x594062446782ea 0x10843a644db80fe 0x1baa26ec427085e 0x3843ec4547968e) (w 0xf6c2ac458581de 0x19be0b2810a8c2b 0x1b4e0e482410599 0x11c419887fd1349)) (q (w 0x9144784715881e 0x16fc1b287148e33 0x135449f8abc8e2b 0x1d223a9c3f31082) (w 0x4ec36b431d863a 0x11ea2a3c547028e 0x4ec37a4763894e 0xbd43e546f58e5a))) (q (q (w 0x32443380c48e5b 0x8344e7866c8fab 0x24ec25e82d51067 0x161426e871d0dc6) (w 0x1ac03980ed01c2 0x14443980cf0e62 0xb4c31a45858f16 0x1e2c36987688c6b)) (q (w 0x233c0f88620908b 0x1f6416a894c83e3 0x8c43148678dc6 0x1e742378589000a) (w 0xb442f787fd0f46 0x19b4331866705a6 0xa6406e84bd129a 0x11c42a284e690c7))))) (q (q (q (q (w 0x6f41b28331058a 0xec410383ab075a 0xc44260820d03ee 0x173c3fe86730cd2) (w 0x1a5c34786950c56 0x177c03e44e78b12 0x13043d9866d0ac2 0x171c01a800f077a)) (q (w 0x18e432285d30bb2 0x13e430085f5064e 0x1e7400284e709f6 0x120c242829901ba) (w 0x275c31a400f90c6 0x1e8c3118589127a 0x120c00785eb0f1a 0x219c07b8863090a))) (q (q (w 0x7c43a682390eee 0x1cc425c86d10532 0x1d5c06e853b00a2 0x1c643bb400f8e3a) (w 0x1d242d083d107ae 0x1d243a6871500fb 0x24fc19740f781ba 0x23c20f8c8410f5a)) (q (w 0x23e426a824507d2 0x1d5c00780f703e2 0x161437c876b0f16 0x1da43a485a10e3a) (w 0x1d24549800f8642 0x23aa07bc8450ed2 0x3dc213879b0ea6 0xc8425c87690e92)))) (q (q (q (w 0x109c21088ea81ef 0x243c167896083e3 0x7243a6862b12de 0x12f43b4807d0cda) (w 0x3cc3ab87d911ea 0x7c400780cf01ce 0x3dc25c806b00e6 0xc843c580510e62)) (q (w 0xdbc3c2887e801f 0x1cc00787690e92 0x2d4a007c0f70642 0x144398800f0142) (w 0x1cfc380400f8ef2 0x28603a891480fb 0x3de03880730ab5 0x7c60a7814d0d55))) (q (q (w 0x12ca11cc36908f1 0x51435843218d1a 0x2b4a193cb390db6 0x1f0416044798156) (w 0x139e314861d061a 0x82410581b31251 0x13ee2b9861489f3 0x156a2a2c4430fb9)) (q (w 0x22522b9c24507d2 0x268a2c2c89707ba 0xe3423b45d381de 0x17663498884871b) (w 0x24b218fc31f0d15 0x1856346825b115a 0x1b4231ac0a91331 0x1fe2339c6b90292))))))) (q (q (q (q (q (q (w 0xca345c2e30abe 0x28743be469383d2 0x1c561ba83ae8d2b 0x1d6a38cc8170e05) (w 0x2c8c3b846a38d46 0x4dc09686ac8e7f 0x1d4e06e846c8d5b 0x1cba3bec79d0cb2)) (q (w 0x1ca23d9c75f0276 0x53c35b47c18276 0x1f063e086f0829f 0x1baa3d9c7b30ded) (w 0x4a636d86c30252 0x1ca235ec1330d79 0x5343674817942a 0x1a3425a48458e5e))) (q (q (w 0x218e4a984d1072e 0x219e570808d0f21 0x21fe194832b0965 0x1ad20a7c14f0ebd) (w 0x7c60f886cb0292 0xc823e0c7c10ea1 0xc864a984d1072e 0x96c49683d10ba1)) (q (w 0x254c26885230d1a 0x1cc2291c4810e92 0x1cfc29185d185ae 0x1a3619087488a47) (w 0x1cfc34685b90a45 0x12a419045238eae 0x148c39f894110c6 0x186437745238e92)))) (q (q (q (w 0x148e291877a8d1b 0x19aa35ec12d0d79 0x4dc359466b82a6 0x1d7a359c7250dda) (w 0x4b437946ed908a 0x151e2a3872b0dbe 0x1bbe03f809f018d 0x1cfc3a485a712a5)) (q (w 0x119c39545238a46 0xcec0cb446783e2 0x1f94398475f89a2 0x211636083108fcb) (w 0x1af435f813f0dad 0x218c3a441298252 0x4b439b46bd8e7e 0x8f449448638dca))) (q (q (w 0x2c3211ec2cb0592 0x64459342cb8442 0x22d607389b6912b 0x266a291c5230e39) (w 0x72435e88b50202 0xe2c41441018e7e 0x10044864829872e 0x40429143fd87fa)) (q (w 0x13443af86148203 0x100639f81010e92 0x1af42008aab07e5 0xc84080807c8803) (w 0x4062da873f0802 0x12cc291882900f9 0x21fc39f832107fa 0x50c357407d8202))))) (q (q (q (q (w 0x51c3b041018dae 0x254c39f43218dc6 0x1f63a4807d0b4e 0x18c2080c6ad0201) (w 0x25721fec8cb10ea 0x262a200c4a91556 0x12fa259c2c110ea 0x11bc3fe86630742)) (q (w 0x8b442f45238746 0x6545098283050a 0x185610387008b4f 0xc7e363831f0dcd) (w 0x1ab648b85710309 0x22aa35ec0450e01 0x20044e246c781ae 0x17a441a846c8ebf))) (q (q (w 0x291c0e284d69053 0x14c242fc21d040a 0x59450c45318156 0xfde1fb862e90eb) (w 0x612317c3e711d9 0x92e17c82f70496 0x21fe063877f00c1 0x16245dc10900c1)) (q (w 0xe4c28f48cb8066 0x236e09387e68727 0xbc08680c100c1 0xdc247cc4cb08aa) (w 0x234c1d6490b875a 0x234e0e4820b0a36 0xd6e1ad83551189 0x1ca23ebc7d7097d)))) (q (q (q (w 0x90455948c5935e 0x157c40d88b0921b 0x7243ca481b956e 0xf601e87009227) (w 0x18248ac3d708e1 0x288248bc1e703da 0x196423845d98bb2 0xadc15881848cb3)) (q (w 0x24b6118871c924f 0x1c0a49cc20b0e01 0x1c6249dc6c30122 0x1f4c38046c18d82) (w 0x24f61eb846c8e33 0x1c5e38f83030e2d 0x174e19788210ba5 0x284238fc13310cd))) (q (q (w 0x23c20848218392 0x29fc0e04867886e 0xa41bd893f86ce 0xb043a9847103a6) (w 0x1a142e7865d058a 0x74e06e854d0d0e 0xdee39f84d10e91 0x2c7a2a6c48f0d41)) (q (w 0x4cc4674941838a 0x20864108700919f 0x12f24a5c4ab166d 0x1cc4c1494d890e) (w 0x256e0e18a6c92a7 0xeac1d6836913f5 0x12242374961878a 0x6960d284fc8913)))))) (q (q (q (q (q (w 0x13f62cf850708dd 0x18e6214842d0c71 0x13024ccc06d1391 0x208c4d749a38862) (w 0x1222411c4310982 0xe54086448981ae 0xeb41aa8994872b 0x4b431949a58756)) (q (w 0x276e0078760939f 0x27ee0ca85af0b62 0x2ab40c2825d04fd 0x1ae24fec883031e) (w 0xc840a186f90f02 0x1f2a3c0c6e3025a 0xb1c0388a0393fa 0x2162508c9fd0386))) (q (q (w 0x1cc45268779155e 0xa7412f82a10f9e 0x1b8c3bd8285053e 0x3cc3ab848f108e) (w 0x1dec0c78a11030a 0x1b8c07689fd13f6 0xa0414eca0301ce 0x1462db80508503)) (q (w 0xa0411a829d09f1 0xa7c1548184846b 0xa7411a82828503 0x13e214ec0a7046b) (w 0x8d23e7c23504ee 0x1f3e3e7825d0732 0x9f23c8c7910619 0x4b43cc48478f9e)))) (q (q (q (w 0x61410682e50e62 0x1be41678883040e 0x63c07386e3019e 0x22414e82cd108e) (w 0xa7611a8279046a 0x8d414e8279058d 0x1bc26988d084f3 0xa760e4895f032a)) (q (w 0x9f455681190ed1 0xa7426b81c30412 0x9e40e482350f9e 0x4640ca87688233) (w 0x17a08cc2790392 0x22aa11ac8f91622 0x6f438e827985ae 0x1d5c4bd8795054e))) (q (q (w 0x12a424e80130672 0x252c22a84cb0902 0x88410e8185010a 0xeb41b2877b046a) (w 0x1b8c1e38a2d0b62 0x4cc09686b90da2 0x1c7211ac127026e 0x1d5c54180dd10ba)) (q (w 0x132c254849d0026 0x1b8c042894b08aa 0x1cc40c2812d046a 0x8d609083c70df2) (w 0x9f61c580131195 0x1e66064825700ed 0x1e6405e806d04cd 0xd0c1f788d30602))))) (q (q (q (q (w 0x1641d683751082 0xc063c08730817b 0x72422a8a4b0191 0x1ac1804343932e) (w 0x1e0622a84ca8603 0x1bc223ac47506d2 0x1c1e4d884130e0e 0x2b5c390828d0e25)) (q (w 0x173c37c870d110a 0x1ddc38386530c26 0x21a403981870ab2 0x96413182ed034e) (w 0x16408a80c3059e 0x11543a6836b005e 0xcc421384c3089a 0x28b423a80cf075a))) (q (q (w 0x11d604283c70b6a 0x3fe07f8b350951 0xc040c284750996 0x8d61e3823515d2) (w 0x3d403580650685 0x132c023818501fe 0x1be2023c3c7145a 0x69c38680658f5e)) (q (w 0x1643a680c3030a 0x109c2268455071e 0xcc451680cf008e 0x11e11a83c7075a) (w 0x1c340328b310df1 0x3040c281a71296 0xe3c02c874d0186 0x28b4213844d08aa)))) (q (q (q (w 0x8d41e383ad0662 0x101c05e4065808e 0x12d401988ad080a 0x1dda05ec38b04fa) (w 0xc44311860b158e 0x1ccc18187288183 0x25ec060870c81eb 0x224515871701ea)) (q (w 0x1d34142885d04be 0x4c19b8a83018e 0x14cc05e84a9010a 0x132c240838b030a) (w 0xd942d8804700ca 0xf1c1d68331145a 0x834110821d046a 0x9f445740478446))) (q (q (w 0xda422a84cb093a 0x2ba40234065878e 0x11e516821d00ca 0x19602389b308a9) (w 0x1d5c38e812d05bd 0x1be43bd87310dc6 0x8a40f081e712de 0x132c1c584a90d26)) (q (w 0x2baa05ec5b90e02 0x1fc02c80cd03d2 0x11c05e8a5f0026 0x19426585b90fce) (w 0x2cd2023c5b1078e 0x132c24e88af0d26 0xf1c023836908aa 0x37438e4047945a)))))))) (q (q (q (q (q (q (q (w 0x2d5439540658eae 0x3064e48700817b 0x25f407ac80307fd 0x204456340ff8462) (w 0x78621b80910826 0x886563880d12ad 0x294a114c3a50825 0xd8c450423582ca)) (q (w 0x42a13ec0c50192 0xe64092430181ce 0x1821a1c0ed0607 0x4cc05e406182e2) (w 0x2f608986cb0de6 0xe4a089c8c50e4d 0xa6c3b043638712 0x1cc4597830e8713))) (q (q (w 0xe4e53186f2871f 0x1c021dac3b50ec1 0x72428d43ff9656 0x12d6327875688eb) (w 0x1a4e0d6885d0309 0x10c4383c0910825 0x1c863e683ae8e2f 0x1c7447381630df1)) (q (w 0x1c9e09386e30ec2 0xcba07ac0f511cd 0x150c58e47338e42 0xfa405584248f33) (w 0x1a4c14147cd867a 0x78c1218a2b15ca 0x2bbc0398981117a 0x24340f183988f9f)))) (q (q (q (w 0x211e50787009023 0x228645e81e30d25 0x90c2ab85a511f9 0x20e427687149157) (w 0x6142a788830546 0x228407981ad04be 0x16943ee832d0506 0x90c13f87cf0b1a)) (q (w 0xa8c2768a088a9f 0x2604566897901e6 0x1f3c12f81850a9e 0x90c141827f035a) (w 0x22ac07b89808547 0xa8e121827f0546 0x16fa2a7c06f11a1 0x64c0e687158a2e))) (q (q (w 0x2434055895f053a 0x1f3c1318811030a 0xa7615183990a9e 0x13e40e684d10e29) (w 0x2044131829d04ee 0x153c05587cf121a 0x7363a082a30732 0x9fc14188a11301)) (q (w 0x10bc25e42438486 0xa763b1854684ef 0xa8e11382b30645 0x1b6c375812b0d61) (w 0xe6c39f41018202 0xf0e1e188928257 0x69a151c1710545 0x5b44a541a7853e))))) (q (q (q (q (w 0xe361cb838c89f3 0x782023c173008d 0xc2410841738522 0x8462c1800e83c3) (w 0x17da1cbc92b0759 0x39442b454f8516 0x17de21787b081cb 0x1b9a38ac1770199)) (q (w 0x1fd413b46e790fa 0x204640687c48f9f 0x1ec242bc1f715ad 0x26b41d5487d8522) (w 0x5043f648938f0a 0x148a21fc495087e 0x14cc48f449581a6 0x22865a2810e8fdb))) (q (q (w 0x1c52455c2f51169 0x6dc4f94715802a 0x91c2ad48ad93ce 0x93411948bd87d2) (w 0x93637386fa8467 0x1c34398828d0ef1 0x100e20185808dcf 0x1c7a37dc28d12ad)) (q (w 0x27c26d48c585ae 0x234e3d686ee9197 0x1c8a47cc09f00ed 0xb8e41e86d905c6) (w 0xb12192c3790649 0xf5c11884711002 0x20f6116881e8db3 0x12f247ec5b30ef5)))) (q (q (q (w 0x50c35a490d96a6 0x50e19386df0e56 0x1a6a193c4530841 0x1c42b6469b87ca) (w 0x76c2e146b580e6 0xc340d1859f04a6 0x744301492b861e 0x252e16082bf004a)) (q (w 0xc020ecc34d03b1 0x1f343a7495f80fe 0xeb23a7c24507d2 0x2004442446588ca) (w 0xff611883fc8f9b 0x102a414c8290235 0x25e604380c700de 0x25ee37c812d0dc5))) (q (q (w 0x12f24bec4271299 0xc3c18684bf03b2 0x1e342f086230cc6 0x3da4c0c2d50bd2) (w 0x111c21049ad89a2 0x277456c49b387b6 0x1b7a4eec3db0d32 0xd6c19746df827e)) (q (w 0xd441fb435b930a 0xfde12389c886a3 0x1be24c2c2e51675 0x279e39886b9026e) (w 0xcba4fdc55f1441 0x25aa4fec9df14ca 0x1b42501c3e112c6 0x283e37c8065119e)))))) (q (q (q (q (q (w 0x1e3e4ab878f0f39 0x90a3d0c7a10411 0x2346468807300de 0xfca508c841065d) (w 0x1c5a2c8c7830b22 0x6044524a158662 0xe761ce84be914b 0x6ee27881bb06ad)) (q (w 0x66e0d782110335 0x18ac30988570621 0xd5e415851a835f 0xfba3fac7f512ad) (w 0xcf4399458b8b16 0x206e14c881a8e67 0x295a415c65d08d5 0xdc584485782aa))) (q (q (w 0x3ac4914a198236 0x12e02580b6943b 0x23ba514c1070199 0xa441374a2d86ca) (w 0x14ac302867a9467 0x6c01585090382 0x1a7c07d859f03aa 0xac49f41c18bc2)) (q (w 0xb0c23781d50036 0x178430c883501f6 0xae21b87068037 0x75604282b104cd) (w 0x25c2158c257103d 0x11941044605832a 0x25b432b88ee88cb 0x104c4d084c08caf)))) (q (q (q (w 0x17ac3c688130cc6 0x8a640c82288cf7 0x1dda383c3d703a5 0x121c13c493f9492) (w 0x120c242864a84f3 0x1c8401789ec9343 0x1f9c5ab43c18782 0xafa365c1270d96)) (q (w 0x7d61188a2303ea 0x1dda4f6ca0d0eed 0x244386468d8d1a 0x10dc3ac4a0d8da2) (w 0x104c20a83d70d92 0x28343ec84b48d93 0x23436844b58ec2 0x28fe24d847a8eb3))) (q (q (w 0x1dda2adc55b0eed 0x266c3bb456d8ada 0x291652c87769337 0x1a644db85a510c1) (w 0x218612380f70aae 0x1cc2524c4dd0979 0x1be4096c6e3025a 0x25c11486629497)) (q (w 0x20d434f84fc8453 0x29360448a1289fb 0x1cc2365c6cb0d85 0x4cc3554a0f941e) (w 0x4dc35f46ab8d5e 0xb02355c6ab0292 0x252a357c0dd05ae 0x1afe0d18231050e))))) (q (q (q (q (w 0xe961d283a111c9 0x1dda4a5c08f0862 0x20b4162482f905e 0xf961f28776905b) (w 0x1dda11fc23f0eed 0x15dc3bb45718ae2 0x15d62ba87768aef 0x1dda2abc5570eed)) (q (w 0x15643bb45558aaa 0x134626887768ab3 0x15fa2bec5410af9 0x91c3bb457f8a82) (w 0x135e2a084d6848f 0x1dda2a8c5510eed 0xf7c3bb43db87b6 0xf8e1f1877687bf))) (q (q (w 0x1dda1f5c3eb0eed 0x15042bd43e987d2 0x9262a082488af7 0x1dda122c2450eed) (w 0x150426a48999132 0x230e461877689ab 0x1dda12dc25b0eed 0x250c3bb48f191e2)) (q (w 0x25264a487769287 0x1dda3d4c7a90eed 0x1a643bb48c19182 0x25164a287768d33) (w 0x1dda1f9c3f30eed 0x1e1c3bb495192a2 0x277e4ef87768f0f 0x1dda4d3c9a70eed)))) (q (q (q (w 0x27c43bb492f925e 0x16ae2a085aa93e3 0x1dda4dbc9b70eed 0x2a243bb4a3d947a) (w 0x2966547877694a7 0x2b5252dc541155d 0x260c3bb4a5f8a82 0x22fe45f87769307)) (q (w 0x1dda531cad30eed 0x28ac3bb495592aa 0x1a8635087769457 0x1dda4e6c9cd0eed) (w 0x1f443bb4a659602 0x29ae58587768fa3 0x1fa23b2c7650eed 0xfbc3bb47e98a82))) (q (q (w 0x15ce2b9877687df 0x1dda32ac6550eed 0x1e0c3bb44fb89f6 0x11e623c87768f07) (w 0x1dda07bc0f70eed 0x22d43bb407d80fa 0x8f611e8776916b 0x1dda34ac6950eed)) (q (w 0x1ab43bb46358c6a 0x217e2a0885e8d5b 0x1dda4a9c9530eed 0x7343bb48399072) (w 0x15062a08578839b 0x1dda2a6c54d0eed 0x15bc3bb42438486 0x15e635a87768adf))))))) (q (q (q (q (q (q (w 0x1dda35ac8ab0eed 0x1d3c3bb469b8d36 0x22ae45e87768e9f 0x1dda45ec9850eed) (w 0x27f43bb4985935a 0xfde1fb8776935b 0x1dda4eec9dd0eed 0x16443bb49b39366)) (q (w 0x234646887768b23 0x1dda2c5c58b0eed 0x2c5c3bb49fd9532 0x2186430877694db) (w 0xc3a1bdc37b0eed 0x1f9438e477783a2 0x32e22e80ca94e3 0x1dec38e89770ead))) (q (q (w 0x84e3b082130e62 0x1a2a0bac14d02e9 0x142c161445d851a 0x142e06b848f05ba) (w 0x1a2e07783e712e9 0x285a3afc75f0c61 0x20cc25e4977824e 0x182c5634827904e)) (q (w 0x4bc37b48338c46 0x28a42654a178dc2 0x13e422a4a2988aa 0x29fe1e584ca94fb) (w 0xbfa043c087020e 0x13c3c0410783ce 0x13e00984a9005e 0x17c01781b31451)))) (q (q (q (w 0x31a0f3c01100b2 0x21e0178455010e 0x26f23c0c36d1561 0x17f43194a2989a2) (w 0xd9c28683f09507 0x175c2ed863f0d12 0xf54146828b00f6 0x18cc1bf801d04a2)) (q (w 0x3ec07c89c508de 0x178c32e86830c46 0xb0430e861b0f72 0x7611880d705aa) (w 0x17d42f882db0a51 0xd2400683350c76 0x24135400d8342 0xd5450d400984da))) (q (q (w 0x3e62d986ca80f7 0x44e089814d1545 0x165c218843711d1 0x686256874d01f2) (w 0x7c4128c66b08d9 0x2f43a8872b07ae 0x9420f8c64d106a 0x7c40ba881707ae)) (q (w 0x684089864d106a 0x1204253874d01f2 0x24cc25685b3017a 0x12b42d980bd024e) (w 0x49c52b80bc81f3 0x3e62d980f9095a 0x1caa089c14d0dbd 0x16c436581131536))))) (q (q (q (q (w 0xa7207cc5b301f2 0x19c0874113947e 0x964124414d8592 0x68633f89fa82eb) (w 0x1b8a0f8c7d309ad 0x2c4a056c71d015a 0x1c3453882518f9a 0x18f214ec71d0dc6)) (q (w 0x7c4539435587ae 0xc0a0f8c7010b5e 0x7c40c880ed05e6 0xa3418641f18e02) (w 0x20641c4841287e3 0x1cc4597830f0c46 0x834115816112ca 0x1f9c0928089024e))) (q (q (w 0x6dc19880ed1482 0x135c10484f109ea 0xc3416788de82c3 0x182c32886230d92) (w 0x49c360826f0c22 0x48411d8a410112 0x1cd40768185024a 0x16c0bc41b78e1e)) (q (w 0x40c01983a70402 0x11fc07888df098e 0x238c3f385a3119a 0x49403781911482) (w 0x109c25a403381da 0x182442e82630b2a 0xd0c0938b3f0b6a 0x1b401980ed0322)))) (q (q (q (w 0x3b452087e7024a 0x61c19881b709d6 0x1d82019c1610322 0xe243bd86d10a9e) (w 0x125c501870d0dc6 0x29043988a271102 0x1c841ae832f1412 0x135c01984ef075a)) (q (w 0x61407689d88067 0xcc02dc1c915b6 0x3c605386048067 0x1cc2081c4d714e5) (w 0xb3c305862307e2 0x61c386830304de 0x160c52086c10206 0x266404487e7024e))) (q (q (w 0x1d3401980ed024a 0xc64181403381e2 0xce01987e701da 0x7c4019805b0e7d) (w 0x227c39b405b8e02 0x123c49e40f185c6 0x5863e783f08207 0x29820dbc4750e01)) (q (w 0x38409241f1893a 0x1e7406e86588403 0xc0e1e3890484c7 0x1d3218cc13b0e61) (w 0x2d443804343882a 0x3c4171871286bb 0x49c4fb876c81e3 0x11b63da841085c7)))))) (q (q (q (q (q (w 0xd0a23ac5510aad 0xf4404483310836 0x106422385e68687 0x106e03789be8833) (w 0x28ca1b6c36d08ed 0x15742ac44a78122 0x2d41a880b6895b 0x11144d443518702)) (q (w 0x233c15e87968703 0xc4215ec28b15c2 0x43a263c28b03f2 0x25b2275c96301d2) (w 0x13be16b89570d7e 0x1112278c4d11261 0x13d64d4833d0e42 0x255429788ad0309))) (q (q (w 0x14a62688a290392 0x494037806d1071 0x12ee24084ba8a5f 0x3422a7c0ab0f91) (w 0x110c2f340d185aa 0x20f216ac33d1352 0x242c49744438112 0x16c42818a6f0652)) (q (w 0x24fc3d481b10b6a 0x140e1f1856e8363 0xeb22d1c329125d 0xce41b845d79016) (w 0x134429089cd065e 0x81c49243718362 0x20bc12285331572 0xdc434c832b0a42)))) (q (q (q (w 0xdc62d885b509a2 0xcfa2edc3391319 0xcfe2da894307d2 0x13442ed891f0652) (w 0x178e4a285b10362 0x16d4122823f14d1 0x178c1958699048e 0x24ba2f1c37109a2)) (q (w 0x178c28a85b1065a 0xcfc0d845e786e2 0x168a0d8c5e70b62 0xdc42f185150b62) (w 0xcfc44981b0867f 0xdc42f185150bce 0xcfe1768af68363 0x8f21b8c7b71299))) (q (q (w 0x46438e4515967a 0x161c2b081a48b47 0x127426541a58b12 0x178e2dc87368ac3) (w 0x2b6c52189d90309 0x252419745e78392 0x2912289c52d0a26 0x17c61f48425066e)) (q (w 0x27da2facb2d0e01 0x22e419684cb078e 0x10262c084030812 0x46a302c36f1131) (w 0x7c119460991b2 0x184c488827115ae 0x4c437542338bde 0x18f635586c30d62))))) (q (q (q (q (w 0x15a231fc0dd0c11 0x26222b4c4850906 0x1d9a1b0c9a906c2 0x4d409985e38bc6) (w 0x126445446598dfa 0x18ca24cc3e50d36 0x524429466b827e 0xcbc4d689468293)) (q (w 0x1a6e1f484208cff 0x1aae4598a7712b1 0x2562358c3291165 0x8fc35586b114e6) (w 0xfa445585730ab6 0xca4290852d0b5e 0x148626889490cfe 0x13441f489dd1285))) (q (q (w 0x1de437d871c8ae7 0x19fe3bd87310e1a 0x15cc34d83e90b15 0x2243e445218a42) (w 0x2b5c13785738e9a 0x7e418886230c16 0xc1c373870d03fe 0x23fc37c458b89e6)) (q (w 0x19ce36886730266 0xd34214856703b9 0x1a7c33184bf129a 0xd3624385e90f1a) (w 0x1be22b3c5af0ef5 0x46a34dc4c10452 0x1d82355c26d103a 0x1ac6240849b04ee)))) (q (q (q (w 0x662360c9e91135 0x322364c9a908a6 0x11340b486ef0372 0x71c4b741b980fe) (w 0xe1c2f946df85e2 0x2e2129c0fb04a6 0xdf401181df0b8a 0x11bc07d859f000a)) (q (w 0x1ff42f0869f0236 0x123c31186250f1a 0x123c49a846e8173 0x179434e825283bf) (w 0x123c0ef865f0ffa 0x11bc1bf88f683bf 0x1a742f287fd01f6 0x123c0ef859f0d4e))) (q (q (w 0x83c0228043007e 0x68c10688790e02 0x2cbc05c88dd071e 0x1be428283070ef6) (w 0x1c0207dc7570dc6 0x18bc3b441a3903e 0x29c438f41df8e7e 0x3fc47e420f8e62)) (q (w 0x1c7437186f9041e 0x1dec00c8aa481ff 0x8c437186f90b66 0x3bc07980e90e3a) (w 0x1d3419386e68033 0x17343118911139e 0x25ec068861d0f72 0x3fc36880190e62)))))))))) (q (q (q (q (q (q (w 0x1be4039806b019e 0x8c407486e301de 0x6638680f30e3a 0x2812107c9110e99) (w 0x1c7406781f903fa 0x1cc44bd80f314e2 0x94e38080e901de 0x1c403581f3116d)) (q (w 0x1ae41b7886a864f 0x714103894103d6 0xa0c12f81ad030a 0xc9c380437d84fe) (w 0x1954269855906fa 0x1be4039807100d6 0x224c28c432781de 0x24c41b787ab093e))) (q (q (w 0x13541bec7690e92 0xdf2193c073064e 0x261a1bec4d500e6 0x134c1ad87ab0722) (w 0x1ac4f688bf148a 0x292a1adc07300e2 0x1b8c37c812f154a 0x18240e085e886ff)) (q (w 0xb743a680971222 0x22bc3bd86b90be2 0x1ac067849b1516 0x1b8c079871d0df2) (w 0x1dac29e83270e1a 0x1cc3a487ab0902 0x3a41be837f0ed2 0x22fc47541c181de)))) (q (q (q (w 0x1cc425e84270b6e 0x1d843c689810cc6 0x24441ad874c870f 0x1eac24081c1070e) (w 0xdf41bf87690e92 0x1ac06783270e1a 0x1c7407786f900e6 0x70607486e301e6)) (q (w 0x1de43988a7107e1 0x3a407985790b66 0x1ac0e0881f0e1a 0x1424161432780e2) (w 0xc9c3bd82dd0b36 0x1e3430c869f0c46 0x157438689110bd2 0x77c2ac881f0e9a))) (q (q (w 0x33c4c28771109a 0x1be4039807100d6 0x1b8c079871d01de 0x62193c1c101d2) (w 0x704038806b103e 0x25c0fd89108033 0x18bc386874d0462 0x1c041298b2b00a2)) (q (w 0x1be403580cf0032 0x704079871d01de 0x3bc074837f064e 0x3be08c86368033) (w 0x1d8414881350f61 0x109c227889d0ef2 0x1e6c3d840f38902 0x1d820e0c7790ec2))))) (q (q (q (q (w 0xdfc09a81fb893a 0x1a543a442538df2 0x101419780f30f0e 0x1be436885590aba) (w 0x298c054809f00da 0xfac00c847b119a 0x16dc2e8859c864f 0xdf6036856d0ef6)) (q (w 0xaf41c3c5b70e61 0x19b430985ef0c56 0x1b4256837c857b 0x1a7c15e86f9024a) (w 0x1b4414d84bd0cca 0xfac00c847b0902 0x1c34193874d0e3a 0x643b089e1057b))) (q (q (w 0xeb419c876886fb 0xe844b187411116 0xec437c89111472 0x28e44c08386895b) (w 0x1d8438e84810dc6 0xad44ab87308b37 0x4c06685e1850a 0x258c03f81650ef6)) (q (w 0x1e34311859b0ec6 0x23344b4871d08f6 0x17822f8c3eb0032 0x1dec00980cd0c56) (w 0x258c03f81650cda 0x12b451c84bf0ec6 0x1c7424085f11222 0x1d343b086f912d2)))) (q (q (q (w 0x64466847b064e 0xb5c49545e187d6 0x28643bd85b70e62 0x18ac2f7869f0ec6) (w 0x183c33686651472 0x1be438e8481097e 0x8bc10b817c8be3 0x18b428485270e62)) (q (w 0x1dec21482550b6e 0x188c3318763097a 0x1e342cd86190d3e 0xee425683b70bd2) (w 0x1d0444587710be2 0x25c2f086b90076 0x1d8415e837d0df2 0xfac00c847b0902))) (q (q (w 0x1c34193874d0e3a 0x246c2ac422f8b06 0x3d42f4822d0d3e 0xaf616e809711ce) (w 0x2d4a117c5b5045d 0x1d8400c85b713c2 0x20921bec22f0b6a 0x4ec35c87310026)) (q (w 0x1d844b4807f0272 0x94c4b1849d0da2 0x49c1be86f906fe 0x6423d88cd045e) (w 0x1f742ac422f87d6 0x5ac11a80cd00da 0x21fa1bec01300fe 0x2fc5408185005a)))))) (q (q (q (w 0x2fe0b582af0566 0x1d92256c4030ab1 0xbdc191825b0446 0x2fc13e806d095a) (w 0x5ac03f801306fa 0x1624272800c817f 0x1a7c3d184a70826 0x158c2b286131032)) (q (w 0x198c33286670452 0xa4413b85f70cda 0x1be404b848104a6 0xdc4e88936801b) (w 0x206442189110826 0x19b4331888b0bde 0x4e401d8b250e82 0x3436880bf0d72))) (q (q (w 0x12844b1877b068a 0x11ec24088cd0ec6 0x1de438e83eb0032 0x1d843a686f9012e) (w 0x9da05fc32711d6 0x1b8c1bf88e70f6e 0x11ec2408761017e 0x1de438e83eb0032)) (w 0xc9c3a686f9012e 0xdfc15e877a817f 0x120424e8a3f0dc6 0xb5c6f90e3a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,351306060776161286),(4,767611684168065468537604784168),(5,19109802627395240610011181250073182240),(6,300846003179424452734014274797780869767193),(7,136354878382177),(12,1794203),(13,4649849668905177246855952763819621033412083729),(14,20605366639579089140998808677160058909),(19,118761685950623),(21,12618117929805699014681),(25,5111739213103539936220236450357363),(30,11677589521),(35,1013423727491358865),(37,5679292590952196048860084468629521),(39,68007981018575742002372745),(40,1581239),(45,69823362131476081516896302),(48,62871263855890825760309384),(50,119859249930267),(61,127008157278374),(62,995415378846400626),(64,990894734506721437),(67,557121380504172481232485064840),(69,1841989291702673418),(80,14161477815),(81,118208171548817),(86,56220806433130451544195104),(89,874013476387037888069861900317),(92,6510962999821899348598452620861466),(93,119307683184793),(94,1008911880251703329),(95,614085967411990236861800792119),(96,1058448728715903022),(101,75263048690874751508447377),(104,11584848044704326213661),(111,1824007880823758854),(113,102815075917981),(114,986375740105891990),(119,1053945129424273562),(120,1135012671697158205),(121,4482954805736384879585376652746777),(122,37781108803955435071840278),(123,15167873138),(124,1139532211961094177),(125,5111749117832042038499274700095514),(127,56220880485832316321742873),(128,864778000343892001),(129,104576695600647841765367834),(131,9298023808194401697969),(136,990895282853224588),(137,76472638710391065552306209),(140,12550856879),(142,869282149592932502),(143,118210050654367),(148,864778000343957537),(149,1917007),(150,105563585519647),(161,1008911880117420065),(164,11806208971939372015633),(166,8117414171977224265882),(167,8634085111984552419361),(168,10671595673),(172,716157013416132753),(176,299610809352780439751368302624),(181,37389020336254378620010043181531586615),(185,36574249186331140179812377),(186,851282596369686643),(190,222104838832168),(193,1116998273120706712),(203,1040455772025569454),(204,1117019716349255887),(205,1035919732711039073),(208,2535600816705977789725482202652727),(209,1040432131183132718),(210,7626485627222915987498670978637868),(211,12282405017),(212,125732122414916735919767560),(213,11745444009),(215,130869429999517199419834399),(216,1058472921126355058),(219,1062978719843835950),(220,8302003200008452776086),(221,1117019716349010086),(224,74961665642062951920107552),(230,102816619053134),(233,19109802617489906538005272892369387551),(234,75264635128894884081279129),(236,47189460052425859396275059923991371802),(238,940872213068874023329333911624),(239,128657559052438),(240,517249968773450285720801619279105248075823),(242,1058470170803519662),(243,68009751960053862743875729),(245,129206173704365),(248,1013430326775996573),(250,6369444173129812637842476311650351),(251,401447),(253,121510732996704),(256,10671595670),(257,96768767647783),(263,10552501410720838311962),(264,126456119107681),(265,5111721883151362353668158055112736),(267,11806208971389213605905),(268,1918682085339255078928),(272,309519768837001462063827255318),(279,1121516716222234738),(281,71946777681972486200700469567958466566),(282,65289410557456870878118033),(284,8117553796213210980506),(286,6936818041063652671602),(287,12148170866),(289,842273745968218226),(290,12282388594),(291,12550824050),(292,837769598330101875),(293,58337644386327982200987788),(294,9150449851754554531870),(296,2332717292293651395036583345496090),(298,7707625170669437038695704552898632),(305,27506087995559712257204246),(314,9298140900131283918875),(315,12987052816778924843040),(316,309514329630111447007919161370),(318,66800678634040638034854036),(320,101717107900569),(333,117657945514073),(334,3894683212607615577444049119494170),(337,869298093518168209),(338,12550660119),(339,12550840477),(344,8523229028602338467990),(348,8301899626014659903640),(357,127005338443921),(362,127008694264015),(367,37782289463144991374442527),(369,554663636046912403246366720033),(371,1035946124346056878),(373,1139516821147631770),(377,139100906021032),(384,6936818032816577216652),(385,8302025743848468324497),(393,116010759012502),(396,105559626096671),(398,129208053096662),(399,963870386419859479),(400,123155771826209),(402,32039633637626512138633226),(403,120410952581175),(415,102816485187738),(417,188030649950359),(422,506387850568303558014626139855896233541664),(424,46524866334467124885236264016132784134),(425,120410416431258),(426,103367400765086945107173401),(427,1135036313881780394),(429,1035948325248131186),(430,11678236816),(431,114910240571529),(432,1040455773166624969),(433,129206643695786),(438,129207382008013),(440,10588994101595125514272),(441,1053962723422486682),(445,15235399794),(447,10604478497),(448,1121523315238363340),(450,309514329630138465305336471574),(451,2039872),(452,123159664853081),(454,15906595021),(455,11807051219843796041760),(457,9298167939323516395550),(458,66498631741153310279942292),(459,12618509808945118986262),(460,12617998487),(462,12986944727638216368160),(466,3579064714900919287830),(468,74961665925842512922214550),(473,12987052816778052313120),(474,123159127916625),(477,3542153209056389070920),(480,7637875372410832879761),(481,127008694198473),(482,116562259992721),(485,123709286916241),(486,1916975),(493,118211795902578),(494,118211661627592),(495,120410819158130),(497,14295916658),(498,120410953375858),(500,14430134386),(501,14698569842),(503,1099007517198532722),(504,11806461178467179749408),(505,118761685704818),(506,1013428126947156118),(507,1058448728514576498),(508,56826044448500371395133588),(509,542278793642921171429886263318),(510,37783396492986988307603485),(511,1687726),(512,1040455223813529757),(513,1135043461982658740),(516,41875712511465184575728044720910475418),(519,27506309415048039130251290),(523,119311441748175),(524,977399330532171927),(525,972895730905194647),(527,968389382297403545),(543,37783396492990286909382681),(544,36271058496239748084465688),(545,1040432130980995095),(546,136903762043084),(549,1121520016703504534),(554,123709622419609),(555,75263491412736369298186390),(556,29319698112917294823981078),(558,309521584070553915114050027549),(559,1117015867454570701),(560,1008925627905581208),(561,1117015867454570648),(562,8597119600882812846255),(563,1008911879848984609),(566,240186967199498103152007438358),(570,9335070428624218636394),(571,14765744330),(572,986406528176308338),(580,12765583798203610259485),(584,3579087224649363308550),(585,128653061382168),(586,29319845736435318991872029),(588,8670983145520625279090),(593,1139539913039519898),(595,11437526309087280939033),(596,123709890822301),(598,76171477198178777885458546),(599,139103053611165),(601,309521584070553912365539541018),(602,4543799548086983461991036320669728),(605,1585388571379564624),(611,11806208971389616259097),(616,129208120270962),(618,15436898419),(619,15705333875),(621,6789108968389319205000),(622,945838393240854617),(624,13651113095330674655303),(627,1059731987518848873676346228762),(629,8080574727575089422484),(631,53175488817531951890326901203159859232),(632,9298217486070337626226),(633,1884207),(634,136904701567183),(635,127000640020519),(636,8301958157414907936913),(637,1139528917520367730),(638,126035128862779262621941786),(641,136904366006386),(645,940939013525403961419945697309),(649,76473302905780356982857842),(650,56523739202121217682391154),(654,8670987641972487217325),(656,1058472920454709362),(657,3579082731498452025370),(660,1058472918575865970),(663,1058472916696645746),(664,118761685950647),(672,1135043461982658675),(674,76171477324287816272371897),(675,1008911880251736097),(678,1032495794575179479080858001434),(679,127008023109815),(680,1139545409791606890),(681,108861315620945),(682,134155586912370),(683,134155586650226),(684,134154512908402),(685,124258908258418),(688,8302021240248908120221),(691,2039932),(692,307044495029292585181373857844),(693,162181455118376),(694,1139547609016713330),(695,1121520566325100658),(696,136905640812658),(697,127007485247511),(698,139104664068210),(699,134704470073458),(700,139104932290674),(701,1135043461982355571),(702,1117027411990839411),(703,1135041810500321395),(706,1013428127551553686),(709,74961038587844394049863711),(712,136903627563122),(713,9187519004480523329721),(720,1884267),(721,12282355770),(723,4685689757393953241241532473016346),(725,134705007009907),(734,26105430022),(735,126458200187082),(736,26373865478),(737,213308745809960),(738,27179171846),(739,27447607302),(740,224853617901608),(741,3449143),(742,3514655),(743,3547451),(744,105561505374267),(745,1139531115939823775),(746,9298167906338033598497),(747,123709286899910),(748,287236849089221411937397956634),(749,8671010162719537586375),(750,3514649),(751,3547417),(753,138546787385408),(754,3547421),(755,129205167055002),(758,2810177),(759,3547423),(762,13825851550),(763,36574286124867380379582496),(764,3187043),(765,4612122915974116933661),(766,11843327642267988451354),(768,218258695880776),(769,32038452888361113923944458),(770,8670956121173276180594),(771,56825896815999337094086801),(773,3383607),(775,29319845686869884500394006),(777,3547447),(778,11812552750),(779,1008911880251637793),(780,3416379),(783,14429937823),(784,3579060201952221806617),(789,3547457),(790,222656742391880),(792,11585118278274758623261),(793,11806208973589243494429),(794,118761685508210),(795,1053945129088696474),(796,1837521980254511180),(798,864778000075456545),(799,27505276271257128777539606),(801,12349530271),(803,4206245004558790656072),(805,213310893555784),(807,284755528881373903497283764246),(808,3514711),(810,124259512279154),(811,2535541388329872973888874172645402),(812,1134993975837728793),(813,3039579),(814,3514715),(816,4464634531228745654297),(820,3514721),(821,11806208973589243469849),(823,56825306493165181198278796),(824,8276139231400080858977336694308914),(825,842259452182143009),(826,477437642238148614),(827,1139539912234213546),(829,86748064946293707244830742),(830,29319808829440772280672285),(831,96723363845181756778397728),(832,3416435),(833,3449203),(837,1040451924875534486),(838,1032479775902164654429017956383),(840,123708951281809),(841,842274846687944858),(844,124259109585010),(845,391218372112324635751839359008),(847,3416445),(848,1032495794575179479632694444058),(849,9298140883638609731611),(852,3383667),(853,16926990841650492131721238),(854,1121520563573293170),(855,94905288935630121780789279),(856,106394807174004586700267552),(857,7600923336367873310753),(858,139100771557490),(862,11677589535),(863,52174531574125303540517569615538561070),(864,8634116677871190270150),(866,9150512885652569923662),(867,27808651491857247890653213),(868,1040455773166624921),(869,1008911879848075288),(870,8486213926217247629345),(873,1058448729051619482),(876,284753715308100463677694885914),(879,129205167038621),(883,136352328237113),(884,120408805474463),(886,8634085138375918829601),(887,7969961801733878521992),(890,8486367051903113371681),(893,96718677800160054364004384),(895,128657894260832),(898,12987052816778924785689),(899,19109802617489906722472713629464903711),(906,304928893974004401313958241800725153874064),(907,12618009843414642122777),(908,129205166981166),(911,2398346975798534291481),(915,86445317383416489725132822),(918,1139513522344140954),(921,1040449725651345608),(924,12282232991),(925,284753715345052498618726211606),(926,1008919575893114911),(927,1917134),(931,240186664156269352916145717279),(932,1884366),(933,8634040080387332194393),(935,1053960524197716082),(937,12765561280206010277919),(940,83566574952471),(943,37782326473739374294351901),(945,1139531116342124698),(946,15235137650),(948,1917158),(950,1008893188419747873),(951,118210453299353),(955,11806208974138261200928),(958,27808651527885493341773846),(959,14832836817),(960,8670960626971792859293),(961,118209849516146),(962,13893189833),(964,1425511),(965,1884334),(966,3383583),(967,309512515282083774287235506198),(968,19647258430245742634549270),(969,118761685926041),(970,126456052441258),(971,11437373169657520209951),(972,940872213031940002235445379123),(973,136354475475033),(974,10551947470165694996502),(975,113813212446865),(976,15975668589031089176608),(977,3449209),(978,36574286084320138514333728),(979,15101075615),(982,119311441690777),(983,26599578080272879938953242),(984,36574286124867380446691360),(985,8634085138376321482785),(987,2892063),(988,3383611),(989,2892091),(990,87971601793177),(991,3099395317540793450536),(992,8265123235304366096417),(993,118209782374559),(994,11437526296992653131814),(995,3579078226246335963158),(996,127008023109782),(997,103366643867802),(1000,101167351930994),(1002,55616786528941771532173456),(1003,12987440181872551493664),(1004,119857237205085),(1005,11806479192865622130736),(1006,1135043461982617785),(1007,2629947),(1008,86441553801713007995387935),(1009,309514328670813196232205615135),(1010,105563585749051),(1011,1310879),(1012,113648325319798657569939512),(1013,1044962122311065775),(1014,76170997623369657875005612),(1015,1139513522008596634),(1016,118208238706841),(1017,87971601817750),(1018,13023964301730452537376),(1019,1445708812874547232),(1020,37783211921949166198521888),(1021,37783211921949166198456352),(1022,3383643),(1023,29319845736440270149992480),(1024,2842939),(1025,2580767),(1026,37783211917454912755327005),(1027,29319845686888028321480733),(1028,1013431426891784399),(1029,123709286916303),(1030,2629943),(1031,101167352111273),(1032,11843354666614263267366),(1033,3449175),(1034,1414163272302977050),(1036,3383639),(1037,309521584070549423609721593878),(1039,1040432131183337622),(1040,96722736381093845670412320),(1041,284755528844462396549617623062),(1043,3549661868815204458824508392079386),(1044,27808651527870649867649046),(1045,1932094823784398922),(1046,1400651923061030938),(1048,120410952958111),(1049,11843327641718031310870),(1050,3416411),(1051,8670987648019868508330),(1053,127005875364010),(1055,8265123215508995563547),(1056,14430150809),(1057,1917031),(1058,96723215973969593341706272),(1059,11408908334),(1060,102816686727321),(1061,1425515),(1062,1917102),(1063,1135030266030686301),(1064,138554371612844),(1066,11745411121),(1067,118210453299357),(1068,37783211921949165929889821),(1069,2332704912893443004169322554933270),(1070,102816753819802),(1071,571992983282041853086264336499),(1072,136354609979506),(1073,9298023790048297885727),(1074,9298275992726473170974),(1075,12618117929806504124441),(1076,128655344132262),(1078,1445688469694529562),(1079,160950341171357176943631089689),(1080,10671570967),(1081,12282224794),(1082,7969822188495894134929),(1083,9664323615),(1084,129205167063215),(1085,14161272986),(1086,299616551934913580619228512281),(1087,4482848325663525781442146834940040),(1088,120960977617083),(1089,12685009069),(1090,11585073225236054728730),(1091,129205569708205),(1092,1013416029702013078),(1093,1058466323049865370),(1094,93468152569905),(1095,1396207697464320022),(1096,100617059377297),(1097,130306356666570),(1098,1121523314097250473),(1099,1013428127551529110),(1100,986406529451376754),(1104,5111711971772808855189187672096916),(1105,14698143894),(1106,105565264421008),(1107,134704738697353),(1108,123709622509772),(1109,124259243876466),(1111,123709890977992),(1112,13872496542762007986201),(1114,103366643654770),(1115,1035928531555958934),(1116,136355885326525),(1117,547232368480420023590592848008),(1118,869297544567668850),(1120,101167351980146),(1121,1017933926604423282),(1122,37781330205429360616488985),(1123,118211594494102),(1124,869295894763380881),(1125,7932928700348474990728),(1126,120410617782426),(1127,10551929459065653248025),(1128,124257364795506),(1129,7933018773990558343304),(1130,129206509060186),(1131,27808651491856696322809878),(1133,1302561),(1134,11806479192865420607517),(1136,71032767710572707816292506),(1138,29319698144468883111936022),(1141,136354475982937),(1142,1040449725517127830),(1143,12765709902292852490266),(1144,9334998371030180708458),(1145,13892198475),(1146,29319845736440270149648410),(1147,3911061066183834943494),(1148,7933045805483725889684),(1149,87421443293329),(1150,1581180),(1152,120409476554909),(1153,26296202859679909463449626),(1155,128655344132135),(1156,106113543618705),(1158,12987372602589373497432),(1159,118210050850999),(1160,10551929453568162258970),(1161,1058472368820109487),(1162,12765664862997775466522),(1163,7674696810111240904840),(1164,129206576603341),(1166,29319845722928921377816598),(1168,11585118263981107462186),(1169,869297544366366874),(1171,136901614207129),(1172,842272098110234792),(1174,102262299353139),(1176,1135036313882026191),(1178,4021867632515170254854),(1180,11409866798),(1181,7084369463005371957271),(1182,12765664863547799822362),(1184,129204361732241),(1189,3579060206900091281433),(1190,12987070831177367224352),(1191,14905428604010761609222),(1192,76472712497364612953620594),(1193,1121499123700424818),(1195,11806479192865622130720),(1197,106115422871725),(1198,127008090284233),(1199,6936818032816577257612),(1200,1040451924674601105),(1201,121510733349021),(1202,87421711761553),(1203,1121523315976560841),(1204,136903761952921),(1205,120960977617053),(1206,11806479192865622065184),(1207,12617998506),(1208,102816619479190),(1209,118210050842790),(1210,8523382168583801094294),(1211,14429708321),(1212,604181238061297173290005241992),(1213,86871888109601),(1214,12987485177736650776608),(1215,1121496924475826326),(1217,1121511768487010418),(1218,129208119681138),(1219,129207314809039),(1221,14020088512500852293692),(1223,129207314800721),(1224,93696068076206599713513494),(1225,36272091640008665385730100),(1226,121510599155912),(1227,129206509478033),(1229,102815746965618),(1230,76171477324280667164786838),(1231,12987052816778589241376),(1232,1747449987975569480),(1233,12986944724889504055321),(1234,121510599196879),(1235,120960977182834),(1236,127008090284239),(1237,127008023109787),(1238,1058472920589369458),(1239,12618090910408166268950),(1240,12618090910408166268998),(1241,968391028141899890),(1242,309521584070535900715876286496),(1243,103366643630194),(1244,100616052662426),(1245,27808651550416138681237526),(1246,1135036313881764015),(1248,1040432130981044275),(1249,111611974123661),(1251,1711489362825216060),(1252,1058448728716075162),(1253,309514329630138468605683433504),(1254,1058472919582457970),(1257,1058470720626352294),(1258,1824007878944710662),(1259,11806208973589042167833),(1260,102816485294234),(1261,136354878718135),(1263,1058472920589443186),(1264,10671571097),(1265,12987070831177367224400),(1266,124807925784691),(1267,105563720646689),(1269,8670987648019868377263),(1270,1017933926738837618),(1271,106115557032093),(1272,1121520564580032626),(1273,1040428282691272873),(1274,106115557187752),(1275,66498447071048940483936400),(1276,106115288629401),(1278,100616455315570),(1279,1139531116342476954),(1280,1121523865061097589),(1282,19647258443765338347929626),(1283,37783211921949166131413024),(1284,128657491878086),(1285,1035946125889749142),(1286,100065759387671),(1287,86446239747655516996960343),(1288,118211191832729),(1289,1040432681274695830),(1290,12618469216075332902937),(1291,8633787881006215995425),(1294,986394433817034909),(1295,1058470171944542378),(1296,111829918476942290041921591),(1297,11437499272096421175334),(1298,1445686270402904102),(1301,16375799922),(1302,12766061198457352970266),(1303,10603847697),(1304,86871082917935),(1306,12617969311018801094687),(1307,136903627759817),(1308,102265185861659),(1309,120407261962393),(1310,9298276030114432434290),(1311,1139534415481421978),(1313,102816082665626),(1315,1040455773099507878),(1316,106393220434204796455190560),(1317,105563720744993),(1318,1040432681274695703),(1319,101716571013289),(1320,139100771688618),(1321,9298276030114096889970),(1322,123705729687702),(1324,71032952232058840738758770),(1325,138546586230899),(1326,12013789338),(1327,134705275633779),(1330,120960977428594),(1331,1121523315976298665),(1333,9187537021625127215218),(1334,8671010163818981802098),(1336,105565599793213),(1337,1117019716348928166),(1338,1053968771273375951),(1340,8634098642579275219111),(1341,103366643630231),(1342,68010083947400695183999121),(1343,8302025743848803926161),(1344,106114953126033),(1345,2332638054761113460441623981957146),(1347,7896075758342134489233),(1349,1058469622188728465),(1350,120410617364573),(1353,129207314800794),(1359,1135036313881641130),(1360,106114953126063),(1362,1581152),(1365,1013431426757615773),(1368,990912328102273181),(1370,995413729243398294),(1373,1117019716348993711),(1374,9335110971468507898056),(1376,1040432681274720431),(1378,1040437628540108969),(1379,11437499272096421175318),(1380,842274846889312426),(1381,1139513522210095258),(1382,103366643802285),(1384,986406529988247702),(1389,129205167055017),(1391,1135043461982658745),(1392,11806208974138932191257),(1393,127005942538415),(1395,41875225666782005104206695762565955729),(1396,10738720921),(1400,14497276083),(1401,1135036313881641003),(1407,1040456322452676775),(1409,15100797073),(1410,129205234262191),(1411,1053969318881452207),(1414,127005405601961),(1415,1751930493697449994),(1418,61479310120983581885907971940762877992),(1421,11812519982),(1425,1687659),(1429,1687599),(1430,13825720367),(1431,138548934615101),(1432,119857236664347),(1433,138544975421531),(1435,66498483964537087903039633),(1440,111829881506892948957519927),(1441,9298212975316300472413),(1444,98967926169768),(1446,10551974491763392094230),(1448,10604380207),(1449,105563317608481),(1453,138548934877277),(1458,85772108308513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571455,get4 s2571455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c416b87630ef5 0x2fc398813b02c2 0x120437c816b0ec2 0x1c741f5801908f6) (w 0x2fe3bc83270e9a 0x19fc0b0876314e1 0x19b4315870d0e62 0x4920b5c77904ee)) (q (w 0x233425b84051456 0x24041f5801908f6 0x11ec240816b0b66 0x2fc3a683eb0032) (w 0x8bc38683270ec2 0x49c3f380be8453 0x126c190822884a7 0xfac00c847b0ec6))) (q (q (w 0x4fc51d86d084b7 0x2d4a09fc1270dc6 0x4fc24e87610f7a 0x641f5847b024e) (w 0x24c4595413f8e62 0x9de3808765109a 0x1574092806d0ab1 0x1dec16b813f0ff2)) (q (w 0x120439886e704b6 0x1c741f5801908f6 0x8a209fc0bf04d2 0x2fc09f82530f4e) (w 0x222c3b440bf84d2 0x9dc1bd8ac1027f 0xfac00c82450caa 0x1c3411780be8453)))) (q (q (q (w 0x8a41428a06817f 0x144398871d0ef6 0xfac12285590aba 0xa1456087648453) (w 0x1de43b0800f0bee 0x1204114856d0936 0x11e43a6865508f6 0x9142ac855d0032)) (q (w 0x7ea114c3eb017e 0x1ba437c8a4b0276 0x1443988229024e 0xfac00c847b017e) (w 0x91c470855a817f 0x7ee00c83eb017e 0x18dc4cd88951251 0x101419783391306))) (q (q (w 0xdcc466847b0ab2 0xfac2ad81fb09a6 0x8a600c80bf048e 0x11ec11488b91169) (w 0x2fc12380190ab2 0x254425b422987d6 0x156420288cd0452 0x6423d80bf048e)) (q (w 0xcbc1b983c307d6 0x156c2698559080a 0x91c0fd88cd08f6 0x2fe00c83eb017e) (w 0x4ec3a6894b0da1 0x169c3a441fb8ec2 0x1c741bf8a711472 0x3a114c0510e62))))) (q (q (q (q (w 0xab4140876110be 0x129413e849d04e6 0x19c05f81651142 0x1d8c11b805100da) (w 0x8a443b80750032 0x17d437c874100da 0x8a60368019024a 0x1ae43a08125145d)) (q (w 0x3d4371422f8032 0x3d2129c12702ca 0x13ac12dc6e306fe 0x8b412980c50026) (w 0x94e37c806d00ce 0x120413e817102d5 0x11ec065837f0ec2 0x27fc3b185b1119a))) (q (q (w 0x1be404b82530ef6 0x19c00c822f11f6 0x1c3438e807500da 0x2fc124825702ea) (w 0x1de2065c74d0452 0x28fc3b041718b6e 0x19a434787050fd2 0x9b41cf86110c16)) (q (w 0x16dc3bc829102e6 0x1d0438e847b0902 0x24320b9c6d10e9a 0x1b8c24e87610712) (w 0x19a431184810cd6 0x9b4308860b08f6 0x28340b987310516 0x1d411680190e1a)))) (q (q (q (w 0x1b443a680bf0e3a 0x274c52340cb8196 0x4ac3a4819508fe 0x32c03a80190e82) (w 0x11452e86f88197 0x1d0400c80cb0e02 0x32c4ba8a0a8197 0x32e03a806d0032)) (q (w 0x1d400c806d15a1 0x6403a813e82e7 0x6542c781ba82eb 0x21340ddca130fd6) (w 0x16cc53842299116 0x59c13e422f8ec6 0x23ac3bc800d0da2 0x258c24e89670ec2))) (q (q (w 0x96c37c400d8e9a 0x1cc409d816a84a7 0x127400689670ec2 0x233438e825312c6) (w 0x1be404b847b0902 0x363a682290e1a 0x28e439886e70f21 0x16bc2d9822f0226)) (q (w 0x25c006877b0ec6 0x92412b81250df2 0x8b40ba82290e1a 0x222c26b806d00ce) (w 0x2fc03a80190196 0x2132006c1730e9a 0x5ae00c80cb9116 0x6143b4821f1619)))))) (q (q (q (q (q (w 0x3411d816b12b6 0x5ce03a80191116 0x1d3435881af0cd9 0x16bc46387790dce) (w 0x1cc438689ff0226 0xcdc20f41758df2 0x1d840e087b111d6 0x117437181f112c6)) (q (w 0x120400c88cd017e 0x70614685831102 0xdfc09d81f10ec1 0x296c0e041f18df2) (w 0x1da20e0c77b017e 0x5d40e0877914ce 0x8ec3868881030a 0x2fc120888b09ae))) (q (q (w 0x1b400c812503e2 0x1d400681730e62 0x213400c800d1486 0x5ce00c80751116) (w 0x5cc1b985e707fd 0x1d600c8075001a 0x5d6095853f0181 0xdfc09d8a1d0e61)) (q (w 0x24c442141c18df2 0x87e05f876b09aa 0x23aa114c01906a5 0xcbc19889670bae) (w 0xf441f08a35082a 0x8be1b4874d012e 0x1f5a124c8090759 0x19a412487610382)))) (q (q (q (w 0x150c13841c18902 0x182c34f80070b3a 0x12431186250002 0x1194106822b061e) (w 0x16dc2ca801f0e62 0xdfc53389271222 0x265447583890ef6 0x104c4ff8963115e)) (q (w 0xcc419c83a7082a 0x8bc44084810382 0x16c37c80970452 0xb2426b81c3059e) (w 0x640f989c9059a 0x1c341cd874d017e 0x603a86510b9a 0xcbc20280750c6e))) (q (q (w 0x22041b783690032 0xce412488ea803f 0x1944209801f12ce 0x1d3438686f9012e) (w 0x220405f836f09ae 0xcc40b981c0803f 0x65a00fc881003e 0x259c4758a5f0002)) (q (w 0x28d420a832f0662 0x135c00f83d107c2 0x194405f836906de 0x1d3438686f9012e) (w 0x12fc3b0401f8452 0x29ea02dc3b11016 0x2fc00081250b56 0x6400f887b1102))))) (q (q (q (q (w 0x40b986368003 0x600c822906de 0x3ba00fc47306a5 0x6409f40ef8482) (w 0x4fc583816a827f 0x4fe00c888b01de 0x5ae54989610ed1 0x1bc0ddc1bb0ed1)) (q (w 0x2fc00c8a9309ae 0xb8c47584c08383 0xec440586630ec2 0xce411783ad1032) (w 0x14d43b5896112ce 0xda419781c10e1a 0x1be403483e107ce 0x1dc400f806f024a))) (q (q (w 0x2fc00c8a9309ae 0x7e00c801f08fa 0x21320e0ca5b0ef1 0x7e00c8a93003e) (w 0x99a065c0190196 0x1cc418a8aa10636 0x1524106855d061e 0xafc0de850f040e)) (q (w 0xcc42a94229824e 0x2a1c39387171346 0x224093826914e2 0x17443bd422f8e9a) (w 0x8a4117876302aa 0x19a430c86810c46 0x183430585cd0ca2 0x1b440c382710c22)))) (q (q (q (w 0x18c04d806d10d2 0x48409280890152 0x6400f888b0ee2 0x2fc38e82310196) (w 0x8be48382708453 0x7c445861b0b96 0x1c7411880cb0032 0x8ba124c089017e)) (q (w 0x6400f888b0c1a 0x2fc38e82310196 0x2a342cf422f8112 0x1dec39882d70a12) (w 0x1c7444587710ec6 0x92415f822f0d3e 0x1cc416b80bf0462 0x6400f87630ef6))) (q (q (w 0x4cc110422f8e3a 0x96e1458249811a 0x8bc03b807f0da2 0x1be438e80bf0e62) (w 0x1d8c3bd800d0452 0x2d2117c019003e 0x1fa409885b50712 0x5ac2ee868f0d72)) (q (w 0x2b1c308860b03be 0x1d8c38e888b017e 0x1b44046808300f2 0x7c006807700fe) (w 0x1e611486f90032 0x1e405ac29102e1 0x6403b807f0da2 0x36117800d003e))))))) (q (q (q (q (q (q (w 0x1e611780b50da1 0xc5c0e789f30ed1 0x270a05ac9ef05f2 0x42c19181e90446) (w 0x1e40b3847f016a 0x7c065888b050a 0x34031822f0032 0x23ac52d858680c7)) (q (w 0x27c2dc85b70ef2 0x6400f8763017e 0x258c11c844480f3 0x2bc1b089a90332) (w 0x182c3b4868f00f2 0x340448063158e 0x7c44584d7045e 0x9a438e80bf0032))) (q (q (w 0x28e407f400d8452 0x25c07a88fc80c7 0x135c3b486c90e9a 0x1b8c38e82311116) (w 0x1b242e6820e80f3 0x1cc406887690c3a 0x28e403186d100f2 0x1be400686e306fe)) (q (w 0x222c26b82310452 0x1c7405f8019003e 0x3409f870c801b 0x1d450e400d803e) (w 0x1f9c1bf81f10e62 0x1e6006801f024e 0x2be00681731439 0x2bc46685b9096d)))) (q (q (q (w 0x5cc175801f1102 0x5c205ac00d0032 0x1de2065c6d1087e 0x453386a51316) (w 0x135c3b885350ed6 0x120444580ef017e 0x1dec167801f1102 0xb24172818505d6)) (q (w 0x344ad801902e6 0x3d404f80ca81eb 0x125c203876100ee 0xbac167877b016a) (w 0x2bc37181730592 0x6400f8881017e 0x11140cc4077801a 0x1da431480011352))) (q (q (w 0x3bc05f84d7061a 0x6400688cd1116 0x1dc3988079003e 0x2d604f8ab4815f) (w 0x76c10c80490e29 0x1a94203838f0b3e 0x44b1832f0c52 0x87c4b38a670066)) (q (w 0x16a44b4877b016a 0xa1c14586d10b6a 0x2bc14286e70512 0xb2416682cf03c6) (w 0x120446680bf09ae 0x222c077870d1102 0x340f98019003e 0x5cc03b873100f2))))) (q (q (q (q (w 0x3403a86368003 0x6400f888b0002 0x40ba87408003 0x68a006c0750032) (w 0x1fa200fc7491656 0x1e8434b8a3f0b6a 0x4cc0ca8ac1050a 0xce02887310da2)) (q (w 0xca024c0010e91 0x1c04024881f00de 0x43a08019008a 0xce03a86f9017e) (w 0x1d4000881f0e91 0x13c0434077813a 0xcc03b85f480f3 0x270c23e40338002))) (q (q (w 0x43c08681ed00f2 0x1de03f8169093a 0x94c043c5b10ef5 0x1dc037847a815f) (w 0x1c7400c80af093a 0x16d43bc4077801a 0x1b9c124877a815f 0x16e42da85b10e62)) (q (w 0x25c03b86d10e1a 0x1c74019870d0462 0x1d3437c80bf001a 0x1de1d0869a8067) (w 0x4d439880510e1a 0x1d0436881fb0712 0x32e3b0874d0df2 0x1dec077c1f712d9)))) (q (q (q (w 0xf8419740f58b5e 0x3fe4b1847b06da 0x3465a6880301a1 0x1aa41428a010a91) (w 0x3d43bd86230442 0x1b8c07f84ff0b5e 0x16dc398813b01a2 0x109c4758a47099a)) (q (w 0x1c7411887610032 0x1d3404b80bf001a 0x61c000873f0e92 0x3d609d807681a3) (w 0x59c009807b0199 0x27e41bf807f01fe 0x1ae41118205038a 0x3d439880770272))) (q (q (w 0x1d0400c818701a2 0x32c3b0874d0df2 0x1c0439f87490066 0x11ea03bc0011656) (w 0x104c1e8839f0976 0x4ec277407b8822 0x16dc2d787310ef6 0x1864311807b11d6)) (q (w 0x183430586510cd2 0x2cac03b82710c22 0x6411880971646 0x1d3437c871d0e82) (w 0x400680330ec2 0x25fc0074077817e 0x2742fa80d1903e 0x1d8406580770e1a)))))) (q (q (q (q (q (w 0xce03a80010066 0x107422781c101e5 0x18c3b189630676 0x2d405586d10e1a) (w 0x1d2423d88cd12ea 0x2fc00c803307ce 0xce37c800d0002 0xcc031c0a71145)) (q (w 0x2834345874c80eb 0x43a480330112 0x6940ab879a80ef 0x174c18681d7068a) (w 0x16bc2518779108a 0x6409382210ef6 0x43a0853b0e7e 0x19ac371868f0066))) (q (q (w 0x1dc563860b0c46 0x1c3414580bf0162 0x64090800d0e3a 0x20cc31940b58066) (w 0x12fc3dd86be81e7 0x1b9c2d78b5b100e 0x3d6371870d0e62 0x12fc06a842d0921)) (q (w 0x1ee433488850982 0x3cc31186290132 0x1d841da80f50c66 0x5743718a710e9a) (w 0x564072868b024e 0x2d4368809b1476 0x3438e80190e1a 0x2cac5918749017e)))) (q (q (q (w 0x2d639880330002 0x1d841c4807b0e99 0x1d0400c88890d16 0x2b1c30886690ca2) (w 0xa44006871d00ee 0x2d42db87790da2 0x2fc01980010e92 0x1ac203dc0750e1a)) (q (w 0x11ec3a687e901f2 0x1a3c03d806f0152 0x2b1c308860b0cd2 0x6436880770522) (w 0x1c34006871d017e 0x1d405a85b70ef2 0x26c08e400d8066 0xcc03a80b5001a))) (q (q (w 0x6c43c5400d8032 0x19a42734077909a 0x1f640a384dd097a 0x29c439886e30e3a) (w 0x1d8203dc77900a2 0x25fc03d80b594aa 0x1cc03880cf0136 0x2784070800d01da)) (q (w 0x26c3ec80b480f7 0x2d64f080e1001a 0x1d7a06ac15d15d1 0x21344c2823107ae) (w 0x1c7400687570f16 0x1cc448486b881cb 0x1d843718321028a 0x741fe844081e7))))) (q (q (q (q (w 0xa741ea83b9076e 0x109c0598635097e 0x1b8c006871d0eae 0x76398874d0e1a) (w 0x1ae207ac8270f15 0x29c407a801d11f6 0x33c058876f0e62 0x1d8405a80ed0e3a)) (q (w 0x38406a80f30736 0x1d344f089ab0136 0xf5c14e401d80f6 0x3e60de888c81eb) (w 0xeac1b286c70cae 0x209c05984bf0762 0x15e43bd80e511f6 0x29c40b0877901ea))) (q (q (w 0x1c7406787570e62 0x1c34371800d01da 0x26c07080f3003a 0x1ec05a80d50ec2) (w 0x56c3f3401d93c2 0x1cfa00ec01d01cb 0x1222079c749130a 0x187432e8669073a)) (q (w 0x29c419080f3110a 0x743a080e50e62 0x1c3405a80d50ec2 0x38438e86e300f6) (w 0x1d5c4f080cf01da 0x6544fe401d801a 0x2d6054852080f7 0x3563a6829b11c9)))) (q (q (q (w 0x10d421585251325 0x104c015859f049e 0x182c40c869f04da 0x237442c86230c4a) (w 0x1cc42478b2f0516 0x16c40b186e30ef6 0x283406a876102ae 0xcc419e81270e9a)) (q (w 0x1dc439f8a090fce 0x74368800d0eae 0x14ba06ac07b0e1a 0x1de206ac0d5130a) (w 0x155c3098571094e 0x61438b823f0ca6 0x2504165874d030e 0xed41cf80b5148e))) (q (q (w 0x1b443a0873f06f6 0x35403d870d003a 0x241c25340e58972 0x16bc07087790a5e) (w 0x12f43bd87d90d6a 0x20643098663129a 0x1d3414d87170ca6 0xeb40938331067a)) (q (w 0x343ab80e50fce 0x1ec386801d0da2 0x104a072c0d50762 0x188c1dd8819086a) (w 0xa2c4dd88dd07a6 0x1cc41bb8a0d091e 0xd941ba874d0dc6 0xcf4093815702c6)))))))) (q (q (q (q (q (q (q (w 0x28243f383ab0662 0x6c43bd873f0256 0xec407287610b62 0x1d5c03d870d01aa) (w 0x1ee00e86d1001a 0x18cc3bd854d0c49 0x9142d88a7101ae 0x343ab81190b46)) (q (w 0x18ca06ac7310dc6 0x1c7453880d710da 0x3543ca8913037a 0x1b8c39887790532) (w 0x1d5c0ab81630b6a 0x1da400e86d1001a 0x39603d87e7024e 0x1c743988a7110dd))) (q (q (w 0x8b4478877a81e7 0x173c00d82c505ba 0x2b4336866507a2 0x16dc35c879b097a) (w 0x1c7406b80f302be 0x1c343ca8913037a 0x14ec2d081f30da2 0x49c3b487490ed6)) (q (w 0x156200dc6e30ec2 0x21cc007858d00e6 0x6a079c8c1048a 0x6e3b087570fb2) (w 0x2a42df85170ab5 0x384092806f00da 0x1d8407987950036 0x1d243b487e701ca)))) (q (q (q (w 0x6e00e800d00f6 0xcc40a485ed0e2d 0x1c0438681970516 0x91423a821280f7) (w 0x1cc435c807b11a2 0x212c368815502a6 0x1d343808b2b0eca 0x1d8400e80b50536)) (q (w 0x6c3c5884d0362 0x1c7203dc127001a 0x234439882850cd6 0x7436880511182) (w 0x1c3450a819681cb 0x198c315881901ca 0x1b8c3ec84bd0cda 0x1d94368812700f6))) (q (q (w 0x7405a829b0e9a 0x1e2c42681b10ec2 0x12f203dc00d0036 0x102a072c7d916ca) (w 0x176c2ae83e30106 0x118c0f282911162 0x12042d780e30ef2 0x1d5c4a684bd0ef6)) (q (w 0x206433180e50d1e 0x1d340cb83310e2e 0x26144dc870d0da2 0x6c43b080b50536) (w 0x1ae2071c00d003a 0x38c079c14b12ca 0x1c5c40c866301ca 0x26e438681970662))))) (q (q (q (q (w 0x1d843a6829b00f6 0x2cac4c281b1016a 0x1c043c5884d0eca 0x74368800d0036) (w 0x1ee07986d08037 0x18ac2ef804b0621 0x208c39886530516 0x2243868155135e)) (q (w 0x1d5c09288730242 0x38400e86d1001a 0x1ec3a6829b0d72 0x259400e801b01c2) (w 0x296c330404b81c2 0x1c342da85b10ef2 0x3840ab89b900f7 0x1d5c1eb804b0ec2))) (q (q (w 0x1b4400d874d001a 0xa94056404b803a 0xe243ec8b650c9e 0xf5c00e8b030ec2) (w 0x343ab801b0e9a 0x5e44dc40b58096 0x2b425a80ed00a2 0x1d341eb87610712)) (q (w 0x1ae409e800d0eae 0x2b6371801d0da2 0x1ea071c3d700f5 0xf5c00e86d110e6) (w 0x2b400687570e9a 0x1ee00d804b016a 0xb0a071c26901c5 0x18ac2e7830f01f2)))) (q (q (q (w 0x197c081808681e7 0x1443988a7101e6 0x3b438e80e30e1a 0x4f4056807b019e) (w 0x12c37180b50d72 0x1b4400687570e9a 0x1da2025c01b003a 0x1ee1d587c906d6)) (q (w 0x2a4056c585077e 0x5e44cb8444816b 0x3843b4800f0842 0x48c09287c900e6) (w 0x2a400e80b50ec2 0x7a05ac04b00a2 0x12c05480b50f86 0xa2c06b8a82816b))) (q (q (w 0x55c39886e314e2 0x3b638e812702c6 0x3ce24387f712ad 0x2a433582010dc5) (w 0x2d4386828b0096 0x221207ac01d0da2 0x49406780e114e2 0x1cc407a86230f72)) (q (w 0x6c15d804b0152 0x108207ac0b50e1a 0xf4430e866912fa 0x16cc3bd875f0c62) (w 0x3d442b86e30fb2 0xaec11880ed0ec2 0x74368800d0eae 0x1c3402580a90036)))))) (q (q (q (q (q (w 0x12a00ec127016a 0x743f3404b8c3e 0x2b7a00ec04b0e3a 0x1564282859111e2) (w 0x18d446082450e9e 0x1a84312404b87d2 0xfa42268420816b 0x19ca076c74d013e)) (q (w 0x3d639889e703ce 0x3d40d78653072d 0x15641e883e31016 0xbc41bd81850812) (w 0x91c1538861136e 0x1b9c39885b101ce 0x25c2da82690b72 0x17207ac01d0df2))) (q (q (w 0xf1c023805f009e 0x1d240d8873e808f 0x1b4402389e6809f 0x19416b871f0f22) (w 0x1be404b80f50e3a 0x1cc4006804f003a 0x9a42da85b90dce 0x18fa07ac5b10ef6)) (q (w 0x1e5438e81bd05ae 0x1c0416a87691226 0x1b443ac81330b16 0x1dec07a874d01da) (w 0x16e42da85b10e62 0x9a400e86f90eae 0x156207ac00d009e 0x60c1f4818504be)))) (q (q (q (w 0x9fc141874d035a 0x7437c8089011e 0x3e6368824500a2 0xfcc3c185450ab1) (w 0x16c42da824507d2 0x1dc16b85a281ff 0x47602887310f4a 0x90c32985ef141d)) (q (w 0x15641e8807310ce 0x10dc08e855d1456 0x1dec14c80ff0e9a 0x4cc2da85b10ef2) (w 0x7437c800d0da2 0x1c340288731048a 0x120405a411d81ea 0x19445082d712ae))) (q (q (w 0x69c03982430e3a 0x1be400687570ab2 0x1443988245003a 0x1c343bd809d00fe) (w 0xcba05ac11d01ea 0xf8c27c8a7d046a 0x744f3855900e6 0x16c405a413180fe)) (q (w 0x27412280510262 0x3d438687d1050a 0xf1c02740b5823a 0x101406384cb002a) (w 0x1fc3ee84030656 0x2d4154829f013a 0x3d438687d10b62 0x1f44156800d023a))))) (q (q (q (q (w 0x2d607a870d023a 0x31e38e80651189 0x1e4404780ff0e99 0x21c00e86f905ae) (w 0x1c7436887790532 0x3400e86f900ca 0x1cc40b481270b6a 0x73207ac0b502de)) (q (w 0x1ae407a8119007a 0x63201ec0b502da 0x27542ff826f1086 0x188c0ce860b006e) (w 0xbc438f8ae1030a 0x26dc19f83f7059e 0x1c04006875701ce 0x1cc4368828b0072))) (q (q (w 0x1d640b686b902de 0x2d40b4803d0e1a 0x21a07ac01d0df2 0xf438680f5018e) (w 0x5a40b786d10e62 0x7437c800d016a 0xec0568740807b 0x1612056c01d0df2)) (q (w 0x1d240b680470782 0x2ac2d380ad0d72 0x1be403280510e62 0x2b638e800d003a) (w 0xccc3bc84331361 0x16f4038864b12fe 0x122c24680231142 0x1fc0b481a70902)))) (q (q (q (w 0x283c49e8915012a 0x1734328865d0f3a 0x169c3b5859709ce 0x1be403282df0e02) (w 0x3401e8757003a 0x144398871d05ae 0xb7c38080ad0e9a 0x343ab801d0df2)) (q (w 0x144398871d05ae 0x188c3bb8602812b 0xa428882950526 0x1e4413186d10f1a) (w 0x22404e811b0c7e 0x2b43a683d7012a 0xb5c16f8701007a 0x1c7400e86f900ca))) (q (q (w 0x343ab80510e62 0x16d440d8778812b 0x1d5c044809d0da2 0xf400680510e62) (w 0x9fc1788692815b 0x90407387cb12e2 0x43a056c095015a 0x1fc0b4828105e2)) (q (w 0x20415c40b581ce 0x2040b68b508103 0x243c0c98401016a 0x1d340558973116e) (w 0x90408c8701015a 0x206028801d012a 0x21a04ac0e70e59 0x30c48b40818102))))))) (q (q (q (q (q (q (w 0x9fc00f83c70606 0x44403880e705fe 0x1e42d8807f021a 0x1b440d38127013a) (w 0x279c39886f90266 0x7e00e80510102 0x7c25484c30469 0x1b4404e807f13ce)) (q (w 0x7437c80810266 0x288200fc0510e62 0x193452d871d0d02 0x29f451a877901ce) (w 0x7437c842708b6 0x16c403f801f0e1a 0x343ab803d07ae 0x2b626288ba8103))) (q (q (w 0x2b426589790795 0x61400880cd0366 0xc02056c16905e2 0x5a403f839900f2) (w 0x39c19f857b015a 0x16d42d8807f007a 0x12044208a7e80f3 0x8c42ec84b30e9a)) (q (w 0x1e438e806505ae 0x7437c800d0eae 0x296c3bd801f0e1a 0x16c40b485b50ef2) (w 0x1e62dc8731007a 0x1e422680810e99 0xd428688f680f3 0x2d0448a80370076)))) (q (q (q (w 0xde3ab871d00ca 0x296c17486e70b0d 0xdc07385b1021e 0x206441a86810d1e) (w 0x12ac1eb8a350c9a 0x11543a6877906ee 0x1d5c213844d08b6 0x1c3400e86f9001a)) (q (w 0x5a403f803d003e 0x132a01bc0790d72 0xc02040c4ab072a 0x1c041678acd0062) (w 0x279c52d80390ff2 0x16e43bc87310dce 0xf400e86f90b6a 0x16c43bd86b9003e))) (q (q (w 0xdc04089f70902 0x5a4073807900fe 0x279c110877a8063 0x16d42d887310dce) (w 0x25c018871d0b72 0x1c3401e801d0df2 0xfd2018c079003e 0x1bbc0dc801506b2)) (q (w 0xc43a6809f002b 0xc60b48079006e 0x272439f89a90ed1 0xb3c0a6403795e2) (w 0x1e62138aab136a 0x1d5a040c0e30e99 0x1c3401e800d01c6 0x2b601886d1003e))))) (q (q (q (q (w 0xdc380858b1655 0x1e400e86f90266 0x4cc3bd80c701ce 0x1cc437385b10ef2) (w 0x2b43a685b90b6a 0x1c34006801d0df2 0xc4368803d003e 0x31c073803680f3)) (q (w 0x342d884c90ef6 0x1cc436880390e02 0x7c386803102de 0x1be403c816d0d72) (w 0x8c43554037803a 0x20201cc71d00ca 0x1c3401886d1006e 0x343ab803d003e))) (q (q (w 0xc652d80ae803f 0x1de44bd8a5b10b1 0x16e42da87310dce 0x1d5c2d8877b091e) (w 0x9a4006801f0dc6 0x164c0cc4037803a 0x1c0417384d7165a 0x2cc408c80fb121e)) (q (w 0x1cc44bd800d0df2 0x1c7201ec01d00a2 0x6ec380407985be 0x1be43ab84d700f2) (w 0x144398877b12f6 0x742c283bf1232 0x1c3401e80ab001a 0x282a03cc01f006e)))) (q (q (q (w 0x255c2d382850142 0x2cc459680b90e02 0x2cbc00e897b0df2 0x1d5c3bd80510e62) (w 0x14dc05586e3001a 0xf438e80790e82 0xf601b870d003e 0x1d341eb80311009)) (q (w 0x1b8c3ab877b007a 0x144398800d0df2 0x7400f80370e1a 0x13f42f440318b62) (w 0x1e604b8790807b 0x1c7c3c880f90e19 0x1be459880b10532 0x740188a4b001a))) (q (q (w 0x16c459785b50ef2 0x2062dc8731003e 0x69c529881f0ec9 0x1e2050c245013a) (w 0x1e6398870d0dce 0x28414280d5116d 0x1e4122809d0fa2 0x2cbc04086d101da)) (q (w 0x16d42d887311496 0x7c59880310b72 0x7e00e86f9001a 0x1140e688150e39) (w 0x1ee44ed881f0e02 0x9fc142830d0c46 0x144398813b048a 0x7c3b0801d0df2)))))) (q (q (q (q (q (w 0x4ec16f4081813a 0x274122897e8143 0x2be3b280f6815b 0xd740b2802d0216) (w 0x204167807f003a 0x3443e88281015a 0x27400f8761048a 0x90c08c80ae8163)) (q (w 0x2b404080b114e2 0x1f1a040c051013a 0x1d843a68389011e 0x16441d4408f8da2) (w 0x22c32483d907da 0x198c3fe846f0046 0x109c07287c711ea 0x10341f480ab07e6))) (q (q (w 0x1d5c37187d9011e 0x144398813b001a 0x7c3b0801d0df2 0x2132045c0810da2) (w 0xea400789df103e 0xfa405583f30b22 0x20400f8761048a 0x16241a48568801f)) (q (w 0x1de414c88b10c42 0x253425e85eb0f46 0x1d34467878d0cc6 0x1c744eb85af0276) (w 0x198c4a6877b012a 0xe24467878d0c46 0x1b44045800f0e9a 0x144398813b0102)))) (q (q (q (w 0x7437c800d0eae 0x159a007c01f0ec2 0xd32040c757090e 0x19e4344852b02f6) (w 0xde412a862d0a0e 0x10a42d7877b11de 0x20425e860f085a 0x1e3441a869f0cc6)) (q (w 0x1d843ab89110bd2 0x2062c1874d012e 0x34040813b070d 0x3c386801f0ec2) (w 0x12b2045c01d0df2 0x136c066806f00da 0x1fc151801105f6 0x23f2047c18102ce))) (q (q (w 0x24443c68663129a 0x229a04ac6b90272 0x1ac26d80c908be 0x99c2ba857715ce) (w 0x23c4f78185047e 0x1b8c0b3807f012a 0x1d8404588eb0cfa 0x1c340068757003e)) (q (w 0x7437c874d001e 0xc8c03583f8812b 0x5fc46482f90faa 0x1b8c0b3807f012a) (w 0x1d8404588eb0cfa 0x1c340068757003e 0x7437c874d001e 0x25341278568812b))))) (q (q (q (q (w 0x1e8c3318587097a 0x240c2f5878d068e 0x25c48887af08b2 0x10142578580813b) (w 0x21fc2ac8013015f 0x42c035807100e6 0x1ae4112802d022a 0x27e44f7809d0272)) (q (w 0x25414282b3055e 0x1b8c03f877902ce 0x1d8404588eb0cfa 0x1c340068757003e) (w 0x7437c874d001e 0x1b9c09d809c812b 0x2c63bc870d0e62 0x1b4409a82910139))) (q (q (w 0x1de447580b1012a 0x343ab874d0116 0x7c3b0801d0df2 0x15a2045c00f0e1a) (w 0x12f44a6824f069e 0x1e8c33185870b12 0x116435585eb0f1a 0xd41de40958236)) (q (w 0x180458786450082 0x1d0204ec4831342 0xec404e83b300f6 0xddc04487570982) (w 0xdec399876a813b 0x1554116826b09be 0x161c2c4855d0ab2 0x19b433386130f46)))) (q (q (q (w 0x111c3d688c7013a 0x1b441f480890842 0x1d843bc8095011a 0x1be40068757003e) (w 0x22c007870d003a 0x19041bb8366812b 0x1b442e387ad0b42 0x24c011842111da)) (q (w 0x46c2378089011a 0x148c2f787fd0e82 0x1d5c25e866d0cc6 0x7c3b0801d0df2) (w 0x16cc3734023801a 0x8c24380950ef6 0x7c3b0800d0eae 0x3c04583e90e1a))) (q (q (w 0x1f44ca879e8047 0xbc00688c70222 0x10843d681390d72 0x1b4404583e9013e) (w 0x1be409786e3026a 0x49c00f8761003a 0x27e404740958046 0x1b8c04a82f913de)) (q (w 0x4bc39886d10d72 0x8c09d81350272 0x7c3b0801d0df2 0x109c3c9879a8047) (w 0x22c1f4801f0046 0x20d41bc846e8047 0x20a430785e90c8e 0x10e421e84870236))))))))) (q (q (q (q (q (q (q (q (w 0x15b4368877b026a 0x1084044806d013e 0x7437c8757084e 0xfa4206801f0ec2) (w 0x23e011800d0116 0x1e34331894d0acd 0x25609a808d0236 0x25436884530f25)) (q (w 0x22c1f48023011e 0x343ab800f0e1a 0x7c3b0801d0df2 0x22e00e86f88047) (w 0x23e3a485290e7d 0x125204ac8550e01 0x25c386409d825e 0x29fc35d40b58df2))) (q (q (w 0x1cdc43181370952 0x196436a844d0b72 0xcb419486fd024e 0x444f781108173) (w 0x4ec39b812700ae 0x1aec01781350daa 0x175437e87670272 0xbc093805d0722)) (q (w 0x1bf43b381390d76 0x34605c80578baa 0x1d1406882230d79 0x4ec39b81390d76) (w 0x34637e80b90ece 0x21406489a50229 0x8940c282f7055e 0x15c39b8127044e)))) (q (q (q (w 0x4ec017832d078a 0x1aec09a86d50baa 0x1bf405c87670272 0x8d4508405781a2) (w 0x1754034c42100d2 0x2e62dc80570f5a 0x1bf405c806910c5 0x15c32c86d50f5a)) (q (w 0x4dc09c85e280af 0x15e37e80570d76 0x161a034c8690e01 0xb0205cc28d1322) (w 0xc3a012c2bf004a 0x23401c40d18bfa 0x240c2b940d58516 0x19438e82310072))) (q (q (w 0x38e01086028073 0x21d2072c50503e6 0x46c3a6808908a6 0xb1430e85cd1222) (w 0x8c41698a7101ca 0x35436880650e3a 0x9a43738289050a 0x1082072c287060e)) (q (w 0x114c51b899707ba 0x244408d874d0112 0x394442861d0b9a 0x35436880650e3a) (w 0x210c18382690dce 0x1b2439f40e58ed6 0x35436884d70ed2 0x8c403289030e9a))))) (q (q (q (q (w 0x112c3b040ed8e3a 0x11c433883d104f2 0x14ec02083a30b8e 0x46c04480050462) (w 0x1d043e480e4800b 0x74410a86b9000a 0x186c341865d0eae 0x224488874d07e2)) (q (w 0xc1c13486e70236 0x1ee4311830d050e 0x18742e681f90e02 0x19438e80d1110a) (w 0x86401a8b0e800b 0xa2414380050b86 0x188c08d830d03f2 0x34430e87b90b9a))) (q (q (w 0x16032871d110a 0x114c01a88750d71 0x46c3a68089161e 0x14f407140359222) (w 0x1a041628b150a0a 0x170c01a85e90c32 0xa1414486e7051a 0x1b44032823104d2)) (q (w 0x29c416982d101aa 0x141400282d7060e 0x36c1a840358e3a 0x46c25e84c10006) (w 0x17742e68669016e 0x1be2001c08d026a 0x39609a80b791b6 0x236c37c81390d71)))) (q (q (q (w 0x185c09387f281eb 0x23ea07bc09b0286 0x1b2c07a80f98136 0x1be207dc4b901ca) (w 0x4ec39b40ff8632 0x25a4066410d8dfa 0x181c0c24119856e 0x24f208ec23f00e2)) (q (w 0x9c2098c2c31002 0x2a4345413590e2 0x4de496870c8153 0xb5c06e85230e49) (w 0x23604686aa8273 0x23209ecb330ead 0xac4509408d8522 0x236118808c827f))) (q (q (w 0x50e44287df07e1 0x1041d98b0f1341 0x80c16240418cd2 0x526308861d0f8a) (w 0x52e0de882d1445 0x185a0a6c8790e01 0x15620a9c21d0436 0x15620aac23f0ae2)) (q (w 0x1b420adc25f04ae 0x232a0aecaa501ca 0x57e0ae80110566 0x21fc03980c30841) (w 0x61401681110cde 0xc8c157809f00fe 0x27bc0af812702ba 0x269403e415f82be)))))) (q (q (q (q (q (w 0x12c403882670a82 0x1eb427581110216 0x4c026805308a6 0x21404f88cb0192) (w 0x49c0ae8a81055e 0xbdc540404d82be 0x1d82026c15f009a 0x1b8a029c5b9025e)) (q (w 0x13637c8053009a 0x1d8437c812f0dc5 0x1f2420c89a880a7 0x13407a8aa4810b) (w 0x136093815d0fe2 0x2d220aec6f50eb9 0x57e104820b0366 0x13407fc0ff0ec1))) (q (q (w 0x3a4089805682c3 0x151c05e809f07ce 0x4343b34057809a 0x4e00988d2821b) (w 0x2282089c4a512c6 0x23e4089810f04b2 0x2f4093807f07ce 0x165c02686170a8e)) (q (w 0x1342a3805701d2 0x4a4226879280af 0x25aa087c3e7009a 0x15c1f3810f093a) (w 0xeaa02bc1271062 0x6d400b410f878a 0x292a00bc05900ba 0x14c2089c977009a)))) (q (q (q (w 0x58e1e483cb1152 0x20c03585771141 0xf6c210806d0ab2 0x1f41e588a90b62) (w 0xf2402b804d024e 0x58c38680370226 0x1bbc0dc835e806f 0x15e2268127013e)) (q (w 0x1344bb803713cd 0x58201bc97702c2 0x15c080407d92ee 0x25dc02683c70c7a) (w 0x225a01bc07d006e 0x132c25480578836 0x185c080844d00fb 0x20e02681270c7a))) (q (q (w 0x15c37c84a90259 0xdc02681270996 0x265c508405792ee 0xdc04185350f66) (w 0x1344bb805702ba 0x40419480128203 0x13409380570a8e 0x4e4bb80370106)) (q (w 0x1134026878902b9 0x16ea02bc9770026 0x54c088818505fa 0x16402e89a50022) (w 0xcbc017812700ae 0xdc0418451088e 0x134009844d0a8e 0x22a403e401392ee))))) (q (q (q (q (w 0x4c05e81290782 0x25dc02681270106 0xbc00b4013806e 0x1d2200bc4491152) (w 0x1cc59b40138026 0x1fc4208421065e 0x41c02e4057813e 0x15c1c5879e80b3)) (q (w 0x108c11a832f0682 0x114c04f807f1082 0x16d405e85470c2e 0x25dc02681270026) (w 0x42c12e80588027 0x49c21080c900e6 0x13403f809f006e 0x114c02685ba80b3))) (q (q (w 0x12bc197802f00b2 0x8d202cc8410952 0x11340b0405d88a2 0x49c02e805900ae) (w 0x16603f809f12ee 0x16430b844d0029 0x27c4bb804d024e 0x564bb804d1496)) (q (w 0x49c26584011495 0x4c01b8977009a 0x2f4094863d002e 0x49c4bb8037002a) (w 0xcdc1974013809a 0x47c00f8160802b 0x1092009c1270026 0x56200bc423082e)))) (q (q (q (w 0x51c37080e10136 0x1cbc3d986ed029e 0x49c12580378972 0x1d545a181a0809b) (w 0x1b4037847b0ab2 0x31408c87730806 0x41407e802f019a 0xacc008804d0212)) (q (w 0xbe438d8775030a 0xb3c17482fb05ee 0x1c2c009874d024e 0x2132008c03700a2) (w 0xabc026c3230446 0xa8c093802d030a 0x182016c0370022 0x2ba02cc77f0186))) (q (q (w 0x89402c8559046a 0xad4157885b030a 0xa8c028870b050a 0x19bc06780730902) (w 0x1bdc3aa8097009a 0x384074807100d6 0x257c088866f0e36 0x49c008802d00fe)) (q (w 0x14438580130e9a 0x3943674011806e 0x1b3a008c0f50022 0x51435b814101f2) (w 0x4600886e1142e 0x25c305800704e1 0xb6309826c800f 0x1d4201bc23104e1))))))) (q (q (q (q (q (q (w 0x1b74394875b0bf6 0x16656d8700809b 0x1c0202ec95b0e01 0x290c38040618386) (w 0x1c644a870080db 0x1be203ec7f51299 0xbc411e407f8162 0x13844d840838a2a)) (q (w 0x121c1eb855f0016 0x253433186a91032 0x204c05c84108137 0x1c0204fc7a30b96) (w 0x121c3be40af8a52 0x4fc0af40b187ae 0x1afa05cc1951426 0x34c41440c38612))) (q (q (w 0xde04b8036818b 0x17a2064c0970e75 0x22066c2d70d1a 0x22405c40098ad6) (w 0x3a604485a681c3 0x296052831309b9 0x18643c789c10d5d 0x2207cc79d0bd2)) (q (w 0x18441888a23033e 0xb4c16880410c52 0x8c414681430d56 0x14fc29184870e22) (w 0xb5c0a1400981ba 0x243b387090083 0x3a407c400981ba 0x1d32074c0dd05ae)))) (q (q (q (w 0x3e604480970a42 0x2963a180a50d89 0x1c0207ec42f0191 0x1162080c2df01d2) (w 0x2960ca80a501c2 0x10bc0e9844308d9 0x2aec3a684cd07ae 0x1d0c5958701014a)) (q (w 0x14141da80dd10ee 0x2e2052c73d0e7e 0xa0452640ab8156 0x217c47580cb074a) (w 0x45c0ca80ab0e9a 0x110c39d40cb8d7a 0x1d341eb842f03a6 0x2aec2668b230156))) (q (q (w 0x32c1ff874303e6 0x1dea052c0a50ec2 0x32e022870101d2 0x29638e80a50ead) (w 0x15e0b2895d00ad 0x16b408a82650af9 0x1eb4223852d005e 0xec35c816500ae)) (q (w 0x1f943a685230902 0x3b448186d1059e 0x1b9c09b80d50286 0x243bc80dd0e1a) (w 0x1c743a084d90ef2 0x263ab8761014a 0x1d12017c5b10195 0x1c7401781010b62))))) (q (q (q (q (w 0x104043402f8012 0xbc38e80dd0e1a 0x263ab87790012 0x1d34475867b0f39) (w 0x1d8405c80ab0112 0x20d414b81a8805f 0x103c0be834b0692 0x192c16982d1122a)) (q (w 0x281447b85c50b7a 0xfc0218483090a 0x2c0fc81fd03fe 0x153c3a688eb07ae) (w 0x1d8401787011096 0x1de406e839b09b2 0xbe3ab871d0012 0xbc38e8101010d))) (q (q (w 0x1b9c01c402f8eae 0x2601780090e1a 0x2409d801f0ec1 0xbe09d87608013) (w 0x279c4bd80470da1 0x243984039824e 0xee05c87008013 0x24020c0650045)) (q (w 0x11e2e486388013 0x1c02004c00d0011 0x33c54940579576 0x27e04b809e810f) (w 0x1c2e2894f006d 0x34431180d90c16 0x11a003c231061e 0x12fc2cf83830a4e)))) (q (q (q (w 0x1c02023c6a70cda 0x62407140a594e6 0x182c3dc87c5058a 0x7dc0a582068157) (w 0x2ac3118311041a 0x1e2c0f985050ed6 0xa340a182d305a2 0x2ae118875701ba)) (q (w 0x1c3205cc20d0291 0x1de43b082110156 0x2402480090e3a 0x1d4a055c0090ed2) (w 0x1ff434f86af0f32 0xb5c31186250f72 0x2ae01880aa8197 0x166404980211269))) (q (q (w 0x1a7408d82c511de 0x1aa42f785cf0cba 0x8624386870d0a 0x23bc014828f0c05) (w 0x173c3fe8a23058a 0xb6433686630c26 0x121c11884b305b6 0x24e05587308053)) (q (w 0x2ae4a088910309 0x126206ac98f133d 0x1564269855d138e 0x1a7c160822d13da) (w 0x1d8206cc3e50c32 0x52070c5b10422 0x6f400b84fb0cee 0x1ee416082c3045a)))))) (q (q (q (q (q (w 0xc343c886230112 0xeb41b5801481c7 0x85c3df40e98756 0x120c24286b90876) (w 0xec402d83c50982 0x1e34311866301d2 0x2e202dc7690e92 0x188c27d8311045a)) (q (w 0x1e2c3c685cd00b6 0x12bc2d6405b851a 0x5c3ca83370a26 0x154402d811b0112) (w 0xb3c16882d30fca 0x16843c5874901c6 0x1c3414680dd0ed2 0x1d34475807e80b7))) (q (q (w 0x1de408b876100b6 0x1c7406e80090126 0x1de407087570b62 0x26cc00a405b8012) (w 0x16c3bd4015802e 0x5c0048048802f 0x1260ad8184802f 0x16e00b85970b75)) (q (w 0x24c3ab80dd0045 0x1ac273407f8e3a 0x222c067811b0b9a 0xfea05cc08900de) (w 0x2442070c11b019e 0x26742ac4087810e 0x11dc1f58245092e 0x36205cc36f0172)))) (q (q (q (w 0x1d3206cc605019e 0x18943c680d9010e 0x2e438686fb0c46 0x1d243b4877900b6) (w 0x5c2cb82d700fe 0x5e04980090e3a 0x121c1c288f311ad 0x5e00b873080b7)) (q (w 0xbe0208031005e 0x1d243b48a8b13cd 0x45c09d802f0ec2 0x5e39880170012) (w 0x382017c2ab101d 0x144386407f8f6e 0x354217807e810f 0x3f43bc407f86de))) (q (q (w 0x24e3a680870eae 0x1de404680850da1 0x144049870d00ca 0x1f82046c71d001a) (w 0x1d5c3bd88eb06e2 0x1d3404385b30972 0x13443604087801a 0x34043833d0332)) (q (w 0x1d02043c71d011a 0x3742d9813d0a46 0x1c7400680870eae 0x2360328910810f) (w 0x1d82043c0871549 0x13c3b0409380ee 0x2e627a874c809f 0x1d7a043c5b7010d))))) (q (q (q (q (w 0x45c01940d5891e 0x288432d893c81b3 0x3742d981c1027a 0x4c3a680510e1a) (w 0x1c742db87610eae 0x3662dc808701b2 0x4642580110dfd 0x10600080d90081)) (q (w 0xc8c51e80670239 0x1b8c536819113de 0x1c0411185b70b66 0x1cfc595812f01ea) (w 0x49c020837b0ec2 0x16e406c80870026 0x1d22033c7690083 0x10406780dd11aa))) (q (q (w 0x127c23b408780ce 0x14644c3889310a2 0x226206cc36f09aa 0x3863a4836f06b6) (w 0x3843a6809700fd 0x221c06c85b70ef2 0x144020870d0e92 0x138c0148a4880ff)) (q (w 0x842a5854907a2 0x14143bd8a5b090e 0x7cc2d980890462 0x1dac3ab87490736) (w 0x14438685b70ef2 0xb142d98af28043 0x8408d85e90c32 0x8c426a8761110e)))) (q (q (q (w 0x1d8403f80510e1a 0x8c0208067010e 0x86020878b010e 0x4c03380410639) (w 0x28b41d740298042 0x247433183310ffa 0xec447e848713c6 0x1de4217819b00be)) (q (w 0x88c06e82090b6e 0x3d43a4878b0eae 0x1d3404b8041024e 0x144010870d0026) (w 0x16e438e87610052 0x26433a8b408027 0x4e009808a8043 0x1d6a014c3e70f25))) (q (q (w 0x1b3a020c6d506aa 0x1c02015c7730056 0x63c380405f8446 0x1fe0e2870080cf) (w 0x72a043c1c90e01 0x65438040d983e6 0x38e0c8870081c3 0x1c02074c51d0e01)) (q (w 0x6ac38040ed9106 0x4060f9819681fb 0x1c02082ca4f0e01 0x20ec380410793d6) (w 0x42e53c87008213 0x1c02088cac90e01 0x1b4c380411394d6 0x45e11e8700822b)))))))) (q (q (q (q (w 0x1c0208cca670e01 0x2b8c380411b960a 0x47e4de8700823b 0x1c02094c8270e01) (w 0x244c38040838106 0x1de0f98076825b 0x1c02047c08f0e01 0x7cc0084137958a)) (q (w 0x24e0f980928023 0x1c02055c0ab0e01 0x2c1c380402f805e 0x13345a084d0827f) (w 0x50e27b84a68283 0x51600980170df1 0x1cc206fc0df02f9 0x740a241478026))) (q (q (w 0x52e0ab87e68293 0x287a0a7c5af0291 0xb5c3f18005037a 0x13540a785050ef6) (w 0x1cc43b0871d0462 0x54e37c87490026 0x1be40a989310069 0x53c00987310e92)) (q (w 0x3fa01ac01d09aa 0x236c01a81538026 0xd60a485b5006a 0x1d341d8807b0029) (w 0x16c48884bf0112 0x31c2f486650da2 0x1d5c24380dd0d1a 0x1be43bd82d70066)))) (q (q (w 0x1c740a387610e92 0x1d5a00ac035029e 0x16d400a403585be 0xa2c03e40158292) (w 0x5203dc3890da2 0x4ec05b4015803a 0x4c03ec7610e62 0x5242da8015016f)) (w 0x36e06d8324802b 0x2c639580b10e51 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1794255),(1,1062181873515685699593299025945),(2,4422025842051206630313943271473183),(3,1282431698577887532887232733366566249744826399),(4,1117019714067316767),(5,19109802627395240610011181250073182240),(6,219),(7,12281856026),(8,128657893220385),(9,1581242),(10,129208052826167),(11,136352328269855),(12,1794203),(13,1302642),(14,159),(15,225),(16,61479127544630898358499888816436994058),(17,933914),(18,1414163272303001611),(19,118761685950623),(20,120411020517529),(21,846825948905777046959218540599),(22,1950089428668399638),(23,136901479964718),(24,1843315),(25,1794206),(26,65891069147782131935871007),(27,93695994163116321102151711),(28,68009715170147401067667480),(29,127005875159086),(30,86745039725303814443991066),(32,6937208072120736654353789046415415),(35,588028701397273819942153306190846405967904),(36,945857638117474418),(37,968387731620356210),(38,623989487689375270816709279792),(39,119860592787552),(40,1581239),(41,123155906789409),(43,1117019716348993582),(44,129205167005742),(45,512544958775088601273431482390),(46,106115422855214),(47,106114751537198),(48,102815948431406),(49,14698340511),(50,119859249930267),(51,100616656707630),(52,128655344058414),(54,102815948292142),(56,1121523314097201198),(58,1794231),(59,123709688791087),(60,614076294639896807535706103834),(61,37222724694004380352474096734499692576),(62,15033958433),(63,129204227498030),(64,5050874654341218674827454325186586),(65,6899838974626769027118),(66,127008023109785),(67,129205167022126),(69,30),(70,86446239720579486493966367),(71,113262247952430),(73,119854418624559),(74,11140472878),(77,20771641890459601515178760084308738080),(78,3579082731498452017181),(79,1042382087327481035551121268767),(80,37782510941170765541007391),(81,118208171548817),(82,1117019716348854318),(84,127008291610783),(85,1058446529826791470),(86,136901479833714),(87,1058472918575366190),(88,304929226118578165891489679120082112077846),(89,874013476387037888069861900317),(90,100066162040855),(91,15033909281),(92,136904701501526),(93,119307683184793),(94,1008911880251703329),(95,1794162),(96,1058448728715903022),(97,6368961373794592712843636861444142),(98,27808651527870649867673622),(99,65893319920778401215143961),(100,284753715345052498620269723679),(101,6510963002542203947807878729392159),(102,710615365687965782955581202463),(104,284745856294081232413839851546),(106,4612095891077415190557),(108,102266125508655),(109,2150160748464657939917601346150427),(111,27505239346244884015308806),(112,127005875298350),(113,127004935774254),(114,6509830169),(116,8670987641972487200814),(118,12684992558),(119,11806479192865621991456),(120,1135012671697158205),(121,309514329630138468605683499040),(122,9664471073),(123,8265006123571777503265),(124,8671010108833265868823),(125,105563787370529),(126,11409891374),(127,123158188507169),(128,1040455772025569327),(129,104576695600647841765367834),(130,101716235460654),(131,8670987648019868377134),(132,127005875322926),(133,8634098642579073851438),(134,9298167925029865488417),(135,116562125734033),(136,842274846687969326),(137,9187537021624724111406),(138,1058448729051447342),(139,6936818037214422122542),(140,1121523315976249390),(141,129205234262062),(142,127005942538286),(143,1135036313881763886),(148,1967621539120206919593305221365786),(149,1917007),(150,1058472368820109358),(152,284754017687187867269845041178),(154,11437697482706760646694),(155,1040437628204556334),(156,34231515423619814515075923824446013471),(158,138553095626845),(159,1053969318881452078),(160,916146661986501892092209881143),(161,767592644287603506904402681881),(162,16644522142),(163,1523776),(164,2031802),(165,15100797085),(166,129205167063086),(167,2072762),(168,10671595673),(169,123157785853985),(170,136903292002418),(193,1116998273120706712),(204,1117019716349255887),(211,12282405017),(216,1058472921126355058),(219,1062978719843835950),(230,102816619053134),(233,19109802617489906538005272892369387551),(234,75264635128894884081279129),(236,47189460052425859396275059923991371802),(238,940872213068874023329333911624),(240,517249968773450285720801619279105248075823),(245,129206173704365),(250,6369444173129812637842476311650351),(256,10671595670),(272,309519768837001462063827255318),(281,71946777681972486200700469567958466566),(287,12148170866),(291,12550824050),(294,9150449851754554531870),(296,2332717292293651395036583345496090),(301,37783174906860529969782809),(314,9298140900131283918875),(337,869298093518168209),(339,12550840477),(362,127008694264015),(377,139100906021032),(399,963870386419859479),(417,188030649950359),(427,1135036313881780394),(433,129206643695786),(447,10604478497),(448,1121523315238363340),(452,123159664853081),(454,15906595021),(457,9298167939323516395550),(474,123159127916625),(485,123709286916241),(486,1916975),(495,120410819158130),(497,14295916658),(500,14430134386),(501,14698569842),(503,1099007517198532722),(546,136903762043084),(554,123709622419609),(555,75263491412736369298186390),(560,1008925627905581208),(563,1008911879848984609),(585,128653061382168),(611,11806208971389616259097),(616,129208120270962),(618,15436898419),(619,15705333875),(632,9298217486070337626226),(633,1884207),(634,136904701567183),(638,126035128862779262621941786),(641,136904366006386),(645,940939013525403961419945697309),(675,1008911880251736097),(679,127008023109815),(684,134154512908402),(688,8302021240248908120221),(695,1121520566325100658),(696,136905640812658),(703,1135041810500321395),(709,74961038587844394049863711),(712,136903627563122),(734,26105430022),(735,126458200187082),(736,26373865478),(737,213308745809960),(741,3449143),(742,3514655),(743,3547451),(754,3547421),(759,3547423),(764,3187043),(773,3383607),(777,3547447),(778,11812552750),(779,1008911880251637793),(789,3547457),(798,864778000075456545),(801,12349530271),(807,284755528881373903497283764246),(808,3514711),(830,29319808829440772280672285),(840,123708951281809),(844,124259109585010),(847,3416445),(849,9298140883638609731611),(854,1121520563573293170),(855,94905288935630121780789279),(857,7600923336367873310753),(858,139100771557490),(870,8486213926217247629345),(876,284753715308100463677694885914),(879,129205167038621),(883,136352328237113),(893,96718677800160054364004384),(899,19109802617489906722472713629464903711),(908,129205166981166),(924,12282232991),(927,1917134),(931,240186664156269352916145717279),(932,1884366),(933,8634040080387332194393),(948,1917158),(950,1008893188419747873),(960,8670960626971792859293),(962,13893189833),(966,3383583),(968,19647258430245742634549270),(971,11437373169657520209951),(974,10551947470165694996502),(977,3449209),(988,3383611),(992,8265123235304366096417),(997,103366643867802),(1002,55616786528941771532173456),(1004,119857237205085),(1005,11806479192865622130736),(1007,2629947),(1008,86441553801713007995387935),(1011,1310879),(1014,76170997623369657875005612),(1015,1139513522008596634),(1020,37783211921949166198521888),(1021,37783211921949166198456352),(1022,3383643),(1023,29319845736440270149992480),(1024,2842939),(1025,2580767),(1030,2629943),(1032,11843354666614263267366),(1036,3383639),(1040,96722736381093845670412320),(1044,27808651527870649867649046),(1045,1932094823784398922),(1050,3416411),(1051,8670987648019868508330),(1055,8265123215508995563547),(1059,11408908334),(1060,102816686727321),(1063,1135030266030686301),(1070,102816753819802),(1072,136354609979506),(1074,9298275992726473170974),(1086,299616551934913580619228512281),(1095,1396207697464320022),(1097,130306356666570),(1106,105565264421008),(1109,124259243876466),(1118,869297544567668850),(1121,1017933926604423282),(1133,1302561),(1141,136354475982937),(1160,10551929453568162258970),(1168,11585118263981107462186),(1169,869297544366366874),(1176,1135036313882026191),(1180,11409866798),(1181,7084369463005371957271),(1190,12987070831177367224352),(1193,1121499123700424818),(1195,11806479192865622130720),(1198,127008090284233),(1201,121510733349021),(1203,1121523315976560841),(1206,11806479192865622065184),(1207,12617998506),(1218,129208119681138),(1227,129206509478033),(1232,1747449987975569480),(1235,120960977182834),(1236,127008090284239),(1237,127008023109787),(1238,1058472920589369458),(1243,103366643630194),(1253,309514329630138468605683433504),(1254,1058472919582457970),(1260,102816485294234),(1261,136354878718135),(1266,124807925784691),(1272,1121520564580032626),(1274,106115557187752),(1278,100616455315570),(1284,128657491878086),(1298,1445686270402904102),(1304,86871082917935),(1317,105563720744993),(1320,139100771688618),(1322,123705729687702),(1324,71032952232058840738758770),(1325,138546586230899),(1330,120960977428594),(1338,1053968771273375951),(1343,8302025743848803926161),(1359,1135036313881641130),(1368,990912328102273181),(1374,9335110971468507898056),(1381,1139513522210095258),(1407,1040456322452676775),(1421,11812519982),(1429,1687599),(1432,119857236664347),(1444,98967926169768),(1448,10604380207),(1453,138548934877277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x55e3f088030d5d 0x2c637580970161 0x194c14580910059 0x942016c0410daa) (w 0x54407886e50d46 0x1d9c3ad83d7005a 0xb611880130e6e 0x1b0c49d84310c9d)) (q (w 0x1c8a020c6db02a2 0x3bc01b402d805a 0x186c3dc85cb0c46 0xa2c0488220806f) (w 0xc3440687968123 0x54004808a81df 0x1f7c18540098026 0x2c6c0de820d057e))) (q (q (w 0x3ec3b041599272 0x173c0fa87da81f7 0x56e16b862b0c26 0x1a1c3dc80250041) (w 0x255c110815b0c46 0x12fa010c2d70462 0x62c138402583c2 0x20dc4e640998132)) (q (w 0x1a74012830e82b7 0x37a012c6230cc6 0x26415f82c1037e 0x2204cc60b0f72) (w 0xa436840df8b5e 0x2a437c873104b6 0x37c009877b0e3a 0x57600a8009088a)))) (q (q (q (w 0x3661b780d90a3d 0xa240de8847000d 0x4ec01b80ef057e 0x1cc404582d70462) (w 0x4c3b0877b0e3a 0x1d3400a80df09b2 0x1c06c8b2a800f 0x37c299815d006f)) (q (w 0x1b4422980288117 0x1c7439886f904b6 0x2400980a90ef6 0xdc014c0df002a) (w 0x1cda01bc08b071a 0x9d436c408b8162 0x1be2054c6fd0eb6 0xafc30e85cd011a))) (q (q (w 0x4c04580a905ae 0x1d3438e823101be 0x37c54f81bd003a 0x1c1c3ad408d806e) (w 0x55c37c40a98dfa 0x2c6118874d0eae 0x1d34282808b0152 0x2bfa06cc4cd0462)) (q (w 0x24e407e822b00aa 0x145c06c86150fce 0x5406f8013011a 0xdc1cd83650e3a) (w 0x11ac40082be811b 0x374375839305ae 0x3be1eb82310db2 0x74c34283931055))))) (q (q (q (q (w 0x6f428d84cd0282 0x1f0408683d701de 0x49c3f382310a0a 0x4c1b2871d011a) (w 0x541cd803701be 0x15458d408d8e9a 0x1f9c3c284ed079e 0x248202ac3af0756)) (q (w 0x74c34386eb0b9e 0x3643e083d70282 0x1c7411880550152 0x146428f84cd037a) (w 0x4c1c0874d011a 0xdc00a80090a0a 0x1561cd80df0a66 0x1be409e81390009))) (q (q (w 0x1d5c3b0877b0e62 0x37c38e85050026 0x2574013832e800b 0x5443714027888a) (w 0x23604880d50da2 0x8c4013874d07ae 0x143bd87310eae 0x5400480130e3a)) (q (w 0x1f402a80df006e 0x13d400a40278026 0x55c3bd40558012 0x1543a6808b0eae) (w 0x1c7411880130df2 0x132048c0df006e 0x33c078884f0262 0x109c23080bb02a2)))) (q (q (q (w 0x22940d9857f0b2a 0x13b458d820d0456 0xd8c28c81bd09d2 0xeac1d789970026) (w 0xdac196889309ea 0x1c7404884f50e9a 0x9c01b80df0012 0x3dc2334091802a)) (q (w 0x4c4cb80910c2e 0x61c5124027804e 0x1b441458159061a 0x173c06140918146) (w 0x12fc07989cb0cda 0x4f416b8091076a 0x1cc43ab87610ef6 0x2343bd40918462))) (q (q (w 0x1d34398875707ae 0x1c7400282310122 0x1606f85050026 0x14046c0fb02a5) (w 0x9e01b8013004e 0xa1c14480990049 0x2c2148021085a 0x2e424382d70462)) (q (w 0x1c74398877b0eae 0x136428280130ec2 0xe6c06f8009002a 0x2cac010c013011a) (w 0x9e01b8027011b 0x1fc1b781eb0c29 0x3540204037804e 0x1543a6808b07ae)))))) (q (q (q (q (q (w 0x1cdc3948231090e 0x9a400987130e56 0x2682020c03701be 0x25c2fc8829085a) (w 0xf5c26780dd0192 0x8c43ad80a90dfa 0x8c40ab87568117 0x2c404540918e9a)) (q (w 0x1414020874d09b2 0xdc02a839b0e3a 0x1bca045c01501be 0x37c04587670122) (w 0x15438e8041006e 0x33c30581348117 0x61c4b680d10c46 0x185449c82d7041a))) (q (q (w 0x1543a6808b005a 0xdc020871d0462 0x9e01380df00fe 0x8601380010041) (w 0x845958029000d 0x1c0468004800f 0x242da80b70042 0x1ab4074832e800b)) (q (w 0x13444b381130a06 0x51c01a877a800f 0x16bc498871d000e 0x1437c800909a2) (w 0x1405f4007802a 0x1dec066879c8043 0x1cc4010804f0eae 0x3e400485af0026)))) (q (q (q (w 0x1437c80070e3a 0x54c003c01d002a 0x844c281208043 0x1c0938005002a) (w 0x5a002c0090b6a 0x143b440078b6a 0x5600985ba8013 0x4c03e80070df1)) (q (w 0x2244478068800f 0x9e22989a88043 0x1cfa014c14f0ef5 0x121c01e402d8002) (w 0xb43ab80650fc2 0x240a480270e9a 0x51c38e802905ae 0x9e00287710e7e))) (q (q (w 0x9c3688001018d 0x1439f8029028e 0x7642f28046804f 0x255c4b682870512) (w 0x13f40598625097e 0x1b8c5ad80d70252 0x54403d402d85ae 0x1d340008757005a)) (q (w 0x1dc401386f909ea 0x53c38e80290e7e 0x240a38149000a 0x1f400283cd0ec2) (w 0xa62d880278026 0x86002802114a9 0x1b3c01581430b11 0x1d5a015c74d0e96))))) (q (q (q (q (w 0x84015850b0002 0x1a7c3d1814b0dc6 0x182c3dc88190ffa 0xb5431186250c4e) (w 0x1cfc3bd87790df6 0x5c00486e70df2 0x9c38e82690026 0x16d40028029028e)) (q (w 0x600283cd004e 0x236c0004005800e 0x258c4d34001800a 0x44ed870c800b) (w 0x26000870c800f 0x2400bc0a70075 0x612003c007028a 0x185413f807f046e))) (q (q (w 0x16c10682850112 0x121c065896d12ae 0x1c74398877b0eae 0x24c401780130df2) (w 0x2400385af09aa 0x2ac0bc40218ec2 0x190c15680278542 0x2405381230402)) (q (w 0x1da400380130042 0x1d5c06e800e8043 0x16fc1b786f90e3a 0x2400380210b22) (w 0x804013400f8ed2 0x29c05686430fce 0x12c53a40278026 0x3c0048063004e)))) (q (q (q (w 0x472007c0070042 0x42458d8b490542 0x24010c0e1005e 0x2aa003c007001e) (w 0x1ce430b80bd034e 0x1c38681270026 0x472007c7690002 0x185c05e80ab053e)) (q (w 0x1c3409f81270e72 0x1c00780130002 0x1e0a285b50003 0x122007c0310001) (w 0x27f40398183035a 0x295400785b50c86 0x2400380a7024a 0x22000c0010026))) (q (q (w 0x2843ab400780ea 0x53c00087610ef6 0x1be438e8147000e 0x552000c1490b6a) (w 0x74000400787d2 0x542d781448003 0x40108748801f 0x4595800f0012)) (q (w 0x43a4400f803a 0x16d40a28009002e 0x60008b2b001e 0x4b400040098576) (w 0x4e09786f8801f 0x200ac23b0001 0xbbc000401785ca 0xa61768000804f))))))) (q (q (q (q (q (q (w 0x2015c1c70001 0x91c000402d810e 0xd60758000805f 0x201bc2e90001) (w 0xb1c000403b81ce 0x1061648000807b 0x2023c2f50001 0x1840004049859a)) (q (w 0x13e42480008097 0x202ac9f10001 0x1c64000405b820e 0x18e036800080c3) (w 0x2032c85d0001 0x27d4000406992de 0x1ee565800080db 0x203fc1110001))) (q (q (w 0x29940004087854e 0x22e08a80008113 0x2046c1170001 0x46c00040919562) (w 0x28606080008133 0x2051c9530001 0x6dc00040a79246 0x2ae0a680008153)) (q (w 0x202cc0590001 0x17400040ad9042 0x2c60e6800080bb 0x2059c2f30001) (w 0x22ac00040b794a2 0x2ee45e80008173 0x205fc11f0001 0x276400040c190c2)))) (q (q (q (w 0x31e35a80008187 0x2064c9b70001 0x2bc00040cb8f02 0x3361208000815f) (w 0x8ca041c0830001 0x1f2c00040098012 0x35636f800081a3 0x2047c08f0001)) (q (w 0x3f40c240018fde 0x18e061806301af 0xc3c38189110dd5 0x151a061c62b0bde) (w 0x1da2063c5b3018e 0x9c06b400f801e 0x2b614680ac81af 0x36624b83df08f5))) (q (q (w 0x614033810504f5 0xb401e802700d6 0x22c01e81ef017e 0x2c426a80a9019a) (w 0x1d24016800f0736 0x43bd400f8ed2 0x19f432786e3090e 0x2d43ab876111d6)) (q (w 0x6643a686f90e1a 0x1b8a013c0a109ae 0x4e3b08013014e 0x3c019802700fa) (w 0xb3c0698790804f 0x600080410dc6 0x292013c01f004d 0x2c6a033c18501c6))))) (q (q (q (q (w 0x28405d83170216 0x2045c0c10082 0x2d43ab8731051a 0x1d3437c870d0ef2) (w 0x16a42ac808907d2 0x10404585bb0b4a 0x31c00985ba8003 0x12c013801f0002)) (q (w 0x602480a10e7e 0x12c007801500cd 0xbc000802d09ae 0x1b2000c0630002) (w 0x123c3fc4013826e 0x1bc437e88650dae 0x27a00fc6eb049a 0x24442f5873111d6))) (q (q (w 0x16c4013c74d0e1a 0x33c37c84d70332 0x3c2d98001005a 0x1d5c41a81028083) (w 0x12648885e90ef6 0x1b8c033c6f90e1a 0xec00c804100db 0x3c0cc874d0ef2)) (q (w 0x4067802d09ae 0x16c401386f88083 0x1cfa013c7790b66 0xdfa020c02d0082) (w 0x10600080410076 0x4011c0cf0045 0x35a020c0410113 0x22e0208099016e)))) (q (q (q (w 0x8aa04fc0130b75 0x279405580ed0d22 0x27c009893901c6 0x3c04c808b06ae) (w 0x6400040138082 0x1cc440880ac8117 0x1840c3870d0ef2 0x16cc059803d045a)) (q (w 0x61201ec04100b2 0x109200bc05d002e 0x24e44f2806b00e6 0x4020801300b6) (w 0x1e43a640138116 0xb3c00b801f0026 0x16401d808b019e 0x104034803d0002))) (q (q (w 0x135c0cc80268027 0x3c00080cf0026 0x6643a6803b00da 0x135c00080cf001e) (w 0x4c39f808b0026 0x16e401d876c8027 0x1fc00b832300be 0x49c007813700ba)) (q (w 0x5c01d8a4a802f 0x22400980410002 0x38403084d68003 0x4e007800100ae) (w 0x4c268812b0161 0x6007800100ae 0x122009c02d0e7d 0xcc386875701a6)))))) (q (q (q (q (q (w 0x1d3404386f90dc6 0x61400a807b09ea 0x135c000804b0232 0x56009800f005a) (w 0x6142da80870a8d 0x3c01684d70232 0x5400085b70096 0x1d3200bc019002b)) (q (w 0x26ac009401f80ce 0x5c01d86e3003e 0x3c00a80cf0b5e 0xec2a340138002) (w 0x542db85b50026 0x1d32009c0630002 0xec00c89ab00da 0x33c00780010b5e))) (q (q (w 0x2743a040158026 0x213c37c87570ec2 0xec2d785b50dc6 0x400980150032) (w 0x16d42db8546802b 0x400a80130076 0x8342ae87fa8027 0xf442348b1b0ab2)) (q (w 0xc3a00ac651082a 0x20400a8629012a 0x1dec3ab80b50e62 0x16dc2da86f90e1a) (w 0xcf4002874d059e 0xcc407185af0672 0x3c009800100e2 0x3240178305011e)))) (q (q (q (w 0x61400985b70b5e 0x1603180010096 0x1f400280130045 0x1600085b70b6a) (w 0x197c379883f0185 0x109c026846b0ffe 0xd9458d8595041a 0x282408784ed09d2)) (q (w 0xf4405785710b6e 0xf8c04682cf00ca 0xfac42780070e9a 0x60404185b502aa) (w 0x16bc009800500aa 0x1d5a00ac00f0002 0x1f5437c831f018a 0x23a00bc84f02ee))) (q (q (w 0xfac0378017002a 0x16dc2da85af000e 0x984032815507a2 0x60404186e3011a) (w 0x28c0098001000a 0x1e0098001000a 0xdfc05e802903a9 0x1411f8571000e)) (q (w 0x400985b50b6e 0x7400780010042 0x2002c4f30003 0x16cc39840079656) (w 0x4e2c58000801f 0x3c2d780070df2 0x11ac06d84be801f 0x5624384291052))))) (q (q (q (q (w 0xb8420a88190049 0x10b421485c3066a 0x1d1c0058289050e 0x17043b0863b090e) (w 0x10c01f85b50b7a 0x1d5c1eb80970002 0x162c27a874d001a 0x14140ff81f90e62)) (q (w 0x1dec1cd84d90002 0xf34002800f000e 0x21f436840178002 0x664d48085084e) (w 0x643a688eb0135 0x16e452d8761090e 0x16dc3bc800d0eae 0x5c3bd839b0a0a))) (q (q (w 0xf34002800f000e 0x3638686f90002 0x1a007c0450001 0xab4027401789ea) (w 0x1d5c243800b0712 0x16d43a6876100ea 0x1c1cd877b002e 0x16bc00085390a7a)) (q (w 0x6600084f3001a 0x13cc006854f000d 0x11c068401f8002 0x16ec00587d90076) (w 0x1d34028876111d6 0x7c03a80310eae 0x6400680070736 0x2e00085390a7a)))) (q (q (q (w 0x21c0c2400d81fe 0x39407a86d10546 0xdc008876101aa 0x2c000800d00a6) (w 0x1cc40998038801b 0x16e4006800b000e 0x2e00e86f9001a 0x1d02006c4d10171)) (q (w 0x29fa007c6f9001e 0x127406588c3135a 0x49c525863d006a 0x4600581b109a2) (w 0x2c200cc53d0d99 0x140452c401f8a7e 0xac3f681850652 0x13440ad84d100aa))) (q (q (w 0x8e26880c08043 0x1a6455e83390201 0xe6c058800109a2 0x14005802f0016) (w 0x2013c007004b 0x9e0138029879a 0x1c01384f10799 0x131a013c0010016)) (q (w 0x1d5c14580030c52 0x1c3404986d10712 0x437c81b10e62 0xe6c0588017004e) (w 0x41e6800b000e 0xe6c0588013000a 0x1be40058731000e 0x400884928007)))))))) (q (q (q (q (w 0xc3988133017a 0x1cc400180010032 0xe005801b0df2 0xf3400585b70045) (w 0x1400180118002 0x4e25280ca8007 0x1c00584f10009 0x32002c007004a)) (q (w 0x15741f740078016 0x10a400a81dd07a2 0x198c4a684bf085a 0x17a43c688350d3e) (w 0x15ba006c4870a0a 0xcbc08084570686 0x265c0b28653050a 0x2d4459880090e8e))) (q (q (w 0x244402181f903fe 0x25c3ab877b001a 0x1d3437c80030002 0x1c01089670736) (w 0x1c3400584d10b5e 0x2c00087310126 0x1600084f3000a 0x4398858b001d)) (q (w 0x2c00f86f9000a 0x1e07f80058002 0x15841e58a310d65 0x24406c845506de) (w 0x424e80350026 0x292c0018007024e 0x403b800b000a 0x74014800b000e)))) (w 0x84f30022 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h55 h56 h59 h61 h67 h69 h73 h95 h120 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2571455 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1156,(R u98 Z2154 98),Z3509⟩,⟨(R u73 Z491 73),(R (R Z1392 u95 95) u123 123),Z2329,Z3835⟩,⟨Z707,Z1549,Z2682,(R (R Z4030 u56 56) u120 120)⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R Z3017 u114 114),(R u82 Z907 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1214,(R (R Z2219 u111 111) u123 123),Z3613⟩,⟨Z544,Z1424,Z2362,Z3875⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u128 Z1652 128),(R (R Z2752 u119 119) u125 125),Z4063⟩,⟨(R u18 Z974 18),(R u55 (R u7 Z1968 7) 55),(R u128 Z3214 128),(R u18 Z974 18)⟩⟩,⟨⟨(R u7 Z315 7),(R u73 Z1273 73),Z2247,Z3670⟩,⟨Z606,(R (R Z1470 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3923⟩,⟨Z790,(R (R Z1795 u67 67) u97 97),Z2912,(R (R Z4110 u56 56) u120 120)⟩,⟨(R Z1046 u17 17),Z2041,Z3319,(R Z1046 u17 17)⟩⟩,⟨⟨Z405,(R u82 Z1331 82),Z2271,Z3756⟩,⟨(R u73 Z645 73),Z1515,(R u55 Z2606 55),Z3956⟩,⟨Z812,(R u98 Z1839 98),Z2969,(R (R Z4137 u56 56) u120 120)⟩,⟨(R u82 Z1103 82),(R u73 Z2097 73),Z3452,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2163 98),Z3560⟩,⟨Z512,Z1399,Z2333,Z3848⟩,⟨Z717,Z1617,(R u55 Z2704 55),Z4041⟩,⟨Z926,(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64),Z926⟩⟩,⟨⟨(R u1 Z213 1),(R Z1230 u120 120),Z2224,Z3618⟩,⟨(R u73 Z551 73),Z1428,Z2368,Z3881⟩,⟨Z778,(R u98 Z1735 98),Z2773,Z4069⟩,⟨Z995,(R (R Z2005 u111 111) u119 119),(R u128 Z3219 128),Z995⟩⟩,⟨⟨Z353,(R Z1283 u81 81),Z2254,Z3706⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),(R u128 Z2480 128),Z3930⟩,⟨Z794,(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z4115⟩,⟨Z1064,Z2052,Z3328,Z1064⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1341,Z2283,Z3762⟩,⟨(R u73 Z651 73),Z1529,Z2623,Z3965⟩,⟨Z816,Z1880,(R Z2990 u50 50),Z4153⟩,⟨(R u82 Z1114 82),(R u73 Z2106 73),Z3462,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z184,Z1187,(R (R Z2193 u47 47) u59 59),Z3578⟩,⟨Z522,Z1404,Z2342,Z3860⟩,⟨Z721,(R (R Z1631 u31 31) u64 64),(R u55 Z2716 55),Z4049⟩,⟨Z950,(R u98 Z1942 98),(R u128 Z3116 128),Z950⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1248,Z2230,Z3633⟩,⟨Z565,Z1436,Z2375,Z3903⟩,⟨Z782,Z1746,Z2789,(R (R Z4075 u56 56) u120 120)⟩,⟨(R u82 Z1000 82),Z2011,(R u128 (R u127 Z3293 127) 128),(R u82 Z1000 82)⟩⟩,⟨⟨Z395,(R u18 Z1302 18),Z2258,Z3722⟩,⟨Z621,Z1501,Z2525,(R (R Z3936 u56 56) u120 120)⟩,⟨Z804,(R u34 Z1812 34),Z2947,Z4124⟩,⟨(R u18 Z1077 18),Z2064,Z3341,(R u18 Z1077 18)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1367 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3774⟩,⟨Z660,Z1534,(R (R Z2642 u119 119) u123 123),Z3971⟩,⟨Z820,(R (R Z1900 u69 69) u97 97),Z2995,(R (R Z4158 u56 56) u120 120)⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),Z3488,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z1205 u56 56),Z2205,Z3591⟩,⟨Z532,Z1413,Z2357,Z3866⟩,⟨(R u7 Z735 7),(R u128 Z1648 128),(R (R Z2747 u119 119) u125 125),Z4056⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64),(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u7 Z308 7),Z1265,Z2236,Z3641⟩,⟨Z591,Z1446,Z2435,(R (R Z3914 u56 56) u120 120)⟩,⟨Z786,Z1778,(R u63 (R u55 Z2821 55) 63),Z4103⟩,⟨(R u82 Z1010 82),Z2029,(R u128 (R u127 Z3300 127) 128),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1319 82),Z2267,Z3735⟩,⟨Z632,Z1507,Z2594,Z3945⟩,⟨Z808,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z4131⟩,⟨(R u18 Z1088 18),(R (R Z2088 u9 9) u33 33),Z3417,(R u18 Z1088 18)⟩⟩,⟨⟨Z459,Z1381,(R Z2324 u111 111),Z3816⟩,⟨Z694,Z1540,Z2655,(R (R Z3977 u56 56) u120 120)⟩,⟨Z829,(R u34 Z1906 34),(R Z3012 u114 114),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R u34 Z2137 34),Z3495,(R u55 (R u7 Z1139 7) 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1176 u71 71) u95 95),(R u98 Z2157 98),Z3521⟩,⟨(R u73 Z492 73),(R (R Z1393 u95 95) u123 123),Z2330,Z3837⟩,⟨Z713,Z1550,(R (R Z2699 u114 114) u120 120),Z4035⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z3071,(R u82 Z910 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1216,(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨Z545,Z1425,Z2363,Z3876⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R Z1653 u95 95),Z2753,Z4064⟩,⟨(R u18 Z981 18),(R u55 (R u7 Z1974 7) 55),(R u128 Z3215 128),(R u18 Z981 18)⟩⟩,⟨⟨(R u7 Z317 7),Z1274,Z2250,Z3690⟩,⟨Z611,(R (R Z1471 u31 31) u61 61),(R u128 Z2473 128),Z3925⟩,⟨Z791,(R (R Z1796 u67 67) u97 97),Z2922,Z4112⟩,⟨Z1051,Z2042,Z3321,Z1051⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u82 Z1332 82),Z2272,Z3758⟩,⟨Z647,Z1516,(R u55 Z2607 55),(R (R Z3957 u56 56) u120 120)⟩,⟨Z813,(R u98 Z1840 98),Z2977,Z4138⟩,⟨(R u82 Z1107 82),(R u73 Z2100 73),Z3456,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2166,Z3572⟩,⟨Z517,Z1400,Z2335,Z3849⟩,⟨Z718,(R (R Z1628 u31 31) u64 64),Z2710,Z4045⟩,⟨Z934,(R u98 Z1936 98),(R u128 Z3109 128),Z934⟩⟩,⟨⟨Z262,(R Z1234 u120 120),Z2227,Z3619⟩,⟨(R u73 Z554 73),Z1429,Z2370,Z3895⟩,⟨Z779,(R u98 Z1736 98),(R (R Z2776 u50 50) u56 56),Z4070⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3222,(R u82 Z997 82)⟩⟩,⟨⟨Z372,Z1288,Z2255,Z3716⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),(R Z2483 u111 111),Z3931⟩,⟨Z795,(R u34 Z1803 34),(R (R Z2935 u59 59) u61 61),Z4119⟩,⟨(R (R Z1070 u69 69) u81 81),Z2055,Z3333,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1363 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3763⟩,⟨Z654,Z1530,Z2630,Z3966⟩,⟨Z817,Z1881,(R Z2991 u50 50),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u82 Z1115 82),(R u73 Z2109 73),Z3463,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z185,Z1190,(R (R Z2195 u47 47) u59 59),Z3579⟩,⟨Z529,Z1406,Z2344,Z3861⟩,⟨Z722,(R u128 Z1645 128),Z2733,Z4050⟩,⟨Z952,(R u98 Z1943 98),Z3117,Z952⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1260 u9 9) u17 17),Z2231,Z3635⟩,⟨Z581,Z1437,Z2376,Z3906⟩,⟨Z783,Z1754,(R (R Z2805 u114 114) u120 120),Z4076⟩,⟨(R u82 Z1007 82),Z2016,(R u128 (R u127 Z3294 127) 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z398,(R u18 Z1303 18),Z2259,Z3724⟩,⟨Z622,Z1502,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3938⟩,⟨Z805,(R u98 Z1826 98),Z2958,Z4127⟩,⟨(R u18 Z1081 18),Z2065,Z3352,(R u18 Z1081 18)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1369,Z2307,Z3784⟩,⟨(R u73 Z663 73),Z1535,(R (R Z2645 u119 119) u123 123),Z3972⟩,⟨Z821,(R (R Z1901 u69 69) u97 97),Z2997,Z4160⟩,⟨Z1129,(R u34 Z2131 34),Z3489,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1210,Z2211,Z3593⟩,⟨(R u73 Z539 73),Z1415,Z2358,Z3868⟩,⟨(R (R Z747 u31 31) u47 47),Z1649,(R (R Z2748 u119 119) u125 125),Z4060⟩,⟨(R (R Z967 u67 67) u81 81),Z1958,(R (R Z3199 u61 61) u64 64),(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u7 Z309 7),(R u73 Z1267 73),Z2240,Z3644⟩,⟨Z598,Z1447,(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨Z787,Z1780,(R u63 (R u55 Z2823 55) 63),Z4104⟩,⟨(R u82 Z1011 82),(R Z2032 u56 56),(R u128 (R Z3316 u120 120) 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1323 82),Z2268,Z3737⟩,⟨Z633,Z1509,Z2597,Z3946⟩,⟨Z809,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4132⟩,⟨(R u18 Z1089 18),Z2093,Z3418,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z1388 u95 95),(R (R Z2325 u111 111) u125 125),Z3817⟩,⟨Z695,Z1542,Z2656,Z3979⟩,⟨(R u18 Z894 18),(R u34 Z1910 34),(R Z3013 u114 114),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u55 Z1142 55),(R u98 Z2145 98),Z3496,(R u55 Z1142 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3525⟩,⟨Z497,Z1394,Z2331,Z3840⟩,⟨Z714,Z1552,Z2700,Z4039⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1918 34),(R (R Z3092 u59 59) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z211 1),Z1222,(R (R Z2222 u111 111) u123 123),Z3615⟩,⟨Z548,Z1426,Z2364,Z3878⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1719 34),Z2761,Z4067⟩,⟨(R u18 Z983 18),(R u55 (R u7 Z1977 7) 55),(R u128 Z3216 128),(R u18 Z983 18)⟩⟩,⟨⟨(R u7 Z320 7),(R u73 Z1277 73),Z2252,Z3691⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),(R u128 Z2475 128),Z3928⟩,⟨Z792,Z1799,Z2932,Z4113⟩,⟨Z1053,Z2044,Z3325,Z1053⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u82 Z1334 82),Z2274,Z3759⟩,⟨Z648,Z1527,(R u55 Z2613 55),Z3960⟩,⟨Z814,Z1852,Z2978,Z4139⟩,⟨(R u82 Z1109 82),Z2102,Z3458,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1182,Z2170,Z3574⟩,⟨Z518,Z1401,Z2337,Z3854⟩,⟨Z719,(R (R Z1629 u31 31) u64 64),(R u55 Z2712 55),(R (R Z4046 u56 56) u120 120)⟩,⟨(R Z940 u17 17),(R u98 Z1937 98),(R u128 Z3110 128),(R Z940 u17 17)⟩⟩,⟨⟨Z287,Z1235,Z2228,Z3620⟩,⟨Z557,Z1430,Z2371,Z3896⟩,⟨Z780,(R u98 Z1739 98),Z2787,Z4073⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z3228 u125 125),(R u82 Z998 82)⟩⟩,⟨⟨Z391,(R u18 Z1290 18),Z2256,Z3718⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),Z2488,Z3934⟩,⟨Z796,(R u34 Z1810 34),(R (R Z2938 u59 59) u61 61),(R (R Z4120 u56 56) u120 120)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2058 u120 120),Z3337,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1364 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3764⟩,⟨(R u73 Z656 73),Z1532,Z2636,Z3969⟩,⟨Z818,Z1886,Z2992,Z4155⟩,⟨(R u82 Z1119 82),Z2117,Z3465,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1196,(R (R Z2196 u47 47) u59 59),Z3582⟩,⟨Z530,Z1411,Z2345,Z3863⟩,⟨Z723,Z1646,Z2736,Z4053⟩,⟨Z961,(R u98 Z1944 98),(R Z3121 u123 123),Z961⟩⟩,⟨⟨(R u7 Z302 7),Z1262,Z2232,Z3637⟩,⟨Z588,Z1439,Z2380,Z3909⟩,⟨Z784,(R Z1769 u33 33),(R u63 (R u55 Z2817 55) 63),Z4077⟩,⟨(R u82 Z1008 82),Z2020,(R u128 (R u127 Z3296 127) 128),(R u82 Z1008 82)⟩⟩,⟨⟨Z399,(R u18 Z1306 18),Z2262,Z3726⟩,⟨Z626,Z1503,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3939⟩,⟨Z806,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4128⟩,⟨(R u18 Z1082 18),Z2070,Z3385,(R u18 Z1082 18)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1370,Z2311,Z3794⟩,⟨(R Z668 u69 69),Z1536,(R (R Z2646 u119 119) u123 123),Z3975⟩,⟨Z825,(R (R Z1903 u69 69) u97 97),Z2998,Z4161⟩,⟨Z1130,(R u34 Z2132 34),Z3491,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z1211,(R (R Z2217 u111 111) u123 123),Z3595⟩,⟨(R u73 Z541 73),Z1421,Z2359,Z3873⟩,⟨(R (R Z771 u71 71) u95 95),(R u128 Z1650 128),(R Z2749 u119 119),(R (R Z4061 u56 56) u120 120)⟩,⟨Z970,(R u55 Z1961 55),(R (R Z3200 u61 61) u64 64),Z970⟩⟩,⟨⟨(R u7 Z310 7),Z1268,Z2241,Z3651⟩,⟨Z599,Z1453,(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z788,Z1789,(R u63 (R u55 Z2824 55) 63),Z4105⟩,⟨Z1023,(R Z2034 u56 56),Z3317,Z1023⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1325 82),Z2269,Z3739⟩,⟨Z634,Z1510,(R u55 Z2600 55),Z3951⟩,⟨Z810,(R u98 Z1837 98),Z2965,Z4135⟩,⟨(R u18 Z1094 18),(R u73 Z2094 73),Z3437,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3823⟩,⟨Z705,Z1545,(R (R Z2670 u50 50) u56 56),Z3980⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),(R Z3015 u114 114),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R u98 Z2148 98),Z3498,(R u55 (R u7 Z1145 7) 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2161 98),Z3546⟩,⟨Z498,Z1395,Z2332,Z3841⟩,⟨Z715,Z1606,(R u55 Z2703 55),Z4040⟩,⟨Z917,(R u34 Z1924 34),(R (R Z3094 u59 59) u64 64),Z917⟩⟩,⟨⟨(R u1 Z212 1),Z1225,Z2223,Z3616⟩,⟨(R u73 Z550 73),Z1427,Z2365,Z3879⟩,⟨Z777,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2762,Z4068⟩,⟨(R u18 Z985 18),Z1985,(R u128 Z3217 128),(R u18 Z985 18)⟩⟩,⟨⟨(R u7 Z323 7),(R u73 Z1280 73),Z2253,Z3697⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),(R u128 Z2477 128),Z3929⟩,⟨Z793,(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z4114⟩,⟨Z1058,Z2046,Z3327,Z1058⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1337,Z2275,Z3760⟩,⟨(R u73 Z650 73),Z1528,(R Z2618 u59 59),Z3964⟩,⟨Z815,(R Z1875 u33 33),(R Z2989 u50 50),Z4140⟩,⟨(R u82 Z1113 82),(R u73 Z2103 73),Z3460,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z1184,(R (R Z2191 u47 47) u59 59),Z3575⟩,⟨Z519,Z1403,Z2339,Z3858⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),(R u55 Z2713 55),Z4048⟩,⟨Z948,(R u98 Z1938 98),(R u128 Z3115 128),Z948⟩⟩,⟨⟨Z288,Z1236,Z2229,Z3632⟩,⟨(R Z563 u67 67),Z1432,Z2374,Z3897⟩,⟨Z781,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788,Z4074⟩,⟨(R u82 Z999 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u128 (R u127 Z3291 127) 128),(R u82 Z999 82)⟩⟩,⟨⟨Z392,(R u18 Z1297 18),Z2257,Z3719⟩,⟨Z618,Z1500,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3935⟩,⟨Z797,(R u34 Z1811 34),Z2946,Z4122⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2063 u120 120),Z3339,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1366 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3765⟩,⟨(R u73 Z657 73),Z1533,(R (R Z2641 u119 119) u123 123),Z3970⟩,⟨Z819,Z1892,Z2994,Z4157⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),Z3467,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1199,Z2198,Z3589⟩,⟨Z531,Z1412,Z2356,Z3864⟩,⟨Z724,(R u128 Z1647 128),Z2745,Z4055⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1948 98),Z3177,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R u7 Z305 7),(R u73 Z1264 73),Z2233,Z3639⟩,⟨Z590,Z1440,Z2381,Z3913⟩,⟨Z785,Z1777,(R u63 (R u55 Z2820 55) 63),Z4078⟩,⟨(R u82 Z1009 82),Z2026,(R u128 (R u127 Z3297 127) 128),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1316 82),Z2265,Z3733⟩,⟨Z628,Z1504,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3940⟩,⟨Z807,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),(R (R Z4129 u56 56) u120 120)⟩,⟨(R u18 Z1087 18),Z2076,Z3412,(R u18 Z1087 18)⟩⟩,⟨⟨(R u73 Z455 73),Z1375,(R (R Z2323 u111 111) u125 125),Z3813⟩,⟨Z671,Z1538,Z2647,Z3976⟩,⟨Z827,Z1905,Z3001,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u7 Z1135 7),(R u34 Z2135 34),Z3493,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z1213,(R Z2218 u111 111),Z3596⟩,⟨(R u73 Z542 73),Z1423,Z2361,Z3874⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 Z1651 128),(R (R Z2750 u119 119) u125 125),Z4062⟩,⟨(R u18 Z971 18),(R u55 Z1964 55),(R (R Z3201 u61 61) u64 64),(R u18 Z971 18)⟩⟩,⟨⟨(R u7 Z314 7),(R u73 Z1271 73),Z2242,Z3661⟩,⟨Z601,(R (R Z1469 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3919⟩,⟨Z789,(R (R Z1794 u67 67) u97 97),(R u63 (R u55 Z2826 55) 63),Z4108⟩,⟨Z1025,Z2039,Z3318,Z1025⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1329 82),Z2270,Z3741⟩,⟨Z638,Z1513,(R u55 Z2601 55),Z3952⟩,⟨Z811,(R u98 Z1838 98),Z2966,Z4136⟩,⟨(R u18 Z1095 18),Z2096,Z3439,(R u18 Z1095 18)⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1390 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3833⟩,⟨Z706,Z1548,Z2681,Z4025⟩,⟨(R u82 Z906 82),(R u34 Z1912 34),(R Z3016 u114 114),(R u82 Z906 82)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R u98 Z2151 98),Z3505,(R u55 (R u7 Z1148 7) 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

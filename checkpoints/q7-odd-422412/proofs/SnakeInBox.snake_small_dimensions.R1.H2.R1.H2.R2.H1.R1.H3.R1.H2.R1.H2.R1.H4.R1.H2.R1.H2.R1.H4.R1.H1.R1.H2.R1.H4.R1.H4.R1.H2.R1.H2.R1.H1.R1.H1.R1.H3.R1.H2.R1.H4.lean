import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92487031319405306755432466) (lf 13429734148748914294828) (lf 13825064995)) (node (lf 30238247673875) (lf 1414162721943142426) (lf 3285391) (lf 15435874394)) (node (lf 2214846481) (lf 13826089098) (lf 3211591) (lf 2214846481)) (node (lf 90068884478223274941366282) (lf 6376054863) (lf 86871082516496) (lf 90068884478223274941366282))) (node (node (lf 13356032135) (lf 12685058227) (lf 132506990543024) (lf 11677679662)) (node (lf 118208171548823) (lf 1499311) (lf 3408159) (lf 133057014022256)) (node (lf 1859747) (lf 1712335) (lf 3490139) (lf 1859747)) (node (lf 7315365933) (lf 893029) (lf 86871619387416) (lf 7315365933))) (node (node (lf 2080514059) (lf 101717107957911) (lf 66528306159701) (lf 136351656640566)) (node (lf 17044376608787) (lf 1630279) (lf 3359023) (lf 17044376608787)) (node (lf 56628540137479) (lf 63227757748243) (lf 3178861) (lf 56628540137479)) (node (lf 11879702695) (lf 62129454243881) (lf 286748) (lf 11879702695))) (node (node (lf 3422740499) (lf 8120639513) (lf 16712106168) (lf 117661569302606)) (node (lf 102265185853578) (lf 1630345) (lf 3391803) (lf 102265185853578)) (node (lf 11879653543) (lf 118211594469526) (lf 3252619) (lf 11879653543)) (node (lf 132503030849705) (lf 58830516477995) (lf 95668115193886) (lf 132503030849705)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 16175177901) (lf 737315)) (node (lf 30238247673863) (lf 4094124085) (lf 3449251) (lf 16643981402)) (node (lf 2214797329) (lf 7315529805) (lf 3342667) (lf 2214797329)) (node (lf 129204361715851) (lf 1704096) (lf 100065222246416) (lf 129204361715851))) (node (node (lf 1138699) (lf 16443187381) (lf 64329148424243) (lf 131953073193006)) (node (lf 118209782145171) (lf 4094107697) (lf 3178789) (lf 118209782145171)) (node (lf 1417379) (lf 14027448465) (lf 3162467) (lf 1417379)) (node (lf 12685025453) (lf 57731273252903) (lf 102264782405656) (lf 12685025453))) (node (node (lf 5301985297) (lf 12282290327) (lf 13724918087123332661300) (lf 12483076154)) (node (lf 50029725442067) (lf 12027664488512300269574) (lf 3211569) (lf 50029725442067)) (node (lf 127005875314855) (lf 14363025554) (lf 3375473) (lf 127005875314855)) (node (lf 3288719405) (lf 13282196226605860028456) (lf 12482723868) (lf 3288719405))) (node (node (lf 10134659219) (lf 136901614297257) (lf 1941693) (lf 128656685744206)) (node (lf 1302559) (lf 127557309087880) (lf 3277117) (lf 1302559)) (node (lf 15637815465) (lf 66526426882073) (lf 3187075) (lf 15637815465)) (node (lf 797232803100295312) (lf 1630361895557480490) (lf 117658348077086) (lf 797232803100295312)))) (node (node (node (lf 188423) (lf 3825639475) (lf 62129722695729) (lf 16107044899)) (node (lf 47832446984211) (lf 4094009373) (lf 3383707) (lf 16241279077)) (node (lf 88521290481808) (lf 12322848423588720623686) (lf 3408215) (lf 88521290481808)) (node (lf 8633913990596238000266) (lf 106994141352965631956762658) (lf 9664413712) (lf 8633913990596238000266))) (node (node (lf 614411) (lf 31339772796967) (lf 1666395090623021106) (lf 113261912113206)) (node (lf 31337759301653) (lf 1441222253529727008) (lf 3309861) (lf 31337759301653)) (node (lf 98967590600866) (lf 16174948497) (lf 3424615) (lf 98967590600866)) (node (lf 15906218125) (lf 1612345298024710182) (lf 10201284632) (lf 15906218125))) (node (node (lf 3154370567) (lf 3825655833) (lf 16712114357) (lf 133053390143546)) (node (lf 50029859659795) (lf 13893165191) (lf 3359031) (lf 50029859659795)) (node (lf 8486322021408760414342) (lf 1761367) (lf 3359091) (lf 8486322021408760414342)) (node (lf 62125695688721) (lf 16712016103) (lf 827420) (lf 62125695688721))) (node (node (lf 14161207443) (lf 833265998702641304) (lf 8658034801) (lf 14362034262)) (node (lf 10805829783) (lf 58829979623499) (lf 3473729) (lf 10805829783)) (node (lf 32438747504683) (lf 50033349713947) (lf 3383707) (lf 32438747504683)) (node (lf 63225878454323) (lf 129758144512170) (lf 128653464518686) (lf 63225878454323)))) (node (node (node (lf 4764917767) (lf 3825639445) (lf 13577380161131920359472) (lf 100067235512366)) (node (lf 47832446984199) (lf 103916332548268) (lf 3391773) (lf 136354877866086)) (node (lf 811043) (lf 13893189830) (lf 3359067) (lf 811043)) (node (lf 7315234859) (lf 133056343859362) (lf 131951059927056) (lf 7315234859))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 134156727894194) (lf 126456051843126)) (node (lf 828746454143238280) (lf 614467) (lf 3309863) (lf 828746454143238280)) (node (lf 56628540153895) (lf 63228026200147) (lf 3342697) (lf 56628540153895)) (node (lf 3288719399) (lf 127558852591782) (lf 131951596797976) (lf 3288719399))) (node (node (lf 9961593105863934033926) (lf 3825639449) (lf 13872528070710125068344) (lf 737347)) (node (lf 50031738707987) (lf 118211393151111) (lf 3506487) (lf 50031738707987)) (node (lf 7046766631) (lf 12617996333166656798742) (lf 3178869) (lf 7046766631)) (node (lf 7583703081) (lf 16175145129) (lf 16241279004) (lf 7583703081))) (node (node (lf 29139004497941) (lf 33539064487963) (lf 3187075) (lf 131955757547606)) (node (lf 18144022470673) (lf 58829979607051) (lf 3227973) (lf 18144022470673)) (node (lf 58827831894059) (lf 12765570287405265141786) (lf 3506559) (lf 58827831894059)) (node (lf 63225610002451) (lf 62129722712141) (lf 11677319203) (lf 63225610002451))))) (node (node (node (node (lf 1138823) (lf 133602945179827) (lf 16175177963) (lf 13825761358)) (node (lf 17044108140551) (lf 12685107371) (lf 3293443) (lf 15704342618)) (node (lf 18143888220177) (lf 15705137290) (lf 3293511) (lf 18143888220177)) (node (lf 90068884532266470469812234) (lf 6376054815) (lf 9663963152) (lf 90068884532266470469812234))) (node (node (lf 1188972292932182022) (lf 16443154611) (lf 132506722107568) (lf 11677769774)) (node (lf 118207768879239) (lf 1499295) (lf 3440927) (lf 136355548954736)) (node (lf 368681) (lf 16174948559) (lf 3539291) (lf 368681)) (node (lf 11879686315) (lf 958565) (lf 10200834072) (lf 11879686315))) (node (node (lf 2080514055) (lf 12416639143) (lf 66528306159669) (lf 113262180548666)) (node (lf 17044376608779) (lf 56630687948871) (lf 3440943) (lf 17044376608779)) (node (lf 88858040197222780681601030) (lf 63228026183699) (lf 3244397) (lf 88858040197222780681601030)) (node (lf 11745452199) (lf 66527500754985) (lf 1335324) (lf 11745452199))) (node (node (lf 5570224147) (lf 94300641405253634983526424) (lf 16712007864) (lf 13825163342)) (node (lf 33537319477275) (lf 1908945) (lf 3473723) (lf 33537319477275)) (node (lf 12416524455) (lf 14430126230) (lf 3375481) (lf 12416524455)) (node (lf 132503030849681) (lf 1630362445917470794) (lf 100066161770526) (lf 132503030849681)))) (node (node (node (lf 1335435) (lf 6863008549520194945170) (lf 131957302050988) (lf 1335386)) (node (lf 47832447000599) (lf 4094124077) (lf 3482023) (lf 15435874405)) (node (lf 10805829785) (lf 1695823) (lf 3457359) (lf 10805829785)) (node (lf 129205167022219) (lf 1859683) (lf 102264245534736) (lf 129205167022219))) (node (node (lf 106507) (lf 12685058197) (lf 1666395641519816786) (lf 133052584837166)) (node (lf 118209782210711) (lf 4094107681) (lf 3195173) (lf 118209782210711)) (node (lf 1417385) (lf 132505178595473) (lf 3309923) (lf 1417385)) (node (lf 15906250925) (lf 1612345848116297798) (lf 10201096216) (lf 15906250925))) (node (node (lf 3154370571) (lf 1515577) (lf 16712114419) (lf 126456320278586)) (node (lf 50029725442059) (lf 12027736546106338197510) (lf 3162419) (lf 50029725442059)) (node (lf 127004935774343) (lf 16242073746) (lf 3441009) (lf 127004935774343)) (node (lf 3288719401) (lf 136905372803303) (lf 13825064988) (lf 3288719401))) (node (node (lf 10403094675) (lf 136901614297241) (lf 16376496316) (lf 131955220676686)) (node (lf 2214846491) (lf 1663051) (lf 3350935) (lf 2214846491)) (node (lf 12416524425) (lf 1549304248486494232) (lf 3219847) (lf 12416524425)) (node (lf 1466419) (lf 130307900334251) (lf 10603937822) (lf 1466419)))) (node (node (node (lf 319495) (lf 4094074931) (lf 13577380161132188991568) (lf 16107462768)) (node (lf 30238650327047) (lf 11658617006051033448476) (lf 3178761) (lf 16643981413)) (node (lf 319523) (lf 114363102478534) (lf 3424599) (lf 319523)) (node (lf 1417261) (lf 106994141370980030466244642) (lf 9664503824) (lf 1417261))) (node (node (lf 2885902347) (lf 31339772796951) (lf 134706483716307) (lf 117659958689846)) (node (lf 84626873552489231146975240) (lf 1441222253529661472) (lf 3326245) (lf 84626873552489231146975240)) (node (lf 1368103) (lf 16174948497) (lf 3457383) (lf 1368103)) (node (lf 1433647) (lf 128108608413863) (lf 10201374744) (lf 1433647))) (node (node (lf 5301854215) (lf 8120639543) (lf 136355885498548) (lf 136351925076026)) (node (lf 32437673615371) (lf 15503909063) (lf 3408183) (lf 32437673615371)) (node (lf 1384489) (lf 47834326425623) (lf 3391859) (lf 1384489)) (node (lf 3288702993) (lf 136904835915945) (lf 15435874332) (lf 3288702993))) (node (node (lf 14161240211) (lf 1116994424628740264) (lf 1056889) (lf 14362124374)) (node (lf 87971601793174) (lf 58829979639883) (lf 3522881) (lf 87971601793174)) (node (lf 58827026571307) (lf 1558297154224275530) (lf 3408255) (lf 58827026571307)) (node (lf 63225475784723) (lf 129758144315562) (lf 131951999451166) (lf 63225475784723)))) (node (node (node (lf 4765048839) (lf 7852204085) (lf 132507057856689) (lf 102266258800686)) (node (lf 87421443301523) (lf 1532087) (lf 3490077) (lf 131957099724906)) (node (lf 1368227) (lf 1712209) (lf 3391835) (lf 1368227)) (node (lf 4094042157) (lf 133056612294818) (lf 133050571571216) (lf 4094042157))) (node (node (lf 909820593553113227) (lf 1396146674501828630) (lf 134156727763122) (lf 128655075131446)) (node (lf 828750302635278472) (lf 680003) (lf 3162411) (lf 828750302635278472)) (node (lf 30239724199943) (lf 63227623530515) (lf 3359083) (lf 30239724199943)) (node (lf 3154468903) (lf 127008761233574) (lf 133051108442136) (lf 3154468903))) (node (node (lf 936845489248239752) (lf 8120639541) (lf 13872528070709319761976) (lf 15704342595)) (node (lf 50031738707979) (lf 127007486173319) (lf 3522871) (lf 50031738707979)) (node (lf 3825606697) (lf 12617996332616565440534) (lf 3277173) (lf 3825606697)) (node (lf 7583703057) (lf 16712016041) (lf 16643981340) (lf 7583703057))) (node (node (lf 12080816274) (lf 1414163272303001642) (lf 3195139) (lf 133055269191766)) (node (lf 2214846493) (lf 99739700883462732043010058) (lf 3293509) (lf 2214846493)) (node (lf 58827026554891) (lf 6376087639) (lf 3539327) (lf 58827026554891)) (node (lf 63225878437907) (lf 62129722712109) (lf 12214255651) (lf 63225878437907))))) (node (node (node (node (lf 1204359) (lf 133603213615283) (lf 132507057873069) (lf 14362001443)) (node (lf 30238650343447) (lf 846779546229620890) (lf 3326211) (lf 16107044954)) (node (lf 2214830105) (lf 5436448843) (lf 3342663) (lf 2214830105)) (node (lf 129204361732267) (lf 6375989279) (lf 10939924496) (lf 129204361732267))) (node (node (lf 10268844169) (lf 12685090997) (lf 1085497268139327664) (lf 126455514972206)) (node (lf 118209782161559) (lf 1433759) (lf 3490079) (lf 136355683172466)) (node (lf 10773348927599370633250) (lf 14027448465) (lf 3318163) (lf 10773348927599370633250)) (node (lf 12684992683) (lf 1892455) (lf 95667712540696) (lf 12684992683))) (node (node (lf 3154370577) (lf 12282388647) (lf 64329148440629) (lf 117660227125306)) (node (lf 32437673631771) (lf 47834057990151) (lf 3457327) (lf 32437673631771)) (node (lf 88859811084653856798556166) (lf 102157552558725185994768402) (lf 3342701) (lf 88859811084653856798556166)) (node (lf 96768768688294) (lf 66528037642281) (lf 11677319196) (lf 96768768688294))) (node (node (lf 3422773267) (lf 136901614297269) (lf 136905574121656) (lf 13825253454)) (node (lf 10478020867438799962132) (lf 1712265) (lf 3506491) (lf 10478020867438799962132)) (node (lf 15637749927) (lf 118211594469526) (lf 3424633) (lf 15637749927)) (node (lf 132503030833297) (lf 1630362445917470762) (lf 102265185058846) (lf 132503030833297)))) (node (node (node (lf 1335443) (lf 8929043885775664726162) (lf 1974385) (lf 15435874339)) (node (lf 30238650327059) (lf 4094124061) (lf 3514795) (lf 15704342629)) (node (lf 10805829777) (lf 6375989323) (lf 3490127) (lf 10805829777)) (node (lf 6862972516324592599178) (lf 63229100089443) (lf 113259361976336) (lf 6862972516324592599178))) (node (node (lf 221195) (lf 16443154581) (lf 1666395641519816754) (lf 136351119769646)) (node (lf 118209782145159) (lf 1441184869865881632) (lf 3227941) (lf 118209782145159)) (node (lf 1482921) (lf 1974481) (lf 3342691) (lf 1482921)) (node (lf 12684992653) (lf 1612345848116297766) (lf 113259898847256) (lf 12684992653))) (node (node (lf 5301854219) (lf 3825655861) (lf 136905641320629) (lf 128655343566906)) (node (lf 50031738724379) (lf 14430101703) (lf 3277107) (lf 50031738724379)) (node (lf 127005875364007) (lf 7852433491) (lf 3457393) (lf 127005875364007)) (node (lf 3288719377) (lf 16175145191) (lf 14362001436) (lf 3288719377))) (node (node (lf 14161191059) (lf 136901614280857) (lf 1056863) (lf 133054732320846)) (node (lf 2080595991) (lf 50033081294923) (lf 3375425) (lf 2080595991)) (node (lf 15637881001) (lf 52232909905947) (lf 3416479) (lf 15637881001)) (node (lf 32439284441139) (lf 130307900137643) (lf 10604027934) (lf 32439284441139)))) (node (node (node (lf 581639) (lf 7852171315) (lf 13577380161132188991536) (lf 16241279011)) (node (lf 47830836371463) (lf 12685107381) (lf 3244303) (lf 128658296356966)) (node (lf 352291) (lf 13960339658) (lf 3490135) (lf 352291)) (node (lf 3288703019) (lf 133606435250403) (lf 126453501706256) (lf 3288703019))) (node (node (lf 5033517067) (lf 31339772698647) (lf 133605898215603) (lf 12214550582)) (node (lf 101715631349911) (lf 1441222253261226016) (lf 3162407) (lf 101715631349911)) (node (lf 30239724216359) (lf 1728595) (lf 3228009) (lf 30239724216359)) (node (lf 26941189349415) (lf 127558852821190) (lf 126454038577176) (lf 26941189349415))) (node (node (lf 5301985287) (lf 66524279136297) (lf 2039929) (lf 13825065027)) (node (lf 50029859659787) (lf 14430036103) (lf 3424567) (lf 50029859659787)) (node (lf 3288670247) (lf 12617996333166656897094) (lf 3424627) (lf 3288670247)) (node (lf 7583703085) (lf 16712081641) (lf 15704342556) (lf 7583703085))) (node (node (lf 14161436819) (lf 1531963) (lf 1056881) (lf 126458199326806)) (node (lf 1318945) (lf 50033081278475) (lf 3547567) (lf 1318945)) (node (lf 58827831877675) (lf 1558297154224275482) (lf 3441023) (lf 58827831877675)) (node (lf 32439284424723) (lf 129207784521898) (lf 133051511095326) (lf 32439284424723)))) (node (node (node (lf 11208302727) (lf 7852236853) (lf 132506990739664) (lf 113261375242286)) (node (lf 87421443301511) (lf 1532079) (lf 3522845) (lf 133056611369066)) (node (lf 1400995) (lf 62127843434573) (lf 3440987) (lf 1400995)) (node (lf 3288702989) (lf 827491) (lf 136349106503696) (lf 3288702989))) (node (node (lf 11543879818) (lf 1396146674501730326) (lf 133605831098546) (lf 131953610063926)) (node (lf 828750302635262088) (lf 811075) (lf 3244331) (lf 828750302635262088)) (node (lf 56628540203047) (lf 63228026216531) (lf 3391851) (lf 56628540203047)) (node (lf 1360113478899417126) (lf 1908841) (lf 136349643374616) (lf 1360113478899417126))) (node (node (lf 1204243) (lf 3825541145) (lf 16712106216) (lf 16107044931)) (node (lf 86871821664394) (lf 1712327) (lf 3309881) (lf 86871821664394)) (node (lf 7046832169) (lf 118211661586583) (lf 3309941) (lf 7046832169)) (node (lf 91882494582086001678942224) (lf 1925227) (lf 10603487262) (lf 91882494582086001678942224))) (node (node (lf 1237015) (lf 1414163272303001626) (lf 3227907) (lf 136353804124246)) (node (lf 18144022437905) (lf 129206509461643) (lf 3342661) (lf 18144022437905)) (node (lf 58827831861259) (lf 6376087631) (lf 83572547584016) (lf 58827831861259)) (node (lf 92484965266054652776169490) (lf 59930564993069) (lf 12215148598) (lf 92484965266054652776169490))))) (node (node (node (node (lf 1335431) (lf 133603213631667) (lf 15906726061) (lf 14362632278)) (node (lf 47830836387863) (lf 1548349) (lf 3350935) (lf 16241279066)) (node (lf 2214830097) (lf 7315497035) (lf 3244363) (lf 2214830097)) (node (lf 129205167038635) (lf 1712289) (lf 95667175669776) (lf 129205167038635))) (node (node (lf 11342651529) (lf 12416622741) (lf 1990771) (lf 128654538260526)) (node (lf 118208171532435) (lf 102266796621982) (lf 3522847) (lf 118208171532435)) (node (lf 1384611) (lf 16174948559) (lf 3514795) (lf 1384611)) (node (lf 15906218155) (lf 57731273482279) (lf 100065759117336) (lf 15906218155))) (node (node (lf 5301854225) (lf 12282388631) (lf 13724904574675183108148) (lf 12482986042)) (node (lf 50029859676187) (lf 56630687883271) (lf 3522863) (lf 50029859676187)) (node (lf 88859811120682653817520134) (lf 133605092909203) (lf 3285391) (lf 88859811120682653817520134)) (node (lf 1450033) (lf 13282196222757368004648) (lf 12214255644) (lf 1450033))) (node (node (lf 5570256915) (lf 101717107875993) (lf 2007277) (lf 126457662455886)) (node (lf 10478020867438799962124) (lf 1908873) (lf 3522875) (lf 10478020867438799962124)) (node (lf 12416589993) (lf 14430027926) (lf 3449251) (lf 12416589993)) (node (lf 132503030800529) (lf 1630362445917274154) (lf 113260301500446) (lf 132503030800529)))) (node (node (node (lf 89070240874630) (lf 1482805) (lf 62129722695761) (lf 15704342563)) (node (lf 47830836371475) (lf 4094074909) (lf 3547567) (lf 16107044965)) (node (lf 10805780625) (lf 6375989319) (lf 3342675) (lf 10805780625)) (node (lf 8633859947400709554314) (lf 106993846205060452603936802) (lf 117657408552976) (lf 8633859947400709554314))) (node (node (lf 352267) (lf 1499191) (lf 1666395641519685682) (lf 102266795671606)) (node (lf 6715326495144419672198) (lf 1441222253529727024) (lf 3260709) (lf 6715326495144419672198)) (node (lf 1482925) (lf 1712273) (lf 3359079) (lf 1482925)) (node (lf 15906349229) (lf 1612345848116068390) (lf 117657945423896) (lf 15906349229))) (node (node (lf 5301985291) (lf 3825655849) (lf 16443662517) (lf 131953878499386)) (node (lf 32437673615379) (lf 15503843527) (lf 3309875) (lf 32437673615379)) (node (lf 6715398561535624495238) (lf 7852466261) (lf 3482023) (lf 6715398561535624495238)) (node (lf 7583703087) (lf 132506789404841) (lf 737308) (lf 7583703087))) (node (node (lf 12013723795) (lf 136901614182553) (lf 25636634718) (lf 136353267253326)) (node (lf 10551960966121102983190) (lf 58829174317131) (lf 3440961) (lf 10551960966121102983190)) (node (lf 1400875) (lf 52232909840411) (lf 3359103) (lf 1400875)) (node (lf 63225610018867) (lf 129758144512202) (lf 126454441230366) (lf 63225610018867)))) (node (node (node (lf 2617434119) (lf 4094107701) (lf 13577380161132188794928) (lf 16643981347)) (node (lf 47832447049751) (lf 12685107373) (lf 3424537) (lf 131956831289446)) (node (lf 417827) (lf 13960339654) (lf 3178841) (lf 417827)) (node (lf 4094009387) (lf 128658297348258) (lf 128652524994576) (lf 4094009387))) (node (node (lf 13624369291) (lf 30239992635415) (lf 134156727894226) (lf 12214640694)) (node (lf 720660063086346376) (lf 581699) (lf 3211559) (lf 720660063086346376)) (node (lf 56628003282983) (lf 50033618231379) (lf 3309929) (lf 56628003282983)) (node (lf 3288719403) (lf 127558852821158) (lf 128653061865496) (lf 3288719403))) (node (node (lf 5301985311) (lf 66524279136281) (lf 13872528070710125199416) (lf 14362001475)) (node (lf 50031738740763) (lf 127008023109831) (lf 3473719) (lf 50031738740763)) (node (lf 3825541159) (lf 12617996333166656897046) (lf 3506547) (lf 3825541159)) (node (lf 3288670225) (lf 136905372803241) (lf 16107044892) (lf 3288670225))) (node (node (lf 1220629) (lf 33539064487979) (lf 3162371) (lf 128657222615126)) (node (lf 18144022470681) (lf 58829174300683) (lf 3178821) (lf 18144022470681)) (node (lf 32438747488267) (lf 1558297154224209946) (lf 3473791) (lf 32438747488267)) (node (lf 63225878470707) (lf 1941613) (lf 136350046027806) (lf 63225878470707)))) (node (node (node (lf 11208417415) (lf 12416622771) (lf 132506990739632) (lf 117659421818926)) (node (lf 100615985504407) (lf 1532063) (lf 3359007) (lf 136355146301546)) (node (lf 1466531) (lf 62127843434513) (lf 3473755) (lf 1466531)) (node (lf 7315267629) (lf 860261) (lf 10200776728) (lf 7315267629))) (node (node (lf 11543904397) (lf 1396146124410372118) (lf 2007157) (lf 133053121708086)) (node (lf 1269787) (lf 1459221260487196738) (lf 3309867) (lf 1269787)) (node (lf 56628003266567) (lf 50033618214931) (lf 3457387) (lf 56628003266567)) (node (lf 11879702699) (lf 66528037642343) (lf 10603446300) (lf 11879702699))) (node (node (lf 1812127763) (lf 8120639529) (lf 136905574121656) (lf 16241279043)) (node (lf 102265185853586) (lf 1908935) (lf 3359035) (lf 102265185853586)) (node (lf 7046897705) (lf 14430126278) (lf 3342709) (lf 7046897705)) (node (lf 132503030849709) (lf 59930565173291) (lf 10940039198) (lf 132503030849709))) (node (node (lf 17044108140563) (lf 1414163272302936090) (lf 3260675) (lf 827482)) (node (lf 2214846489) (lf 15705161931) (lf 3162439) (lf 2214846489)) (node (lf 90067113590792198824411146) (lf 6376087583) (lf 9663905808) (lf 90067113590792198824411146)) (node (lf 92487031301390908245950482) (lf 13429720636300764741676) (lf 12482723875) (lf 92487031301390908245950482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a9e0ed81cf0b0d 0x1aa618c82dd0629 0x14ba355c6a70831 0x15c424f452f8ae2) (w 0x3bc356c4ed093f 0x1ac62b384c28d5f 0x3ba359c57109d9 0x123c27946b581ae)) (q (w 0x15962b3856489e7 0xad422b86b789de 0x1aee1ca83b48d73 0x11ba35ec5710981) (w 0x15ba35fc4910ade 0x15c426f46c18ae2 0x13ec29284b089bf 0x14ca361c2bf024a))) (q (q (w 0x1b1e1d886c58916 0x11bc360c6c10ac5 0x130635984c08d93 0x150a365c48f094d) (w 0x4941ff84ad0ac2 0x1b3609e81bc87ff 0x11ba367c1cf0569 0x123c2bd46d18af2)) (q (w 0x175a253c4a708de 0xb0418b46d3851a 0x1b5e14685ce8dab 0x28c1b346d98562) (w 0x1aae1df86aa8147 0x1b6e08f8209001d 0x132a36ec329062d 0x4940ff84a90ad2)))) (q (q (q (w 0x1b7e12982388997 0x82a370c2dd06cd 0x137c27646e3843e 0x1b9e158827b0dcb) (w 0xfba374c4030839 0xc9c1c446eb8806 0x1bbe1ea845c8ddb 0x142a378c0a1016d)) (q (w 0xcb41c4450b8a9e 0x1436293850c8de7 0x17aa37ac48909a9 0x15c428c46f786f6) (w 0x1be624684e48a33 0x1482270c56d09c1 0x182c00746f98df2 0x1bee19083888c17))) (q (q (w 0x19c22bac57508dd 0x13121c0c37d0702 0x92c11e44c58916 0x38400480de8dfb) (w 0x3862b884d081bf 0x136237fc23d09da 0x1366252823d091a 0x128c289c5670a25)) (q (w 0x1c0e37a84a28e03 0x131a2fec5fd001d 0x94c33e44c7891e 0x123425247058c66) (w 0x129637d8630891b 0x12bc10084810999 0x181e30381308903 0x121e09284870965))))) (q (q (q (q (w 0x134a259c44b08c1 0x112c21c44d389c2 0x1c261ca83f08e0f 0x1444385c56d0a35) (w 0x1c3619685f28a23 0x118a387c4730bed 0xb5c18b471187aa 0x1c5616683168e27)) (q (w 0x117238bc4730cf9 0x1ac426a47198896 0x1bde37b85e88d63 0x1bdc1c1837f0ce1) (w 0x1c6e19e86808def 0x11bc15986b30add 0x192c14685d28adf 0x176414686508d67))) (q (q (w 0x1c7e1df83ae8e3b 0x3a035c06b00f5 0xe342f846038c06 0x1c8e16e84228e43) (w 0x1c960b081650845 0x1c9e21082e3083d 0x15322bcc5270af1 0x6bc1f947298916)) (q (w 0x15c429d41af834a 0x14ee16d831687e7 0x1552395c1cd0569 0x15c42a845558ace) (w 0x15c616c83168aa3 0x11da396c6e504f9 0x4254872f8ad2 0x5cc0bd8731824a)))) (q (q (q (w 0x1cd61de84568e67 0x1a7a2a9c56d0aa5 0x11dc000473784a6 0x94c2de447788f2) (w 0x1b9413f447984a2 0x5e431647398562 0x123c273473b8ca6 0x139e09e83b0891f)) (q (w 0xad21ccc1210731 0x100c1f8473d84a6 0x153424584f08e7f 0x134e269827a8e83) (w 0x9f23a1c54f0a7d 0x15b429e474583ee 0x1d1e247827a8a7b 0x16623a4c3cd0839))) (q (q (w 0x73c3a5c629039a 0x1a9c3a5474d8366 0x1d3e1de845c8e97 0xc843a8c2cf062d) (w 0x1d5616683668ea7 0x1052298c5670a61 0xf7e0de83ad07be 0x1ac611e86b10379)) (q (w 0xf7a3abc0370629 0x122c2a484c30a66 0x135426b84910912 0x95c1df823d09a2) (w 0x9c21efc13d08da 0x7441ef4489843e 0x439784f687bf 0x7d4398448b857e)))))) (q (q (q (q (q (w 0xdf4344449183da 0x49c00744c38cde 0x18d41be8630824f 0x16b41be85b089a3) (w 0x135e1c5843889ab 0xe04331837b0cc1 0x13de1de845e8703 0x14ce33880cd0b99)) (q (w 0x1cbe33a837b0d01 0x1d6630f837b0c41 0x1d6e2d7837b0b61 0x16221edc3db08b9) (w 0x1204092475d808a 0xe0c04380ee8903 0x1d862b684a08ebf 0x116623786c108b1))) (q (q (w 0xdcc360c70b0ae5 0xbd4245476388de 0xb741dc476585da 0xe5421b476785c6) (w 0x1dae1e584228ed3 0x1ad428dc7610a35 0x122a3b0c0d706ee 0x11ba3b6c33f066e)) (q (w 0x1dbe2a785778aee 0x116c0e383bd0845 0xdda3b8c261056a 0x1b423b9c2f3018e) (w 0x147a3bac5210a4e 0xfa41b9853f0a9e 0x314077453f85e6 0x15f407c859e8a9f)))) (q (q (q (w 0x1dde175831481f3 0x148421585270aad 0x1de635382b48aaf 0x14523bdc7030475) (w 0x1ad22bcc46f0af2 0x15cc237477d894e 0x13f627e82be8ae7 0x1452253c4a701dd)) (q (w 0x43c1c445158a4e 0x1e06247857a8eff 0x17823c1c46f0502 0x13d426d4785853e) (w 0x11bc11d857b09b7 0x1e2608585a48f0f 0x15323c5c26908c5 0x25c077454d8ede))) (q (q (w 0x1e361df83aa8edf 0xf4c1db816308c5 0x13e627c82be8f1f 0xa023c8c3cb08b9) (w 0xa7c30d479381ae 0x1e5e06b83768f2b 0x116a15fc4fb057d 0x5641e444fb8d92)) (q (w 0x14820acc3ab0762 0x1e1430d45218a4e 0x1b263c0846e8c37 0x186a3c0c0970475) (w 0x9f230dc0c7019a 0xe418046c98d92 0x10623c2c3f107de 0x1b041ba47998636))))) (q (q (q (q (w 0xf2c20e46c188de 0x1e7612882b48f37 0x1e7e1ba861b0b89 0x53a1cbc121072d) (w 0x4841cd414f8236 0x83608f820c8737 0x6420c6c11d0319 0x4740c74191823a)) (q (w 0x54608d8150831f 0x1b8a105c11f0415 0x4540c046e3823e 0x111e1d184468303) (w 0x60a17dc2b905f5 0xe7c1e34183822a 0xf261cf83c8878f 0x802224c3a30891))) (q (q (w 0x45c0ff4201822e 0x7f608b81fc83ff 0x10020a1c1130285 0xaec1a244018742) (w 0x5fe08a817e868b 0x5120a3c113028d 0xadc16541458226 0xb2615b82c88597)) (q (w 0xe3a1c8c1190721 0x4641c9438f8232 0x1ad61bf86b48727 0x1cca265c1170995) (w 0xae43b24733822a 0x1db615d876c8ecb 0x2241c4830001 0x11ec0004485890a)))) (q (q (q (w 0x11f623e800088f7 0x492000c47f0001 0x12ac092447f8952 0x12ae25681248953) (w 0x492256c4af0249 0x15ec23741258962 0x12662b6849888df 0x126a24bc567092d)) (q (w 0x13d424e449b8a4e 0x12be2b48528893b 0x12d2258c56909fd 0x15a425d44b58ad2) (w 0x11ee2b5847a8977 0x14d2254c56b0951 0x158423e44f58ac2 0x12ae2b084aa88fb))) (q (q (w 0x227cc56109f1 0x151c25640018a8e 0x13fe2928502895b 0xafa241c5250905) (w 0x13ac24242bf8a4a 0x46e08d800e890b 0x3a090c121001d 0x47c007411d823a)) (q (w 0x4a6094800e823f 0x3a275c5df001d 0x170c00745038c26 0x3e2c2800e8a4b) (w 0x4c2003c0070261 0x34098400b8016 0x4c615e8390801b 0xe4a1c7c2bd071d))))))) (q (q (q (q (q (q (w 0xe740984391857a 0xe3e1ce838e8263 0x1dba1c8c39d0721 0xdfc3b043938706) (w 0x14a623886aa8a4f 0x47a29ac61b0d81 0xac22a3c00b000e 0x159e1308561851a)) (q (w 0x15a61a480750871 0x13b22b5c3c30d85 0x120c267456d8d7e 0xa34062827c8af7) (w 0x170e06383928b0b 0x1b44290861b06ed 0x76c20b45df85e6 0x1aae3bb83768c27))) (q (q (w 0x14b2361c56d0569 0x97c2654761890a 0x1e86063875e8edf 0x18b226bc1eb09ad) (w 0xcf429a47a388e6 0x1e9e1a187648f4b 0xd5a3d4c4f30561 0xda404383750a22)) (q (w 0x15b415847ab867a 0x1ebe35682b08f5b 0x17842d280c70f55 0x1e123d5c10d021e) (w 0x1d841c747b18806 0x1ed614687ac8f67 0x11823dbc33506c5 0x10623dcc24b087e)))) (q (q (q (w 0x1b023a0c2b50e82 0x155c1b947bb818e 0x1ef61de841c8aaf 0xd8a3b1c2f30ec5) (w 0x121c2a247bf8142 0xd7c038834a8f83 0x1f0e169834b86ce 0x10723e2c2d30769)) (q (w 0xd9a3e3c2df05ba 0x71c15a47c98142 0x1f3601684768f97 0x80c3e7c44f0871) (w 0x1f4611981fc8407 0xe3a3e9c335086d 0xb041b347d58a56 0x13d627a85428faf))) (q (q (w 0xd7a3ecc4870a71 0xb7c1db47db85a6 0xe543c247dd8776 0x1f863e3835e8fbf) (w 0x1f823f1c1eb0475 0x81421c47e18806 0x10cc23547e5889e 0x1fa627682b48fcf)) (q (w 0xd223f3c7e70f09 0x2543b247eb8012 0x1fb61618354812b 0x1eda3f7c2dd0695) (w 0xcd421747f180fa 0x187c3f783888fe7 0x18ac2e286210f4a 0x1e141e683988f4b))))) (q (q (q (q (w 0x17123fac4030dd2 0x1e223fbc6210bbe 0x1eec15a85e104c2 0x3d43d5833d0d4e) (w 0x1a9e316846f09e6 0xce41a180830ec9 0x31c1ba837701de 0x43408785e10b4a)) (q (w 0x1e2607a85f90c46 0x1eae18f81db0831 0x18941df87890b0e 0x1ca4353861f0f86) (w 0x1b442bb848d0a42 0x1fdc31387f50c52 0x1e941c385c50c42 0x1a9e316862b0616))) (q (q (w 0x189c35d85290c49 0xb8c19782dd0bbe 0x171431683890636 0x15dc39486a70c42) (w 0x1ea294c6f30c52 0x1a605d80bd00d2 0x156c3b18337088d 0x87437484ad0c4e)) (q (w 0xef40ae874b03a6 0x116422d82b50562 0x16942c3836904c2 0x17e4311810b021a) (w 0x15d42b280f5084e 0xe1c316846f09e6 0x161e29486210d4e 0xcfc253809506ed)))) (q (q (q (w 0x17843dd80c7066e 0x188c2b9870b0b0e 0x18842e280f50bf2 0xa343ca40958a52) (w 0x42c2d282610562 0x13cc2e280f50c5a 0xdd219fc52908de 0x178406384a70fe2)) (q (w 0x3d42b9870b067e 0x187c29486210b8a 0x10fc22f4095812a 0x12ac25e8180867f) (w 0xed4010814e8957 0x92c2304529876e 0x118c12185288b0f 0xd6a121c3b70f1e))) (q (q (w 0xed22d2c341011e 0xf443e245df87a2 0x1144132845e8bc3 0x11fc25d817e8d4f) (w 0x15d42aa842a8f2b 0x107c0b384628f4b 0x7a23ddc40307ae 0xcf43cf47c58346)) (q (w 0x18ac31086d10a42 0x187c16f834a8f3f 0xcb437447f78f3e 0x17143c487788ff3) (w 0x14843f7838901ea 0x1afc36884ed091a 0x118c125862b0c42 0x18a404a879f0c3e)))))) (q (q (q (q (q (w 0x187a3bcc7f70ff2 0x1e2616082c30696 0xe6c12183d10129 0x10023cfc0950ef2) (w 0x103c0cc815909ea 0xeac1f183e90612 0x1434298853d0622 0x1e2436885750ae6)) (q (w 0xbcc3cf8625071a 0x115431187790c4e 0x103e3158621012a 0x1fb219cc3390f4d) (w 0xd7a27ac579067a 0x1e3c294457985be 0x90e1ca82428ef3 0x3ba212c1e50849))) (q (q (w 0x81421d4789810a 0x1f4c3b1479f889a 0x11aa313c627072e 0x15a421b47a78812) (w 0x15e419a85348ad3 0x112c22e86210b8a 0x11fa29ac095081e 0xa3c0aa8391095e)) (q (w 0xad41d783ab0522 0x15d427685310562 0x14d430f82c30d7e 0xef421385f90c46) (w 0xf4431284610496 0xb8c2e2838901ea 0x254207844b08ba 0xf44310862707ba)))) (q (q (q (w 0x254207844b08ba 0x103e1758312812b 0xeaa29ac1a70319 0x13222fcc2c1071a) (w 0xd2a311c1dd0952 0x7642434625859a 0x4e41d6462783aa 0xb7c18b47d38786)) (q (w 0x1fde1de83b88fdb 0xc4a3dbc7b706e9 0xd1c1b1431385be 0x1ff604b86b48ff7) (w 0xc5a3ffc3230e29 0x13340fe48018656 0x13360be83e883fb 0xf4e1e9826f08c5))) (q (q (w 0xc5a2efc2cf0bbd 0xd1c1af42d185a2 0x14441ad4803859a 0xc8418b480586e6) (w 0x1be637c827e900f 0x1074404c46708b9 0x1fb422e480b87aa 0x171430d86aa901b)) (q (w 0x148404a861d0642 0x118204ac6210da2 0x114423245c588a2 0x25423a86288c37) (w 0x25440587a28c53 0x256314832d0c52 0xdd2314c48f04fd 0x1c408d46ab819a))))) (q (q (q (q (w 0xb641b347a3803e 0x11fc25d818285b3 0x20461308640901f 0x18c2409c39507e9) (w 0x15c2f1481580ae 0x132402381dc902f 0x72c23f41dd8952 0x35424144c98392)) (q (w 0x72c09240d581a2 0x2c2fe48198392 0x7041dc45fd801a 0x17f600385fc9037) (w 0x178a40ec0470c61 0xc0c18a481f854a 0xde428883549043 0x5460b2815086ab))) (q (q (w 0x144609981c70389 0x1b82411c1f70859 0x1e8c1b3482580fa 0x77c393482786be) (w 0x20ae37f82b49053 0x10f421b82230415 0x94437f82b0905b 0x1cc237fc46d051a)) (q (w 0x944415482f832e 0xeec0b2814e9057 0x1d841c84831876a 0x5dc008806103ee) (w 0x8f411c83b102f2 0x1af4070852f037a 0x4f423682b509da 0x1bfe08286fe8ec3)))) (q (q (q (w 0x20ce14681070565 0x9440e681090ec1 0xfd429a83ee8ec3 0x20d616b83ba8a6b) (w 0x1cc241bc1330ecd 0x10ba09fc13f026e 0x12ec23f483983ee 0x10be2a9842e8977)) (q (w 0x8e241dc4c70379 0x73c3ce483d83ee 0xb5e16b83668f3b 0x1cc2260c4c10379) (w 0xd9a41fc2bd073a 0x38411c484185be 0x894138484389da 0xeda422c46107b6))) (q (q (w 0x22c41548478796 0x16443ad81cd08da 0x1bdc07a810d0216 0xca41c4446d86f6) (w 0x20ae19083808eb7 0xf4423148498712 0x213615186349097 0x11b409e87510e5d)) (q (w 0x2134424882b0702 0x1aa2236c6f706f6 0x112c2b4472f85fa 0x21261c686829057) (w 0x1d62426c3290629 0x11b637b846d054a 0x10723acc38d0859 0xa5c235484f87aa)))))))) (q (q (q (q (q (q (q (w 0x1b8c10f8547080e 0x10dc03a846107b6 0x1662371c44b0872 0x214e33588518092) (w 0x215602480570b01 0x215e2f380450b19 0x3142e5485590aa 0x175a42cc6430bce)) (q (w 0x216e32785f3018a 0x11ba202c40507e1 0x2c27547478e8e 0x11aa42ec00d000e) (w 0xe541dd485f88a6 0xa5c203885e8777 0x20a6204882890c3 0x614431c40707e1))) (q (q (w 0x21961968422830b 0xc42433c403083d 0xf6c138486985e6 0x21b6225846a90d7) (w 0x1db2437c38d0c71 0x11aa17ac2f505da 0x210c157440b8816 0x210e18d83888edb)) (q (w 0x73c438c3bf0829 0x84403087d090e7 0x107e1e5841e8fa3 0x21d6228829508d5) (w 0x108c233816708c9 0x103438683d7083a 0x1c36228845c82cf 0x1c3243bc40308d5)))) (q (q (q (w 0x59e0b3885d07aa 0x9fa386c2f306ed 0x21760bc84df005a 0x111a43cc17907c9) (w 0x9241b3487b8abe 0xe3436385768493 0x21f619e88048d8f 0x21fe32983690b51)) (q (w 0x220632083690b4d 0x17a2441c3350879 0xccc42a40a5814a 0xc0c3544885864e) (w 0x1e2607b87888d53 0x11b240ec81d0b11 0xdfc3cb446d86a2 0x151e00685468f2f))) (q (q (w 0x1dca427c323109d 0xe0c2d2477386fa 0x169607b87a08707 0x21823d0c119107d) (w 0x11c4439483f825e 0x13d61be84f490c3 0xd5229fc37d0a7d 0xdec402435586f6)) (q (w 0x4fe089813e900b 0x1dc22b5c39f0ad5 0x11d43ce477188e6 0x1d8e1be87628f3b) (w 0x15ba1bdc37b10f9 0x125402c4873851a 0xdc181405988fa 0x12560f18864806f))))) (q (q (q (q (w 0x54243ec38d0759 0xeba010c0210766 0x14b41c841518586 0xb0417583548767) (w 0xe40c64355862a 0x50a0c6c3f107de 0x1f641e343f1896e 0x221e17983e88fb3)) (q (w 0x10aa052c0a50b41 0x114c3d34889867a 0x2c00681209117 0x3408d4121800e) (w 0x13a625684e88237 0x115a189c2e30625 0x114c205488d877e 0x224625483f0911f))) (q (q (w 0x1c4a449c1f70475 0x1c08e48958642 0x1c301411d801a 0x18c2301c00d0016) (w 0x117a44bc667027a 0x3142e748998836 0x22761e585289137 0x117a19fc3bd067d)) (q (w 0x1242c5489f8896 0x226e06b889a9143 0x16ba451c2f30a4d 0x16fa452c097010a) (w 0x179a453c0cd01ae 0x1722454c37d06fe 0x21c32248ab818e 0x18ca456c5a90bca)))) (q (q (q (w 0x22be45285a7010e 0x22c609e80850b69 0x3a459c70b0ee5 0x20ec237400f8016) (w 0x190409e86989077 0x166c02285f4916b 0x22e61958422916f 0x20ba45dc0970479)) (q (w 0xaba417c1bd005e 0x10fc26b44c18982 0x14c422b86df075a 0x218a26bc5650dea) (w 0x73c1594863830e 0x94407f82b0917b 0x23060fa823e917f 0xe8c0ab821b0249))) (q (q (w 0x9b413280ae9187 0x20e2462c0090006 0x11cc3514839867a 0x94c36148c788ea) (w 0x9b413786028d87 0x81e103843a9193 0xdda465c10b0711 0x1142f446f98df2)) (q (w 0x233e30f88cd8b1e 0x60a35bc6b7055d 0x1b541d748d1805e 0x234646881bc8dab) (w 0x51e0de8013028d 0x51a00bc0170289 0x181a0a3c47f096a 0xf92469c297052a)))))) (q (q (q (q (q (w 0x34c23b48d58e86 0x117e1e5845e91af 0x108246cc26d08c1 0x18a423748db8666) (w 0x23763e383168c53 0x173246fc3330845 0x3d41c448e181f6 0x2396023858e91c7)) (q (w 0x1b22473c3490879 0xcbc1c445338a66 0x23ae049847691d3 0x1cd2433c3cf10cd) (w 0x12cc3824735887e 0x112c1ed48ed8496 0x19f4377867891df 0x1aac3ba847308ea))) (q (q (w 0x10ec19a86710dee 0x13b437b86be8eeb 0x19f438284730562 0x173414687750896) (w 0xd3422447758c8a 0x12d625a847e8893 0x7ac0fb87750cf5 0x1fca3bac6330c8a)) (q (w 0x31439647f3887e 0xf5430d86068e5b 0x1c1433c81df03c2 0xacc15684750496) (w 0xac23b48f1838e 0x11fc2a7808d0126 0x126c24680e7033a 0x93c126827d09ca)))) (q (q (q (w 0x19cc32b82b30562 0xae06286330c0a 0x19e4073c3d510c9 0xac23984750cfa) (w 0x17a42e6872d11e2 0xa342e6402b8dee 0x19143ba802b033b 0xae15285e911c2)) (q (w 0x126e27684df0e89 0xeb2272c02b054d 0xccc1c443c98792 0x163c3bac10d0e5b) (w 0x23c60e781cd0cf2 0x208a187c30f0591 0x117433d838b087e 0x18cc1e582430ef2))) (q (q (w 0x134e26982388487 0x95612a81350471 0x19da3bcc0ed047d 0x33c46b482382f2) (w 0x23ae04688ea91af 0x5dc09d81350921 0x5e43a348f382e2 0x12141d987d28e8f)) (q (w 0x1bf21d9c1f50922 0x107c33c46fd80fa 0x6f41fb81c7039e 0xe5433b817907ca) (w 0x112421848f58716 0x157c1c78449885a 0x23de23f8487095e 0xeda47cc3950dc5))))) (q (q (q (q (w 0x1cd61ca84390e6a 0xfdc1de84150cf1 0xe5438483b70e7e 0xe3c221842c8e13) (w 0x124247dc52b024a 0x12c24148fd8022 0x5c40de48ff80a2 0x240e03a820a9203)) (q (w 0x66c0d083c70829 0x24162018420878f 0x73433c858f0666 0x8f2483c1c7039e) (w 0x38429783b30022 0x1304276817702e2 0x195c33b8907055e 0x4f423986050ce6))) (q (q (w 0x242608683888767 0x181432b88ff0bd2 0x206433c858f0666 0x5e426081cf039a) (w 0x19cc0f681f50766 0x7b609e84730c0a 0x1db426989071045 0xecc0fb81ec8767)) (q (w 0x7b60ce813d08e6 0x8f433c83c511f9 0x3842b2873f08ae 0x5bc0bb8171087e) (w 0x130421c84ed09de 0x195c4838395055e 0x7ac23986050ce6 0x108a1e2c1f70cf6)))) (q (q (q (w 0x163c269c333079a 0x71c0e781cd0cf2 0x19dc0bc84c11047 0x7b433a8473078a) (w 0xac30f867d0e0a 0x1cd21e2c6450c66 0x1ade23989070d6e 0xff41b7830d05f5)) (q (w 0x1424098887907d2 0x124424184850a56 0xfcc42e86bf04fe 0x7dc15784ed09be) (w 0x19dc411813183ea 0x4ec09a88f30d6e 0x7dc33d83c50266 0x1814339865703d6))) (q (q (w 0x1c140f6867508e6 0x18cc015861f0cfa 0x1c2433d430d8c8a 0x5dc0b8848311f6) (w 0x9f413d805f02de 0x137c2a887290476 0xabc27684f101c2 0x19cc32b8677120e)) (q (w 0x4cc0f686750c0a 0x11cc1d981350276 0x13b441182ae86df 0xdbc0bc827b09be) (w 0x7b433a8473061a 0xac30f867d0e0a 0x17a20f6c6450c66 0x6740f6430d915e))))))) (q (q (q (q (q (q (w 0xd3c43d41ed8c8a 0x1242c7436f890e 0xf1619384228767 0x42c22e82e30711) (w 0x23e433b43fd8896 0x4d433a813109e3 0x195c260813d0276 0x4c631986050ce6)) (q (w 0x12141d88505061d 0x8f447a80890cea 0xe2c098817711e6 0x195c0f581f50e0e) (w 0x1af431986050ce6 0x1afc1f9852f01c2 0x19d2044c2af09da 0x4c609e817909e2))) (q (q (w 0x18cc044876d04f6 0x22615784ed09be 0x4241c483330b1d 0x1d3c1d641f581ea) (w 0xe2c22588f50cea 0x4f43c88674861f 0x112c0f58707061e 0x4c411c430f8cf2)) (q (w 0x14bc1f9830f04f6 0x13b435e80e109be 0x11d433c81f5055a 0x23b41fe85af0112) (w 0x23c43198645033a 0xac30f81ed09ca 0x11141b683448113 0x143c1c7842d0862)))) (q (q (q (w 0x120c24288f70a56 0x17c0bc817702e2 0x1afc449874504f6 0x4d407084df0aa2) (w 0x1db4276813d0276 0x1bca02fc1f7055e 0x90c33b41318216 0x9ec09e81790cea)) (q (w 0x38426f8551107a 0x16bc0fa82ad09da 0x17c23a86790262 0x115430286730cae) (w 0x18cc0fb861f11e2 0xe04299405f833a 0x1bec098867908ea 0x17c12885af0216))) (q (q (w 0x22433d81f7033a 0xac319864509ca 0x17e150802b83da 0x1be2044c2a30055) (w 0xa8c2f440e185e6 0x22604485e88263 0x7b613282690c0d 0x7d619883d50845)) (q (w 0x181a121c17904f5 0x163c187c1e703ca 0xe3421843458092 0xfce198874886db) (w 0x115c22d834f088d 0x11163e0840087fb 0x108a223c3070801 0x5261e781490ece))))) (q (q (q (q (w 0x7b222dc1cf0add 0x130622584b30f4e 0x6f418381370889 0x14f4262887907d2) (w 0x19ec1c685730aee 0xa1c14582890982 0xac30286730ade 0x4de3228179081a)) (q (w 0x12cc0f5824b0dcd 0x1002260c6450e0e 0xfa424383070a8a 0x14f40f884e590f2) (w 0x19ec1c685730e8e 0x103430286730982 0x7240e5864502f2 0x5243034137826e))) (q (q (w 0x15bc0e3841f0812 0x52601583cb0d4e 0xfa2205c4510815 0x13061c685730a7a) (w 0x13c624385390791 0xaca284c2a30ded 0x14ae239850f833a 0x14be23988730b99)) (q (w 0x11cc483856d0a55 0x191402f861f0cfa 0x154623986be8a67 0x14bc2d7c8ff1031) (w 0x195c3c181f103f6 0x5e423986050ce6 0xf64303452f81ae 0x134c20483970406)))) (q (q (q (w 0x163c19984210846 0x71c0e781cd0cf2 0xac297867b0a56 0x19dc2a884ed0c8a) (w 0x19f402f861f0a66 0x1e5a269c6710112 0x163c194831505d6 0x187c02b80450cc2)) (q (w 0x191415185e90542 0x146633885190056 0x1c44125819d0559 0x241c28784750cf2) (w 0xac32282a10c3e 0x4dc0a486748a1f 0x19dc15981cf0cf2 0x187c1cd819d026f))) (q (q (w 0x13b4287864500be 0x19e20a4c4d30a32 0x73c125839708be 0x67415982b1026e) (w 0x143c32281490896 0x187c269851909da 0xef42fc413780be 0x1e6c20e83170cea)) (q (w 0x1b1402b88850cc2 0x3a406b827f09c6 0x7b4388414982f2 0xcb43a441ed8812) (w 0x4c222fc82b072e 0x19c433b86450292 0x7b422f867b0c3e 0x143c23a86790056)))))) (q (q (q (q (q (w 0x191402f8137033a 0x17e269851909da 0x17e02f85090055 0x222098c77707cd) (w 0x171a02fc05f11c2 0x15ec100408984a6 0x5260e6873c826f 0x67615b82bb06b5)) (q (w 0x4de08b8065026d 0x93c0f6c1d70569 0x25c3bd83928403 0xa4e2748292856f) (w 0x1b8a22fc24d08fd 0x1142bf4435886a 0x138e02880d489a7 0x169a274c8150bc5))) (q (q (w 0x1682287c4791022 0x14661a888af0116 0x17d2202c1870809 0x2c08e452b80ae) (w 0x14be22888d8823b 0x151a299c54d0831 0x16222a6c1e503ce 0x7342a8c59d04a6)) (q (w 0x17ca2bdc2b30562 0x15c2fb45f980ae 0x175c06386848d6f 0x19643b1865a8d7b) (w 0x15c2f2465b8576 0x190a37cc6430dcf 0x1b9c04a470980ae 0x198c06685ca8dcf)))) (q (q (q (w 0x178c12987ac8e6b 0xf2c231474f8bee 0x19c404b86348edb 0xc00280dc8ef7) (w 0x1c006800e81bb 0x1f0606b862e801f 0x1b0a39dc73b0d3d 0x1f2a408c473039e)) (q (w 0x11d422d47cb89da 0x20560fb86c888b7 0xdd2411c38b0761 0x118219cc3770672) (w 0x542226c26d089a 0xb0c1d84151827a 0x217601784829057 0x19ba044c0890bb5))) (q (q (w 0x1492439c63104a6 0x14960058007001a 0x2c003800d0a05 0x7dc19e8430801b) (w 0x36406d84828a07 0x36e0bc879281b3 0x17c23c9c13d10f9 0x15c2f7487b80ae)) (q (w 0x236602b85ea910b 0x194a476c0490b29 0x2236325864f111a 0x190a478c5f90cd5) (w 0x5e434d46e78dce 0x7442c648f38c9e 0x9942e248f58cd6 0x23e62a3870684cb))))) (q (q (q (q (w 0x21520c6c4030319 0x62c1fa48fd862e 0x2c003811a920f 0x46e1df84fa800f) (w 0x133a299c3bf0a65 0x1672485c1ff11fe 0x243e337890d808e 0x24462a786b50b9d)) (q (w 0x244e2ce80490cdd 0x230a01ec1b10079 0x8bc28c48c38226 0x21a61be88688a33) (w 0x1b3a3d5c4750f55 0x11c443846cf88ea 0x1f661cf87d890e3 0x1e52445c12f1115))) (q (q (w 0xe842224795822a 0x48e09183c6888b 0x1c321e3c1170921 0x11cc0a4449186fa) (w 0x1b0e23986c28293 0xce20fac1e503e9 0x69c08e433986fa 0x191643f8644823b)) (q (w 0x168207ec0fd0afd 0x3dc07e40f981f2 0x67432b40f781f2 0x174c066868081fb) (w 0x600081fc833b 0x2f61c482e50179 0x18b20fec2a10129 0x1602316c66f00ae)))) (q (q (q (w 0x3dc07c85bf0206 0x3e6023858a81ef 0x40e453889b0bd5 0xc52386c1cf0379) (w 0x1df433140398072 0x129c052487f8c86 0x4442e40a580fa 0x15b4395485d824a)) (q (w 0x45c08c84308adb 0xdb619e836c8e57 0x222a0f6c25f03d9 0x24560c6873f034a) (w 0x220a48bc2a50129 0xe14331488383d6 0xa8c1c2c8a90bd6 0x246607f85ac9153))) (q (q (w 0x142405682d90709 0x1a041be8666815b 0x2b615180ac85b3 0x246e342837d0cd5) (w 0x10f248ec37d0b21 0xdfc3054247848e 0xd74403437f89d6 0x2ac1c2824706bb)) (q (w 0x1cbc1cb42478a12 0x2a41bf8385048e 0x1d5428480ab015a 0xe12054c8a90a12) (w 0xa8c05486f70c4a 0xb341ae835e8153 0x91e37b80ad8eaa 0xdfe321837d0c8d))))))))) (q (q (q (q (q (q (q (q (w 0x2a628487130151 0x13ae30e837d0c41 0x22a2284c91d0b19 0xdf42e740a98152) (w 0xc841c2460b8b96 0xc32054c2a30152 0x740a7430d8a32 0xee417487250382)) (q (w 0xe1200ec3cd0846 0x2d425941c1848e 0x91e15284ea816b 0x167a1c2c1070af9) (w 0x1a0a310c57f0212 0x15fa1bec66906fa 0x1fea37bc1050212 0xe142cf40a7814e))) (q (q (w 0x166408485b8870b 0x1c9614f802a8213 0x3c41b347fb8152 0x24760e088a985a6) (w 0x195430087610c85 0x13ac1b382c10092 0x134414f82a501e2 0x43428483810152)) (q (w 0x135448e82d90382 0xe040e088cb0712 0x12439a827e8ec3 0x1d8248ec28d02f2) (w 0x70423687fb0e2a 0x1d86078884088db 0x10e23fdc29f0381 0x122623083db0912)))) (q (q (q (w 0x162c32187ab0c9d 0x16243d5863c923f 0x20dc35849218c62 0xf7c0e8817905b2) (w 0xcbc284832d1236 0x11b41c086e100fa 0x91c05484d104ae 0x1fec3e4837f09aa)) (q (w 0xdf41c081c105ba 0x1c620e8c4c308da 0x11b40e887ef05c6 0xe1c37d41d18702) (w 0x7460e8824788da 0xe0405086e108d9 0x89c03d437d8382 0x1eca1c3c0b70176))) (q (q (w 0x4f416c42bd857a 0xb7430586bb0dfe 0x13440e8846d05c6 0xa7c1bf84d50152) (w 0x20940e082a509d6 0x11b43f7838108da 0x2a6123837d0702 0x17220e0c6f70709)) (q (w 0x1d3a0e8c5a9020a 0x3ec2bf42478152 0x11c2c842d98202 0xdfe054877d06fb) (w 0x17ac2f387630be1 0x2a41bf887e8703 0x2a406b837486ff 0xf7e35a851b070b))))) (q (q (q (q (w 0x17aa236c07d066a 0x3ec2e7437d86fa 0x21435744c38bd6 0x1e2a268c0a9117e) (w 0x15c0fe44d587ae 0x15c04a41fd8152 0x9840bc873889d7 0x16b4334828d020a)) (q (w 0x142633787350b96 0x175228dc8a90711 0x182e05487630d56 0x29c1b180ab1059) (w 0x15cc385860a814f 0x24742c840ab8152 0x2ac27085cf0d06 0x29c19a860b8ae6))) (q (q (w 0xe24086851b072e 0x9d415280950a12 0x146e19688cb0152 0x1abe0548509122d) (w 0xcd404a80a90c15 0x182e05487db054a 0x1a142c883bf0f55 0x2ac2a486890d02)) (q (w 0xcd4358c0a90d7e 0x1abc3058397014e 0x1642053c275021a 0x2ac27985cf1066) (w 0x1d34305c0a908de 0xcd435789170dff 0xe2419782dd06be 0x1f22053c0a9014e)))) (q (q (q (w 0x1ce646586af85ba 0x18c2053c51b014e 0xa3404a84d10542 0x172c2d685e70a12) (w 0xe02284c0a90e6a 0x15e403e83351222 0x21ea28dc0a91082 0x25446c88a70922)) (q (w 0x1c2c246851b092a 0x1bcc07a85730da2 0x3d408885090152 0x92400e45098de6) (w 0x761e682d30772 0x15cc03e870b0f6d 0x198c39a85e706fe 0x182a1bfc0a904ea))) (q (q (w 0x119c0e38437066a 0x123428d841d10ca 0x741cb837f0da2 0x1bcc07a8509021e) (w 0x142605480a7065a 0x172c2d682610f69 0x244228dc0a90cde 0xcd42f8836300fa)) (q (w 0x1c2c45380ab0922 0x2a4368848d0ae6 0x16c42b385ce8157 0x11bc27980ab0d12) (w 0x3da28dc51b0152 0x146c07bc0f511d2 0xdfc055837c8a37 0xdf6197877e8157)))))) (q (q (q (q (q (w 0xdfe2f381010b19 0xfc0d881ad08d5 0x1e8c0e184330076 0xb741718767076a) (w 0x1bfc04a86b10dc2 0xb741af833506fe 0xdf405580f50712 0x29c06f85090a36)) (q (w 0x29e054827505fe 0x382055c4730cdd 0x1a7c39d80cd051a 0x2a413a84730bb6) (w 0x6b6239868881c3 0x15e2070c2a501c1 0x13aa0d8c84108da 0xb54051437f8152))) (q (q (w 0x10e401d8347023e 0x44423381bf086e 0x125420e8865007e 0xe5c0d8837f1052) (w 0x7407a80df0e1e 0x231c19686f301c2 0x9d405380ab035a 0x2a435f403b85fe)) (q (w 0x20b4037843c807f 0x1364077406f86c6 0x1d843fc40a38152 0x1b4c15840a78de6) (w 0x11bc279850f0d9e 0x29c39c82a30152 0x2a401d82a5012a 0x386129876e81bf)))) (q (q (q (w 0xec06f80a7118d 0xac413080a481bf 0x16fc2fb828d0e9e 0xcd41b1807d0efa) (w 0x11bc38584f306ea 0x2a445383510ae6 0x6c43fc40a581be 0x37c05288c70e1e)) (q (w 0x100c39340a58076 0x47e2af83fc81bf 0x394158821901c1 0x12642798061032a) (w 0x129c36486290ade 0x2a4146857308de 0x1a1422d809481c3 0x173c14680a7054a))) (q (q (w 0x226c07041b18152 0x6b42e781b10bd6 0x109c052867f0d12 0x96c23f403b8076) (w 0x14843558620814b 0xcd419787390da2 0x3d41c482dd06be 0x229c36040e18152)) (q (w 0xb741af833501c2 0x2a401d80f50712 0x6c637988c681c3 0x173c19781070b21) (w 0x3d40d880e10712 0x73c157403b8076 0x10e4120848881c3 0x21041cb8389016a))))) (q (q (q (q (w 0x117425983d105c6 0x11d43d441b18896 0x16fc2f98523051a 0x2a445383df06ea) (w 0x11d43d7854e8433 0x173c34285eb051a 0x1f407a80f10432 0xf5417188410712)) (q (w 0x12cc125844b08ba 0x11742bc83350152 0xe5a01dc03b0896 0x20c2037c06f0fb6) (w 0xb4c3ee8367003e 0x1f9c3f0401f872a 0x229c13e42198806 0xb5628782b48483))) (q (q (w 0x15ca17fc0a90add 0x2a43d643b59166 0x172c3b185d487fb 0x15cc3858375018e) (w 0x1d02219c0a90702 0x4f42c4446d863e 0x15c1c044998b2a 0x135e12984d68703)) (q (w 0x136609e88b10bdd 0x15d437a87870472 0xa8437344eb8152 0x4f431e45098546) (w 0x2a4284451b8d2e 0x194c23987628a13 0xcd432686470362 0x1f4051406f80de)))) (q (q (q (w 0xb4c3ee83670266 0x78c07c4567872a 0xa942f2864301be 0x4e4243811e8adf) (w 0x28c148828f0aca 0x1e2404284d10946 0x2a407d825308e6 0x16a41be80f8823f)) (q (w 0x15bc32783bf023e 0x31c07d85670c96 0x17fc21382a50bca 0x94c32486430c8e) (w 0x29c15340f98ca6 0x247c1be81d0814f 0x135c277854b056a 0x29c32783bf039e))) (q (q (w 0x25400f864b027a 0x194c239825301f2 0x29e05485c90c5e 0xf402d849f0f95) (w 0x21b446280c70f12 0x211413881110bca 0x3d405a85a901e2 0xb8c327838908ea)) (q (w 0x92c1ea884105ce 0x112c25983db08ba 0x17243178647014e 0x2a401d864300de) (w 0x16b404285e6807b 0x136c087810d047a 0x225c2b6846f0b1a 0x1bcc04a801d01ea))))))) (q (q (q (q (q (q (w 0x2a4318829d065a 0xdd407182ae80b7 0x25419a8811039e 0x1be054829d0fb6) (w 0x32c06482f10915 0x10dc19a837506e6 0x115c0a0843f069e 0x199c08d83bf09ae)) (q (w 0x1594385806f072e 0x11bc2ba857309e6 0x21cc318805b0cd6 0x19bc2e586690156) (w 0x199432a86010cc6 0x7202dc0a9007a 0x220c275401d865a 0x2152037c3970866))) (q (q (w 0xa7404a806f06fa 0x25446c80a904a6 0xa7c35b80a9053a 0xa7400e809500b6) (w 0x244a037c0a9007a 0x32608680a788e6 0x1bc06480570e1d 0xa74379809500b6)) (q (w 0x178a037c0a9007a 0xcd43b9836301e2 0x11cc2b987630e16 0x18d432085c70c76) (w 0x2a402d86f300de 0x231c14f838080df 0xcd4054829d012a 0xf4037805b0fb6)))) (q (q (q (w 0x136c03e87e28193 0xcd42378363087a 0x2422065c0a90ec6 0x76c23640e3865e) (w 0x16dc1be859701f3 0x3ec06383bf023e 0x17542f886950d36 0x94c065860f0d1a)) (q (w 0x17da065c397084e 0x2a42ed869f076a 0x1b0a065c8c70196 0x125c27741398152) (w 0xa3c03c82b10166 0x11dc249847f0046 0x4e40ea81d900a6 0x47c06080c3008e))) (q (q (w 0x182433f85b1010a 0x1a241df80fb04a6 0xdf407c85908047 0x94c07d83bf0046) (w 0x1a242f586810d0a 0x109c14f80cb0b9e 0x1bc463865b007a 0x178a011c0c900b6)) (q (w 0x1c2c490877301c6 0xefc2bb85730e52 0x171c31d86390c7a 0x16c01186350c82) (w 0x2a4064806f118e 0x16e14e861c8047 0x7e01e829d003d 0xa5c3fc83d90241))))) (q (q (q (q (w 0x100c10c8785052a 0x1b3c26b84ee80df 0x199c1df8631112e 0x152c3cc838880f3) (w 0x225c03c84d701ea 0x19ac33383bf039e 0x231c33788730c62 0x2ce1df84d680f3)) (q (w 0x2144476813d1226 0x11e43a582b509de 0x254463873901c6 0x17e404a40c38152) (w 0x4f405940c98152 0x94c36784ef110a 0x231c06180c90d6e 0x25403c80a9012a))) (q (q (w 0x7c01e806f053a 0x1622059c0a90046 0x1ce4071850f08da 0x18f41df81cf102e) (w 0x231c05986410c72 0x1bc14e809500f2 0x2a4011801f007a 0x16fc0838580803f)) (q (w 0xcbc16c829f0047 0xf400f80f50712 0x1be05486c0803f 0x7a03cc12111f1) (w 0x37414240b38362 0x3c443680af07d6 0x10d41c480b5108a 0x15e41718841068e)))) (q (q (q (w 0x1b8c225803d08ba 0x142400fc01f0166 0xa6c00f403b8076 0xb64011401f8076) (w 0x3d41c483330047 0xad4288823c8077 0x3ba01ec4f309b6 0x2a41bb40b38152)) (q (w 0x30e0548374816b 0xd62064c0a906e5 0x2a41ad40cb8152 0x3be054835681bb) (w 0xc4207cc0a906f1 0x2a42a7411f8152 0x74605487868363 0x11ba10cc0a908b1))) (q (q (w 0x2a42ba42d98152 0xbc6054857285cf 0x15da188c0a90da1 0x2a42ab43478152) (w 0xd66054878286af 0x2521adc0a9094d 0x2a435540958152 0xdd605486c686e7)) (q (w 0x1e221bbc0a90f49 0x2a436443798152 0xed605487468703 0x20ea1edc0a90981) (w 0x2a431444338152 0x11660548810886b 0x205222dc0a908b5 0x2a408d446d8152)))))) (q (q (q (q (q (w 0x11be05489108237 0x3f2245c0a909f5 0x2a42b640fd8152 0x125e05485328927) (w 0x252054c0a90ef9 0xf54404449f8542 0x1306196880a894f 0x178a268c5150195)) (q (w 0x252186c8af061a 0x1c0406e44d7854a 0x13be22586ee89d7 0x13ee250870b0185) (w 0x142605986b51155 0x252288c0450129 0x1fc407c4533853a 0x153e11482708a97))) (q (q (w 0x19422abc04909ad 0x22f424f45678536 0x15be022849e8adb 0x159a2b9c1570379) (w 0x6ac3b545678516 0x57c3ec41ab8f36 0x51e2b981468aeb 0x166a035c06b016d)) (q (w 0x15de2ec810706fa 0x15dc2dd81050bb1 0x17e60bc83588aef 0x252305c33d00dd) (w 0xcf407c46218092 0x19560b385f68c53 0x2ea32dc38d0d3d 0x1664087802504d6)))) (q (q (q (w 0x11c03e85b90c7a 0x9605985a50b86 0x23722d2c4730ca5 0x1ac646386ab864e) (w 0x16f235bc4730d49 0x1dc058807d0172 0xab407280dd0496 0x1474279849d0a26)) (q (w 0xa3406683730a46 0x1bb407a84730bb6 0x71c17082c1035a 0xc9c18b82df078a) (w 0x1de13a805f118e 0xcf423985690d49 0x6b413a805f00ee 0xc9c18b82cf072e))) (q (q (w 0x1143874077918e 0x167414e829f012a 0x2b403b85a508e6 0x231c358840308ce) (w 0xc8401c88208163 0x39623a86a08173 0x11d433c833d0d09 0xb86253884e855b)) (q (w 0x1fb423143738162 0x1144406449d8162 0x1ddc1bd45238162 0x1c6404582c101ca) (w 0x5b431e85b905d2 0x34134826f02d6 0x11d433c86850a46 0x12741b980b1015a))))) (q (q (q (q (w 0x9ac151811082d7 0x2d4175831282db 0x1af42e184a10e16 0x18f4138810b0be6) (w 0x5b42eb868501ea 0x12741c480b108ba 0x19e40b5812b025e 0x9a61b98475015a)) (q (w 0x17cc35e84fb0b85 0x3d431e82710216 0xab40b685d70d0a 0x19e4134844b01ca) (w 0x5ac097812b08ea 0x2c40568389093a 0x1192058c32106e6 0x11cc34f416b84da))) (q (q (w 0x9a623985bc82db 0x175a174c4750c9d 0x11d4342437388ea 0x13ee23a85f2893b) (w 0x19e2291c4750b71 0x1dc2d245c388ea 0x100c18b82cd08ce 0x1de260832111ba)) (q (w 0x6b435b837b0e2d 0xa6c102830d08ba 0xdc0058077050a 0x79c18a86a905d6) (w 0xb3416f83c50172 0x11a423383170582 0x38c46e84090806 0x2e19080b106fa)))) (q (q (q (w 0x12cc3cf820710d5 0xcd415680e50896 0x1d7c250870b0186 0x148c24e88c70b86) (w 0x3941898718806f 0xf7c29382ad05d6 0x170c01b808705d2 0x148c27d80c7015a)) (q (w 0xe241be80e301ea 0x2c4638373093a 0x1242005c3210162 0x4e42ce40378a42) (w 0x2c623a869680ef 0x2e600584750cd5 0x128438580530671 0xcd41b1807d0166))) (q (q (w 0x81e0fb823e83cf 0xba607185570b31 0x1ec05b431388ea 0x2c41c5815880f7) (w 0x112c3b484370a6e 0xbb407282bf058a 0xcd4156833705ea 0x1dcc06180b50d36)) (q (w 0x1284251870b0a62 0x13ec35e80fb004a 0x231c22a85c30626 0x11d4347865d0c22) (w 0x79a012c373093a 0x39424e868f0c22 0x7c3f7838901ea 0x13ec35e80250016)))))))) (q (q (q (q (q (q (q (w 0x1e1434d415988ea 0x14742aa842b071a 0x13ec35e81590186 0xe6405880e5093a) (w 0x1174233843f0f86 0x2c00f834b05be 0xba4463802508ea 0x15e422e402588ea)) (q (w 0xa9405380948163 0x94260800b01c6 0x3962538024814f 0x94072832d0839) (w 0x566196879a81cb 0x39601283d501c9 0x1c3c08784731219 0x79e01286f3014e))) (q (q (w 0xdfa156c0c70bb5 0x4441a582df092a 0x29c387800b003e 0x79e0f380250de6) (w 0x1692162c4730b39 0x5b40d688a3053a 0x78c1348905010e 0x2541628333021e)) (q (w 0x79c38b8057008e 0x9438786f301ea 0xe6a012c0e5014e 0xf5c38c878f0f76) (w 0x2c26080aa814f 0x562005c0250172 0x29c30180258812 0x177a055c79108a2)))) (q (q (q (w 0x2ac19181ab0242 0x2ae3c880a708a2 0x30a05cc03f0fd1 0xcf406e40c3867a) (w 0x5b601f84ec81cb 0x6ae23785090c8d 0x7d42e586f70ac1 0x190a0d6c03f09da)) (q (w 0x99430181ad0536 0x92c38841ad89aa 0x6b6170800b035a 0x6b42d6826b0e21) (w 0xd9433041ad85c2 0x744160807d06a6 0x11841de824b0756 0xcd4173853108ba))) (q (q (w 0x7dc2168431087e 0x18c417385550cce 0x2c17080ab035a 0x118c37e836483cf) (w 0xeb41ba83bd0582 0x198414e861d112e 0xb9c29886f50cce 0xddc19a81e70c86)) (q (w 0x18c4055800b087e 0x996170866d035a 0xddc132833d0cc5 0xb84336800b087e) (w 0xeb444b805a84cb 0x190c132845d077a 0x14c4333866d03ce 0xb8405581ad05ce))))) (q (q (q (q (w 0xa5c105405b8016 0x14bc46480750f4e 0x112c24484370872 0x1d617081ad0966) (w 0x1d4336838d00b5 0xb8433383dd072e 0x1ec4334405b8156 0xe6202dc2e100b6)) (q (w 0x16e055805b09de 0x37203ac0ff0ebd 0x3ec2e540ab8a2a 0x79e21782f081bb) (w 0xde2105c33d0ec5 0xcac2104265818e 0x9ae17580b484d3 0x238402f829f0bd1))) (q (q (w 0xba60058310858b 0xbb6475824f08fd 0xaa17ac0570a65 0x153c2314313853a) (w 0x1d0c1a3433788ba 0xdce0dc823c86cb 0x2e4148828f05d9 0x31c0e7845b06b6)) (q (w 0x42c37d42ed8b9a 0xf56194877e86f7 0xbb21efc1cf0171 0xb1432b86050ce6) (w 0x2c39285e90c66 0x187c02586710c3e 0x233a176c7250bd2 0x1d42215c02b053e)))) (q (q (q (w 0x11d41ef4325864a 0x10e6063835a885f 0x1eaa234c2130901 0xa74176446f877a) (w 0x4bc20542ed8056 0x12261e688648817 0x1ba224ac2310791 0xf3c43381610ece)) (q (w 0x11ac14a82970c0e 0xc3c46641618806 0xbb433c812d10ce 0x16c1f988e4861f) (w 0xe6c2018399107e 0xcc40f480de893b 0x12761cd849d03d3 0x12860e383bd0d71))) (q (q (w 0x108420e867d0e0a 0x10fc187849d0f36 0xa7c2f4800b02c2 0xe64189861f058a) (w 0x19e41cd84030056 0x128420e416185da 0x1c140f4830f8842 0xb1430384510cfa)) (q (w 0x100c235843f0016 0x181c14a82ed0cf2 0xc4c21541e98056 0x10860e388de883b) (w 0xecc17683330cf1 0xece189861f0cc2 0x19e41d9832b0839 0x5a40f443b385da)))))) (q (q (q (q (q (w 0x1cfc48286e9030e 0x58417686790056 0x21d20b0c3b30626 0x92c1a284511132) (w 0x71c09c80b90cfa 0x19d20b4c679058a 0x108c1de8793079a 0x19e4319802b02d2)) (q (w 0x19dc1d9867b05da 0x19840b083470d8a 0x19f20b0c3130c3e 0x18cc16281391016) (w 0xbb433c8423038e 0x234c23541698766 0x61e162830f087e 0x1c140c3841b0911))) (q (q (w 0x19f41e783b30056 0xbb433c81690796 0xd1c36286d4830f 0x4f40b483bd02c2) (w 0xecc0c386750c66 0x58600583130c3e 0x5a6162832d061d 0x52415a84210b1d)) (q (w 0xf5c44f4149858a 0xbb433c824b0e0a 0x1c140b4418782c2 0x1e9c436843f0cfa) (w 0xbb433c82970812 0x5a6015800b02c2 0xf640a4c16d0291 0x112c303867d0e0a)))) (q (q (q (w 0xbb433c8633089e 0xa7430f800b02c2 0xd220f4c1690056 0x1fac0c7407380e6) (w 0xa7421d8073050a 0x11ac201816102d2 0xbb433c802b03d2 0x2c0a48632831f)) (q (w 0xa7430f82ed0cf2 0x63c1028607030e 0xf640b481610056 0x81430382ed0cf2) (w 0x5a40b0802b031e 0x19f41eb87188293 0x63c10286070292 0xac0b082ed0cf2))) (q (q (w 0x61c1fe414982d2 0x5a401582950c0e 0xb140a482870016 0x52617980f88057) (w 0x18d4318863b067a 0x5a600586d882c3 0xbc00881750e61 0xbc4270835b04fe)) (q (w 0x13b42b18770830f 0x7a618e84fc831f 0xa34176c00b05fd 0xc4218ec1070627) (w 0x2921a2c2c309a2 0xacc15881d303ae 0x75e07d8560814b 0xfa21d9c00b05e1))))) (q (q (q (q (w 0x94c329436586ca 0xf5e00580b8879f 0x16fc2e787970b91 0x191c261816887b3) (w 0xf6406380b482d3 0xbc4279870b02d2 0x35c327441b85b2 0x1024393441d8d0a)) (q (w 0x10ae0fb83588843 0x152a227c3290e29 0x64224ec6b501ae 0x71401c81a707da) (w 0x1286005843287db 0x18fc2fa87fd0d0d 0x128e2bb82a1054a 0x1764128816d0ac1))) (q (q (w 0x15dc1c4810b0b76 0xa7c32882a30c7e 0x116a0b6c32d0016 0x15dc0b686a10e3a) (w 0x5b61528095053e 0x2c2bb871d05fd 0x113c251867a894f 0x17d406285d8889f)) (q (w 0xa2409244a382da 0xf1c241827d0983 0xd6c0468093009a 0x128c00582d9091e) (w 0xb64365844f0cda 0x15dc30a86910cbe 0x18fc005816d0bea 0x754315859b0542)))) (q (q (q (w 0x129c0ec81cf03b6 0x841f6444f8ca2 0x22e41348315062e 0x8619582a103c6) (w 0xd6404782891215 0x2c0bc80a9086a 0x100c3e343ed81ae 0xc5c33d83ed0d3a)) (q (w 0xcac30a865f0e2a 0x8404a82a7045e 0x17d4328844f0d42 0x86343857702da) (w 0x23ac13e828908fd 0x235c22f43ed81da 0xf1c1f6835b03a2 0xf1e00582d9091e))) (q (q (w 0xf1c0e9828b05fd 0x2c01f84ed0402 0x1a4432f80410086 0x5b42fa85770c2a) (w 0x17d428882a10c7e 0x842cd865102da 0x1ff424e867a8043 0x37c1e6881a8403)) (q (w 0x1cfc1cc84030f8e 0xf340df80de879b 0x5b42fa837f0d42 0x14c1e341bf8cda) (w 0xad4145824f009a 0x2c01f84ed0566 0x15dc1798200879b 0x18fc343816d0bea))))))) (q (q (q (q (q (q (w 0x148402b862b0542 0x1a7416c83110d96 0x113c010866d037e 0x19440b685f50016) (w 0x2540b6852a8043 0x80604280a8837f 0x19821f6c26d0c35 0x19b4334866706da)) (q (w 0xb0c072444f8cc6 0x117e3ac85d481cb 0x19aa24ec4d105d1 0x15bc2c544a3839e) (w 0x32e04580ca894f 0x252268c9190bcd 0x10da27dc2a10d9e 0x11d445e44fd8896))) (q (q (w 0x7b623981ec8a23 0x1ea255c1150955 0x11c424b407b85ca 0x148e19588dc892f) (w 0xc3a23ac4750ad9 0x2c20d430f88e6 0xace00582b28837 0x106a08dc4710235)) (q (w 0xa54090441b81d2 0x94c2f14471852e 0x149e1cf83ac88e7 0x14ae2d880850c69) (w 0x14be2d482610ca5 0x52210cc2570431 0x84409b414981ae 0x153e23985f68a97)))) (q (q (q (w 0x1a8a1e7c3cf0c5d 0x16b22abc63d04a6 0x198c31886430402 0x76c2c042018bce) (w 0x4741fa456d8be6 0xc9c01c411d87de 0x18e404b85ee8073 0x101c0d7886c87eb)) (q (w 0xcc0ca84aa835f 0x17da2b7c27d04f6 0x9022c7c5a104c2 0xd12120c5bf051a) (w 0x16842f4830d06d2 0x16963ad8022868b 0x3da2e1c2a50be5 0x180e01185cd86fa))) (q (q (w 0x181631d873d0d3d 0x181e161838d0f19 0x2de05d8227016d 0x191c06388a70b91) (w 0xa342e542279136 0xd6c04b881c8c37 0x63e1b4818e8c3b 0x18d230fc1790869)) (q (w 0x23bc03c46338f82 0x17cc07d85d680f3 0xc7e18f86128ca3 0x1a02309c1cf082d) (w 0x1a2434186710c0e 0x17dc1b485a08c0f 0x16f41be859c8caf 0x19c608281070cbb))))) (q (q (q (q (w 0x11fa33ac2610b3d 0x93412784c91202 0x19e604888c08cef 0xc16182830907c5) (w 0x19ee0af81570759 0xe5416988270fb9 0x1a1e389801e8cfb 0x1a96326838d0c95)) (q (w 0x1b32354c86f0c75 0x2c16c46b182f2 0x1ad60e380b885b3 0x19fc34888890ce5) (w 0x17c2339c3a3073a 0x1ade2f785eb06da 0x17cc20e80750b71 0x1afe28a80ee8d73))) (q (q (w 0x211a360c0f511d1 0x1a1a361c0070242 0x322191c01f0646 0x221c30746878a42) (w 0x17da363c1150232 0x235a364c73b054a 0x82021c0b30086 0x1d0c09846d1853a)) (q (w 0xa6c0104131868e 0x159c17f40218c7e 0x159e005862b0392 0x9760e5825d0171) (w 0x1b56315816d116d 0xfa010c2510041 0x1b66276803f8016 0x2412370c57707ad)))) (q (q (q (w 0x1b5419986e1038e 0xccc1ef86a08667 0x842bb800b0c56 0x3042ec40218b76) (w 0x11fc23b807f06b6 0x18fc2b3804b00a2 0x17d412e825104b2 0x185432f869102da)) (q (w 0x18ac2dd85770016 0xfdc0db813084b3 0x2e435081c704d2 0x19b4194825907be) (w 0x17d4022859b037e 0x15dc010869d02da 0xdf4010c00b0c56 0x22dc14f871c8173))) (q (q (w 0x2c31582ff0172 0x43c39640b98aee 0x734350859b02db 0x8431580b9039e) (w 0xd6c03180f88043 0x2e6188852101a2 0x820dfc30907fd 0x95c11e40218da2)) (q (w 0x32e1b480ca84b3 0xd6c1fe827903a1 0xda424e43098016 0x7cc19d84308667) (w 0x15042a1847709f2 0x5742088401088a 0x10cc0188015033e 0x154c1a386c510fa)))))) (q (q (q (q (q (w 0xe341b2830705e2 0xbc63ff801e83e7 0x3c42d0800b0871 0x16c4379807d01ea) (w 0x11042b540f18b3e 0x16f41828199042a 0x21a41d583e30862 0x1b143a1855508ba)) (q (w 0x147c28e843f0a16 0xcd406483570a7e 0xe3417980f106c6 0xb7c2d687f50b6e) (w 0x168c1a586250582 0xcb42da80210b56 0xbc43e182f10b62 0x167c18e857c81e3))) (q (q (w 0x3c42dc81cf01c6 0x66626b829f0b52 0x167a178c3d10e31 0x6642d0800b03ae) (w 0xc76062859e860b 0x3c42dc845b093d 0xd2e146859e8677 0xc16182850f0676)) (q (w 0xcec2d3831d08d9 0x2c0cc85a10696 0x16a4010819901ee 0xcee0cc80f6863b) (w 0xfc276834b0a21 0x3c42dc833b0b52 0xcec18285a881e3 0x200c057430589da)))) (q (q (q (w 0x15c438c82a11082 0xc740cc83050642 0xfc00f80f1012a 0x148419c40f1863a) (w 0x16b4188835b0022 0x16cc2d180210c4a 0x16c406380f70016 0xc162cf81990b42)) (q (w 0x1d5414d82d1015d 0xc1400f83211006 0x82057c0f10332 0x1b8c01040f18776) (w 0x27604e807a8333 0xb462dc808b0c79 0xc34057c085015d 0xc4616f88fc860b))) (q (q (w 0x82051c0c70145 0x155447b40c7887a 0xce63ef8020863b 0x12f2057c0af1149) (w 0xbcc1b2817f09f2 0x15b41eb417f8016 0x1b4c32882fe8677 0x38217fc00b0c9e)) (q (w 0x1e3432540e18016 0x9342b7434b8c9e 0x225a1abc15b03ee 0x821b4c4990092) (w 0x10dc0104205840a 0xf7e21d80208777 0x114a1cac3950041 0x1b6c01043ff884e))))) (q (q (q (q (w 0xe6e213839a8803 0xaba15ac00b0569 0x109c10642af8016 0x10ce2258020841b) (w 0x105a21bc00b08ad 0x2c20944178016 0x105600584148827 0xac2104c2090041)) (q (w 0x2c20c42b18016 0xe6621383988833 0x820e8c00b03a1 0x2c17344398d76) (w 0xd1e005834685cf 0xd6221dc00b0ec5 0x2c1ad43598016 0x10f621387c286b7))) (q (q (w 0x13d2225c5690041 0x109c31244538016 0xdd6005837488af 0x821bbc00b06ed) (w 0x109c445449d8e0e 0x13e6436802089eb 0x217a285c7cf0041 0x109c447451d884e)) (q (w 0x14fe3cf80208a3f 0xe022a0c82d0041 0x1f9401043818016 0xed600583b48a87) (w 0x82259c4b30041 0x239c01042038406 0x48e00581228acf 0xf6a2b4c8130041)))) (q (q (q (w 0x2c12343db8016 0x10d60058434848f 0x11b22b5c00b1119 0x2c245446d8016) (w 0x124e00584928917 0x2a22b6c4271229 0x7c01040a98016 0xb5600582d4803f)) (q (w 0x1ba01ec00b0079 0x2c305406f8016 0x13f627e80208adf 0x822b8c7190041) (w 0x2c0eb44ef89de 0x10ae005842a83af 0x15820c3c00b030d 0x2c2bd45618016))) (q (q (w 0x29600580a48aef 0xd92105c00b0415 0x109c22743658016 0x79e00581e6889f) (w 0x822bdc00b0c39 0x1e401041af835e 0xff600583fc80f3 0xc7a1a2c00b0689)) (q (w 0x2c2fc431f8016 0x86600582188afb 0x8022cdc8ef0041 0x2c30242018016) (w 0x16ee00586b48b57 0x8212ec00b04b9 0x2c30f45bd8cfa 0x109e21386728bb3)))))))))) (q (q (q (q (w 0x4c22fac00b0c25 0x2c05c41318016 0x2e00581f28173 0x820f9c3230041) (w 0x113401042f185e2 0xc8e369864e8043 0xba2226c38d110d 0x9441fe4037806e)) (q (w 0xd1c1c688d48bf3 0x52619a81488c0b 0x182e32683750c95 0x17bc2f8872110f1) (w 0x90c10e81e68c27 0x90e16c848f03e2 0x105230ac3bf10f9 0x1e4c31745758aea))) (q (q (w 0x112230ec64d0c96 0x7dc0e8461f8ab6 0x18ae0fb857c8c4b 0x143a31fc37d0b11) (w 0x144c173465f8216 0xd8403683868a27 0x28416e82e50de2 0x169c08285c680db)) (q (w 0x284083863e8143 0x1b6415740a18b8e 0x8961128272855f 0x9ea139c81f0c31) (w 0x77c31043618d92 0x10961988424870f 0x176a30cc0f50de5 0xa5c28e46218ce2)))) (q (q (q (w 0x544015463f825e 0x1094337801f077a 0x79611781e504d2 0xeb4212c6c5068d) (w 0x22ec41e85e48cdb 0x19ce14683fc8ce3 0x126a33ec5cb0c86 0x19340668561051a)) (q (w 0x112224dc6830baa 0x121c2ad8539092a 0x1256126824f095a 0x12542ddc5bb0e4d) (w 0x64c20686490bfe 0x155429886190812 0x72c278469185ce 0x25409e8527027a))) (q (w 0x64c20683d7053a 0x149a278c2e70a62 0x7bc27884950462 0x11ac21f842d022e) (w 0x64c2068691052e 0x155429886190812 0x29785ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600871),(5,156548001685547136136507382776407676731426),(6,1080962878159519856),(7,810742502202146832),(11,10847144907794660253719),(14,16175128791),(15,14430093426),(16,136901345615986),(17,10604380193),(18,136905372786861),(21,14362787926),(27,58829979639834),(28,132505044082827),(29,16174530593),(30,130872677099352133174820886),(31,413),(33,7890565457472423925014783756255249),(44,193138595101796551330933850118),(45,16712081486),(47,14362820694),(52,828761298221342856),(53,6641548527698237898888),(54,968388829588480153),(55,6107578394),(57,14363025563),(58,1288077324264357913),(59,9150233609146070204432),(60,136901278662770),(61,7711549758714718371986),(68,136351656124444),(74,1425454),(78,63173015623394271639519367),(80,12214255649),(81,225322014140726817328243908630),(82,960738189015586722443776229393),(83,136905372786857),(84,409860003831472150),(85,1932092074401251350),(86,1761487),(87,83566574952471),(88,136905573982418),(89,1288047087694594070),(90,190221619118106),(91,815239503753166984),(92,409868250168680467),(94,101165808427156),(97,1558308699096408090),(99,124258908258418),(100,190221619183690),(101,12618117929805699014681),(106,122407096840658888262115334),(108,122407096840672632358789126),(109,94904624852840169098043423),(110,113254932422687),(111,16175161520),(112,1441214007192518703),(113,1302673),(114,103367400792108542871592982),(115,16712081584),(119,1540279456911474710),(120,1058472919313989746),(123,10604445729),(124,1558295504352788506),(126,188030850195478),(129,10603683867),(132,1080947483117223969),(141,544997684231733304),(142,1058470170803470504),(143,1504246261309063238),(144,124806650757288),(145,111234457600773039487164461),(146,14905419600110310195234),(147,92918531571846),(148,95117554827398),(152,936862529195171882),(155,282270278373146871828672757766),(156,66524144861216),(159,2089335797133173826439968242941962),(161,10846928735012546469894),(162,10847144907794660253702),(163,411078048925822023393198867443441444667426),(164,104579868404599722252656671),(167,819750800968704134),(168,108202698242195238399959087),(172,136905372827879),(176,856725236946808882765188481050),(179,1121528809910419486),(180,1441254145943879736),(181,1121530463204581529),(182,16174489745),(191,1193225997353045569094503711593519513591971850),(192,10994736874783114616842),(193,10994736881380184383498),(194,129207784300717),(195,1193225992035504769351963476334033625973735442),(198,8892389113697733558444),(199,124528251687765581783891993),(200,1053944578930204810),(204,1121525514999611506),(206,126450682781723),(213,1288131750157082646),(214,136905372393550),(215,1121525513388925042),(216,10551803340134145040406),(223,269902968788146322503121567778),(224,10201727009),(232,30790016974870),(235,1441184320109928477),(238,18611220377559431438428876180721778719),(242,487325560387298286541599522130922651967535),(243,63779392602162),(244,123314603015258981840576578),(246,1441218403963764753),(249,132506655055986),(250,136905372311697),(254,12281569311),(255,11289920813158069854226),(256,62266542718690826251780128),(257,124257096343666),(258,102816485367922),(259,11437499272096353927190),(260,102816350888050),(261,517972787127312463),(262,819754100241612915),(268,544999332492271641),(274,1116996623853338792),(275,102265184837659),(288,11585266897062461849630),(289,4243233067197262110767),(291,9150404802557564420126),(292,118210789040295),(298,11437526291494759424041),(300,11437526291493953937430),(302,25841274978329),(306,10551947467966604615705),(308,1085497266461343889),(309,190229135450138),(313,100059182383134),(329,247606446115881701997610811420),(331,596739389404988173492049887287),(342,1116958684392710171),(343,4026990640),(344,175925887434784),(345,175925887369248),(346,175925618933792),(347,26296202859679909463449626),(350,32040297801453765893636102),(351,1824012830304206914),(354,14362001441),(356,1468220762757849094),(357,1468229558850871302),(360,8855256894083166822423),(362,11807033199947459985440),(363,127008023109782),(364,432),(368,16712081615),(371,420),(372,428),(374,4026925088),(376,16711999602),(378,12550004767),(381,12175256455500821782538),(383,1080966175754420272),(386,6715326495137976279063),(388,2176968032515577339926),(390,963870386419859479),(391,72846488431799449416040480),(392,1049453072990994479),(393,32438814507037),(398,573055446647536724749984978595671617896482),(399,1657386792527716369),(401,131953878499389),(402,15503843473),(409,544983388365463574),(411,1121523862779265176),(412,1062978720179535986),(413,8855148803290304872478),(415,136901546647657),(418,529893348768790964247219265566),(419,424),(421,886437612163849164542370693178),(426,515045625596097268704669745178),(427,52174531574135881641439197620817240110),(428,32438948806682),(429,17594266632214),(430,118211661652119),(432,6369290704535133238451958136061982),(434,58830449360938),(436,8486430115494854254631),(438,111829881547431942942285874),(439,289712427268387664956875931682),(441,11437233557518913232918),(442,517972787932479526),(443,63779392733266),(444,10551785325185745502233),(445,13892837529),(446,1253521),(447,11677589535),(448,32989308665882),(449,12618090908207934595091),(450,1558295504352665631),(451,1085464828585828369),(455,194620672491619),(456,194621209395299),(457,10551929453568162258970),(458,129208120270962),(459,15705358563),(460,15436898419),(461,15705333875),(473,416),(474,481918149437308975),(477,134155586912370),(482,132506722099376),(483,136123914096138964260731154650880609959942),(484,891425031574052344718489354278),(486,2028436574840827119644608366379039),(487,1116994974383554617),(489,136904701190297),(490,13892788369),(491,3758489632),(492,1558347736255381532),(493,517972787932512298),(495,134154512908402),(502,136904768397465),(504,14462490573459618586630),(505,132506990731409),(506,8486322015906839584791),(510,4026990624),(511,136355884990579),(512,842271545871089778),(514,1085496717980688557),(517,1121528264315601077),(519,114363102445643),(521,1657386792527921232),(522,1657386792527921200),(523,1657386792527724592),(524,1657386792259289136),(525,102259547897887),(526,1080966172666748955),(527,1121528814205984944),(528,16174678189),(530,359),(531,203424013377637),(533,517946396431958042),(535,62126165450784),(537,16712114290),(538,32989308600346),(539,1693419988130267192),(540,1058473471284658290),(541,58829979664463),(542,15503908979),(546,33853944681719847509622818),(547,1639371844329496620),(548,112443752355270242096021554),(549,134155586945138),(550,109412029908202684592807978),(551,916146359718095016716139085874),(553,4243215057748501389391),(555,14430101619),(556,544997681010171936),(557,62126433886240),(559,111834271913060480336674844),(564,2312442301262406305528384630046738),(566,517946946456313882),(567,1657452763560927249),(568,124807254859944),(569,819742001720664094),(570,1441252493656293408),(571,14351864145614343323654),(572,136349642858551),(573,14499438098204019736582),(574,14647012050793696149510),(575,14315123789751604543522),(576,2312442300355490579888528234397714),(577,14942159955973048975366),(578,15089733908562725388294),(579,15089887040847405711394),(580,16175128752),(581,66527433523256),(582,3514655),(583,3547451),(584,1558304301049831450),(585,30789479956497),(586,4126125166018348756271647798104106132606124066),(587,544997684231667760),(588,8486322008206566809616),(589,70729023154223461695938592),(590,136904365719666),(591,1499182),(592,26391433527334),(593,1080977165501472815),(594,100066296184886),(595,837770145669005343),(596,14499591230488700059682),(597,262473513392659557448776220682),(598,14794739135668052885538),(599,3187043),(600,3187015),(601,16711614578),(602,10884029392041627942946),(605,11031603344631304355874),(608,122105197404644304371384354),(609,10603937825),(610,3481903),(611,3547439),(612,14315123789751940145186),(613,282280554095039643588122443794),(614,13355924648406880313355),(616,927828394858102817),(617,79167991570460),(618,136905372393641),(619,1302574),(620,69519064483545852848431127),(621,3547447),(623,3383611),(624,3416379),(625,122407096840666035289055259),(626,4036587345214876296287292840751223722029154338),(627,13208332681418425950255),(628,927841589400092719),(629,1292580927314640918),(631,16712081522),(633,3547457),(634,1117025211356913779),(635,136905573728361),(636,136905036890226),(637,1441252493656260640),(638,136904365981810),(639,3318087),(641,111829881506892948957519927),(644,10552375329722481238038),(645,124256962101362),(646,3514703),(647,136351656902713),(648,1441214007192444960),(649,343),(650,3514711),(652,711652309847171095),(653,8855473083357954695207),(654,1117022462577901683),(655,74962256307208068395270259),(656,3514715),(657,132506990534801),(658,98967590600732),(660,8560329705972183711912),(661,819738701105192983),(663,1116994972370288697),(664,3449191),(665,1531950),(666,8670987639222433071242),(669,127007553347719),(670,3416427),(671,1121511768487010418),(672,8338874179505261527154),(673,124257364779122),(675,98968060395688),(677,282270278373169389826809610246),(678,1085466478256726161),(679,1116992773749678110),(680,1116992772810154000),(681,3416435),(682,3449203),(683,1117024661197946937),(688,1441184320109936669),(690,3449209),(691,1017931175476478066),(692,1058472919582457970),(693,931005871798895159290219675704),(694,74962293205220706565341299),(695,63228026216474),(696,16712007794),(697,11142090152090762821673),(698,61146921975065661993044060364001869858),(699,96723215973965194959642656),(700,15638126802),(701,62266394973562410019053594),(702,481917599077490714),(706,1414162721943052317),(707,16712106041),(711,1116979579207491614),(717,16711491698),(722,113810192187425),(725,96723216208173269390852128),(727,247607957051781782249547227154),(733,132506989297696),(734,1058472920454611058),(737,131953140301854),(738,16711614645),(742,10604388385),(748,481918149437284378),(751,136904701657295),(752,136904701657303),(762,1657386792527724591),(764,32989040082969),(766,819754099772031030),(769,1294369),(770,517973337956999210),(771,7261716727097430473952728799985743),(773,70730646787462470421659686),(777,7342811701979354568379362254905374),(778,108203325485551235583762470),(780,1974305),(781,113254932652091),(782,7261682063565781206096727329161263),(783,120906233092572646318964786),(784,16643981345),(785,2271877479334687806636249575604240),(786,517946396499173398),(787,15089945614031377539106),(788,12765664862997775466522),(789,4243233054552609906714),(790,1117005968963469343),(793,837769589873172507),(799,1117022462510735475),(802,9150548933144977547322),(808,131951999451169),(810,1085462078800461854),(811,9150296712869919252510),(813,9150638968851158327395),(814,136347495104528),(815,1116992773951840313),(822,57181517660198),(824,767579045237236939775961128998),(825,32439351377949),(826,83571004350492),(827,7870322672225898957079418149060642),(828,11437373171306787553299),(829,1612345298024603689),(830,927843783054655520),(835,235851351736394),(850,8634112156672665083962),(851,136904768413877),(852,8634112154473641828406),(853,16175169743),(854,2629919),(855,118211527041177),(856,91277847448039477437923375),(857,126456320278589),(859,916146359717842765107347996702),(860,86447051377357768887238743),(862,131948911779867),(863,1932092624492707862),(864,1187873),(865,9187564043223227007144),(866,3481959),(867,1630431714076123171),(869,3547423),(870,11142297321521979711530),(871,1441214006924009504),(873,131948912025659),(875,6040297531),(876,321),(878,13893157009),(879,1396182408629731366),(882,2629947),(884,132506923630800),(885,132506923581642),(886,16174932128),(889,1974432),(890,3449143),(892,927843788423381039),(893,1695904),(897,2547999),(900,927843781712404511),(901,3416411),(902,1360149213027319846),(904,16712081592),(909,1035891143059628115),(911,13208413754460270542886),(912,8633787858466026315806),(913,132506722033840),(915,16175169712),(917,203417369329699),(919,15772278923),(921,2170465435547780508135207559380998),(923,1117021357562339383),(925,9150639005139001606187),(927,132506923581610),(929,3481963),(930,11585073225236054728730),(932,132506990731472),(934,131951059410991),(936,15503851727),(937,1892559),(938,14430101654),(939,114363102093451),(941,13892845713),(942,819734300642893855),(946,247615514018881117781284241414),(950,136905372786872),(953,12765628834200219279389),(954,16174538897),(956,11437229051169768464411),(957,963870381855465495),(960,11437373169657520209951),(966,13208413754460270772294),(967,136904701657257),(968,136905574195431),(969,108203104088588605979025455),(970,247605539200129040543652315146),(974,11806425144171730042905),(976,29922832695026112912244742),(984,132506923581646),(988,16711065657),(990,132506990542953),(991,118211594150041),(994,797232803033186448),(995,16175169735),(998,14351864145614947368966),(1000,1378133375638200343),(1001,13208413748962376736809),(1002,222108463186019),(1003,14429634631),(1006,15503999142),(1014,15638069455),(1016,14429085719),(1017,1666466566462398514),(1019,127006881923177),(1020,16175161576),(1022,86441553801713007995387935),(1023,16174997711),(1024,132505044304017),(1026,3357699279667662995478),(1027,1695942),(1031,2150183023526277184971203076702218),(1036,14905419600110645796898),(1038,927841588460568607),(1040,128656820789386),(1041,1612413468081176614),(1044,16174669997),(1045,13208332681419566997542),(1047,3367548648892260790728930442054176270729756678),(1048,8523413684433464967302),(1050,1040455773166624934),(1052,111829918476942290041921591),(1054,11437499272096421175334),(1056,15638126742),(1057,1310801),(1060,1053905541636317274),(1061,16711999672),(1062,13893189777),(1065,1080977169931173935),(1066,113260302041135),(1067,927828394321231919),(1068,927843788423544859),(1069,1080966175754420251),(1070,2028404384168011874736454016098322),(1072,13577348635934797389871),(1073,129207784399021),(1080,13577348635934797389872),(1081,1117005969499996217),(1082,136905036882101),(1083,134156593750204),(1086,13208386729564038815782),(1088,9150404799260976144438),(1096,2028374673607142817089751238328326),(1097,11437499272096421175318),(1098,15503909071),(1099,8486430115490425069607),(1102,75264524642109965081100456),(1104,837748700830187567),(1110,7896044219949998620695),(1114,9150620988537844391975),(1117,11437373169657520111647),(1121,1819518574713471015),(1125,13959946393),(1128,747805852612901954708832616486),(1131,117570471193471488694116358),(1133,132506990280849),(1137,1703969),(1141,117570471175457090184601610),(1144,1080977170870698031),(1145,8855491099955487432747),(1146,8855364976073895190575),(1147,503637843795665278203456558679590902759458),(1149,549957784193497929607120731413282958934050),(1151,14942159963120948469778),(1153,950361788171845811),(1155,1058470170803527819),(1159,1117005966950203423),(1161,1117005966950203439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165a278c2e10f61 0x102439381f5070e 0x115414b838d00b6 0xff20fac39909e2) (w 0x13d431f83cf050e 0x10242dd42978812 0x17bc3df802a870f 0x10ec3b983350e36)) (q (w 0x9442da805b0d02 0x7d434a85d3070e 0xecc385829709e2 0x7d61cc8619045e) (w 0x6742e9828d08d9 0x1cfc4248494833b 0x33408a816f0cfe 0x15843a2827b04a6))) (q (q (w 0x18640c9840d051a 0x123c27981f70732 0xb9c2aa853105b2 0x1752066c1f5033a) (w 0x13c422f4297871a 0x102423584f5087e 0x94c14b8494870f 0xa1c0d283fd0e7e)) (q (w 0x3342e085d1070e 0xb9c2988555033a 0x10341cc81f503ee 0x1222066c6190326) (w 0x33401284f50352 0x71c30c82ec804b 0x1ef421b40cd8842 0x1544022854e833b)))) (q (q (q (w 0x69623c837d1196 0x1a640f284930b39 0x15940ce82e70a62 0x25421f861905ce) (w 0x11ac19687491052 0x1024066828709f2 0x20a404a81a5004a 0x9427c822f065a)) (q (w 0x9620480cd050e 0x5e11d80170471 0x282066c4db05b1 0x38c0e0419d8546) (w 0x27409341a581ee 0x1492093c0f51196 0x193a007c00f020e 0x7442a481f7082e))) (q (q (w 0xfdc04a874d007e 0x1ea0d4c46b054a 0xc6c00481a900fa 0x1ac07941e58532) (w 0x794093806b8136 0x99c13780a107fe 0x9c034829f0496 0x3d400788cb0de6)) (q (w 0x8940d4400f834a 0x6a2013c12d0496 0x9c05e822b04a6 0x8a411680bc804f) (w 0x1bcc01386208137 0x27c050807d0636 0x232c17280b70136 0x5ac07a81a5001e))))) (q (q (q (q (w 0x232c17180f50136 0x3e14f81a5001e 0x9e097806b0251 0x192a035c0050139) (w 0x8f407e8427027e 0x15540f781f703f2 0xb9c0e884db0a2a 0x53c1dc82d905d2)) (q (w 0x27c05082a5012a 0x24014807b00fa 0x92c14f806b004e 0x1b416e82e500d2) (w 0x4ac0c988cb05c6 0x69407a800f025e 0x9e360800f8c06 0x23da014c13b047d))) (q (q (w 0x8a436140698516 0x7840ef876d0f22 0x1b6053833680d7 0xba203dc2530561) (w 0xc6c20b409b8156 0x27e217864e813b 0x1c61ae80710691 0x2ae2f9854f085d)) (q (w 0x128205bc0cd0479 0x22c12c40bd86d2 0x75c35681b0819b 0xf5a07dc0fb012e) (w 0x71c06f40fd846a 0x203a093c253056a 0x52c0784129832e 0x14840648658829f)))) (q (q (q (w 0x32615d82b905d2 0x47418083210a75 0x5941dd80c70446 0x3c41ca80030872) (w 0x5942de834882cb 0x7a001c003000a 0x201c1804005912a 0x241a4854082cb)) (q (w 0xa740e1856902ca 0xc1ca883101e2 0x9140634003800a 0xd22002c0f1072a) (w 0xc07880050492 0x59429a40058012 0xc0a683950536 0x112a001c00501e2))) (q (q (w 0xc1ca82d308ce 0x141678338800b 0x1ee40e840038006 0x1d4330400583ce) (w 0x4041eb40758b5a 0xb42a540f183b6 0x136c1c9823f1176 0x11120a6c0c90d96)) (q (w 0x5960cf81cf0396 0xff20b5c1050ac1 0xfc27685110aae 0x19ac439842e834b) (w 0x70e1be850e8353 0x6a421780490aa2 0x154027847683bf 0x84c264804f8192)))))) (q (q (q (q (q (w 0x8f411c813900c2 0x18f428d86a30aae 0x6a40ef868f0c22 0x1560d282e70dea) (w 0x8e4475821308fd 0x72c0dc804b047a 0x69409c86f50392 0x18f4308868f05ce)) (q (w 0x77e06485570d46 0x786015807d05ad 0xf5c02881b90299 0x2ca0a6c09705b2) (w 0x1cfa0f2c0c909c6 0x1f3428b418b8316 0x3243b2836b01f2 0x464415860c81f3))) (q (q (w 0x1c0c05941f58226 0xa7c47842238476 0x1fdc2454225812a 0x8b61be85988457) (w 0x10d211dc32307f9 0xc8c32782ff036e 0x6540ad885c848b 0x10d411d82ff03e2)) (q (w 0x1a3c308835b0702 0x1944191864f0be6 0x8cc1c042498192 0xc8c327835b0476) (w 0x92642d824884b3 0x99e06485af0941 0x3ca137c38d0d35 0x7dc11140f381ea)))) (q (q (q (w 0x2ba111c64f083a 0x324399429786fa 0xa96064847c8533 0x121215cc0c90905) (w 0x32415f42bb8192 0xb4e0648476857f 0x35216ec0c908f5 0x32409f40d58192)) (q (w 0xbfe064882e827f 0x23aa19cc0c911fd 0x32446b435d8192 0x4de064813686d3) (w 0x61a06cc0c901b1 0x3241e341878192 0xe1e06483cc86d7 0x1620f4c0c903d1))) (q (q (w 0x32400040598192 0x10e06480428003 0x5fa005c0c90015 0x146c05b40c98192) (w 0x7a05bc63d012a 0xb04411417f8eaa 0x8fc0f5835f018e 0x146c17386f50a62)) (q (w 0x1f434b829d012a 0xa6c31e817f00e2 0x31e14e8225112a 0xc12112c0e9044d) (w 0x31421a422781d2 0xac40ed8550853b 0xc1616c84f305da 0xd7e04b84eb0725))))) (q (q (q (q (w 0x21f21dcc1f9047d 0x10a435f43bb884a 0x22c10c81d105d2 0xe9c20a421984ae) (w 0xe9e01f84a10a92 0x9121e3c05709a1 0xbdc266424590b6 0x11fc1ae85c285ef)) (q (w 0x1844347864f0512 0x9ec019827c879b 0xe04119835a8067 0x1b142aa84948467) (w 0xb9c1eb838d0516 0x1a6c09c82ed068e 0x17a13ec6110d1e 0x88c15b807d05ae))) (q (q (w 0x88e20e864f03ee 0x15c215bc02f0955 0xb4c23f43ff9082 0x476090811c882f) (w 0x123c44982ab04f5 0x7dc17382d90dea 0x2e00586048243 0x1ea04dc3710135)) (q (w 0x162210c7450dca 0x55431144258062 0x4e436f82890516 0x87c1ef443580f6) (w 0xce409242298452 0xb7616e850087bf 0x3d41c486af0381 0x10de30188e3065e)))) (q (q (q (w 0x10e623682ab0c49 0x117e04a82a10141 0x1692106c20d0509 0x8c413d446781ea) (w 0x13c23f867702e2 0x131c127824d0556 0xd6c3f8806e809f 0x346068835a88db)) (q (w 0x56009801506e9 0x51a23bc15b0ae5 0xe543d8447b8516 0x120e15c84b888fb) (w 0xcf43234145828a 0xaa41ab448583ee 0x81e04b820686af 0x58215fc2bf1185))) (q (q (w 0x94c07d41618726 0x3ee31a85cf0d12 0x14b2245c4b5002d 0x5aa1c8c3910576) (w 0x5241b1416b84c2 0x71c24441498c76 0x194c150862f0272 0xa5c487437f86fe)) (q (w 0x78c46d44898c82 0x78e0938403103a 0x7dc2c285d10869 0x1b1c0b0805f0292) (w 0x35c185840d03c6 0x25403e82a1008e 0x136c04a82a10912 0x1384385853d091a))))))) (q (q (q (q (q (q (w 0xba416c805709da 0xc2c01f80a90766 0x526074803b06fe 0x171c1be850f03ad) (w 0x7cc02f4161903a 0x25415081610ffa 0x1234279837f00ae 0x52418582e905b2)) (q (w 0x5a20a4c0e90076 0xa840f1c63504a6 0xb642798057012a 0x52607481490d12) (w 0x3a41bfc3f310a9 0x15bc02f43f38806 0x2a403e82d7086b 0xc9c3a444ab81ae))) (q (q (w 0xa8404a83f3096b 0x97c1eb43f38806 0xa2c19c81251032 0x36c2ec81fb03e2) (w 0xa8416c8095091e 0x190c42c866f0cd2 0x52407486650c02 0x12e61be858a81b7)) (q (w 0x36c266c3270ea1 0x49c31840db87e6 0x52420184b50cde 0xfce06d82d909e6) (w 0xa2c0aa817d06d5 0x4e4215883d0126 0x18c443980a90842 0x190c42c866f0cd2)))) (q (q (q (w 0x136c07486650c02 0x36c1f984cd05b2 0x225402f40db8292 0xd561aa831682fb) (w 0x2940f6828b0981 0x7ca052c2d30572 0xce426741ed81b6 0x1764047821303fe)) (q (w 0x7b402f80a90afa 0x180411782a1012a 0x19a407488590c86 0x36e0a480db08fa) (w 0x52406d88730cf9 0xf542d840db899a 0x1142c8832b031e 0x17c1508095007e))) (q (q (w 0x36c3318689112a 0xce440c418f8292 0x225407d805e83db 0x63c0a4866301f7) (w 0x1dea06dc0db0c8e 0xcac1c4418f912a 0x36c07a802301ba 0x11fa06dc0e90292)) (q (w 0xa2401781d906ba 0xd641c380a90516 0x190435181f70702 0x37606b86930c2e) (w 0x190a0a4c1d906d5 0x186c23a41f383fa 0x7f433582d909e6 0x14220f9c0db03e6))))) (q (q (q (q (w 0x162c0ffc37d015e 0x193c17480f1091a 0x1082109c62f079e 0x84c06b863d0da6) (w 0x5221acc0db03e6 0x160c2c981390516 0x5820a4c81d060a 0x14c0a4837d015e)) (q (w 0xb6405484f3009a 0x84c06e8359008e 0x108206ec0db03e6 0x37433786310c36) (w 0x36c0f9821301ae 0x14ac1be859081bb 0x18d4129889301e2 0x1a1416c84db03fa))) (q (q (w 0x37433186470d12 0xf5429740dd81b6 0x129c1508095085e 0x37406d82138c9e) (w 0xa84122809486b3 0xa342ed43f381d2 0x37425583588843 0x13cc36b847488fb)) (q (w 0x11f4255c68505b2 0x88a1acc0db06b2 0x37406d863d0aae 0x25c402422386b2) (w 0xbac160805f067a 0xca44268317112a 0x18bc1e780f10b16 0x11f606e83590446)))) (q (q (q (w 0x225402f87fd0b8d 0xb6418286cb051a 0xd7c1be8880860b 0x17c160833d06aa) (w 0xc1419488950dba 0x374111847d01ae 0x3ec323422386b2 0x37606e83590446)) (q (w 0x3ee2c5837d0b51 0x3fc07d80d70add 0x37421b82c50202 0x37606e80e90986) (w 0x3fe054809702f9 0x10740fe82590c79 0x120a080c0db0cd6 0x11a40e880170126))) (q (q (w 0xbcc0ea81d90172 0x193409c807b08b2 0x1924329862f079e 0xb6402684db09e6) (w 0x5e1d9853d0d8e 0x52424882970c75 0x2a402380530912 0x1484026801701ae)) (q (w 0x78c344401785d2 0x7cc16c84f301d2 0x3c41be858c8293 0x52400b88730402) (w 0x3a4080800303e6 0x1cea00bc0dd074a 0x13b426f827f0542 0x40606b842108ea)))))) (q (q (q (q (q (w 0x52606d8213002d 0x132c2be860f07bd 0xe7c1d0841482fb 0x17c047817d03c7) (w 0x97c1458549112a 0x73c01f80a904b6 0xa8404a842f08b6 0xfcc0a480d70202)) (q (w 0x8bc06e80db0006 0x5e40a34101802e 0x4042558646828f 0x374001410181b6) (w 0x17c23487808293 0x213417588950172 0x136c0ea81d90b16 0xb6409c83fd01e2))) (q (q (w 0x194c31783cf0c9e 0x37406d86490bfe 0x190205cc101002e 0x23c0c340db81fe) (w 0x18ec2e380a9051a 0x96c12f86370bf6 0x171a054c0d704a6 0x17c05480ff0ce6)) (q (w 0x52405c80db112a 0xc22054c101002e 0x1a2431a8253031e 0x5c08080a90c8e) (w 0x2a60748602802f 0xae425f4017802e 0x122a06dc1810173 0x376145828903b2)))) (q (q (q (w 0x764026805306d5 0x15fa026c38703aa 0x7dc2c240ff86fa 0x40632986410bb6) (w 0x75a06ec0dd00f5 0x13b4062828d0466 0x1c343084149807e 0x19402c41818226)) (q (w 0xa3414e4059805a 0x75e36c8126831f 0x51a0f9c49f0c81 0x51e34a868b0c1a) (w 0x4e4129845901b9 0x1a2c306863903ee 0x1bd401f84ed0d2e 0xda423f40dd85ce))) (q (q (w 0x80609f826683fb 0xed406980cf03e2 0x1a4c04a873b0bb2 0x176a109c69f0c2e) (w 0xe6439f816f031e 0xf9422383648447 0x15142af844904ee 0x1554144828b090e)) (q (w 0x35c344423385ce 0x10b40fd81f1030e 0xb9c2aa86170d26 0x5d40cf83e481af) (w 0x5d4150821282eb 0x1a4c33d823305da 0x1a7c1c6840d0c2e 0x88c17385310d32))))) (q (q (q (q (w 0x5541dd419f8ca6 0xf5c119815d0427 0x4020aec38d07fa 0x123c29e815d033e) (w 0x88c34f82d90766 0x1a6430b8693081a 0x194a080c653002e 0xd5c0f9419f8842)) (q (w 0x1a4c0cf82ed08b6 0xf7416c848f0ca6 0x67c2b085da833f 0x67e01f84ed0ca6) (w 0x44018c0310571 0x9e413b835b06ca 0x4942af844903f6 0x1554144828b090e))) (q (q (w 0xe1434441f385ce 0x189c2af84490852 0x7cc17680d70436 0x148430b86930cf6) (w 0xb9c2aa853105d2 0x7640f940d7871a 0xe3406b83fd07ae 0x404351819f0d3e)) (q (w 0x1a4c30b86990ca6 0xc5c18040d7802e 0x100c080c32d0f8e 0x15b439f86eb0312) (w 0xae20c4c0170732 0x10c041807f0082 0x10e092847f0c46 0x17a0cfc0af1125)))) (q (q (q (w 0x191c11280c3059a 0x11c3218327062e 0xba4290837d0b16 0x216401c81908187) (w 0xde43118047007a 0xa8431787d3015e 0x103407485c9051e 0x14c4174848d05b2)) (q (w 0x16a42ff864905ce 0x6cc29783d70336 0x30c352864b1052 0xeec0da86048073) (w 0xf1413483bd07ee 0x1142c58709038e 0x14bc1eb8039012a 0xe6325864d0186))) (q (q (w 0x14bc01ec37d094d 0x35c01c83fd079e 0x169a01cc0170312 0xb3421a40af8542) (w 0xc9c18b85cf044a 0xdf42bf80470b96 0x167a057c0af0187 0x2bc04a804501fe)) (q (w 0x2be146825304c2 0x167c02183c30425 0x17542e985c10ba2 0xf5c174848d081a) (w 0x1392021c0c30366 0x17042e8838d02f2 0x72c0c8c5d50ba6 0x2bc1eb8043012a)))))))) (q (q (q (q (q (q (q (w 0x35c14682890516 0xecc29e8189081a 0x61a021c039002e 0x168c062858503f6) (w 0x123c33a85b70b66 0x97c130825b05b2 0x18dc09240af87fa 0x440fd82b90542)) (q (w 0x161408a8195005e 0x1234061818f0362 0x30e16c848f05d2 0x7240c881b7031d) (w 0x103405780c3012a 0xfc276807b05da 0x10c1fe825f04b6 0x5c1d9853d0072))) (q (q (w 0x6fa01cc18901ae 0xaa443884190342 0x10e1df825b04be 0x1fc20d81e90849) (w 0x6ac2d484130106 0x121c235837d07ee 0x10fc22184410b16 0x15ac07881d503b2)) (q (w 0xa1c021809f07ae 0x123401f85630a92 0xefc2ff864905d2 0x192c06b80390c9e) (w 0x12e203fc3dd002e 0xff4176852f03b6 0xfec02288908107 0xaa41be88710b16)))) (q (q (q (w 0x14bc129825b04be 0x17fc324803f0a92 0x7fc0a140af8106 0x162c25484b70c8e) (w 0x3c40ea81d90886 0x2bc04f83d70ad6 0x1a9430a834b0036 0x193c041807f0c9a)) (q (w 0x35c32485ff0c96 0x123401f85630072 0x5c173853105d2 0x17042e8804280ff) (w 0xf742e980838646 0xc8c27d85c6815f 0x1bd401f84ed033e 0x3fa061c28d05ce))) (q (q (w 0x30c0c4c32301e2 0xfc2a4828d015e 0x30e15b818e815f 0x16cc0e781d50cea) (w 0x97c130825b0b72 0x175c0ed80fe8323 0x440fd80da81ff 0x4540db8195005e)) (q (w 0x12340c781b10b0a 0x36e16c848f05d2 0xff4176819101fe 0xe406b83dd015e) (w 0x50a057c07f002e 0x6c2bf84b7008a 0x18541be84a90f1a 0x17542e085d1071a))))) (q (q (q (q (w 0xb9c29883230d66 0xa3412f867504a6 0xfc20a1c28b0512 0x12a41d5801b8036) (w 0x1b3c0ec8615071a 0x17542e085d1077e 0x13b40cf83230d66 0xb9c29886f5007e)) (q (w 0xf5c1458289051a 0xa340a181890286 0x12a400d878c8287 0xe3430a8175039e) (w 0x16e42d985a30b6a 0x1854345401b8b6e 0x71412481870266 0x4540b781fb012a))) (q (q (w 0x63c2c280db0bb2 0x14c407480ff018a 0x96c16c848f05ce 0xbb40e383fd04be) (w 0x96c130825f0036 0x50c1fe82ed00f6 0xe406b807f015e 0xb9c298803f09da)) (q (w 0x6e00b83b30a7a 0xe0403081f1030d 0x25c184403986b6 0xcac135831480ff) (w 0x3a402286f90b16 0xd9a057c2e90a42 0x71c02f88410e46 0xa8431781390726)))) (q (q (q (w 0xba424680af012a 0x5fa057c35b00fa 0x22b206bc35b00fa 0xd6c07480d7007a) (w 0x75410e836e807b 0xff408d856b03b2 0xf431783cf0272 0xfc2b180af0c9e)) (q (w 0x17fc32482250036 0x191c00b864b0ca6 0xa84056862c807b 0x114043865c815f) (w 0x254057805f06b6 0x5242ed40af8542 0xf411280af0c82 0xa2c0308200815f))) (q (q (w 0x17642be804b0512 0x19a4332860102f2 0x35e1ad80570cce 0x123442b837d00e9) (w 0x3a400f82e900ae 0x165203ac2a1012a 0x1ba206dc5b506fa 0x1ba207fc3270622)) (q (w 0x25407f832b0fda 0x63c26940ff8542 0x108a08dc59702f2 0x2416f85670a9a) (w 0xcac18b83150606 0x3fc1cb82030236 0x25403a87ff008a 0x15ea004c0e90542)))))) (q (q (q (q (q (w 0x7c02f830d06fa 0x6c004835b01d2 0x1040524075802e 0x1041ea85888083) (w 0xe4c04786370bf6 0x1d43ff805f061a 0xd6c276848d0022 0x3a4004803f05d2)) (q (w 0x10a004c01b002e 0x1b3c33386650c02 0x3a447880570a22 0x127c01f854909da) (w 0x35c24f407587ba 0x2bc004801700ea 0x58203ac225007a 0x13b400f805f0726))) (q (q (w 0x1d4174848d007e 0x1d6112803d0036 0x8b2052c07d0ea9 0x184434786b90082) (w 0xa3404140d781d2 0x11422d842f01b6 0xf7406b82a1012a 0x4401f854909da)) (q (w 0x29402f808f010e 0x20e1ad82e9091a 0x51c0be83a110c1 0x73c144828b04be) (w 0xa8404a845b085e 0x17c047808301ae 0x12342638011014a 0xb641ad84ed0a92)))) (q (q (q (w 0x5c117803f05d2 0xf405780090036 0xd6a004c075044a 0x43c2c4401b814a) (w 0x129431b85fb0082 0x17c1868393011e 0x13b424680110036 0x2401f82e906b6)) (q (w 0x89407480750616 0x2605480af007a 0x6e12781d90569 0x1cfc0c681a301bd) (w 0x107c20485fc807b 0x1db4035833704da 0x1252020c3cb014e 0x9f41c6815d02ea))) (q (q (w 0x55c089814480d7 0x20e0a5800680eb 0x224c0678075047d 0x4cc115407583ee) (w 0x29e21f81e6814b 0xe42054c2190b51 0x1f5c30540af8232 0x23416e82c8819f)) (q (w 0xa6206bc0970126 0x8fc02881f903de 0x4da07fc2e70dea 0xb1c14c410f8422) (w 0xf040fc81ef0016 0x4f430e823f0c16 0x18bc32585ff0c92 0xb9c29886f50c9a))))) (q (q (q (q (w 0x8fc087823c8237 0x2cc016813d00a2 0x190a059c6cb09b6 0x144c325864701ca) (w 0x26415e8502821f 0x140c06c87d4826f 0x90c1b8828081b3 0x50e16c848f03e2)) (q (w 0x51624e890309f9 0x194c32183bf02a1 0x2f20a5c64f0c96 0xb1c47a80af02ee) (w 0xefc38f81510cda 0x4f433c82e70a62 0x214c48982d909b6 0x19140548652815f))) (q (q (w 0x6cc15340a980be 0x5460d98528817b 0x20c20abc1b30a69 0x6cc44e41618366) (w 0xf60d9803c82ef 0x2520bec1b30f89 0x6cc05b417f830a 0x6161e68094816f)) (q (w 0xb12020c0410129 0xcf40024095886e 0x29616080a4800b 0x13a0c3c0f50df5) (w 0xa342df404f8cf2 0x8bc0c4c54f07fa 0x180c004818d8bca 0x67e071858a8323)))) (q (q (q (w 0x8ea0d1c4d70321 0x49c0d8c25308b2 0x6ce0d1803f09da 0x6d6083810501b5) (w 0x7dc054837b0295 0x2ba0dfc2e70a62 0x8bc37d814b01c6 0x8e40df82e70a62)) (q (w 0x10dc07a83dd027a 0xb6426d81b3012a 0x2be0c881a304a6 0x6cc05781b50ba5) (w 0x2be0d980f50de6 0x2bc00484d70bed 0x1541bd82d48297 0x8bc0a581cf0c42))) (q (q (w 0x13b435180090bee 0x1fe20d9c0af007e 0xf41c583ad077a 0x22d417385310d32) (w 0x6cc057822f0296 0x11843f98578815f 0x50402c414b88c6 0x193c07883930f02)) (q (w 0x136c36585e50c96 0x16fa02cc11305b2 0x1640fb85610f02 0x136c01f84ed0ce2) (w 0xbfa02cc30b05b2 0x26417f41b380a2 0x1b3411f8679022a 0x8bc05e41b5827a))))))) (q (q (q (q (q (q (w 0x1b340178128837f 0x23da094c5ff0c96 0x7dc14581b50c1a 0x6c21782170252) (w 0xfc27681cf08b6 0x155416c84db098e 0xe7421641b585ce 0x18405c41c58746)) (q (w 0x4408a81970306 0x20f411c823d005e 0x23da05cc13d0d9a 0xa2c41e8289026a) (w 0x2e4325860d03ee 0x3820f4c1cf01c2 0x20f205cc1cf0172 0x13e28d866b009e))) (q (q (w 0x6aa02cc4d700b1 0x16a41bd85e5012e 0xb64365805904a2 0x7c611784570056) (w 0x173c46587fd0481 0xbb414683210b3e 0x71402c825106ae 0xb6424786cb03ee)) (q (w 0xac0f882e70aaa 0x1661ee822f08ae 0x11c07d80850355 0x11720d5c6430bca) (w 0xcd40f3843f1082 0x92c449807d06c6 0x135c0d581f70296 0x155416c84db0d96)))) (q (q (q (w 0x6ae02c80af05ce 0x1792087c097021d 0x16408781f189ae 0x16611781ab0056) (w 0x224c19d837d0a31 0x1fe16c84db00fe 0xe4c009811303f9 0xa2c14685bf040e)) (q (w 0x1fc126835705da 0xb6424784db0d96 0xb9c2aa81f7038a 0x16426b807f049e) (w 0xf7411781ab0056 0xc7c360858a80b3 0x47c17583ef07ee 0x192c32786430586))) (q (q (w 0xe2418d86fb012a 0x135c301407f81ea 0x3ea02cc059021f 0x17942e480f104ca) (w 0x472078c2d90d96 0xcd41758229035e 0x3c4081806f016a 0xba4276852102d2)) (q (w 0x166c125823b007e 0x16426b86030966 0x1be0df8059815e 0x116c00d824d0251) (w 0x1924327809f039e 0xb64263803f09da 0x92c0a5802a816b 0x1154117842f036a))))) (q (q (q (q (w 0x3c61738555038a 0x42c05d82e50711 0x92c128807d0b72 0x3c428d883d047e) (w 0x8bc03780b503ee 0x16416c84db07ba 0x152403f406f815e 0xe64174850d007e)) (q (w 0x44169407f80de 0x11fc09e8679047e 0x9ec08a817111ee 0xaac127824d0066) (w 0x7dc0e2809503d2 0x2d4308804e816b 0x1fc0fb81c50df6 0x8bc03780f5012a))) (q (q (w 0xfc276845507ba 0xb6424784db098e 0x2bc02c82e70aaa 0x3d4217823a809f) (w 0x15c412582e30712 0x2bc02c804f0966 0xebc19f81e6809f 0xd9c1b182c1066a)) (q (w 0xb6426d823f00fa 0x16601582e70a62 0x162a037c07d01e5 0x3d42e481070eb6) (w 0x2bc170804e80ff 0xcf434382e88177 0x1ec402740f18c8e 0x2bc27783990176)))) (q (q (q (w 0x5c0c6404f809e 0x122a057c4d7009e 0xa2c14481550226 0x136c1fe83d7107a) (w 0xb9c2aa81c505b2 0x180c05740bb83ee 0xdf400740af89ae 0xae4016842a801f)) (q (w 0x20f412a81250376 0x264048828b0512 0x74404a82af09b6 0x10bc0e781f705b2) (w 0x17cc2f285dd0bda 0x40e11785f708e6 0x2bc32984590c9d 0x934145831c820f))) (q (q (w 0x10bc22d82e7049e 0x42e30b86930d46 0x7dc08581b1015d 0x13c1d283dd020e) (w 0x6ec2154107815e 0x1f441e80f3017e 0x7dc16c81d109b6 0x10dc00780a881e7)) (q (w 0x94c0798107001f 0x13c00b80af0206 0xd0421840a9820e 0x12bc09d838f0572) (w 0x1bc092847f047e 0x9ec01980bf02e2 0x136c24785550702 0xb9c155824f049a)))))) (q (q (q (q (q (w 0x1a4c0fb80f305b2 0x25405486530c2e 0xe941ee8103020e 0x2a6057804f002e) (w 0x15da079c65303ae 0x17dc2ed828d01c6 0x3cc01f84ed024e 0x2bc0278017045e)) (q (w 0x26401440f38152 0x188412a88fa8053 0x4540b880290572 0x21dc143827b0066) (w 0x10c42168341087e 0x136c2478555038a 0xe941ee82d905ce 0xf41c581f7012a))) (q (q (w 0x3e00780f28067 0x2a40578033009d 0x13a007c00f01e6 0x3e00780338006) (w 0xdda054c1cf0829 0xb9c2aa842d090a 0x1e00387dc815f 0x1c22883d108b9)) (q (w 0xf440a840078f1e 0x1e003812b02fe 0xf4422e843f015d 0x1c1c5843d0056) (w 0x1e117804f001e 0x116c00d824d00d1 0x9b4361400f885e 0xca027c76d07a6)))) (q (q (q (w 0xe342244007800e 0x34c03a824d0ab2 0x25c1c9878106d2 0x7dc16c84db0d96) (w 0x1a62019c2e70aaa 0xa2420b406981ba 0x44c0a0806303aa 0x20f444983d707fa)) (q (w 0x7dc0e282d909b6 0x13b400d82e70aaa 0x1ac34b40af807e 0xecc29e85310c22) (w 0xb9c2aa81f7038a 0x1f411b80ce80d7 0x8bc1c9835b0056 0x33e00382d90d96))) (q (q (w 0x3762f8804d0cd1 0x174a079c26f0d2d 0x199a081c5ef0292 0x3cc1c685ef009a) (w 0x15540fb81c50232 0x54019410785ce 0x42e22b802a8067 0x894067411986da)) (q (w 0xb9c2aa822f0232 0x191c003864d0c96 0xbc06440cf83e2 0x1554218842d069a) (w 0xfe41fd844d05ce 0xecc29e82f307c6 0x7bc01787948193 0xbcc1f183fb0192))))) (q (q (q (q (w 0x14f40678643089a 0x1a9432586490766 0x193c00d86470c9a 0x326003803f09da) (w 0x1c2f881490ba9 0x17aa067c0c909ae 0x42a08ec0090482 0x17ac22a822f0066)) (q (w 0x33c08e81190c12 0x123c11784d70206 0x7dc173855505b2 0x37434d40338192) (w 0x240c440cf8c1e 0x7d402640dd845e 0x8bc015844f0d6e 0x15540fb81c50a62))) (q (q (w 0x1154058806b05ce 0x10b419a843f01ba 0x71406781070862 0xcc173855503ee) (w 0x126a026c0070192 0x126a067c0070e6e 0x376003814b0496 0x24404c834f01f1)) (q (w 0xcf441c84530116 0x115406e802b01ca 0x19a434a8683019e 0x148428a822f0c1e) (w 0x15540fb81c505d2 0xb22045c00705ce 0x1e34057814105ee 0x156c22482530c2a)))) (q (q (q (w 0x14c423f84ad0962 0x6c0e283b30a7a 0xe34218803f09da 0xa240fb82e70aaa) (w 0x113430040cf8516 0xd8206ec1150c12 0x123c01f84ed00f6 0x3960fb800705b2)) (q (w 0xd441b68607089d 0x1a406e80e5019e 0xb9c2aa8531045e 0x7dc00383b30a7a) (w 0xeac12584f680d3 0x113c17b82c3015e 0xcd421f80b10056 0x8bc1c68431085a))) (q (q (w 0x14f417385550a62 0x10ea057c1f70766 0x92c0a5802b0e36 0x2bc05d86670d02) (w 0x1554117808b00d2 0x32401981f705ce 0x13602680e9000e 0x1ec17b81851125)) (q (w 0x3cc0ba87d304a6 0x1a6c13e866b00d6 0xfc276804d0d2e 0xb9c29882d909b6) (w 0x32400383b30a7a 0x187a019c10f0066 0x13614c84ad03f2 0x9343868197002a))))))))) (q (q (q (q (q (q (q (q (w 0x4f41df83c10a22 0x1874326864f013e 0x17fc324864b0d4a 0x131c01f84ed045e) (w 0xb9c2aa853105b2 0x162034c033000e 0x7a40da813d0496 0x13b4117869b0d2a)) (q (w 0x7dc0e284db007e 0xb9c01980690aaa 0x115400382d9098e 0xcc34d84590d3e) (w 0xaa441e4059800e 0x7dc1da813d0d62 0x1641da86b300d7 0x136c263806903ee))) (q (q (w 0xdda02cc03305b2 0xd4c14c8431042a 0xf0404c80910e1a 0x193c08d813d09ce) (w 0x192c352861d0c9a 0xb64263822f0c92 0x1c17385550a62 0x94c05c40698066)) (q (w 0x13b434d8695016a 0x123c26d84c7007e 0x1c173855505b2 0x16404a80690066) (w 0x2fc03783f480f7 0x5e4315806b0242 0x16404a806900f6 0xb6426d84c7045e)))) (q (q (q (w 0x4c03a40338066 0x81c04b839301a6 0xcc00b81f08027 0x1a61cd85e080b3) (w 0x1ae02c8033000e 0x105a03ac39b0bbd 0xf5c0fc81ef03aa 0x11c07d82510f02)) (q (w 0xb403a864300a6 0x136c36580330726 0x6c32485ff05b2 0x1c01f84ed0c9e) (w 0x1ac0f8822f0056 0x135c2a7404780b2 0xe9405d822f002e 0x118c2378580802f))) (q (q (w 0x17cc2d085e706fa 0x1d4c034802b0026 0x1b2c01f8549045e 0x94400382d909b6) (w 0x11c05d824b002e 0x180c26b8033074a 0x2441f081368027 0x10ac21c8629006a)) (q (w 0x1cac28182e90a42 0xb9c2aa8095067a 0x4e26b8012802f 0x212a01ac1150301) (w 0x1b3c1e780478496 0x8bc01f84ed0c9e 0x16aa029c0130066 0x1a6a02cc69b039e))))) (q (q (q (q (w 0x71401f84ed001e 0xd4173855503ee 0x11aa007c2d9098e 0xfdc1698067014e) (w 0x11fc2ba813b005a 0x73c00d86cf0e1a 0x71401f854909da 0x131c01a82e70aaa)) (q (w 0xa1c315817905b2 0x7dc1da828b0512 0x1a614685d708b2 0x13b411781a500b2) (w 0x1a41da406b807e 0xe940358455001e 0x7dc00380130066 0x82c321400f80a6))) (q (q (w 0x25432681870c8e 0x105a029c007001e 0xa241458091026a 0xed401681210e1a) (w 0x5a016c1790c56 0xb9c2aa868301b2 0x714263802d012a 0x7dc01482e70aaa)) (q (w 0x25400382d909b6 0x3ac03785f2802f 0x23cc3158121017e 0xd402980170d36) (w 0xb642638033074a 0x3e00780070026 0x102a009c00903e1 0x8bc24e81450442)))) (q (q (q (w 0xe5a00bc00f000e 0x4c00bc01705e2 0x194a009c007001e 0x1c0078459002e) (w 0x2282014c0130c9e 0x1fc4718643065e 0x2f2009c0130052 0x294065402981d2)) (q (w 0x2426b8188805b 0x1c00b822f0026 0x14e0df8033801e 0x6a43a6804900ed) (w 0x1a6117837b06fa 0x1a4287842f0bad 0x4c11781a5051a 0x5a019c0530066))) (q (q (w 0xce0038033001e 0x12430d4053821e 0x94c070828d0afe 0xdec0e040499226) (w 0x4c36086030092 0x14c019803f09da 0x3e003800f002e 0xdf42dc81050bad)) (q (w 0x4241bd88528027 0xcc00780130ca2 0x67c0c8400f80a6 0x1584071857e8027) (w 0x94c24981910026 0x4e0d1803f09da 0x15842bb837d08f1 0xfc27685db051a)))))) (q (q (q (q (q (w 0x8bc0d180130ca6 0xa4a009c00f0c32 0x87c259401783de 0x5a019c49d028a) (w 0xf5c11c819b0396 0x5e16c84db07fa 0x1260b981c90d99 0xedc0bb81630ed9)) (q (w 0x71c07340538796 0x1a6007801307ae 0x74c17682910b91 0x1a4128849501f6) (w 0x17fc32486a50c96 0x1154007840d000e 0x4c17385550a62 0x15840ae85d480d3))) (q (q (w 0x3c20680070176 0x14f401f84ed08aa 0x15540fb81c50766 0x136c41e811305ce) (w 0x1e034801305b2 0x1c09e86b307f9 0x1a416c84db107a 0x92c388800e800f)) (q (w 0x3c2778013000e 0x13c03640078026 0x9411780070796 0x3a003c013001e) (w 0x1e00380f50de6 0x136c12b802d0199 0x3e174851505b2 0x4e003849f0bc5)))) (q (q (q (w 0x1c41ff402d8012 0x1a6003845e809f 0x6540ec82110185 0x63c176838107fa) (w 0xf74035c0c5051a 0x171c31e86370c5e 0x1b60038273000e 0x1be003845f093e)) (q (w 0xb041f184110755 0x162442686dd05d6 0xc4c298853d03b6 0x18e41c682e70766) (w 0xcc00440758b8e 0x18f431d8075072e 0x9cc003806f0c5e 0xce034849f000e))) (q (q (w 0x18bc17681d90071 0xbc400386370bf6 0xcc2f18009018a 0x18bc2e3828d0c7a) (w 0x135c003806d0c76 0xce003845f093e 0xcc2f182e10011 0x171a019c4d7000e)) (q (w 0xca01cc65f0ac2 0x15240214033893e 0x18e401f81a5085e 0x10bc1bd850e80db) (w 0x1c050863d0bc6 0x16fa037c0330012 0x179403ac1cf0626 0xa8c01980090be6))))) (q (q (q (q (w 0x1602037c18700de 0xacc2d081cd07aa 0xcc2df828d02d6 0xfc27685e50bee) (w 0xe437640778012 0x13b4317807700de 0x1dc1518007007e 0x3d4376806e8073)) (q (w 0xa2423d40398072 0xb6422d842f098e 0xa3422d406f839e 0x3c412283d900ef) (w 0xecc0ab870b05d6 0xe6422b805f0e5e 0x1fb42b8407b8066 0x1d4c03d80390642))) (q (q (w 0x1574224407b88ce 0x14402583390002 0xd0c03084308003 0x154c10b800101a2) (w 0x27c32383b308b6 0x17fc32785e50d4a 0x1ec01c8455000e 0x1ec2ea407f8066)) (q (w 0xe3423b81f28117 0x22c16c84c702f2 0xa2c2138035028e 0x154c263828d0512) (w 0xecc16c845b085e 0x1154003845700fe 0xcc0e7807b0072 0x914019407f8ea6)))) (q (q (q (w 0x1c43aa407f80fe 0x10cc1cb84fd0896 0x22e190875100e3 0x1fe03d803900fe) (w 0x154c09f81fb0861 0xfec17c8143067a 0xf6c02f83b30942 0x17bc22b87210c0a)) (q (w 0x5e42f981cf0bda 0x1794019807b0be2 0x1ba02fc07f0bd6 0x17c2f685dd074a) (w 0x17c40bc85f3000e 0x1fc2f2803300f6 0x119c03d80390116 0x171a01cc03905c2))) (q (q (w 0x17e317863d00ee 0xe401980070546 0x1bb4086858880df 0x171c14682ed039a) (w 0xe401980070c5e 0x67401c82a300de 0x1aa019c0070072 0x18d431985c7006e)) (q (w 0x18dc2f1863d0c62 0x127c01980070c5e 0x1c02f403789ae 0xcc37c4039806e) (w 0x15c30d845a80bf 0xdc019805f048a 0x1ac03a85f280d7 0xe4151803700be))))))) (q (q (q (q (q (q (w 0xda01cc069006f 0x215401c405f8b9a 0x284151803300be 0x160201bc007006e) (w 0xdc17681cd02da 0x163c00485e5051a 0x17942df828d07fa 0x8a004c009005a)) (q (w 0x3dc004803702da 0x8440ee40098012 0xbb41c0819502b6 0x314146818f07fa) (w 0x17ec31b86310b8e 0x103401980070c5e 0x6b401b4023806e 0x8e24f8022805b))) (q (q (w 0x8c01480570059 0x4e00980238012 0xbbc1da82110889 0x57433d83e90466) (w 0x17c4390861302f2 0x10340b3803d0326 0x17742f28455006e 0x14f42f785e70bda)) (q (w 0xcc1a386c50766 0x4c01180090732 0x4e004803709de 0xdc003849f0081) (w 0x10243614023817a 0xf2c35384d502b2 0xdc00480130046 0x3d437980368013)))) (q (q (q (w 0x4e26b80098012 0x1622011c25b02c9 0xa3417681cd0eea 0x1c31780a10b8e) (w 0xa8c00980370012 0xd2427e40078012 0x4e13a80068013 0x1a014c205000d)) (q (w 0x1004003402d852a 0xde14280068067 0x1a01cc0130305 0x14cc003403d8536) (w 0x17e14f80068083 0x1a034c283000d 0x4c3e8406b8412 0x1d643a800680df))) (q (q (w 0x1a03bc01311a1 0x150c003407b8a7e 0x22e483800680ff 0x1a048c471000d) (w 0x4c240409990c6 0x2962028006813f 0x1a053c0130299 0x31c00340af8316)) (q (w 0x2d617a80068163 0x11a2003c20d000d 0x4c05940b98026 0x5e00980168167) (w 0x10c2000c0130001 0x23403080630d52 0x18632d86988027 0x2ee2fb81390bc5))))) (q (q (q (q (w 0x74205ec01106b5 0xb9c37a823909b2 0x22d4129806c8187 0x1c3401a842f03c6) (w 0x131401f8549039e 0xf740b7806d868e 0x10405581df0082 0xfdc42185f4818b)) (q (w 0x10401f85490a3a 0x31e062806901ea 0x17cc28d85571175 0x25405080c70193) (w 0x10417386f5018a 0x14740d3851e812b 0x77a04ac09500d2 0x2ac1ee806d80da))) (q (q (w 0x85c0dd81b28143 0x77c0e2842f039e 0x7ac2a3805d02a6 0xa1c01b80070132) (w 0x13140508115034a 0xecc1a380ab0aa6 0x28604a80410732 0xfdc092815f0151)) (q (w 0xae428f851d0326 0x1c028804b00ba 0xd4143821703c6 0x15240d2842f039e) (w 0x77c1a384c5007e 0x25402080a10156 0x7ac01b40958c06 0x73c36680da8143)))) (q (q (q (w 0x17417f40c58082 0x5bc0dd8007800e 0x1e7400d80c500bb 0x10bc10b828709da) (w 0xd4028804508b6 0x73c0f18347098a 0x316020803f0a92 0xe9c1d483830001)) (q (w 0x73c01f85490152 0x31e1a384c50e1a 0x49409f808f03c9 0x131438680c70342) (w 0x116c2178217068e 0x15240e781e30096 0xac0a9805d007e 0x26422b86350bfa))) (q (q (w 0x14406286390c62 0x25422a839900ae 0x154c1748515091a 0xd1c26280350766) (w 0x116c2178217050e 0xfc2a481cf03c6 0x12ec03b405d8082 0x1b3400d8077832e)) (q (w 0x1742f785e3027a 0x131401a84ed07ba 0x116c2178217068e 0xfc2a481cf03c6) (w 0x34431a405d8082 0x31435480010026 0xecc2a9809508aa 0x85c1a384c5006a)))))) (q (q (q (q (q (w 0x174020845b085e 0x5bc00a80068003 0x17c409e86cd0036 0x17400085ef0bc6) (w 0xd4143821703c6 0x131422d842f039e 0xfc1a384ed0a92 0xbfc17640018082)) (q (w 0x794068824d1032 0xac0a980971176 0x2643428457001a 0x131437a88f100a2) (w 0xba41a382e7091a 0x17cc34786110732 0x4020851b0c7a 0x24c1478298800f))) (q (q (w 0x2dc1fe81cb0026 0x12424a801707ae 0x154c26286c50016 0x1a6c1d9834706ea) (w 0x1a5c28d800701e6 0x184434785f30c7a 0x25422a80410002 0x7bc12682388003)) (q (w 0x63018000800f 0x1cfc20180690a39 0x4e2006c0010732 0x10445a80178372) (w 0x1b7c0fc833880bb 0x183c34f868d1032 0x2c18c860080d3 0xd94160839f05d6)))) (q (q (q (w 0x1a41c683750776 0xd1c26286cd00ae 0x1a617386f5000e 0x65c34980610929) (w 0x6dc1eb82ed0272 0x1b142068069022a 0x1861738555068e 0x1b7c09c81f903d9)) (q (w 0x184306868b0d32 0xb9c37a805d000e 0x8c158405d8082 0xc1c28e828705da) (w 0x13b4302836507ee 0x20043184023807e 0x6ec1d882c100ae 0x18ec02285890046))) (q (q (w 0x17ec31c86a90c82 0x1041a386c500ba 0xa1c0b780a080bb 0x1c8409e80230472) (w 0x17dc2f88473048e 0x1742ee85ef0bc6 0x400682e70dea 0x15c02d400d8082)) (q (w 0x195202ec1670047 0x115401185e3004a 0x360008041001a 0x4e4264835d0479) (w 0x21cc3328601000e 0x12c02b82e70dea 0xb240af88ba80d3 0x4f427383ad0792))))) (q (q (q (q (w 0x401d800c8127 0x1040db806c8003 0x354236400d87ba 0x78c00d8689024a) (w 0x6940ef8139032e 0x83c00684a1022a 0x401f854909da 0x360208051027a)) (q (w 0x73c01a869305fd 0x6c11f8065034a 0x32404b839308b2 0x4f4028800d0056) (w 0xba42468001041e 0xd1c262803f09da 0x3602082e70dea 0x3434b84590d31))) (q (q (w 0x1f4420400d8082 0x1714125845d047a 0x161c45d403b88a2 0x1bd409e803b0056) (w 0xee228804105ce 0x2a42da83bd07d9 0xfdc01d86970f3a 0x13b4000800d00ea)) (q (w 0x36020803f0a92 0x1b3c12780770e19 0x4f401dc1cf08b6 0x17742f685ef0be6) (w 0x13b4000820f001a 0x1041a384c5007e 0xef420a400d87ba 0x1d422883f708ca)))) (q (q (q (w 0x18dc2fd80430c82 0x116c367806d8496 0x3431c863d039e 0x1524276800107ba) (w 0x35a006c041007e 0x78c07f837502f6 0x16438682a90616 0x77c3678035049e)) (q (w 0xb420581a500aa 0x131401f854909da 0x1a6202ac13d068e 0x1b3c12982870816) (w 0x13b402a869708b6 0x18c2184055807e 0x5414c81f9047e 0x4f43c983c10e1a))) (q (q (w 0x17bc2f985f10e42 0x131410780550bda 0x155437a83470d8a 0x103c1b2405585ce) (w 0x125c0dd82c10636 0xd1c36286150f1a 0x18c205864080c7 0x116c0e7828709d2)) (q (w 0x18e431e86a90c76 0x4020800d00aa 0x15609e84a0801b 0x34000840300e9) (w 0x1de09c869880eb 0x5f421f8331061d 0x1cfc20180df10ee 0x1d434c8253005a)))))))) (q (q (q (q (q (w 0x409683990082 0x2341dc4075801a 0x5bc0e38054812b 0x10403a873f01be) (w 0x13a203ac00d0732 0x10403a84030d56 0x25419c4075801a 0x1da050c8190372)) (q (w 0x17bc050805700b6 0x4107860d0d16 0x10417386f5001a 0xe40cb82b280b7) (w 0x141429c8093071a 0x15c15282bb097a 0x4f4206809500a2 0x59c017811508aa))) (q (q (w 0x1842a7402f825e 0xdc0f58239005e 0xfc276805502de 0xb9c37a83470d8a) (w 0x102016c02d027a 0xa62017c12f00ba 0x8f400581f90032 0x19542a783750dbe)) (q (w 0x1842ee85ed0be2 0x4f4016802f0396 0x4107812f00b6 0x1d417386f5001a) (w 0x6ec1ba40018082 0xc5c17582c107d2 0x13a43ae832b062a 0x178c31c83470e86)))) (q (q (q (w 0x1d4000863b0d52 0x60138041001a 0x100c05781010dd5 0x8d417f400d8732) (w 0x42a00cc01b049a 0x405f835b012e 0x14440cb8038804f 0x180419c84bf0e1a)) (q (w 0x12c013889711e2 0xd6c27684c5011a 0x15c006803f068e 0xf7400080bf0082) (w 0x2940938654804f 0x1bd4003803b0be6 0xd1c17384ed098a 0x17b42ee83dd007e))) (q (q (w 0x10401385ef027a 0x137413140278732 0xac04780870572 0x1b42fe845702a6) (w 0x10bc22d82170086 0x152404c804b039e 0xfc1ad80bd0c62 0xf7405f839900ae)) (q (w 0x18e42f186370bf6 0x4006863d0082 0x35c1ba400d804e 0x3cc06b84e6804f) (w 0xb61a386c50c22 0x182005c00b06e9 0x9a011c13d0046 0x1c01d4027827a))))) (q (q (q (q (w 0xb401a80270d1a 0x12c06d813d0046 0xd6c0228057010a 0x131c01f84ed017e) (w 0x8e02082d909b6 0x4e41eb815f0099 0x1e4c2aa8015036e 0x2c0b982e70a62)) (q (w 0xb6426d813d000e 0x17742f685f10e42 0x10400080230bde 0x18c224400b801a) (w 0x116c0e7806f042e 0x155401f84ed0d9e 0x1d5c410401585ce 0x1aa400a863d0656))) (q (q (w 0x1142c4863b0c72 0x157426780570c62 0x15541ad80130672 0x10400080bf05ce) (w 0x2c2f185fb001a 0x1b3c00c845a8003 0xb5c332866b0946 0xe4c03e808d0056)) (q (w 0x13b402b805106b6 0x131c01a86cb007e 0x78c17f400b85b2 0x13b422d801b039e) (w 0xb64263803f0a92 0x25411f823d0422 0x131c01a84db00a2 0xb0404d400d85b2)))) (q (w 0xbac183831905f6 0xecc29e836507ca 0x152404e81308027 0x9340e84015807e) (w 0x141c00987a103de 0x15c028804b054a 0x10409a81bb01da 0x27))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035927980457484320),(1,15772475506),(2,75259875432023017860251670),(3,1396179110094872614),(4,1121520566391685234),(5,594281041037927843436872065050),(6,4868063065239620296862024698421270),(7,8522940745993075220505),(9,281772909633409701695265067548900782727186),(10,7637461012654456176682),(11,544965794636029984),(13,1441214006856851488),(14,16175128791),(15,14430093426),(16,136901345615986),(18,16174653495),(20,12148170866),(21,14362787926),(24,1823999083052941318),(25,98415552807026),(26,166042362306595),(27,103366039781530),(29,435611610307816872533463741180366018592800),(30,183),(31,413),(32,46),(35,16711999545),(36,11142315362309238022189),(39,1121514518876905586),(41,9187564043226314096687),(44,792356587398950580700332810272),(47,159),(52,41210246496357492853045975372047581215),(53,12013690994),(56,1121524965512437874),(57,14363025563),(60,136901278662770),(61,136903292002418),(63,15168086130),(65,1040430481513177223),(68,136351656124444),(69,129207784521867),(72,15235260584),(76,15772434605),(79,282280554021248159845097685010),(81,225322014140726817328243908630),(83,34457595844717575797997599),(85,74962256073004386170961950),(86,1761487),(88,131955824672880),(89,1072090532207275337998464704534),(90,647199),(91,72544035498868365467181078),(92,282280554353289553171869614098),(93,9150404802556759113758),(97,69519064483546403141206063),(119,1540279456911474710),(123,10604445729),(126,247724370401951767),(145,111234457600773039487164461),(146,14905419600110310195234),(147,11807001703885046210592),(152,936862529195171882),(156,66524144861216),(167,8671010155020405497970),(176,8523413684433464639535),(204,1121525514999611506),(225,136351656845369),(232,30790016974870),(235,1085496710933176352),(239,74962256072979097403523103),(240,1040445325590577175),(241,202317723639856),(242,1002817873374779577945752330262),(243,63779392602162),(275,819738698756382743),(302,25841274978329),(332,264949393471234821048244518918),(342,1116958684392710171),(344,175925887434784),(351,35364769950886799237021735),(357,1468229558850871302),(360,8855256894083166822423),(364,432),(368,16712081615),(371,420),(372,428),(374,4026925088),(376,16711999602),(390,963870386419859479),(402,15503843473),(409,544983388365463574),(412,1823983689890258962),(418,529893348768790964247219265566),(419,424),(429,17594266632214),(441,11437233557518913232918),(446,1253521),(447,8892393620047482044463),(449,12618090908207934595091),(457,10551929453568162258970),(458,129208120270962),(459,15705358563),(461,15705333875),(473,416),(483,7600770210675497902111),(491,3758489632),(535,62126165450784),(537,16712114290),(556,544997681010171936),(557,62126433886240),(588,8486322008206566809616),(590,136904365719666),(601,16711614578),(610,3481903),(611,3547439),(621,3547447),(628,927841589400092719),(631,16712081522),(633,3547457),(636,136905036890226),(638,136904365981810),(639,3318087),(645,124256962101362),(647,136351656902713),(650,3514711),(657,132506990534801),(670,3416427),(675,98968060395688),(679,1116992773749678110),(680,1116992772810154000),(717,16711491698),(725,96723216208173269390852128),(751,136904701657295),(764,32989040082969),(769,1294369),(810,1085462078800461854),(811,9150296712869919252510),(862,131948911779867),(869,3547423),(871,1441214006924009504),(879,1396182408629731366),(890,3449143),(893,1695904),(915,16175169712),(923,1117021357562339383),(936,15503851727),(937,1892559),(942,819734300642893855),(956,11437229051169768464411),(974,11806425144171730042905),(1006,15503999142),(1023,16174997711),(1036,14905419600110645796898),(1050,1040455773166624934),(1066,113260302041135),(1098,15503909071),(1144,1080977170870698031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x3bc0f3834f057d 0x4c032806703a2 0x78c00a83fb07f2 0x152400681b90376) (w 0xd41748515007e 0x3b402082d9098e 0x342ef81de801b 0x2c1cd88950056)) (q (w 0x492006c0410002 0x198a00ac5370246 0x6c126801503ca 0x19ac367845908b6) (w 0x152427680570cca 0x131c01a86cb007e 0x16200cc0ed05b2 0x2c00c800d0bbe))) (q (q (w 0x1041cd8001074a 0x6f2005c03f09da 0x93c34982991032 0x3611e800704a6) (w 0x4c19581a10261 0x4e4176802b0b3a 0x4cc0dc81bb106a 0x1140288339001a)) (q (w 0x14c16c84db098e 0x36076839b0082 0x194060808903a1 0x10402980ed001a) (w 0xe4c0f0400d8736 0x4e16c86cb06b6 0x3408b81130ef1 0x3616c84db0026)))) (q (q (q (w 0x15c337801700d1 0x16ac39b8372802f 0x5c009800d01da 0x13b426d800b00a6) (w 0x4020803f05b2 0x8c4002400b8736 0x7e401883e6800b 0x8e41fb80111032)) (q (w 0x6dc393823d000e 0x153c05d81c70372 0x17741cd800100a6 0x14f416c84db0bda) (w 0x10400585f10766 0x1e741be85a0800f 0x21542f9803f09da 0x2c003800d8082))) (q (q (w 0x442ef80aa8023 0x4020800b000e 0xcac3a840078736 0x427485e30eba) (w 0x10ba005c041000e 0x18f42ef80410386 0x178c274875d0016 0x4020839b000e)) (q (w 0x940eb8654800f 0x36006800b800e 0xec2f480fd0009 0x93427684c7112a) (w 0xf5c01f82d90156 0x17cc0e7800d0bd6 0x1042ee85ed0016 0x16000800707ba))))) (q (q (q (q (w 0x100c000837f0081 0x5c002400b800e 0x11c217400d8082 0x2c00688f10082) (w 0xe0a005c0010082 0x5427f83390596 0x131c2a4803503c6 0xfc127824d0a2a)) (q (w 0x10bc22d82e905b2 0x4a006c051039e 0xac170800d0d7a 0xe940208455112a) (w 0x2c18580050002 0x2c44a80008023 0x77c22c800c8027 0x1400083a50082))) (q (q (w 0xac008800b0616 0xab4344400b8026 0xb641ad84f3024e 0x4c01580970016) (w 0x1600380050022 0x1e00284e90081 0x10400383250eb9 0xf400080050bc6)) (q (w 0x96c14782b08003 0x1e17e808a800b 0x602f86030001 0x1ec1f58073006d) (w 0x244138846b0052 0x66421984b30b36 0x16b412886308017 0x4605982d8801b)))) (q (q (q (w 0x2d4318800d014d 0x199a009c0410002 0x10bc058801d0022 0x2d4318800d044e) (w 0xaa006c0410002 0x1041e3800d0026 0x2e4040823c801b 0x742f780c3027a)) (q (w 0x17e426d85f30392 0xb6412e842f07ae 0x17b42ee80410002 0x462f185a104a2) (w 0x3e277800f0bed 0x195c00783450bdd 0x10bc2f984ef0bee 0x10400080110056))) (q (q (w 0x178c2d082510bce 0x17c01e800d0c06 0x2e000800a801b 0x3e21782d1016d) (w 0x32008c001003d 0x20c0b04013815a 0x142c04c82cf0fba 0x401e8041072a)) (q (w 0x151c16d814e802b 0x1fc00380990066 0x1e0008395002a 0xac005850f001d) (w 0x1c01e80410026 0x148c0884007801a 0x3400384030df6 0x2e44a800c800f)))))) (q (q (q (q (w 0x1c00580710019 0x143c217400b8002 0xf402080b10016 0x2e00687ff0002) (w 0x32007c00105e1 0x1ac1a440138ea6 0x1c1cb849d09fa 0x1e00580010026)) (q (w 0x4e00080a70081 0x562d383330c81 0x4c2d083330bed 0xc8418b82c1002a) (w 0xac18680070a1e 0x3dc006803d0016 0x2cc333400780be 0x10400082d900ae))) (q (q (w 0x24420384f88017 0x4010859b00f2 0x25c005400d800e 0x340cc400b8056) (w 0x44005400d8002 0x10427480010006 0x1544051857e8017 0x114008c5910932)) (q (w 0xdf4056802b012e 0x400180070082 0x1d72001c00d0016 0xc020800706fa) (w 0x73400680ba8007 0xc003837d0b02 0xe301803d0082 0x1ac004804f003d)))) (q (q (q (w 0x26000849d09fa 0xdf4020889510a9 0x1544053400b800e 0x104005802b008a) (w 0x3c003837d0002 0x1c1be80410eba 0x1b7c0e5809e8017 0x4e40028049011a)) (q (w 0x160c2c985970afe 0x16742ca80110932 0x1bd401f84ed0002 0x1041a384c505ce) (w 0x243ae8041008a 0xc020800b072e 0x22000c00706fa 0x73405d800f072e))) (w 0x1041be80010b02 0xf43018003000e 0xbe 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h32 h55 h59 h61 h95 h97 h108 h110 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u109 := (R u126 (R u112 (R u110 Z2358 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2367 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2369 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2371 110) 112) 126)
  have u48 := (R u112 Z2435 112)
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
  have u100 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1799 100)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1260,(R Z2779 u62 62),Z3993⟩,⟨Z515,(R (R Z1473 u31 31) u61 61),Z3324,(R Z4127 u109 109)⟩,⟨(R u32 Z785 32),(R (R (R Z1900 u97 97) u102 102) u109 109),Z3644,(R u32 Z785 32)⟩,⟨Z1046,(R u63 Z2399 63),Z3897,Z1046⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),(R (R Z2909 u119 119) u128 128),(R Z4024 u109 109)⟩,⟨Z545,(R u127 (R u95 Z1597 95) 127),Z3462,Z4162⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 (R u100 Z2042 100) 112),Z3739,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2560 18) 34),Z3919,(R u18 Z1094 18)⟩⟩,⟨⟨(R u7 Z302 7),Z1370,Z2968,Z4048⟩,⟨Z619,Z1746,Z3536,Z619⟩,⟨Z937,Z2080,Z3810,Z937⟩,⟨(R u95 Z1160 95),Z2654,(R Z3941 u78 78),(R u95 Z1160 95)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1413 32),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4103⟩,⟨(R (R Z668 u78 78) u109 109),(R u100 (R u98 Z1829 98) 100),Z3591,(R (R Z668 u78 78) u109 109)⟩,⟨(R u82 Z997 82),(R (R Z2218 u108 108) u111 111),Z3854,(R u82 Z997 82)⟩,⟨Z1215,Z2719,Z3963,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,(R u126 Z2794 126),(R Z3997 u109 109)⟩,⟨Z520,(R u32 Z1501 32),Z3333,(R Z4131 u109 109)⟩,⟨(R u32 Z794 32),(R u34 Z1917 34),Z3670,(R u32 Z794 32)⟩,⟨Z1065,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3901,Z1065⟩⟩,⟨⟨Z194,(R u82 Z1329 82),Z2922,Z4030⟩,⟨Z554,(R u32 Z1617 32),Z3488,Z554⟩,⟨(R u82 Z902 82),(R u112 Z2046 112),Z3765,(R u82 Z902 82)⟩,⟨(R u82 Z1113 82),Z2604,Z3924,(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z310 7),(R u95 Z1384 95),(R Z2991 u62 62),Z4057⟩,⟨Z625,(R Z1768 u36 36),Z3546,Z625⟩,⟨Z952,(R (R (R Z2112 u97 97) u106 106) u109 109),Z3826,Z952⟩,⟨(R u32 Z1184 32),(R Z2673 u36 36),(R Z3945 u78 78),(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z434 65),Z1429,(R u126 (R u110 Z3223 110) 126),Z4109⟩,⟨Z724,(R (R u100 Z1850 100) u108 108),Z3602,Z724⟩,⟨(R u82 Z1009 82),Z2233,Z3866,(R u82 Z1009 82)⟩,⟨(R Z1229 u96 96),(R (R Z2726 u55 55) u61 61),Z3970,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u18 Z1290 18),Z2872,Z4009⟩,⟨Z528,(R u32 Z1514 32),Z3341,Z4147⟩,⟨(R (R Z824 u78 78) u96 96),(R Z1979 u55 55),Z3718,(R (R Z824 u78 78) u96 96)⟩,⟨Z1074,Z2512,(R Z3908 u109 109),Z1074⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1343,(R (R Z2938 u59 59) u61 61),Z4038⟩,⟨Z568,(R u32 (R Z1629 u31 31) 32),Z3495,Z568⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u100 Z2056 100),Z3787,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u82 Z1121 82),(R (R Z2620 u55 55) u59 59),(R Z3930 u109 109),(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z317 7),(R u32 Z1400 32),(R u126 Z3004 126),Z4062⟩,⟨Z631,(R u100 Z1779 100),Z3572,Z631⟩,⟨Z967,Z2170,Z3833,Z967⟩,⟨Z1192,(R u100 Z2681 100),(R Z3953 u78 78),Z1192⟩⟩,⟨⟨(R u65 Z447 65),(R Z1441 u96 96),(R u63 Z3269 63),(R Z4114 u109 109)⟩,⟨(R u95 Z756 95),Z1860,Z3617,(R u95 Z756 95)⟩,⟨Z1025,Z2294,Z3881,Z1025⟩,⟨Z1242,(R (R Z2748 u119 119) u125 125),Z3976,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1302 18),(R Z2884 u55 55),Z4017⟩,⟨Z532,(R (R Z1547 u78 78) u96 96),Z3452,Z4156⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3733,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1083 18),(R (R Z2538 u97 97) u114 114),Z3914,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),(R (R Z2960 u123 123) u125 125),Z4044⟩,⟨(R Z615 u108 108),(R u34 (R u1 Z1666 1) 34),Z3505,(R Z615 u108 108)⟩,⟨Z926,Z2070,Z3800,Z926⟩,⟨(R u7 Z1135 7),(R (R Z2645 u119 119) u123 123),Z3936,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z323 7),(R u32 Z1406 32),(R Z3094 u59 59),(R Z4083 u109 109)⟩,⟨Z637,Z1790,Z3578,Z637⟩,⟨(R u18 Z974 18),(R Z2195 u59 59),Z3842,(R u18 Z974 18)⟩,⟨(R u32 Z1200 32),(R u100 Z2692 100),(R Z3958 u78 78),(R u32 Z1200 32)⟩⟩,⟨⟨Z471,Z1453,Z3318,Z4120⟩,⟨Z779,Z1872,Z3635,Z779⟩,⟨Z1038,(R Z2302 u61 61),Z3885,Z1038⟩,⟨Z1251,Z2756,Z3981,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1265,(R u126 Z2781 126),Z3994⟩,⟨Z517,(R u95 Z1475 95),Z3325,(R Z4128 u109 109)⟩,⟨Z788,(R (R (R Z1903 u97 97) u102 102) u109 109),Z3649,Z788⟩,⟨Z1048,(R u63 Z2401 63),Z3898,Z1048⟩⟩,⟨⟨(R (R Z164 u2 2) u36 36),(R u82 Z1323 82),(R (R Z2910 u119 119) u128 128),Z4026⟩,⟨Z547,(R u127 (R u95 Z1598 95) 127),Z3463,Z4163⟩,⟨(R u18 Z890 18),(R u100 Z2043 100),Z3741,(R u18 Z890 18)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2561 18) 34),Z3920,(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z305 7),(R u95 Z1372 95),Z2969,Z4053⟩,⟨Z620,Z1763,Z3539,Z620⟩,⟨Z938,Z2083,Z3813,Z938⟩,⟨(R u95 Z1166 95),Z2656,(R Z3942 u78 78),(R u95 Z1166 95)⟩⟩,⟨⟨(R u1 Z421 1),Z1418,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4104 u109 109)⟩,⟨Z674,(R u100 (R u98 Z1837 98) 100),Z3594,Z674⟩,⟨(R u82 Z998 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3858,(R u82 Z998 82)⟩,⟨Z1218,(R (R Z2721 u55 55) u61 61),Z3964,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1282,(R (R Z2802 u102 102) u114 114),(R Z3998 u109 109)⟩,⟨Z522,(R u32 Z1502 32),Z3335,Z4141⟩,⟨(R u112 Z810 112),Z1958,Z3684,(R u112 Z810 112)⟩,⟨Z1069,Z2488,Z3902,Z1069⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u82 Z1331 82),(R (R Z2933 u59 59) u61 61),Z4031⟩,⟨Z557,(R u32 Z1618 32),Z3489,Z557⟩,⟨(R u82 Z906 82),Z2047,Z3773,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R (R Z2615 u55 55) u59 59),Z3926,(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z314 7),Z1394,(R u126 Z2992 126),Z4059⟩,⟨Z627,(R Z1769 u36 36),Z3553,Z627⟩,⟨Z953,(R (R (R Z2115 u97 97) u106 106) u109 109),Z3828,Z953⟩,⟨(R u32 Z1187 32),Z2678,(R Z3949 u78 78),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z437 65),Z1430,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4110⟩,⟨(R u7 Z726 7),Z1852,Z3613,(R u7 Z726 7)⟩,⟨(R u82 Z1010 82),(R (R Z2249 u36 36) u48 48),Z3868,(R u82 Z1010 82)⟩,⟨Z1235,Z2733,(R Z3971 u109 109),Z1235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u18 Z1293 18),(R Z2880 u55 55),Z4010⟩,⟨Z529,(R Z1525 u62 62),Z3351,Z4149⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),Z3719,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1076,Z2513,Z3910,Z1076⟩⟩,⟨⟨(R u1 Z211 1),Z1344,Z2946,Z4039⟩,⟨Z586,(R u32 (R Z1630 u31 31) 32),Z3496,Z586⟩,⟨Z917,(R u112 Z2057 112),Z3789,Z917⟩,⟨Z1129,Z2630,Z3932,Z1129⟩⟩,⟨⟨(R u7 Z318 7),(R u32 Z1401 32),(R (R Z3015 u106 106) u114 114),Z4063⟩,⟨Z632,(R u100 Z1780 100),Z3574,Z632⟩,⟨Z970,Z2185,Z3835,Z970⟩,⟨(R u32 Z1196 32),Z2682,(R Z3955 u78 78),(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1442 u96 96),(R u63 (R u32 Z3271 32) 63),Z4116⟩,⟨(R (R Z772 u71 71) u111 111),Z1866,Z3619,(R (R Z772 u71 71) u111 111)⟩,⟨Z1027,(R (R Z2297 u46 46) u61 61),Z3882,Z1027⟩,⟨Z1245,(R (R Z2750 u119 119) u125 125),Z3977,Z1245⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1303 18),Z2898,Z4018⟩,⟨Z539,(R u127 (R u95 Z1592 95) 127),Z3456,Z4158⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,Z3735,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1087 18),(R (R Z2539 u97 97) u114 114),Z3915,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1364 u31 31) u59 59),(R (R Z2961 u123 123) u125 125),Z4045⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1668 1) 34),Z3517,(R Z616 u108 108)⟩,⟨Z934,Z2074,Z3801,Z934⟩,⟨(R u7 Z1141 7),(R (R Z2646 u119 119) u123 123),Z3937,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z402 u71 71),(R u32 Z1407 32),(R Z3096 u59 59),Z4093⟩,⟨Z638,Z1791,Z3579,Z638⟩,⟨(R u18 Z981 18),(R Z2196 u59 59),Z3847,(R u18 Z981 18)⟩,⟨(R u32 Z1202 32),(R u100 Z2693 100),(R Z3959 u78 78),(R u32 Z1202 32)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R (R Z1469 u31 31) u61 61),Z3319,Z4121⟩,⟨(R u32 Z780 32),Z1874,Z3639,(R u32 Z780 32)⟩,⟨Z1039,(R u63 Z2394 63),Z3886,Z1039⟩,⟨Z1254,Z2757,Z3983,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1268,Z2783,Z3995⟩,⟨Z518,(R Z1498 u125 125),Z3327,(R Z4129 u109 109)⟩,⟨(R u32 Z789 32),(R u34 Z1906 34),Z3651,(R u32 Z789 32)⟩,⟨Z1053,(R u63 Z2402 63),Z3899,Z1053⟩⟩,⟨⟨(R u100 Z185 100),(R u82 Z1325 82),(R Z2911 u128 128),Z4028⟩,⟨Z548,(R u127 (R u95 Z1599 95) 127),Z3465,Z4165⟩,⟨(R u18 (R Z900 u2 2) 18),(R u100 Z2044 100),Z3756,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1107 82),Z2594,Z3922,(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 Z308 7),(R u95 Z1378 95),Z2975,Z4054⟩,⟨Z621,Z1764,Z3540,Z621⟩,⟨Z940,Z2086,Z3817,Z940⟩,⟨(R (R Z1178 u71 71) u119 119),Z2665,(R Z3943 u78 78),(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u1 Z423 1),Z1424,(R (R Z3123 u108 108) u128 128),Z4106⟩,⟨(R Z694 u46 46),(R u100 (R u98 Z1838 98) 100),Z3595,(R Z694 u46 46)⟩,⟨(R u82 Z1000 82),(R (R Z2220 u108 108) u123 123),Z3860,(R u82 Z1000 82)⟩,⟨Z1224,(R (R Z2722 u55 55) u61 61),Z3965,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1285,Z2859,Z4005⟩,⟨Z524,(R u32 Z1503 32),Z3337,Z4143⟩,⟨(R u112 Z812 112),(R u7 Z1973 7),Z3686,(R u112 Z812 112)⟩,⟨Z1070,Z2499,Z3906,Z1070⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u82 Z1334 82),(R (R Z2934 u59 59) u61 61),Z4032⟩,⟨Z558,(R u32 (R Z1627 u31 31) 32),Z3491,Z558⟩,⟨(R u82 Z907 82),(R u112 (R u100 Z2054 100) 112),Z3774,(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),(R (R Z2616 u55 55) u59 59),Z3928,(R u82 Z1119 82)⟩⟩,⟨⟨(R u7 Z315 7),(R u32 Z1395 32),Z2995,Z4060⟩,⟨Z628,(R u100 Z1777 100),Z3559,Z628⟩,⟨Z961,(R u34 Z2125 34),Z3829,Z961⟩,⟨(R u32 Z1190 32),(R u100 Z2679 100),(R Z3950 u78 78),(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z441 65),Z1436,(R u63 Z3235 63),Z4111⟩,⟨(R u7 Z735 7),Z1854,Z3614,(R u7 Z735 7)⟩,⟨(R u82 Z1011 82),Z2289,Z3875,(R u82 Z1011 82)⟩,⟨Z1236,Z2736,Z3973,Z1236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u18 Z1297 18),(R Z2881 u55 55),Z4011⟩,⟨Z530,(R u126 Z1533 126),Z3385,Z4153⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3722,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1077 18),Z2525,Z3912,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1349,Z2958,(R Z4040 u109 109)⟩,⟨Z597,(R u32 (R Z1631 u31 31) 32),Z3498,Z597⟩,⟨Z922,Z2064,Z3795,Z922⟩,⟨Z1130,(R (R Z2641 u119 119) u123 123),Z3934,Z1130⟩⟩,⟨⟨(R u7 Z319 7),Z1403,Z3071,Z4079⟩,⟨Z633,(R u100 Z1781 100),Z3575,Z633⟩,⟨(R u18 Z971 18),(R Z2191 u59 59),Z3837,(R u18 Z971 18)⟩,⟨(R u32 Z1197 32),(R u100 Z2690 100),(R Z3956 u78 78),(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z452 65),Z1447,(R u63 (R u32 Z3273 32) 63),Z4118⟩,⟨Z777,Z1867,Z3620,Z777⟩,⟨Z1032,(R (R Z2299 u46 46) u61 61),Z3883,Z1032⟩,⟨Z1247,(R (R Z2752 u119 119) u125 125),Z3978,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1306 18),(R (R Z2906 u119 119) u128 128),Z4022⟩,⟨Z543,(R u127 (R u95 Z1594 95) 127),Z3458,Z4159⟩,⟨(R u82 (R u65 Z862 65) 82),Z2014,Z3737,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1088 18),(R u34 (R u18 Z2551 18) 34),Z3916,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R (R Z1366 u31 31) u59 59),(R (R Z2964 u123 123) u125 125),Z4046⟩,⟨(R Z617 u108 108),(R u34 (R u1 Z1669 1) 34),Z3521,(R Z617 u108 108)⟩,⟨Z935,Z2076,Z3803,Z935⟩,⟨(R (R Z1151 u31 31) u55 55),Z2647,Z3938,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z406,(R u32 Z1411 32),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4095⟩,⟨(R (R Z666 u78 78) u109 109),(R u100 (R u98 Z1826 98) 100),Z3586,(R (R Z666 u78 78) u109 109)⟩,⟨(R u18 Z983 18),Z2211,Z3848,(R u18 Z983 18)⟩,⟨Z1205,Z2700,Z3961,Z1205⟩⟩,⟨⟨Z512,(R (R Z1470 u31 31) u61 61),Z3321,Z4122⟩,⟨Z782,Z1894,Z3641,Z782⟩,⟨Z1043,(R u63 Z2396 63),Z3895,Z1043⟩,⟨Z1256,Z2763,Z3984,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1274,(R u126 Z2788 126),Z3996⟩,⟨Z519,Z1500,Z3328,(R Z4130 u109 109)⟩,⟨(R u32 Z791 32),(R u34 Z1911 34),Z3665,(R u32 Z791 32)⟩,⟨Z1058,(R u112 (R u110 Z2476 110) 112),Z3900,Z1058⟩⟩,⟨⟨(R u100 Z187 100),(R u82 Z1328 82),Z2912,Z4029⟩,⟨Z551,(R (R u95 Z1600 95) u96 96),Z3467,Z551⟩,⟨(R u82 Z901 82),(R u112 Z2045 112),Z3763,(R u82 Z901 82)⟩,⟨(R u82 Z1109 82),Z2598,Z3923,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z309 7),(R u95 Z1379 95),(R Z2990 u62 62),(R Z4055 u109 109)⟩,⟨Z622,Z1766,Z3543,Z622⟩,⟨Z941,Z2106,Z3823,Z941⟩,⟨Z1182,(R Z2671 u36 36),(R Z3944 u78 78),Z1182⟩⟩,⟨⟨(R u1 Z424 1),Z1428,(R u126 (R u110 Z3220 110) 126),Z4108⟩,⟨(R Z695 u46 46),(R u100 (R u98 Z1841 98) 100),Z3596,(R Z695 u46 46)⟩,⟨(R u82 Z1007 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3861,(R u82 Z1007 82)⟩,⟨Z1227,(R (R Z2724 u55 55) u61 61),Z3969,Z1227⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1288,Z2871,Z4007⟩,⟨Z525,(R u32 Z1512 32),Z3339,Z4145⟩,⟨(R u112 Z821 112),(R u7 Z1976 7),Z3706,(R u112 Z821 112)⟩,⟨Z1072,Z2511,Z3907,Z1072⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1341,(R (R Z2935 u59 59) u61 61),Z4034⟩,⟨Z559,(R u32 (R Z1628 u31 31) 32),Z3493,Z559⟩,⟨(R u82 Z910 82),(R u112 (R u100 Z2055 100) 112),Z3784,(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),(R (R Z2619 u55 55) u59 59),Z3929,(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z316 7),(R u32 Z1399 32),(R u126 Z2998 126),Z4061⟩,⟨Z630,(R u100 Z1778 100),Z3560,Z630⟩,⟨Z964,(R u34 Z2131 34),Z3830,Z964⟩,⟨(R u32 Z1191 32),Z2680,(R (R Z3951 u78 78) u109 109),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z446 65),Z1440,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4112⟩,⟨(R Z747 u31 31),Z1855,Z3616,(R Z747 u31 31)⟩,⟨Z1023,Z2291,Z3880,Z1023⟩,⟨Z1239,(R (R Z2747 u119 119) u125 125),Z3975,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1299 18),(R Z2883 u55 55),Z4013⟩,⟨Z531,(R u126 Z1535 126),Z3434,Z4154⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3725,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1081 18),(R (R Z2537 u97 97) u114 114),Z3913,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1355,(R (R Z2959 u123 123) u125 125),Z4042⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1663 1) 34),Z3500,(R Z613 u108 108)⟩,⟨Z924,Z2065,Z3799,Z924⟩,⟨(R u7 Z1132 7),(R (R Z2642 u119 119) u123 123),Z3935,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z320 7),Z1404,(R Z3093 u59 59),Z4081⟩,⟨Z634,Z1789,Z3577,Z634⟩,⟨(R u18 Z972 18),(R Z2193 u59 59),Z3840,(R u18 Z972 18)⟩,⟨(R u32 Z1199 32),Z2691,(R Z3957 u78 78),(R u32 Z1199 32)⟩⟩,⟨⟨Z459,Z1452,Z3317,Z4119⟩,⟨Z778,Z1868,Z3632,Z778⟩,⟨Z1037,(R (R Z2300 u46 46) u61 61),Z3884,Z1037⟩,⟨Z1248,Z2753,Z3979,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1316 82),(R (R Z2907 u119 119) u128 128),Z4023⟩,⟨Z544,(R u127 (R u95 Z1595 95) 127),Z3460,Z4160⟩,⟨(R u82 (R u65 Z864 65) 82),Z2021,Z3738,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1089 18),(R u34 (R u18 Z2557 18) 34),(R Z3918 u78 78),(R u18 Z1089 18)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u102 102),(R (R Z1367 u31 31) u59 59),Z2965,Z4047⟩,⟨Z618,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3524,Z618⟩,⟨Z936,Z2077,Z3806,Z936⟩,⟨(R u95 Z1157 95),Z2652,(R Z3940 u78 78),(R u95 Z1157 95)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1412 32),(R (R Z3119 u123 123) u128 128),Z4097⟩,⟨(R (R Z667 u78 78) u109 109),(R u100 (R u98 Z1828 98) 100),Z3589,(R (R Z667 u78 78) u109 109)⟩,⟨(R u18 Z985 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3849,(R u18 Z985 18)⟩,⟨Z1212,Z2707,Z3962,Z1212⟩⟩,⟨⟨Z513,(R (R Z1471 u31 31) u61 61),Z3323,(R Z4125 u109 109)⟩,⟨(R u32 Z783 32),(R (R (R Z1899 u97 97) u102 102) u109 109),Z3642,(R u32 Z783 32)⟩,⟨Z1044,(R u63 Z2398 63),(R Z3896 u78 78),Z1044⟩,⟨Z1259,(R Z2778 u62 62),Z3985,Z1259⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

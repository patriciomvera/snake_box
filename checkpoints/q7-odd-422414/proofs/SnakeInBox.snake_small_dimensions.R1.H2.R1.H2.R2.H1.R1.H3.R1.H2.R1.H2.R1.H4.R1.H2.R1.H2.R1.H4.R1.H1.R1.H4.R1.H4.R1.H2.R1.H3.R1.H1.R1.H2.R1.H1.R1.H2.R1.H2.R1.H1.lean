import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2539868 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 851282596235411612) (lf 3440993) (lf 17314234378)) (node (lf 6789122479188201341064) (lf 12322848423588720623630) (lf 126456051843126) (lf 6789122479188201341064)) (node (lf 1417385) (lf 761947) (lf 1417385) (lf 1417385)) (node (lf 11879686289) (lf 2007157) (lf 11879686289) (lf 11879686289))) (node (node (lf 2885804043) (lf 1745101) (lf 3375481) (lf 2885804043)) (node (lf 120409073901723) (lf 1728595) (lf 1982578) (lf 120409073901723)) (node (lf 7046766631) (lf 6375989279) (lf 7046766631) (lf 7046766631)) (node (lf 4094107701) (lf 3195139) (lf 4094107701) (lf 4094107701))) (node (node (lf 11745353871) (lf 14027399367) (lf 85771570872336) (lf 11745353871)) (node (lf 8117414157133615939732) (lf 14832836821) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 10994736881380184383498) (lf 1612345298024710182) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 101167352135830) (lf 3309861) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 30238650327059) (lf 128657491853515) (lf 113260167282716) (lf 30238650327059)) (node (lf 2214846493) (lf 729113) (lf 2214846493) (lf 2214846493)) (node (lf 25841409253391) (lf 129758144315562) (lf 25841409253391) (lf 25841409253391)) (node (lf 11584834533905444192282) (lf 3547567) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 1237135) (lf 4228309039) (lf 3342691) (lf 1237135)) (node (lf 1269787) (lf 114363102478478) (lf 119859250413626) (lf 1269787)) (node (lf 1368103) (lf 761933) (lf 1368103) (lf 1368103)) (node (lf 32439284441139) (lf 958517) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 112710479126669) (lf 179227241021511) (lf 3219847) (lf 112710479126669)) (node (lf 119859250970779) (lf 1522279351851835410) (lf 119859250970779) (lf 119859250970779)) (node (lf 15637815465) (lf 1585318751787155488) (lf 15637815465) (lf 15637815465)) (node (lf 16443154611) (lf 3326211) (lf 16443154611) (lf 16443154611))) (node (node (lf 6493974569610265067656) (lf 15638143177) (lf 119856431841296) (lf 6493974569610265067656)) (node (lf 17044242358287) (lf 14832803989) (lf 17044242358287) (lf 17044242358287)) (node (lf 102266259734699) (lf 127008761233574) (lf 102266259734699) (lf 102266259734699)) (node (lf 3825655861) (lf 3244331) (lf 3825655861) (lf 3825655861))) (node (node (lf 12282175639) (lf 5436448781) (lf 100066161770526) (lf 12282175639)) (node (lf 2214830097) (lf 1794139) (lf 2214830097) (lf 2214830097)) (node (lf 97318524510375) (lf 130307900154029) (lf 97318524510375) (lf 97318524510375)) (node (lf 103366643761306) (lf 3211591) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1630359) (lf 1548465) (lf 3309929) (lf 1630359)) (node (lf 32437673615379) (lf 5436465229) (lf 126457662455886) (lf 32437673615379)) (node (lf 1324114368627277863) (lf 121510666338508) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 102816619602099) (lf 206715971371064) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 43432789811215) (lf 15503843527) (lf 3359103) (lf 43432789811215)) (node (lf 103914386186389) (lf 133055538430163) (lf 103914386186389) (lf 103914386186389)) (node (lf 1400875) (lf 194621209395299) (lf 1400875) (lf 1400875)) (node (lf 31339772698647) (lf 3514795) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 5570256915) (lf 58829979639883) (lf 86871619387416) (lf 5570256915)) (node (lf 86441664369572064459407374) (lf 14161600663) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094042157) (lf 15638249672) (lf 4094042157) (lf 4094042157)) (node (lf 12416639145) (lf 3178801) (lf 12416639145) (lf 12416639145))) (node (node (lf 1302679) (lf 13758980237) (lf 126454441230366) (lf 1302679)) (node (lf 88521357598865) (lf 120410684874907) (lf 88521357598865) (lf 88521357598865)) (node (lf 96768768655502) (lf 1666395641519816754) (lf 96768768655502) (lf 96768768655502)) (node (lf 4094124077) (lf 3490127) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 11342651529) (lf 103366442483872) (lf 3482023) (lf 11342651529)) (node (lf 50031738740763) (lf 114912858284177) (lf 1785946) (lf 50031738740763)) (node (lf 12282355879) (lf 778319) (lf 12282355879) (lf 12282355879)) (node (lf 102266796671155) (lf 208914994659388) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 43433863667727) (lf 5973286983) (lf 3473791) (lf 43433863667727)) (node (lf 121506572181645) (lf 14564368595) (lf 121506572181645) (lf 121506572181645)) (node (lf 58827831894059) (lf 16242262243) (lf 58827831894059) (lf 58827831894059)) (node (lf 11437260579116744491030) (lf 3359007) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 116560313417877) (lf 129207314784459) (lf 128653061865496) (lf 116560313417877)) (node (lf 87971601760398) (lf 14094483606) (lf 87971601760398) (lf 87971601760398)) (node (lf 12685025453) (lf 1630361895557480490) (lf 12685025453) (lf 12685025453)) (node (lf 12416524441) (lf 3391803) (lf 12416524441) (lf 12416524441))) (node (node (lf 101715094446217) (lf 14832738445) (lf 1425454) (lf 101715094446217)) (node (lf 10805813401) (lf 120410617757850) (lf 10805813401) (lf 10805813401)) (node (lf 11879702701) (lf 134156727894226) (lf 11879702701) (lf 11879702701)) (node (lf 12685107357) (lf 3391835) (lf 12685107357) (lf 12685107357))))) (node (node (node (node (lf 1171593) (lf 4228341815) (lf 3490145) (lf 1171593)) (node (lf 7969714099905612644488) (lf 12322848423588720590862) (lf 128655075131446) (lf 7969714099905612644488)) (node (lf 1482921) (lf 6241869853) (lf 1482921) (lf 1482921)) (node (lf 11879653521) (lf 958579) (lf 11879653521) (lf 11879653521))) (node (node (lf 5033287691) (lf 14228750536) (lf 3424633) (lf 5033287691)) (node (lf 102265185861787) (lf 63228026200147) (lf 102265185861787) (lf 102265185861787)) (node (lf 11879653543) (lf 1585318752055656528) (lf 11879653543) (lf 11879653543)) (node (lf 12416622771) (lf 3227907) (lf 12416622771) (lf 12416622771))) (node (node (lf 13892837519) (lf 14564270279) (lf 86871082516496) (lf 13892837519)) (node (lf 8117414157133615939724) (lf 16443449557) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 127558852821190) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352037526) (lf 3326245) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10671562903) (lf 5436448843) (lf 128653330300956) (lf 10671562903)) (node (lf 2214846489) (lf 14564368537) (lf 2214846489) (lf 2214846489)) (node (lf 11142112670088899674126) (lf 129207784521898) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 102816351084699) (lf 3178821) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1368207) (lf 4228309023) (lf 3424615) (lf 1368207)) (node (lf 32437673631771) (lf 114363102445710) (lf 1523770) (lf 32437673631771)) (node (lf 30239724216359) (lf 761885) (lf 30239724216359) (lf 30239724216359)) (node (lf 63225610018867) (lf 16443408564) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 112711552966797) (lf 13893181639) (lf 3375485) (lf 112711552966797)) (node (lf 85837127663781805736280084) (lf 14698586323) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15637881001) (lf 1859683) (lf 15637881001) (lf 15637881001)) (node (lf 12416622741) (lf 3350935) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674566190327676371080) (lf 15638012041) (lf 126453501706256) (lf 7674566190327676371080)) (node (lf 86441664369572614550798358) (lf 14564352199) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128654538801323) (lf 7047274569) (lf 128654538801323) (lf 128654538801323)) (node (lf 3825655849) (lf 3309867) (lf 3825655849) (lf 3825655849))) (node (node (lf 1253527) (lf 14027432139) (lf 102265185058846) (lf 1253527)) (node (lf 2214797329) (lf 12765570287955625001034) (lf 2214797329) (lf 2214797329)) (node (lf 792729753094504590) (lf 15906472108) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 102816283967642) (lf 3342663) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1630375) (lf 1515697) (lf 3391851) (lf 1630375)) (node (lf 50029859659795) (lf 5436465225) (lf 1687630) (lf 50029859659795)) (node (lf 11745435815) (lf 121510666338460) (lf 11745435815) (lf 11745435815)) (node (lf 133602945179827) (lf 206715166064696) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 43433863553039) (lf 1695943) (lf 3383707) (lf 43433863553039)) (node (lf 121506572230805) (lf 5973385299) (lf 121506572230805) (lf 121506572230805)) (node (lf 32438747504683) (lf 133606435250403) (lf 32438747504683) (lf 32438747504683)) (node (lf 30239992635415) (lf 3547567) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 99516339658901) (lf 50033081278475) (lf 113259898847256) (lf 99516339658901)) (node (lf 88521357615255) (lf 14497235142) (lf 88521357615255) (lf 88521357615255)) (node (lf 11879686315) (lf 15638003880) (lf 11879686315) (lf 11879686315)) (node (lf 12416639129) (lf 3424567) (lf 12416639129) (lf 12416639129))) (node (node (lf 12282224791) (lf 14832771277) (lf 128653464518686) (lf 12282224791)) (node (lf 10805829785) (lf 120960977617098) (lf 10805829785) (lf 10805829785)) (node (lf 96218677297294) (lf 1666395641519685682) (lf 96218677297294) (lf 96218677297294)) (node (lf 4094124061) (lf 3162451) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 92919001391241) (lf 178126521466952) (lf 3391859) (lf 92919001391241)) (node (lf 102815008792731) (lf 114912791199888) (lf 128658296356966) (lf 102815008792731)) (node (lf 127005875364007) (lf 778271) (lf 127005875364007) (lf 127005875364007)) (node (lf 133053122248883) (lf 25636356158) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 10671497359) (lf 7047028807) (lf 3506559) (lf 10671497359)) (node (lf 121508719730837) (lf 14832804051) (lf 121508719730837) (lf 121508719730837)) (node (lf 58827026554891) (lf 1892455) (lf 58827026554891) (lf 58827026554891)) (node (lf 101717107957927) (lf 3490079) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 1237015) (lf 129207314800843) (lf 1245208) (lf 1237015)) (node (lf 87421510402190) (lf 1777753) (lf 87421510402190) (lf 87421510402190)) (node (lf 15906250925) (lf 129207851638955) (lf 15906250925) (lf 15906250925)) (node (lf 1531963) (lf 3506491) (lf 1531963) (lf 1531963))) (node (node (lf 119307280490633) (lf 8707854109071898132620) (lf 102266795671606) (lf 119307280490633)) (node (lf 10805813393) (lf 1810525) (lf 10805813393) (lf 10805813393)) (node (lf 11879702697) (lf 134156727894194) (lf 11879702697) (lf 11879702697)) (node (lf 103916399599773) (lf 3490139) (lf 103916399599773) (lf 103916399599773))))) (node (node (node (node (lf 1237129) (lf 4228341807) (lf 3514795) (lf 1237129)) (node (lf 7969822186296669536392) (lf 12322848423038629232654) (lf 1490998) (lf 7969822186296669536392)) (node (lf 1482925) (lf 6241869853) (lf 1482925) (lf 1482925)) (node (lf 797232803100295312) (lf 7852679253) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 2885902347) (lf 1630279) (lf 3449251) (lf 2885902347)) (node (lf 119857371906203) (lf 63228026183699) (lf 119857371906203) (lf 119857371906203)) (node (lf 11342766217) (lf 1585318752055656480) (lf 11342766217) (lf 11342766217)) (node (lf 12685058227) (lf 3260675) (lf 12685058227) (lf 12685058227))) (node (node (lf 13892968591) (lf 15638012103) (lf 102264245534736) (lf 13892968591)) (node (lf 8117414157133615890572) (lf 14564368533) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 127558852821158) (lf 129205167038635) (lf 129205167038635)) (node (lf 100617260679318) (lf 3211559) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 100615985504407) (lf 6241755211) (lf 1277980) (lf 100615985504407)) (node (lf 2214846481) (lf 14564270233) (lf 2214846481) (lf 2214846481)) (node (lf 11142112670088899641358) (lf 7315742797) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 103366643826858) (lf 3293509) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1630351) (lf 4228243487) (lf 3457383) (lf 1630351)) (node (lf 50029859676187) (lf 113813011087502) (lf 133053390143546) (lf 50029859676187)) (node (lf 56628540153895) (lf 121510733455517) (lf 56628540153895) (lf 56628540153895)) (node (lf 63225878470707) (lf 206715971502168) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1171471) (lf 15503794375) (lf 3391869) (lf 1171471)) (node (lf 85837127663781805736280076) (lf 16309199059) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15637749897) (lf 63229100089443) (lf 15637749897) (lf 15637749897)) (node (lf 16443187381) (lf 3449251) (lf 16443187381) (lf 16443187381))) (node (node (lf 7674638256168252833928) (lf 1663051) (lf 1179664) (lf 7674638256168252833928)) (node (lf 86441664369572614550798350) (lf 14564352151) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 3288703019) (lf 7047274537) (lf 3288703019) (lf 3288703019)) (node (lf 3825655833) (lf 3457327) (lf 3825655833) (lf 3825655833))) (node (node (lf 12282175639) (lf 14832738507) (lf 113260301500446) (lf 12282175639)) (node (lf 88521357631641) (lf 12765570287955625000986) (lf 88521357631641) (lf 88521357631641)) (node (lf 96768768688294) (lf 1990771) (lf 96768768688294) (lf 96768768688294)) (node (lf 1548349) (lf 3342667) (lf 1548349) (lf 1548349)))) (node (node (node (lf 891803995751956616) (lf 1515681) (lf 3457387) (lf 891803995751956616)) (node (lf 32437673615371) (lf 5436465169) (lf 133054732320846) (lf 32437673615371)) (node (lf 127005338443943) (lf 121510666272924) (lf 127005338443943) (lf 127005338443943)) (node (lf 133603213615283) (lf 208914994790492) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 25840603750411) (lf 15503843527) (lf 3408255) (lf 25840603750411)) (node (lf 121506572230797) (lf 7852433491) (lf 121506572230797) (lf 121506572230797)) (node (lf 58827026571307) (lf 15705358563) (lf 58827026571307) (lf 58827026571307)) (node (lf 11437260579666835947558) (lf 3383707) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 117108525703317) (lf 12175328519691929477130) (lf 119856968712216) (lf 117108525703317)) (node (lf 87971601793174) (lf 14497235094) (lf 87971601793174) (lf 87971601793174)) (node (lf 12684992683) (lf 1925227) (lf 12684992683) (lf 12684992683)) (node (lf 101717107875993) (lf 3522871) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1499287) (lf 15906513101) (lf 1294366) (lf 1499287)) (node (lf 10805829777) (lf 120960977617050) (lf 10805829777) (lf 10805829777)) (node (lf 1450033) (lf 1666395090623021106) (lf 1450033) (lf 1450033)) (node (lf 12685107381) (lf 3277139) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1006739467) (lf 1679561) (lf 3424627) (lf 1006739467)) (node (lf 120407194837147) (lf 114912791167120) (lf 1884262) (lf 120407194837147)) (node (lf 15503581351) (lf 6376087631) (lf 15503581351) (lf 15503581351)) (node (lf 133053390684339) (lf 3162371) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 11745239183) (lf 5973352521) (lf 3539327) (lf 11745239183)) (node (lf 6936696433977169445004) (lf 16443416787) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58827831861259) (lf 1612345848116297798) (lf 58827831861259) (lf 58827831861259)) (node (lf 101717107957911) (lf 3522847) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 17044108140563) (lf 119860593524939) (lf 86871887822876) (lf 17044108140563)) (node (lf 1318945) (lf 729173) (lf 1318945) (lf 1318945)) (node (lf 15906349229) (lf 129758144512202) (lf 15906349229) (lf 15906349229)) (node (lf 11584834534455804051498) (lf 3522875) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 119309428007061) (lf 1695823) (lf 113261912113206) (lf 119309428007061)) (node (lf 10805780625) (lf 6241869909) (lf 10805780625) (lf 10805780625)) (node (lf 97318524493969) (lf 134156727763122) (lf 97318524493969) (lf 97318524493969)) (node (lf 12685058205) (lf 3318163) (lf 12685058205) (lf 12685058205))))) (node (node (node (node (lf 1630345) (lf 4228341791) (lf 3539297) (lf 1630345)) (node (lf 7969822190145161576584) (lf 114363102478534) (lf 113262180548666) (lf 7969822190145161576584)) (node (lf 12081004712) (lf 761941) (lf 12081004712) (lf 12081004712)) (node (lf 1466419) (lf 958549) (lf 1466419) (lf 1466419))) (node (node (lf 95118293082253) (lf 179225630408775) (lf 3187075) (lf 95118293082253)) (node (lf 119859250954395) (lf 1522266157712302098) (lf 119859250954395) (lf 119859250954395)) (node (lf 15637749927) (lf 1585318752055590944) (lf 15637749927) (lf 15637749927)) (node (lf 12148170901) (lf 3293443) (lf 12148170901) (lf 12148170901))) (node (node (lf 113811198828687) (lf 14564335817) (lf 113259361976336) (lf 113811198828687)) (node (lf 1302559) (lf 16443482325) (lf 1302559) (lf 1302559)) (node (lf 129205167055019) (lf 127558852591782) (lf 129205167055019) (lf 129205167055019)) (node (lf 1515577) (lf 3326247) (lf 1515577) (lf 1515577))) (node (node (lf 10671562903) (lf 6241787981) (lf 95668115193886) (lf 10671562903)) (node (lf 2214830105) (lf 119311240331416) (lf 2214830105) (lf 2214830105)) (node (lf 11142112669538808283150) (lf 7315742765) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103366643826842) (lf 3342661) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1368215) (lf 1548473) (lf 3178857) (lf 1368215)) (node (lf 50031738724379) (lf 1712209) (lf 119860592590926) (lf 50031738724379)) (node (lf 56628540203047) (lf 121510733389981) (lf 56628540203047) (lf 56628540203047)) (node (lf 63225610002451) (lf 206715971502136) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 25840603766799) (lf 1646791) (lf 3416479) (lf 25840603766799)) (node (lf 121506840682651) (lf 16309248211) (lf 121506840682651) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 194620672491619) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12685058197) (lf 3482023) (lf 12685058197) (lf 12685058197))) (node (node (lf 1543675923) (lf 50033081294923) (lf 85772107743256) (lf 1543675923)) (node (lf 86441664369572614550765582) (lf 14564253847) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094009387) (lf 1621353597059530792) (lf 4094009387) (lf 4094009387)) (node (lf 12416639157) (lf 3522863) (lf 12416639157) (lf 12416639157))) (node (node (lf 12282224791) (lf 15906480331) (lf 119857371365406) (lf 12282224791)) (node (lf 10805829789) (lf 12765570287955624935450) (lf 10805829789) (lf 10805829789)) (node (lf 96768768688270) (lf 1666395641519816786) (lf 96768768688270) (lf 96768768688270)) (node (lf 4094124085) (lf 3359055) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 10268844169) (lf 1450145) (lf 3285391) (lf 10268844169)) (node (lf 50029859659787) (lf 114912858316945) (lf 126458467762266) (lf 50029859659787)) (node (lf 12282306727) (lf 778331) (lf 12282306727) (lf 12282306727)) (node (lf 133603213631667) (lf 208914994790460) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 43432789794827) (lf 1892551) (lf 3441023) (lf 43432789794827)) (node (lf 103914386137229) (lf 7852433429) (lf 103914386137229) (lf 103914386137229)) (node (lf 32438747488267) (lf 16242229475) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437260579666835947542) (lf 3490077) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 116560313385109) (lf 129206509478091) (lf 126454038577176) (lf 116560313385109)) (node (lf 87971601793166) (lf 14497136790) (lf 87971601793166) (lf 87971601793166)) (node (lf 15906218155) (lf 1630362445917470762) (lf 15906218155) (lf 15906218155)) (node (lf 12416622745) (lf 3359035) (lf 12416622745) (lf 12416622745))) (node (node (lf 1253401) (lf 15906611405) (lf 100067235512366) (lf 1253401)) (node (lf 88521223381137) (lf 120960977551514) (lf 88521223381137) (lf 88521223381137)) (node (lf 1369121227708629008) (lf 133605898215603) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12685107373) (lf 3359067) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1812062219) (lf 1745097) (lf 3252619) (lf 1812062219)) (node (lf 120409073885339) (lf 114912656949392) (lf 1917034) (lf 120409073885339)) (node (lf 15503646887) (lf 6376087583) (lf 15503646887) (lf 15503646887)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805))) (node (node (lf 13892722831) (lf 7047159881) (lf 83572547584016) (lf 13892722831)) (node (lf 8117288054694580748428) (lf 14295916693) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 10994736874783114616842) (lf 1612345848116297766) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 101167352135846) (lf 3178789) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 30238650343447) (lf 128656686547147) (lf 102265050841116) (lf 30238650343447)) (node (lf 18144022470681) (lf 729161) (lf 18144022470681) (lf 18144022470681)) (node (lf 1433647) (lf 129758144512170) (lf 1433647) (lf 1433647)) (node (lf 11584834534455804051482) (lf 3350935) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 119309428007049) (lf 44535523139599) (lf 119858981978166) (lf 119309428007049)) (node (lf 160532187676712) (lf 6241869901) (lf 160532187676712) (lf 160532187676712)) (node (lf 11879702673) (lf 133605831098546) (lf 11879702673) (lf 11879702673)) (node (lf 12684992669) (lf 3375457) (lf 12684992669) (lf 12684992669))))))
set_option maxRecDepth 65536 in
private def p2539868 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88a251c2af05a5 0x10cc1dc4247848e 0x129617084568773 0xa22253c2e108b5) (w 0xccc1a144a9852e 0x12b617282228957 0x100621184250801 0xe6a211c3b907fd)) (q (w 0xeec1d8843b8876 0x10c41cd44af819e 0x12ce21084b1876a 0x10c61ff84330861) (w 0x12de19484b58736 0xf021ebc43307ad 0x86c07f83e507fa 0xf9625983908783))) (q (q (w 0xd04206c3af0819 0x12e612d82f28967 0xbca25dc12706a5 0x2414544bd855e) (w 0x13061358246897f 0xa6411144c38516 0xecc1de4297852e 0x126418184648533)) (q (w 0x131603582d6877b 0x58a261c4c30519 0x4741a344c78272 0x132e03980da8993) (w 0x41a0d6c1ad0715 0x19c06a44cd83ae 0x134603380d8899f 0x133a201c4050805)))) (q (q (q (w 0x10141f844d381e6 0xeb61d683d287e3 0xfda1e9c423064d 0x10ce1ff83f78866) (w 0x133a26ac42f07b1 0x8c414340ed81da 0x10de21b839a899f 0x12b2266c1d90999)) (q (w 0xebc1e644ad85c6 0x135e0c381de875f 0xe6c1e684190871 0xf3a0b2c165079b) (w 0x10bc21643cf8766 0xec61d883ba885b 0x86a1ddc179020d 0xeac1e144d987c6))) (q (q (w 0x12d419343ab81fe 0xed41f782828787 0xfbe0a38360876b 0xfe21dac3b507fd) (w 0x8ac14543f9885e 0xb2405d80588457 0xcb423940bb835e 0x69e0d3805889b7)) (q (w 0x13760fa819103c9 0xa7e10f8221053d 0xe4a20ec4250839 0xa3c14543938842) (w 0x1386213839c89bf 0x138e07f8001077e 0x106a09ac1350276 0x4e40b3413b885e))))) (q (q (q (q (w 0xe7c1ce80008837 0xe7e008828a873b 0x3621d9c3b307b9 0xc2c1ca43dd8086) (w 0x139612d828c872b 0x1052273c13102e5 0x5640b744158832 0x48c0b7415982aa)) (q (w 0x104e21784128833 0xfca274c3b303b9 0x109e1f183f3884e 0xa32205c4250815) (w 0x4c16c44258462 0x88a276c00f09d7 0x9b417a44ef8582 0x13ce11982d889e3))) (q (q (w 0xa3227ac2bb0445 0x13841f144f7808e 0x7121f1c21b0002 0x7dc0f444e1832e) (w 0xc4c110831489f3 0xc4e15782d48443 0xde218ac4ad0989 0x13c417c42c7858e)) (q (w 0x13c61c183e4898b 0x10d227dc4b50649 0xe6c17584fd87f2 0x140618b830109ff) (w 0x93e127825307c5 0xa5406684230651 0x8c416c44238062 0x141618082ee8a07)))) (q (q (q (w 0xdea20cc41902e5 0x27406b4507832e 0x142e14983288a13 0xe6a286c2e10649) (w 0xc2c27d4435886a 0x45c0ea81c28a1f 0x144618084fa83ab 0x2021f3c3e70435)) (q (w 0x82c23b4513802e 0x10e621c839a88ef 0xe6c0f083b30879 0xf561f083d483c3) (w 0xf861cd81b7087a 0x1456169801105a9 0xa1e144800d050d 0x8cc28bc0090519))) (q (q (w 0xb0c28a451989e6 0x147616085148a37 0xde41bf81a90715 0x6fc00781c08a3f) (w 0xb5c00981c28a43 0x14961ff83228a47 0xd2211ac2350691 0x10d21a1c3430976)) (q (w 0xbba1ecc3d9085e 0x964179442f8132 0xbce18f839a84b3 0xca210dc4270435) (w 0x10141fd43b5876a 0x97612e835c87f7 0x119a1ecc3d903bd 0x96c28c442788ee)))))) (q (q (q (q (q (w 0xbcc218832688cf 0x13f417642f38602 0x7e40f344318736 0x12ee11882d288ef) (w 0x75227ec0310199 0xc5c282406980d2 0x108e190842283ab 0xbca282c3170a21)) (q (w 0xe9c00042f38636 0xea61d48000874f 0x21d0c3a10001 0xe9400043a38746) (w 0x3fe1df80fe8003 0xeda1cdc43d0735 0x10a41d043a5880a 0xe8e20f83a28743))) (q (q (w 0xe9a000c4170001 0xf7c1e343a787fa 0xea61ef83a8876f 0xf021dfc0e50845) (w 0x52a1e3c34b069a 0xf7e0f581e702aa 0xdfa163c2bb058d 0xdf215ec37b057a)) (q (w 0x8dc16c43fd8542 0x10ec1d880ca880b 0x93e152824e882f 0xd8c0abc15706d5) (w 0x16c16b42a586ba 0x108e01d80d8883f 0xb52152c25b0549 0x3416c44298542)))) (q (q (q (w 0x8a61f48228887b 0x13fa10dc21b0551 0xac416942a984a2 0xfa615082ec85a7) (w 0xde227fc33306b9 0x35a161c2c3055a 0x9c402540d78076 0x146603a84048a23)) (q (w 0x212293c2af0a29 0x9141a241a7834e 0x6b429043458692 0x13fc136825c8a53) (w 0x8dc16b425d8666 0x7a40d2819a89ff 0x16c214452b83d6 0xc3c18682228a5b))) (q (q (w 0xd8c13b8156861f 0x1c416b415786ba 0x70c0d1819c8a5f 0xae426041a3838a) (w 0xd8c1b481488983 0x9cc123453186ba 0xa8c12742478582 0x65c0a281e4849f)) (q (w 0x14ce02f80ca8547 0x12229ac2730445 0x65c2904049804e 0x8cc25f82d68a6f) (w 0x14ee18782f68a73 0xe6229ec25b050d 0x1004192453f8706 0xd34086833e8803))))) (q (q (q (q (w 0xd361578466821b 0x13d212bc2570951 0x14c4152446784da 0x13d615c82b08953) (w 0xed2298c3330685 0xb5416c82db044a 0x51c0f543b58632 0x150e00781708a83)) (q (w 0x8cc16b82b90985 0x1c406c454589e6 0x15122a4c0ef0a8f 0x2541d4454b80e2) (w 0x25c1d3454d8122 0x6940f5454f8126 0x27c0f4455183d2 0x155601e81708aa7))) (q (q (w 0x792130c26b04c1 0x7f40834557832a 0x4540b641fd83fe 0x7dc0fa8106822b) (w 0x5bc005816c8ab3 0x156e18d847482df 0xa2a22ec0e908b9 0xb5a2aec233007e)) (q (w 0x85c0b8455f801e 0x158e27a82d68ac3 0x14d22b2c0710ab5 0x14d617c82f70576) (w 0x98414542418482 0xa2c26082d684c3 0x8cc27984f70983 0xe5e1b3839689ef)))) (q (q (q (w 0xabc1bc81a906fd 0x6a40cc837e8353 0x46c0e141a9855e 0x11c03884f68237) (w 0x13de1958358808f 0x124a2b3c07101a9 0x15ae02185698632 0x15b62ad80d90ab6)) (q (w 0xa221a0c2250681 0x88a120c28d0482 0x1c42b64289845a 0x34c2a2456d8ab6) (w 0x36a069c56d0ab6 0x34e2ad80d30aca 0x6d22b2c13b06e5 0x1304281456d831a))) (q (q (w 0x130a212c231084a 0xb5a165c2b90596 0x15a2122c249048a 0x55c17b40d381a6) (w 0x130600581a285ef 0x15a6005800d0691 0x34a122c24506a1 0x772069c55b0ad6)) (q (w 0x626101818903de 0xd8a1a8c32d06e1 0x110a137c35f04de 0x111a019c0330072) (w 0xce019846d005e 0xd8e106820908d1 0x132223c039095d 0xabc1bc455b8052))))))) (q (q (q (q (q (q (w 0x11b4045846086f3 0xc2c192456b890e 0x13a6274839a8adf 0x109a1ddc17b0775) (w 0xaf40d6436386c6 0x10041c8442786f6 0x3c607884228723 0x5660a1815903d1)) (q (w 0x113a200c2950925 0xb8422a457185c2 0x11e4102848a8ae7 0x1cc10a80d90082) (w 0x15d62458203090a 0x15de27680130ac5 0x97e17c84c504bd 0xbe6038804101b5))) (q (q (w 0x151a0e2c1190389 0x10f22bcc2150082 0x2842b1c00d0ac6 0x12561c184948af7) (w 0x12142bec20908f1 0xb5c15c82b109c2 0x2c006857905b2 0x1c406a80a101b2)) (q (w 0x11d22bac575042a 0x15fe24285798416 0x5ba1fec38107f9 0x44c2aa4581828e) (w 0x44c01e816a8aab 0x242a1416b82fa 0xa6c10e829c8a87 0xa7612882ee8537)))) (q (q (q (w 0x12aa2c1c30108dd 0xe2a124c2490486 0x10e215ec37b057a 0x12121bdc32d0966) (w 0x4640e142038406 0x36400581c28717 0x19607980650957 0x48c259c06d0385)) (q (w 0x148e03685228247 0x49e094812702e1 0xef206fc0df0a65 0x30a299c2fb05ea) (w 0x60c083427184e2 0x14c17345858302 0xc7c2174587858a 0x3c603180f0863f))) (q (q (w 0x13f20e2c0750389 0x2421e442f8642 0xaa618e82a8887b 0x1182120c25b0481) (w 0x41a27ec441052a 0x70a2c4c1d1039e 0x10423a458b8012 0x80c08c8171040e)) (q (w 0x163603780d8840f 0x81e102820708f1 0xe2a102c20508f1 0x5ec0bc8107039e) (w 0x1d41018207040a 0x9bc1b542038406 0x52c26e420586be 0x1b40e0414b820a))))) (q (q (q (q (w 0x9be0cb8426840f 0x12821b5c191020d 0x1140b8438b8706 0x51c10b816e884f) (w 0x163e009828a89bb 0x7ac0f481fb06d5 0x7ee03a81c283d7 0x3c08b836b0381)) (q (w 0xb6412184ee822f 0x2c2c5424385aa 0x8140ad835e89df 0xbb41fe839882b7) (w 0x12c41fd842b07fb 0x5ec08a458b8876 0x16460c681b6822b 0x1246248810f08f9))) (q (q (w 0x164e11182bb0a29 0x165607480e7087d 0xbd22b6c2030ad9 0x90e15784c50486) (w 0xf620b9c4ed02e5 0x2406a43d98406 0x45e08b81c28b2f 0x30405e80290621)) (q (w 0x166e10684748b33 0x6ee0f281bb02d9 0xf9a2cec11302e1 0x14da2cfc309060e) (w 0xb7c28545a184de 0x12ce08f84b28a17 0x7260e581c90755 0xd5a028c0510435)))) (q (q (q (w 0x4640b8421b882a 0x2541ce435789de 0x10b41fc83fc8757 0x13c11e83e287fb) (w 0xe64134801d056e 0x3340658325064e 0x100c21580ad0156 0xf6c1eb83a50762)) (q (w 0x7cc045830b03be 0xfa200ec31b0406 0x72c271404f87f2 0x42c0da40ab80c2) (w 0x3240dc40ad8396 0x2441d541df82ce 0x7c408580ff047b 0x7840ee818903be))) (q (q (w 0xe6c1d983d5079e 0x1841ce41898406 0x9a616f832283bb 0xade101813909d1) (w 0x135c180809907f9 0xc7a16fc2030132 0x80c258425184a2 0x42402d81c28637)) (q (w 0xd821ccc167019e 0x11320a2c14506d2 0xc425743a58802 0xece14a848e8757) (w 0xf5e19283290602 0x12620b2c10f02c9 0xc0422443db8602 0x1194046849887c7)))))) (q (q (q (q (q (w 0xff60c383d887d3 0x12a1ecc18d07b1 0xa4c134440184f2 0xbbc12782ec84d3) (w 0x10b60ca81e6849f 0x135e07080e50881 0x13a62458139093d 0x69e03681a7040d)) (q (w 0x168e08181050309 0x117626b845d0885 0x10fa26bc2e108a5 0xc9c26b829505c2) (w 0x3ac22044d7864a 0x11822cac595089e 0xc2c23245a58616 0x16a618084d68b4f))) (q (q (w 0xc922d5c181020d 0x3ac22845ad894e 0x38c21f445181ca 0x1152221c4510886) (w 0x16be1f180eb0602 0x16c622d80e708c9 0x2f406182c900ad 0x3ec0c0821880af)) (q (w 0x16ce0fb82a28593 0x1d4275c4eb0385 0x14622dbc2af0b6b 0xb0c28f4519855e) (w 0xde428d851e8587 0x6b21bcc519066a 0xed424945198a36 0x3140138033074a)))) (q (q (q (w 0x8bc173830f058a 0xc4c12182d90146 0x14641be8107037a 0x73c10a820f055e) (w 0x1de07180770b6e 0x1dc15781d10b69 0xabc1a6837880ef 0x15cc1eb407780ee)) (q (w 0x28e26b85a907c6 0x122a0dec1ff0591 0x2a42cc41ff8132 0xb841ed8324858b) (w 0x1dc071859b096a 0xb26005854480ef 0x14da1a6c03f0a89 0x13821bcc5b30b12))) (q (q (w 0xcd41dac075023e 0x65c1bc814b057a 0x128203bc15f00ee 0x111c249414b89e2) (w 0x96c25443798b36 0xe7414984d887af 0x99e1338493060e 0xf3c0b380250199)) (q (w 0xd421d839b0762 0x12340e384f0860f 0x33408480950386 0xec41338035060e) (w 0x10ec25b84fb00ba 0x1236071859b06f2 0xa3c0d184c10b1d 0x1dc071848d096e))))) (q (q (q (q (w 0x68a246c0750b36 0x123416d82d70026 0x8120d1c07700ea 0x71c0a5448d8292) (w 0x17422385a48297 0xc1c1d28267037a 0x42408384b709f6 0x38c29081c30322)) (q (w 0x68c2cd80750296 0xb240e1405d80ee 0x166c02e814b00ea 0x3ec10c405d80ee) (w 0x16c08b407783f2 0x1740e8810106f2 0x14ca07dc0e30346 0x1134168818300ee))) (q (q (w 0x224016802f0516 0x13ec20b84af051e 0x45c0e8805b096e 0x17408081d101f6) (w 0x1760d180e30b36 0x17203bc23105ad 0x12c41c9405d85c2 0x45e11884c281f7)) (q (w 0x9ba02ec05d08e9 0x116a0a5c2a3066a 0x7423241a380ba 0x70400ec1870916) (w 0x12cc0d1426780da 0x806100821884df 0xe62151c45d04cd 0x148a164c0e5005e)))) (q (q (q (w 0x1b4275430785b6 0x54c0ad837986ee 0x14840fe8219030a 0x68c03480f902be) (w 0x56a1c9c1a30546 0x7f410c818502a6 0xe64080848c8733 0xcdc0d182a301f2)) (q (w 0xa8e0af826f0726 0x14840c9c193020d 0x6f60de80690727 0x40c08081830401) (w 0x5741bc835e8207 0xe4c0c0821902aa 0x3f40de81030a42 0x14820aac2a30346))) (q (q (w 0x5240ad415d833a 0x57408281a50432 0x3f40aa83370a42 0xa8c137815f0346) (w 0x113427482c8820b 0x10ec1cd83b1079e 0x68c082859b037a 0x117413381a28293)) (q (w 0x7429041558292 0xadc22f401d8292 0x7b400e80e108c6 0x61c1c981810432) (w 0x55407e81030a42 0x760d181050292 0x128424f838b06a1 0x61c0a4c49d0207)))))))) (q (q (q (q (q (q (q (w 0x166c21a813b0a42 0x7600e826f020a 0x127421a813b0205 0x7600e84748207) (w 0x17400e81d308b5 0x334017844c803b 0x169c27d405d8112 0x7e407c8218820b)) (q (w 0x55618381048277 0x6140a9805d03d5 0x5540af81d30276 0x68c21d83b103a6) (w 0x4ea02ec59b003a 0x17400e81d30246 0xafc04241238346 0x70c16a8125034e))) (q (q (w 0x48c082806d05b6 0x166c0d181d300ba 0x1b60c0836a80bb 0x41c03681f70431) (w 0x74c036c5210322 0x68c02e806901fa 0x394226405d803a 0x374036408580ba)) (q (w 0x1740428069003a 0x7623a81a303a6 0x3bc02ec0730955 0x80c2454069803a) (w 0x1654253810480db 0x1632034c06d00d2 0x74042c0f50076 0x19600e806500d2)))) (q (q (q (w 0x12dc25885af0a49 0xe942ba82d705b6 0x35406c809d001a 0x74077806f07ba) (w 0x192034c06503a6 0xabc21e4065842a 0x35406c80a700df 0x74034806500e6)) (q (w 0x362034c01d010a 0x7403280730982 0x80c263406580d2 0x21610580de80d3) (w 0x59206fc3190a15 0x80c0f041058412 0x49619084468247 0xb7a0a9c20d03bd))) (q (q (w 0x3cc2684155862e 0x596101859082bb 0x9a2056c2090159 0xc7414e41818632) (w 0x4961068124830b 0xa020c8c31d049d 0x15ec06c419d852a 0x13bc26541a381aa)) (q (w 0x1cc0508576834b 0x85403981c3034a 0x1940d18065003a 0x52a0d1c01d00e6) (w 0x7042c481f7023e 0x1cc0d1819709c2 0x11da00ec01d00ca 0x7e42a94065813e))))) (q (q (q (q (w 0x47e112841e80e7 0xcfc11d83eb044d 0xcb41bd83ab0a9a 0x127c24e844d0916) (w 0x105c21b840b0942 0x7600e84788297 0x68e10b821506ad 0x6960df816903c9)) (q (w 0x6ec0d3c143020d 0x73c10981d1041e 0x5ec1b581a48377 0xd5a0d2c21902f2) (w 0x740d181a50422 0x10fa0d1c01d0376 0x40a0d2c0e308a2 0x5a40fd410380da))) (q (q (w 0xcdc0c3810302b6 0x814036814a8207 0x11d40d2810902d2 0x70410381bf00b6) (w 0x68c19b805d0206 0x740bf8179042e 0x5ec0bc819280bb 0x17600e805d038a)) (q (w 0x17602e83570039 0x17400e80750235 0xb5c16d84b680bb 0x104221800d0a86) (w 0x122c1018045074a 0x84c08c8171007a 0x1740e981a3003a 0x17604d8566807b)))) (q (q (q (w 0x1122036c0f70179 0x61423640758766 0x2f6237858308e6 0xf1a081c2c70621) (w 0xe1c19181d504c6 0x3ec1ff83f90712 0xc04258843507ca 0x147c233815681f7)) (q (w 0x1c42114119858e 0x18e03183dc8237 0x14ba0a5c2890945 0x10c06d41578466) (w 0x1c41ee416980e2 0x64e13a835c830b 0x68e006800905ad 0x11bc23682a908e5))) (q (q (w 0x34c04c82ec834b 0x126412884748377 0x80c1fe858a837b 0x87c18841bf81a6) (w 0xf340b341c1843a 0x40a0e1c0d3021e 0x40e12e833304ee 0x34c14a83d3085d)) (q (w 0x7cc04781be838b 0x6f60de849e811f 0xbb404480ef0acd 0x10d41fc85150542) (w 0x6ec23a80d30406 0x88417d85150542 0x34c101843507f2 0x114c07185ac8377)))))) (q (q (q (q (q (w 0x12620dfc0d308da 0x13c21e41bb8376 0xc8a027c0d3086a 0xec2018449052a) (w 0x224027848f0876 0x13e0ae806701aa 0x6f206ac0d301f2 0x34c101843507f2)) (q (w 0xb0417380d50926 0x6ec16d82210382 0x13a06ac2fb0406 0x2ac068404f81a6) (w 0x7c4129827f01f6 0x2640aa831f03de 0x124c23a849d090a 0xec421a83f909aa))) (q (q (w 0x80c21d84030646 0x3e4027849901a6 0xb6c10182e7007a 0x70406a810301a6) (w 0x6ec16082fb0442 0x2ae1178314809f 0xaa4201850d08b1 0x13da06ac0d30876)) (q (w 0x65c29440fb8272 0xe40e141038a0e 0x65e0ca81a682ab 0x79a0d3c0d30785) (w 0x1420cbc1e9032e 0xfe40d280bd05ba 0xa4414984fb086a 0x3b2028c0d3034e)))) (q (q (q (w 0x3bc02e40bd8136 0xdb4092805080bb 0x3b611b84c880a3 0x6ee11b811d0691) (w 0xddc21e41bd8656 0x4ac10c80af03ce 0xd1c1a9817b024e 0x7e411b811d0376)) (q (w 0x12c22141278916 0x16c035800500a2 0x164c27f81a304e6 0x10c2002c2fb0382) (w 0xb9c03582d90542 0x2bc05a80050582 0x124c11b81c10112 0xb9a002c0d305f6))) (q (q (w 0x145416c82c100d6 0x79c1bb834280a3 0xd8c23c81f9000a 0x144027848b076a) (w 0x122c02e81c1046e 0x13c11081c1024e 0x26c17c40058932 0x49e0ec813a816b)) (q (w 0x15c0df80dd01a9 0x65c0ca83bb024e 0xffc176808903ce 0x15fc21a84b107f2) (w 0x34c0fc83350b42 0x12440a9847c80af 0x126c0e1848281ab 0x61c06a82a90072))))) (q (q (q (q (w 0x2240f481e70262 0xfe41d683af05da 0x11e421a84370872 0x15c081857f034a) (w 0xc4413c81f900ba 0x88402782fb0916 0xcd4163851f0542 0x1624c80d3000a)) (q (w 0x1472027c04f0915 0x9b41f740578576 0x15c18840d584ee 0x356027800501aa) (w 0x6b400382cf0101 0x14541be805105ce 0x2bc05982ed0542 0x7e417d81e70112))) (q (q (w 0x58a057c0d300ae 0x49c02581750066 0x144173800701f2 0xddc0838515087a) (w 0x4640a283610262 0x9dc139805700ba 0x2bc0ca826d04f2 0x10d421c83f9075e)) (q (w 0x34c02e836308f2 0x140e080570622 0x7406a8221009e 0x11d2002c0d301aa) (w 0x7624e848502aa 0xf02002c0050931 0x34c218403385ba 0x13e06983908097)))) (q (q (q (w 0x33a028c0d30195 0x34c194405781a6 0x2ce0698324815f 0x342065c0d30199) (w 0x34c17740cd81a6 0x34606982ec819f 0xc9a06ac0d305d5 0x34c191410381a6)) (q (w 0x49e06982808233 0xa12095c0d30505 0x34c257414581a6 0x55606984fa82a7) (w 0xf820b1c0d309e1 0x34c258419781a6 0x6b6069839a834b 0x10d20dfc0d3086d))) (q (q (w 0x34c21d41c181a6 0x7460698438839f 0x105a091c0d30245 0x34c18d41d381a6) (w 0x78606984b683bf 0xada042c0d30109 0x34c0c441eb81a6 0x41606981048313)) (q (w 0x16b20f7c0d309ad 0x34c1ec41f381a6 0x676069819c83ef 0x28a0fdc0d30add) (w 0x34c28740a381a6 0xf6069803c8403 0x158a069c03100ad 0x47c09542058012))))))) (q (q (q (q (q (q (w 0xa4417f8102823f 0x82e01d8548840f 0x334106c2990359 0x2fc03d804c819b) (w 0x83e130828c817f 0x23a108c02f0195 0x15940e0408f860a 0x85618080b28427)) (q (w 0x5ba0f4c1f903d1 0x7420bcc14302f2 0xc040d3421f882a 0x89e157819a8443) (w 0xd62117c30b034d 0x7fc24c421f843e 0x48e0c6812283ff 0x2aa11dc26b0a21))) (q (q (w 0x10740a440ab843a 0x15e4066421d837e 0x11c23a40cd818e 0xf4242857d0926) (w 0x93e01e857e808f 0x862023c047018e 0x94607e818303b2 0x70a0e2c0e50389)) (q (w 0x166c00e41c38412 0x94e1578404803b 0x157a12ec2970ab9 0x8d42b48231022e) (w 0x7c60f88396822f 0x9860f98403039d 0x98e23a80390925 0x123a060c0a90181)))) (q (q (q (w 0xa406142678602 0x2bc149859e84d3 0x6ac041426d8166 0xc0c03a4083810e) (w 0x1d60aa81e109fa 0x6ae15682e305a9 0x8b4124855f0689 0xf2c0a0422d8666)) (q (w 0x9260fa842c8283 0x782137c1f50aad 0x142213ac29501d6 0x11d213bc09d0b2e) (w 0xe7a017c44d005e 0xb0c28a42798012 0x92c09683528503 0x35621980d4825b))) (q (q (w 0x11e401e82090909 0x92e126827a8413 0x36406d80ef014d 0x56c2c040a780e2) (w 0x3d406b415b828e 0x9ee07a811a81af 0x47a05fc0f7017d 0x1362069c0d30062)) (q (w 0x62207bc2fd05fe 0x46c2ca411f8272 0xa0e1bf84a08273 0x32a142c2bd0941) (w 0x1282106c039041a 0x6542504289855e 0xa761be84a0832b 0xce2151c3330941))))) (q (q (q (q (w 0xddc25042a986da 0x66e1b6819a855f 0x1282158c36d0561 0xdb419b42ad855a) (w 0xaf61b682d2856f 0x128215fc5310941 0xdb429541a98352 0xb0e29384a08583)) (q (w 0x1282163c36d0715 0x90c25042c98626 0x5261b681488487 0x1282102c36d0409) (w 0x12f42504005800a 0x52e0a584a0859f 0x1252047c08f0941 0xdb427a42d386da))) (q (q (w 0x8761b6821c85bf 0x1282116c22d0941 0x9bc25042498492 0x94e12984a084df) (w 0x12820d5c1ab0941 0x1bc25042818502 0xfdc068849880df 0x13b2068c1f307fe)) (q (w 0x4c050852f05be 0xa841de80d083e7 0x5bc0f181f30506 0x2d40ae80dd0112) (w 0x28406c811d066a 0x85c020807105f2 0x1584020807101b2 0x1374020807101b2)))) (q (q (q (w 0x2d6020807101b2 0x3460e8832d0435 0x137a054c0a90185 0x39c10040c3805a) (w 0x39e05a824e81b3 0x6d20b7c2a302b5 0x6404041b58222 0x93406a81028033)) (q (w 0x4413c828d051e 0xab412e40118012 0x1264180801081ab 0x1ac06a82a10886) (w 0x11bc2c1801081ab 0xaf414f85388023 0x35616682d101aa 0x9f4023857303c1))) (q (q (w 0xa3c13e804705e6 0x1ac00880d50aba 0x93428040118542 0x11bc071845481ab) (w 0xa3413e804701aa 0xb44008806b0012 0x2427240118542 0x145a008c2d10022)) (q (w 0x39402b40d585a2 0x16c23c844d005e 0xd62017c1cf0762 0x704209849f09ce) (w 0x78e170845880af 0x2bc0f1832d0949 0xffc035844300ae 0x11c1548235034a)))))) (q (q (q (q (q (w 0xbc145828f04fa 0xb4413e80470012 0x4406a800f049a 0xa5c25f402f8512) (w 0xbe15582d1005e 0x63409882c108d5 0x1074209837506b2 0x11c40df81c109b6)) (q (w 0x8d4017846908e6 0x35412682f1001e 0x9f402382890552 0x3e008803d0542) (w 0x3c1688009041d 0x12004c0710022 0x2403b400f8562 0x16c12140098976))) (q (q (w 0xbe02285448023 0x11e151816f0351 0x15e01b80970195 0xa9412d81930a79) (w 0xee01d80da80ef 0x25e11b822d057d 0xe32057c05b0849 0x3561a5833d0472)) (q (w 0x80c24580e70411 0x15c0ee80f681b7 0x7840aa83b10526 0x8a2073c0db039e) (w 0x49c0a283a10526 0x51606d81cf07e2 0x14120b7c0db039d 0x1614026419381b6)))) (q (q (q (w 0x1203dc58700f6 0x1b406280890322 0x11940fc802900f6 0xa3c078847501c2) (w 0x126418081810232 0x12b4172827d05b6 0x2f4232402981ba 0x1b607280e908ea)) (q (w 0x100c0c98029089a 0xb6c24c81cf07f6 0x141424c402981b6 0x36c226806d05b6) (w 0xc3c138853a80f7 0x7e407c807b013e 0x124a03dc4ad05ca 0x1ac0d180e98a8a))) (q (q (w 0x2f423a8089038a 0x89c24c40f181b6 0x1c1d2808305e6 0x68c28a82d70a8a) (w 0x11d423b80db00d6 0x1ec01e80f9017a 0x3c2036c44d00da 0x1134036809f07b6)) (q (w 0x38423a406d80f6 0x13a041c46500f7 0xbec16d81cd01c6 0x3c60718474809f) (w 0x6920c0c32d093d 0x36c0aa419181b6 0xef42d880b282ab 0xffc10a41a5894e))))) (q (q (q (q (w 0x71606d80510772 0x1420b3c0db02cd 0x36c065405181b6 0x6de06d81b68197) (w 0x54a0dcc0db0371 0x36c0b1415381b6 0x73e06d83be82c7 0x6b20cbc0db032d)) (q (w 0x36c0df41ad81b6 0x70606d81c0837f 0x74a0e8c0db03a1 0x36c0f041d381b6) (w 0x69e06d81a683c3 0x87a025c0db0095 0x36c11741e381b6 0x80606d821283e7))) (q (q (w 0x1d2101c0db0439 0x36c130407581b6 0x84606d82108413 0x832109c0db04e9) (w 0x36c069420d81b6 0x36606d80d881a7 0x34210ac0db0441 0x36c20d40d181b6)) (q (w 0x6d606d81b4842f 0x12a02bc0db00ad 0x36e24c83e9077a 0x8ec16782730801) (w 0x12b40e7844d01fa 0x124c16182db00de 0xa2416c800709e6 0xb0c16d81fa800f)))) (q (q (q (w 0x116c04283b907fe 0x1e01e8485000e 0x1441dc83ff03f5 0x20c16d800700b6) (w 0x22423280a50586 0x129c0e24007818e 0x1ac028c45b01c6 0x10a4025408380b6)) (q (w 0xc041a684930052 0x142042c49900da 0x20c042845b00be 0x1214003809f0932) (w 0x692003c089007a 0x2840b7840300ba 0x124a041c00708ea 0x57403181a30052))) (q (q (w 0x11d4050808301e6 0x1b406d4007800e 0x13cc15084c3007e 0x11d401484930466) (w 0x1ac0d5800709a6 0x3e4134806c8053 0xa8400280db03f2 0xa416b82d50466)) (q (w 0x1ac23a81ab0446 0xa600380ab09a6 0xfa423b8187032d 0x12640e6805f00a2) (w 0xfe01e848508b6 0x5a42d8803b00e9 0xfc23a805d00e2 0xa60148007094e))))))))) (q (q (q (q (q (q (q (w 0xa741ea8187036d 0x13c0598381080e 0x116c23a80f1039a 0x16c035807105f6) (w 0xb0c12182f505b6 0x121400380290512 0xf41604007807a 0xee07284748053)) (q (w 0x113201fc28905e9 0x9940d3403b8076 0x5bc1f88291024e 0x136416e8154809f) (w 0x39c16e84d880a3 0x5bc1d8805703ba 0x46408d83a480c7 0x1c608d83e280db))) (q (q (w 0x37403882e100d9 0x6441ff80f101d6 0x37413b813880db 0x612036c0f100da) (w 0x116c03680f101ba 0x4cc09b84e280db 0xffc1ed811880eb 0xa3c13585350322)) (q (w 0x2fc16d82e5095a 0x2c404380bb016e 0x6c0ec806b0102 0x374036818304a2) (w 0x41c01380a88037 0x31403e81a28107 0x6c0fe4027804e 0x75c00d8106810b)))) (q (q (q (w 0x1b406e80850432 0x1241878026810f 0x21c04fc0170156 0x374042821900da) (w 0xb5415d82c4810b 0x91c2ad40878182 0x30404384ad00fe 0x3c14b804c80ff)) (q (w 0x1e416a80830172 0x75c03f805500fa 0x374036806b0432 0x6c0fe80850036) (w 0x5c1028048801f 0x1240028026809b 0x1340358017069a 0x41c04f81f90276))) (q (q (w 0x3c09d81f903ae 0x3e00d80dd00da 0x75c029806b0a25 0x3c00d80dd0b56) (w 0x11d4070846500da 0x133400c8106801f 0x3c01d401780d6 0x160378004801f)) (q (w 0xffc24b83010231 0x4a40c88105068e 0x164058821902ea 0xb400b84cd020e) (w 0x11e4037800d0016 0x46c1ee83a50082 0x19c0d581a305b6 0x67200bc4d109a6))))) (q (q (q (q (w 0x1c4133802b0496 0xffc1f88119077a 0xe9414d819102de 0x66142833506d2) (w 0x2f41de804b0931 0xd4c1a380190332 0xb6c15080170202 0x68c18a843d000a)) (q (w 0x2c006806f0156 0x1344016803d07ba 0x19c08d84d30112 0x3c06e803d090a) (w 0x6bc10c400580da 0xc005c5a30102 0x140eb811b0082 0x3c03380dd09a2))) (q (q (w 0x75c005400580da 0x2040e381628017 0xb8c04e800b00b2 0xc0d1820505b6) (w 0x1344033811b0082 0x1b400780dd09a6 0xb2c16c4005800a 0x14b4025400b85ae)) (q (w 0x24c0e9400d83a6 0x5e0bc8478801f 0x11e200cc14308f1 0x6ec23c401b82b2) (w 0xdc04a80cc804f 0x72c08883c50742 0xf540c681650372 0xea4204402b835a)))) (q (q (q (w 0x33a020c3310077 0x18a024c1a704fe 0x100c103847b01be 0xc04024404b82de) (w 0x1260b783b10196 0x40a026c2db01a5 0xf2a029c2910612 0x13202ac13f074e)) (q (w 0x5bc0f0829907e2 0x9b2026c295035a 0x14c06f83e705ba 0x15b409081b480b3) (w 0x1641db81c9071e 0x6341c181f1023e 0xbec044803e80c7 0x16c033c15503a6))) (q (q (w 0x2414482db0a06 0x1b62a681d280d7 0x1b603680610751 0x122038c0370195) (w 0x1260b783fb0132 0x6ac14b822b0445 0x112c02f825708ae 0x3203cc05b0902)) (q (w 0x36180819305b6 0x164036854d00e1 0x5bc1d8819107fe 0x1f601e848480e3) (w 0x32015c0910055 0x1c4247407f8132 0x3dc028407f80fe 0x15c025800f073a)))))) (q (q (q (q (q (w 0x122424380df040e 0x5bc1ff83b100fe 0x11fa007c03d0322 0xf423d847d0092) (w 0x18c09f400f801e 0x53c01083a30792 0x18409181f70196 0x77c215842107fe)) (q (w 0x6fc1d6816f0762 0xa4c1c284d88093 0x8941b9812b047a 0xfc416a82d70542) (w 0x12e0df841d02de 0x554149854d0b3d 0x13c02582db03c2 0x16c19d80490192))) (q (q (w 0x5440bb4049831a 0x7ac10b80690216 0xfb41e8814504aa 0x13c2a6823d012a) (w 0xf3c0248039041a 0xcec0c681ad009a 0x3c245806105d2 0x74c092802a8093)) (q (w 0xea402c402b8676 0x5c408481b9031e 0xc423c844502fe 0xffc1d6802d006e) (w 0x6440df8153024a 0xdc2015c0490056 0x121c0c682d3037a 0xea018c1bf083a)))) (q (q (q (w 0x6241b8832f026e 0x10740c682d3023e 0xc423c8037837e 0xac243833b00c2) (w 0xf1401b81108063 0x7c04881cb0742 0x54c0e981970372 0x6340df83ad0062)) (q (w 0x7e19d802b090e 0x3c00f805b04a5 0xa24023825e8057 0x3c0e98089007a) (w 0xc409284788063 0x52a018c02b003e 0xfc26282db061a 0x2242b5828900ce))) (q (q (w 0xac01880c703a6 0x3e03e800f003e 0x45c195838306dd 0xae415081bf083a) (w 0x7e02d80090a06 0xa3c0f0402b801e 0x2411882db0516 0x3c018c153005a)) (q (w 0x30c0f0402b8056 0x1aa01bc23102a6 0x11e201dc00f0056 0x934017856901f6) (w 0xa3c212849f099e 0x784209805b012e 0xb6c01581c1006e 0x64a015c00f0012))))) (q (q (q (q (w 0x1224007800905b6 0x26002802b0076 0x1262007c00d08fd 0xad4153402b801a) (w 0x52201bc37506e2 0x240df841d031a 0x1f419a803d0352 0x127201dc1ff0012)) (q (w 0x41fa8037065a 0x6a40c68123027a 0x6fc20e803d05d2 0xec0e980610056) (w 0x2403e849f066a 0x1b402c4001800a 0x417b825b0926 0xffc15b80950112))) (q (q (w 0x7fc01bc00903be 0x82201dc03d090a 0x119417d830f0156 0x22c04481ff007e) (w 0x53c02a403b8076 0x7dc09180610042 0x5bc1d880cb090a 0xd540af803b03a6)) (q (w 0x5ca010c03d0002 0x55417d82cf06b6 0x6a414482c905b6 0xec402d80cb005a) (w 0xf4010816f03a6 0x123a010c0010076 0x74c006805b005e 0x3c01d802100e2)))) (q (q (q (w 0x36010803b007a 0x3e09284910371 0x15b40d080ad01fd 0x124401a813303ba) (w 0x83406581f70246 0xf41eb800f006e 0x5bc1d884790002 0xadc00681bf075a)) (q (w 0x1d2007c18d0012 0x5842b681a1015a 0x32c0fb812300c2 0x63400781ff03a6) (w 0xeb40b783b108f2 0x124a007c00d037e 0x54c092802d0482 0x114a008c0890022))) (q (q (w 0xbec25c8259095a 0xb2414482db02aa 0x8340e9805b00be 0x83424940118022) (w 0x2c08783408043 0xd4020802100f2 0x32c02d8061005a 0x440ff821103a6)) (q (w 0x41aa803d001e 0x102c0b783b108f2 0x1f4004800d037e 0x502000c48b000a) (w 0x414012814d074e 0x2603080c90386 0x11d2005c00108e9 0x7ca006c001030a))))))) (q (q (q (q (q (q (w 0x9dc08d8465074a 0x29a007c00d0016 0x3c0008475040a 0x3e03785468003) (w 0x23c1d2820b08c9 0x3c2458499042a 0x60058001001a 0x119406c82db02ad)) (q (w 0x2c07780f308b6 0x169c0d3400d8002 0x2c07a83a501de 0x1182000c00d0002) (w 0x113c22085710426 0x2c18581ee8017 0x360a384788017 0x11e2007c04508f1))) (q (q (w 0x44c23c4011823a 0x960b684788043 0x11e2017c17b08f1 0x106423c403582fa) (w 0xee1dd8478806f 0x11e201fc16b08f1 0x167423c40418a86 0x11e0af83de808b)) (q (w 0x11e2024c0ed08f1 0x155423c404b8a82 0x13e0ad8478809b 0x11e2028c42708f1) (w 0x45423c4055816a 0x166098816680af 0x1272000c0050001 0x10c2a5405f8302)))) (q (q (q (w 0x18e1b383c08087 0x13a033c1db0001 0x92034c001056e 0x9bc083802f0042) (w 0x1a4000800d002e 0x1e0038000802f 0x107403281870291 0xca012c001037e)) (q (w 0x62c1b2836701aa 0x34416381fb021a 0x121424e805f0292 0xffc24f802508ca) (w 0x74420681910842 0x1409881bf083a 0xdc2ac81e4804b 0x10740a4800f030e))) (q (q (w 0x2019c001037e 0xb74031406580e6 0x7ec086818b072a 0x524163805301be) (w 0x1214249849d00be 0x10340c8842b07fe 0x1ec0df841d03a2 0x127c019806508ca)) (q (w 0x2012c017004a 0x7d40004033832a 0x36006800080a7 0x2031c0a10001) (w 0x7e400040658136 0x1ae0f3800080d3 0x200cc0190001 0x13e400040298052))))) (q (q (q (q (w 0x6e00d800080db 0x202ec05d0001 0x12c0004047808e 0x1be0f480008097) (w 0x2038c4770001 0x92400040738582 0x13e027800080eb 0x203cc5510001)) (q (w 0x19c004400180aa 0x6c01b81068013 0xd601a804c8037 0x5c19a82890501) (w 0x83a00bc03d004a 0x4e00780510026 0x7b403483bd0a7d 0x80a012c1910856))) (q (q (w 0x5c012806b030e 0x4a012c2b7009e 0x5c03a8107005e 0x4e012800d0032) (w 0x4c03c800f0035 0xc266812e801f 0xd402282450146 0x41c01080190082)) (q (w 0xffc00c80750076 0x3c00b80250322 0xfc1d24003800a 0x1b41de8107034e) (w 0x1e4007801700de 0x11d2001c0050006 0xc04480170056 0xb42a24003800a)))) (q (q (q (w 0xe0008002801f 0x1d4083803b0089 0xaa401380028027 0x6e003804b002f) (w 0x10f2006c00d002d 0x340138013055e 0x3600d80190006 0x34036401380e6)) (q (w 0x5c02b8106802f 0x34009801b0066 0xb400a400d8006 0x74c1d8805b0196) (w 0x8dc096847502de 0x3404480110092 0x401e80050006 0x126404681d48003))) (q (q (w 0x69c1478287049a 0x119423a83bd01c2 0x1dc038816f07f6 0x66c023819b056e) (w 0x7424940038002 0x1cc00181310002 0x54c00480ca8007 0xa9a004c16f0762)) (q (w 0x103c20883f30a9e 0x804159823f069e 0x6c40d98163071e 0xe0c0c884210216) (w 0xd9c01184e2801b 0x4d40e180d103c6 0x6e402d80e88023 0x24087802d0072)))))) (q (q (q (w 0x11d424e81bf075a 0xc029806b030e 0x2624283550002 0x524086818f0021) (w 0x10340cf805f093e 0x12740df841d03a2 0xc0008009090a 0x3c1314003800a)) (q (w 0xec406581d300b6 0x4001808902de 0x2bc0e9400388ea 0x3402c80288013) (w 0xa6403080cb0112 0xcec0d68153079e 0x3623a80030002 0x600682630001))) (q (q (w 0xc2006c01f02a5 0x3401680090192 0x121423a80030002 0x69a000c005007a) (w 0x2a001c3a5077a 0x17406b816f0806 0xa004c00109a6 0x9ec004806300ca)) (w 0x1400080430002 0xe 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2539868 : (runProg 5 (evenMask 217) (s2539868,get4 s2539868 0) p2539868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h56 h59 h61 h67 h69 h95 h96 h107 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have good : Claims4 f s2539868 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R Z1551 u126 126),Z3760,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z612,(R Z1982 u55 55),Z4044,Z612⟩,⟨(R u82 Z906 82),(R u62 (R u48 Z2332 48) 62),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 Z1222 96),Z2965,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1739 98),Z3858,(R u1 Z206 1)⟩,⟨Z660,Z2064,(R (R Z4162 u56 56) u120 120),Z660⟩,⟨(R u18 Z974 18),(R u63 Z2402 63),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u18 Z1299 18),Z3319,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u67 Z343 67),(R u98 Z1826 98),Z3896,(R u67 Z343 67)⟩,⟨Z720,(R u98 Z2154 98),Z720,Z720⟩,⟨(R Z1048 u17 17),(R (R Z2620 u55 55) u59 59),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3495,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z524,(R (R Z1903 u69 69) u97 97),Z3949,Z524⟩,⟨(R u48 Z781 48),(R u60 (R u48 Z2242 48) 60),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1141,(R (R Z2750 u119 119) u125 125),Z1141,Z1141⟩,⟨(R Z1473 u61 61),Z3620,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u63 Z1571 63),Z3774,(R u67 (R u65 Z125 65) 67)⟩,⟨Z618,(R (R Z2008 u111 111) u119 119),Z4055,Z618⟩,⟨Z917,(R u62 (R u48 Z2343 48) 62),Z917,Z917⟩,⟨Z1236,(R u62 (R u60 Z2978 60) 62),Z1236,Z1236⟩⟩,⟨⟨Z288,(R (R (R Z1770 u3 3) u33 33) u43 43),Z3868,Z288⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2088 u33 33) u43 43),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z1009 82),(R (R u48 Z2460 48) u64 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z3327,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z400,(R u98 Z1839 98),Z3908,Z400⟩,⟨Z735,(R u98 Z2161 98),Z735,Z735⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2646 u119 119) u123 123),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u60 Z1398 60),Z3521,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩,⟨⟨(R u67 Z546 67),(R u34 Z1918 34),Z3964,(R u67 Z546 67)⟩,⟨(R u48 Z792 48),Z2276,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1156,Z2789,Z1156,Z1156⟩,⟨(R (R Z1497 u95 95) u125 125),Z3644,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u128 (R u96 Z1647 96) 128),Z3799,(R u67 (R u65 Z129 65) 67)⟩,⟨Z630,(R u48 Z2013 48),Z4108,Z630⟩,⟨(R (R Z940 u3 3) u17 17),(R (R Z2376 u112 112) u126 126),(R (R Z940 u3 3) u17 17),(R (R Z940 u3 3) u17 17)⟩,⟨Z1262,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z1262,Z1262⟩⟩,⟨⟨Z309,(R u107 Z1789 107),Z3880,Z309⟩,⟨Z703,(R (R Z2115 u73 73) u97 97),Z703,Z703⟩,⟨Z1023,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1023,Z1023⟩,⟨Z1349,Z3337,Z1349,Z1349⟩⟩,⟨⟨(R u1 Z424 1),Z1866,Z3919,(R u1 Z424 1)⟩,⟨Z750,(R u107 Z2211 107),Z750,Z750⟩,⟨(R u18 Z1087 18),(R (R (R Z2694 u114 114) u120 120) u124 124),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u96 Z1425 96),Z3545,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R u98 Z1938 98),Z3975,(R u107 (R u67 Z556 67) 107)⟩,⟨Z808,Z2320,Z808,Z808⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2934 u59 59) u61 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u62 Z1509 62),Z3686,(R u62 Z1509 62),(R u62 Z1509 62)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u96 (R Z1653 u95 95) 96),Z3830,(R u67 Z175 67)⟩,⟨Z634,Z2044,(R (R Z4129 u56 56) u120 120),Z634⟩,⟨(R u67 Z960 67),(R u63 (R u48 Z2390 48) 63),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z320,(R u34 Z1801 34),Z3884,Z320⟩,⟨Z715,(R u98 Z2145 98),Z715,Z715⟩,⟨Z1038,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1038,Z1038⟩,⟨(R Z1367 u59 59),Z3460,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1886,Z3935,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R u107 Z2222 107) u111 111) u123 123),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u96 Z1437 96),Z3591,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨Z605,(R u98 Z1949 98),(R (R Z4030 u56 56) u120 120),Z605⟩,⟨(R u96 Z815 96),(R (R Z2328 u111 111) u125 125),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u96 Z1210 96),(R (R Z2959 u123 123) u125 125),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u96 Z1529 96),Z3735,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u63 Z1566 63),Z3762,(R u67 (R u65 Z115 65) 67)⟩,⟨Z613,(R Z1983 u55 55),Z4045,Z613⟩,⟨(R u82 Z907 82),(R u48 Z2333 48),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u96 Z1225 96),(R u62 (R u60 Z2966 60) 62),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z207 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3860,(R u1 Z207 1)⟩,⟨(R (R Z665 u69 69) u73 73),Z2070,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z997 82),(R (R u48 Z2456 48) u64 64),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z3321,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u67 Z344 67),(R u98 Z1827 98),Z3897,(R u67 Z344 67)⟩,⟨Z721,(R u98 Z2157 98),Z721,Z721⟩,⟨Z1051,(R (R Z2641 u119 119) u123 123),Z1051,Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),Z3496,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z543 67),(R u34 Z1906 34),Z3956,(R u67 Z543 67)⟩,⟨(R u48 Z784 48),(R u107 Z2253 107),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R Z1153 u55 55),(R (R Z2752 u119 119) u125 125),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1490,Z3632,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u63 Z1572 63),Z3787,(R u67 (R u65 Z126 65) 67)⟩,⟨Z621,(R (R Z2009 u111 111) u119 119),(R (R Z4061 u56 56) u120 120),Z621⟩,⟨Z922,(R u62 (R u48 Z2345 48) 62),Z922,Z922⟩,⟨Z1239,(R (R (R Z3017 u114 114) u124 124) u126 126),Z1239,Z1239⟩⟩,⟨⟨Z293,(R u107 Z1777 107),Z3873,Z293⟩,⟨Z694,(R u107 Z2091 107),Z694,Z694⟩,⟨(R u82 Z1011 82),Z2488,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1328 82),Z3328,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z401,(R u98 Z1841 98),Z3912,Z401⟩,⟨Z747,(R u107 Z2198 107),Z747,Z747⟩,⟨(R (R Z1072 u69 69) u81 81),(R u60 Z2655 60),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u60 Z1403 60),Z3524,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R u98 Z1932 98),Z3965,(R u107 (R u67 Z547 67) 107)⟩,⟨(R u48 Z795 48),(R Z2297 u61 61),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R Z1176 u95 95),(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3651,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u128 (R u96 Z1650 96) 128),Z3803,(R u67 (R u65 Z130 65) 67)⟩,⟨Z631,(R u48 Z2016 48),(R (R Z4110 u56 56) u120 120),Z631⟩,⟨(R u67 Z949 67),(R (R Z2378 u112 112) u126 126),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨Z1265,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z1265,Z1265⟩⟩,⟨⟨Z310,(R u107 (R u67 Z1790 67) 107),Z3881,Z310⟩,⟨Z704,(R u34 Z2119 34),Z704,Z704⟩,⟨Z1025,Z2525,Z1025,Z1025⟩,⟨Z1355,Z3339,Z1355,Z1355⟩⟩,⟨⟨Z497,Z1867,Z3928,Z497⟩,⟨Z751,(R (R (R u107 Z2217 107) u111 111) u123 123),Z751,Z751⟩,⟨(R u82 Z1103 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1426 96),Z3575,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨(R u107 Z557 107),(R u98 Z1942 98),Z3976,(R u107 Z557 107)⟩,⟨(R u96 Z809 96),(R (R Z2323 u111 111) u125 125),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2935 u59 59) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u62 Z1510 62),Z3697,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨Z184,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3835,Z184⟩,⟨Z647,(R (R Z2061 u112 112) u120 120),Z4153,Z647⟩,⟨Z961,(R u63 (R u48 Z2392 48) 63),Z961,Z961⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z331 67),(R u34 Z1802 34),Z3885,(R u67 Z331 67)⟩,⟨Z716,(R u98 Z2148 98),Z716,Z716⟩,⟨Z1039,Z2594,Z1039,Z1039⟩,⟨Z1369,Z3465,Z1369,Z1369⟩⟩,⟨⟨Z512,Z1892,(R (R Z3936 u56 56) u120 120),Z512⟩,⟨(R (R Z776 u95 95) u111 111),Z2223,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2745,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1447,Z3595,Z1447,Z1447⟩⟩,⟨⟨Z606,Z1955,Z4034,Z606⟩,⟨(R u96 Z817 96),Z2329,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1213 96),(R (R Z2960 u123 123) u125 125),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1534,Z3739,Z1534,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u63 Z1568 63),Z3763,(R u67 (R u65 Z116 65) 67)⟩,⟨Z615,(R Z1984 u55 55),(R (R Z4046 u56 56) u120 120),Z615⟩,⟨(R u82 Z910 82),(R u62 Z2339 62),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1231 u120 120),(R u60 Z2968 60),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u1 Z211 1),Z1746,Z3861,(R u1 Z211 1)⟩,⟨(R (R Z666 u69 69) u73 73),Z2083,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z999 82),(R (R u48 Z2458 48) u64 64),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1319 82),Z3323,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u67 Z345 67),(R u98 Z1828 98),Z3902,(R u67 Z345 67)⟩,⟨Z723,(R u98 Z2158 98),Z723,Z723⟩,⟨Z1058,(R (R Z2642 u119 119) u123 123),Z1058,Z1058⟩,⟨(R (R Z1393 u95 95) u123 123),Z3500,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z544,(R u34 Z1910 34),(R (R Z3957 u56 56) u120 120),Z544⟩,⟨(R u48 Z786 48),(R u107 Z2258 107),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R Z1154 u55 55),(R u62 Z2761 62),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3639,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u63 Z1573 63),Z3789,(R u67 (R u65 Z127 65) 67)⟩,⟨Z622,(R (R Z2010 u111 111) u119 119),Z4062,Z622⟩,⟨Z926,Z2362,Z926,Z926⟩,⟨Z1248,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1248,Z1248⟩⟩,⟨⟨Z300,(R u107 Z1780 107),Z3874,Z300⟩,⟨Z695,(R u107 Z2093 107),Z695,Z695⟩,⟨(R u82 Z1012 82),Z2499,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1329 82),Z3333,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z405,Z1852,(R (R Z3914 u56 56) u120 120),Z405⟩,⟨Z748,(R u107 Z2200 107),Z748,Z748⟩,⟨(R u18 Z1077 18),(R u60 Z2656 60),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u60 Z1404 60),Z3540,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨(R u107 Z548 107),(R u98 Z1936 98),Z3969,(R u107 Z548 107)⟩,⟨Z804,(R Z2299 u61 61),Z804,Z804⟩,⟨(R (R Z1177 u95 95) u119 119),Z2912,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1500,Z3670,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u128 (R u96 Z1651 96) 128),Z3806,(R u67 Z139 67)⟩,⟨Z632,(R u48 Z2020 48),Z4111,Z632⟩,⟨Z950,(R (R Z2379 u112 112) u126 126),Z950,Z950⟩,⟨Z1268,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1268,Z1268⟩⟩,⟨⟨Z314,(R u67 Z1791 67),Z3882,Z314⟩,⟨Z706,(R u34 Z2125 34),Z706,Z706⟩,⟨Z1027,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1027,Z1027⟩,⟨(R Z1363 u59 59),Z3341,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z498,(R Z1877 u33 33),Z3930,Z498⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R u107 Z2219 107) u111 111) u123 123),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2700,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1428,Z3579,Z1428,Z1428⟩⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R u98 Z1943 98),(R (R Z3977 u56 56) u120 120),(R u107 (R u67 Z558 67) 107)⟩,⟨(R u96 Z811 96),(R (R Z2325 u111 111) u125 125),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1182,(R (R Z2938 u59 59) u61 61),Z1182,Z1182⟩,⟨(R u96 Z1527 96),Z3703,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u98 Z1735 98),Z3837,(R u1 Z195 1)⟩,⟨Z648,(R (R Z2062 u112 112) u120 120),(R (R Z4154 u56 56) u120 120),Z648⟩,⟨(R u67 Z962 67),(R u63 Z2396 63),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3317,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z332 67),(R u34 Z1810 34),Z3886,(R u67 Z332 67)⟩,⟨Z718,(R u98 Z2151 98),Z718,Z718⟩,⟨Z1043,(R (R Z2615 u55 55) u59 59),Z1043,Z1043⟩,⟨Z1370,Z3467,Z1370,Z1370⟩⟩,⟨⟨Z513,(R (R Z1900 u69 69) u97 97),Z3940,Z513⟩,⟨Z777,(R u60 (R u48 Z2235 48) 60),Z777,Z777⟩,⟨(R u82 Z1120 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1469 u61 61),Z3596,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z607,Z1958,Z4038,Z607⟩,⟨(R u96 Z820 96),(R u48 Z2330 48),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1214,(R (R Z2961 u123 123) u125 125),Z1214,Z1214⟩,⟨(R u96 Z1538 96),Z3756,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u63 Z1569 63),Z3764,(R u67 (R u65 Z118 65) 67)⟩,⟨Z616,(R (R Z2005 u111 111) u119 119),Z4053,Z616⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u62 (R u48 Z2341 48) 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R u62 (R u60 Z2977 60) 62),Z1235,Z1235⟩⟩,⟨⟨Z287,(R (R (R Z1768 u3 3) u33 33) u43 43),Z3866,Z287⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z2086 u33 33) u43 43),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u82 Z1000 82),(R (R u48 Z2459 48) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1322 82),Z3325,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z346,(R u98 Z1836 98),Z3906,Z346⟩,⟨Z724,(R u98 Z2160 98),Z724,Z724⟩,⟨Z1064,(R (R Z2645 u119 119) u123 123),Z1064,Z1064⟩,⟨Z1394,Z3506,Z1394,Z1394⟩⟩,⟨⟨(R u107 Z545 107),(R u34 Z1916 34),Z3963,(R u107 Z545 107)⟩,⟨(R u48 Z790 48),(R (R Z2275 u112 112) u124 124),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R Z1155 u55 55),(R u62 Z2762 62),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3641,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u128 (R u96 Z1645 96) 128),Z3793,(R u67 (R u65 Z128 65) 67)⟩,⟨Z628,Z2011,Z4104,Z628⟩,⟨Z935,Z2364,Z935,Z935⟩,⟨Z1251,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z1251,Z1251⟩⟩,⟨⟨Z308,(R u107 (R u67 Z1781 67) 107),Z3875,Z308⟩,⟨Z701,(R u107 Z2102 107),Z701,Z701⟩,⟨Z1021,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1021,Z1021⟩,⟨(R u82 Z1331 82),Z3335,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z408 1),Z1854,Z3918,(R u1 Z408 1)⟩,⟨Z749,(R u107 Z2205 107),Z749,Z749⟩,⟨(R u18 Z1081 18),(R (R Z2670 u50 50) u56 56),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u96 Z1421 96),Z3543,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨(R u67 Z555 67),(R u98 Z1937 98),Z3971,(R u67 Z555 67)⟩,⟨(R u96 Z806 96),(R Z2300 u61 61),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2933 u59 59) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u62 Z1507 62),Z3680,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u128 (R u96 Z1652 96) 128),Z3823,(R u67 Z172 67)⟩,⟨Z633,Z2041,Z4127,Z633⟩,⟨(R u67 Z951 67),(R u63 (R u48 Z2385 48) 63),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1274,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1274,Z1274⟩⟩,⟨⟨Z315,(R u107 (R u67 Z1792 67) 107),Z3883,Z315⟩,⟨Z714,(R u34 Z2137 34),Z714,Z714⟩,⟨Z1037,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1037,Z1037⟩,⟨(R Z1364 u59 59),Z3456,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1881,Z3934,(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1432 96),Z3589,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z565,(R u98 Z1948 98),Z4017,Z565⟩,⟨Z814,(R (R Z2326 u111 111) u125 125),Z814,Z814⟩,⟨(R (R Z1208 u32 32) u56 56),Z2958,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u96 Z1528 96),Z3733,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u98 Z1736 98),Z3854,(R u1 Z205 1)⟩,⟨Z654,(R (R Z2063 u112 112) u120 120),(R (R Z4158 u56 56) u120 120),Z654⟩,⟨(R u67 Z963 67),(R u63 Z2398 63),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨Z1288,Z3318,Z1288,Z1288⟩⟩,⟨⟨(R u67 Z333 67),(R u34 Z1813 34),Z3895,(R u67 Z333 67)⟩,⟨Z719,(R u98 Z2152 98),Z719,Z719⟩,⟨(R Z1046 u17 17),(R (R Z2616 u55 55) u59 59),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3488,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R (R Z1901 u69 69) u97 97),Z3945,Z518⟩,⟨Z778,(R u60 (R u48 Z2240 48) 60),Z778,Z778⟩,⟨Z1129,(R (R Z2748 u119 119) u125 125),Z1129,Z1129⟩,⟨(R Z1470 u61 61),Z3613,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z611,Z1962,Z4040,Z611⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2331 48),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1216 96),(R (R Z2964 u123 123) u125 125),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1540 96),Z3758,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2539868 ok2539868)

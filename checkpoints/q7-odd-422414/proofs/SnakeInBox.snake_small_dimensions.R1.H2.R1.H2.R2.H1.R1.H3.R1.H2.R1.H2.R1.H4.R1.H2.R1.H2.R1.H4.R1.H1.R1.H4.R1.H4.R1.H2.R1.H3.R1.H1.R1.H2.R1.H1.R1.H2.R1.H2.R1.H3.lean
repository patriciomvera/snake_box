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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 133051511095326) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 12416524455) (lf 99740291233316286277107722) (lf 66527500640313)) (node (node (lf 97316511015049) (lf 15369715802) (lf 97316511015049) (lf 97316511015049)) (lf 96768768655502) (lf 12470512450370236071954) (lf 3326251)) (node (lf 1269787) (lf 101717107957927) (lf 6241869853) (lf 3490139)) (node (lf 1318945) (lf 11732412989545260630046) (lf 66527500754985) (lf 3408255))) (node (node (node (lf 10268844169) (lf 11677491246) (lf 10268844169) (lf 10268844169)) (lf 58827831861259) (lf 14027432139) (lf 3187075)) (node (node (lf 3422740499) (lf 128658296356966) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 14832804051) (lf 3359031)) (node (lf 85232590957988797898440714) (lf 12416639157) (lf 778319) (lf 3408231)) (node (lf 10805829777) (lf 1745097) (lf 129758144512170) (lf 15369109520))) (node (node (node (lf 9887797112474236461066) (lf 126456051843126) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 7315267629) (lf 12322848423588720590862) (lf 3326221)) (node (lf 17044108140563) (lf 133053390684339) (lf 14094483606) (lf 3178813)) (node (lf 86322065875085) (lf 11584825526706189451290) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 1482925) (lf 15503843527) (lf 202317388120144) (lf 15369175064))) (node (node (node (lf 9961593105863934074890) (lf 14630469699) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 34637904994347) (lf 663629) (lf 3490079)) (node (lf 48929945346057) (lf 12416622741) (lf 12765570287955625001034) (lf 3162443)) (node (lf 18144022454287) (lf 11658617006051033448476) (lf 1892455) (lf 3408249)) (node (lf 127005875314855) (lf 14564335817) (lf 68727597867123) (lf 126454307012636)))) (node (node (node (node (lf 1630345) (lf 12214255651) (lf 1630345) (lf 1630345)) (lf 15637815465) (lf 129207314800843) (lf 1693419987324829752)) (node (node (lf 114910844559497) (lf 14630715482) (lf 114910844559497) (lf 114910844559497)) (lf 3288719401) (lf 16309248211) (lf 3440943)) (node (lf 50029859676187) (lf 101167352135830) (lf 6241820701) (lf 3318163)) (node (lf 18144022437905) (lf 1548449) (lf 108807751456828358694338600) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 15369355310) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 14832771277) (lf 3285391)) (node (node (lf 5570453523) (lf 133056611369066) (lf 5570453523) (lf 5570453523)) (lf 32439284424723) (lf 16443449557) (lf 3506487)) (node (lf 120409073901723) (lf 12416622745) (lf 6375989279) (lf 3539303)) (node (lf 10805780625) (lf 1876181) (lf 1941613) (lf 9664659472))) (node (node (node (lf 112711552966797) (lf 12214829110) (lf 112711552966797) (lf 112711552966797)) (lf 11879686315) (lf 936862535504150670) (lf 3178773)) (node (lf 1252030384833749010) (lf 3557187605) (lf 66526426865689) (lf 3244351)) (node (lf 121506572230797) (lf 103916399583387) (lf 128658297356515) (lf 3482023)) (node (lf 1368103) (lf 5973286983) (lf 1990771) (lf 10201530392))) (node (node (node (lf 96217938927759) (lf 16241279043) (lf 96217938927759) (lf 96217938927759)) (lf 34637904994319) (lf 114912858316945) (lf 3227941)) (node (lf 84628054252200188107194376) (lf 16443154581) (lf 121510733439179) (lf 3359055)) (node (lf 86441664369572614550798358) (lf 12685107357) (lf 1612345298024710182) (lf 3506553)) (node (lf 15503646887) (lf 15638012041) (lf 68727329415221) (lf 10469998620)))) (node (node (node (node (lf 1368215) (lf 1876003) (lf 1368215) (lf 1368215)) (lf 8560118009301034123400) (lf 1679437) (lf 68726792364093)) (node (node (lf 7674638247921714299016) (lf 15704342629) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11215841098488869093392) (lf 6241820755) (lf 3178801)) (node (lf 32437673615379) (lf 31339772813337) (lf 105181121517887267174711324) (lf 3473761)) (node (lf 2214830105) (lf 103366442483872) (lf 59930564976683) (lf 9663963152))) (node (node (node (lf 2885804043) (lf 11677925422) (lf 2885804043) (lf 2885804043)) (lf 102266259734699) (lf 14832738445) (lf 3449251)) (node (node (lf 46731190542357) (lf 16241361010) (lf 46731190542357) (lf 46731190542357)) (lf 92487031301390908245950482) (lf 14564352199) (lf 3309881)) (node (lf 119859250970779) (lf 34638710399027) (lf 5973352481) (lf 3391851)) (node (lf 417827) (lf 1468216364308684866) (lf 8389501005) (lf 10200834072))) (node (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 1712209) (lf 3522841)) (node (lf 12282175639) (lf 7852236853) (lf 66526426767385) (lf 3195205)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 827491) (lf 3391859)) (node (lf 56628540203047) (lf 5436416009) (lf 1666395641519685682) (lf 95667980976156))) (node (node (node (lf 13892837519) (lf 13825253454) (lf 13892837519) (lf 13892837519)) (lf 11142112670088899641358) (lf 114912791167120) (lf 3162407)) (node (lf 119309428007061) (lf 31339772796967) (lf 120960977617050) (lf 3490127)) (node (lf 88521357615255) (lf 12684992669) (lf 1044962122311188646) (lf 3375485)) (node (lf 3825541159) (lf 58829979623499) (lf 112434528969722038816768052) (lf 102265185058846)))) (node (node (node (node (lf 22541666230281) (lf 983075) (lf 22541666230281) (lf 22541666230281)) (lf 58827026571307) (lf 7315529805) (lf 1711436585126035516)) (node (node (lf 1543675923) (lf 983141) (lf 1543675923) (lf 1543675923)) (lf 11879702673) (lf 7852499029) (lf 3162419)) (node (lf 50031738740763) (lf 66524279136281) (lf 121510666338460) (lf 3162467)) (node (lf 88521357631633) (lf 811075) (lf 1630361895557480490) (lf 9664225296))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (lf 3288703019) (lf 44535523139599) (lf 3383707)) (node (lf 117110136316053) (lf 133603213615283) (lf 14497235142) (lf 3440955)) (node (lf 85837127663781805736280084) (lf 32439015923739) (lf 1585318751787155488) (lf 3539307)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 130307430383788) (lf 10201096216))) (node (node (node (lf 43433863553039) (lf 133053390143546) (lf 43433863553039) (lf 43433863553039)) (lf 15906349229) (lf 5436465225) (lf 3359007)) (node (lf 1302679) (lf 12685058227) (lf 1794139) (lf 3342661)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 1876195) (lf 3309941)) (node (lf 100617059377319) (lf 99135754527527676485877768) (lf 134156727894194) (lf 113260167282716))) (node (node (node (lf 1187857) (lf 133054732320846) (lf 1187857) (lf 1187857)) (lf 97318524477583) (lf 50033483997203) (lf 3424553)) (node (lf 7969822190145161576596) (lf 11437260579666835947558) (lf 1810525) (lf 3342675)) (node (lf 87971601793174) (lf 4228341791) (lf 8121032807) (lf 3473789)) (node (lf 7046832169) (lf 58829174300683) (lf 134706416615604) (lf 10604027934))))) (node (node (node (node (node (lf 1171593) (lf 10604183582) (lf 1171593) (lf 1171593)) (lf 15637749927) (lf 120410416455883) (lf 1693419988130267224)) (node (node (lf 114910844559503) (lf 126458467762266) (lf 114910844559503) (lf 114910844559503)) (lf 96218677297294) (lf 14698586323) (lf 3457325)) (node (lf 17044376608787) (lf 101717107957911) (lf 68725718605901) (lf 3539291)) (node (lf 18144022470681) (lf 12685090977) (lf 8121032777) (lf 3441023))) (node (node (node (lf 11342585993) (lf 113261375242286) (lf 11342585993) (lf 11342585993)) (lf 90067113590792198824411146) (lf 14832738507) (lf 3195139)) (node (node (lf 5570224147) (lf 133056342933606) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 16443416787) (lf 3408183)) (node (lf 102815008792731) (lf 12416639145) (lf 778271) (lf 3424615)) (node (lf 88521223381137) (lf 1876169) (lf 129758144315562) (lf 126453501706256))) (node (node (node (lf 9887797121271134814221) (lf 128655075131446) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7315365933) (lf 12322848423038629232654) (lf 3244303)) (node (lf 30238247673875) (lf 1482805) (lf 1777753) (lf 3244349)) (node (lf 103914386186389) (lf 11584834533905444192282) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 1876141) (lf 1892551) (lf 202317388120112) (lf 126454038577176))) (node (node (node (lf 10671497359) (lf 1876035) (lf 10671497359) (lf 10671497359)) (lf 26941189349391) (lf 663625) (lf 3522847)) (node (lf 84628054144109948558278664) (lf 16443187381) (lf 12765570287955625000986) (lf 3244363)) (node (lf 34636831121435) (lf 11658900734476825231388) (lf 1612345848116297798) (lf 3424633)) (node (lf 12282355879) (lf 15638077641) (lf 66528306159701) (lf 128653330300956)))) (node (node (node (node (lf 1237135) (lf 12482723875) (lf 1237135) (lf 1237135)) (lf 12416524425) (lf 119860593524939) (lf 68727329366109)) (node (node (lf 114910844690577) (lf 14630748250) (lf 114910844690577) (lf 114910844690577)) (lf 3288719377) (lf 133055538430163) (lf 3457327)) (node (lf 50029725442067) (lf 101167352037526) (lf 8389369933) (lf 3375457)) (node (lf 2214846489) (lf 1515697) (lf 128108541542600) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 126455514972206) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 15906513101) (lf 3293443)) (node (node (lf 1220629) (lf 15704457322) (lf 1220629) (lf 1220629)) (lf 63225878470707) (lf 14564368533) (lf 3522871)) (node (lf 102265185861787) (lf 12416524441) (lf 6241853521) (lf 3211625)) (node (lf 725166411895472272) (lf 125358554317000) (lf 8389501035) (lf 9664692240))) (node (node (node (lf 112161729937549) (lf 12482797626) (lf 112161729937549) (lf 112161729937549)) (lf 12684992683) (lf 114363102478478) (lf 3211543)) (node (lf 10671562903) (lf 7852171315) (lf 8120901705) (lf 3350935)) (node (lf 103914386137229) (lf 102816351084699) (lf 133056343867619) (lf 3506545)) (node (lf 30239724216359) (lf 7047028807) (lf 64329148424243) (lf 10201563160))) (node (node (node (lf 113810124972175) (lf 983107) (lf 113810124972175) (lf 113810124972175)) (lf 25841409253391) (lf 114912858284177) (lf 3260709)) (node (lf 119309428007063) (lf 9002857885867424759956) (lf 121510733439131) (lf 3408207)) (node (lf 86441664369572614550798350) (lf 103916399665309) (lf 127008828350631) (lf 3539321)) (node (lf 1035927981531660455) (lf 1663051) (lf 68727597867093) (lf 10603487262)))) (node (node (node (node (lf 1630359) (lf 15435874339) (lf 1630359) (lf 1630359)) (lf 1400875) (lf 5436448843) (lf 1711436585663037532)) (node (node (lf 7674638256168252850316) (lf 15705350250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702701) (lf 7852433491) (lf 3211569)) (node (lf 50029859659795) (lf 66524279136309) (lf 121510733455517) (lf 3490145)) (node (lf 2214830097) (lf 581699) (lf 1630362445917470794) (lf 95667175669776))) (node (node (node (lf 5033287691) (lf 11677958190) (lf 5033287691) (lf 5033287691)) (lf 128654538801323) (lf 15906480269) (lf 3482023)) (node (node (lf 10182981059645553156114) (lf 1015928) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 92487031319405306755432466) (lf 14564352151) (lf 3326265)) (node (lf 1286173) (lf 34638710399019) (lf 1585318752055656528) (lf 3441003)) (node (lf 811043) (lf 1468229558448218178) (lf 8389500973) (lf 95667712540696))) (node (node (node (lf 43431850270731) (lf 15369453626) (lf 43431850270731) (lf 43431850270731)) (lf 11879686285) (lf 5436465229) (lf 3244315)) (node (lf 1253527) (lf 7852171285) (lf 14564368537) (lf 3227973)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 860261) (lf 3424627)) (node (lf 10846928735012546469922) (lf 7047159881) (lf 1666395090623021106) (lf 100066027552796))) (node (node (node (lf 13892968591) (lf 15369617486) (lf 13892968591) (lf 13892968591)) (lf 11142112669538808283150) (lf 114912656949392) (lf 3211559)) (node (lf 119309428007049) (lf 31339772796951) (lf 120960977551514) (lf 3539279)) (node (lf 88521357615247) (lf 851282596235411612) (lf 127558852591782) (lf 3391869)) (node (lf 2751782921) (lf 58829040082955) (lf 112434676543674628493180980) (lf 10603749406)))) (node (node (node (node (lf 40133852274697) (lf 1015843) (lf 40133852274697) (lf 40133852274697)) (lf 32438747488267) (lf 5436448781) (lf 778303)) (node (node (lf 1812111379) (lf 1876088) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 6241820693) (lf 3277107)) (node (lf 50031738707987) (lf 66524279119897) (lf 121510666272924) (lf 3309923)) (node (lf 10805829789) (lf 630857) (lf 130307900334283) (lf 113259361976336))) (node (node (node (lf 80396297311661228071944203) (lf 119858981978166) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 4094009387) (lf 43435743043599) (lf 3178761)) (node (lf 116560313385109) (lf 133603213631667) (lf 118761350283414) (lf 3473723)) (node (lf 85837127663781805736280076) (lf 11584834534455804051498) (lf 1585317652275527712) (lf 3244397)) (node (lf 1417385) (lf 1646791) (lf 7315726417) (lf 113259898847256))) (node (node (node (lf 25840603750411) (lf 12483231802) (lf 25840603750411) (lf 25840603750411)) (lf 15906218125) (lf 663631) (lf 3408159)) (node (lf 12282224791) (lf 12148170901) (lf 51133398278171) (lf 3211591)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 1908965) (lf 3342709)) (node (lf 11745435815) (lf 14027399367) (lf 134156727763122) (lf 119857237147676))) (node (node (node (lf 26939175837705) (lf 13825409102) (lf 26939175837705) (lf 26939175837705)) (lf 792729753094504590) (lf 63227623530515) (lf 3162411)) (node (lf 7969822186296669536392) (lf 11437260579666835947542) (lf 6241869909) (lf 3359067)) (node (lf 87971601793166) (lf 4228309039) (lf 7047274569) (lf 3506557)) (node (lf 7046897705) (lf 58829979607051) (lf 134705476960436) (lf 15369224222))))) (node (node (node (node (node (lf 1237129) (lf 10604216350) (lf 1237129) (lf 1237129)) (lf 12416589993) (lf 129206509478091) (lf 1693419988130267192)) (node (node (lf 97316510998665) (lf 128657491050586) (lf 97316510998665) (lf 97316510998665)) (lf 1450033) (lf 16309199059) (lf 3359023)) (node (lf 17044376608779) (lf 100617327796375) (lf 68725718605853) (lf 3244381)) (node (lf 18144022470673) (lf 1548473) (lf 8121032745) (lf 3473791))) (node (node (node (lf 11342651529) (lf 119858445107246) (lf 11342651529) (lf 11342651529)) (lf 90068884478223274941366282) (lf 15906480331) (lf 3227907)) (node (node (lf 3422773267) (lf 15436021862) (lf 3422773267) (lf 3422773267)) (lf 63225610018867) (lf 14295916693) (lf 3424567)) (node (lf 120407194837147) (lf 12416639129) (lf 6376087631) (lf 3457383)) (node (lf 10805813401) (lf 1745101) (lf 1062978719843958954) (lf 128652524994576))) (node (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 7315234829) (lf 114912858300615) (lf 3490065)) (node (lf 30238650343447) (lf 3825639475) (lf 8120901717) (lf 3277117)) (node (lf 121506572230805) (lf 103916399648939) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 1876149) (lf 1646665) (lf 202317387923504) (lf 128653061865496))) (node (node (node (lf 11745239183) (lf 15435874371) (lf 11745239183) (lf 11745239183)) (lf 34637904994343) (lf 5436416017) (lf 3178789)) (node (lf 84628054252200188107210772) (lf 12685058197) (lf 12765570287955624935450) (lf 3342667)) (node (lf 18144022421519) (lf 12685107381) (lf 1612345848116297766) (lf 3449251)) (node (lf 127005875364007) (lf 15638143177) (lf 66528306159669) (lf 133051376877596)))) (node (node (node (node (lf 1368207) (lf 13825064995) (lf 1368207) (lf 1368207)) (lf 15637881001) (lf 128656686547147) (lf 68727329366077)) (node (node (lf 6493974569610265067656) (lf 15435874405) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288702993) (lf 1744981) (lf 3506479)) (node (lf 50029725442059) (lf 100617260679318) (lf 6241755165) (lf 3408225)) (node (lf 2214846481) (lf 1515681) (lf 128108407095464) (lf 85771570872336))) (node (node (node (lf 1006739467) (lf 128654538260526) (lf 1006739467) (lf 1006739467)) (lf 129205167038635) (lf 14027432077) (lf 3326211)) (node (node (lf 15944596496403) (lf 15704490090) (lf 15944596496403) (lf 15944596496403)) (lf 63225610002451) (lf 16443482325) (lf 3211577)) (node (lf 119857371906203) (lf 833265998702641304) (lf 6241853473) (lf 3342697)) (node (lf 319523) (lf 1630279) (lf 7315742765) (lf 85772107743256))) (node (node (node (lf 112161730035853) (lf 113262180548666) (lf 112161730035853) (lf 112161730035853)) (lf 11611234445) (lf 114363102445710) (lf 3375385)) (node (lf 100615985504407) (lf 4094107701) (lf 5973286937) (lf 3547567)) (node (lf 121506572181645) (lf 103366643826858) (lf 133056612303075) (lf 3539313)) (node (lf 56628003282983) (lf 5973352521) (lf 1666395641519816786) (lf 86871887822876))) (node (node (node (lf 113811198713999) (lf 1015875) (lf 113811198713999) (lf 113811198713999)) (lf 11142112670088899674150) (lf 114912791199944) (lf 3309861)) (node (lf 101715094446217) (lf 1499191) (lf 120410684874907) (lf 3440975)) (node (lf 86441664369572614550765582) (lf 103916399599773) (lf 127558852821190) (lf 3187075)) (node (lf 1384489) (lf 50033081294923) (lf 68727597867061) (lf 95668115193886)))) (node (node (node (node (lf 1630375) (lf 15704342563) (lf 1630375) (lf 1630375)) (lf 32438747504683) (lf 6241755211) (lf 1711436585663037500)) (node (node (lf 7674638256168252850312) (lf 16241279077) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 6241853525) (lf 3244337)) (node (lf 32437673615371) (lf 31339772715033) (lf 121510733389981) (lf 3514795)) (node (lf 2214797329) (lf 614467) (lf 1630362445917470762) (lf 100065222246416))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 128655344107691) (lf 8707854109071898132620) (lf 3514795)) (node (lf 99516339658901) (lf 102816619602099) (lf 14564253847) (lf 3359035)) (node (lf 51129237069837) (lf 33539064487963) (lf 1585318752055656480) (lf 3457387)) (node (lf 434217) (lf 13893181639) (lf 110016824868412175078228012) (lf 100065759117336))) (node (node (node (lf 25840603766799) (lf 126456320278586) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 5436465229) (lf 3490077)) (node (lf 12282175639) (lf 93091568025198314593337364) (lf 14564270233) (lf 3260741)) (node (lf 8117414157133615939732) (lf 1548349) (lf 893029) (lf 3473779)) (node (lf 10847144907794660253730) (lf 5973286921) (lf 133605898215603) (lf 102265050841116))) (node (node (node (lf 113811198828687) (lf 126457662455886) (lf 113811198828687) (lf 113811198828687)) (lf 97318524510375) (lf 1728595) (lf 3309863)) (node (lf 6789122479188201341064) (lf 31339772698647) (lf 990912328639266970) (lf 3162451)) (node (lf 88521357582479) (lf 4228341815) (lf 127008761233574) (lf 3416479)) (node (lf 7046766631) (lf 58829979639883) (lf 112434676557187076642734132) (lf 113260301500446)))) (node (node (node (node (lf 1188989885655154697) (lf 100067235512366) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 58827831894059) (lf 7315628109) (lf 25636356158)) (node (node (lf 3422724115) (lf 1015909) (lf 3422724115) (lf 3422724115)) (lf 11879653521) (lf 7852433429) (lf 3309875)) (node (lf 50031738707979) (lf 66524279021593) (lf 121510263619740) (lf 3342691)) (node (lf 88521357598865) (lf 11953940565911115726914) (lf 129207851638955) (lf 119856431841296))) (node (node (node (lf 15944059559947) (lf 12214640694) (lf 15944059559947) (lf 15944059559947)) (lf 7315234859) (lf 12322848423588720623686) (lf 3211529)) (node (lf 116560313417877) (lf 102266796671155) (lf 14497235094) (lf 3506491)) (node (lf 85837127663781805736230924) (lf 11584834534455804051482) (lf 1859683) (lf 3342701)) (node (lf 1482921) (lf 15503843527) (lf 7315726385) (lf 119856968712216))) (node (node (node (lf 43432789794827) (lf 12483264570) (lf 43432789794827) (lf 43432789794827)) (lf 8707709976289488486540) (lf 5436465169) (lf 3440927)) (node (lf 1499287) (lf 16443154611) (lf 51133398212635) (lf 3342663)) (node (lf 1302559) (lf 68723570810909) (lf 1941733) (lf 3252619)) (node (lf 127005338443943) (lf 14564270279) (lf 133605831098546) (lf 10469810204))) (node (node (node (lf 82209907429036952849072140) (lf 13825441870) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768688294) (lf 63228026183699) (lf 3244331)) (node (lf 7969822190145161576584) (lf 11437260579666835849238) (lf 6241869901) (lf 3391835)) (node (lf 87971601760398) (lf 4228309023) (lf 7047274537) (lf 3359103)) (node (lf 89464347826477860678582280) (lf 99739700883462732043010058) (lf 66528306077785) (lf 126454441230366))))) (node (node (node (node (node (lf 1368201) (lf 11677319203) (lf 1368201) (lf 1368201)) (lf 11879653513) (lf 129207314784459) (lf 1693419988130136120)) (node (node (lf 114910844559501) (lf 133055537627226) (lf 114910844559501) (lf 114910844559501)) (lf 3288719405) (lf 133605361361107) (lf 3408175)) (node (lf 32437673631771) (lf 101167352135846) (lf 8389369941) (lf 3342685)) (node (lf 2214846493) (lf 1548465) (lf 7047028777) (lf 3506559))) (node (node (node (lf 13490135177) (lf 11677769774) (lf 13490135177) (lf 13490135177)) (lf 90068884532266470469812234) (lf 13758980237) (lf 3260675)) (node (node (lf 5570256915) (lf 15436054630) (lf 5570256915) (lf 5570256915)) (lf 63225878454323) (lf 14832836821) (lf 3473719)) (node (lf 120409073885339) (lf 101717107875993) (lf 6376087583) (lf 3506535)) (node (lf 10805813393) (lf 1876173) (lf 129207784521898) (lf 133050571571216))) (node (node (node (lf 112710479126669) (lf 12214796342) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307651596) (lf 114363102478534) (lf 3522833)) (node (lf 30238650327059) (lf 4094074931) (lf 5973385241) (lf 3309885)) (node (lf 103914386186381) (lf 103916399648923) (lf 133606435250403) (lf 3457393)) (node (lf 125356406571176) (lf 5436416071) (lf 202317119488048) (lf 133051108442136))) (node (node (node (lf 13892722831) (lf 15704342595) (lf 13892722831) (lf 13892722831)) (lf 26941189316623) (lf 663569) (lf 3195173)) (node (lf 84628054252200188107210760) (lf 16443220149) (lf 12765570287405265141786) (lf 3457357)) (node (lf 17044242358287) (lf 12685107373) (lf 1612345848116068390) (lf 3473785)) (node (lf 15503581351) (lf 14564270217) (lf 68727329415253) (lf 10469965852)))) (node (node (node (node (lf 1630351) (lf 14630469667) (lf 1630351) (lf 1630351)) (lf 15637749897) (lf 128657491853515) (lf 68727329235005)) (node (node (lf 7674566190327676371080) (lf 15436914790) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288670225) (lf 5973385299) (lf 3522863)) (node (lf 50031738724379) (lf 1515577) (lf 8389369885) (lf 3440993)) (node (lf 18143888220177) (lf 1450145) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 1812062219) (lf 133052584837166) (lf 1812062219) (lf 1812062219)) (lf 129205167055019) (lf 15906611405) (lf 3350935)) (node (node (lf 29139004497941) (lf 16241328242) (lf 29139004497941) (lf 29139004497941)) (lf 92484965266054652776169490) (lf 14832803989) (lf 3277113)) (node (lf 119859250954395) (lf 1531963) (lf 6241787937) (lf 3359083)) (node (lf 352291) (lf 56630151028807) (lf 68726792478765) (lf 86871619387416))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 113813011087502) (lf 3490073)) (node (lf 10671562903) (lf 7852204085) (lf 8120901657) (lf 3178821)) (node (lf 121508719730837) (lf 103366643826842) (lf 1876069) (lf 3359091)) (node (lf 56628540153895) (lf 7047094345) (lf 1666395641519816754) (lf 10469269532))) (node (node (node (lf 11745353871) (lf 119860592590926) (lf 11745353871) (lf 11745353871)) (lf 11142112670088899674126) (lf 114912791199888) (lf 3326245)) (node (lf 119307280490633) (lf 34638441930803) (lf 120960977617098) (lf 3457359)) (node (lf 86441664369572064459407374) (lf 12685058205) (lf 127558852821158) (lf 3219847)) (node (lf 3288670247) (lf 58829174317131) (lf 68727329169461) (lf 100066161770526)))) (node (node (node (node (lf 891803995751956616) (lf 16241279011) (lf 891803995751956616) (lf 891803995751956616)) (lf 25841543503883) (lf 6241787981) (lf 1711436585662906428)) (node (node (lf 7674638256168252833928) (lf 16242221170) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 7852466261) (lf 3326257)) (node (lf 50029859659787) (lf 66524279136297) (lf 121510666338508) (lf 3539297)) (node (lf 88521357631641) (lf 680003) (lf 1630362445917274154) (lf 102264245534736))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 1695823) (lf 3547567)) (node (lf 117108525703317) (lf 133602945179827) (lf 14161600663) (lf 3391803)) (node (lf 51131384569883) (lf 33539064422427) (lf 1585318752055590944) (lf 3506539)) (node (lf 434221) (lf 127007486189767) (lf 130307900154029) (lf 102264782405656))) (node (node (node (lf 43432789811215) (lf 128655343566906) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 5436465225) (lf 3522845)) (node (lf 12282224791) (lf 12416622771) (lf 119311240331416) (lf 3293509)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 958565) (lf 3539315)) (node (lf 10847144912192706764834) (lf 7047028745) (lf 134156727894226) (lf 10469531676))) (node (node (node (lf 927837191354318991) (lf 128656685744206) (lf 927837191354318991) (lf 927837191354318991)) (lf 97318524510351) (lf 63228026200147) (lf 3326247)) (node (lf 7969714099905612644488) (lf 30239992635415) (lf 120410617757850) (lf 3277139)) (node (lf 87421577519247) (lf 4228341807) (lf 1908841) (lf 3441021)) (node (lf 3825606697) (lf 50033081278475) (lf 134706416615636) (lf 119857371365406)))) (node (node (node (node (lf 1188989886728962057) (lf 102266258800686) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 58827026554891) (lf 100344827939109294114947084) (lf 3162371)) (node (node (lf 1812127763) (lf 1876092) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 14564368595) (lf 3424565)) (node (lf 85231410240267290920763402) (lf 11511025036863824265240) (lf 778331) (lf 3359079)) (node (lf 10805829785) (lf 1679561) (lf 129758144512202) (lf 9664503824))) (node (node (node (lf 42333143965709) (lf 15369420854) (lf 42333143965709) (lf 42333143965709)) (lf 4094042157) (lf 12322848423588720623630) (lf 3490059)) (node (lf 1237015) (lf 133053122248883) (lf 14497136790) (lf 3522875)) (node (lf 121506840682651) (lf 11584834534455803985946) (lf 63229100089443) (lf 3285391)) (node (lf 1876137) (lf 1695943) (lf 7047094321) (lf 10201374744))) (node (node (node (lf 43433863667727) (lf 13825065027) (lf 43433863667727) (lf 43433863667727)) (lf 1433647) (lf 5436465169) (lf 3473695)) (node (lf 1253401) (lf 12685090997) (lf 50033349713947) (lf 3424585)) (node (lf 18144022454295) (lf 68723570745373) (lf 2007269) (lf 3375481)) (node (lf 12282306727) (lf 15638012103) (lf 2007157) (lf 15369207836))) (node (node (node (lf 82209907429036952849072136) (lf 14630559834) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768768688270) (lf 12470404363979179180050) (lf 3309867)) (node (lf 7969822190145161560200) (lf 11437260579116744491030) (lf 8389369947) (lf 3473755)) (node (lf 87421510402190) (lf 4228243487) (lf 66527500755017) (lf 3383707)) (node (lf 11879653543) (lf 99740291179273090748661770) (lf 66528306077753) (lf 128653464518686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d245ac4890971 0x148421e48b78aaa 0x158a45dc45b1173 0x159245ec3930732) (w 0xeaa45fc1ad0366 0x15413748c187c2 0x23163bf871e9187 0x1a2232cc77f0cb1)) (q (w 0x1f0a463c7230eca 0x232e2bc88c9899e 0x2292466c4690895 0x4041a748c99192) (w 0x23463b28762919f 0x234e3b187650e89 0x15b246ac3e109ad 0x13541d548d78a8e))) (q (q (w 0x1a163bf868491b3 0x1c3a46dc5791055 0x14e446ec7630eca 0x180a470c60711bf) (w 0x46442a48e38af2 0x196438548e59106 0x1872474c16d11cf 0x23ae31a87878f0e)) (q (w 0x23be0b688ed8cc2 0x23c631c877d0c39 0x1dfc3af48f38ebe 0x23de3bf870a91eb) (w 0x23e6385877f0ef9 0x23f629c88fb8c3a 0x1ad247fc8c50ebd 0x119c3d146b58efe)))) (q (q (q (w 0x240e233878e9203 0x6e436b87090cd9 0x23cc3034905873a 0x24263198724920f) (w 0x23d4350490b8ad2 0x243620484ee91eb 0x1812487c2030b19 0x1224277491191e6)) (q (w 0x2456005844c9227 0x113448bc4211181 0x246e3bf87409233 0x18742e3891d8efa) (w 0x11ac1d5491f8af2 0x18dc331492188d2 0x1b4c3ae873a8cc7 0x19122dac39d0b6a))) (q (q (w 0x8bc14146458e2a 0x248e0e8826c8e77 0xd32492c6850e81 0x1d2432f49278576) (w 0x8bc3f849298d16 0x2fc184492b8fda 0x119c0ca8538925b 0x24c606984be925f)) (q (w 0x113a499c11902d5 0x148c3fb49199232 0x87413749358a3e 0x24e60f38572926f) (w 0x199434cc76d0d31 0x5fa158c1b90562 0x12a42eb493b81b6 0x17ea49ec485097a))))) (q (q (q (q (w 0xd5c30a493f85c6 0x16142e149418bda 0xf8425f49438512 0x246c38f494587b6) (w 0x5aa48dc5c10e3f 0xb5c15e49299252 0x18cc3458270928f 0x15ba4a4c16d0cbe)) (q (w 0xda442e494b83ca 0x253e19481c6929b 0x25463b987750e19 0x5f24a9c0cf02f1) (w 0x254c3f64955819e 0x256631c877092af 0x1bba4adc7150e25 0x67c4a946ef8e92))) (q (q (w 0x1bc638a86f092bb 0x14da352c6310d49 0xdd43f8495f91ce 0x258e3bf86fa92c3) (w 0x18d435e49658e16 0x25a63ba86b692cf 0x259c380496b8cb6 0x25b60cb895292cf)) (q (w 0x18724b7c3bd088d 0xcac4a747838f06 0x236626988d8929f 0x22024b8c6330d15) (w 0xa8419e49738a3e 0xbf431a86a892eb 0x1a9432e49778cc2 0x25ee3a4878492f3)))) (q (q (q (w 0x9c4345c61d0d16 0x1a3e31b868e92fb 0x19824bfc7750ee5 0xa4c0e346358c6a) (w 0x260644f88330cc3 0x19ac15986290d35 0x260414a88328c53 0x260e367839c9303)) (q (w 0x19ba4c2c89f038d 0x1762317c1b90c5e 0x14da337c5590abe 0x1a14385498791f6) (w 0x1ba4220498984e2 0x8bc2d1498b8c72 0x262e4c5870a931b 0x14ea4c7c9690d45))) (q (q (w 0x151c2d0499192a2 0x1ba63bf86e89327 0x1dd437e49958e16 0x26661da844c932f) (w 0x2f24cdc6ef0cbd 0x267617284af029e 0x267e3f68379103d 0x267c1bf83770fe1)) (q (w 0x1bb63b286ec933f 0x15ca4d0c1430179 0x79414149a383ca 0x269e2bc8566934b) (w 0x1ffa38fc71f0b8d 0x26ae40089a98a7e 0xb6c05e49ad8a46 0x26c629187fa935f)))))) (q (q (q (q (q (w 0x26ce2ac855f0bad 0xd324a4c37f1291 0x11ca4dac365056a 0x113422783e10842) (w 0x26e63198746936f 0x26ee12582590b45 0x26f62ae842b0b71 0x11ce1d083a508e5)) (q (w 0x1cba4dfc5e10c0d 0x270e3af89c18efe 0x234e2e088d30c11 0xcfa4e2c3c10899) (w 0xcb24e3c35b043a 0x13da4e4c1bb0382 0x1d4a4e5c3eb08ea 0x1dfc3a749cd8eca))) (q (q (w 0x27461df8016939f 0x274e41d81d11105 0x1a8a4eac9cf0e81 0x1d3a351c7510eea) (w 0x237429d474f92b2 0x275e3af860892b3 0x1d8c30b86310eed 0x1d8e228844c8c63)) (q (w 0x234e2d5857911a5 0x276616b82df069d 0x187a4edc97f0ec1 0x433289dd8eda) (w 0x86410f89df8372 0x1fc40358796843f 0x133c30349e1909a 0x27962f0880293c7)))) (q (q (q (w 0xbe23a8c7750ea1 0x273c3af49e791ea 0x2f24f5c5cf13d3 0x67c3dd49ed8956) (w 0x27964f2880493df 0x187e310861f0001 0x1652310c19b02f5 0xbea397c6390e5e)) (q (w 0x1d7c15086390d42 0x27c64bf87428c73 0x17424f9c0130899 0x92411a49f58bc2) (w 0x1adc3ba868693ef 0x216c10e883093f3 0x27f6290887893f7 0x21ea4ffc5211071))) (q (q (w 0x148443e4a018a42 0x281609484f09407 0x281e28f852110dd 0x1eba25dc3ad0975) (w 0x1cc1184a098632 0xaac1a14a0b824e 0x7441394a0d8c36 0x18de31b86be941f)) (q (w 0x278a35fc4090b3d 0x133c4ac89e38632 0x28460e8856892b3 0x1dc22a5c5590a95) (w 0x1c40be4a138d6a 0x285e2878612942b 0x1682319c6330d4d 0x10242274a198b52))))) (q (q (q (q (w 0xbe435185d09437 0x287646e86088d47 0xa2c2e34a1f8a76 0x15e43044a2188ce) (w 0x148429187f49447 0x289e49a8409144b 0x9fa514c2130505 0x81c4e84a2b845e)) (q (w 0x119c2e3420783fe 0x28b629187ae93a3 0x174a517c5230fdd 0x186c5074a318556) (w 0x28ce29187ec941f 0x1cd251ac5230ffd 0x94413f47358e92 0x7fc13f4a378496))) (q (q (w 0x18ce31987249473 0x1cca398c7750e61 0xcea3a9c7530eca 0x24941374a3b8c6e) (w 0x28f61458a21124b 0x213251fc07113fd 0x1c45034a418a42 0x29160e882f89487)) (q (w 0x27ba523c52110e9 0x27be50083190a42 0x1b3c37ac76d0de9 0x119c2bc8a1e9493) (w 0x1b863b686e0943f 0x292e1ce83fd0d9e 0x1712526c5e110f9 0x16ac30c4a4f850a)))) (q (q (q (w 0x294e24484f694a3 0x1c8a52ac5ab0b89 0xef42274a578eca 0x296e00a84c094b3) (w 0x129c1d54a5d8022 0x10a44a284bd14bf 0x298e03a844a94c3 0x12f2532c015097d)) (q (w 0x108c2784a6787ba 0x29ae27684c094d3 0x1742536c3bf0981 0x27a62f0860713d2) (w 0xbea537c4a10755 0x1cd42cb498f931e 0x29ce03a844e94e3 0x186c50682ab131d))) (q (q (w 0x44ee86ce931f 0x2b400d89dd873a 0x63c07280e70162 0xa8c15489de831f) (w 0x74438f856494eb 0xb9c2fd471f8af2 0x29e615d830c94ef 0xd424fcc9f91419)) (q (w 0x15642a44a7b86ce 0x29f629088768a93 0x146a53fc5211045 0x14e228cc519074a) (w 0x1c543a5451b88ce 0x2a0e24484bc9503 0x175a542c8d91261 0x121c2788a87895a))))))) (q (q (q (q (q (q (w 0x2a2e20484469513 0x1e52533ca670981 0x6e2546c81d00aa 0x239c29a46298c52) (w 0x29a653484f6951f 0x241a548c7750cb5 0x23ec29a4a938bc2 0x2a5e4cb8780952b)) (q (w 0x13fc54cc61d09c2 0xfdc4ee4a9b8a3e 0x10342774a9d87da 0xbec4bc816c953f) (w 0x166419c85d29543 0x2a962d585929547 0x2a9e08c837902d1 0x2a9c37eca910df9))) (q (q (w 0x14e2548c11909ca 0x11740b58aa991ce 0x41c0b44aab80ae 0x237c3044aad86f2) (w 0x24a46fc579099e 0x1302557c0970006 0x13fc2724ab1877a 0x28e651c82829567)) (q (w 0x2ad627189650a69 0xffc31686cb0dc9 0x2a043894ab78002 0x2ae615d85d89503) (w 0x2aee2bd84630b81 0x209255ec12502f5 0x265421e4abf8912 0xb5c2ed4ac18a72)))) (q (q (q (w 0x2aa40b44ac385c6 0x2b1622d85c09553 0x14d2563c4570a71 0x11743c94ac9899e) (w 0x2b360c587b29597 0x1872567c8ed154d 0x143c54a4ad18f02 0x77c193830a95a7)) (q (w 0x2b5627f8a94864f 0x2b5e3b987750f01 0x2b6e3098ad98c3a 0x3d236cc6d90739) (w 0x1dc430a4add8042 0x2b861be881c95bf 0x2b8e2b680150add 0x16e40dd8ae58b1a))) (q (q (w 0x1c02573c3a50a8e 0x25ec39248eb91d6 0x1c962bc85630c3a 0x15e42b188ff0c11) (w 0x23dc35048ff9056 0x3140c582fb0a6a 0xeb447f46a186fa 0x1e1430e497b8982)) (q (w 0x1c96392882a95d3 0x14ca48dc91b0ac5 0x246a3bec77d11ee 0x186247bc57908b6) (w 0x1e2248dc61d15ae 0x2b5e30e83430c6e 0x1e24355c6cd0d55 0x23da575c61d05f6))))) (q (q (q (q (w 0x208c2eb88310a7a 0x12f453683ad0952 0x2bb62d480dd0982 0x2bbe25c80130979) (w 0x1a843f680d912f5 0x20ac576881d0632 0x13fc41884d30f66 0x176c15085d70a7a)) (q (w 0x130c28f8aef0952 0x3c22346a195de 0x1a84412497b8896 0x2bb6005844e8d43) (w 0x20ca578ca6d077e 0x12a457746a18d42 0x166e2cd85d715e7 0x2bba57ac35b0679))) (q (q (w 0x2be62778af7894e 0x14ca2cdc59b0d42 0x2bee2e086a19502 0x166a57ec6ab05fd) (w 0x17ea2cdc82915ce 0x2b9e2eb85dd05ba 0x130c25c4aff9052 0x15e447b8afb075a)) (q (w 0x116c28f882b1062 0x14f427f897b1046 0x10ac21285a915fe 0x20a42cd83ab1066) (w 0x2bfe26184bc91ef 0xc22479c8f311c5 0x2072580c3070022 0x2c0e4cf837d0576)))) (q (q (q (w 0x109447b84ef1049 0x20a42cd83ab085e 0x2c162a38ae691ef 0x166e414859b11ee) (w 0xeaa47bc9650a6d 0x10ac4bd4b07890a 0x4040c089569613 0x1874271853706fa)) (q (w 0x1ecc3c286ff0e22 0x2bec3a384cf0e92 0x2c24411845b0b82 0x147c2cd84750b52) (w 0x13fc41588310af2 0x5418547479066 0x3544a78785897e 0x2bec26184cf0f66))) (q (q (w 0x20744bd882308b6 0x16dc41984ff0e8e 0x147c2d488290856 0x2c1c41588310af2) (w 0x1fb23a3c59b1052 0x2c1a4abc793031a 0x166c4148747084a 0x18722cdc59b157e)) (q (w 0x1db43674747923a 0x138a367c39d0e32 0x1bec30e853702c6 0x1dd43bf87810e1a) (w 0x158a0b1c7730ee2 0xc8c18346fb8af2 0x1b4e369839c8ee7 0x17043bfc9f10c25)))))) (q (q (q (q (q (w 0x24762a38ae28f03 0x247410183c30ae9 0x27c62a3882915ca 0x1c2c299459b8b36) (w 0x2b961e08574957f 0x243e2b6890f0ae9 0x1ade35b877515a1 0x2b343f64775867e)) (q (w 0x2c1e1f585a2959b 0x1392584c1190685 0x10145784b0b8232 0xe72586c8290756) (w 0x1c241d786d78dae 0x6e429e866d0ac6 0x17ac2f681f70bae 0x238c30485c70bbe))) (q (q (w 0x1c543b487270e96 0x2bec29985b30e26 0x13ba389c45b0af2 0x13fc4128b0f880e) (w 0x2bbc261871309f2 0x2084586882314fe 0x10444158827100e 0x2c3641888290756)) (q (w 0x175a588c5270c39 0x2c562ef8b138a7a 0xc22586cb0d1065 0x2c5e15d80d5064a) (w 0x180a2dac2410b69 0x1df430e4b1991ba 0x10fc4ca85368efb 0x29241ce4b1b80ae)))) (q (q (q (w 0x262e4c585389493 0x20aa380c7150e01 0x16c457d4b1d91e6 0x2c0e58187ec963f) (w 0x167a590c375103d 0x1adc19e4b238816 0x2c9637d882a8d6f 0x15e4389845b163d)) (q (w 0x207406d8a6c8e27 0x130247fc8ff0632 0x23fe47f83ad01b2 0x1fb4581818b15a9) (w 0x2084389882311fe 0x20ac4188827100e 0x130c46c87b309fe 0x175c2ed853d15de))) (q (q (w 0x1c4e58683a51052 0x1c4a47fcae10fd9 0x1c4e4198b0d15e6 0x2c9445d86ed0e45) (w 0x2c0c0c58aa88ddb 0x130405f80d90fda 0xfac08086ed075a 0x236427784f10f66)) (q (w 0x2bbc22d84c3094e 0x20c41d288291046 0x176c5868713104a 0x2bc2376c5d70a7a) (w 0x209437687238812 0x1bb65868af30e26 0x29fc28f87231049 0x23e429b46ed8dda))))) (q (q (q (q (w 0x138a389c4ff1622 0xd3a47cc61d152e 0xef425c4a9786d2 0x1bb64f886ec95c3) (w 0x5aa4f8c1c90ac9 0xeb42204b0380ae 0x17de2af85f6961b 0x24fa2fcc55f0bf1)) (q (w 0x157c2fd493f8abe 0x162e2ad858a8bf7 0x16e22c6c55b0b19 0x290c49a45b98aba) (w 0x29de2568a769487 0x17ca112c1af0449 0xe4c1d945f38aae 0x10061ca84008767))) (q (q (w 0xff21ffc39507fd 0x6bc11343fd872a 0x16262a98588844f 0x17c22fac5570be9) (w 0x6c415945f18aae 0xabe0d882ae8567 0x11fa0e9c1ad03a5 0xe5c240447f872e)) (q (w 0x88e0d782228903 0x7520ebc1ad03ad 0xe4c1d841d5835a 0x150e0d985428763) (w 0x15122a0c1b30a81 0x28fc51745458366 0x2a9e2938aa6947f 0x2aca193c0d1064d)))) (q (q (q (w 0x27bc5124ab38a3e 0xac60d882b093df 0x87a55bc395156d 0xdf4550421f835e) (w 0x2a761ca8a9c9543 0x2aaa560c5211581 0x147c56a4aab8a52 0x2aa62918aa895ab)) (q (w 0x1c4a55ac51f1569 0x18ac00047138a46 0x18b631680008c57 0x2311c6230001) (w 0x189c00046258c4a 0xee31f803a8003 0x6e2313c6650371 0x19a40dc463f8cce))) (q (q (w 0x199e33581b88ccb 0x7f20dcc66d0371 0x1a0c12341fd8cf2 0xb5634f82d4848f) (w 0xe721c0c6c90701 0x1b541ce46698da2 0xf6636f83d8873b 0x187220fc6e7083d)) (q (w 0x1d940fe461d8f12 0xb563b282d483fb 0x91a1ecc76507b1 0x1d2420f42478e92) (w 0x193e38a864e883f 0xea32ac7150ca9 0x1b34323403b8e2a 0x194636686508c8f)))))))) (q (q (q (q (q (q (q (w 0x1c6232bc6cd0cad 0x1db4338466b8eda 0x19c63b6867a8cdb 0x18fa311c76f0c45) (w 0x1dbc334463f8ede 0x18963ae86248cd3 0x1b4a332c75d0cc9 0x1cfc00046798eba)) (q (w 0x199e39f86668003 0x18aa1cec73f0739 0x1c2436b462b8e12 0x190636586408cf7) (w 0x1a0233bc6cb0ced 0x1b2c34b46818d96 0x1a5e36586b28d07 0x150a316c6cb0c59))) (q (q (w 0xe642a045438732 0x15161cc85448a83 0x15022a1c5510a85 0x15442a245418aa2) (w 0x15362ac854c8a8b 0x271a34fc55f14ed 0x149c54846b386ee 0x1b2e0c68aaa8d93)) (q (w 0x1baa366c1e90579 0x43c57a46d1932e 0xdd406d881c8da7 0x1b5e1e689048dab) (w 0x1b7e2bf85811209 0xd4c1a7824b0465 0x1bae3a385c48dcf 0xbea34ec62b0d39)))) (q (q (q (w 0x128454347098d56 0x176425185dc8e2b 0x110c4cd816a8947 0x1cfe0b587ec8e33) (w 0x2ba23a4c40f088d 0x20b4552875d8e6a 0x1db623a8b128ecb 0x2ae23b7c057087d)) (q (w 0x11d42ed47898bbe 0x20b42d5891a9337 0x1bae2d586ea9237 0x271e080847509e1) (w 0x5a253bc3c30981 0x184a543c7870c6a 0x1b544cf4a918b52 0x93c2dc46d5903e))) (q (q (w 0x2bd62cf85a71557 0x2412588c0bf097d 0x25042c18585047e 0x1dc42e085c50c2a) (w 0xa844964b138e82 0x236e46d85c0925b 0x1afa318c6310c0d 0x18c0be4b1f8b52)) (q (w 0x238c4e18aa4964b 0x25ea4e1c5e10a7e 0x16c44824b2789da 0x1d1c2e04b298b66) (w 0x2cae2d585c08e8f 0x12f2596c40915e9 0x3c2604b2f88ea 0x2cce36d83b29663))))) (q (q (q (q (w 0x120259ac829038d 0xfd454c4a499492 0x2cde22d877c9533 0x1fb259cc0cf0979) (w 0x10fc29b8b3902c2 0x1bc44ad847509ca 0x2b443c38a99132e 0xfac2704b3987ea)) (q (w 0x1bb42a384750b3e 0x20bc2f08ada9677 0x18122cdc5a90b36 0x2cf62c285c703ee) (w 0x173c30285790a81 0x2cf40dc82c7059a 0x16cc2d8867b0e36 0x132c26286130c2e))) (q (q (w 0x2734468897f1372 0x1e0c5688ae9166e 0xbea59fc45b0bc2 0x6e404f80a50626) (w 0x16cc0f781d3153a 0x15142e085c70aca 0x20ac339871b0af2 0x2cec27186690cf6)) (q (w 0x26e426584c507da 0x2a6c3558a57132e 0x1e0c5688ae9166e 0x11d42cd845b0c3a) (w 0x13fc59f882f0dda 0x20b44138821100e 0x2cee2d586128b37 0x25fc27f85e1167e)))) (q (q (q (w 0x201c418883315a2 0x12e25a0c8271042 0x14f42e74b438916 0x2d1e23a84e2968b) (w 0x15b25a4c5410b9d 0x15e441585470772 0x26e441685c10aee 0x2d2e22d8ae91672)) (q (w 0x6e42f683130c09 0x15942e381ef03a6 0x201c413882b0af2 0x26e43c188d114ae) (w 0x14f42a3867315d2 0x16c459186690cf6 0xe7c5a585a90b66 0x209c59c882d0b36))) (q (q (w 0x116c26c84371042 0x131426584c31066 0x133c3d98b41105e 0xf0c498459b9062) (w 0x166e2cd8b369673 0x167a5a0c5eb0c25 0xb3c2f94b4b8a8e 0x12142eb45f38c12)) (q (w 0x17cc3014b4d8952 0x166c27f88328be7 0x2d3e1dc85728b37 0x18525a8c06302f5) (w 0x16cc5a9c5c5047e 0x15042e782c50372 0x180c2c1867b0e36 0x27342f08a93167a)))))) (q (q (q (q (q (w 0x2b444bf878311a2 0x180a5aacae91372 0x8fc1b04b578c16 0x2a4c30a8b13059a) (w 0x25041114b138bc2 0x19e4382851096b3 0x1734054847e8e0b 0x1c6c2a04b5b8b9e)) (q (w 0x2d7e06984c096bb 0xcc2004b618786 0x23a5b1c441087a 0x68c46c8b65884e) (w 0x130406080090f66 0x13c02e80bf0c5a 0x14bc36c816b02d2 0x209c414845108ae))) (q (q (w 0x141c28588071042 0x1eca5b3c50f0fa2 0x10f40c583ad16be 0x1b2c3c98b670a72) (w 0x40409287ed15de 0x122427784f107d6 0x1b2e28787d109f2 0x16ac3618b130b89)) (q (w 0x238c2c18b550cf2 0x20bc2f0860308b6 0x143c28585070d96 0x20c44038821104e) (w 0x198c478859b104a 0x25fc3c188d10c3a 0x1e1c4ad86f115a2 0x1b2e4198ae91372)))) (q (q (q (w 0x2b3606c80d31599 0x20aa589c0dd14ed 0x130c26787b31672 0x2d8c1d6893096ab) (w 0x1b8c2958b550a7e 0x131441088270cf2 0x130c26787b30996 0x27343788b5b0a16)) (q (w 0x260c37a87830f0e 0x2084413850b0bc2 0x16d233cc4c50996 0x15e42e085c7083a) (w 0x1bd61d684be8b6b 0x24c620e84150b25 0x1b2c2cd86791065 0x122457746799062))) (q (q (w 0x2d5433c882e96ab 0x166c41286cb0986 0x1b2e317872c8cf3 0x14d2396c679166d) (w 0x2d7e30b8b5b92a2 0x20a458283a10dd9 0x163c59f883296cf 0x20c44038821104e)) (q (w 0x2cea59fc82f0cf2 0x20b44198b3b8bc2 0x25fc418882f167e 0x12f259fc67915a2) (w 0x14dc59f8489159a 0x19e422d878712b6 0x1cb42cd88250986 0x19e62ef85d88b37))))) (q (q (q (q (w 0x1cb62ba83df0add 0x17ea59fc93f1601 0x108c59142e785ce 0x13025b4c5471696) (w 0xf0c25f4b6b817e 0x2dbe16c82be96db 0x5a25b8c35306a2 0xae42ec495f92be)) (q (w 0x176c080897496e7 0x8b41a84b7589e2 0x16c42e04b7786ce 0x2cba5bdc45516f3) (w 0x11d42e84b7d817e 0xfac2794b7f8542 0x2e0e15d83069703 0x14da33cc53d0cf1))) (q (q (w 0x142c36c4b858a1e 0x145428983aa970f 0x169c2178aaa9713 0x3645b64aab8b3e) (w 0x2e3606c84be9717 0x6043f68acd02f1 0x2d8c3708982971f 0x4940cc8b5096c7)) (q (w 0x25464a886188333 0x2e46287835b0a6e 0x2e4e3e88125171d 0xc3418582d70581) (w 0x2e5e06b81e9172b 0x2c3625f804f1619 0x127c48b4b9982fe 0x169c2db82309737)))) (q (q (q (w 0x3745b64b9d8b3e 0x129c21488c0973f 0x1fc070816c9183 0x2e8615f834c81c3) (w 0x2e8e31386710445 0x2e963c189cd0b99 0x2e9e15d822d0699 0x2ea622d85ab15f5)) (q (w 0x1cda5d5c0c502d1 0x10a41d54bad92b6 0x2cae22d8b2a975f 0x232367c6cf0a89) (w 0xaec5804bb1808a 0x2ed60b384e29767 0x2ede2a2866b0c4d 0x62c0c88b930fd9))) (q (q (w 0x2ee61de856c9727 0x1e4c0358acd02f9 0x6040c581950fda 0x2ef6035817a9777) (w 0x1fb43e88793024a 0x6040c58191032a 0x292e01c8a4a977f 0x1cfa5e0c49f1219)) (q (w 0x8c239fc04f00e2 0x18fc3494bc3849e 0xefc48a84be978b 0x260c37083fe978f) (w 0x174c16585f48dc3 0x2b3425f45f58b9a 0x2f2e2b183ad1793 0x2f3623381930a6d))))))) (q (q (q (q (q (q (w 0x171239fc1010e7d 0x2f4629b8bcf9502 0x173a5e9cb8909e5 0x13025eac5e9054a) (w 0x258c27084750016 0x1ecc5dd85350e16 0x11341f5840511b2 0x208c41483bd12de)) (q (w 0x2f025ddc4c30b36 0x2eec5e34bc1894e 0x1eca5ddc59b1046 0x130c26784bf01a6) (w 0x11443bec77d17af 0x166c41183bd1776 0x159a5ecc8251062 0xb341d68b2903e2))) (q (q (w 0x184c26584c517ae 0x178458e86170c0a 0x15e44038821104e 0x23c43b8875f1056) (w 0x20bc419878314ae 0x20c25ebc83117b2 0x25bc22883bd0efa 0x166c4118bd70812)) (q (w 0x102439f84f28efb 0x2f66204897a8e7f 0x167c2d3824f137a 0x2f5c204877d0a96) (w 0x13ca3bec59b1046 0x2c9e204890d164e 0x2f5e1de800d0899 0x13ba5edc5e10c2d)))) (q (q (q (w 0xf944874bdd888a 0x2ee44148bc717bf 0xf8c4874be1877a 0xef45dc8be117c7) (w 0x237429a4be19052 0x166c5f0882291bb 0xec25f0c77d0a9a 0x178c5f2c6690db6)) (q (w 0x1c9458e846308c2 0x2f9e2cd8821104e 0x138456684750981 0x2f22566c44707d6) (w 0x20a4223840311b2 0x19a2223cb930f66 0x14ca5c9c6db08c2 0x2f26478870b17ce))) (q (q (w 0x2f2c29b8b930761 0x208441387250af2 0x23c4385882b0b36 0x132c261878314ae) (w 0x20ac29f8bc9098a 0x20c43be882d17c2 0x73c2b24725905e 0xfac22545818b02)) (q (w 0x1bb423a8a9b00ce 0x1bb23becacd076a 0x108c52f46ed876a 0x235c5f18bba9727) (w 0x208c1de88290a8e 0x11445664bbb8b36 0x1e1c38587010a66 0xef44198ad511e2))))) (q (q (q (q (w 0x14ca566c59b1046 0x1c2c2238bc988a2 0x2b3441288f1152a 0x111e2cd8823077a) (w 0x170c11f81f70521 0x1a0c416891b0b56 0x118c3c986d90efa 0x1824228846708c2)) (q (w 0x1d043af87010a66 0x23c43c385eb0e16 0x20844138ad5163a 0x20ac2bc859b1046) (w 0x1c8e24487228d07 0x15242eb85df1639 0x1a0c41284890e46 0x20c4419859b1046))) (q (q (w 0x2f1a223c4470e4a 0x1bb425c468388a2 0x20a4490877c8ddb 0x1e4c0c68b8e8efb) (w 0x40434185370efa 0x1bb423a848509c6 0x1c8c41287870e02 0x130c392859b1046)) (q (w 0x2662376c833088e 0x1bb23bec06708d6 0x17f42e046ed91f6 0x58c47886130e82) (w 0x11d45dd882d0b56 0x20945e3845115c2 0x12fc06787ed116a 0x130c2cd8823077a)))) (q (q (q (w 0x58e41984cf0f66 0x1b6c0f783b10acd 0x17b433d86690372 0x170c3098461047e) (w 0x1d043b88a570b82 0x16ac47887831236 0x209c41986ed105a 0x131426588071042)) (q (w 0x58c41585790b36 0x58e4188725088e 0xeac223c4051199 0x1bb6414877d00ce) (w 0x1d22392c40f12dd 0xb6415e43b5876a 0x1df60cd87d08e93 0x29ba466c5df0bb5))) (q (q (w 0x1a6c157491b8846 0x29be33d87588d37 0x1704566ca810a71 0x15dc5eb8451163b) (w 0x2e3e1de8bb90aea 0x26e42ca8abb1495 0x2b4457487650e62 0x166c41088270a7e)) (q (w 0x1cfa3b2c82d0b56 0xefc38b844f0cc6 0x2c9c20484510a72 0x58c27f882509f2) (w 0x20aa39fc59b1046 0x15343b285ab171e 0x166c411873f105a 0x58c27f850b0a0e)))))) (q (q (q (q (q (w 0x2e74596473f905e 0x2c5b6854b1497 0x13cc09383bf089e 0x442ba4b8f8812) (w 0x1d9441583bd097e 0x1cfc2618b8f0a9a 0x1f44285850709f2 0x20cc27f88250a1e)) (q (w 0x20bc2cd882302c6 0x2fc3b18aa88e7f 0x1fb41df8a6d0016 0x130c2788101024a) (w 0x1f4427c8b550912 0x1cfc2cd88230a1e 0x58c41984ff104a 0x2e7624f848a8e7f))) (q (q (w 0x14e25ddcbdf0ad9 0x11445544b199632 0x2f5e54085c69797 0x2ee25efc4670a36) (w 0x23c43a085c10aee 0x63455e87ec97c3 0x2e3e5e08b8e97c7 0x255a3b2c7651055)) (q (w 0x2e3c27981250dda 0x16ac5f046ed8812 0x13e4376882d0a9a 0x1cfc28787d10a5e) (w 0x208c0b184ff104a 0x1bb43b288330b36 0x1cfc27c859b1046 0x13fc412850b0a0e)))) (q (q (q (w 0x58c419850f0fa2 0x111454246ed905e 0x11ac1d5848709de 0x1c44ab476588d2) (w 0xefc226495780ce 0x166c411873f12ae 0x20a43b28792971f 0x1bb439f8bbf0f66)) (q (w 0x13fc412859b1046 0x1bb60b184f91066 0x2e3a3b2c18117c5 0x1cfc4ab87650dda) (w 0x13fc412850f0fa2 0x166c41181631066 0x166e2bc85c682c7 0xbf2376c0c51541))) (q (q (w 0x254429a473f8d56 0x1a842e347658a1e 0x119c5e7851a92a3 0x11ec17782ae92af) (w 0x1a642a085cd0b9e 0x2ca431786270e3a 0xbbe2f08630855f 0x88a23dc06b02f9)) (q (w 0x16321f9c59507e6 0xd3a34cc3e50412 0x2a8609384f116fe 0x2ca25bfc0d702f1) (w 0x12a5c7c5ed0bd6 0x160c1574bbf884e 0xd7c1ae835b0b0a 0x184c303860311c6))))) (q (q (q (q (w 0x273c2f086171676 0x2344386897f0e16 0xb145a442af8e1e 0x16ac4c18b290cd6) (w 0x1854283850b0b06 0x185c303860311c6 0x25fc38589cf0bc2 0x2d2638788d10e1a)) (q (w 0x2f862c2831d0c11 0x2f8e23185830b8d 0x243a5f3c10f09c5 0x7042dc4be98a8e) (w 0x79c2a44beb8bf6 0x21025f6c22f0502 0x210a5f7c5790ae6 0x2fc62d485ab0b46))) (q (q (w 0x1bbc2e2843f07d6 0x84c1374bf39372 0x2fce574897117e6 0x210a5fac5db1089) (w 0x15e44234bf7845e 0x211c26787b497f3 0x171c1f28bee97f7 0x26e40cf884709ae)) (q (w 0x5e40c085390e22 0x127c261800d147e 0x3c00584c1097e 0xa2c038883908ba) (w 0x1f4a5f7c0630f2a 0x20d429c81230326 0x2fcc3a5837712b6 0xa2c22e85790b8e)))) (q (q (q (w 0x12fc2618849108e 0x18c3ca800f0016 0x13c51f80711072 0x268407a4a3f97de) (w 0x16340de832b0722 0x15cc34c83e509ae 0x2fbc0b98a3f1082 0x3c26084bf093e)) (q (w 0x1a66005800d0006 0x130426183ad1315 0xd4a4d0c521097a 0x1bc40e4a3f845e) (w 0x133c42346998d32 0x2fce2678ad497df 0x2ff63e981251075 0x20745ffc0110501))) (q (q (w 0xa02600c2850516 0x113c41c4c038532 0x2122602c3eb07ea 0xd6c30c4c0789fe) (w 0xefc276844e9813 0x127c48c4c0b94da 0x303653683bf097e 0x2fc62d58bf717e1)) (q (w 0x2fde06c81a102f9 0x2ff2607c6990f2a 0x2ca25fec50f09fe 0x1ed2608c5830b0a) (w 0x6e40cf862b015a 0x171c600828f02fa 0xf424e82d31822 0x4ec09c8617048a))))))))) (q (q (q (q (q (q (q (q (w 0x20d43e9835b1722 0x202441b8129024a 0x211c0808699107a 0x1c444dc87170cae) (w 0x2ff429b870d12fe 0xf660784671092 0x2a416485cb0561 0xd6c1a081390c2e)) (q (w 0x210c00a8c04848b 0x84c1228835045e 0xa3c40e828104fe 0x20f4142828b051a) (w 0x1c5c31b86570d32 0x138c272870d12fe 0x258c080803d1076 0x303c23385370e16))) (q (q (w 0x3042122c84917fa 0x2d2c1ae884508ee 0x15e45c788410c2e 0x17142e385a90b06) (w 0x210c41e8809106e 0x9142e3858514aa 0x25fc38889b9108e 0x138c27283eb0e1a)) (q (w 0x258c080803d1076 0x303c23385370e16 0x5f201ec84917fa 0xac60cd824581b2) (w 0xf634c803d0fa6 0xf44ff80d91819 0x1ed201ec699107e 0x6040be81950196)))) (q (q (q (w 0xf634c8c0f007a 0xb262ef85e117e9 0xf4169c0d902fd 0x454316403d8d32) (w 0x45c31543418222 0xb641a945cb8226 0x49c1a8469986a2 0x2fd62808ab49723)) (q (w 0xd425fec0650501 0x151c5a64c01845e 0x303e00a8282980b 0x27de14089f70505) (w 0x1fba609c1dd0add 0x10842074c15807a 0x14d44b284e0881f 0x306615c834c982f))) (q (q (w 0x17ca60dc995087d 0xf6438745f394de 0x6e00d81950a72 0x1fba1ecc83f038d) (w 0xdbc1ec4a6f8316 0x17f43094c1d86e2 0x308600784be983f 0x1db45524c2382fa)) (q (w 0x7760ee827c8edb 0x30961b3836507b1 0xd341aa8b3d1691 0x21142f085cf0542) (w 0x202441b853d0a8e 0x234438589cf107a 0x309e4ad874b0e1e 0x4a441c876f0fdd))))) (q (q (q (q (w 0x404559883b0812 0x258c37483eb0c36 0x20ec09387d28edf 0x1c2c29b84ff0a1e) (w 0x9f23b7c61b0ede 0x2074614c27f001a 0xf62615c2850516 0x5aa616c3290656)) (q (w 0x28ca617c1090a4e 0x263c109821d0506 0x297453680bf0016 0x200c18c84ed0202) (w 0x289420188d9145a 0x28d429189b1126a 0x1d8c4ac498f944e 0x200c40289e50a1e))) (q (q (w 0xefc536800b0322 0x263c3f881270f9a 0x100c46c8a2d09da 0x148c4d88935144a) (w 0x1dac05f8708931f 0xa842ef89e314da 0x263c40085dd0bae 0x289c30d85610a92)) (q (w 0x28b4401831909da 0x24d4512840311b2 0x176a384c5231362 0x15dc25486090c72) (w 0x15d42b989190a9a 0xef405f8a5d0016 0xc6438487fd1562 0x13b446c8803145a)))) (q (q (q (w 0x26c430d8a270806 0x130c2918935144a 0x168c1098a3c8c73 0xeac2a685770856) (w 0x15d42b9878f1466 0x1cc2448483128a 0x2bc4005800d00ce 0x25bc1de844f009e)) (q (w 0x24d451289b10c36 0x263e0c987cc8e13 0x2f72519ca551009 0x2be251ec4c114c2) (w 0x26c449a83ab0906 0x18e406e8a2e94c3 0x12e446084f10c73 0x289451e8a61088a))) (q (q (w 0x24d44d883ab0906 0x1116512846908d6 0xd6c3598a1314a1 0xefc033844888d7) (w 0xefc033844c947b 0xeac25384f094c3 0x12e431c84c095f3 0x2f761de87fc8c73)) (q (w 0x2982618c3bf1449 0x234a222ca25088a 0x2bc451248d388ce 0x28bc18c88d29867) (w 0x2014222878f01ba 0x200c26084c3146a 0x26c425c88d9145a 0x12e42018c328973)))))) (q (q (q (q (q (w 0x294225cc935144a 0x12e2469c4671322 0x170225cca25077e 0x27942bc85cd13aa) (w 0x26b423385ab1006 0x12e423a84891002 0x11143c78935146a 0x26f45454445900a)) (q (w 0x167c2d3824f1862 0x24d451284890a96 0x11145138af1144e 0x1712127c561144a) (w 0x15345dd44458b52 0x1ff41de89b1144e 0x24d42448a25049e 0x264600884be8973))) (q (q (w 0x28bc3b583190e7d 0x28b405f80dd0c06 0x2364558880313ca 0x7244c884c30972) (w 0x15342b685750aee 0xef44d8861b1002 0x100c513824f0ffa 0x246225cca25126a)) (q (w 0x18e427884a70016 0x12e424488b51562 0x1ff41de89351362 0x1ff225cca25049e) (w 0x148c25c824f0e12 0x12e6347826e849f 0x18e652a821d1249 0x2be2384c073089d)))) (q (q (q (w 0xe3c140473f94d2 0x1a944f782f8924b 0x9fc1098a0d0d72 0x12fa49ac2ab071e) (w 0x36412749ad973a 0x13cc2508bae9363 0x28961ed8a0d89ee 0x17742eb82dd0579)) (q (w 0x103e207844c944f 0x2e6c25f4a2d94e6 0x29b45398a2f889a 0x67c26b4a35877e) (w 0x16be2d7861495f3 0x93c0378245049d 0x2ebe24485dc9737 0x12242eb82dd0bb9))) (q (q (w 0x30c415e85dc9863 0x24d44fe4c318912 0x24940e48a5d0912 0x21340808b9b0c36) (w 0x1bc06c817f0252 0x24d6290824f140e 0x26fe50089ef137d 0x249250fc4cf143d)) (q (w 0x2e6c127817303c6 0x24ea5cdc93513fe 0x24d44ff8b9b00de 0x7941854935849e) (w 0x93c03a82d29737 0x13b45394c33926a 0x30cc4d883bf14da 0x28d2539c24f126a))))) (q (q (q (q (w 0x17ea51ac07501b2 0x220451a44a98952 0x93c28f893514e6 0x364521817c926b) (w 0x127c25f4a43849e 0x1662539c3bf14da 0x1c44e24c338a7a 0xaac18689fe986b)) (q (w 0x3640bc4c378542 0x186c4fc826e9873 0x169c5e1859e93f3 0x15dc4dc8a209787) (w 0x152c2e985730eaa 0x87453e85a70a7a 0x148449a88230426 0xa2c4fc4c3b93fa))) (q (q (w 0x30dc5ca803d1876 0x11d4276848913fa 0x34007879b0982 0x4a40bb884d00c6) (w 0x13c521824f0202 0x5de29089351046 0x93a4fcc3e50ae5 0x5de005817702f2)) (q (w 0x5da521c32d0721 0x93c0be824f00e2 0x30ee1d6856882ef 0x28962278a250895) (w 0x5da61ec3b90755 0xc2a0bbc24f01b2 0x2a0429d4c3f871a 0x25cc606453b94aa)))) (q (q (q (w 0x25ce0bb824f02e2 0x1e5a620c50f08d5 0x302c4b94c438516 0x5c60bb824f02e2) (w 0x93c0b889b102fd 0x25ce18c8a1e82e3 0x2f924d8c6710c4d 0x1d442e84a1f8726)) (q (w 0x302e347826c97cb 0x223a622c2ab05f1 0x311e2ac855b1772 0xef452c8a2f1561) (w 0x127c2588918945f 0xe642a889de9893 0x312e1de857293bf 0x12fa626c52110e5))) (q (q (w 0x15021efc3e507be 0xf0c5234c4f83a2 0x29fc0e481d1002e 0x168a628c93502e2) (w 0x1c82535c3c314d6 0x30fc0bb47218e62 0x29f4620887c987f 0x3106290893514fe)) (q (w 0x12242a589351786 0x213461f81e914ba 0x29742768a070a42 0x1f640948101187e) (w 0x281c0bf81250a42 0x288a61fc24f02e2 0x186c50089ef13ce 0x21344fe82ab02ee))))))) (q (q (q (q (q (q (w 0x279e0b88a470986 0xa2c233871f1401 0x30c429e81a10f36 0x245238c5113ce) (w 0x5dc26084bd0786 0x30fc4ff893514fe 0x93c0bf8a070252 0x2f0a38fc1710a42)) (q (w 0x1f6462084890a96 0x1c7c2768101024a 0x5fc0948521109a 0x24d40b88a07049e) (w 0x29ac53e49e78ac2 0x9b42d48213043a 0x1a9c4dc89710b8a 0xa2c2338c5105f2))) (q (q (w 0x68426b879b07ce 0x5dc30d89ef033e 0xaac241893514fe 0x213438f848913fa) (w 0x27fc50381290a42 0x279c5238b6d187e 0x3640b8824f02fe 0x14843ec4171849e)) (q (w 0x5dc127835b0336 0x173c2f08a008d4f 0x186c19d86b9139a 0x1a9c49a8a7f043a) (w 0x1a9c0068c368d4f 0x93c0bb817102ea 0x174a353ca470a7e 0x1d4435cc5991396)))) (q (q (q (w 0x14fc50786870e62 0x1a1c1098b708d0f 0x5c40b9804f13fe 0x24d453f824f02ee) (w 0x2802343ca0713fa 0xe0c185471f97b6 0x1a1c0b98351001a 0x5d450186a71482)) (q (w 0x291c0b88177049e 0x181c500438393fa 0x13e4261871f0c1a 0xc2c27984bf061e) (w 0x16540e483eb001e 0xe0c10982730b32 0x1a3c39a875f0ee2 0x174c3ab8755139e))) (q (q (w 0x5cc027861b0d0e 0x2cc423a893514fe 0x5c40bb824f02ea 0x1a9c5208a470a7e) (w 0xe0e5038a0313fa 0x29041c182a10dcd 0x5cc49a89fd0d4e 0x280c127817702e2)) (q (w 0x2aac27943838b1e 0x1a2446889be8d0f 0x27fc2618689941e 0x34007830d097e) (w 0x13c15083530426 0x291c49a8a7f02e6 0x2cc42448a0313fa 0x5c40bb824f02ea))))) (q (q (q (q (w 0x1a244ff46a7940e 0x291c49a8a7f009e 0x2cc42448a0313fa 0x5c40bb824f02ea) (w 0x2802344c4c3140e 0x1a24185830f13d2 0x3400784bf0986 0x280c4fe84750426)) (q (w 0x93c0ba8b310912 0x1a9c503817102ee 0x1dc450c86148d13 0x11d42f085d1139e) (w 0x1a9c501854b13fa 0x29f4344835106aa 0x5d459884890706 0x5dc0b88173140e))) (q (q (w 0x9642dc4383849e 0xe0e1c18a008d13 0x74415589ef0d45 0x24d453f81770c36) (w 0x1a9e0068b948d47 0x27fc50085e10d45 0x280c1c18a410d4e 0x12244fe8475148e)) (q (w 0x5dc12781751662 0x1bd21c1ca0702e2 0x3c2ba46a38986 0xee439f46f5801a) (w 0x2be238fc4c1097a 0x34241857307be 0x313438f8b6d001e 0x5d41c18a0702e6)))) (q (q (q (w 0x5d60bb824f02e2 0xed20bbc3df0b15 0x5d21c1c39f128a 0x5c6127817100e2) (w 0x18520bac0130ae9 0xd5c19d424f93b6 0x27e21dac3750546 0x19cc0eb43b7876e)) (q (w 0x4e239fc6230e3f 0x173a3abc10b015a 0x10942d349358a7e 0x17c3c744258b42) (w 0x1543cd49bf80b2 0x1e6a4dfc9bf0fea 0x117c2e349cb88b6 0x279e22d8b1c93b7))) (q (q (w 0x27a61bf837b0fdd 0x14e24f7c05f11dd 0x25a4fcc45b1836 0x29140b149fd808e) (w 0x280624485d693ff 0x21343fa81070fb1 0x281e28785349407 0xd42507c45b087d)) (q (w 0x1a2621285a10d12 0x139250cca3b0c39 0x23de30d850111ee 0x88e111862b0cfd) (w 0x71a511c2990f4d 0xa543304a3b912e 0x290642981c68cc3 0x32c522c06f02f9)))))) (q (q (q (q (q (w 0x25864b087ee948f 0x10fa535c37b1641 0x186c27286d18da2 0xd9c1bd8b3494fb) (w 0xde441a4a7f984a 0x27a447f4af986fa 0x16a45b388da91ff 0xd342d18475057e)) (q (w 0x258c4dc822d09c6 0xfd43858711105a 0x64c53e853707d6 0x1f4422d87930a0a) (w 0x208c0278063104a 0x5f408081290246 0x20c44198179142a 0x186c52380cb166a))) (q (q (w 0x236c5238a6a91b7 0x258246dc03d06f6 0x8a46144a7d95f2 0x2c863fd81c7163b) (w 0x2c841be8b1d1859 0xe3446d88ff14fa 0xca4195838b070a 0x128424548db864a)) (q (w 0x1fec0e34b1d89d6 0x27ae4f5860496cf 0xaec40089ab13ca 0x181260dc8030542) (w 0x1764400424f849e 0xd5412785df13ca 0x20142d58c1b069a 0x306e40185790ffe)))) (q (q (q (w 0x30de2ec84a3127d 0x1d3e2e7874f17b5 0x15d246ec8dd0c0d 0x151c2b74c3f8a8e) (w 0xb7e16f834c9883 0x816102820104f9 0x15920cec19d1649 0x9c07b4c4d918a)) (q (w 0x8a451b8350804f 0xb7e16b82de98a3 0x314e27f85010fd1 0x1c2c0ce8acb0a6d) (w 0x2b2e30d84e312c6 0x186c28d89cb0a71 0x1f440c887b298ab 0x1edc0c887d498af))) (q (q (w 0x316e2678bf498b3 0x31763f384cf0f59 0x317e44484cf0f79 0x20943e88c5b0f65) (w 0x11744c54c5b9062 0x133c42d4c618c36 0x319623388de98c7 0xf0c18685d50ae9)) (q (w 0x36c5cb81e91626 0x31a60ca8c6498cf 0x20c43d987931056 0x2154634879698d7) (w 0xddc636c7b710b6 0x236c187861b18d6 0xe340be806f00c6 0xf62633c0db18ce))))) (q (q (q (q (w 0xf2637ca4106ea 0x215a638c37518ce 0x107c1f58b4b07e6 0x16e430c8361007e) (w 0x19ec2a184110a16 0x6e4362867d0cd6 0xa3433386650c4e 0x160c42c8c1112ae)) (q (w 0x2f842f685e10bd6 0x25fc46889e30c12 0x1c44386870f1382 0x119c49788550e16) (w 0x186c267885d18ca 0x214442589c9061e 0x216c46d87b71016 0x319c638883506f6))) (q (q (w 0x18bc38e8542807f 0x107e1fa843c87e7 0xfa639c3f5087d 0x31c446d87b7032a) (w 0x1a60348244807f 0x29ac01f87970342 0xfe6338c71106a 0x319e52e80151359)) (q (w 0x31c6186834b0505 0x31d627b8a690819 0x1ae64e089cf0d71 0x11d42cc87530ba5) (w 0x13e427984f107d6 0x14fc35c870b0a6e 0x1bc0bf46b98c36 0x31de094875381b2)))) (q (q (q (w 0x91263cc1e30619 0x31f61c68c7b80de 0x26b600789ad1661 0x4a41a84c7f8252) (w 0x20941bd883a9903 0x1f6c287888a9907 0x293443c4c8598a6 0x32262f088a8990f)) (q (w 0x322e3d585e10f4d 0x31aa46ec61b11b9 0x1754396803d06f6 0x127c24584d714f2) (w 0x186c1a684c1097e 0x18c63e88db061e 0x4a40be800d001e 0xfc1c680d902f2))) (q (q (w 0x316e62b8c5a991b 0xc3423a803d06f6 0x236c646834b0982 0x5f4006800f18fa) (w 0x5e409181290202 0xfe01f838d01b2 0x20bc177c50505dd 0x32363e888331062)) (q (w 0x211201fc385007d 0x1f4c423884905de 0x2102177cc8d06f6 0x10b40264c8d8a7e) (w 0x23fa647c08d012a 0xd9453f4c91807e 0x3640bc88fe94ff 0xdec3ca4c9391fe)))))))) (q (q (q (q (q (q (q (w 0xdec4114c958f26 0x27b407a4c979072 0x32c01289ed81fa 0x18c446682ee9933) (w 0x1ecc23a8319099e 0x20cc4188c9918b6 0x29fc01e837b18a6 0x32441aa834706ca)) (q (w 0x4a464181230202 0x325a177c8ff1926 0x20ac228845b186a 0x2f845c785790b8a) (w 0x26e44688be30c12 0x237429a87110e1e 0x186c0c88319099e 0x201c410882711fe))) (q (q (w 0xba42ed463186f6 0xabc05e89af105e 0x14dc26184ab08ea 0x119c07e80f51596) (w 0x32540018c970326 0x32c0ce817d142a 0x20cc41886310f66 0x209c41088070fa2)) (q (w 0xa1401e837b18a6 0x4a464182ef0722 0x324464981010246 0x31ec177c61b11fe) (w 0x3d416d834c8c63 0x27b2466c00704ea 0x940ed82810016 0xe441b28c2514ff)))) (q (q (q (w 0x13146134acb85de 0x16a411785a11082 0x171442185791822 0x1c444dc8a550b8e) (w 0x1e5416184670a6e 0x2b2c14282990cc2 0x211c42481870a1e 0x1f4c3da87ef11b6)) (q (w 0x20fc41b8809107a 0x2b2e31882ef0c36 0x79c49c800f0505 0x15dc2bc892b0ffa) (w 0x26e452a85c70ffe 0x64c23385370e22 0x1e3c40188050a1e 0x97c19782850532))) (q (q (w 0xd9453f8b66984b 0x236c612839106ce 0x2b2c1be87cd0f5e 0x29fe177861b0c62) (w 0x5ea565c5770add 0xdf43d7812300de 0x309653f82ef0f6a 0xf62613c06f05dd)) (q (w 0xb6c629cb6706fa 0xd34005800301ea 0xe4413b8293052a 0x29fc1778c2706d2) (w 0x233213bcc2511b6 0x177c3bf48cd8022 0x1ffc17585ab14aa 0x2334141892b0696))))) (q (q (q (q (w 0x1fdc23384ff016a 0xcbc402878f16ce 0xbae093828504be 0x8bc4dc8a551085) (w 0x233429b82830e22 0xf640c6846709fe 0xdf43ca883b1092 0x9dc30d812705d6)) (q (w 0xa541498299050a 0x236c53f83690722 0x12a175c2ef184a 0xbac0a881550862) (w 0xa5462980b50532 0x236c1b483910526 0xbae53f8c2505de 0x9dc175812302f5))) (q (q (w 0x177c4cd427794fe 0x1dfe2d4898c85d7 0x16542e0853d1595 0x1c4442089c11372) (w 0x24bc2338c650e16 0x16ac03684cf0f2a 0x210c41c8849108e 0x233630d837d0316)) (q (w 0x133c0c889e511b9 0x266e40187cd1002 0x1ffa3bfc77f0ffd 0x1dbc1a84a7f8b56) (w 0x16ac421822f131a 0x133c23389570b52 0x211c42487950316 0x186c1c882850532)))) (q (q (q (w 0x2b2e1be827705de 0x20ea612c3650716 0xb2423a84eb156a 0xb2608084f911ba) (w 0x19439b895b18a9 0x14f45f6859500e6 0x2a8441d44eb8426 0x143c27f89cf0fa6)) (q (w 0x178430388dd0ebe 0xb2427585d9108a 0x62c26788430b56 0xd3c6148849045e) (w 0xb5c1718847184a 0xbbc1b28acb061e 0x2102164c37d04ee 0x3c22d857311be))) (q (q (w 0xa04109822f119a 0x80410682050316 0x37c30d832d108e 0x9dc177830f06fa) (w 0x8bc61448cd8592 0x2944612c8431597 0x143c29a870d12fe 0x211c3e9818b099e)) (q (w 0x23341c8835506d2 0xdf413b82ef0c36 0x314a466c37d1092 0xb244668293052a) (w 0x255a164c63105de 0x2e3a466c4cf032a 0x23445f1860717c2 0x24bc388870f1372)))))) (q (q (q (q (q (w 0x200c18c84cf119a 0xa1414c878f100a 0x1fbc13b82ef0c36 0xb243fc87f30fd6) (w 0x79c1404c278c62 0x13ac3fe86f518ab 0x133c30d819518ca 0x1652275c22f0ffe)) (q (w 0x26ac2bc85650e42 0x7240f385d90ffa 0x1e3c032828117da 0x8bc3ff85ab09d6) (w 0xb5c17182df0426 0x201440183650722 0x1c860ed8bfc85bf 0x9fa62dc22916ce))) (q (q (w 0x81262dcc5b00ca 0xd541c88b2109d6 0x6e433d850b0c32 0x160c60888cd051a) (w 0x2f8430485eb0bda 0x1c3c4bf88d10c0e 0x316c3c7892f0e1a 0x201418c84cf05be)) (q (w 0x9dc177861b1006 0x1fe43f987eb0fde 0x9de61386310592 0xa5c0ed806504f5) (w 0x29543bf85c485bf 0x13ae0058bfe85df 0x18c60dd81c11641 0x944614477f84aa)))) (q (q (q (w 0x1b5a128c2bb069a 0x8fc0fb82cd082e 0x170c30a86130b82 0x7e1ea801e8daf) (w 0xf56237839f08e1 0x2eb4237c45b0a6d 0x8d41024471954a 0x15e42e142058376)) (q (w 0x2ffe1fa87f6975b 0x13c2613c3f509c9 0x16ac3a34c5b824e 0x31961f2858c8e8f) (w 0x8742ca4c91841a 0x325e27f87f69927 0x326e1f283dd11ad 0x176415c81e70461))) (q (q (w 0xa240618628993b 0x9b417e82f9050e 0x18143b5868f0d56 0x8c447f8319065e) (w 0x7a40f387ef0fda 0x84c0e487f90fd6 0x3ec3d7476b9006 0x17240038bbb0ed6)) (q (w 0x177c16188d70aee 0xb8c3fd801105d2 0xf0c2ba81c1193a 0x128c2fd40fb8a8e) (w 0x8b436684a38bb2 0x15d410180fb16ce 0x3ee1e188d70a8e 0xaf2366c6cd0ae9))))) (q (q (q (q (w 0x1dae0e081e50efe 0x1b362a383c30d99 0x89c18983171361 0x9b413882f90062) (w 0x170c3a6868f0d56 0x1bd4048878f0516 0xcbc15d87ef11fe 0xa843b587ed0d9a)) (q (w 0xf8c1f485fb0bb2 0x1fac401858d0742 0x7242bb858f0ff2 0xf0c46b85750406) (w 0x95411b81c10b52 0x168421285b904b6 0x112a07dc54701f6 0x242c57446cd80da))) (q (q (w 0x236c07c474d8a7e 0x242e1f1858c8ed7 0xdd4197803d14f9 0x32761fa88ac9363) (w 0xc1a64fc7410b81 0x133c4014ca18582 0xc2a652c7af1947 0x31f406d8ca783c6)) (q (w 0x31f64d88379194a 0x31f43d984cf1061 0x341854c7d86ee 0x67c0668ca982fa) (w 0x32b646d881d1957 0x236c01e80cd194d 0xddc1ba8c7d195a 0x1f342338b84995b)))) (q (q (q (w 0x6040d481a50f1e 0x19841b88390970b 0x129416d89af16ce 0x1c9c4ad8b850ed6) (w 0x7943fe85790ace 0xc2c1d681c903b2 0x35425e8309097e 0x267c3fd88051006)) (q (w 0x31f446d8cad12c2 0xcbc261861b06f2 0x1dae06a830a8e4f 0x3543c2496183fe) (w 0x130c63ec3250f0b 0xdc41b78b66995b 0x32c607d8800995f 0x32ce10482030501))) (q (q (w 0x32120c1c1831755 0x18225d5c4f909e2 0x118c2dd8b8f062e 0x32d629986170c32) (w 0x20e265bc8d901fd 0xa741ec4cb988b6 0x10ac2d143d98536 0x32f602f88389977)) (q (w 0x32fe36c805b0c59 0x30b2164c2c915f1 0x7cc00f4af9864a 0x7ce2938b0a803f) (w 0x29f20cec0cb0339 0x37463c4b0b80de 0x2c0e2948b02985b 0x279a499c5271265))))))) (q (q (q (q (q (q (w 0x6cc4ef49e78a42 0x2b9e4d98ae693bf 0x1b82524c3971491 0x6544b946e1872a) (w 0x88e0d7822292e7 0x326263cc00b1661 0x14845d44c99837a 0x2ca62aa8b289753)) (q (w 0x2e3a608c5531821 0x119400d4b8f8aaa 0x11962a986de8037 0x24ca36fc17118d5) (w 0x1484507493386f2 0x11be290846e941f 0x2cda4fcc52113f1 0x149454c4b378a42))) (q (q (w 0x28b603a8a2c9533 0x11c200dc4cd0035 0x67c5c244718a42 0x18943218060970b) (w 0x33060c387e898d7 0x1592661c4f909e1 0x10245124cc58a7e 0x1d9630d8764944b)) (q (w 0x331e43e845d0f55 0x33263c6845d0fb1 0x332e393835b0ec9 0x33361918321038d) (w 0x333e02781c90501 0x15641d3855d1645 0xc8c1908b3499a3 0x334e005830a966b)))) (q (q (q (w 0x163266ac97f14a1 0x24ba66bc56f0e5a 0x15dc304876912b6 0x268c3c788030f5e) (w 0x236c007806500de 0xde430d830b061e 0x2c14089b10e4e 0x334c14049a38502)) (q (w 0x1ebc63487fc99b3 0x194037878f1006 0x236c18783790c36 0x26c44d1828119b2) (w 0x18fc356831e9347 0x336e213804c99b3 0x238c5a482cf176d 0x22ca5a4c70f11a2))) (q (q (w 0x268a5dbc8a70af2 0x31324d1c9b103c6 0x16ac2d9870b1692 0xd6c2878ccb0a6a) (w 0x31362bc87270c36 0x1ac66ec0d702f9 0x116c23388230f26 0x14d4299818119bf)) (q (w 0x267c4d887270c36 0x33861bb89a3065e 0x13fc3e881991049 0x3340bc41998a1e) (w 0x209436f819b024a 0x143c27f81990fa2 0x18243b4895b19c2 0x26c439385610af2))))) (q (q (q (q (w 0x268c418832f133e 0x4945bf40cd86ee 0x13fc3e888250336 0x66c1c84b7f8a1e) (w 0x15bc2ec87d10602 0x18642a3835506b6 0x177c2f08b8f105e 0x181c2bb85850b06)) (q (w 0x1c3c4bf88d10c12 0x201c3938ce10e1a 0x33441588311042 0x268c197899f16fe) (w 0xfca671c3771362 0x2704468859517c2 0x24a672c70b0e1e 0x116c022882300d6))) (q (q (w 0x24bc299879308a2 0x236c59a87b319ca 0xd5419983590722 0x186c59d8a511282) (w 0x209c40389b10e4e 0x66c1bb85ab1062 0xcce19789a3133e 0x114422d8c351045)) (q (w 0x1dec4ad8533186b 0x20ac393861b0666 0x268c197899f16fe 0x1e4a199c3771362) (w 0x332c0c98c57033a 0x20b42d583330fa2 0x334197899f19c6 0x4f2066c9a306ee)))) (q (q (q (w 0x20ca03dc0e900f6 0x3361bb89a3019a 0x168209ec6d50615 0x19cc0e943338462) (w 0x16cc626863f03a7 0x1ecc665831d0636 0x6040cd819f0fa2 0x2084413880706ea)) (q (w 0xcbc4cf80cd1066 0x1b561bb89a31062 0x2d2431f81d30ac9 0x209c40383750e4e) (w 0x16cc41885791042 0x185c167870b118a 0x16ac670870d12fe 0x20ac36a839106aa))) (q (q (w 0x267c419830f16fe 0xddc4d889a3065e 0x2f8c36741d3819a 0x74c0f881f70aca) (w 0x25fc5ed86170bd6 0x1c4438688c51372 0x16c42d58ce10e16 0x20cc5bf8821104e)) (q (w 0x15e44d8832f133e 0x1b541c883551062 0xc3c4d183771056 0x95c02641d3819a) (w 0x5ec0498427028e 0x208c3c9806b0896 0x2bec228845b08ce 0x15e436a839103a6)))))) (q (q (q (q (w 0x20c4393861b1056 0x20cc066830f16fe 0x26c44d1832f133e 0xeb400d404d86ee) (w 0x1ab45f48291063e 0x18fc41783c50d26 0x7dc16785e1171e 0x16cc41685c70c06)) (q (w 0x20a41ba8afb0b56 0x20c44108827100e 0x1c3c46887111372 0x2dfc0268c350a66) (w 0x33430d89b11066 0x268c1bb832f133e 0x1df41c8401b8e4e 0x17fc30b835506b6))) (q (q (w 0x14cc386897f0036 0x20cc5bf804d186a 0x267c41880cd061e 0xddc197861b1346) (w 0x8c200dc9b10e4e 0x173c41789930492 0xb34313866b0a82 0x16cc30b882d0662)) (q (w 0x209c403832f14aa 0x17142d4856106ee 0x17fc419801b050a 0x25fc38589cf06ee) (w 0x14cc38889b90e1a 0x1362c287270c36 0x1343038b8f1065 0x208440385850b06)))) (w 0x171438788d106ee 0x186c29987111372 0x13600d82850e4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(13,11811676219),(15,1188999232510689289),(19,7969898751338826875028),(29,129660024460957366941220875),(30,12215115830),(31,12416442431),(38,571980890887583917753984606267),(52,96218006151313),(61,3167086949730206889318536343312767618132377617),(112,3189376806225323373304488776745499767196491790),(125,1094503917570736158),(158,56221839838153782199836718),(177,95663820357678),(184,95),(186,127008760971415),(187,15638249622),(193,708130114515642441191771029529),(199,3122240455364105195389349438561857214248787978),(204,6420183089714658254894),(206,10671562897),(220,14905419600110310195234),(234,1324114368627277863),(235,1324114369164148775),(238,1040428282691272873),(249,12765561280205473407007),(254,127243279689435022388150280),(258,1053944579802652841),(259,932342440987377806),(271,264949393987766175309473579026),(273,19949416053143706691321866),(274,10994736874783114616842),(275,10994736881380184383498),(290,10738720910),(291,128452353101016640017219596),(295,37783396497499936803749944),(296,8965959893570219778218),(315,102816552321087),(343,480499473734255568198226914068165044748317),(344,10671595662),(345,11289920815357093109778),(356,100066296061983),(361,10671571086),(362,127243722429311588778786836),(367,96218677321873),(371,16443408573),(373,133602609111123),(375,7464426918443425148690825950396446),(403,12282306713),(409,8707921672960638042284),(416,15089733922307694649371),(448,14610105065043950682142),(449,1053962173465305238),(462,14794739153262386675778),(472,179225630408775),(473,179227241021511),(474,11585118260682304167978),(475,1040450824827379878),(490,14027440272),(492,819754100107386934),(495,15638012054),(505,282281160255261575416230772770),(510,12175256455500821782538),(511,12175328513094859710474),(512,12175328519691929477130),(519,8634058125027915120782),(527,100949253964441708053258310),(530,129207784546474),(546,202326044966960),(547,1058459725644046478),(562,2454431560583041301546289728946210),(565,37782879880552540019073050),(567,193520221151264),(568,37782879907592281873006624),(569,14295900304),(573,932333094467453073),(575,1522266157712302098),(576,1522279351851835410),(593,133605830852786),(596,16443449524),(604,15975159617400802197518),(605,118761349890119),(629,11812593815),(652,14832844956),(653,1585318751786762257),(669,37782879880568485152423968),(672,194620672491619),(673,194621209362531),(674,194621209395299),(676,15705358563),(677,16242229475),(678,16242262243),(704,13208413748962376736809),(708,13282196222757367775272),(709,15638249672),(710,15638003880),(717,1657391190238691376),(727,14020088509751536091181),(730,500916249595990120877827675837286534676546),(732,15906472108),(741,14942272563556993196059),(760,13724918087124272185396),(761,511805285337479959051515661745160391819330),(762,921139219441970303187357958226),(763,16443654356),(764,16443654324),(765,16443408564),(782,28991799358),(783,1751936541212688394),(784,87421711761550),(785,1769950939722170378),(786,1787965338231652362),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,1823994135250616330),(790,1842008533760098314),(791,15089887040847405711394),(792,6899875013320668069918),(793,2941239),(794,3514655),(795,3547451),(796,309517351538778067464444305422),(799,14499591230488700059682),(800,3350797),(802,3514641),(803,3547409),(807,3514649),(808,3547417),(810,3514653),(811,3547421),(812,3383583),(816,125356406612143),(817,3547423),(818,14647165183078376472610),(819,14794739135668052885538),(820,14499591248083033849922),(821,3187043),(822,3186983),(823,16309330098),(824,3186987),(827,3350823),(828,133602609111139),(829,14942313105852063088706),(832,3350827),(833,14497210449),(834,3383599),(835,1058470171944501402),(836,1058470169796755610),(837,20334755902),(839,3547439),(843,3350841),(844,102816485294234),(845,14757656497436332810258),(846,1382641371768307722),(847,16443482301),(848,1661879945720954960),(849,10067058759),(850,3449143),(851,1089973376687194255),(853,3547447),(857,94905289007684416478355482),(858,3383611),(859,3468267142023601340442),(860,36390740160449585979688762501423775776),(863,1062978719844098255),(868,27808651491856696322809878),(869,13318999609771288756258),(870,936862535503962257),(872,12802463769505168965646),(873,94905288935628472513347613),(875,4237642504136466479389822913818292476390613026),(876,15052993570294320398402),(879,8486285983814104055854),(880,262473514573395310948597170186),(883,1053945129088696474),(884,3383631),(885,4612167955269932269616),(886,232749654376493142173167067150),(887,3481935),(888,3514703),(890,15503999119),(893,1612355193965133894),(894,2842911),(896,3514715),(898,2515266406971510306941989988876316),(900,113813011087535),(905,4612095889978104741919),(906,133605831188693),(908,1906742119637174596216205915406350),(911,1765467132646457383),(912,96768768680081),(913,133606435152079),(914,8634116677870720508108),(915,5973205051),(918,127008761258150),(919,1860046026913366058),(920,3416427),(922,3481963),(925,1058448728514674830),(927,252559717282669742849288978442),(931,4612167960768430080062),(932,103916332564659),(934,34760565381074805980643366),(935,309521584107551004197323767858),(936,3416435),(937,11745353882),(939,703177750965524787600633831443),(942,24361287742),(945,113812742193233),(946,37782916756028488824389661),(949,101167352037529),(950,109416789780675346681192522),(951,319899157859336450803496869196132342038545),(953,100617260703910),(954,3468267142023601274906),(959,8744598960287524306974),(960,4612208495364770857040),(961,28186492990),(962,118759605330073),(963,28723363902),(964,1094498966815826037),(1114,133605361385670),(1115,13429788191944845393964),(1116,1504246261309063238),(1117,183623744045126),(1118,196819561537603),(1119,196819561537571),(1120,125359158403281),(1121,91276186993368266130579473),(1122,3383655),(1123,2941231),(1124,126454038577241),(1125,1035911485299957849),(1126,4464598506277735440401),(1127,103366643826715),(1128,3449209),(1129,37782879880568483810115601),(1130,119311240405144),(1131,1094503917638443206),(1132,125358889861273),(1133,12416393279),(1134,36574286102347181608861728),(1135,36573806496004065898790937),(1136,36574286111354382004453408),(1137,1693419988130259032),(1138,8486484160886587252763),(1139,2892063),(1140,106691171848117653227094030),(1141,23287545918),(1142,19261014078),(1143,3468267126628559273998),(1144,27716730942),(1145,4464634540025644253246),(1146,3088695),(1147,27506014208585616442236954),(1148,3468402267056396288026),(1149,23690199102),(1150,423386748853665824),(1151,100067236364351),(1152,126453501706321),(1153,86871082934302),(1154,2028448957264014187371642338213922),(1155,4464634535077439062072),(1156,3481959),(1157,15638077608),(1158,1058466873409683663),(1159,1040456873416392902),(1160,4464634540575399854136),(1161,133605428519114),(1162,114363102445719),(1163,1026940026280878283),(1164,8412692695292820635790),(1165,1026942225236975816),(1166,133606435258599),(1167,4464575988281746374704),(1168,1026937277300465809),(1169,91277699689437103546294314),(1170,96218408820878),(1171,1094478076094898346),(1172,91579599102934788543299598),(1173,8670739917045080899614),(1174,101167351095319),(1175,1585318751786704913),(1176,1630361895557636173),(1177,10551947470165694996494),(1178,13651113095330943262770),(1179,91277847263391892245962766),(1180,127558852591791),(1181,100615985512590),(1182,133605831123094),(1183,16443408569),(1184,14020088512500382261301),(1185,1657391190573965353),(1186,14027399318),(1187,102266998014131),(1188,232747236229651964539936358414),(1189,1044962122311065775),(1190,103914385932346),(1191,125356742115481),(1192,3837346156280000675888),(1193,87971601793177),(1194,87971601784974),(1195,3984920106667969085457),(1196,36574286102342783025283097),(1197,3514721),(1198,10671571097),(1199,232760535631260920716745457686),(1200,828762948629766297),(1201,3383643),(1202,2892123),(1203,2842939),(1204,3416379),(1205,2580767),(1206,87421711761561),(1207,127007553347786),(1208,3481903),(1209,4464575987180556722193),(1210,11585361456711785209882),(1211,10588710352276196474902),(1212,2547999),(1213,13960339658),(1214,3468267135425726169102),(1215,3416445),(1216,98967925784622),(1217,14315123807345938333762),(1218,98967590600828),(1219,423388947876921376),(1220,13023680565607273906190),(1221,28413003748232164083499022),(1222,1062978718233223343),(1223,711654505246343185),(1224,14497136807),(1226,2892111),(1227,3416411),(1228,114363102470286),(1229,599210737339797347705049825305),(1230,14832607381),(1231,102266259619903),(1232,7748308094887884226574),(1234,1040432130981970062),(1235,1612355193964904486),(1236,8633787858466026315806),(1237,8929278060856559296542),(1238,133055537922191),(1239,116560246309013),(1240,12214329403),(1241,16309330130),(1242,102816619602090),(1243,977394931881607310),(1244,3481969),(1245,129206173802669),(1246,15906513068),(1247,927828394320977935),(1248,3383659),(1249,37783396492995787353686090),(1250,127007553347726),(1251,120960976576539),(1252,101717040799896),(1253,113259362000912),(1254,3449203),(1255,3383667),(1256,202317119225873),(1257,8486484158686758821927),(1258,3039601),(1259,1855549573910167608),(1260,102816753819802),(1261,1657381842778980369),(1262,247613398103517356855681761290),(1263,3652689537967054798858),(1264,6862832853051513225232),(1265,1693419988129865753),(1266,86869271273502),(1267,486445940266885152),(1268,100066161844271),(1269,36574286205938771480215602),(1270,55617229250801190030196872),(1271,28412671625756449282711574),(1272,1612380482799722594),(1273,114363102060686),(1274,13651153631026661179442),(1275,1053944579131490446),(1276,396360202884218894),(1277,837765196256469035),(1278,62871706577752443885592712),(1279,767575416430541658444316205106),(1280,134156727894235),(1281,7600896314770914394139),(1282,990912328639144095),(1283,12987070829527897997341),(1284,5829855740959857762334),(1285,66196326350660617758793871),(1286,8412701700842472407194),(1287,183623744045070),(1288,13208332681418425950255),(1289,3121467),(1290,113810192195734),(1291,1711436585663037469),(1292,3468267142023601340458),(1293,1058466322848465038),(1294,1589837195895308344),(1295,3689727159996663791687),(1296,202317119217681),(1297,1089968428347703312),(1298,8670996655768945770638),(1299,1094498968359354550),(1300,96218408665131),(1301,1058448728581857422),(1302,8634058125027579388063),(1303,1040456872140914830),(1304,13651108582383788974135),(1305,13577515265820595716126),(1306,125358218535071),(1307,103915594293390),(1308,96218677321870),(1309,1089970077414260850),(1310,114363102478481),(1311,1058448728716075162),(1312,837768498281513018),(1313,56826228947475102713512088),(1314,96218006151318),(1315,96218006151321),(1316,34458075586179676921987090),(1317,71032730817082912136446126),(1318,927808051544481870),(1319,202322018664528),(1320,1711436585058926652),(1321,133605361270938),(1322,1657393389530382384),(1323,3449191),(1324,127007486197902),(1325,14094229654),(1326,1720487),(1327,1026942225639637192),(1328,13960339601),(1329,936862535503962271),(1330,14496882838),(1331,14094508182),(1332,120410617782426),(1333,102266258841655),(1334,14094557334),(1335,819741997224173593),(1336,1914089222441615402),(1337,14295883926),(1338,2028404386284037923462673126932490),(1339,15503868054),(1340,1094477526070509718),(1341,102815948423322),(1342,102266796490815),(1343,1053929182612791326),(1344,3023201),(1345,133605361385622),(1346,125358017396889),(1347,3468267126628559306774),(1348,1094498968963555482),(1349,1058466322915647686),(1350,6715398548333900587023),(1351,1292584776276574240),(1352,1711498158918238300),(1353,37783396492988639521259576),(1354,423388948413792288),(1355,102816283861146),(1356,3948017612972844769342),(1357,562999986703908926),(1358,247615514018881117783834509330),(1359,8634067138824709456076),(1360,916142128071780891859564265587),(1361,7505387856700126030729720984199195),(1362,1630371791766306890),(1363,10551947470165694996502),(1364,26599319789814406535397398),(1365,129207784677578),(1366,86441664356061815668711446),(1367,936845490254913676),(1368,127007687565462),(1369,1558314196654440474),(1370,3394610785512663023642),(1371,32039412254177977467813898),(1372,1099011914909311159),(1373,202317388111945),(1374,986376289995956366),(1375,1855534729697886288),(1376,3246987288378746650656),(1377,133604757151925),(1378,202317388120143),(1379,12986931214640310984736),(1380,12987052815129656950809),(1381,129205167063215),(1382,1661879945452453920),(1383,28413114347620815381717014),(1384,27918057534),(1385,4612109405175033364509),(1386,562999987106463776),(1387,3468267141473241481242),(1388,25569247294),(1389,4612208495364099768382),(1390,6789122479188201341073),(1391,1855551773738893372),(1392,127008090243279),(1393,15571149026),(1394,127008761307302),(1395,133605831114962),(1396,28454928446),(1397,3468267139824309649430),(1398,113813011087511),(1399,1769682),(1400,14094557386),(1401,16443416786),(1402,129207784538314),(1403,14832804050),(1404,101716369547318),(1405,3984965145965730922576),(1406,15975159621249294188566),(1407,14094090329),(1408,12349530290),(1409,86441110967250403264249873),(1410,8966176092744169717970),(1411,129758144053323),(1412,94904034426425421198606367),(1413,837769597994262591),(1414,100953275606879944110112847),(1415,1058466873409683661),(1416,14497136663),(1417,15503868087),(1418,133604756594787),(1419,133603213631641),(1420,36574286156393677350109216),(1421,232760535631337505000222089233),(1422,133055739748507),(1423,1058470171944542317),(1424,56523923687580202316316702),(1425,8707921672962785788108),(1426,87971601760401),(1427,1058466873409667279),(1428,309517956149306867213540851746),(1429,1657393389530579023),(1430,1058470171944542412),(1431,14496743507),(1432,14094090383),(1433,215511124738119),(1434,833266548055834670),(1435,50583441104958),(1436,15503917209),(1437,14020088512500852416604),(1438,13873608934620693921833),(1439,134704402981042),(1440,14020088512500382531669),(1441,1089990971088339142),(1442,1666456664482406450),(1443,12766097210211606159386),(1445,1094504467595583690),(1446,133605831155925),(1447,127558852616358),(1448,87971601793169),(1449,114861530230041754171211821),(1450,16309248216),(1451,113643639274789055085912152),(1452,63144374267366975972841018894749884426),(1453,1715923141249400864),(1454,222108463186019),(1455,37783211930971210739318816),(1456,15503868057),(1457,3724368744495445259213762556098501381221564482),(1458,62871706699349633019265160),(1459,810742502202261534),(1460,73450951463264434129682638),(1461,14094483479),(1462,15503917206),(1463,133053592027315),(1464,1089973926376063130),(1465,1099011914909311157),(1466,6369280803736156874078513518837819),(1467,129205167038618),(1468,1657393389329055821),(1469,1657393389329047629),(1470,14496194583),(1471,6752292044732422135854),(1472,120960977158219),(1473,1094477526137757862),(1474,12987232991552559890462),(1475,123315045737121698873409602),(1476,1026942225773822109),(1477,15503917215),(1478,14497136799),(1479,309521584144417456451582492706),(1480,986391685037899933),(1481,1026942225639629000),(1482,1089973376687325334),(1483,1089998115900416159),(1484,827009234103651465859982557263),(1485,1040432681274695830),(1486,133055538471123),(1487,15503917239),(1488,8929070911221921120426),(1489,2028384577127457100133599765872650),(1490,4280162592940142247998),(1491,8966176069101918019757),(1492,4612167960768295927887),(1493,115459191160925),(1494,1657391190574424112),(1495,133605831172274),(1496,53199119357155448965939336),(1497,133603213639863),(1498,856682920336854876226505072655),(1499,15436054633),(1500,127558852821199),(1501,1040456873416532166),(1502,932333094467485841),(1503,111611974123661),(1504,1058466323519676623),(1505,1058470170803519662),(1506,11252964273515818975266),(1507,14497218767),(1508,1585381974108504152),(1509,63169620981062118423085078),(1510,1585318752055173137),(1511,194071050715184),(1512,3984920108869139955744),(1513,8412701696994047139994),(1514,13651153627726985224245),(1515,194070782279728),(1516,129207314809039),(1517,14020088512500852293692),(1518,932354534876692510),(1519,3837346154078292672529),(1520,1693419986250702873),(1522,1878064824006098994),(1523,104575551798932480008347677),(1524,8966176092744169619654),(1525,134706080940236),(1526,8375664079363223412878),(1527,100061531258905),(1528,61057653792573688533327926),(1529,4612231004014239809561),(1530,3357703783264471457818),(1531,10671497358),(1532,100062605402166),(1533,100065759404086),(1534,96768768655505),(1535,8043492043707663343646),(1536,1058449279075868826),(1537,96218408689806),(1538,1094503917571219669),(1539,100061799997494),(1540,14020088505352482938909),(1541,15975159617400802197542),(1542,125358218330254),(1543,109413152407694),(1544,309521583849251543470790049826),(1545,1044962122311000233),(1546,12214255646),(1547,28413151371729298268962848),(1548,1094478076094881962),(1549,4746643452676282212101607802732574),(1550,851280396406726710),(1551,114852565094403134571905113),(1552,14496743567),(1553,118757994520726),(1554,6899902035468321898550),(1555,104576031423286146071388186),(1556,11812593834),(1557,819748594294071313),(1558,12282380463),(1559,86441553689108172293513230),(1560,1094498968963334326),(1561,1630427866859126826),(1562,1040427182105174062),(1563,133605830893746),(1564,10738720922),(1565,1612398074918617126),(1566,1040456872476901575),(1567,1094503917571063974),(1568,1094503917638443174),(1569,837748699420827695),(1570,93695994050526330485137446),(1571,15369625702),(1572,1026940026213752974),(1573,127558852665510),(1575,13060772240176380764199),(1576,842269349196808334),(1577,6715425585332479049791),(1578,127005405601934),(1580,837755302798901281),(1581,990912328639144093),(1582,85772108242972),(1583,119856968712281),(1584,26599282932372098632523790),(1585,102260554547225),(1586,15638143144),(1587,133055538061462),(1588,4464575988280135458833),(1589,193138595101796551330933891082),(1590,69520097501262912005029944),(1591,6863008549519725232191),(1592,56524034363536096271450254),(1593,100949253964441708053258254),(1594,1053962723422486682),(1595,120409074032799),(1596,1720463),(1597,11745362079),(1598,14497013913),(1599,8929066392227318775951),(1600,986391685037899935),(1601,981884786002575423),(1602,14631010397),(1603,1089984367642452046),(1604,8929278042715825545322),(1605,1089950282781990928),(1606,8486321992267675230262),(1607,53199082463666751791022216),(1608,15638143161),(1609,13355929156955920621615),(1610,819750799357239312),(1611,981871588574732318),(1612,6789163015433742418073),(1613,1094503917571219657),(1614,1053910488633172043),(1615,226506643931216),(1616,8929061902373466046630),(1617,86867391528985),(1618,86871619870750),(1619,101167352111254),(1620,828762947488833686),(1621,101167351980185),(1622,12282175577),(1623,851272699154243614),(1624,1058472916629209118),(1625,128104850071694),(1626,34714856905844612331022797821853104417038557175842),(1627,68916298818366239090573448),(1628,113261912137782),(1629,1058460825156141226),(1630,7600878243190485016591),(1631,16617053857906804222925970538349346831),(1632,85770228736031),(1633,120410617364573),(1634,13208386729564038815782),(1635,113259362353233),(1636,927827294809628700),(1638,125356742205612),(1639,96768767614991),(1640,129207985979598),(1641,101167352037519),(1642,1878069771271635004),(1643,127008760987814),(1644,247605237042488134778759692312),(1645,111611974221965),(1646,100616052662414),(1647,6752292045284459552814),(1650,32245729223884262799930292821476816203740468232217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c2066c6cb0b11 0x20ca026c377009a 0x7fc09e41998332 0x6c1978b35053e) (w 0x260209ec3771362 0x66409e81c116fe 0x6c4d88c35009a 0x1361bb832f133e)) (q (w 0x6c1428c350b8d 0x1341bb832f133e 0x20cc5bf8c350d42 0x267c4d887270c36) (w 0x2542026c377065e 0x6c14287270c36 0xcbc4cf883316fe 0x20ac41885791362))) (q (q (w 0xe3c66f8377009a 0x26c41bb832f133e 0x15e4401404d8036 0x2d9c1908ca6827b) (w 0x6c02682950526 0x26c406e89b106f2 0x168421285b88333 0x228c2bc88ae83a7)) (q (w 0x22842bc88aa8663 0xdde44d81c686eb 0x5f21bcc5ab12ad 0xe2c1c7830b04f2) (w 0x664026801b1362 0x6e0cc89b101b6 0x13630b8b8f0c31 0x23720ccc3f50b31)))) (q (q (q (w 0x8cc4da4279899e 0xc7448245ff8382 0x1ab606a83088d43 0x1522365c2bb186d) (w 0x1f32367c4a303c2 0x143c46e46d5834e 0x15646664727899e 0x225c2f0889e8efb)) (q (w 0x25460e388dd9136 0x71a4c0c559038d 0x117c43c4993856a 0x27542e1499f8f4e) (w 0x268e29f85790b9e 0xd824d8c23b1745 0x1f4a361c6650d86 0x255a4dac7cd06fa))) (q (q (w 0x60430d878f194a 0x29f413b81a5034e 0x1ed4466884693ab 0x6944ea837d0f2a) (w 0x16cc1af89b5034e 0x29f413b861b047e 0xd8416182be966b 0x316c363834f0912)) (q (w 0x142c41d867b024e 0x133426384f909fe 0x6c30d892f0a6e 0x20dc1aa82770302) (w 0x3325a4c467107a 0x174459d83c50bd2 0x11d427c8b890d72 0x294c27b84f3108a))))) (q (q (q (q (w 0x29542e083eb051e 0xa8442185ab0b2e 0xd441a78213045e 0x202413b8181024e) (w 0x336233883f107a 0x184c14782d10d85 0x17a600d85ab14aa 0x1dbc61584451319)) (q (w 0x17a4421822f06a2 0x23fc066883b09fe 0x20f440483550302 0x1c2c4e789c108ce) (w 0x1c344bf87111372 0x1e540d287b51692 0x2cd44da8277034e 0xfac272444594fa))) (q (q (w 0x40409382ef0fee 0x8bc5658351050a 0x26e44bf85e90ffe 0x1c2c388870d12c6) (w 0x60447f861b0a6e 0x1fe43f58b3506aa 0x11141be878f08ce 0x29f413b89b5034e)) (q (w 0x17a6039828085df 0x2d9c1d281db081a 0x2efc0ac82db0176 0x8a44ea828509e6) (w 0x49c1a8834f045e 0x13e427f86110fee 0x694222837d05de 0x9dc47f89b5034e)))) (q (q (q (w 0x20ea0acc35514fa 0x562177c7f706fa 0x1784423440d8a1e 0x200235cc845088b) (w 0x1ae635c837d13ca 0x1fd23b7c12d06a1 0x18124eac83906fa 0xfbc4214b498af2)) (q (w 0x21040dc88d70cf6 0x15e42c286b90bd6 0x5641ae8b35108e 0xeb441e8809106e) (w 0x15dc386897f0c26 0xfac5f88ac50796 0x1c444dc88ff141e 0x1c2c374861b0882))) (q (q (w 0x29f413b818108de 0x1e5402b845b081a 0x2f141484b7f86fa 0x2b142e28ba383f2) (w 0x16ac6124bc588b6 0x2dfc03c8299178a 0x23fc1be8809107a 0x5641ae8b3513d2)) (q (w 0x60423787111372 0x2dfe2068a7d04ee 0x19842e782b91001 0x168456582a10a7a) (w 0x18343ff822f069a 0xd5447f85a90b56 0x604237870b139e 0x1fec2068a7d04ee)))))) (q (q (q (q (q (w 0xfbc33d4bc596fe 0x1ffc2f5858308e2 0x2b2c40189e50a86 0x6e4317871d027a) (w 0x1714309828503f2 0x1fac3fc8bc5158a 0x26e44bf8b7f0fe6 0x116c23787110e1a)) (q (w 0x29f413b818111fe 0x10340ac835d166a 0x76c5b98c5287df 0x9fc1408bed0452) (w 0x1ae447f8a7d00e6 0x11c61f789d50bbe 0x23445c289e30f5d 0x184c3bd877712b6))) (q (q (w 0x9dc30d880308e2 0x11c63f7840d14fa 0x1e3c5c28467179d 0x11c414282990356) (w 0x29f413b88ff0c36 0x2f420d5c1590266 0xa1414c879508ce 0xf0449c44718c36)) (q (w 0x15dc42385791082 0xdf43ca84670b82 0xfbc4ea88ff0356 0x170235cc7111372) (w 0x112a3bbc5c51746 0x165c1f5877708a2 0x9fc109822f1086 0x26e435c807900da)))) (q (q (q (w 0x27a438587111382 0x20240ac835d166a 0x6ac1be8471107a 0x23fc13b8181081a) (w 0x11c61f789d514fa 0x119c3ca81a917f5 0xdf423885350a6e 0x9dc0c0861b0356)) (q (w 0x210a0d5c40d14fa 0x1dba206c7ff06fa 0x1034117898d0812 0x27540d585a90b56) (w 0xd540ac813307de 0x9f20acc8ff14fa 0xe3c61441ab83b6 0x16ac20683ef845e))) (q (q (w 0x11c653e827711fe 0x1ae653e838f04ed 0x23fa3b7c38904ed 0x113235cc6b91852) (w 0x40c3164777802a 0x1b343ca4103820a 0xfac4ea845108ce 0x256c2cb846f0a6e)) (q (w 0x29443b8877b1382 0x56413b81810c36 0x8bc206821308e2 0x41647f8a7d0d72) (w 0x1dc44e08b810b2d 0x273c4dc80cc8ef7 0x1c2c388828d1382 0x1dec5f7853912ae))))) (q (q (q (q (w 0x49c3ca87b508ce 0xbbc1b481a7034a 0x13e428784ff136a 0x9dc0c0861b020a) (w 0x8bc206821308e2 0x33647f8a7d0d72 0x2e12082c12709e5 0xdf453e82770c36)) (q (w 0x1b344ea477b819a 0x186c29b846f08a2 0x29f413b818111fe 0x1e3c23385368d9b) (w 0x27042cb83eb0d9a 0x60430d8a510ee2 0x84c238815904ee 0x29f435c822f081a))) (q (q (w 0x1b36066837d11fe 0x69c3c78ca50a35 0x29f413b81810c36 0x275606f80cd06fa) (w 0x27544da850f0d99 0xbbc08289b48d9b 0xfac27c84ff0a1e 0x27044bf859714a2)) (q (w 0x564366870b0e1a 0x8bc206821308e2 0x11c647f8a7d0d72 0x26d4386850f19a9) (w 0x11c43d781a50ef6 0x8bc20680cd06fa 0x23fc13b81590d72 0x19941c040cd94fa)))) (q (q (q (w 0x17042e281f90516 0x2d9a0acc01b08ce 0xa6414e829b0bfe 0x1e3c0d483910703) (w 0xd541ae835f02b2 0x1c344dc897f14a2 0x1fc406682ed0e22 0x236c3fc87eb0036)) (q (w 0x2f320acc5ab0b1e 0x35407e440d8c36 0xd9c1b28b670052 0x11c61c084c30722) (w 0x186c29b85330302 0x1ae646d801b0fe2 0xd9404a802916cd 0xe041c8806706ce))) (q (q (w 0x2e1423843818302 0x6c3f880cd0c36 0x1fd41c0853511b6 0x1e3c35c845108b6) (w 0x186c2c78159081a 0x236c00d87f1019a 0x286c0968b7682b3 0xc9c00a800d1326)) (q (w 0x4b600d87f10ff6 0x33418284c314c9 0x1ebc46d80cd0ed6 0x1ebc46d80cd0d5a) (w 0x236c35680cc8703 0xabc40144718f5e 0x4b43fa845b0a66 0x1fcc30d80d10616))))))) (q (q (q (q (q (q (w 0x4cc46d87f90fd6 0x20043d781590ffe 0x1fc406684710576 0x264a096c3810036) (w 0x5661a9835106da 0x1fd21c0c0650505 0x4f44db87ff1752 0x152c3fe80fd0b42)) (q (w 0x1c14d82550492 0xaec00a800d03d2 0xc9c184830b1326 0x6941c88cad01a2) (w 0x236c09687cd06d2 0x6c3f880cd0f5e 0x2c1c559412d8ff6 0xd4408081270fee))) (q (q (w 0x29542e287ff0b52 0x1c2c38889631372 0xa2c23381950a6e 0x1fc41b487ed0c36) (w 0xa744c944718036 0x69c1c886b98536 0x1fec1b484710f1e 0x1b3600d87f1019a)) (q (w 0x32943bdc2af0a69 0x1fac3f9861b1006 0x37418549b78ff2 0x200406f89b693ab) (w 0x6c3f880cd0576 0x1b3409687cd0322 0x2a4412e46cd825a 0x1d8435c804512fe)))) (q (q (q (w 0x11c426786070f1e 0x200c4f28caf1326 0x1b3418783231336 0x1fc406682bb1002) (w 0x11c609687fb0036 0x71c19181df060d 0x3341a6836506ce 0x11c43fd801b0fe2)) (q (w 0x133c5ad8b3a88e3 0x1b2c40046cd8c36 0x25fc2ca8b3b0a7a 0x334385870d1382) (w 0x16ac401801b0fe2 0x14cc2288aae9337 0x8b412687ff1336 0x200c5b384cf0492))) (q (q (w 0x33430d83210646 0x6543c781810426 0xc1a4dbc01b0fe2 0x1ae458049e983d2) (w 0x26dc548c39114cb 0x6443c787cd06d2 0x1fc40668181032a 0x2c024dbc7fb0036)) (q (w 0x15d43fe4b079326 0x27942e788e30a7a 0xc2c40082a10026 0x2c1c0ef8b83060e) (w 0x6c3f880cd045a 0x1e22583c8030ff6 0x165430988010a7a 0x2c1c3ff85ab0d9a))))) (q (q (q (q (w 0x27044e7897f11a2 0x200c385870d0e1e 0x33430d8ca50a6a 0x84c06f801b0fe2) (w 0x1b360968471136e 0x440ef89930611 0x14d44cd87fe8f13 0x200c5b384cf045a)) (q (w 0x26dc36683210646 0x33430d84710426 0x4b6096801b0fe2 0x152c5cd800b1349) (w 0x8bc3bf85a104a2 0x1b5a128c01b0fe2 0x180c30285cd091e 0x23444e687410ee2))) (q (q (w 0x15e42ca87331382 0x1fe43f587f31356 0x11c640087ff0b56 0x153466b8c1b0ff9) (w 0xd341808927061e 0x1fc41908b6706ce 0x11f430f46cd8036 0x49c01d87f70e67)) (q (w 0x18bc1ae87cd0086 0xf1c4c186d90c82 0x98413484170ace 0x1704248828b04ca) (w 0x174430989430b86 0x23144e7897f1372 0x1d7c3b087670ed2 0x20144f2824f0c0a)))) (q (q (q (w 0x16842d385a907d6 0x1fcc2b085790a96 0x6c3f887f90fd6 0x40440082371006) (w 0x16843fe877f0fda 0x273c2e7853d19ae 0x279465286070ebe 0xd4415083010d9a)) (q (w 0x200c46d830f069a 0x2d9c1b389271002 0xee00d87f10642 0x17b4096862f170d) (w 0x2f842c188050bd6 0x1fac3f986070c12 0x8dc3d7830f0ff2 0x6c3f88229194a))) (q (q (w 0x1f32021c8db1006 0x143c1f587f7020a 0x4b42cb84f909fe 0x6c3f888050b56) (w 0x10c3af89c1049f 0x84c114822d0ffe 0x1fc41908b670076 0x186c564403b8036)) (q (w 0x13041ee8a5e8087 0x143c3e64265897a 0xc8c01d4269834e 0x15241e185728077) (w 0xec1c682768d9b 0x201201dc01b0fe2 0x346694767819a 0xec58087668eff)))))) (q (q (q (q (q (w 0x266e330827c91b7 0x1fc43b382b50ff6 0x268a4d2c8db0036 0x15e42b249b78b56) (w 0x26ac2e787551212 0x7944c987fd04a2 0x27944d281c903b2 0xa84401803b0ff6)) (q (w 0x1d9c46d82bb1002 0x1d9a0ecc01b0fe2 0x143c5ed425183be 0x14f42e789cf0ee2) (w 0x200c00d87f10d12 0x1f3440089e5100a 0x170c130824e8d13 0x16ac3f6856f0aee))) (q (q (w 0x26e42e789ab0ffa 0x1dc43bc89c1139e 0x1ffc2a685ab0c2a 0x27944c982510d12) (w 0x7641b48367100a 0xa8415d83471002 0x6c3f887fb11b6 0xd340ecc3550ece)) (q (w 0x1b5a127c01b0fe2 0x20142d58b3b092a 0x26e43af877111c6 0x173c4f58755139e) (w 0x1fac3f987ff1356 0x249c40088030ff2 0x6c3f8876703b2 0x93e09e824f0542)))) (q (q (q (w 0x9460e982550b41 0x9441c88b851949 0x1d144ad88d111c6 0x200c01d861b0e96) (w 0x76449385610a96 0x93c00d87f10ece 0xa2c3c74261900a 0x1fb413485c3068f)) (q (w 0x1684614812d0b52 0x9440ec803b0722 0x152c127880504c2 0x1d9c0ec89270ac2) (w 0x4b609e801b0fe2 0xec09ec1e913a9 0x27943b3812d0ffa 0x1d9c0ec89271002))) (q (q (w 0x13da096c01b0fe2 0x11d466141d987d6 0x9860f48cd6849f 0x279440184710ffa) (w 0x264c5bb854d100a 0x4b41a582130ff6 0x1d9c46d82bb1002 0x2752096c01b0fe2)) (q (w 0x1d9c09681df0076 0xc2c0f089928077 0x2b645ed412d8612 0xd940ef8b6684d3) (w 0xbac30b447186ce 0x1c043b882eb89c6 0x9a2344c78711e2 0x11c4183474b82e2))))) (q (q (q (q (w 0xd9c1b28b670646 0x143c134880288e3 0x11c415d880102e2 0xda43e683550076) (w 0xa540ee4471900a 0x1d562f681b883bb 0x1c2c3af87711969 0x1fe43f587f311e2)) (q (w 0x1dc402647798076 0x1fcc3bc84cb11e2 0xd945b381ed0fd6 0x143c40187ef06ce) (w 0xd5440283690f9a 0x1360b884710076 0x11c640080fb0ffd 0xbea3bcc22f03b9))) (q (q (w 0x9dc3db48db8556 0x1f040e349278036 0x26ae44981c6934b 0x27ae19189810945) (w 0x20e256cc873038d 0x207a583c87503a2 0x1f6a59ac1630036 0x5ac4998b73820e)) (q (w 0x2e0e29f888296ff 0x2e1e00d837b1069 0x9f25b9c11916e5 0x2bba5d1c1c90426) (w 0x21e25e2c3ab0942 0x8744214bcd80b2 0x133c54a4bcf906a 0x2f8e0b887b717a3)))) (q (q (q (w 0x2f460b88bd10f8d 0x2fb60c981910f15 0x3112025c04b02b5 0x4643e64bef8036) (w 0x4243ea4bf1821e 0x74406287c297f7 0x210c63988389837 0x30ae2678532984b)) (q (w 0x165a61ac88f038d 0x302c30e4c4587d6 0x211c0e888a49817 0x29a413284f0989b) (w 0xf8445a4c578912 0x14a438c43db87b6 0x31ce00d8ae88e33 0x1ada653ca5d0505))) (q (q (w 0x2c0bc46b78036 0x1e263c4830a995b 0xcec19e80350449 0x10cc2dc4cb58036) (w 0x7c416781b89987 0x17c4a44ccb8aae 0x5440238516999b 0xdfc01d4cd382aa)) (q (w 0x210c0e888a099ab 0x324a66fc271126e 0xc0413e4ce18b56 0x9dc4264ce3869a) (w 0xaec2ed4ce78036 0x33ae0ed828099d3 0x2de2676c5070cf5 0x84c6224b7988c2)))))))) (q (q (q (q (q (q (q (w 0x1b413f844b188b 0x33c6018822699df 0x33ce28585070db1 0x33c61368cf104e1) (w 0x2b1a67ac6cb1765 0x142c6764ac78996 0x1dae0f4876a99db 0xfca67bc71b0a85)) (q (w 0x2b9267cc5e10bda 0x75c1364cfb83ce 0x33f66768cf683af 0x33b460fcc1f0a65) (w 0x33be14c8cee99ff 0x340618b83130c5d 0x32ca681cced0c25 0x7942ba8cd7001e))) (q (q (w 0x29c524494b9296 0x341e30685c29a0b 0x19b6313866d03ad 0x1d7a684c0671389) (w 0xd541c8472f8e5e 0x343639a85949a17 0x33ca687c4ff0a6d 0x1b741d94d118c5a)) (q (w 0xfac50743b38c5a 0x345668086d89a27 0x118c33d8ced1681 0x1dc43a085c116f2) (w 0x16fc2c18cfe9683 0x6e25a0c7711682 0x256c3b88b411282 0x16ac67087371382)))) (q (q (q (w 0x1cc4fb4b41850e 0x1dfc0f1828099ff 0x346608a861e9a2f 0x346e2d58d0d18e5) (w 0x164630c859109c9 0xbae4bf899705d5 0x343a68ecced0371 0xf344ee4d0f88ce)) (q (w 0x106c016849d0132 0x5a429a85370c2e 0x1dc409d813902d6 0x1ad432a863512b6) (w 0x41c287833d0d7a 0xb6291801b06b6 0x6c08c84ff12bd 0x265c5a340998a46))) (q (q (w 0x4ee2808be68273 0x2c0a20dc4670b89 0x14044c3449d91da 0x72c17c46558036) (w 0x59c17f46bd862e 0x19e430a48ed84e6 0x44468c46799926 0xd640e586271607)) (q (w 0x2b5c19d83b511da 0x187431b86ab0d1e 0x31c30f43b58036 0x86c0e58a74968f) (w 0x132c2994d19842a 0x6c10e8a189a3f 0x34861448b8e9433 0x1502691c0050119))))) (q (q (q (q (w 0x2862692c6270cd6 0x17942e74d278542 0x34a638d81b90a82 0xbaa695c05b0c55) (w 0x4644ba84ff0232 0x9542d142eb8036 0x87419d42558492 0xebc22b843c92eb)) (q (w 0xebe37286d90802 0x346a21ec4eb1735 0x13e454a4d2d8a7e 0x34c602c843e9a5f) (w 0x23c2699c05f1265 0x2fc1854d358036 0x34de139816d0392 0x34e63f285e10fd1))) (q (q (w 0x2222159c69d0565 0x14e234ec8b309fe 0x194c0904d3b91d2 0xa040b141218c4a) (w 0xa1402781c904ce 0x6c405282b284cf 0x31560398c548567 0x185a69ec3ad0891)) (q (w 0x16dc2d14d3f89fe 0xe0611783809a83 0xa0a6a0c22d1a81 0x119c4e54d4380e6) (w 0x1d9c1be88489397 0x119c4c34767819a 0x143c157840c9a8b 0x352622e886e9a8f)))) (q (q (q (w 0x352e29a853909fe 0x5b265eccbd0fdd 0x1541384d4d80be 0x25f60e8897c9a9f) (w 0x11f42478413197d 0x198c27184e5185e 0x187454a8997079a 0x4242808ad1130e)) (q (w 0x32fe4d9889688fb 0x35462378a811589 0x2f5e22d8bd708dd 0x354e3d584ff0f39) (w 0x1b6264bcc971009 0x219a284c50d0a12 0x14361cb88611532 0x32826aac2a10d6d))) (q (q (w 0x154c3014ca183c2 0x104c2724d578aae 0x13f45688987132e 0x356e02281569ab3) (w 0x21226aec4c301f9 0x46441a4d5f95aa 0x358e05a80f49ac3 0x9ca4fdc9fb1155)) (q (w 0x192c06448c7918e 0x192e60885c68193 0x1ada2b5c56b0a91 0x194c08f4d658556) (w 0x10c4047411f8c4a 0x347e22b8d1e8ca7 0x2d9a6b3c2b9069d 0x21da1b5c36d06d6)))))) (q (q (q (q (q (w 0x21844824d698b56 0x2212482c87f101e 0xd8a6b5c8ad09fe 0x13e427a4d6d9566) (w 0xa846808aea89eb 0x35c61cf8be89adf 0x139a584c21d1611 0x71a6b9c11707f6)) (q (w 0x61c3ea4d758492 0x35e60e88cc49aef 0x1f6c02f818716fd 0x35ee427886f0fee) (w 0x35f642a8b4910b5 0x35fe0c3818d0f19 0x198c138816b068d 0x30bc6bd4d818d1e))) (q (q (w 0x36160c687969b07 0x2012660ccc11009 0xa7a6c3c85d1266 0x1e3a6c4c1bd0382) (w 0x1fc24c7cd7f131e 0x1e6a6bfc84d00be 0x2e1c59a4d8b8516 0x363647f819f04ee)) (q (w 0x2ab26c7c55d038d 0x360c3ea4d91830e 0x11b25bfcb7f1b07 0x24c04684210056) (w 0x1edc69987ae8127 0x26926c9c7bb0f7a 0x6340c5878b0536 0x62c0c387ac9b2b)))) (q (q (q (w 0x1ebc0c887cc9b2f 0x133c43d4d999b2e 0x33545bf4d9b8f76 0x1e5c699879c96ff) (w 0x16140d6873e9b3b 0x237c14585c704e2 0x222408c885a8e7f 0x368644081c69b3f)) (q (w 0x366c6c98d3318c5 0x133c3c54d9398be 0x14dc6cd845d0f52 0x191c0704da38a6a) (w 0x6543c640e18cc6 0x22ca5f6cbed0f5a 0x360a6d2c7cb099e 0x1eda6c1c7f11afe))) (q (q (w 0x143c3f34c6398c6 0x1f64287887c9b4f 0x14d427f8cc69b53 0x13fc6d24dab8a72) (w 0x369c4594dad9b46 0x36ae6d68daa9b4f 0x404093816b0fed 0x216c2e587549b5b)) (q (w 0x5ac499880b1096 0x116c6cd47558aae 0x1eba6d7c5350a6e 0x1e2a6d8c18d032a) (w 0x36ce6d8878f0316 0x1e7229dc53b1155 0x9c26dac86f00b2 0x36d63ce8db50516))))) (q (q (q (q (w 0x335a6dbcd6910f9 0x13fc59b4db98602 0x1eec0c887d89b77 0x36fe27f87ca9b7b) (w 0x37066a981950f7a 0x21d26e1ca931475 0x1eec43d879b18d2 0x21f46b486189b8b)) (q (w 0x55c25780ba9b8f 0x2a3c5534dc982a2 0x4446884a8f89fe 0x23bc543846300b6) (w 0x372e42f880d10e2 0x69c6e6c29b0721 0x37461b78a3a9b9f 0x234456d85bb0c05))) (q (q (w 0xdbc6d04dd38f06 0x2a3c4374dd586e2 0x272c69d4a8f909a 0xde269dccd5137e) (w 0xde66a98d6b0516 0x33d22f9c4990be5 0xd9c5d34dd78a8e 0x24f41828bae9bb3)) (q (w 0x26cc2a38cd7160a 0x296c18543058912 0x1224582c0dd14b7 0x37762448b129bb7) (w 0x2b9a6efcb4d15cd 0x37742a48a0115e6 0x378e579893e9bc3 0x26fc4e589a11b89)))) (q (q (q (w 0x2e24255815b008a 0x130409583bb09ae 0x26041818a8318ae 0xc3c6f185d70bb6) (w 0x2a7a255c4891366 0x268649f83a5095a 0x12aa6f2c45b11f9 0xc841c68385060a)) (q (w 0x175c5898548860b 0x376c24483051342 0x2c12182c18b01be 0xc1618284890646) (w 0x154233828b0c71 0x12243918de08957 0x2a9c6bd4305860a 0x18e638b86631b06))) (q (q (w 0x261452084ff0d91 0x18e46d746c99b42 0x367231cccd5190a 0x1a3c33182710516) (w 0x272c6e285390e2e 0x35ea391ccd5137e 0x198c4b18b7f176a 0x18e46d787170e16)) (q (w 0x16924d0ccd5190a 0x934024825b0816 0x272c4c58dc4849b 0xfd436445a5937e) (w 0x1b266d08ad91356 0x354c4458c5f1a95 0x2ad24c5cda31b56 0xddc27f8119099e))))))) (q (q (q (q (q (q (w 0x62c6d089851482 0x2dfe6c3888a960b 0x176425b8d7117d5 0x15742a384850612) (w 0x2fae2a38260976b 0x33544df88e91315 0x21f46cd8a8e91d3 0xdc41b786c8951f)) (q (w 0x2a3c66682850722 0x2fc0e488e9034e 0x982364c309060e 0x26845f586c90baa) (w 0x37c0c5830508ea 0x1144858aae84c3 0x2fc25b88e90ae6 0x36e2364c1e9061a))) (q (q (w 0xe2c58286c90baa 0x26841308321071a 0x62c18280df08ea 0x1b261b88dce84c3) (w 0x2c4a31cc63911d2 0x1d54479426184c2 0x4640fb885510b6 0x2dfc6da82710e46)) (q (w 0x198c0e48d9302d6 0x2fc38b830b0d1e 0x8dc31c89bf1316 0x33544d08b050d92) (w 0x18e23aac18b01be 0x26cc52d81c7017e 0x2c0415b875508ea 0x9840c5830501be)))) (q (q (q (w 0x334c26187228c73 0x72409880151322 0x2ec18780dd061a 0x9340a847238642) (w 0x1cfc29d424d8262 0xde41458393006e 0x2dfc6ce8441087e 0x1ba44dc8d9302d6)) (q (w 0x1c44060868f0cc6 0x23a46e287170e16 0x33544df89cb1316 0x334a1bcc18b01be) (w 0x9341bc853b8262 0x2c1405d87230baa 0xbb423a84851342 0x9840c5830501be))) (q (q (w 0xe141c68321061e 0x11b404a424d8c72 0x130c26b85a5074a 0x12f41d680090776) (w 0x176c1818b310982 0xe341c5824d1bc6 0x37c1308639061e 0x12dc2ba424d8316)) (q (w 0x77c18542618baa 0x9340efc32301ba 0xc0e2338d52849b 0x222a1bcc5390a6a) (w 0x1ea22d2c85d0232 0x36942678c5f1a1e 0x2eec25f463981be 0xef462385d50e47))))) (q (q (q (q (w 0x113239fc5611562 0x1dfc539899111aa 0x37c06e830b077e 0x18e41bc4755849a) (w 0xc140c58cd511f6 0x2c1423a89b286f3 0x19c6064639838e 0xde431c81c311d3)) (q (w 0xc143aa832101ba 0x13fc427424d849a 0x4643cb430590ba 0x5b40b480550f3a) (w 0x18e61d284d686f3 0x1dca126c1df0499 0x27aa367c1bd0d9e 0x37645d987558642))) (q (q (w 0x7a453c47738576 0x128c2a489a181ba 0x26ce15d87730bfe 0x11aa126c25f049a) (w 0xdda235c50f020e 0xddc26789851b86 0x22cc01687e693d7 0x216c43588191132)) (q (w 0x2abe22d8da8951f 0x27e2582c5350a72 0x2a4c43e49f980be 0x311c3914b3190f2) (w 0x12ac4554723877a 0x2fae42d88b30f52 0x333669c88e30fc1 0x352e42e821d1159)))) (q (q (q (w 0x116c4268dcb10f9 0x1c2c66a88f09ae3 0x242e485844c9af7 0x35ec29a8d710a71) (w 0x4466b4d7199aa 0x292e2048a4a9af7 0x229445589fb1a59 0x27ee42d88b3115e)) (q (w 0x203442f8d1110f9 0x344622d846310e2 0x127c46a8a8b0915 0x9cc01a816a91ab) (w 0x1c8e2b087229b07 0x360a6c3cde510f5 0x1e1c30e86350d1e 0xc3c5494d8380b6))) (q (q (w 0x454185885d10b2 0x16c6c1816b0392 0x2a5406086351a22 0x361c6b8878711fa) (w 0x1dda6b8c18b19aa 0x11443bbcb950d4e 0x9340c58d7111fa 0x2e526b8c0dd19aa)) (q (w 0x35c426184bf002a 0x32825cac24d01ba 0x8c40e94ca1837a 0x361e4f7887a9ae3) (w 0xf0c5b68c910ae1 0x21ea180c34f0602 0x7a418545719662 0x364e2ad856c9663)))))) (q (q (q (q (q (w 0xc026cecde515b1 0x5ac0808b770a9a 0x116c29c87170cc6 0xe144f5857100be) (w 0x374598830f0642 0x62c1268b9519aa 0x12fc46a854c8603 0x3741de87231562)) (q (w 0xc0612680df0602 0x1b2406089ef1b51 0x2a546c189cb1a22 0xad40e48d9d11fa) (w 0x23560c58b010616 0x23541878de50ae1 0x2e540c58cd501ba 0x238c4474571849a))) (q (q (w 0xad41bb899312a2 0x240464588e291ab 0x23cc44749eb8f52 0xad41bb899312a2) (w 0x1d7c53089ea96ef 0x23f4478845108ce 0x62c66a83010ae2 0x69c1c84301849a)) (q (w 0x23ec582457186d2 0x335469d829d0ae2 0x6ec06e812c91f7 0x34ee19181bf1a23) (w 0x6ec47d80bf0f11 0x2e541808323037e 0x15c45d548fb8316 0x11344f584b7053a)))) (q (q (q (w 0x1d7c080804f00aa 0x23c454388ef08a2 0xc8c05f88fd152a 0xc8c69d88fb0f12) (w 0x335418081bb037e 0x9365ca824d0316 0x1104209803713b9 0x5ac25f83ad0886)) (q (w 0x361c02f80bf0182 0x131c261818b1b36 0x206443580df099a 0x2e7a180c4cf1132) (w 0xef425f48fb8986 0x3741df84be972b 0x1e1c31a86f10602 0x93612684c319aa))) (q (q (w 0x21ba180c8f113ad 0x5a402f8d7f0232 0x135a4ebccd502da 0x2e7e25e84c107ba) (w 0x171a5d5c5790601 0xef448c4d3b850a 0x1fd466a8de49b07 0x160c67e4d87849a)) (q (w 0x116c3a38b371a36 0x158407d87ff043a 0x20143fc87f319aa 0x327a67ec5c91006) (w 0x23cc59b88f10c16 0x1ff264fc45b0af2 0x1fc44018c9f19fa 0x33f61268cd5100a))))) (q (q (q (q (w 0xe4261bcdb9186d 0x180c6578c11149e 0x141c3a0875f1942 0x2cdc478830f0636) (w 0x33f440089e51526 0x116c4018c9f0ffa 0x33546c381811b32 0x20143f587f301be)) (q (w 0x934651824d0fea 0x184c1ac8cf8949f 0x25fc670894314a2 0x1c4438689c11372) (w 0x33f62d585350e16 0x1ffc67e8ddd192d 0x20143fc87eb01f6 0x6e26c3c5611006))) (q (q (w 0x33b4594861506b2 0xc6c23185070ee2 0x23f454a88f1063a 0x1fac3f989e51526) (w 0x200c26788050ff2 0x36ae14381b89b3b 0x1d0418e8bad19da 0xc042f6860b08c6)) (q (w 0x23cc47e8a9511e2 0x20046c387fd0af2 0x1fac3f98cd51b3a 0x200c26788050ff2) (w 0x37439f83089b0f 0x18bc14381d69b3b 0x250c4a0871d0cee 0x1a3c3a087710a86)))) (q (q (q (w 0x87430e88f11a36 0x172407d87ff0b56 0x1fe43f58cd505da 0x3ee2b08803100a) (w 0x1e1c4ad8dd30a65 0x14bc59485c49b73 0xe441428db90a0e 0x32843018caf0b06)) (q (w 0xc7418d87410ebe 0x279454988f1061e 0x1fcc66a80fb1002 0x200c26788050fd6) (w 0x1fc46c381811b32 0x2d9a07dc0df049a 0x2f22650cb01056e 0xeb450d844d192e))) (q (q (w 0x16e4199853d0df6 0x349c3674bc9888e 0xe441aa8bc90ffe 0x1b240338ca1053a) (w 0x256c52b830f1002 0x1e1c3c1830113ca 0x3ec3fe857911e6 0x6046cc8db10f1e)) (q (w 0x293c40184cf1b0e 0x1fc406f8cd504be 0x118c2f940fb849a 0x2a54479875f08c2) (w 0x17ce2bc88f111fa 0x19d4143823b03ad 0x33b459481b90c2a 0x1a3c3b884630a0e))))))))) (q (q (q (q (q (q (q (q (w 0x23f454a831d0636 0x2794549861d11e2 0x33541768ca51006 0x1fe43f587f301be) (w 0x201407d8bb31002 0x27a20ebc561049a 0xda43c783910d72 0x75c0c08d991b62)) (q (w 0x3ec12687fb01be 0x200c4f288f281bf 0x200406f87fd1946 0x93407d8cd51766) (w 0x2a4c4d0880081bf 0x3ec187880519aa 0x93406f8803099e 0x2e9c2a486ca83af))) (q (q (w 0x75c5498801063b 0x2d9c4018367099e 0x37c18783210646 0x3ec1268cd5100a) (w 0x26941b78d9881bf 0x146c145898881f7 0x2ed42ee41d780aa 0x151c4d28333056e)) (q (w 0x1eb4150802c849b 0x9340e086c90946 0x335c0e481d70f16 0x1efc66a825f0a8e) (w 0x1f2c3db87b90f62 0x13fc6ee87bc8ceb 0x158433a87c519fa 0x1f2c3db87b10f7e)))) (q (q (q (w 0x77e0ef80df0f92 0x29546ce845b0f75 0x72413686850e82 0x1f141428307043a) (w 0x26941268391056e 0x1f2c66a825f01f6 0x1b240c080df0f6e 0x151c6b840fb9b32)) (q (w 0x18541308b14849b 0x1ad439a877119c2 0x1f142d589750d76 0xe441508355049a) (w 0x78414e830b060e 0x36643c586c901f6 0x1f2c0ef8181031a 0x37c66a825f0f6e))) (q (q (w 0x71c25587a081f7 0x77e52089851356 0x35418581c903ad 0x22ac23587e683af) (w 0x1cc4150867883c3 0x23c45688a190ee2 0x3ee3b580fa849b 0x34a2130c3730721)) (q (w 0x6dc4a082a70b56 0x33b435881b7863e 0x1d4430185830b0a 0x2b446dc875f0ee2) (w 0x1f242f08a9311e2 0x1ee43db87cb0f8e 0x2a1a33ac7bf0f62 0x21408080f5017e))))) (q (q (q (q (w 0xcca33cc15b02aa 0xdc4342c9811b1e 0x1dac33a46b186de 0x335406f856101f6) (w 0x143c6dc40fb85da 0x75c3c687ab1916 0x19d46d38a948ceb 0x171233accd5131e)) (q (w 0xa9c694464b8c96 0x3541608308854f 0x63402a8d368d6b 0x196c4b486b28d77) (w 0x3ee47d80fa8d67 0x1b2e6d38d450f51 0x12f407c84a5135d 0x1e2a356c0d50d5a))) (q (q (w 0x1edc3e587c50956 0x22cc0f0885a92eb 0x2626142839083c3 0x1d044d7c5791441) (w 0x1f243c587c311e2 0x1e124f4c0df19aa 0x35452d47858986 0x9241288a218baa)) (q (w 0x2c043588391053e 0x27a419381a504be 0x143c3c64a4f81f6 0x75e0eb8a950f56) (w 0x27a45278cd5131e 0x3ec4f4878501f6 0xa7c1248250949f 0x35c2358c6b10722)))) (q (q (q (w 0x19d40d286b10376 0x3ec527854b13d2 0x3ec4f4878504be 0x2c0415b89a48ceb) (w 0xe742d98aba8d63 0x17b418f86af0cce 0x1d7c47183010bd6 0x23c43a0857916f2)) (q (w 0x1ef42618b54863f 0xe441aa82eb063e 0x69c35881ed053a 0x1ec43df82ed0d92) (w 0x187431b8ad10f72 0x36421cec7c90f86 0x365c3d6802d125a 0xb63dc87b10f7e))) (q (q (w 0x131436b85a90665 0x15e42f088f30c0a 0x1b241ce854b0f8e 0x1d7c3b88635005a) (w 0x1f0c47887870e82 0x1ee43db87cb0f92 0x335412f87bf0f62 0xe7633a80fb01be)) (q (w 0x1a1658082b70d09 0x1abe12f86c9064e 0x24b63f38187151d 0x6f40dd829d04c1) (w 0x10243bf809284c3 0x1682049c2571376 0xe4412582591442 0x98458086850536)))))) (q (q (q (q (q (w 0xe740d4825f0d5e 0xb0458042578cea 0xe4411882508583 0x2c0416081c105b2) (w 0xe740d482570a96 0x95e33a80fb04be 0x37c12b8cd512e9 0xa74685824c873b)) (q (w 0x69c358824d8b56 0x1edc66a839d0d92 0x37c12b87c50f96 0xb408386b2873b) (w 0x34b43e3402d8f5a 0x1f0c10e802d073a 0x37c3db87cb0f8a 0x1e8a016c0fb04ae))) (q (q (w 0x215445388a10956 0x12ae2d58bac873b 0x26bc33ac7ab0f4a 0xa141ce88f10e82) (w 0x77c5f583710722 0x77e0d28b01056e 0x26bc3cb8a190f49 0x1d044b0839106aa)) (q (w 0x1b3c5f582a111e2 0x77e0d281df073a 0x1d041aa89891759 0x223c2d588f11432) (w 0x71c4d58a41130a 0x2c0415082b706ee 0x77c3648327073b 0x95c07d8cd5034a)))) (q (q (q (w 0x1e140eb41df805a 0x75e4c7802d19aa 0x11ac3f0468583be 0x11ae42a88a71142) (w 0x17cc18f860b1285 0x2a546ab88bf117a 0xbb43c2857911c6 0x1d7c3a085c901be)) (q (w 0x11ac3c18a5711e2 0x33540ef802d03c2 0x1f520f0c0fb04ae 0x7840c387e31432) (w 0xe7414d839106aa 0x6a41308b010542 0x3ec66a81df0d0a 0x19e20efc02d04ae))) (q (q (w 0x2cec52a84f90a5e 0x1d0445388a31142 0x78614288f10ee2 0x322218fcd2f0cf1) (w 0x58456b439d8b56 0x217430e868f126e 0x238c1ce88ad1a96 0x7843c2831f175a)) (q (w 0xe444fd8285053e 0xa840e0836f016a 0x69412f8b010582 0x786478875f0e82) (w 0x33540f081bd0d69 0x77c01680fb04ae 0x1dda0ebc1d703c3 0x1c2c3c28b0501aa))))) (q (q (q (q (w 0x14c4666431f91e2 0x171c228831f030e 0x23c43a0875f0af2 0xe44496846b050a) (w 0x2c0416082a105b2 0x77c0f081d70352 0x3ec12b8cd5005a 0x37c3b587ae805b)) (q (w 0x9343ff40fb805a 0x1e3c36486af1942 0x200c4788741135e 0x37c3d78cd5034a) (w 0x3ec3fe87f1100a 0x24c3fb41d7805a 0xa6c15083910da6 0x1ffc1308ca11602))) (q (q (w 0x2e144d78a510f1e 0x1c2c3a087710c6e 0xd6c40188f10c3a 0x33540eb87cd0a1e) (w 0x1fc440280df0f5e 0x24e01680fb0ffa 0x200c4f2878511e5 0x24c40080df0f5e)) (q (w 0xb407d87fd19aa 0x25045a0866c805b 0x1a3c3a087711286 0x16ac67087391382) (w 0x14f42a387c5043a 0x33541768561186e 0x1f243dc87b10f7e 0xc8c19089a5046e)))) (q (q (q (w 0xb419287b70f96 0x740fe409381be 0x18f40dc81cd0512 0x1814334867b0bda) (w 0x131426589af16f2 0x1e0c18087410ebe 0x24c3e1857911e2 0x1ec43df830f19aa)) (q (w 0x269411b87c90f72 0xc943e583230642 0x2ca200ec0df005a 0x9a430a8ced054e) (w 0x1d4447887710bc2 0x2ca4681409395a2 0x16ac04940fb8372 0x161407d83571282))) (q (q (w 0x1d7c3b886050af2 0x2a4c47884c50996 0x335400e87c70bc2 0x1ee43d887bf061e) (w 0xc844d282370f92 0xc943db87cb0646 0x2f7a00ec0df005a 0x2a9c3ed402d8516)) (q (w 0x130c3564093955a 0x7364d7880281f7 0x2b6a0ebc0df0f91 0xc943b541df8b56) (w 0x7246a787a883c3 0x344580830b0d72 0xda40d28391050a 0x3ea0fec89b064a))))))) (q (q (q (q (q (q (w 0x369c3658a950352 0xc9430e868f03fa 0x75e00e8cd503ae 0x1ea40feca650ae1) (w 0x1f24192889b0fce 0x37c0eb8187031a 0x84c0ac41d7803a 0x15468786bb1b5a)) (q (w 0x44183415999aa 0x4b636486b9025a 0x1f040ac878b0ae2 0x23c438587c11a22) (w 0x187434787870c6a 0x56606f8cd5003a 0x93600e825f1365 0x36bc12bc40912dd))) (q (q (w 0x1ef438584510f8a 0x11f4478898703be 0x143c12687c70bc2 0x75c66a81590f5a) (w 0x1f2c3dc87b10f7e 0x7f43c5415981be 0x33544788741135e 0x37c3e187c1003a)) (q (w 0x1f1435f8dae83fb 0x77c3de870b0b52 0x178423e88f115b6 0x143c5d987c70a96) (w 0x33540ac81fd0f5a 0x1ec43df81d7003a 0x56606f87cb0f72 0x1f1c130c8fb1525)))) (q (q (q (w 0x1f2c0eb8cd5049a 0x93606f8159061e 0xc743e385e11221 0x9343e1857904d3) (w 0xc8419189a506ce 0x7466a8159061e 0x56606f87cb03ae 0x7a453c800b1a45)) (q (w 0x1b3c6ca89a5008a 0x60415d8dd70bfe 0x9366cb818d0f16 0x4b61b4812d0721) (w 0x1f1c096830f04c1 0x1e2c3e587c1049a 0x4b66cb8181031a 0xc8419182691349))) (q (q (w 0x1f0c2bc81fd061e 0x5646cb8369025a 0x37c66a825f0f96 0x1f7a096c1d7003a) (w 0x78409641598a1e 0x71c0ac8b3a83fb 0x56651d89851356 0x71a126c92904dd)) (q (w 0x119c4f542618fbe 0x9a6478875f11fa 0xa7e128822d053d 0xa9e1b481a50721) (w 0x2c5c192878504d1 0x335400e812d03fa 0xb664808a548583 0x235406880211ab9))))) (q (q (q (q (w 0x3460d483250d92 0xc9414d80fb11a9 0xd140e940fb8352 0x34407d839106ce) (w 0x3460d4854b064a 0x25444d58935111d 0x15c436486b91476 0xe4218fc2b50542)) (q (w 0xc7c0ac80fb06ce 0xc9458082b501a2 0x1d4416083270352 0x23c4568875f0ee2) (w 0x335400e812d162e 0x3732068c1d703fa 0xc9c14f40fb86ce 0x7842a587a30cea))) (q (q (w 0xa9c14288f10e82 0x6341928cd5131e 0x75c09680d1162e 0x34ea0acc25f003a) (w 0x23c42bc85710e82 0x2ddc44787df0a62 0x3ec66a8b011326 0x7f4193801d0302)) (q (w 0x3440c38b1702b2 0x740eb812d064a 0x3ee20d87a881a3 0x1d044d7876b0ff9) (w 0x33543c7880311e2 0x34406f87af064a 0x6a40268a90825b 0x1ebc09683250ff6)))) (q (q (q (w 0x7606f801d01a2 0x346663850f1991 0x1e3206fc5ab1199 0x23f4569812d88ce) (w 0x216c14580de82b3 0x37e3db879710ae 0x317c09d89670da5 0x133c4d7878a83af)) (q (w 0x7f601687aa83c3 0x66c14fc0db1951 0x36c59842c1803a 0x2edc0fe431f803a) (w 0xc9e06d8a5a83fb 0xb045f6815903f9 0xa840eb4159863e 0xc9c1848a8308ea))) (q (q (w 0x369462e8c6301b6 0xb0400e81590986 0x15e448e885482b3 0x37c0ca802d0aee) (w 0x21743cb885b18c6 0x37e0ac801b0f6e 0x23220acc01d172e 0x2fb413486cb03c2)) (q (w 0x56457489b90582 0x2e5c42a415981be 0x318c0ca802d0af2 0x6c3db879710b6) (w 0x37e00e80df02b2 0x36f20acc06319b9 0x5620ebca95166e 0x37c00e81598342)))))) (q (q (q (q (q (w 0x2afa06fc01d1956 0x130c47e88f11b82 0x3c4e5803f097e 0x28540bc817d024a) (w 0xc9400e819b01ae 0x2f8c42d40d781be 0x37e1c680de83c3 0x4bc0fec48918f1)) (q (w 0x37c06d817902fa 0x740ac801d01ae 0x1f542f0872681af 0x1edc42e885910b6) (w 0x1a9c0be41598036 0x35c00e80df01b6 0x6c62c815881af 0x5665e687a681bf))) (q (q (w 0x332a12dc25b1985 0x6c19e4269835a 0xc7e00d833e8583 0xcea193c01b0685) (w 0x6c369433b8036 0xcfe00d8936867b 0x107a1a1c88f0cc1 0x147c09d43458a4a)) (q (w 0xe762938d728277 0x2b1a0c1c37d0305 0x147c687441b8a42 0x11ae0d789b0883f) (w 0x33e223ec1910e4d 0x6c468c45278366 0x19b61bd897c8c7b 0x257a33cc01b15ad)))) (q (q (q (w 0x6c66f45238a46 0x1a9e0d88a748d0b 0x1dd2356c52913dd 0x14a424e46af8036) (w 0x3860c480e0893b 0x23b20c4c01b16e9 0x33546c0452986fe 0xbae28f82ea8d63)) (q (w 0x363228fc19f12a9 0x6c46d461b8c36 0x1ad61bd86bc8d67 0x309a35cc5211a3d) (w 0x155c29345258a4a 0x1aee00d8b088a4f 0xeba356c37f0d59 0x117421f43af8a42))) (q (q (w 0x5e463f817c8a43 0x1b2e3bf893a8d7b 0x1b2c06d812918cd 0x741c680db0616) (w 0x36c06b86bd01ae 0x7a418e430b803a 0x29e4184875506ce 0x35c06d830b0576)) (q (w 0x6543db401d803a 0x26bc44440d78f2e 0x2a5a06dc8830f3a 0xa2c3d241e9824e) (w 0x2a4c5db4309843a 0x614617430b8602 0x1eac44587e900aa 0xdda35eccd5100a))))) (q (q (q (q (w 0x28ea365c36706ca 0x2e42367c36706ca 0xdbc1c846d386d2 0xfca39ccd890e4f) (w 0x33844a189410aa2 0x9640e943f38b56 0x225c4db888e8ed7 0xa844c988dd113e)) (q (w 0x335a3bac9931126 0x14fc397477783ca 0x434d472f8b56 0xc0418583308d37) (w 0xd9c11781d28617 0x1e161aa8bda8eff 0xa8446289f1060d 0xb3423547fb8e82))) (q (q (w 0x185430281f10072 0x23442b285930b2a 0x1d1446289c112fe 0x17842e187410e86) (w 0x20b42bc85ab0a7e 0x20c4419882b105e 0x17fc2514743904e 0x1e8a2ffc2bb0a92)) (q (w 0x15e461a47458516 0x2c4244fc9510c0a 0x1fec5d648cd875a 0x14fc2bc85ab1346) (w 0x216442b88550bc2 0x17023fdc01b10ba 0x22fc30285c71a42 0x35ea46ac579117a)))) (q (q (q (w 0x2ee457287230406 0x1c8e1f589128407 0x20ca46dc4c3165d 0x18fc38f48ed803a) (w 0x1554649471f8362 0xb1c0f7871f0aa2 0x1aec18f8273047e 0x1cc44b8821d067e)) (q (w 0x46432d865f12d2 0x8d611a827c8d77 0x27da38fc5011111 0x1aec69949118392) (w 0x1eca35dc05f0036 0x143c26787d1034a 0x24a60c087811632 0x143c26782af0085))) (q (q (w 0x69c0d487d10f66 0x16ac49484670f26 0x20bc41685790bc2 0x209c40388211056) (w 0x23b400e883102c6 0x8b43c4492d8302 0x16a43d985a101aa 0x60458c8929099e)) (q (w 0x1e4a06ac829071a 0x116c233882314c2 0x15e42f080d508a2 0x74418882b105e) (w 0x356476854b125a 0x4f23bdc50f0ef5 0xe345d980d5071a 0x1e260c6851a81ab)))))))) (q (q (q (q (q (q (w 0x11aa3bdc1870ef5 0x165401c82c703de 0x270c30a85cf0aca 0x1d0c41685ab0a7e) (w 0x27044628579104e 0x1d844bf875f139e 0x20bc2f0882b11c6 0x2c9c41247439062)) (q (w 0x116c27c84ff1046 0x1d8658c853508a2 0x1ecc1928a65054d 0xfc14f48c58316) (w 0x1d844628792807f 0x1da43e8895b0f12 0xcbc30187430ef6 0x20844038829104e))) (q (q (w 0x15e441785e102c6 0x1eca14fc8311056 0xa7c26184cf18fa 0x20c40b1803f0fda) (w 0xa7e06a88ed003a 0x13e427f8aa11049 0x1d7c0c58279139e 0xc3c19286070f66)) (q (w 0x1dec3e88369027a 0x17844108807104e 0xfc3f688ed105e 0x7441888fb02c6) (w 0x17fa01fc0d5053e 0xfc4d0803f0ee6 0xfc00e8b34807f 0x35614e8390807f)))) (q (q (q (w 0x4f61c7838d1a2d 0x9e64c987751135 0x1dfc11782510721 0xc1c13a834c853f) (w 0x2614397889e871b 0x28ec1bb89ab186a 0x2b2c67182130452 0xc841c58323070a)) (q (w 0xc743aa4321861e 0xc7615d8bb3070a 0xa541c6829f04f1 0x152c142838f0526) (w 0x345a13cc391063a 0xfc09e8279070e 0x4f418e8320827b 0xad4330413d807e))) (q (q (w 0x9e60f28307087a 0xe143be822919c5 0x252c2ac82790716 0x216a09ec03f027a) (w 0x3ea13cc01b0ff6 0x3ee45988ab0b56 0xa7e2bc89d10ce9 0xa7c45382d91141)) (q (w 0x2ba44dc80fb056b 0x9d44ea40fb84f2 0x152c14280fb04a2 0x3ee01f8299027a) (w 0x31cc3d089b913a1 0xd0c1bb81c70af2 0xa4c14282b71482 0x3ec61682950532))))) (q (q (q (q (w 0xfa07dc13d007e 0x2e6a07dc0fb1a2e 0x37607d803f01ba 0x13ac25f84c311f9) (w 0x272c0378db3001e 0x194636801b00e6 0xfc1c581e30502 0x374192830f027a)) (q (w 0xc342ea8b1281f7 0x1df4115854d09d6 0x1ddc1c581e504fa 0x374191803f01f6) (w 0x13ac610828081bb 0x4f62288d3c81f7 0x9d640a88671651 0x34fa13cc2cd1651))) (q (q (w 0x2e3a16cc4ff16b6 0x23cc5d685c708c6 0x1d042bc88bd117e 0xc1e3c18a5711e2) (w 0x30e2186c45b0689 0x2b342e3431d8246 0x6c40d985d28643 0xd0e128827e8647)) (q (w 0x1e721c6c3c70acd 0x14943fa443d9a92 0x17fe3fb8c970ffe 0x145a303c53f0331) (w 0x104c23246758e2a 0x17b42f585331566 0x241c180870b132e 0x119627f88f115a2)))) (q (q (q (w 0x1cbe2048a0d1515 0x29b23a1c1e319fd 0x2eea3aaca730916 0x8640dc47619b26) (w 0x1da642f88770cf6 0x1aca3b9c47513e9 0x246c555477591ea 0x9d23bbc71515ce)) (q (w 0x4a461c42758b56 0x1df606c8b248ef7 0x1dfe1d28487153d 0x22d23d0c0cb1429) (w 0xefc5c647ed987a 0x227e06c8c228ff7 0x2f245ec0d91429 0x231607b80fd05c2))) (q (q (w 0x222a476c42b0b3d 0x23d6456887d0a4a 0x12fa47dca511109 0x1ffa48dc00f0016) (w 0x24a63fb87f51532 0x24b60b8811909c5 0x294249bc0570f55 0x1dc42cb8525066e)) (q (w 0x1e1c47887350e02 0x5c42d5801b18e6 0x6c6aa86889277 0xe8428b468982e2) (w 0x34c43d543a1873e 0x252e0b8887d198e 0x9ca37ec6fd0a49 0x257e0b881d10d16)))))) (q (q (q (q (q (w 0x2da42a3842f0ce9 0x23ae475892c8ceb 0xf342628a491259 0x2b546ac8997018e) (w 0x6c5688acf0e26 0x24ea4b0c1710232 0x43c344493b87ea 0x66c44f496786b6)) (q (w 0xa644a38390913f 0x25840c0818d0f36 0x2586438832f1072 0x258415b81e51335) (w 0x324c68d8b350426 0x175c2ed853d0a92 0x227c3fa892d08ea 0x371c56d83550bbe))) (q (q (w 0x21cc6b4887710f6 0x1cc44cb832f0b92 0x5c400d8ad112fe 0x147c0678b0c83cb) (w 0x22ac22d8c2b0f8a 0x1e1c4ad86f11276 0x89215bc1710036 0x1a0433c816f00be)) (q (w 0x292436c80a90146 0x13141fb83ed06b2 0x4640f9892d05d6 0x22ac3ff8b370d72) (w 0x143415b893b1122 0x18dc4cb895b03ca 0x187456887870cc6 0x14640b8801b0b92)))) (q (q (q (w 0x17f43a340a989f2 0x5c422d8b3703be 0x21bc444888503cb 0x2a600d84f90152) (w 0x138c080819b1871 0x2b444cb8aef08ea 0x2a7215bc1710036 0x1fac64f86b9098a)) (q (w 0xadc3fc87fd0fea 0x24b427184e10236 0x146427c8aef08ea 0x1e1c4ad8ad1132e) (w 0x5c400d80a90cea 0x1eec0c58dae856f 0x2a72286c1710fea 0x33c3e484c7099a))) (q (q (w 0x200c080811b1732 0x11d449684e309c2 0x21ec44c881915de 0x21ec22d8b3702e2) (w 0x1e1c4cb86f1056e 0x5c400d84f915a2 0x185c1668604856f 0x15940f78b8f1652)) (q (w 0x13144c1866b0a8a 0x327c56286b90b8e 0x1d7c52b8b7b08b6 0x1e0c4bf895b0e82) (w 0x13e4568878711e2 0x21842c7801b0b92 0x15e4437880f10fe 0x222405486751106))))) (q (q (w 0xbaa054c171056e 0x246c0bd41ef92d2 0x2b444cb84e30202 0x5c400d84f90336) (w 0xadc4758804856f 0x13e428c8aef08ea 0x5c4054888b0036 0x2b4409c8c788153)) (q (w 0x1174299413982e2 0x1e1c031895b0f3a 0x5e4080813910de 0x69409cc51f019e) (w 0x2b782e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(13,516155),(14,12281692207),(15,1188999232510689289),(19,7969898751338826875028),(22,3837346154078225563665),(29,10603716638),(30,12215115830),(31,12282347614),(33,12987052814028199165977),(37,544755279439118145865691332752),(38,103916399476766),(52,96218006151313),(61,3167086949730206889318536343312767618132377617),(73,708167594684214036332414230550),(76,37782289530698984778358806),(84,8966113035201755594811),(100,1765440742353985554),(102,100066162352191),(104,927827294809727057),(106,846777896358117521),(107,837753103238774817),(109,13577839586020957044783),(110,1499230),(111,8929061886978221924408),(112,71946372038738822674740844661039046670),(125,118759068393638),(129,15089733908563597959195),(130,990912328102273181),(143,163425615864568328805763137546),(144,222849156487367541195838472202),(150,85771571306524),(156,4422075373255149267396792054120510),(157,1558295504352665629),(158,932356183070220359),(172,8929151952371149299727),(177,95663820357678),(184,95),(186,127008760971415),(187,15638249622),(193,86441664338046867269173273),(196,777500098112323837167787278395),(199,3122240455364105195389349438561857214248787978),(204,13355924648408021327914),(206,10671562897),(213,96768768688297),(219,2476797177598539945268245632101397246910517682602154147864),(220,14905419600110310195234),(230,13577515263619357720593),(233,129207784276138),(234,1324114368627277863),(235,62265435778903226459029566),(236,120410617364555),(238,127005338452137),(239,4612208494814343954494),(240,6862873393145009618976),(242,4612231012812346482750),(244,120409074057373),(247,126039482375444899532595231),(249,12765561280205473407007),(254,16309248143),(257,15503999183),(258,1053944579802652841),(259,932342440987377806),(271,264949393987766175309473579026),(273,19949416053143706691321866),(274,10994736874783114616842),(275,10994736881380184383498),(282,8633913992795529773222),(290,10738720910),(291,128452353101016640017219596),(294,1906700021816972425492386522808334),(295,120406858768467),(296,129207784317098),(298,129206173704365),(299,1058472920723620047),(301,1941645),(304,810742502202245148),(306,1026942225169875094),(307,423372453121941519),(308,1819518574713471015),(314,70726772624412777812230184),(315,102816552321087),(316,2535571096775121856218275600728098),(335,13577857559735992901680),(339,842274297200484505),(343,480499473734255568198226914068165044748317),(344,10671595662),(345,34456821090472030252523530),(346,13577857607016536547376),(347,539804122674907717958464372798),(352,1414163272303001626),(356,100066296061983),(361,10671571086),(362,127243722429311588778786836),(364,37783211930970660983504928),(367,96218677321873),(371,16443408573),(375,981884784928833599),(384,4464580491881910616120),(385,119856431865937),(386,119859250438202),(387,309521583627841077189129142312),(388,8633724777281293246507),(389,73148498133946209327890488),(390,1504261105521385542),(398,102815075917981),(399,1414163272302936090),(400,3837346154080440287264),(401,203417369329699),(403,1414162721943142426),(408,133056342933609),(409,8707921672960638042284),(413,1414163272303001642),(414,11585118278274758623261),(415,11142315338119512449038),(416,15089733922307694649371),(417,1058470168991449230),(418,12322906976431257542726),(419,711647909250457630),(437,6973711525362110013470),(442,128658296356969),(443,98967590600824),(444,47524322875161557932398246693529968662),(448,1058448728514674833),(449,1053962173465305238),(454,13208337187767570735142),(462,12765628834200420605963),(464,14832845001),(471,555396320233986056471557229193251877568522),(472,179225630408775),(473,30830265051111517839310858),(474,170157800717126471842226497721177003540511),(475,1040450824827379878),(490,14027440272),(492,819754100107386934),(493,133605361328329),(495,15638012054),(503,129205167055009),(505,4237642543515028428393852107909265964690407458),(510,12175256455500821782538),(511,12175328513094859710474),(512,12175328519691929477130),(518,1585317650597388305),(519,8634058125027915120782),(525,1585333594590093344),(527,1585335794418319377),(530,129207784546474),(542,981897978128842833),(546,819723859510845494),(547,1058459725644046478),(562,1393961288689470898127519739227090081989017626),(565,247606446115881703097323814922),(567,193520221151264),(568,1040418382992457758),(569,14295900304),(573,932333094467453073),(574,37783396497475194570645529),(575,1522266157712302098),(576,1522279351851835410),(590,2914864804417272758289),(593,133605830852786),(596,16443449524),(597,13577366654731286274096),(604,15975159617400802197518),(605,118761349890119),(629,11812593815),(634,986403780672307293),(644,15052993575241854238749),(646,12987435656286382555214),(652,14832844956),(653,1585318751786762257),(655,10671562894),(656,12322848423038628798478),(657,27808245609429035710103574),(658,12765628834750780792858),(659,37783396502000237560561704),(660,6288294709540321106910483858055195),(669,4422090236999097585002861508591761),(672,194620672491619),(673,194621209362531),(674,194621209395299),(676,15705358563),(677,16242229475),(678,16242262243),(693,128658095792295),(696,842274297200484497),(704,13208413748962376736809),(708,13282196222757367775272),(709,15638249672),(710,15638003880),(712,63145347823023719496319548222385512474),(717,1657391190238691376),(722,981886981669904411),(727,14020088509751536091181),(730,500916249595990120877827675837286534676546),(732,15906472108),(741,14942272563556993196059),(756,113811266068646),(760,13724918087124272185396),(761,20605488388509700368824287919824420896),(762,921139219441970303187357958226),(763,16443654356),(764,16443654324),(765,16443408564),(767,104580717454789898750115866),(771,109412029908202684592807978),(781,100067236323391),(782,28991799358),(783,1751936541212688394),(784,87421711761550),(785,1769950939722170378),(786,1787965338231652362),(787,14315123789751604543522),(788,2312442300355490579888528234397714),(789,1823994135250616330),(790,1842008533760098314),(791,15089887040847405711394),(792,6899875013320668069918),(793,2941239),(794,3514655),(795,3547451),(796,119310770569368),(798,247607957310063223079140941863),(799,14499591230488700059682),(800,3350797),(802,3514641),(803,3547409),(805,7464236255726741517752486557253666),(807,3514649),(808,3547417),(809,66800826302568819349110920),(810,3468397757407911215133),(811,3547421),(812,3383583),(816,125356406612143),(817,3547423),(818,14647165183078376472610),(819,14794739135668052885538),(820,14499591248083033849922),(821,3187043),(822,3800452647788931833870),(823,16309330098),(824,3186987),(826,8966176092743700005070),(827,3350823),(828,423370803921633306),(829,14942313105852063088706),(833,14497210449),(834,747786514375139103323181146126),(835,1058470171944501402),(836,73446855641988347275468826),(837,20334755902),(839,3547439),(843,3350841),(844,102816485294234),(845,163425616602537183590800834570),(846,14630715485),(847,16443482301),(848,164713282643592123120496281013406914592793),(849,10067058759),(850,3449143),(851,247607957310063223078939590666),(853,3547447),(854,355810211233259542),(855,423371354281426970),(856,8782674590958385179438610970263566),(857,11437499272096421175318),(858,11437526291494759424041),(859,423371354281492506),(860,1585333595462557769),(861,2170470394864720200476963125854239),(862,86446239594516636052193327),(863,1062978719844098255),(865,247606446115881701997610811420),(868,101166680875153),(869,103916399558776),(870,128658431565990),(871,1089975026223218802),(872,12802463769505168965646),(873,120409073991837),(874,725166411156275228),(875,4237642504136466479389822913818292476390613026),(876,15052993570294320398402),(879,8486285983814104055854),(880,262473514573395310948597170186),(883,1053945129088696474),(884,3383631),(885,4612167955269932269616),(886,232749654376493142173167067150),(887,3481935),(888,3514703),(890,15503999119),(893,1612355193965133894),(894,10588913034053053702170),(896,3514715),(898,2515266406971510306941989988876316),(900,113813011087535),(905,4612095889978104741919),(906,133605831188693),(908,195616893917576365164294520846),(911,119854821253149),(912,96768768680081),(913,133605428518987),(914,8634116677870720508108),(915,828761849050955933),(918,127008761258150),(919,71032804604059206840533146),(920,3416427),(921,117572279118532840689778698),(922,3481963),(924,6789217066325919375504),(925,1058448728514674830),(927,1094501716937040022),(929,1053956124741918895),(930,1035907085977919535),(931,4612167960768430080062),(932,103916332564659),(933,4612231017210392854588),(934,34760565381074805980643366),(935,309521584107551004197323767858),(936,3416435),(937,11745353882),(938,133055538389142),(939,703177750965524787600633831443),(942,24361287742),(944,127008761389254),(945,113812742193233),(946,37782916756028488824389661),(947,12215107647),(948,2609467597515479623713346385846942370609037346),(949,1067482319471222954),(950,109416789780675346681192522),(951,103916399673407),(953,13651540942794041221170),(954,13909362977973501091862),(955,8966176091094768132296),(956,1058472918575866025),(957,120409073909919),(958,10738720913),(959,8966171583096624423118),(960,4612208495364770857040),(961,28186492990),(962,14020376745076430102620),(963,28723363902),(964,1585318751786754065),(976,113810192195737),(1014,73450766964291902237212876),(1021,14497210527),(1114,133605361385670),(1115,13429788191944845393964),(1116,1504246261309063238),(1117,183623744045126),(1118,13892845727),(1119,196819561537571),(1120,125359158403281),(1121,91276186993368266130579473),(1122,65289816399338940839149704),(1123,13245041493941697167374),(1124,126454038577241),(1125,1035911485299957849),(1126,14496096279),(1127,103366643826715),(1128,3449209),(1129,37782879880568483810115601),(1130,62481180615028041365966158995760021551),(1131,1094503917638443206),(1132,125358889861273),(1133,10067058771),(1134,16242221173),(1135,36573806496004065898790937),(1136,36574286111354382004453408),(1137,1693419988130259032),(1138,8486484160886587252763),(1139,2892063),(1140,125358218330257),(1142,1058470171273437386),(1143,3468267126628559273998),(1144,27716730942),(1145,4464634540025644253246),(1146,104580717454789896468922394),(1147,27506014208585616442236954),(1148,3468402267056396288026),(1149,114856586921469712085499964),(1150,423386748853665824),(1151,100067236364351),(1152,126453501706321),(1153,86871082934302),(1154,539769061058762446553242501160),(1155,4464634535077439062072),(1156,3481959),(1157,1049452525919731854),(1158,1058466873409683663),(1159,1040456873416392902),(1160,1053944579131293735),(1161,133605428519114),(1162,114363102445719),(1163,1026940026280878283),(1164,8412692695292820635790),(1165,1769615),(1166,133606435258599),(1167,4464575988281746374704),(1168,1026937277300465809),(1169,91277699689437103546294314),(1170,96218408820878),(1171,819743103312715800),(1172,579421832443497143635309740062),(1173,8670739917045080899614),(1174,12765561280206010277919),(1175,1585318751786704913),(1176,1630361895557636173),(1177,10551947470165694996494),(1178,13651113095330943262770),(1179,648586521364127759),(1180,127558852591791),(1182,133605831123094),(1183,16443408569),(1184,14020088512500382261301),(1185,1657391190573965353),(1186,14027399318),(1187,102266998014131),(1188,232747236229651964539936358414),(1189,12323352861934378106927),(1190,103914385932346),(1191,125356742115481),(1192,1089970077414260853),(1193,87971601793177),(1194,87971601784974),(1195,3984920106667969085457),(1196,36574286102342783025283097),(1197,3514721),(1198,10671571097),(1199,3800308532600788828174),(1201,3383643),(1202,2892123),(1203,8965680620359905665053),(1204,3416379),(1205,2580767),(1206,87421711761561),(1207,127007553347786),(1208,3481903),(1209,4464575987180556722193),(1211,10588710352276196474902),(1212,2547999),(1213,13960339658),(1215,3416445),(1216,124806650757288),(1217,14315123807345938333762),(1218,98967590600828),(1219,423388947876921376),(1221,106393515834328600525127712),(1222,1062978718233223343),(1223,86871888756769),(1224,14497136807),(1226,2892111),(1227,3416411),(1228,114363102470286),(1230,14832607381),(1231,1089984369185931345),(1232,133606166454455),(1234,810742502202212376),(1235,1612355193964904486),(1236,8633787858466026315806),(1238,133055537922191),(1239,1657391190238421009),(1242,819742004069523484),(1244,3481969),(1246,15906513068),(1247,927828394320977935),(1248,3383659),(1250,127007553347726),(1251,120960976576539),(1252,101717040799896),(1253,13825605713),(1254,3449203),(1257,8486484158686758821927),(1259,47524322924691855586246767918727815190),(1260,102816753819802),(1261,1657381842778980369),(1262,247613398103517356855681761290),(1263,3652689537967054798858),(1264,6862832853051513225232),(1265,1693419988129865753),(1266,86869271273502),(1267,486445940266885152),(1270,55617229250801190030196872),(1273,114363102060686),(1274,13651153631026661179442),(1275,1053944579131490446),(1276,3246982782028527960095),(1278,62871706577752443885592712),(1279,767575416430541658444316205106),(1280,134156727894235),(1281,7600896314770914394139),(1282,990912328639144095),(1283,12987070829527897997341),(1284,5829855740959857762334),(1285,66196326350660617758793871),(1286,8412701700842472407194),(1287,183623744045070),(1288,13208332681418425950255),(1289,3121467),(1290,113810192195734),(1291,1711436585663037469),(1292,3948026603128125538351),(1293,1058466322848465038),(1294,1589837195895308344),(1295,3689727159996663791687),(1297,1089968428347703312),(1298,8670996655768945770638),(1299,1094498968359354550),(1300,96218408665131),(1301,1058448728581857422),(1302,8634058125027579388063),(1303,1040456872140914830),(1304,13651108582383788974135),(1305,13577515265820595716126),(1306,125358218535071),(1307,103915594293390),(1308,96218677321870),(1309,1089970077414260850),(1310,114363102478481),(1311,1058448728716075162),(1312,837768498281513018),(1313,56826228947475102713512088),(1314,96218006151318),(1315,96218006151321),(1316,34458075586179676921987090),(1317,8670987648569691291822),(1318,927808051544481870),(1320,1711436585058926652),(1321,133605361270938),(1322,1657393389530382384),(1323,3449191),(1324,127007486197902),(1326,1720487),(1327,1026942225639637192),(1328,13960339601),(1329,936862535503962271),(1331,14094508182),(1332,120410617782426),(1333,102266258841655),(1334,14094557334),(1335,819741997224173593),(1336,1914089222441615402),(1339,15503868054),(1341,102815948423322),(1342,102266796490815),(1343,1053929182612791326),(1344,3023201),(1345,133605361385622),(1346,125358017396889),(1347,3468267126628559306774),(1348,1094498968963555482),(1349,1058466322915647686),(1350,6715398548333900587023),(1353,37783396492988639521259576),(1354,423388948413792288),(1355,102816283861146),(1356,3948017612972844769342),(1357,562999986703908926),(1359,8634067138824709456076),(1361,7505387856700126030729720984199195),(1362,1630371791766306890),(1363,10551947470165694996502),(1364,26599319789814406535397398),(1365,129207784677578),(1367,113260167405649),(1368,127007687565462),(1369,1558314196654440474),(1370,3394610785512663023642),(1371,32039412254177977467813898),(1372,1099011914909311159),(1373,202317388111945),(1374,986376289995956366),(1376,3246987288378746650656),(1377,133604757151925),(1378,202317388120143),(1380,12987052815129656950809),(1381,129205167063215),(1383,28413114347620815381717014),(1384,27918057534),(1385,4612109405175033364509),(1386,562999987106463776),(1388,927840490828922958),(1389,4612208495364099768382),(1390,6789122479188201341073),(1391,1855551773738893372),(1392,127008090243279),(1393,15571149026),(1394,127008761307302),(1395,133605831114962),(1396,28454928446),(1397,3468267139824309649430),(1398,113813011087511),(1399,1769682),(1400,14094557386),(1401,16443416786),(1402,129207784538314),(1403,14832804050),(1404,101716369547318),(1405,3984965145965730922576),(1406,15975159621249294188566),(1407,14094090329),(1409,14351864159359312584731),(1411,8486430115490425069607),(1413,837769597994262591),(1415,1058466873409683661),(1421,232760535631337505000222089233),(1422,133055739748507),(1423,1058470171944542317),(1424,56523923687580202316316702),(1425,8707921672962785788108),(1426,87971601760401),(1428,309517956149306867213540851746),(1429,1657393389530579023),(1430,1058470171944542412),(1433,215511124738119),(1434,102266259095598),(1435,50583441104958),(1436,15503917209),(1437,14020088512500852416604),(1438,13873608934620693921833),(1439,134704402981042),(1441,1089990971088339142),(1442,1666456664482406450),(1443,117570471175457090184601610),(1444,1693419988130259000),(1445,1094504467595583690),(1446,133605831155925),(1447,127558852616358),(1448,87971601793169),(1449,114861530230041754171211821),(1450,16309248216),(1451,113643639274789055085912152),(1452,63144374267366975972841018894749884426),(1454,222108463186019),(1455,37783211930971210739318816),(1456,15503868057),(1457,3724368744495445259213762556098501381221564482),(1458,62871706699349633019265160),(1459,810742502202261534),(1461,14094483479),(1462,15503917206),(1463,133053592027315),(1464,1089973926376063130),(1465,981870484633411611),(1468,202318528970829),(1469,1657393389329047629),(1470,14496194583),(1471,86446239720618523787264014),(1472,120960977158219),(1473,8486484121854260568154),(1474,12987232991552559890462),(1475,102266795712559),(1476,1026942225773822109),(1477,15503917215),(1478,14497136799),(1479,309521584144417456451582492706),(1480,986391685037899933),(1481,1026942225639629000),(1482,127008090218646),(1486,133055538471123),(1487,116562326651030),(1488,8929070911221921120426),(1489,96768767647783),(1490,4280162592940142247998),(1492,4612167960768295927887),(1493,4464575988282283245624),(1494,1657391190574424112),(1495,133605831172274),(1496,53199119357155448965939336),(1499,15436054633),(1500,127558852821199),(1502,932333094467485841),(1503,111611974123661),(1504,1058466323519676623),(1505,1058470170803519662),(1506,1026942225572528328),(1507,14497218767),(1509,63169620981062118423085078),(1511,8633913996085943459883),(1512,73145620441881706022551584),(1513,8412701696994047139994),(1514,13651153627726985224245),(1515,468424944083402784),(1516,129207314809039),(1517,14020088512500852293692),(1518,932354534876692510),(1520,1693419986250702873),(1522,1878064824006098994),(1523,104575551798932480008347677),(1524,8966176092744169619654),(1526,85772108693537),(1527,11437499272096421175334),(1528,711654509138894875),(1529,4612231004014239809561),(1530,3357703783264471457818),(1531,10671497358),(1532,100062605402166),(1533,6862891406993494630427),(1534,96768768655505),(1535,8043492043707663343646),(1536,1058449279075868826),(1537,96218408689806),(1538,1094503917571219669),(1539,100061799997494),(1540,14020088505352482938909),(1541,3468267135425726201894),(1542,125358218330254),(1543,109413152407694),(1544,309521583849251543470790049826),(1545,1044962122311000233),(1546,12214255646),(1547,28413151371729298268962848),(1548,1094478076094881962),(1549,69518842685763405895426071),(1550,851280396406726710),(1551,7708187196958688130282974318657616),(1554,6774904225824438227951665614864398),(1556,11812593834),(1560,1094498968963334326),(1561,1630427866859126826),(1562,1035926881885814886),(1564,10738720922),(1565,1612398074918617126),(1567,1094503917571063974),(1568,1094503917638443174),(1569,837748699420827695),(1570,1630414677014839403),(1571,15369625702),(1572,1026940026213752974),(1573,127558852665510),(1574,1035927977906790439),(1575,13060772240176380764199),(1576,842269349196808334),(1577,6715425585332479049791),(1578,127007485984943),(1579,1094500068474699926),(1581,990912328639144093),(1582,85772108242972),(1583,119856968712281),(1584,26599282932372098632523790),(1585,102264782659642),(1586,15638143144),(1588,4464575988280135458833),(1589,193138595101796551330933891082),(1591,6863008549519725232191),(1592,56524034363536096271450254),(1593,28454928443),(1594,1053962723422486682),(1595,120409074032799),(1596,1720463),(1597,11745362079),(1600,986391685037899935),(1601,981884786002575423),(1602,14631010397),(1603,1089984367642452046),(1606,8486321992267675230262),(1607,53199082463666751791022216),(1608,15638143161),(1610,819750799357239312),(1611,119857371389982),(1612,6789163015433742418073),(1613,1094503917571219657),(1614,1053910488633172043),(1615,37783396438945443992952894),(1618,86871619870750),(1619,115460466360462),(1622,87971601793167),(1623,851272699154243614),(1624,1058472916629209118),(1625,128104850071694),(1626,777516413555760094553181634604),(1627,68916298818366239090573448),(1628,113261912137782),(1629,1058460825156141226),(1630,7600878300365559554063),(1631,15369650290),(1632,86871888592929),(1634,13208386729564038815782),(1636,927827294809628700),(1639,96768767614991),(1640,129207985979598),(1641,539805937133561809179447034001),(1642,10603716655),(1643,127008760987814),(1644,247605237042488134778759692312),(1645,111611974221965),(1648,13356005718149585920047),(1650,32245729223884262799930292821476816203740468232217),(1651,927841589534507071),(1652,1099011913835569335),(1653,96768768680078),(1654,14942425704639981224002),(1655,109415461452999943349174379),(1656,6126025544605040431963892701560870),(1657,15053106169082238533698),(1658,133605830910135),(1659,222109000056931),(1661,127008761307311),(1664,123617129618052973334986786),(1666,34458075586179676921987099),(1667,13577366652532061347888),(1668,127007553347729),(1669,101166882226237),(1670,1914089222441812010),(1673,183632065585166),(1674,20106601885204116591857456178595725346),(1677,4612167957469895024682),(1678,2535548816574497813501294384840738),(1682,262474119626695491017844785186),(1684,549957784193497929607120731413282958934050),(1685,122406174417886809864421391),(1689,86441553765684210439553055),(1690,27716730939),(1692,1089956879851757596),(1695,1711436585662898236),(1696,1058458625931436205),(1697,113811198918822),(1699,20771641890457787794295341075637968913),(1702,708130115142863273691581767702),(1704,486445940535320608),(1705,119856431865872),(1707,206716307021912),(1708,3468397755758845100058),(1709,66497856833787026402918545),(1711,6715024718779040317472),(1712,6863008500583537827867),(1713,55617266144289887205113992),(1714,4243174508307478405146),(1715,1094478076094881946),(1716,1053955570891857998),(1717,128657491050589),(1718,7018496128474099116123375454617626),(1719,67960412135434593772032554043584036886),(1722,1026919682966642856),(1723,837755296490463263),(1724,108203104088588605979025455),(1726,13872987473606244515896),(1727,7600896314764337471503),(1729,8523422702080093708430),(1730,837748699420696607),(1732,99517682008208),(1733,927820693310414895),(1738,6641625096038660710431),(1740,86871888822305),(1741,113259898937422),(1743,981886981401468955),(1744,981883686357368922),(1745,106393072869272050215911456),(1746,10201563225),(1747,10469965917),(1748,113260167405646),(1749,122105197364106410368237602),(1751,12987435652983955357728),(1753,86871620321313),(1754,747781677786245809525953519654),(1755,128656685768782),(1756,37783396497492239417278526),(1757,562999987106603070),(1759,83569125580824),(1762,69520835371025860387258424),(1764,56826155070416369027842188),(1768,8929075406574271570034),(1770,981888633891168346),(1775,133605831155922),(1778,423386748786556960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b642ed8b471add 0xfec23a84631306 0x24b429985df0bd6 0x256c1ac8db903e6) (w 0x2b443c38689132e 0x21dc3fa88390232 0x21c442f880d10f6 0xadc06e85170822)) (q (w 0x14641d084a709ae 0x13e400d80a90986 0x6c59b42b782e2 0x13e405484c3056e) (w 0xbae59b886e856f 0x130c00d84f9056e 0x5c409c42b78152 0xe4414283068273))) (q (q (w 0xd64232830f062e 0x217c00d868906aa 0x20e40b88119101a 0x2cdc43d87f510ea) (w 0x69409c82eb0036 0x130c00d84d701ba 0xe8415b867502e2 0x2a425384f90a32)) (q (w 0x6c27c8b368273 0x2a409c887d0986 0x4e61dd8a848153 0x256c4558ac90f89) (w 0xade0b887871532 0xbae2ac855b15c5 0xc1e0b8897702d1 0x30ca1fdc45b0fe9)))) (q (q (q (w 0xaec59f4465843a 0x177c3b642bb9572 0x2b440ef8a990e62 0x1e52340c17107ea) (w 0x71a344c7a303a2 0x2c6a3b6c2b90452 0x5c44c3489f88ba 0x1a2e0b8868a91d7)) (q (w 0x227a496c0c50d59 0x1db41a7489f82e2 0x1314682476d86a2 0x200c3fc89290bfe) (w 0x24ee0f38bfc8bff 0x1bf60b886fd02d5 0x2a5456889970bfd 0x5c4475845308ae))) (q (q (w 0x258623a84ba8bff 0x8ca4bac4c51491 0x48c4b64977808a 0xc760cd831c92fb) (w 0x1d043b88c1f1655 0x16ac39b89c112b6 0x17fa39bc17108b6 0x24e22ffc5c90d5a)) (q (w 0x35a42ca49878786 0x15d24c4c87d10ee 0x1a024c9c3c303ce 0x215c42e8b35170e) (w 0x264a340c171109a 0x1cdc552899b8a7a 0x215c42e885b07ea 0x31e24d1c4f9109a))))) (q (q (q (q (w 0xe4409f834f0baa 0x163414a8cb3041a 0xf0c0f389930ae6 0x1a024d1c9a306d2) (w 0x1a060b88b35003a 0x1d760b8875d1311 0x265c38d85cb09c5 0x1fd43ae8ad10a86)) (q (w 0x1da40b8885f101a 0x130c23a853308c6 0x34c2088b6d0982 0x17ac2868943150a) (w 0x2b6c38587410bda 0x21cc43d8d6911e2 0x1584438880d10fa 0x36ca3aec1710786))) (q (q (w 0x34c00285ff011e 0x2db448d8429017e 0x17fe27c83a1178a 0x34c260847511f1) (w 0x5242ff84a709ae 0xf0c1d08101027e 0x5c427c85c90eba 0x17fe06984d68293)) (q (w 0x1d7657784c1094e 0x5241a785d5121d 0x268447f816306d2 0x1d7427c80a90d02) (w 0xe9c0b883a10786 0xc743ae84a10a2e 0x14641d089a30d02 0x5261e184f90152)))) (q (q (q (w 0x165414a82131851 0x264c366853d0b1a 0x320c0f2468183ce 0x1cdc3408825003a) (w 0x221444485ab0742 0x13e40a4886f1116 0x63444f414982e2 0x1bfc4dc8b2a8d03)) (q (w 0x21541fa857909c2 0x213442b885d10b6 0x1d4a366c17109f2 0xcac15346ff8246) (w 0x14340c082b68e6f 0xae433087371b92 0x138c080834f0eda 0x2b4447889970e16))) (q (q (w 0xda42a48cf50ece 0x14a441c42b782e2 0x257c421450d960e 0x143454c805f1142) (w 0xd441a782130542 0x1a944b884e30202 0x2b443c18ae9132e 0xaec3b3892902c6)) (q (w 0x10c41b4831d056e 0x13e43668517074e 0x2b9c23a85190152 0x5c40a485490e2a) (w 0x25f455c82ee856f 0x2ea43c08c5f0bbe 0x16ac2bc81e508b6 0x213c44288891106)))))) (q (q (q (q (q (w 0x13e415b886f1116 0x5242a485190152 0x25cc52387b68293 0xade0cd80690f2e) (w 0x19a42d986930521 0x2dec2e085c70b02 0x1d0452b84c50996 0x23c43c18b37031a)) (q (w 0xadc3f880cd0e26 0x21744258851106a 0x5c42bc845b04be 0x1ddc42a853d01ba) (w 0x146427c83a10cea 0x216c42688530292 0x2bda066c1710152 0xa1c68a42b78942))) (q (q (w 0x247c46a84c50577 0x145c208845b166e 0x1d7c52b86b9056e 0x23c43c1895b0e82) (w 0x7441a8b870f0e 0x33459a867510aa 0x2144425885d10b6 0x2a427c880b109a)) (q (w 0x2632066c1710292 0x145a177c42f0846 0x3340a482ef056e 0x2425a80f48a1b) (w 0x176c3ae84d7127e 0x514271847515de 0x13e41a78101027e 0x4fe0b882b706d2)))) (q (q (q (w 0x23c14289bf04dd 0x135c00481a50e6e 0x71c5778c790eba 0x35042d182130baa) (w 0x10a415b831d0eee 0xae42118431085e 0x2ba44cb8971027e 0xc7447f816315a2)) (q (w 0xe8415b851702e2 0x143428c80cd0292 0xe9c1d48516819b 0x12842568ce8827f) (w 0x4fc01f80cc828b 0x1592066c1710a1a 0x84c0e8805f118e 0x108c17785a3104a))) (q (q (w 0x15e429e8517085e 0x1fdc3b38883056e 0xc741d086750eee 0x22040a485191112) (w 0x20ec054884f10de 0x74412413f819a 0x4fc0a2851705de 0x2a40a480cd109e)) (q (w 0x5c46e2401d82e2 0x3360b888f88153 0x138209fcbff0ffd 0x5160b883f50da2) (w 0x2f6a0a4cc8710f5 0x5a215bc2c11426 0x5c40b6416982e2 0xbbe0b8853882db))))) (q (q (q (q (w 0x5aa1d0c1710a69 0x5c40b7416b82e2 0xea60b8892e82df 0x138a217c17109c9) (w 0x5c4270443182e2 0x13860b88536895b 0x139a271c1710a65 0x5c421f44e582e2)) (q (w 0x11060b88440887f 0x23ba221c1710885 0x5c44a444e782e2 0x145e0b88a948a1b) (w 0x2a4a28cc1710a35 0x5c446f451b82e2 0x14d60b88aea8a67 0x23c229bc17115f5))) (q (q (w 0x5c4483453982e2 0x18760b8861c8ceb 0x2b42366c1710f05 0x5c43c346d182e2) (w 0x1da60b88ae88ebb 0x2a1a33cc1710cf1 0x5c45b1477782e2 0x1e0e0b88d348f03)) (q (w 0x255a0b1c17102c5 0x5c447e478782e2 0x231e0b889fe913f 0x1d1a46fc17117cd) (w 0x5c43a6474782e2 0x23be0b88ba48e9b 0x31a2470c17111c1 0x5c447948f182e2)))) (q (q (q (w 0x60e0b8818291e7 0x309247cc1711709 0x5c456d48fd82e2 0x24a60b88b34920f) (w 0x31ca35bc1710d6d 0x5c468d492f82e2 0x16460b885909293 0x1baa4abc1711431)) (q (w 0x5c41da46eb82e2 0x26860b88c1e876b 0x302a32ac1710ca9 0x5c433649a382e2) (w 0x99e0b882668cdb 0x1aba4d5c1711ab1 0x5c46d146af82e2 0x26ce0b88dae9363))) (q (q (w 0x1ac2070c17101c1 0x5c437646b182e2 0x26de0b88d648ddb 0x9322f9c1710be5) (w 0x5c4016424d82e2 0xc2e0b8830a805b 0x77a4ddc1711755 0x5c464f41df82e2)) (q (w 0x14860b885209387 0xde2049c1710125 0x5c4503437982e2 0x262e0b8898a939f) (w 0x275a180c1710601 0x5c456949d182e2 0x75e0b881d693ab 0xc8206ec17101b9))))))) (q (q (q (q (q (q (w 0x5c416c432182e2 0x275e0b88b5e85b3 0x247a4f4c1711bc9 0x5c401f491f82e2) (w 0x27ae0b88ace807f 0x1e224f7c1711a99 0x5c460b478982e2 0x27c6380875c82e3)) (q (w 0x2fea4fdc1d10a19 0x12b24ffc169154e 0x15c0b64a0787d6 0x26b600589ac9427) (w 0x1b62466c8cd0881 0x1712263c4c7099a 0x1c2c3a084e1083a 0x17c22044cd88c2))) (q (q (w 0x114c27e84e09433 0x293e233807e9443 0x5aa236c42108d9 0xdc3164a5b820e) (w 0x2996270843f19e6 0x29ce32c870b05dd 0x277253ac9ef08b6 0x138224dc49b0136)) (q (w 0x26c0b44a79932a 0x138a04dc0c101ca 0x1f1a543c75d12b6 0x18c1584a8f819e) (w 0x1f1c0ca87a70563 0x6445474a918196 0x28ea547ca910fca 0x36ec43c4a918652)))) (q (q (q (w 0x2a461958a909527 0x20040c580d30f8d 0x25141d54a8f951e 0x12bc07680970852) (w 0xdc4364815702a2 0x251644b829b008a 0x28342348a93110d 0xf8448b88b10756)) (q (w 0x3f404b801b0986 0xa7439b802910b2 0x225c05b80b51476 0x374248bc9451522) (w 0x245c07a81510052 0x28ea48bc9451522 0x2d40a580d581aa 0x1c9c51d4a939522))) (q (q (w 0x2a4c07a8029010a 0x1f944a28a91122e 0x20040c681870f4e 0x1c9e547818102f2) (w 0x5041c8808501e9 0xb2459b4085828e 0x2e4c225803f10f2 0xa64040808909f2)) (q (w 0x28ec1b7839102b6 0x3e4014802b0986 0xae548889701ea 0xac0a180b501a9) (w 0x232015ca91010a 0x3b4078803f9236 0x3dc46080968103 0x21407984bc810b))))) (q (q (q (q (w 0x1b24040815b163a 0xac14d804506e2 0x61c3d387e5112e 0x1c9c5478181031a) (w 0x130c27f8a868057 0x15ca040c0fd1162 0x19b44ed88a30aee 0x211429c828b0e82)) (q (w 0x21e44cf8081064a 0x34001801b105e 0x1e9c0378071001e 0x4940ce8859110e) (w 0x2060be804f0246 0x1f940c980630f4d 0xac400817d0102 0xae54781810e4e))) (q (q (w 0x6544008b250f4d 0x2a3c01587c70316 0x21c0ad402b8302 0x226331861c8103) (w 0x25fc36840d582de 0x54c07780968283 0x54e10e8678828f 0x116c17789950881)) (q (w 0xf841ee8a8a82df 0x335414588c28593 0x4a4279432582ba 0x103e207844e87c3) (w 0x1c9e379866302d5 0xbfa461c0090899 0x1c9c21f49178556 0x251602a816a8e4f)))) (q (q (q (w 0x1a1442a866d1069 0x25ae4b5831e8d0b 0x24e04989ff109d 0x173c4cac9cd0d99) (w 0x27fe27c84e093b7 0x259a547c9b90ed1 0x2f9436849678a0a 0x6bc0d985989527)) (q (w 0x60e0848182952b 0xe82538ca710ed1 0xfd43404a9d89fe 0x2a861b483508d03) (w 0x2a9e11482931851 0x2b7a556c7350ed1 0x11ba55cc5ab0a72 0x119c2704abf89fe))) (q (q (w 0x2b2622d82ee958f 0x350a566c501085d 0x1bc43ae4acf83ce 0x29c61fa8a7095a3) (w 0xd32081c10302d5 0x28744e742338466 0x2b4e27f88ea943b 0x2b5e00d82771069)) (q (w 0x9c413983091885 0x123c01989dc8613 0x26ac46f81f30146 0x1d7431a816b0e02) (w 0x145c1e681070eee 0x104c1fe41f391d6 0x116422a86d8879b 0x104e28788ea87fb)))))) (q (q (q (q (q (w 0x2b3222ac3bf1459 0x17844834459821e 0x11341ee8b9291bf 0xd7c31343dd8896) (w 0x2ab42cc444b86ba 0x1dbe06e876e945b 0x19e2556cafd0c39 0xc643d44acd8556)) (q (w 0x164c4334adb8f16 0x28ba56fc3950732 0xec2574c897017e 0xdf401d4aeb8792) (w 0x2bee2108b6495ef 0x4e257ec05f141d 0xf9c52f4139873e 0x12fa1f3c0f501f2))) (q (q (w 0x116c2994a5f8012 0x239e47381689603 0x1432040c08b0101 0x6a404b408b80aa) (w 0x2c16507887c8a1b 0x1f0a584c45b0dd5 0x2012586c7fd0316 0x2c463ff87f51656)) (q (w 0x11b2589c4211975 0x325c475446d87c6 0x5060a08a50962b 0x138258bc22f0b41) (w 0x2244994a819502 0x1da44dc82b49633 0x1a0627f8680856b 0x2a9222fc45f0881)))) (q (q (q (w 0xf2c2e04b1b87d6 0x2bdc06a43c7878e 0xfbc20740d582ba 0x3640bf8129077e) (w 0x1d603a82ed04ee 0x1d400d88531469 0x2a0452a40758076 0x1cea540c87d1b52)) (q (w 0xd94600817303ce 0x21343bc8aa715b2 0x84c67241738036 0x17b4142828d1852) (w 0x21f454085ab1a8e 0x1f64406885f10e2 0xc6447088f105de 0x339c0c0887b0f76))) (q (q (w 0x5cc43b8d9b05da 0x272c43d83190152 0x1eec0d0879b0336 0x1d41768ce7033e) (w 0x10241f040758076 0x2a627c85011906 0x1b7c41785771239 0xc6426782af143a)) (q (w 0x2a456388331062 0x1ecc4138821100e 0x6843c981810c36 0x207c13b819b0fa2) (w 0x2a61bd82ed0036 0x149c23580391549 0x234c2c2835f19ca 0xdec00d85ab12e6))))) (q (q (q (q (w 0x17b42f084cf143a 0x1c2c4e0831908fa 0x209c403850f0086 0x1e4c0c0861b0f66) (w 0x9dc0cd87d10342 0x20b4176801b103e 0x20c41bd88330152 0xec03a837b1046)) (q (w 0x10e01d80dd007a 0x57403ac0dd0ecd 0x5743b340438086 0x113c210844c8153) (w 0xbb60d0847a82e7 0x6a414e832b0721 0x11f61bf89ee88f7 0x296a36fc37b1245))) (q (q (w 0x318402147938036 0x9361bf824c903f 0x27421bcc37f06f1 0x6c4f5482382ba) (w 0xc1e1be830691a7 0x7ca081c37d0205 0xe8c09c41f38036 0xdf61bd895e8273)) (q (w 0x242a1bfc37f14e9 0x24e462a820900e6 0x122453b43a38782 0x2e2c1e187609217) (w 0x248e4908a60923b 0x1bd41de8d831321 0xd642d7495f95ca 0x24de49b88048b5f)))) (q (q (q (w 0x34644f80d10a2d 0x200a4b9c5b91645 0x1ebc3fb880517e6 0x1ef4062883a93a3) (w 0x27be18c867493d7 0x1fd443781191099 0x8ae1158c28943b 0x222a3b3c7671629)) (q (w 0x296e43e8b05193a 0x21bc3cd818d0e25 0x232c302479b8fea 0x232e36688d10cea) (w 0x29d63fe8b491005 0x1d720f9c50103e5 0x5aa53bc9b312b6 0x13fc43e4a7394e6))) (q (q (w 0x2b6618c8b009503 0x4c40aa4b059112 0x2a06540886e962b 0x171c2e1845b1b6d) (w 0x134418d86a0963b 0x9e469f44c98992 0x33ca13cc4c50996 0x13461d082ef08ae)) (q (w 0x3662350c04d08f5 0x26ec4014b2386d2 0x6041c88ca5061e 0x24ec3fe8b230076) (w 0xca4590493b8532 0xd9c5b34b238722 0xa643508b2306ca 0x2ec2350c1811276)))))))) (q (q (q (q (q (q (q (w 0xfd421f493b8042 0x3f417080f69647 0x4245f887d4964b 0x1aba593cb73109e) (w 0x358441d4b2f843a 0x1f9c47987e09663 0x2cfe50f8562966b 0x2d0618c80dd0fa5)) (q (w 0x725adc9e910f5 0x140421e4b5f94a6 0x10f628b889f1992 0x18ea5a0cb410f59) (w 0x5ac527801f1606 0x198c32380e104e2 0x7e02a828b0d1e 0x256c563813500f9))) (q (q (w 0x12f203ec4670c8a 0x1cb2070c48509a6 0x151c1dc8c9b1322 0x215c29f8854826b) (w 0x191664688428c77 0x1cb65e082c90755 0x89a1e8c3d10935 0x15e46bc42278cfe)) (q (w 0x293e1b28d668937 0x5125b1c3651831 0x65444f414589fe 0x32b455e4b6588ba) (w 0x2a3c2e34abd824a 0x2dce4f28a7496d3 0x22bc45884ab1151 0x96c2cf44ab9146)))) (q (q (q (w 0x108c4bd4b75977e 0x2c4f944238852 0x10bc248848093e7 0x1d7455b870109ca) (w 0x1f62240c0431356 0x29843ec4ab7889a 0x2dde228845b025a 0x116c0968d090fb1)) (q (w 0x13cc6424b7b88a2 0x131459b4b8589f2 0x2d5c1e34b8b8a0e 0x2d5e35c84cb0b06) (w 0x2bba5cbc4c316f9 0x440ba4b999bbe 0xf0c1ef890e82eb 0x243e57181750fbe))) (q (q (w 0x2cdc0c088c518b9 0x12243ec8c8511d6 0x2e64606893d0962 0x3c00987df16ee) (w 0x5f449287d08963 0x3c258807506f6 0x3743e980150026 0x9dc03789248963)) (q (w 0x1d41bd87d50fa2 0x231606e87d30036 0x2d043d68d990a65 0x14ce3f38b7701a6) (w 0x24f6228845b156d 0x14ce00b80d90a65 0x7f42618c85150d 0x14cc0058b77097e))))) (q (q (q (q (w 0x243c3f084b1118a 0x258c503859e8a67 0x14dc3f1870b0b52 0x1f6c6428ba909c6) (w 0x11d424487d90986 0x24f45cc8c0d097e 0x12c4299800d0022 0x1f7c48787e10af2)) (q (w 0x270a258c7e90fce 0x303425f87d90986 0x142ba88c50fc2 0x12c40048003000e) (w 0x163f387df0fd2 0x83e1f4820f0b19 0x113c14580670f19 0xe8c1e08a550fa2))) (q (q (w 0x1cd455283eb16f6 0x152429c87690e82 0x17a21e0c53d0b1e 0x14e43a085c7050a) (w 0x4b4036893c87d3 0x7240e887d107d2 0x295c37d8565075a 0x3743e9853d0d9a)) (q (w 0x151c3f087e70af2 0x143ec83c10fc6 0x16cc6808b488783 0x17042c086d9171e) (w 0x1d7c52b84cb16f2 0x1b344e18b8b0e82 0x151c3f085790a72 0x1f9c3eb87cf0fba)))) (q (q (q (w 0x3743e980050a7a 0x2a921f4c3c108b6 0x1cd427c8c850e46 0xfa43f1876903ca) (w 0x1429e87e70782 0x67c4da40058fd2 0x2d041e0c0dd04ee 0xfa600d87d50fce)) (q (w 0xf0600d83c10fa9 0x2c0446281e70fc1 0x9dc1bd81810fa2 0xf043d680dd0fa6) (w 0x6c02187d507d2 0x1600283e98fce 0x23ac378850b0f01 0x1d1c3e687130eba))) (q (q (w 0x1f741e0851f0fd2 0x1f9c2bc845b0fae 0x2db41df87e10fb2 0x34c25f83ad1236) (w 0x1f9c62e84c50996 0x11d454944b18986 0xb1c59e8b288a67 0x237c54987410ebe)) (q (w 0x12f423a85390e96 0x132c298852d01a6 0x31743f48d39098a 0x143f287d70f9e) (w 0xb1e25884c30fce 0xb1e16383c118b9 0x1bc0f18c7102fd 0x30445a98d0083c7)))))) (q (q (q (q (q (w 0x116c59b8b8b19e6 0x160c3b887410626 0xf0629c875f0c06 0x1c2c27185bb11bd) (w 0x2dec2e244b18a72 0x30446808615047e 0x160c258850719e6 0x1d043af87710c06)) (q (w 0x2cd428d85390626 0x3743e987e91a72 0x143f282c707d2 0x1f5c3e787dd0fce) (w 0xb1e3b585a0800b 0xcfc36f8d2b19ed 0xdf42a1433f843a 0x189c0dc866b1a56))) (q (q (w 0x338419f82870512 0x1d1c402433f843a 0x1d2434f85da87d3 0x15d61f58a588a6f) (w 0x12b2391c0111819 0x1bc4fb476b92ca 0x1b642f781b88f03 0x2b5a2bdc57b0afa)) (q (w 0x24a22f7c27714d6 0xdec01e47cf970e 0x20c23ebc0dd00ea 0x1ecc06e881d15b2) (w 0x60402187d70c36 0xb4a3edc0dd0bde 0x14945918101009e 0x1c2c4b186e9105a)))) (q (q (q (w 0x68464a845d09c2 0x13640cd8c850086 0x37403a85ef0302 0x151c48e42d38fae) (w 0x20c426782af105e 0x13843ed882b05a6 0x10c0d08c9508ba 0x209c0c084d9190a)) (q (w 0x186c3d988071042 0x17bc0cd87d70fa2 0x9da157c07501ba 0xb4e15780dd07de) (w 0x6040cf89590f6d 0x37a3ebc0dd106a 0x216c41a89270632 0x2c2c28f40df8036))) (q (q (w 0x116c3eb80df0fb7 0x374021885b0bc2 0x6c42c80750266 0x10d61f5843481bf) (w 0x37e27f80df055d 0x215406f85471325 0x37e157801b05a6 0x1f540cd8b0b0489)) (q (w 0x1d400d80df05a6 0x4ba06fc2af01ba 0x3640be817f0336 0x136406e8b0b02ff) (w 0x152a169c2af00ea 0x28ac330834316c6 0x33440378343845e 0x136406f856105a6))))) (q (q (q (q (w 0xabc021843700ea 0x30c05889dc81bf 0x1fc07380e900a6 0x662a980190b0e) (w 0x11aa029c4cf1155 0x29c08f81f906ba 0x165c2e286190062 0x14942568a9515be)) (q (w 0x27044dc897f1646 0x1c4438686e912c6 0x97c0ae801b0e16 0x66c64280df055e) (w 0x10dc0d089cb09b2 0x1d406e82d304ee 0x16ac02183f50aa6 0x14c058c46f00ff))) (q (q (w 0x32140c080df0086 0x37416982770336 0x354208fc4d900ea 0x66c64281810b56) (w 0xb4c13b804309b2 0x14c157c07501ba 0xaba08fc11f01be 0x37c3e284e100fe)) (q (w 0x66c642819f0302 0x10dc0d089cb09b2 0x37416982770086 0x2c4021407f80ea) (w 0x9dc0cd8c850302 0x136403a80dd05a6 0x29c086861e8163 0x17c20b8c8f702e2)))) (q (q (q (w 0x124c36c85830e66 0x187a235c75b0aa6 0xfdc2358bf50216 0x189c317817107da) (w 0x184c1af835d03f2 0x272c0c087650f0e 0x1fc08f8043086e 0x25fc43388150aa6)) (q (w 0x1e943f1840d0e1a 0x321406f80b10342 0x37416982770336 0x16220b8c4d900ea) (w 0x3a42bd85ed07ae 0x112c18880af05b2 0x18ac316872b0c4e 0x3a62a986230c3e))) (q (q (w 0x38c23c83d71651 0x2b4061843106ba 0x47c0c0810b0eae 0x219c40a884300fe) (w 0x258c38b86570ca2 0x1e943f1840d0e16 0x321406f80b10342 0x37416982770336)) (q (w 0x2b60b884d900ea 0x10c1fb810d11ed 0x47c05680e881c7 0x194443388151086) (w 0x1c5c0b885b10b66 0x1e9426c8c85081a 0x2c43f180e300fe 0x6844e580df0336))))))) (q (q (q (q (q (q (w 0x60403a8043086e 0x2b606e82d304ee 0x16f405683150031 0x191c32881710b62) (w 0x1f8c3d2840d0e2e 0x2c4421881510ce 0x66c642818101be 0x10dc0d089cb09b2)) (q (w 0x37416982770086 0x6603f811f00ea 0x189c22580af00f5 0x1ee0c780c30c3e) (w 0x195c03d83191155 0x16cc2d8828f0ca2 0x279c0718bd70e2e 0x22443f187a5081a))) (q (q (w 0xabc421881510ce 0x272c03f811f0032 0x60406f8043086e 0x9dc0cd8c850342) (w 0x136403a80dd05a6 0x6cc0cc88148033 0x2c0c0b4407b835e 0x2d64332407f8036)) (q (w 0x16542c981af0072 0x1a5433586710a86 0x154c2bc82910d22 0x1cd44bf823f03f2) (w 0x1da436886eb0e8e 0x118c67940ad8b56 0x192a057c517113e 0x1a2c13740b1951e)))) (q (q (q (w 0x94456540c382b2 0xac24e40df845e 0xa0c037880100ea 0x40456781e710f2) (w 0x1b3c56583511446 0x37c2a5822f0ef2 0xdec63b882e81c7 0x6444380dd108a)) (q (w 0x6c42c88b100ea 0x119c20988b081d3 0xc740d087e50f4e 0x42e01580e90ef6) (w 0x22c43ae895b083d 0x5ea086c0e90f4e 0x221c086806b0342 0x2d42085c02b0216))) (q (q (w 0x104c3f2411f8342 0xe440c088b10336 0x42c08f899f1b12 0x6041c8410b81d2) (w 0x1df2086cd89021a 0x221c08681598342 0xafc16b810b0252 0x22ba085c0dd16de)) (q (w 0x3a429a410d8632 0x374422810d018a 0x43608588010542 0xc94126807d0d19) (w 0x84c03ec0550516 0x6943d387e516e2 0xac40080dd0352 0x167452c887882e3))))) (q (q (q (q (w 0x335c027805f0a9a 0x74434788a304de 0x84c4d1861d0392 0x5c41c8828516e2) (w 0x20bc074810d0f8e 0x2dbc0858801108a 0x37415f82d7037a 0x5c64748878821b)) (q (w 0x2fc331816b00be 0x3a444b87770c3a 0x25120c7c02b0202 0x3a40c787a70112) (w 0x4040858801105e 0x1872085c02b021a 0x2512086c66301d2 0x2fc0b84185830a))) (q (q (w 0xac0b5816900be 0x3a444b81850f4e 0x21e20b8c10d105e 0x49c02f80bf0eaa) (w 0xac54b816b02d2 0x4340b887e501d2 0x27b2086c10b105e 0xac074816d017e)) (q (w 0x114412b88a282e3 0x11bc27081d110f2 0x19644b8870b04e6 0x1b9c02781710cbe) (w 0x1e9c4438029191e 0x84c287807d0212 0xd941c48385070e 0xd4c3f283670d9e)))) (q (q (q (w 0x22c40158a97069e 0x20bc074810d0202 0x1f608580dd108a 0xd34109828b0185) (w 0x1e9c085882f01d2 0x1b3c5488c988187 0x2854061819f06ce 0x6744ae81230196)) (q (w 0x1f603e8801033e 0x211407480c509cd 0x187a061c7c701ba 0x9bc04e81b9042e) (w 0x1614072867b1306 0x118c23085bf0596 0xc0434786510932 0x145c44f853513de))) (q (q (w 0x22bc26783190c3a 0x3a444a8869102e 0x1f43e380dd108a 0x1ac5fb409d905e) (w 0x2b1c43c87a70197 0x3a43ae895b08de 0x48c50a843c821b 0x3a43be81790252)) (q (w 0x1e9c233889e82e3 0x22bc26781710342 0x30c400809d017e 0xac03e87c701d2) (w 0x30e28788b0813b 0x30c3f281230c41 0x274027802b021a 0xda446787768187)))))) (q (q (q (q (q (w 0x187433181830fca 0x2114062810b01d2 0x30c400802b01ba 0x436443807d0f8e) (w 0x5c607481010eed 0x4340b88a250dcd 0x314027810b112e 0xac43c80dd108a)) (q (w 0x274061880100be 0x1f603e87c7105e 0x184c2658497143d 0x269c24084ff0b56) (w 0x74445788b1015e 0x431688a30dee 0x13c02d80c715d2 0x1ddc4d58a5712fe))) (q (q (w 0xac36686d11632 0x3a444a8869102e 0x46443c80dd108a 0x1f442c8801105e) (w 0x67c3d0409d910e 0x22ba085c8790187 0x2b54458410d899e 0x1f1c01580e9021a)) (q (w 0x4343e3410b8216 0x42e0858886821b 0x2720b8c07102fd 0x13fc458409d8216) (w 0x66c3be899f11d6 0x42e01580e9086e 0x42c3f2850108dd 0x3a43ae895b0056)))) (q (q (q (w 0x21640158d328217 0x1d7431a888700fa 0x5e6074882f013a 0x2740bc810b1001) (w 0x4944b6409d910e 0x22c428787e50217 0x23ac44f810d013a 0x43622d80e90056)) (q (w 0x125420a83c91305 0x27a4507846f1432 0x5ac581805f08b6 0x1d7431a86f112b6) (w 0x434400805f0056 0x3a444a8869102e 0x436417807d10b2 0x7c3f2810b1001))) (q (q (w 0x205c23385190826 0x2e5200fc0e910d2 0x3422085c4c301a6 0x3a4085889f08a2) (w 0x16c353410b8056 0xa1c144837d076a 0x292c45484ab043a 0x200408588a30a96)) (q (w 0x7c3d381a90f42 0x211444a8869102e 0x43443c802b01ba 0x24bc4dc861d013a) (w 0x1d744ad88b110b2 0x7e074807d105e 0x1abc123802f0081 0x16fc317821504de))))) (q (q (q (q (w 0x2bc18089430c82 0x182c30783a9113e 0xc64287850b0bda 0x1f1c5e889e3099e) (w 0x25c44ad88d1003e 0x24bc3ae86cd1372 0x216401588af1162 0x205c06e884500fa)) (q (w 0x20bc074889510d2 0x13ec22b86d8803f 0x28842638517113e 0x228a020c75d12b6) (w 0x4c50d407d877a 0x13e45c08a0e813b 0x1ddc05184e48217 0x4363ae87010226))) (q (q (w 0x10fa0a3c1a3028d 0x13c41f584f914f2 0x27fc277417989ee 0x1c9c32c83eb0e16) (w 0x5e60bc810102d6 0x60e00f8197148d 0x616008800b0e75 0x288a0c7c45b0825)) (q (w 0x117a0cbc01f08ce 0x2b443c880100ae 0x2ae41d68bb90306 0x133c2fe856d0f8e) (w 0x1f942bb88af0662 0x22a445884130e8e 0x1bbc00f825f0a9a 0xac074889f0ed2)))) (q (q (q (w 0x6e41ab8858815b 0x16f430a823f1596 0x7c44a881703f2 0xa8c60888ae8307) (w 0x38c4228859196a 0x171430885b301ba 0x7c12f8869102e 0x1b444b485390e82)) (q (w 0x666458858f01d2 0x6640c185fd115d 0x227c24a85390ee2 0x21a4676867f015a) (w 0x225401580e911d6 0xa8c65a41839162 0x374071884510b2 0x25a42c7801f04be))) (q (q (w 0x22ba071c0e90da2 0x182c071862f167a 0x17042e386110482 0x33b4679867f0306) (w 0x234444a8869102e 0x23ac29c87410d9a 0x22c4056802b01d2 0x2b426588ae815b)) (q (w 0x2b601580e9113e 0x171c2e282c31821 0x205c14982951476 0x1d04142801f10d2) (w 0x2b447584950a72 0x22c401580e9113e 0x116c43c402b915e 0x269c03e40ad8056))))))))) (q (q (q (q (q (q (q (q (w 0xa0422681c9075a 0x1b3452b801f00da 0x22bc0cb845101d2 0x1e9a00fc0ad0056) (w 0x7e015801f08ce 0xae20483bf0e11 0x1f610481ff0ae5 0x2b650980571199)) (q (w 0x7c071c4890311 0x60e1ad874a81d3 0xd120c4c5e11571 0x2e8c19d419795a2) (w 0x30fc00f419997de 0x13ec27e89828347 0x91e10e83b4842f 0xbfc06a833906f9))) (q (q (w 0x13043dd80bf00be 0x7442b483ad1436 0x30c429e85470f86 0x12243db87b503fa) (w 0x1da4484861d0d56 0xaa419f424d81ba 0x1a3c39a82ab0546 0x95e30e8769048e)) (q (w 0xaac56689c71525 0xfac57e87ba851f 0x173c29e8bc31496 0x1d7436686f1139a) (w 0x365452142a38f66 0x344a154c0dd0302 0x1eec37785a300be 0x95c530892f0f8a)))) (q (q (q (w 0xa6412d87b30462 0xe440ad80810f6e 0xb7417182e903d2 0x1efc3dc87b10382) (w 0x1f2c06e89270f6a 0xb4e2448af2855f 0x1ebc15785f90bf6 0x17e2157c1810efa)) (q (w 0xabc1b782e705a6 0x77c12687c4855f 0xe440f482990f66 0x17ec49f85f705ba) (w 0xabc27c85130d3e 0x1f2c06e89270bbe 0xabe0c0877d0f5e 0x130c59b8a610f75))) (q (q (w 0x249c24483db15de 0x1eea169c4f901ba 0xb2626182c9166e 0xaac16cc53315dd) (w 0x2e24164801f0f6e 0xb763da84f90f82 0x49c1a782a105b1 0x77c3e282c905ba)) (q (w 0x249c169801f0bc2 0x13e406e87c90f96 0x2682164c7c11712 0x14c429684c51822) (w 0x1c2c2f0851b0c0a 0xb4e29c87710ebe 0xd8419782ab0545 0x1f1412186670d8a))))) (q (q (q (q (w 0x1ec40ef874b120e 0x3743da81330f7e 0x141c05842438bc2 0xa1414c82430a5e) (w 0xb4c18783170722 0x1f2c49387b90f62 0x7c06e87b50302 0x1ecc1268a9e8163)) (q (w 0x20414c8a61008e 0x251c16d839102b6 0x2c424485db18b6 0x37449387c90592) (w 0x604157877d0f5e 0x316c4a340b18586 0x23040fe80948487 0x12242ed8aef0486))) (q (q (w 0x2d142b742438f82 0x232c4e682a5049b 0x7c2f086cd05a6 0x804106820b0486) (w 0xaa414e8391061e 0x1ee43d880b10f92 0x1f2c06e89270f6a 0xabc0c0877d0f5e)) (q (w 0x122429b80e28163 0x40412740e386aa 0xaac4db874b0ba2 0x2734071801f0bc2) (w 0x1f2430e86cd0c6e 0x2c41aa83690f6e 0x37449387b5055e 0x36ca058c1810f96)))) (q (q (q (w 0x2c60c080b1157a 0x3664071c77d17d9 0x2862058c1810162 0x1bc426180bf0976) (w 0x1d7459b80d508ea 0x1ed402f845b019a 0x189a105c7af01ba 0x2d1c35b82f9059a)) (q (w 0xa2411c821b0d4e 0x1f0c60d866d06fa 0x1ec406a80bf1562 0x187435587bf0f72) (w 0xeb44d387c88487 0x29643e181d1089e 0x10bc1f58243009e 0x1d7452b84750e02))) (q (q (w 0x249c3da86cd019a 0x1ef408c818101ba 0x249c10587bb0162 0x1ef408c818101ba) (w 0x6043be87af0162 0x7be0f7801e8417 0x341a121c119136e 0x1f0c46582910af2)) (q (w 0x81431f8c410d26 0x1ec40f6820d0402 0x1ecc29c87410f7e 0x2b0c4d24205861e) (w 0x2724169801f040a 0xd641ab8391061e 0x33423a824306aa 0x1ecc14c87cb09fe)))))) (q (q (q (q (q (w 0xcbc03c87b90f62 0x1b443be87af0232 0x1ed43e480b10f7a 0x8160c080dd124e) (w 0x1ef41028dbf0415 0x15c41c42058162 0x15c43d420b8f2a 0xec44f42438f52)) (q (w 0x200c0c687a8849f 0x20ac1bd88408523 0x229c14589fa8547 0x177400f42a980aa) (w 0xb2629f801e855f 0x7a16cc4a3003d 0xb2451642dd8bb2 0x22ac2a4840f175e))) (q (q (w 0x2294109822f0696 0x113c1f584370086 0x350a164c3bf00e6 0x1cc44d82c90e46) (w 0x286c51a81308593 0xb9e1df80731136 0x164c2e7860d1165 0x1b343b489cd0e6a)) (q (w 0x7c155853f136e 0x103c3a18c31108e 0x10c45288ab0a92 0x113c1f58101086e) (w 0xb9c42d83bf00e6 0x2240b542c98592 0xb2656782c88113 0x28da173c0731471)))) (q (q (q (w 0x1a641a8837700e6 0xa643d442e785ce 0xb2616482e685d3 0x226c33081ab0d95) (w 0x2220d5c3510d32 0x16c4483408980be 0x9ac55642e78a06 0xc561bd8acd0556)) (q (w 0xcc63448059160d 0x7a19fc489003d 0x175c00f42b98572 0xe162ed801e868b) (w 0x15321c3c547003d 0x175400f43898b92 0xafe2e482be8753 0x7a1ebc5c90915))) (q (q (w 0x121c00f43db890a 0xfde529801e87db 0x7a206c5c90a95 0x2b9c00f443d9512) (w 0x117e2e48b428897 0x7a235c8d7003d 0x2d2c00f44798e2a 0x121645a801e8903)) (q (w 0x7a243cbe9003d 0x301400f4489969a 0x128e618801e8917 0x7a255c5c916e1) (w 0x280400f44bb96aa 0x13de2e488dc89df 0x7a280c5c912a1 0x2a0c00f4503944e))))) (q (q (q (q (w 0x14b662b801e8a4b 0x7a185c5c90615 0x17244d645338e7e 0x7600e801e8a6f) (w 0x7a2a3c77f003d 0x1db400f454b9226 0x15ee3f6801e8a9b 0x5222c3c967003d)) (q (w 0x17245d041498b92 0x168e620801e8b13 0x7a2e4c5c91739 0x2d7c00f45d58cde) (w 0x4d609a801e8baf 0x7a2ecca4f003d 0x242c00f45db96c6 0x386070801e8bbb))) (q (q (w 0x7a2f8cb99003d 0x1bc0bf401f83fa 0x1ef4582888283fb 0x1c2c4b184311076) (w 0x3640f145f79366 0x2e342e48a5c83c7 0x21ba2e4c0150252 0x32142618ab50bee)) (q (w 0x1724157899108ea 0x6040808c290696 0x152437f851f03c6 0x11540be801503ce) (w 0x1bc06c87530252 0x1bc06c817d071e 0x1bc06c817d124a 0x1bc06c817d07de)))) (q (q (q (w 0x20ec00c884883c7 0xd2e4f884e4855f 0x14141ad8591063d 0x14fc686410f821e) (w 0x21d443b831f8ed2 0x2e0c2ca438f8086 0xfbe3b4873514e2 0x20cc0b180191049)) (q (w 0x215c3a688548033 0x139648185c488ab 0x3312282c13102ad 0x13c3b145918af2) (w 0x17de4f4884c8b93 0x17e63f181870ffd 0x145a306c2ab02a5 0x6444ea461189f2))) (q (q (w 0x180c0fd8cd90c43 0x14e4166835f0ebe 0x2124222851b0e96 0x13e4404883d108e) (w 0x135a31fc7d30986 0x14740f1839f0c36 0x135e31f84a700ea 0x10fc1f583e1055d)) (q (w 0x164177870b0dd2 0x23fc0d0879508ba 0x6c41a84c3103a 0xf8656b81810086) (w 0xf8431fc1e300e9 0xf8600d883509ae 0xf861f084c30a2d 0x1f4c1f0850f1091))))))) (q (q (q (q (q (q (w 0x1fbc3be879487c3 0x64e0c081870326 0x18e21f0c7d307c2 0x143c0c144d7873e) (w 0x2ec16d834e8307 0x127c1f0812702aa 0x18441f08c5b06d2 0x2b5c26187b50316)) (q (w 0x109c1b481568c23 0x236426a851517a6 0x18441f08127107e 0x11142588602884f) (w 0x2b5c2618c071092 0x2b5c29c875f108e 0x109e3f784271076 0x7ec1ac835719b1))) (q (q (w 0x111428d874b0c06 0x211c2618809107a 0x130c28b818b1092 0x12c656b85390ebe) (w 0x18bc1ac85b30c29 0xc6c44f83cf0db2 0x20dc404883d0316 0x1d7c30181fb0ee2)) (q (w 0x6da18dc4c30a72 0x160c36c867b0d2e 0x180c0fd831b11e6 0x111428d850b0a0e) (w 0x202441e84b11092 0x1d7c42384c3106e 0x1b344e685390ee2 0x109c41a87ef15ae)))) (q (q (q (w 0x7ee0c68c14836f 0xf9a0c9c1930fa5 0x32da18dc3a5095e 0xf621f3c181107e) (w 0x11c1f38427816a 0x64c0c0808f012a 0x6040a58390811f 0x20fc65b83e78326)) (q (w 0x21e043842d0302 0x2304040836f07b1 0x64c0c0883f01fe 0x23c043808d084e) (w 0x210a040c1930302 0x121c41d8475028a 0x6dc2c5854b0982 0x84407e83e308da))) (q (q (w 0x20fc006800f0016 0x20e4228804f1092 0x6041c88193183a 0x24840318391029e) (w 0x64c0408083016e 0x3d2031c83f0302 0x60403180838016 0x60404140638102)) (q (w 0xf9c04b40818102 0xf6404080630302 0x18e0c98081016a 0xf6460e808502b5) (w 0x60441f83290656 0x11c07880eb0326 0x18c0c9883f11b2 0x64c0228af88103))))) (q (q (q (q (w 0x2c046408380c6 0x18c0c0832907b2 0xf6401f40638106 0x6040318083164a) (w 0x1e5201fc0210102 0xe1201fc03f03f6 0xf453740638542 0x316a01fc03f0f6a)) (q (w 0x101c0824081867e 0x2161c380de8107 0x26da043c60b11d5 0x154336408f8202) (w 0x284165862881d7 0xbe207fc2f905fa 0xc5406a414583aa 0x72c1448270829f))) (q (q (w 0x64e0b28b470c4e 0xb341b1823f04dd 0x9a42e741fb866e 0xcec4ab82150a82) (w 0x18ac38d86c703f6 0x4540b0811103a2 0xaac0a7853505fe 0x187431b86ab0d1e)) (q (w 0x173a0fdc6cd139a 0xb445f78269989e 0x18ac0c9871b059a 0x26dc56682150436) (w 0x7ec063815f02a6 0x1b3434786ab139a 0x273a0afc2ab0c3a 0x1fbc424807511ce)))) (q (q (q (w 0x13c450287d30202 0x130405f803f18b6 0x128c24284c3067e 0x11e419f844a83f7) (w 0x20e422d8ac08677 0x12ec1df84c307b3 0x152c0fd83eb075a 0x13020fdc03f0676)) (q (w 0x101c2a483c30bfe 0x152c0fd839f074a 0x271219dc33f0976 0xe1c54f80a91796) (w 0x2072054c4f10202 0x10240c2883906fe 0xfc05f80a90a92 0x130c00f854b03f6))) (q (q (w 0xcec19f8a050fde 0x32f438c40a98976 0x2a7c39d8075103a 0x130453683ad1072) (w 0x28143f7833b0152 0x4042a583eb007e 0xcfc52e801f09e2 0x29b41d683d88153)) (q (w 0xfac19f803f0982 0xcee25d84c30a96 0x6c06c87770fdd 0x2fc01f80a9106a) (w 0xcfc27881010676 0x18e2ef80628153 0x20d41ad89d70582 0x152219dc849007e)))))) (q (q (q (q (q (w 0xf0c105881d0702 0xfc1d6816f197a 0x148c5b587ef1072 0x4a43f7807514ba) (w 0x1f4c2eb81010676 0x7ec19f8b891726 0x1c5c31b845b09f2 0x20e441f80a91592)) (q (w 0x1472105c03f0986 0x82c1cf84a70266 0x1674550433b8152 0xfdc1f58aa51086) (w 0xcec3e981271092 0x1c2c4e081fb0a7a 0xfc26188391592 0x6c01f8a7683f7))) (q (q (w 0x82c26a84f9106a 0xf720fdc1fb0152 0x2a441f88c1003e 0x131a054c4bb03f6) (w 0xabc6af41fb8c5a 0x82e01f84c31076 0x6dc0d384670f29 0xfc261889f07c2)) (q (w 0x6dc0cd8abc836f 0x1d20dbc20b07c2 0x6dc1f08ad70336 0x55416d82be80eb) (w 0xdec15741b7869e 0xfc4f488388417 0x6661558198855f 0xc7a012c02501e9)))) (q (q (q (w 0x78c41442db8b56 0x37441f8c5306f6 0xe060e4856e8677 0xe7e2ae85590d7d) (w 0xf660e282bd0ba9 0x15b443983ad0619 0x156c2ac888f188e 0x1b6468088d4861b)) (q (w 0x19ec363836087bb 0x2aec1f88109047e 0x2a6c0668b67175a 0x32fc23a81e3061a) (w 0x50459d85ed0bd6 0x153c44084ff03be 0x1d0444d832f10c6 0x1da437785390ee2))) (q (q (w 0x70c0df89850b56 0x2cec277430d838a 0x6fc4c2855f0ab2 0x1dc444d81c50386) (w 0x31141a843618a72 0x1f7c1b48127020a 0x1cc41b084f90a1e 0x6fc4c285ab0da2)) (q (w 0xbe21b0c1c50386 0x2aec1508b790576 0x17542bc81d1175a 0x77c59d8c350bd6) (w 0xc3427f816315c6 0x15642d583611102 0x218c408855b0a9e 0x6fc4c280dd107e))))) (q (q (q (q (w 0x1d0444d81c50386 0x187435585390ee2 0x11dc26586d88577 0x11441a2862d09c6) (w 0x113423a80a7005e 0x25cc27f8a9b1566 0xe9c2af85591102 0x261443188110a9e)) (q (w 0x13c0e281c3037e 0x2e2c5ab83dc814f 0x29c1cf887308b6 0xa1c5bc89a7075a) (w 0xdf436f857903a2 0xbac10983eb186a 0x2c5c2d0859f02c6 0x295c4cb82bb1126))) (q (q (w 0x1c2c3a0875f0d1e 0x14e430e86cd0da2 0x20442ae854f0ab2 0x261406e883f10c6) (w 0x226c0e281c3037e 0x70c0df833a814f 0x173a053c0a7038a 0xaac623853f0a02)) (q (w 0x2734429883f07b2 0x70c0538c6f0d9a 0xaee0df81c501ba 0x25042c185af1a39) (w 0x153c44d84f703ca 0x7e43b888631022 0x21cc5628c6f1612 0x214c3c187410576)))) (q (q (q (w 0x16ac06e80a707b2 0x7140e181bf130a 0x181418b82788577 0x23cc46f875f0ee2) (w 0x204462387830af2 0x31bc429883f10c6 0x29c1ec84f71136 0x2cb444084ff01ba)) (q (w 0x15641d382bb1126 0x7140e181bf130a 0x153c1e0851a84f3 0x261441f88631022) (w 0x6fc0e281c318de 0x29c1ec84f71136 0xaee13c887301ba 0xc4c3008b291589))) (q (q (w 0x2e2c41f88631022 0x7140e18c6f130a 0x1d043af8b3d037e 0xf6427b88530f06) (w 0x21cc22d80dd014e 0x226c15d84cb04f2 0x2fbc1c0888e84f3 0x1d7c35582791692)) (q (w 0x226c27b87830c3a 0x29c4298c6f07b2 0x70c0df8559038a 0x29e06e883f0ab6) (w 0x1382075c28b01d5 0x15427341bf8ed6 0x70e15487aa80ab 0x1ffc3c7846707d1)))))))) (q (q (q (q (q (q (w 0x22e145808a838b 0x6fa0e1c1c31091 0x27cc227845107d6 0x248a009c00b0026) (w 0x22a0dfc0a707b6 0x1fdc3ce89d3031a 0x70c27f80128117 0x36cc05f87670116)) (q (w 0x11d421b804302c6 0x114400881a3037e 0x3740698bc7096e 0x1fc4c1408b8966) (w 0x2184407887f109e 0x18d42d284ff0a16 0x1d743bb889f092a 0x10dc021876711d6))) (q (q (w 0x11440df8db3017e 0x2c0b983ab078a 0x12cc5e383db096e 0x374069808b030a) (w 0x325c009407f814e 0x11cc5e340138fee 0x12cc25b807f08be 0x10c62f889e8117)) (q (w 0x22740fd4173886e 0x13f43e5886d1036 0x434256889f0e26 0x1ddc380802f02e6) (w 0x10dc021875d09ce 0x22c5308451017e 0x12dc005844f07d6 0x4e23a80d30026)))) (q (q (q (w 0x22e3f8818b0f6d 0x20120b9c119136d 0x5ce1f581731536 0x68e3fb818b0f79) (w 0xcbc0b983551629 0x5ce0d18d990302 0xda40aa81010695 0x36640d181730116)) (q (w 0x60425284370086 0x34c005844f07d6 0x4c06e803f0942 0x1fc25984b708be) (w 0x2c50d401388ea 0x2bb2009c4b70026 0x7343fe407f896e 0x1e942c887a88117))) (q (q (w 0x7443668a5701d6 0x1e8c0c6805482e7 0x36cc54684e680ab 0x58c02a80d302e6) (w 0x29434d4173817e 0x174c551802f0596 0x1914273877711de 0x202441b803f1086)) (q (w 0x1b4439886cd139a 0x68e5148598814b 0x4843168509158d 0xaac0d188670f4a) (w 0x174c2ab81b1055a 0x273429c870b11de 0x68e36887310d9a 0x2322029c0530f89))))) (q (q (q (q (w 0x68c17780530a7e 0x36cc2738777005e 0x14e438580bf01a6 0x10dc021838915ca) (w 0x5cc2268451014a 0x2fc21b80430016 0xfac26c84b708ea 0x120c20183ab078a)) (q (w 0xe2403f801115ca 0x29c19f80dd0026 0x2944908914814b 0x2960538483096e) (w 0xaac10984ab0fe1 0x273439885d30b32 0x1ff436686d11352 0x2b9405287ef0ffe))) (q (q (w 0x1fc1f584ed0022 0x10dc021833f0712 0x4600980dd08ea 0x1fe64b81df1009) (w 0x4425b800b081d 0xe2410140118026 0x1e9412b87aa8027 0x1e5c3cc879f0f22)) (q (w 0x4606c8010814b 0x29c25a84d31231 0xbfc1558d8482e7 0x1541bc803f03a2) (w 0x1b34352875d0c6a 0x1fc40e8891680ab 0x1a9402a87fd0fde 0x269c42d40558d9a)))) (q (q (q (w 0x20d404c88488347 0x2663f7803f1076 0x9c20dfc3d70039 0x1bc43478441160e) (w 0x12e20e1c75d0c3a 0x7364d1861d0662 0x23620fdc0a70755 0x29c5424279814e)) (q (w 0xaee05389188553 0x23020e3c0a7038d 0x29c5c442cb814e 0xc36053848685d7) (w 0x28ba198c0a71819 0x29c506433b814e 0xd2e0538660868b 0x2e4a1b0c0a71891))) (q (q (w 0x29c1324379814e 0xe06053852c84cb 0x1cba1cfc0a717a5 0x29c2a643a7814e) (w 0xf06053857a8757 0x24821e2c0a71ae9 0x29c49143d9814e 0xf8605388e887bb)) (q (w 0x253a1f1c0a712bd 0x29c51243e7814e 0xd0e053834287d3 0xc6a1f8c0a70e59) (w 0x72462540a7814e 0x109e10189ca8637 0x105c07283d101cd 0x279415089da81cf)))))) (q (q (q (q (q (w 0x37c2ed834d0a7a 0x201437587ff1256 0x1fc41b2803b04be 0xa64149890316ce) (w 0x1ff21e8c285052a 0x15dc2bc853d1826 0x201453f8b110b2a 0x1cc429c87410ffe)) (q (w 0x30a4109803b0da2 0x10b6565863116ce 0x49c11f81890755 0x33b43e681b906d6) (w 0x160c2c2850f192e 0x1fac3a386eb03ca 0x20143f987f90076 0x10b416181bd0ffe))) (q (q (w 0x2e5201dc3fb0fea 0x130c11fcae10022 0xe5c1cc8a3086d7 0xe642f088ee8757) (w 0x78c4104397872e 0x6c57b837b1096 0xe641c98a10885b 0x117e05f83808897)) (q (w 0x1d844358397070d 0x2194433823f077a 0x295c39a844b154a 0xe641ca86cd0ed2) (w 0xe5e410886d06f6 0xe541c98ad11175 0x20841cb885f06f6 0xeae4ca83aa872f)))) (q (q (q (w 0xe1c11f848907c5 0x11b603983308897 0x1b3452b86fb10d5 0x10c239c3990726) (w 0xeaa23cc865086e 0x6c23943ab8036 0x2b7a239c84b10ca 0x72402785bb0e76)) (q (w 0x158c2b484431172 0x1da452b86ef0e6a 0xe641ca83930d9a 0x11e442f8865072e) (w 0xe5c0f18af708e6 0x10b43ae447388e6 0x121e1178ace88f3 0x1da439a8aa510d9))) (q (q (w 0xe54243848990ce 0xe5c239842d0732 0x121c1d5884a890f 0x121e45d885e8757) (w 0x1bc41ca83930756 0x33ec1cb43ab88f2 0x121c23983ab070e 0x11e437883950726)) (q (w 0x10b41cc83950912 0xe1c04284a28727 0xe4c06e8836810b 0x8fc165896e8727) (w 0x7ea1cbc90d072b 0x45c0b543998772 0x30431643ab80ba 0xdc1d940c18726))))) (q (q (q (w 0x5bc539809f0796 0x116c02f89f906fe 0x25842e9416f8726 0x23b45ec437f8ac6) (w 0x1cf21d9cb2d0812 0x171c12088b71a02 0x13ca120c45b158a 0x13a4132412b8256)) (q (w 0xee620483f684cb 0xfde25e84a7173d 0x1edc42d8ad910a9 0x10b600d8043106a) (w 0x145a239c96b02d1 0x14e438582ef0606 0x121e1c382d888f3 0xc32244c18b1009))) (q (w 0x130209ac3c3026a 0x2db41e187610752 0x129605f833a861b 0x28b42c9823d0445) (w 0x1b44398853f09be 0x129e1c98113022e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134346),(2,1277980),(8,14161666199),(9,128658364293235),(12,14631157806),(13,516155),(14,121510666289266),(15,14698012786),(18,6789163015433339715732),(19,7969898751338826875028),(21,129207314800815),(22,468422742912532497),(29,579418204965143135374948638750),(30,12215115830),(31,12214255649),(32,1010189298560023912120798412825),(33,639039),(37,544755279439118145865691332752),(38,103916399476766),(41,128653061865561),(42,38219726904678633978910510238402994198),(49,115456573587507),(52,96218006151313),(58,119309226369078),(61,1630431714076123171),(62,127006882013353),(63,8043492048657344610334),(64,990912327095394418),(65,8670960626971792859293),(66,8671010166566150332530),(67,4612212999512543182880),(68,2914864812663677116442),(69,13577839553029098160145),(71,698121168188039223),(73,708167595791297905581151739926),(76,65893320177534708943863830),(77,5801462419665033234209012604674067),(78,1058466322848080014),(82,579412158749111595554385944592),(83,8154420248466060157078),(84,120408737988662),(86,6775032974607075253175850761445393),(87,123315045737118948886298656),(88,120406724059160),(96,15089589791725851959306),(97,13892837529),(100,1765440742353985554),(101,13892837521),(102,414381199000584218),(104,7600761199080948351008),(106,247715023680618510),(107,837753103238774817),(109,13577839586020957044783),(110,183),(111,129207784399023),(112,117108257243250),(113,720663362023915553),(115,25577393817150391245302906748612852972202871668746),(116,94909679841768682671276091),(117,463901001343295505),(125,118759068393638),(127,3456774776863492920556449909553044072513716258),(129,8296213649545309759541139105619982),(130,990912328102273181),(133,12323411414225011728398),(134,3357640721874572009491),(135,940939013525403961419945697309),(143,10671571089),(144,222849156487367541195838472202),(149,8117553791813754798236),(150,85771571306524),(154,15772475506),(156,1646745),(157,1558295504352665629),(158,932356183070220359),(159,8634058098081557733406),(160,563008783467921468),(162,6288274916705013683695291581448232),(163,4462667441651053929332178511077516),(164,113257550340174),(167,34758794277445106609111062),(169,481917599077490714),(172,1302673),(175,1382802748814371006336095663349191651105169436),(177,11677450286),(180,10551816850933027127318),(181,10551816850933027127310),(182,10551816850933027094542),(183,2129905574750722508425046461251615),(184,119860660486303),(185,977394928861765774),(186,15503999127),(187,15638249622),(188,542281208764361198688587210766),(191,119859250978958),(193,4612231017208379564061),(194,129205167054999),(196,4612231017211399487548),(199,562993388291620893),(201,27586958531725566612008003627208775237383932272650),(203,3948013103325702045758),(204,6369444191570174390306302847287351),(206,10671562897),(209,13208706482936276795430),(213,842269348995481720),(219,544750443698991235197847158899),(220,14905419600110310195234),(223,995415378645115086),(225,4665464295145146360984609210359822),(226,8633787874409011724318),(227,12081004712),(230,569514684466248475120794722346),(233,129207784276138),(234,1324114368627277863),(235,7600761203479263510590),(236,120410617364555),(238,127005338452137),(239,563013732277125182),(240,6862873393145009618976),(241,12550791327),(242,4612231012812346482750),(244,120409074057373),(247,126035128894303908177338399),(249,247615513354708236595070492701),(253,14228750536),(254,119859251110047),(257,15503999183),(258,684626861913022488),(259,932342440987377806),(261,119858981756975),(263,1908873),(267,14315123812294747291714),(271,264949393987766175309473579026),(273,19949416053143706691321866),(274,10994736874783114616842),(275,14905446625006609326090),(277,129204428857517),(281,8633923006042299809964),(282,8633913992795529773222),(287,15503917263),(288,500916249595990121180059067686149455011874),(289,927820696128839695),(290,10738720910),(291,20771357899574858552920570202153041951),(294,111834198644026181065531442),(295,711617125005131806),(296,129207784317098),(298,129206173704365),(299,20771357899574858663619051791698903071),(301,1941645),(304,810742502202245148),(306,995415927863992470),(307,34088149114895),(308,7505368049962024103468111245991975),(314,70726772624412777812230184),(315,102816552321087),(316,14564294809),(327,544759810254353795049513738282),(328,86871083253793),(335,13577857559735992901680),(337,1035927981531119679),(339,842274297200484505),(340,13691830425),(343,927841584702537782),(344,10671595665),(345,34456821090472030252523530),(346,8634112133583323250736),(347,309521584070553912365539541018),(348,102816485367922),(349,977397681265098894),(351,100067639189619),(352,1414163272303001626),(355,129207784415402),(356,932347938948333688),(357,14832836817),(361,2535600816705018428412217144918049),(362,127243722429311588778786836),(364,124256894992498),(365,4612203991215320317994),(366,134155586650226),(367,96218677321873),(371,563013731203260478),(372,97318524092432),(373,121510733349021),(374,113810125013137),(375,193519952724000),(384,544992735422562360),(385,119856431865937),(386,119859250438202),(387,16926990787607296603275286),(388,747786512751654489700100784142),(389,8486047272689130258488),(390,127005606723698),(394,34758794277445106273533967),(397,127558852665383),(398,12550660253),(399,4243237584543737692202),(400,468422745127256096),(401,203417369329699),(402,1360112928807968785),(403,1414162721943142426),(408,13892763790),(409,8707921672960638042284),(413,127007485771918),(414,11585118278274758623261),(415,14698569842),(416,15089733922307694649371),(417,1058472368820052110),(418,986403230916870298),(419,711647909250457630),(421,12081045679),(432,119311173279886),(437,15503843417),(442,128658296356969),(443,98967590600824),(444,121510599155912),(446,463901001343385614),(447,7505377983706775189520537713655858),(448,120406859235442),(449,1053962173465305238),(450,134154512908402),(451,129208120270962),(452,15705333875),(454,13208337187767570735142),(455,70730646877534465519370282),(457,67),(458,127008425763018),(459,8671010166568029642954),(460,127007821758663),(462,12765628834200420605963),(463,986399382491603098),(464,193520221224992),(465,15503843503),(467,8670956116774760267930),(468,124808731189362),(469,86441553765685858700353547),(471,555396320233986056471557229193251877568522),(472,179225630408775),(473,129207784661199),(474,20771215838525594552040946039781605407),(475,1040450824827379878),(476,1058466322848104562),(480,8523382169133691535474),(482,98967926169768),(483,202317387866183),(486,12175256457150223441930),(488,797233351915683870),(490,14027440272),(491,119860996235379),(492,116562259992721),(493,14295916658),(494,14228775057),(495,15638012054),(496,13892763793),(497,127008761348303),(499,12416549017),(500,1058466322848104590),(502,120410819158130),(503,569518308771681508285745709098),(504,1058466323519627468),(505,4237642543515028428393852107909265964690407458),(507,121510128976022),(509,113260301525022),(510,15052993570294656000066),(511,12175328513094859710474),(512,12175328519691929477130),(518,15436898419),(519,1053962173465280654),(521,562993938047434781),(525,1585333594590093344),(527,1585335794418319377),(529,14832754893),(530,129207784546474),(531,127008760791121),(534,8486340043502843846688),(535,1558296054712582170),(536,1558296054712647706),(538,8707854109071897624651),(542,1017933926604423282),(543,1504246261309063182),(544,1504246261309030414),(545,1504245711217672206),(546,819723859510845494),(547,1058459725644046478),(549,129208120107122),(554,579425458482892557694504747046),(556,1558295503815794717),(559,120406858940439),(562,13356465085309967097903),(565,1058473471284658290),(566,13892968598),(567,193520221151264),(568,1040418382992457758),(569,153522700935586343001455280150),(572,981863889510055968),(573,103365435662481),(574,10551893420373096783894),(575,1522266157712302098),(576,1062978720179503218),(578,120411020378226),(579,1058472918106128498),(580,86869740363801),(581,1058472920589443186),(589,108203325485547936780050479),(590,2914864804417272758289),(593,1017933924792713330),(594,127007485706263),(595,19109822912278910619350929591968718875),(596,16443449524),(597,842273197286178931),(605,14698610802),(612,2454419176951112886146214660423705),(614,226504563097632),(616,1010265462141132818458998226976),(619,14564303000),(624,193520221159456),(625,193520221225040),(626,13577515286163439878174),(627,279240771163570190),(629,11812593815),(634,986403780672307293),(640,810742502201925747),(641,1017928976990388338),(642,544759510679549847462653173900),(644,15052993575241854238749),(646,7674638252319962136712),(651,50583440965664),(652,193519952330769),(653,4612231017210124419128),(655,10671562894),(656,1504245711217238030),(658,120411019985010),(659,37783396502000237560561704),(660,6288294709540321106910483858055195),(665,1040445325389774962),(666,279253966913945622),(667,14630903923),(668,3383358),(669,4422090236999097585002861508591761),(672,194620672491619),(673,194621209362531),(674,194621209395299),(675,8634067138824910782578),(676,15705358563),(677,120960977551474),(693,128658095792295),(696,842274297200484497),(698,127007485706315),(704,13208413748962376736809),(707,563012631691485213),(708,6936818044912748806259),(709,15638249672),(710,15638003880),(712,13208413755560050876454),(717,1657391190238691376),(721,1058473471284396146),(722,981886981669904411),(727,14020088509751536082989),(730,500916249595990120877827675837286534676546),(732,15906472108),(740,113812741693455),(741,14942272563556993196059),(748,102816485163122),(749,102816485294194),(750,127008291078258),(756,113811266068646),(759,100067236380735),(760,15168323698),(761,2515318406800500533300446072651808),(762,921139219441970303187357958226),(763,7600896276281699024928),(764,1053929184693141537),(765,16443408564),(771,109412029908202684592807978),(774,4243233054552609906714),(781,100067236323391),(782,3539006),(783,1751936541212688394),(784,562998336093921305),(785,1769950939722170378),(786,1787965338231652362),(787,14315123789751604543522),(789,1823994135250616330),(790,1842008533760098314),(791,15089887040847405711394),(793,2941239),(794,3514655),(795,3547451),(797,8634112156672665083962),(798,247607957310063223079140941863),(799,12550791231),(802,8634112154473641828406),(807,3514649),(809,66800826302568819349110920),(810,409871550515511325),(812,3383583),(817,3547423),(820,14499591248083033849922),(821,3187043),(822,463901001410535438),(824,3186987),(826,544999332492329016),(827,3350823),(828,32438948806682),(829,14942313105852063088706),(832,4612167953620597465105),(833,14497210449),(834,747786514375157185341655736334),(835,1058470171944501402),(836,8486322008206566809616),(839,3547439),(844,102816485294234),(845,163425616602537183590800834570),(846,14630715485),(848,6899870500373311791134),(849,10067058759),(850,3449143),(851,247607957310063223078939590666),(853,3547447),(854,355810211233259542),(855,32989308600346),(856,1072103831903888079218748375054),(857,11437499272096421175318),(858,11437526291494759424041),(860,1585333595462557769),(861,2170470394864720200476963125854239),(862,86446239594516636052193327),(865,247606446115881701997610811420),(868,101166680875153),(870,3440702),(872,3407934),(873,120409073991837),(874,725166411156275228),(875,4237642504136466479389822913818292476390613026),(876,15052993570294320398402),(879,11142297321521979711530),(880,262473514573395310948597170186),(883,1053945129088696474),(884,3383631),(885,563008782662615088),(886,16926990841650492131713038),(887,3481935),(888,3514703),(890,15503999119),(893,1612355193965133894),(894,2170445636063934506370168323784718),(896,3514715),(898,2515266406971510306941989988876316),(911,119854821253149),(912,96768768680081),(914,8634116677870720508108),(920,3416427),(922,3481963),(923,842269898684211353),(924,6789217066325919375504),(930,1035907085977919535),(932,103916332564659),(933,4612231017210392854588),(934,4243233078742872473638),(935,309521584107551004197323767858),(936,3416435),(942,3506238),(947,8043600158136333500446),(948,3473470),(951,12685107263),(953,13651540942794041221170),(954,13909362977973501091862),(955,279240771163602966),(958,10738720913),(960,1053944579131490463),(961,3383355),(962,14020376745076430102620),(964,193519952322577),(969,10551803340134145040398),(973,539804122637955667621921275966),(999,102266796621887),(1005,6863008546770073624639),(1021,14497210527),(1039,3246942243583560917006),(1041,708167596529302768272017711126),(1103,48383880839200),(1116,1504246261309063238),(1117,183623744045126),(1118,13892845727),(1119,196819561537571),(1121,114363101986953),(1123,93698170950976262201860146),(1124,126454038577241),(1126,12323397862743259406350),(1128,3449209),(1129,409860003831472150),(1133,10067058771),(1135,4612231017211466842174),(1136,4464634531778367258656),(1137,1693419988130259032),(1138,8486484160886587252763),(1141,50582904094752),(1144,544992183518961681),(1145,544999333499174974),(1146,104580717454789896468922394),(1148,1585355589789130782),(1149,114856586921469712085499964),(1150,827014676003959742973000204302),(1151,100067236364351),(1152,126453501706321),(1153,86871082934302),(1154,539769061058762446553242501160),(1156,3481959),(1158,1058466873409683663),(1160,1053944579131293735),(1165,1769615),(1166,15503999135),(1167,544992185129877552),(1174,2914833287466285522969),(1176,1630361895557636173),(1177,10551947470165694996494),(1178,13651113095330943262770),(1179,711647914283884559),(1180,127558852591791),(1181,53199119357155449502834830),(1184,14020088512500382261301),(1185,1657391190573965353),(1186,86440483710397902728937489),(1187,102266998014131),(1188,563008783870550058),(1189,12323352861934378106927),(1190,103914385932346),(1193,87971601793177),(1194,87971601784974),(1197,3514721),(1198,10671571097),(1201,3383643),(1204,3416379),(1207,127007553347786),(1208,3481903),(1210,299615947582670724200646901778),(1211,8633859946850014077069),(1212,2547999),(1213,13960339658),(1214,102815008792729),(1215,3416445),(1216,124806650757288),(1217,14315123807345938333762),(1218,98967590600828),(1219,15571148975),(1220,13356496664934795034666),(1221,12987489725870190493728),(1222,1062978718233223343),(1223,86871888756769),(1225,15503999151),(1227,3416411),(1228,114363102470286),(1229,15503581283),(1230,14832607381),(1233,279249568330498086),(1234,810742502202212376),(1235,1612355193964904486),(1236,8633787858466026315806),(1237,409869901449396250),(1239,1657391190238421009),(1240,12987435652987310800928),(1243,517946946456313882),(1244,3481969),(1245,544992185666748472),(1246,15906513068),(1247,927828394320977935),(1248,3383659),(1249,4612231010613054791742),(1252,101717040799896),(1253,13825605713),(1254,3449203),(1256,8043492068445533765662),(1257,8486484158686758821927),(1258,562998336093945885),(1260,102816753819802),(1263,3652689537967054798858),(1264,6862832853051513225232),(1265,1693419988129865753),(1266,86869271273502),(1267,486445940266885152),(1268,48383813730336),(1269,8043600154838469697559),(1271,4464634531777159290905),(1274,13651153631026661179442),(1275,1053944579131490446),(1278,62871706577752443885592712),(1281,7600896314770914394139),(1284,5829855740959857762334),(1285,66196326350660617758793871),(1287,183623744045070),(1288,13208332681418425950255),(1289,86441110967250403264217105),(1290,113810192195734),(1291,1711436585663037469),(1293,1058466322848465038),(1294,8043708259925788049435),(1295,3689727159996663791687),(1296,1585317101915709472),(1301,1058448728581857422),(1302,481939041164967978),(1305,13577515265820595716126),(1308,96218677321870),(1310,114363102478481),(1311,1058448728716075162),(1312,837768498281513018),(1314,96218006151318),(1316,34458075586179676921987090),(1317,8670987648569691291822),(1318,927808051544481870),(1320,1711436585058926652),(1323,3449191),(1324,127007486197902),(1325,12323479003411378044942),(1327,14496743561),(1329,936862535503962271),(1330,32156760415885819247750630546248960433189923471374),(1331,14094508182),(1332,120410617782426),(1336,3984978655114472964138),(1338,13872987458213081710622),(1339,927825092296556576),(1341,102815948423322),(1342,102266796490815),(1343,1053929182612791326),(1344,119860592615502),(1349,1058466322915647686),(1353,522480784197009458),(1355,102816283861146),(1356,3948017612972844769342),(1357,562999986703908926),(1358,1585335794418778144),(1360,102815746990234),(1362,1630371791766306890),(1363,12550791341),(1364,26599319789814406535397398),(1365,129207784677578),(1367,113260167405649),(1368,127007687565462),(1369,1558314196654440474),(1370,3394610785512663023642),(1373,202317388111945),(1374,120407261962397),(1375,1585335794418704416),(1378,202317388120143),(1379,193520220766225),(1380,193519952715808),(1382,517946396431958042),(1385,562999986569592864),(1386,562999987106463776),(1388,4464575980033731199001),(1389,684626312023171088),(1390,6789122479188201341073),(1397,179226368655431),(1399,1769682),(1400,14094557386),(1402,129207784538314),(1405,7564079388915934544008),(1407,14094090329),(1409,14351864159359312584731),(1411,8486430115490425069607),(1412,563008782595506224),(1414,1035914785915191329),(1415,1058466873409683661),(1416,13577857593823336398878),(1417,129206643695786),(1418,544759510679549847462653173908),(1420,3357586677029776121870),(1421,1630414673927823458),(1422,1657453319558070320),(1423,1058470171944542317),(1424,56523923687580202316316702),(1425,12322906976431257542670),(1427,8043618172539943247899),(1428,309517956149306867213540851746),(1429,1657393389530579023),(1430,1058470171944542412),(1431,481918149437284378),(1432,8043618185727237677083),(1433,215511124738119),(1435,50583441104958),(1436,15503917209),(1437,14020088512500852416604),(1439,7261360160768999016160686343028808),(1440,702645112874147868),(1443,117570471175457090184601610),(1444,1693419988130259000),(1447,127558852616358),(1453,927807499842076704),(1454,222108463186019),(1456,15503868057),(1458,396360202078855185),(1459,810742502202261534),(1460,57179973861424),(1462,15503917206),(1465,13872987458213014601758),(1466,1058470168789909645),(1468,202318528970829),(1470,14496194583),(1471,86446239720618523787264014),(1474,111061144649821),(1477,563016479579693118),(1479,309521584144417456451582492706),(1480,986391685037899933),(1483,5973368855),(1487,116562326651030),(1494,1657391190574424112),(1496,53199119357155448965939336),(1499,15436054633),(1502,932333094467485841),(1503,111611974123661),(1505,1058470170803519662),(1511,8633913996085943459883),(1514,13651153627726985224245),(1516,129207314809039),(1518,932354534876692510),(1520,1693419986250702873),(1527,11437499272096421175334),(1528,711654509138894875),(1532,100062605402166),(1537,96218408689806),(1540,14020088505352482938909),(1543,109413152407694),(1544,309521583849251543470790049826),(1546,12214255646),(1556,11812593834),(1564,10738720922),(1565,1612398074918617126),(1569,837748699420827695),(1573,127558852665510),(1574,1035927977906790439),(1576,842269349196808334),(1582,85772108242972),(1585,102264782659642),(1586,15638143144),(1589,193138595101796551330933891082),(1594,1053962723422486682),(1596,1720463),(1597,11745362079),(1600,986391685037899935),(1602,14631010397),(1607,53199082463666751791022216),(1608,15638143161),(1610,819750799357239312),(1611,119857371389982),(1618,86871619870750),(1619,115460466360462),(1623,851272699154243614),(1624,1058472916629209118),(1625,128104850071694),(1628,113261912137782),(1630,7600878300365559554063),(1632,86871888592929),(1634,13208386729564038815782),(1639,96768767614991),(1641,539805937133561809179447034001),(1644,247605237042488134778759692312),(1645,111611974221965),(1653,96768768680078),(1654,14942425704639981224002),(1655,109415461452999943349174379),(1656,6126025544605040431963892701560870),(1657,15053106169082238533698),(1664,123617129618052973334986786),(1669,101166882226237),(1682,262474119626695491017844785186),(1684,549957784193497929607120731413282958934050),(1685,122406174417886809864421391),(1699,20771641890457787794295341075637968913),(1705,119856431865872),(1707,206716307021912),(1709,66497856833787026402918545),(1711,6715024718779040317472),(1713,55617266144289887205113992),(1717,128657491050589),(1718,7018496128474099116123375454617626),(1723,837755296490463263),(1724,108203104088588605979025455),(1726,13872987473606244515896),(1727,7600896314764337471503),(1732,99517682008208),(1733,927820693310414895),(1740,86871888822305),(1743,981886981401468955),(1744,981883686357368922),(1746,10201563225),(1747,10469965917),(1748,113260167405646),(1749,122105197364106410368237602),(1753,86871620321313),(1754,747781677786245809525953519654),(1755,128656685768782),(1770,981888633891168346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed200cc20b0031 0x82e30d87b306f6 0x351a256c37b108d 0x20cc4138807099e) (w 0x1401e837b1062 0x82c0d0819b192a 0xe4c06e88ff0bde 0x29f2257c63f007b)) (q (w 0x35a258c0dd0fb6 0xc64470818100d2 0x216c22d8c630bc2 0x29f442e84b10f6e) (w 0x6c01e84af106a 0x20c200dc0dd0086 0xb440e403d895a 0xf42bc84cf15b2))) (q (q (w 0x325410581810546 0x9dc47f81a10086 0x20ea016c63f01ba 0x11ac47e80698152) (w 0xc8440f8577075a 0x6c1bd80590516 0x1c2c374802d192a 0xf4267818105de)) (q (w 0x10c21b89cb0416 0x9dc31f88ff0342 0x542d1405981ba 0x149c2ca882d08d6) (w 0x320430c821306be 0x20cc3b7850f171e 0x18242bb85830032 0x1f4440389e30632)))) (q (q (q (w 0x23445f08059103a 0x1c3438789c112fe 0xf426782ef0e16 0x66c4e5802d0ac2) (w 0x18fc47f820b0342 0x10c21b82770302 0x661c9801b01ba 0x6c3e783871325)) (q (w 0x1e0200dc0dd0032 0x29f43e7801b03ce 0x29f200dc0dd0032 0x37400c87cf18f6) (w 0x6040cf842c805b 0x6453e801b005a 0xeb44d3401981ba 0xeac5a382168037))) (q (q (w 0x227c28b863508ae 0xb600c83930eba 0x14ac10b83c9032d 0x2cca01ec3930032) (w 0x10fc221862308ae 0x641c9875d0de2 0xbec4bc81688087 0xf7c5a740598032)) (q (w 0x65e00c875c81af 0x1622105c0191535 0x14e213bc36d045a 0x6428b42a38032) (w 0x9c600c82708643 0x9b2137c01904dd 0x64139426d8032 0x5a600c816884e7))))) (q (q (q (q (w 0x5aa0b6c01902d9 0x6417d416b8032 0xbf600c82fc85f7 0xbfa17cc01905f1) (w 0x6427342ff8032 0x87e1c9821e86db 0x2b521bdc0190a35 0x6429a43df8032)) (q (w 0x110e00c8aa8885b 0x2cda235c0190ce9 0x6430e44ad8032 0x12c600c86cc895f) (w 0x1da2259c0190da1 0x6454c44b58032 0x12e61c98624896f 0x18aa000c3930001))) (q (q (w 0xe4c31644c78726 0x139e1c985b489bf 0x19ea274c3930e09 0xe4c4c144ef8726) (w 0x14561c986d889ef 0x187a28bc3930cd1 0xe4c311451b8726 0x148e00c87768a3b)) (q (w 0x58a293c3931651 0xe4c60841638032 0x14b61c985ca8a57 0xd0229ac393171d) (w 0x6444f43418726 0x153600c88c68a73 0x1d32111c3930445 0xe4c36b454f8032)))) (q (q (q (w 0x156e00c88ea8ab3 0x33c22aec01911e5 0xe4c676455f8032 0x15b600c874a8ac7) (w 0x1baa2b7c39319e5 0xe4c1d7457b8032 0xed61c983b4875f 0x2d1a2cac3931a55)) (q (w 0xe4c35345998726 0x16d61c98b028b47 0x18f224ec0190939 0x644d145bb8726) (w 0x14261c985088b8f 0x99a090c3930241 0x644d542678032 0xace1c982b28b97))) (q (q (w 0x17ca2eac0191b69 0xc2a2ebc3930032 0x644dd430b8032 0x77e00c81de8bdf) (w 0xc022f9c0191385 0x644ea43018032 0x75e00c81d68bff 0x247a300c01913d1)) (q (w 0x6406646118032 0x79600c81e4819b 0x24a30dc0190df9 0x6450940938032) (w 0x187e1c98a648c3b 0xc2204dc0190135 0xe4c08143098032 0x188e00c88de8207)))))) (q (q (q (q (q (w 0x28b21fec39307f9 0x6453846258032 0x7ce1c981f28c53 0x31aa209c0190825) (w 0x64068462b8726 0x18b600c8a9281a3 0x2d6a15ac0190569 0x643cd46318032)) (q (w 0x18f600c8a768c73 0x27ba264c3930991 0x6458c463f8032 0x191e00c89d08c83) (w 0x782268c39309a1 0x644a241e18032 0x194600c8b8a8c97 0x1061c980190081))) (q (q (w 0x1a6a32bc01916d1 0x645b2465f8726 0xe4c00c80ae8cc3 0x5e600c8178815f) (w 0x63a086c0190219 0x6412b418f8032 0x6458442578726 0xb9e00c82e68ccb)) (q (w 0x85a044c0190111 0x6414742178726 0x2b600c80ac851f 0xb4e1c9801905a5) (w 0x91a0c4c0190311 0x640e242478726 0x15600c8054838b 0x70a0e6c0190399)))) (q (q (q (w 0x640c141c38032 0xb6e00c82da8307 0x188203fc01900fd 0x642fb46218032) (w 0x199e00c8ad28bef 0xc7a0a0c0190281 0x641f7431f8032 0x115600c845487df)) (q (w 0x64a07fc01901fd 0x5120c9c3930032 0x6415741458032 0xe4c00c815e855f) (w 0x21e00c808682bf 0x39a052c0190149 0x641d540e78726 0x5be00c816e8727))) (q (q (w 0x11e21d5c01908e5 0x646af44738032 0x6600c84a688f3 0x10b2214c4290ca5) (w 0x2c9a031c46b00c6 0x78c0fe44a782ba 0x194e06e84aa83fb 0x7ca13bc1c104ed)) (q (w 0x11442bd41f3830e 0x19be56387948cd3 0x1e3a052c0a50f1d 0x240c519408b8116) (w 0x19d60c687ff068e 0x19ee3e684131009 0x13c2345c0bf02d9 0x146c27b468d867e))))) (q (q (q (q (w 0xe362bf838c8d23 0x2bea2bfc3890de9 0xbac3d5854b0042 0x299c13c8cc1031a) (w 0x60419f801f0a4a 0x1a4e24487cb100a 0xa6c4c283e71ac5 0x84023808d053a)) (q (w 0x604660818d0f56 0x4e40fd8695900a 0x1a5e24487cb01c2 0x1a6e52d86f1032d) (w 0xa8c2f787410481 0x163c09a88a7176e 0x37443e88490d36 0x22cc0c687ab00ce))) (q (q (w 0x246c26182790822 0x1f2c3498697009e 0x201440d889d0912 0x20c1eb84c08483) (w 0x110427c885d075a 0x227422d84ad02be 0x1bbc02f83a51036 0x1102041c187096a)) (q (w 0x330422d80830d46 0x12d4377880500be 0x62c34a87ca8107 0x58c03283a5900a) (w 0x20140c687ab0106 0x126c45340838482 0xe9403281630afe 0x295c456818d0f56)))) (q (q (q (w 0x37442480830962 0x904459887d100a 0x1eac03383a48107 0x20e0418805031a) (w 0x90605b83bb03f5 0x12fc120800901ed 0x20c13c81811982 0x269a041c4890f96)) (q (w 0xbf2120c5ef0d46 0xeb405f89a70c66 0x88a1d2c4850a4a 0x26c090423d847a) (w 0x39a1ddc02f0137 0x5a41d082ef022e 0x62c327863512b6 0xc643dd40e7818a))) (q (q (w 0x146c31342ef90f6 0x1ef427f84ac890b 0x1946d9449b8f96 0x8146d9406580de) (w 0x28ac3db84eb02fa 0x5e2032c18100ca 0x15fe02f817988b6 0xfc2319c6ab095d)) (q (w 0x162349c23f09ae 0x85a34ac319018a 0x256c1c9841b0b32 0x13fc40d889d0c6a) (w 0x1a7e08080cc8d2f 0x304291811309bd 0xe4c404883d0082 0x156a020c1970c6a))))))) (q (q (q (q (q (q (w 0x1bc4229843f082a 0x146c10b40c1832e 0x44c26e88b90792 0x13fc31144158726) (w 0x1a8e262832089bb 0x131427b46a789ee 0x18d41c98599005a 0x35dc3f8402d832e)) (q (w 0x1f240c588028d6f 0xc641bd84888d7f 0x151a244c0dd007e 0x2e7c1fb8b0d0916) (w 0xa8457780bf0a9a 0xfc19f838500c6 0x1fc2031c4af0d56 0x3a403182850076))) (q (q (w 0x183c64b85c51962 0x17b42958b0d09f2 0x19443a086370bbe 0x18fc18085f3095a) (w 0x1fac3fa82a3095e 0xfc35f8319194a 0x12240c5880507f6 0x3740c586bf194a)) (q (w 0x2b6c26783008077 0x32140eb40638f52 0x1df44e540e998ba 0x1df46a941d789c6) (w 0x133c15887a887ef 0x60407483f703ae 0x1c2c01d8191032a 0x2af407140e98546)))) (q (q (q (w 0xee01d80e90302 0x18fa071c4cf0c7d 0x60445e40e98bc2 0xcec2f787fc8323) (w 0x62c6528db300ce 0xec0c886bf0632 0xbf20cac0dd007e 0x1aac2bb8b0d0636)) (q (w 0x2fc25783010bde 0xc640c58ca5032a 0xfc01d81910d7e 0x604122403b81ba) (w 0xd5c10d81928317 0x12bc4db8acd0d1e 0x37401f815f029e 0x53c1ac89b6829f))) (q (q (w 0x46406e803f02be 0x3744e486c8829f 0x1f2c0f784b282bf 0x15c41c887b706aa) (w 0x3320c8c7bd053a 0x287c0b088e30926 0x14c4297845b08c2 0x18442b3866d071a)) (q (w 0xa8c3af81d10af2 0x1c920c9c4b114ae 0x1f1426b87cb0cd2 0x1f120cac44b047e) (w 0x2c8c1f585a90902 0x17c22d8a0f0b8a 0x64c3e181950f76 0xa8c0cb87410de2))))) (q (q (q (q (w 0x58c14287bd0f7e 0x26941b783910532 0x37401f87c90322 0x57c0c080b10f5e) (w 0x64601d8d991b66 0x65617182d70709 0x36cc0ebc2050f6d 0xa1c07f42058076)) (q (w 0x1f0c0e881931692 0x7b410682011896 0x2c43de87b10f7e 0x11d434f4193861e) (w 0xcb40ca89d9041b 0x1aac102832f0326 0x58c15184af0ebe 0x37401f87c90f5e))) (q (q (w 0x1ef43e584ff0322 0x103a0c9c03b0162 0xb5c03282dd0ad6 0xa04100832d05c6) (w 0x3740c9829900da 0x6446d9803b0162 0x654106815480cb 0x404669419385c2)) (q (w 0x11d41ed80bb019a 0x126c261819315de 0x60403287bb003a 0x13fc0c88db31b32) (w 0xec05887bd0f96 0x1941b481d680cb 0x1966d98d990076 0x46415584ff056d)))) (q (q (q (w 0xd541b487b70f96 0x2d242778d288177 0x16cc15284cb098a 0xb9c1bd875f139a) (w 0xa8c25884dd05a6 0x1f2c27f85e103be 0x1943d887bf061e 0xfc05887bd0f92)) (q (w 0x57c4d281ed01ba 0xe446d9803b1b32 0x57c0c089a5053a 0x1f2403280bb1b66) (w 0x2c43de8d990f5e 0x57e06e803f0076 0x137418b85b30d85 0x1f2c27f82d30ada))) (q (q (w 0x366409987b10f7e 0x58c0a780dd007e 0x1efc0c083910532 0x2ec0998db30f62) (w 0x37401f8d990f5e 0x53e1d181628177 0xc3c3d882d30f95 0x1f2403282c30176)) (q (w 0xec0af80b10f7a 0x2ee261891a80cb 0x62c03887bb0936 0xee01d80b100ca) (w 0x189a032c5370269 0x86c2e7851b0aae 0x277c0d782ab042a 0x57e28e86da8163)))))) (q (q (q (q (q (w 0x25c21083450a6d 0x135413c8047011a 0x7bc386418b8052 0x22cc444885b09c6) (w 0x3520c8c8030d3a 0x13fc04141938b32 0x25041e38904832b 0x19942d589490472)) (q (w 0x17cc44184811ad6 0x1d040ca888b0a0e 0x110418282a30ee2 0x1c2c37884e31502) (w 0x14f40c882a3032e 0x13c0c584a905ba 0x10ac21083450822 0x9e4046845108d2))) (q (q (w 0x52c0a384c309aa 0x3d40a180fd133a 0x1cdc1aa82bd01a6 0xa7423d80290656) (w 0x37401d81bd03da 0x1144c240298302 0x2361c881570652 0x51e1b783711309)) (q (w 0xa40a381310119 0x1412046c1810076 0xe441948da1008a 0xec04684ff1baa) (w 0x23627c80290302 0x1140ad80f11235 0x52e1c883e7008b 0x52c49d83e70075)))) (q (q (q (w 0xec0c0839109f2 0xaac280862c8297 0x23c278418b88ea 0x260452084a30316) (w 0x52c1aa836f06e2 0x37401f84f9011a 0x15b41bb408d8052 0xdc40a389810946)) (q (w 0xa406e835506de 0x2e5c316408f811a 0xaac2f0846b085a 0xddc25189851482) (w 0xa406e803f1302 0x23c1c88329061e 0x1120a5c03b0302 0x8409c8bb105d6))) (q (q (w 0xe4401d814b0317 0x14ea047c181011e 0x52e58a84bd0942 0x9e407982cb13f9) (w 0x25a079cb150296 0x52e0a681bf07b2 0xb640988d5b1301 0x3b425e83d70296)) (q (w 0x251c07980b701e2 0x3b606e83910652 0xa40c0803b01a6 0xadc1bb40f3811e) (w 0x260416c81190556 0x37543a481471482 0xd541b78371195e 0xfc046808f01e6))))) (q (q (q (q (w 0x2ec2046c02901ba 0x112047c0210a6e 0x841f08bb1003a 0xda4153808f01a6) (w 0xda419481c70316 0x60401d808d054e 0xa6c0e340458052 0x2d40698adc811b)) (q (w 0xa40c0808d0652 0x2d9a014c03b008a 0x12022c261030e 0x1ffa046c1870052) (w 0x1adc1ad81410456 0x23e3e6850f1642 0x17bc3fb84c30749 0x18cc17c40f38b0e))) (q (q (w 0x1fc4116834d0542 0x32c43fe81d101e6 0xd742b641479006 0x53628782d30297) (w 0x150c3fe8b1b14b1 0x3fc38e81d100ce 0x1aac39a89430c5e 0x17b43a087f506b6)) (q (w 0x7940a084af096a 0x17e453f81df0546 0x23c0b1814d028e 0xc3c11b8cc10a1e) (w 0xfc3e687eb0ff2 0xa6c1c8880301ba 0x11ec0228181011a 0x3ca022c0290076)))) (q (q (q (w 0x50423887fd03a2 0x1fac287814d06b6 0x90405f82fc811f 0x27943a740f383a2) (w 0x16843ff40ff9006 0xaac07f81410a7a 0x177c3a4838481ff 0x1dc43fb8617067e)) (q (w 0x51e1aa82a30b0e 0x330435b850f01fe 0xfc1b3824b04b2 0x1f34022835501ba) (w 0x1341b940ff8052 0x23407f80450052 0x2362878622808b 0x184418b84630a4d))) (q (q (w 0x185c3fe85eb011e 0x60c3b884710c32 0x1fac40182a30282 0x200a047c50f06b6) (w 0x23c0b140ff8306 0x51c1c882850532 0x6043f8850f01fe 0xca416180dd007e)) (q (w 0x3304002803b008a 0xa400281870052 0x32c436f87fc811f 0xae42ed82330426) (w 0x3fe0b183650382 0x19c42af82f104d1 0xc5c68086270e3a 0x15b41698b3b06be)))))))) (q (q (q (q (q (q (q (w 0x1a3c4e680ff0bc2 0xa8c25784b10ee2 0x1fe43f588030a1e 0xcbc16180dd007e) (w 0x58c00282851982 0x6041b283910532 0xec0228329011e 0x34942e740458052)) (q (w 0x61c022408f8d6a 0x64a014c029000a 0x8540e586270b6a 0x1a3c13782710436) (w 0xca439c4045895e 0xec014898f0302 0xcec0b9823e81ff 0x6fc00484c08283))) (q (q (w 0x11b407a80a705d6 0x1e92004c0d30272 0xf442bd80a7831a 0xe44142832f131a) (w 0x34c23689cb0106 0x12c0ad8433177e 0x2d419480ff0012 0xdbc0c081c10076)) (q (w 0x2dd2025c029131e 0x4c44fb854b081a 0xc4c38bbf0096 0x16340aa815b000e) (w 0x34c09c800901ea 0xca405a836f01fe 0xec0c081bd0382 0x71a003c029131e)))) (q (q (q (w 0x2606983e7004a 0x12413c8a5f01ed 0x6040ad80d30012 0x1c014898f0076) (w 0x941b88008804b 0xa44c7803b0302 0x34c0134025800e 0x604175802789aa)) (q (w 0x94014898f0076 0x15ec0538a7e8097 0x744e5862304ee 0x220a053c4f9131e) (w 0x3d418785ef019a 0x40427c844d0006 0x34c1df84bf0986 0xe5426084750596))) (q (q (w 0x34c1df84bf06f2 0x4c414880a7004e 0x374142825302a2 0x1c00483710096) (w 0x263c01281810106 0x9e01d80d30052 0xefc2118279097d 0x6343d140a781a6)) (q (w 0x1d7c5b68a751692 0x18e425682a30986 0x178418784f91396 0x20c02580a7003a) (w 0xe4414880d3004a 0x1c0048371004e 0xa401d8181131e 0x1eac0c68804804b))))) (q (q (q (q (w 0x12e069803a804f 0xec0c08a5f01f9 0xd5c16a40838096 0x101412a40a78bda) (w 0x5c2b980770d0a 0x12bc34782710392 0x272c4df81c280ef 0xa41d683c3077e)) (q (w 0x1e8a07bc16301ba 0x13c3a0866d0cea 0x9440f580170546 0x16241a683a9061a) (w 0xdc402580dd007e 0xa4c0b183c5050a 0xa4003898f038e 0x13c15d89be81ff))) (q (q (w 0x3dc26080ff00ee 0x9e402580dd016e 0x20c26a858d01de 0xe441498163050a) (w 0x940e383710302 0xec014898f000e 0x3de33a80a480ef 0x5841c283150f2d)) (q (w 0x22c1b0818d02ca 0x3fe02789bf1896 0x1142dd8313014d 0x9c4258878f0f2e) (w 0x12bc347826f035e 0x32c4305824c808b 0x1ff427284e30b76 0x1140c684670fe2)))) (q (q (q (w 0x3fc336826f04e2 0x1a3c4e68d5701ee 0x12c438587410ebe 0x8240ff82a3095e) (w 0x29e2618291050a 0x119c10885770cad 0x355c13880450392 0xa8c257875f0d1e)) (q (w 0x121a022c0dd007e 0x15dc0bb86030bc2 0x178409a874481ef 0x6e207fc6030aca) (w 0x16f44a086190ac6 0x74c29e80ff0b06 0x8440e482730426 0x1dc43478a5701ee))) (q (q (w 0x1e7c3c880a50ebe 0xa8c25784b1050e 0xcc44df40a5831a 0x29462140f7809e) (w 0xd5407b8045068e 0x60415e80a70722 0x37401f82910156 0x263c05b85fb0096)) (q (w 0x3bc01484c3000e 0x6ec012803b0106 0x22a022c07703da 0xd3418687a3031a) (w 0x1a3c13782130b12 0xa8c257866d0e82 0x12c06e803f000e 0x1e014898f06d2)))))) (q (q (q (q (q (w 0x22e0278207137d 0xa9c0458285000d 0xec0258077008a 0xe7a003c029131e) (w 0x5dc37a80650b3a 0x263c108827d0502 0xa9c0a181db046a 0x1c0b182950722)) (q (w 0x135407780770376 0xec01281810106 0x1e0258029131e 0x70c37884411b15) (w 0xefc4e589bf032e 0xeb401480dd16da 0x9400380f1097e 0x3ec0b1804b0076))) (q (q (w 0xe2c01d802501e2 0x12c25f8015000e 0xec012800701e2 0x72003c029004e) (w 0x13fc2714025803e 0x15cc3858883114e 0xa1410482a30cda 0x71c05e81430722)) (q (w 0x34027800907ce 0x1bc0b1801f001e 0x130c3be8a151396 0x257406780e11236) (w 0x10d4290400992aa 0x32141fb8a810092 0x65c38586f109c6 0x16dc4e583d50546)))) (q (q (q (w 0x1752013c2d90a92 0x12bc066868f13a6 0x9c15e897d190a 0x240dd858d0ae6) (w 0x58c01284c308ea 0x4e448d82a918f2 0x2854006800f003e 0x255402780dd00de)) (q (w 0x33c3be895d0202 0x1c0c080dd007e 0xb941c840098076 0xc012cd8901ea) (w 0x24194877d00de 0x1c067818112aa 0xca401240098076 0x2f0c6268308804b))) (q (q (w 0x32442b9840d0616 0x9405e80f5061e 0x49427684af0d1e 0x58c26184d30252) (w 0x3c48d853718f2 0x1df40378003001a 0x255402780cf01ba 0x1c0c0802592ba)) (q (w 0x1ffa003c0090076 0x58a004c7f1165e 0x1b40b1402784f6 0x12fc1b084c08053) (w 0x1c23385388077 0x255201fc19d0f4a 0x130c0cf80459236 0x16cc68086048093))))) (q (q (q (q (w 0x139c2e080870ade 0x205445583750996 0x125445080071122 0xfe024803e8097) (w 0x1262918b7d0199 0x11d4032c9f51159 0xaac259875115de 0x22ac06e884310ae)) (q (w 0x12cc3a8806480df 0x11bc370406588ea 0x132c2628419006e 0x199c309820b0092) (w 0x22b46b585e107be 0x19415081e9110a 0x1c4488aef08ea 0x1c2c455803f0ffe))) (q (q (w 0x19603782a30ee2 0x14ac037c3170c09 0x285c26584c504ea 0x1c40a85e10bfe) (w 0x1de15187710ebe 0x1da041c4750c59 0x1f8c456850f0296 0x22ac06e884300ca)) (q (w 0x1de300887680cb 0x130c1c480070406 0x1784456408780ca 0x22ac04388a10aba) (w 0x128a032c0650986 0x13e46b587e30102 0x22b400383210bfe 0x116c025846e8103)))) (q (q (q (w 0x13dc3358545167e 0x2045bc84cb098a 0x210c0038891115a 0x1c2c1ba85491156) (w 0x295c151875f0e82 0x19406e88a10962 0x234c510802c8097 0x2212040c2a30e16)) (q (w 0x8fc43b80810976 0x224440a84c30996 0x1ffc06e8843000e 0x12c03288ab007e) (w 0x24cc442408190ae 0x25bc13c804f0806 0x114443b823f0282 0x1c04085390c02))) (q (q (w 0x215c025803f0ffe 0x1da040c1970c6a 0x34c2928ab10986 0x12c0328007067e) (w 0x1054016852280ef 0x156c31a86f109fa 0x180422d81970996 0x1c448881510ee)) (q (w 0x42454b87e2810f 0x14cc23a8ab50202 0x8fc26180071562 0xe8438b86630d16) (w 0x504261804f1ad6 0x1dc4428087047e 0x22ac032804b0102 0x1ffc06e8843000e))))))) (q (q (q (q (q (q (w 0x116c2ad403f807e 0x13c48882fe8097 0x196257836d0d56 0x2282029c03f00a5) (w 0x18042f788770746 0x22ac18c8053000e 0x374421803f0f8a 0x1c1ef88ac80a7)) (q (w 0xfc3e288ab099e 0x105c30784e880ef 0x18241d08499079e 0xeac468870b13c6) (w 0x5a42dd865d0cb2 0xc642218059060e 0x22aa02cc0c5099e 0x1f1406e884301c6))) (q (q (w 0xa8c3264081807e 0x16d432480b301ca 0x133c18c8007102a 0x37442180c51156) (w 0x17ac088803f0f8a 0x16445680810bda 0x22ac029816300ee 0x37442187ff1122)) (q (w 0x14e003803f0f8a 0xbc32786350135 0x1a5417d86ed0d52 0x14c42b81e90542) (w 0x1c40a87ff018a 0x133c06e88430632 0x1f8c01f87c51156 0x1a32029c077110a)))) (q (q (q (w 0xe844f184f90bc2 0x22b4151870b0ebe 0x1dc4428053024a 0x133c06e8843000e) (w 0x1f8c01f87c51156 0x1c2ff88ac80a7 0x1f1402988ab099e 0x44c291403f807e)) (q (w 0xd401b862480a7 0x7dc0f8826c80b3 0x206553816280ef 0x58a045c22902c5) (w 0x264c0b1409b98a2 0x29e27c8320814b 0x8aa055c43b1549 0x45406a40b38526))) (q (q (w 0x754339851d00ba 0xaac35982ff062e 0x2b1a05bc4af0d56 0x2f628d862b042e) (w 0x9ca066c4630a71 0x1c7206ac1af035a 0x3962a280e389be 0x3be2ad8439085d)) (q (w 0x20d4016c41b0059 0x256c510885110b6 0x1a5c42440f1832e 0x148c077869d09fe) (w 0x3be0cb863502d6 0x1452056c4c30159 0x25d425b40f5898a 0x214442d88570d72))))) (q (q (q (q (w 0x169451084ff153a 0xc8207bc1190226 0x142c27040fb86d6 0x131c33f40ff88a6) (w 0x1bc40564113844a 0x12bc0cb85390cc6 0x38c2a040ad88ba 0x13e427884750ba6)) (q (w 0x12c42641258b1e 0x154c2aa8ac48097 0x145426284d08263 0x5120a0c0ff0836) (w 0x34043028bef03ea 0x16bc12381410cee 0x1a320a1c2ab0bc2 0xc8429184f90202))) (q (q (w 0x130c55880bf028f 0x148a0a5c23f067e 0x31c26f414d8682 0x21fc3134151829a) (w 0x5aa0aac1190b6a 0x132c273416180ba 0x18040b2c741098a 0x116c42882a30096)) (q (w 0x464077404b909a 0x13c2077c1970e02 0x185427c83350ee6 0x5ce08085e10c46) (w 0x60622d841508dd 0x60e1ec899903f5 0x31422387c301c2 0x62e05f88410f46)))) (q (q (q (w 0x12ea0c6c46d02c5 0x2f620c8cac90986 0x130c024419388a2 0x2a720cac4ff07be) (w 0x265c385843111b6 0x67627f865b0cb2 0x156a0dec39d0b31 0x596151860102ca)) (q (w 0x6fe1cd841709cd 0x70e09887830e81 0x146a0e5c45b1099 0x18d401e810d0726) (w 0x65c29c855b07ea 0x202c42681cb10ae 0x23340b6403d90a2 0x1c2c37487170cc6))) (q (q (w 0x7960ca887c83af 0x6cc40a89491035 0x43c3ec41eb835e 0x504445410f90ee) (w 0x203c151814d0e16 0x222443788d310fe 0x1c2c07b41ed91a6 0x213409a82a30a46)) (q (w 0x58207bc1ed109e 0x222c0a081510682 0x3bc444880f10fe 0x65c31a82a30e16) (w 0x7920b0c0dd02a3 0x5740b0886f143a 0x213c078884c83db 0x3dc0f681ef9016)))))) (q (q (q (q (q (w 0x32e404c40f781ba 0xc9a04cc15d01ba 0x50410984df0142 0xa6431b870b04fe) (w 0x1e543818963009e 0x1a04559861b0726 0x58c42484ff033a 0x4d442186bb07ea)) (q (w 0x158404c80bf108e 0x20f459888391076 0x37407b8809106a 0x44440780b68133) (w 0x234c4118d9f143a 0x65c31a815d0a46 0x34a4306814481ef 0x6541b181b50626))) (q (q (w 0x58443d887103e6 0x147426386c10ce6 0x6bc11d80310b32 0x4643208acd136e) (w 0x12c44e686a50ac2 0x21ba0a2c0c70556 0x37407b814502a2 0x1a9a04cc0990ac2)) (q (w 0x3c4029851b042e 0x213420d8a210726 0x2144405885b109e 0x65c38586350132) (w 0x20ea04cc0dd0546 0x37441a883901de 0x1e7c0a140998132 0xa641128243126e)))) (q (q (q (w 0x13c25c827f0cfa 0x6bc109823b0062 0x57456689b702d6 0x1dc43af870b018e) (w 0x1a940cb86350f06 0x22ca077c1630962 0x115c27b85e30bce 0x174422085b50aae)) (q (w 0x12fc23a83ad0646 0x27340cb86f1097a 0x130c30040f18962 0x3bc0b380c101e2) (w 0x2b415580bf0ac2 0x11bc24a8510815b 0x10040e182570c02 0x45437287070086))) (q (q (w 0x22406087930682 0x1a3c056805f01aa 0x65c257870b0c6a 0x31c26c85610f06) (w 0x5ac0e5861e8087 0x21740a084df00ba 0x1bc420d880b10a2 0xa8c0cb870b0c6a)) (q (w 0x264021885b018e 0x12fc24183988087 0x2dc17440ad897a 0xbfc0e481ad0502) (w 0x13c02b811102c6 0xdb429186ad0d4a 0x2de2b082ab0962 0xab426f814110b9))))) (q (q (q (q (w 0xa6414081c905fe 0x17402b81630f2e 0x1ab438586a5009e 0x214415184b106da) (w 0x10c05b885b1016 0x5244cd85ce8087 0x12c44e6884d0556 0x150410d80e280af)) (q (w 0x52412383b50b9e 0xaac406887110fa 0x58c05bc4b1139a 0x21342b080c700ae) (w 0x2dc0ea40578086 0x44418b851d0ce6 0x148c21682ff005e 0x12c4352805706da))) (q (q (w 0x21ec426880d0556 0xc82021c5610086 0x2fc2ee40579b52 0x31d205bc0990086) (w 0x40406e833f010a 0x58a042c0990a46 0x2dc02180850d5a 0x130c28983c0810b)) (q (w 0xcfc0a3868d14d2 0x57429181011406 0x26402180b7010a 0x37403a8b6c8087) (w 0x2122042c043017e 0x1c2c042814d0282 0x20f441c88470546 0x3740218809106a)))) (q (q (q (w 0x37404c80430152 0x17342f08b7e8087 0x5ac6cf83e30a7a 0x65c2588635139a) (w 0x2ac424f847502ba 0x2fc19d804f047e 0x6ec50540858086 0xe9c1ca812b1626)) (q (w 0x102454583f10b1a 0x341c48c4b076e 0xef419d80850dea 0x10c0ae80bf047e) (w 0x11342288538810b 0x13c11f83bd0986 0x214021809986da 0xdb42e48538810b))) (q (q (w 0x2140a540b7877a 0x11940b140e38086 0x25bc1f5846d0dea 0x4d4228833b007e) (w 0x2dc29c8731017e 0x8fc26180850966 0xf7c42e40858086 0x213c021823f0986)) (q (w 0x2b2021c08501c6 0x2fc5b6408584f2 0xc643ba89e2815b 0x22243de888b0bc2) (w 0x25a408740e393d6 0x342a077c97f132e 0x1c02140f1861e 0x2f3c4a488488087))))))))) (q (q (q (q (q (q (q (q (w 0x229a07bc6451086 0x6b40e8888d048e 0x3dc155860d0a52 0x1a3c25886a5043a) (w 0xfc06e8043095e 0x223412b88a681ef 0xa2414385a2821f 0x152406e84a28257)) (q (w 0x3dc0a2c0430287 0x65442440f782c6 0x53659881479076 0x95a0b0c0dd01ee) (w 0x4642d2880f10fe 0x154c2a88564833b 0x12c452b810f0256 0x16c10e85c70362))) (q (q (w 0x148c0a9816b05ee 0x5840cb8635033a 0x3dc0b1803f0086 0x11d427a40f7800e) (w 0xcdc1f585d314a2 0x191416d8aa50672 0xfc25181011082 0x12c44e682a30ee2)) (q (w 0x10c2a484b30e62 0x113a087c0dd1092 0x2fe45954153981e 0x84c1f581531072) (w 0xfc32282db154a 0x1d0406e884101ee 0x10c25987310546 0x43c0b584a3009e)))) (q (q (q (w 0x15240cb86351092 0x1212087c04301ba 0xdfc05182d10afa 0x295c16085d30b9e) (w 0x12bc31b84b1139a 0x43c0a64153817e 0x5cc452410f81ba 0x1dc402188a70b56)) (q (w 0x53625889cd0546 0x174c2e7849308fd 0x1be40a6853f02c3 0x46425889cd0682) (w 0x128c0f582ab0222 0x43c01f854901ba 0xf342cb414d8086 0x23ec2ad846f066e))) (q (q (w 0x1dc438586e50ade 0x21fc25987310546 0x16ac55d83410b56 0x53447285a5101e) (w 0x1d0401f8119022a 0x1ba0a6c0430546 0x189c45285e10b0a 0x14fc44688a706ae)) (q (w 0x146c00086f702c2 0x2b3411d81af0442 0x136425189b70556 0x2734151875f01ba) (w 0x654453406f8962 0x1a74190419d9106 0x54c31384c30b02 0x173c2cc855705a2))))) (q (q (q (q (w 0x2b3429f823b0442 0x273452b89b70556 0x1820a9c5230962 0x190c2b7846f158e) (w 0x165a030c4b909be 0x21fc03080330062 0x1c2c2d581951576 0x12cc39882a30e82)) (q (w 0xce0cb863502d6 0x131452481bd09ed 0x172c45985d70996 0x54c019888b113a) (w 0x1c0412f803f03d6 0x67429180c7032e 0x53429180c700de 0x43c07b803f0a92))) (q (q (w 0x11ba037c0070086 0x1a1c2048875024a 0x454080840d0556 0xa8c38588130222) (w 0x21d207bc4b1139a 0xa8c38583b90322 0x210408080f70086 0x1bc02188e501ba)) (q (w 0x283c0a4828e81ef 0x1bc405f816704ca 0x90a087c3eb032e 0x99c60189cb0b36) (w 0xdb417f804f0392 0x1a943c18741021e 0x3dc10982ab0962 0x101c20480b303a6)))) (q (q (q (w 0x10c20681010d0e 0x2bfc301410f80de 0x27d42f080d308ea 0x3dc6cf80e30af2) (w 0x12c44e687830ebe 0x43c2d282ab01ba 0xf2403040e38232 0x20e41578a0f1176)) (q (w 0x212434383eb0812 0x38c41e88091662 0x1e0c0cb870b0de2 0x97c02180dd081a) (w 0x44408a810100de 0xbac09c863c80c3 0xee4346800509f2 0x132c2628b3e81c7))) (q (q (w 0xd0438e80af0a8a 0x203c2588a5702a2 0x15e45bc811910fe 0x16946cf82a30e82) (w 0x41c080858f01c6 0x374037806101ee 0x38e0548b30815f 0x18606e8061015e)) (q (w 0x2be23081bf0ab5 0x6bc018823b0225 0xc64db8acd018e 0x132426585170191) (w 0x180c5a48b79098a 0x20f442384450af2 0x2841ac80dd1012 0x212410986790d5e)))))) (q (q (q (q (q (w 0x1d0420680b303a6 0xc442087830ebe 0x148c0cb863502d6 0x163c12f80610086) (w 0x329a018c0dd00de 0xc8427c854b0b3a 0x128c19f85250986 0x18d405f816b009e)) (q (w 0x37401881970a46 0x21ba018c06f00c2 0x21f2059c0bf08da 0x2fc059819508da) (w 0xc40a880b38a46 0x3740a3806101ba 0xbfa018c03100c2 0x5e2030c6ad160e))) (q (q (w 0xc4c167887b0106 0x2fbc10a81f713be 0x15040e8837d0cda 0xd0438e86f902c2) (w 0x454088816701aa 0x12bc34789cd0b1e 0x1034525806109b2 0x12c435282ab00de)) (q (w 0x374021803102c6 0x189c35a887a8107 0x8542cc8bef059a 0x20344388b0700b6) (w 0x2240b589b7159a 0x37452580610106 0x65c31a816300de 0x103401884b10d4a)))) (q (q (q (w 0xe42041c2ab0086 0x6a43368285058e 0x59c4f58213061e 0xbfc2948bef0f3a) (w 0x46447289d301d6 0x12c4352816301ba 0x10c20684af0d1e 0xffc6b640c98556)) (q (w 0x226444484cd03e6 0x3dc35a80b081ef 0x2fbc36086e3059a 0x9ac131851b0972) (w 0x31c02d81af042a 0x148c0b589b7159a 0xaac04180c90112 0xa8c0b1806f0b1e))) (q (q (w 0x1a940cb87010c6a 0x20e01884b1139a 0x2c619c812b0dbd 0xfa4030887510e2) (w 0x117c1b686ad009e 0x12c43528101022a 0x1eea030c4af0d1e 0x13e44868b0f04f2)) (q (w 0x149419f84c30642 0x22429180bf018a 0xc4c6cf406180c2 0x85414482f902aa) (w 0x59c1be866d0672 0x274c47284b10d4a 0x46440780dd0086 0x32405882fe8193))))) (q (q (q (q (w 0x45447289d310fe 0x12c435280dd0232 0x2c602184af0d1e 0x21ea064c1b301c9) (w 0x21d458385650af2 0x39604484b114ae 0x62c01d81d11875 0x13c02d80c901ca)) (q (w 0x148c0b580bf018e 0x20c03080b10c96 0x58c037858f01ba 0x12c452b81970c6a) (w 0x11ba030c0430062 0x292c41c8cbd0216 0x58c0ae81011662 0x2c626580cc8107))) (q (q (w 0x1454370810d09bd 0x60c24688470162 0x111c525883b0b96 0x20e43ca804f00b6) (w 0x20c044864b02d6 0x65c38586350de2 0x58c2c7840d0f06 0x374404883d0086)) (q (w 0x33606e80a88107 0x38c06680dd028d 0x18403780310106 0x3c417e403181ba) (w 0xa0410981c90d5e 0x18625886a504fe 0xea018c0070061 0x333c17f403b875a)))) (q (q (q (w 0x1be25886a506da 0x48422083c90a11 0xf40e585f708de 0xa8c3858851109a) (w 0x137c0b381970de2 0x18ec02c8835018e 0xec2041c80b10ae 0x215422a8cc50796)) (q (w 0x640b040cd90ae 0x10dc06682f70ba6 0x147437b86db0106 0x215440580c70002) (w 0x12c44e68a57106a 0x642b863b00b2 0x18942c982ad0479 0x13cc23a83eb0ba6))) (q (q (w 0x11bc42784f909e2 0x1c2c41a884d007a 0x1cc425889cd0546 0x215c06e863b0966) (w 0x142200cc0430062 0x11546628ac70796 0x72431584df0242 0x136403289f7055a)) (q (w 0xa8c385880b10a2 0x16412f84b114ae 0x215c1b6804f0c76 0x17d201ec43710aa) (w 0x136c27d82170996 0x146c3c48ac7083e 0x14b402987590c56 0x6421b803d109e))))))) (q (q (q (q (q (q (w 0x18ec02c800106da 0x215c41a880b10a2 0x12c44e682a30e16 0x97c018804301ba) (w 0x2aec07a40018202 0x21742d583df10b6 0x213c021885510a2 0xe0c0fd84110062)) (q (w 0x38408b84df03de 0x117c06387b7109e 0x20d440580bf018a 0x374151874110ae) (w 0x6600081010062 0x60427c868d109d 0x2144426860108de 0x18d4151870b1016))) (q (q (w 0xf608081970de2 0x1c2c032c41f0c55 0x213c029885d0546 0xbc01e8437028a) (w 0x202c000801906da 0x216a000c25f0062 0x24c42cc84f70836 0x17dc237805d092a)) (q (w 0x215c4058851109a 0x12cc39882a30e16 0x148c0cb863502d6 0x18ec06e88350002) (w 0x115200cc0310086 0x2fc00c89110076 0x40b5804f0a46 0x10c01881970c6a)))) (q (q (q (w 0x128c019885c8033 0x429180c70032 0x20d442a880b04be 0x10c06e88570a92) (w 0x57c1d840018062 0x164442d4019818e 0x7442588a5710ae 0x10c42a80dd106a)) (q (w 0x16fc00c85668107 0x3362d586671576 0x3344a6847b01d9 0x129c08b866d050a) (w 0x215c405815d02ce 0x12c452b82a30e82 0x1edc0d480bf03a2 0x21540758797018a))) (q (q (w 0x37441a84a3109e 0xc404180430a92 0x3340ca885c819b 0x128c42781ef086e) (w 0x20c06e80430a92 0x336018800102c6 0x16c071c2c50565 0x148c1b682ff05fa)) (q (w 0x58c0e88083019a 0x1a9441a88550002 0xc402180dd0962 0x38c17e4001800e) (w 0x13041d681a28107 0xcfc1ee81ee819b 0x7440758797019a 0x3842588a5710aa))))) (q (q (q (q (w 0x2fc41a80c50f6e 0x213c08b819481c7 0x3342b2833f0192 0x213a064c4b114ae) (w 0x149426f80b3022e 0x14d42618515158a 0xbd45a48301092e 0x15e45bc80c9039e)) (q (w 0x58c42d885d0162 0x214405f80c701c6 0x163c41a88551016 0xa8c3af87410002) (w 0x2ce02180dd0062 0xbc0e8808305fd 0x216c05880bc8107 0xfa442780530106))) (q (q (w 0xf4027802f086e 0x2cc291836d0202 0xa8c258870b0d4a 0x10c42a880b10a2) (w 0x401880dd106a 0x131c113403d800e 0xdf433680350472 0x13da01ac0c702ce)) (q (w 0x12342e5885b0162 0x16645258183109e 0x13c02d8d7f088e 0x3ac3cb803502d6) (w 0x202c428815d04be 0x1034000858f10aa 0x10c0cb8635007a 0x2ce01880dd106a)))) (q (q (q (w 0x295c0588019134d 0xac42740bd8962 0x216c05e802b822e 0x10c42a880b086e) (w 0x58c01880dd106a 0xeba05ec0010166 0x60424a803709be 0x17dc2378a0f0182)) (q (w 0x21440b380bd109a 0x42c788551016 0x1bc431a82a30e16 0x20d40638043032e) (w 0x269a05ec0dd0062 0x295c42a885b0076 0x5ac02780bf0962 0xc40cb8635017a))) (q (q (w 0x504025403b8086 0x174025c4df10b6 0x2f40b5803b109a 0x163c42a880b10a2) (w 0x18d4151870b0002 0x20d40638043032e 0x2ba01dc03101ba 0x1e5a057c2a30e82)) (q (w 0x14405ec2810532 0x1664015816b009e 0x125c2f080af09ee 0x216c6be80b10bde) (w 0x163c42a880b10a2 0x18d4151875f007a 0x2cc0b18043032e 0xec17a81c90002)))))) (q (q (q (q (q (w 0xae06e8031106a 0x1740b58037141d 0x283c0608400806f 0xa8c38581670302) (w 0x65c31a86f1006e 0x127402780bc80a3 0x12e4371805102d6 0xac42685f7006e)) (q (w 0x2cc0b1803b0392 0x20d44058851018e 0x1bc431a80010b1e 0xae06e8031032e) (w 0x1c2c405806510b9 0xfa4427805304be 0x10dc000804f0202 0xa8c1b68523005e))) (q (q (w 0xcca01dc02b0062 0x111c18786c90b72 0x58c0e8805505fa 0x5741f480930076) (w 0x1034000883510aa 0x1a940cb8635007a 0xdb402781010962 0x374018802b0a46)) (q (w 0xab4025403b8086 0x58c3cb829900de 0xec4268d7f0c3a 0xac291836d005e) (w 0x2154405885102ba 0xf4000858f106a 0x65c31a82a30e16 0x1c02180dd0062)))) (q (q (q (w 0x5a4041816c8003 0x21f2015c6630d56 0xfa2017c86f01de 0x27840bd403180ce) (w 0x1a0a01dc0010fe2 0x1fdc54e86670986 0xc640281010062 0xf6403388c30129)) (q (w 0x15245d6843d050a 0x29a01ec8030ffa 0xf411f868d0986 0xa8c3b8874102e6) (w 0x200c08084b1139a 0x17ac2308690807b 0x1fc08d811d0cce 0x1ffc53f803d0fee))) (q (q (w 0x200c40280b10062 0xec5de87f90fd6 0x256c21b80010202 0x286a018c079032e) (w 0x28445ee403b80ce 0x295c0b18a4b0a7a 0xf61d680010962 0x1b414c80150501)) (q (w 0x27201ec03b007a 0xf601e82ed00d6 0x199c1f584511479 0x10e3fb88051566) (w 0xc40cb87010002 0x147c0f0404b807a 0x146427885d09fe 0x4ba029c29900c1))))) (q (q (q (q (w 0x12c5de803d0562 0xfb429e8502807b 0x84c1ec8acd1292 0x1b414c827f19de) (w 0x1fc4259873101ba 0x50a025c001100a 0x18341ac83f30ac2 0x29fc02581630012)) (q (w 0x1fac3f88803100a 0xa8c3b887410002 0xfc01884b30e62 0x10a004c0cb007a) (w 0x1892021c1970e02 0x140c29e85490aea 0x14c0b1860d043a 0x1ac05f801100a2))) (q (q (w 0xfc004804305da 0x406e8031007a 0x174c23a83968013 0x84c2d3853d081a) (w 0x12c44e682ab159a 0x229a008c4090fe2 0xc60e88689083e 0x213c3cb841f10b9)) (q (w 0x170429e8b1e807b 0x1ff42bc8b3f038a 0x130c262850b047e 0x2014127855b0162) (w 0x10dc3fc88031206 0x12c452b82a30e82 0x18340808c388087 0x2445e80428097)))) (q (q (q (w 0x107c40240518002 0x5c4029c7f70f1e 0x240cb895b0002 0x460a400980a2) (w 0x2460a405181ba 0x2b12004c00101ba 0x15e418983170a4e 0x20144018b730836)) (q (w 0x1d043af855b092a 0x1e0c1fd86010e16 0x1fac3f887f50ffa 0x104c4a540558002) (w 0x2af43be80051396 0x65c3788bc307d6 0x2ec068405d82c6 0x2af406c877d02fa))) (q (q (w 0x103463d805c80c3 0x1d9a02ac00900aa 0x19606e805d87f6 0x14dc0bf406b8002) (w 0x1be63185f680db 0x92c1c880251391 0x102c21282310492 0x103406e81fd1786)) (q (w 0x96004805500d6 0x27942b18b5d0b9d 0x2c42ad89cd100a 0x200c1fd82ab0962) (w 0x158400087f90fe2 0x24012858f00c2 0x240368064804b 0xc82012c0250002)))))))) (q (q (q (q (q (w 0x1c6c2b184ef091e 0x27944fa85cf0a82 0x27343fc88030836 0x256c40280ff0962) (w 0x16b43174055832e 0x125456285150bca 0x2c42c089310b9e 0x26a4300846f0af2)) (q (w 0x1fd43fe88030556 0x256c3fc87eb0fe2 0x295c1518741032e 0x12cc39884b1139a) (w 0x744522816280d7 0x216c0378591019e 0x293449a406d90aa 0x58a037c87510f6))) (q (q (w 0x295c0368c7b0096 0x401f806b0962 0x3292025c0250012 0x1fd430084c31672) (w 0x12c1c48001123a 0x1fda012c009004a 0x5944ad84ff0322 0x1ff43fc81970ab6)) (q (w 0xfec3fa858f08e2 0x9400488030002 0x1ae63d804b8002 0x175c26280af09ed) (w 0x1a8c277406d8162 0x19ac0368b790ac6 0x7442b285450e36 0x2c42bc806b02c6)))) (q (q (q (w 0x2443a887110f6 0xa8c3a0858f004a 0x912035c4b114ae 0x26bc1fb406d803e) (w 0x199c453407988de 0x1b422d80791106 0x12c0128c7b02c6 0xa8c3a0819712b6)) (q (w 0x64438f406d80d6 0x1e60cb895b08de 0x1e43f38abd0d39 0x94035806d08de) (w 0x1ae0cb895b0096 0xe1c0ba86f502f9 0x96025802500d6 0x158c4a085af0371))) (q (q (w 0x11bc2d585850bfa 0x201458886010836 0x1fac3f887f51006 0x1d040cb895b0ff2) (w 0x184025c2a30ee2 0x94004803f0002 0x199c15889ca80c3 0x213443e886f005e)) (q (w 0x1144c5402f8966 0x11bc2618c850562 0xbc0cb895b0c02 0x18401f80010096) (w 0x37460a80250012 0x40400840098002 0x46204800109e6 0x4455583950819))))) (q (q (q (w 0x11dc37040118812 0x2b342e584630072 0x2fc432a84590276 0x65c38087f90f9a) (w 0x1e3c6528518804b 0x256c01281a5034e 0x163c21b8009032e 0x4400087f70fe2)) (q (w 0x2cb42158a628023 0x962048a4b0b3e 0x67c01286930819 0x1e72012c0090022) (w 0xaac23387ab067a 0x256c31b812d007a 0x32140cb84af0ab6 0x130c11f88c8805f))) (q (q (w 0x684012802e8073 0x4600480110336 0x662012c50f1811 0x58c31783570622) (w 0xd1c0fc828d0ade 0x2b1c28c83d3050a 0x69c3c781c509ca 0x23e43d780250f9a)) (q (w 0x1d043b8880514fe 0xa8c4ad86ab0c6e 0x1fac3f88197095e 0x4400480010ff2) (w 0x23 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(2,1277980),(3,33),(4,12483559456),(8,7637789802915581845536),(9,128658364293235),(12,193140409412957761349448032266),(13,1612398076126617638),(14,121510666289266),(15,14698012786),(18,1711436585125765149),(19,792727004046802990),(20,113809185431598),(21,8782565639842110285384908540207126),(22,479137679226583892740415189155276554231831),(24,7139977687914897128772547664732192),(25,36223998451289713939611786091587387410),(26,2150190451166623591223145204506647),(27,12323713114164265476107),(28,113809654857817),(29,1058466322848465041),(31,1917034),(32,55009482455701102111481881),(33,8080606236278731833374),(36,7969407821038171185178),(37,70729761343770574345994270),(38,103916399476766),(40,1523766),(41,12987489699481373638686),(42,391223812942663241679377793054),(43,927827291051507744),(44,58830448975883),(46,8043708257726764417054),(49,5608458773932340879376),(50,981897979067891742),(52,100063209275446),(55,111834124744431857392271410),(58,119309226369078),(59,1360118426701742121),(61,1630431714076123171),(62,127006882013353),(64,12550774830),(66,1040451924137287830),(67,70729761051008010191036447),(68,355810211233259546),(69,102815948431406),(70,563016481593196573),(71,276895188119542529707702894009510433681369394770706466),(76,1040445315523797014),(77,842268248410013742),(82,15503999022),(84,120408737988662),(85,109412398843081409199398927),(86,15503917079),(88,8120770592),(91,8523328055557337899030),(96,43435876941838),(97,13892837529),(104,927827294809686048),(106,166029410197518),(107,127007083249814),(109,13577839586020957044783),(110,183),(111,129207784399023),(112,117108257243250),(115,8701401335480732963349955216662553),(116,4612231017210124361753),(117,463901001343295505),(121,108210298381827194577412143),(125,127007485296672),(129,1012721392360838498943123038222),(130,990912328102273181),(134,409868250168680467),(143,10671571089),(144,27202970916779489044348938),(150,85771571306524),(152,24696889423),(154,15772475506),(156,1646745),(158,932356183070220359),(159,8634058098081557733406),(164,113257550340174),(165,8523382164179311132703),(167,15503843374),(172,1302673),(177,1425454),(180,1288047087694594070),(181,1288047087694594062),(183,259998239105312797957019664415),(187,15638249622),(188,8080619703639388446734),(193,954876934147416206),(194,129205167054999),(196,563016481593188412),(198,13892763694),(199,68724778598429),(201,129207314800721),(202,562999983348113434),(203,428),(206,8486484114702401265690),(213,842269348995481720),(219,544750443698991235197847158899),(220,14905419600110310195234),(226,1053929183887818782),(227,12081004712),(230,69520835506133846121111594),(233,129207784276138),(235,106695672934762270240792590),(236,120410617364555),(238,127005338452137),(239,68727262240860),(241,12550791327),(242,7600468428817527201818),(244,120409074057373),(253,14228750536),(257,15503999183),(263,1908873),(271,32342455257719094366240786),(273,2140029502325308669962),(287,15503917263),(301,1941645),(311,1360113478899417102),(313,1360112928808026126),(316,14564294809),(335,13577857559735992901680),(337,413),(346,1053968766306558000),(348,102816485367922),(351,100067639189619),(355,129207784415402),(356,932347938948333688),(364,124256894992498),(365,563013182521401386),(367,96218677321873),(375,927825091356991543),(380,1396146674501828646),(383,1396146124410372118),(385,119856431865937),(398,12550660253),(399,517973337956999210),(400,6174736416),(402,1360112928807968785),(408,13892763790),(415,14698569842),(417,1058472368820052110),(419,711647909250457630),(421,12081045679),(438,17594266599438),(445,563016481593032760),(446,463901001343385614),(448,120406859235442),(451,129208120270962),(452,15705333875),(455,70730646877534465519370282),(464,193520221224992),(468,124808731189362),(473,129207784661199),(477,26127463994133958726140578880025575451838367604751),(495,68725584363552),(496,13892763793),(499,12416549017),(503,69521277926230652866912298),(509,113260301525022),(510,1837523629186359375),(518,15436898419),(519,1053962173465280654),(521,68724845707293),(522,3724613747799608054975243769990684050920300571),(531,127008760791121),(532,8154384206473894936712),(534,30790016974870),(543,1504246261309063182),(546,819723859510845494),(547,1058459725644046478),(567,193520221151264),(569,119856431824928),(572,819705165866516512),(573,103365435662481),(574,10551893420373096783894),(594,127007485706263),(597,842273197286178931),(599,432),(600,420),(601,416),(602,424),(605,14698610802),(612,299611715936415142285970522137),(622,563016481593196635),(623,224852409729034),(624,193520221159456),(628,307039356319764441765379637276),(629,11812593815),(631,1824012830304206920),(644,1837523629790265373),(646,7674638252319962136712),(652,193519952330769),(657,17594266632214),(659,37782953631507184999530530),(668,5906235424),(672,194620672491619),(676,15705358563),(679,517972787932479526),(684,517290344743221005784890492409459530735650),(685,6174670880),(686,66528238952536),(689,1824026575273435208),(695,1837537374155546696),(696,842274297200484497),(701,68726658039856),(703,8080619703640395087903),(708,6936818044912748806259),(709,15638249672),(710,15638003880),(712,13208413755560050876454),(714,14942074387581001416719),(739,26391433527334),(748,102816485163122),(749,102816485294194),(756,113811266068646),(759,66527366414392),(760,15168323698),(767,68725382578205),(768,5906227232),(771,109412029908202684592807978),(784,68725382553625),(785,563016481593196636),(786,58830449360938),(788,486447589735653418),(790,63779392602162),(791,15089887040847405711394),(792,113257751445536),(794,3514655),(798,113259898961952),(802,8634112154473641828406),(803,981871590386171934),(805,10551749296938616569873),(809,102815746965619),(815,17531416866987304116437002),(816,48383813427217),(817,3547423),(819,68725584298016),(820,114907354587184),(822,463901001410535438),(823,12987327562194717425696),(829,711654508400476190),(835,1058470171944501402),(836,8486322008206566809616),(838,120960977158258),(839,3547439),(843,8701453329566956643176049119846423),(844,102816485294234),(845,1053962173397565454),(848,6899870500373311791134),(850,3449143),(854,355810211233259542),(856,1072103831903888079218748375054),(862,86446239594516636052193327),(873,120409073991837),(874,725166411156275228),(879,11142297321521979711530),(883,1053945129088696474),(888,3514703),(893,1612355193965133894),(896,3514715),(912,96768768680081),(920,3416427),(922,3481963),(947,8043600158136333500446),(962,14020376745076430102620),(1021,14497210527),(1119,196819561537571),(1137,1693419988130259032),(1144,544992183518961681),(1146,104580717454789896468922394),(1148,1585355589789130782),(1152,126453501706321),(1153,86871082934302),(1156,3481959),(1174,2914833287466285522969),(1180,127558852591791),(1193,87971601793177),(1197,3514721),(1198,10671571097),(1208,3481903),(1211,8633859946850014077069),(1213,13960339658),(1216,124806650757288),(1219,15571148975),(1220,13356496664934795034666),(1221,12987489725870190493728),(1223,86871888756769),(1235,1612355193964904486),(1236,8633787858466026315806),(1240,12987435652987310800928),(1244,3481969),(1246,15906513068),(1247,927828394320977935),(1253,13825605713),(1254,3449203),(1257,8486484158686758821927),(1260,102816753819802),(1263,3652689537967054798858),(1266,86869271273502),(1267,486445940266885152),(1269,8043600154838469697559),(1274,13651153631026661179442),(1284,5829855740959857762334),(1287,183623744045070),(1288,13208332681418425950255),(1291,1711436585663037469),(1308,96218677321870),(1311,1058448728716075162),(1323,3449191),(1332,120410617782426),(1341,102815948423322),(1343,1053929182612791326),(1355,102816283861146),(1358,1585335794418778144),(1360,102815746990234),(1362,1630371791766306890),(1367,113260167405649),(1368,127007687565462),(1369,1558314196654440474),(1375,1585335794418704416),(1380,193519952715808),(1388,4464575980033731199001),(1397,179226368655431),(1400,14094557386),(1402,129207784538314),(1411,8486430115490425069607),(1415,1058466873409683661),(1416,13577857593823336398878),(1422,1657453319558070320),(1437,14020088512500852416604),(1440,702645112874147868),(1444,1693419988130259000),(1456,15503868057),(1462,15503917206),(1465,13872987458213014601758),(1474,111061144649821),(1480,986391685037899933),(1499,15436054633),(1514,13651153627726985224245),(1556,11812593834),(1582,85772108242972),(1586,15638143144),(1596,1720463),(1602,14631010397),(1607,53199082463666751791022216),(1611,119857371389982),(1618,86871619870750),(1624,1058472916629209118),(1625,128104850071694),(1628,113261912137782),(1630,7600878300365559554063),(1644,247605237042488134778759692312),(1645,111611974221965),(1653,96768768680078),(1724,108203104088588605979025455),(1746,10201563225),(1747,10469965917),(1748,113260167405646),(1749,122105197364106410368237602),(1755,128656685768782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x104a012c5ab0049 0x21743cb87d508ce 0x4b428787aa805f 0x130c29c83210a32) (w 0xf60cb895b0ff6 0x11623380250f55 0x440cd81a10079 0x23e465240118012)) (q (w 0x65c4ad8009100a 0x4400087f50c02 0x140c78da4807b 0x67c068855b1b52) (w 0xf40d089cb0336 0x17ba008c0110012 0x32943d787fd0632 0x23c201eccb11006))) (q (q (w 0x1eb43f087e71682 0x23e401e40618f1a 0x24402819712b6 0x369201ec0010022) (w 0x18a035c5390826 0x119c3d4878b0af2 0x66c030806b1202 0xf4030c19f0342)) (q (w 0x109c035403d8012 0x67c0d0819b000a 0x2401e8cb1070e 0x1b52008c0010022) (w 0x1dc440281c5004a 0x200c3fe82a30af2 0x401f80090fe2 0xf600480610022)))) (q (q (q (w 0x325c3e681a70085 0x201402580fb004a 0x1dc401f80010fe2 0x11403540018546) (w 0x14e2012c2a30ee2 0xbc0128c5d025a 0x40cf81a10336 0xf4008803f0012)) (q (w 0x200c65280e88003 0x64c64240098f5e 0x65c4ad83a10a72 0x11d40ec86248023) (w 0x9625889cd0ba6 0x1e3462e86610fb1 0x143c4d8402f8f5a 0xbe068802f1b4a))) (q (q (w 0x58a01ec29902c5 0x1cc0b14043845e 0x12e0f38162808b 0x58a030c1db02c5) (w 0x9f40b140639272 0x1ce141816280db 0x58a03cc29502c5 0x28e40b1407f852e)) (q (w 0x24e1a581628107 0x58a04ac2df02c5 0x32cc0b1409d89d6 0x2be6758162814f) (w 0x1b9a059cc2902c5 0x97c4bb40bb84be 0x3264c38162817b 0x58a065ca3f02c5))))) (q (q (q (q (w 0x1c840b140cd8d42 0x34606f8162819f 0x58a06fc34302c5 0x6140b140e38bd2) (w 0x3a60d5816281cb 0x58a076c2c902c5 0x7740b140ef83c6 0x144003800081e3)) (q (w 0x155c2a885ce8003 0x1c406c833080a3 0x3d619f817880e3 0x14e207bc16f13cd) (w 0xcbc00040ff8986 0x420680d0820f 0x1e4030806c8217 0x10c04085db1302))) (q (q (w 0x43e085800101a2 0x11bc21d81030a11 0x13e41f581048207 0x229c2d586230b2e) (w 0xa84012853f114a 0x12d439a812703d2 0x11422741118002 0x189437d83eb075a)) (q (w 0x84c25a89090a7e 0x229c2d5808c8227 0xb6c459408d8226 0x84c0468113914a) (w 0x84c01f8111000a 0x3360c380cc811b 0x2124402881b0205 0x262431286fb0aaa)))) (q (q (q (w 0x1c2c29f831f05b6 0x242425786630546 0x40e05884b50e6a 0x456453818f10e9) (w 0x3344c741038206 0x140898103019b 0x234109803f0222 0xa1414f408d8002)) (q (w 0x724039806d0052 0x2e44002406d8b22 0x17840c48a1706aa 0x3b403688a70b56) (w 0xa8c3b887410002 0x2088c4b51212 0x16411141198da6 0x13c0b5836d013e))) (q (q (w 0x7241428239004e 0x15e42c88b11163a 0x198c15187410a7e 0x41c25a8909095e) (w 0x2013c103022a 0x369c2374059819a 0x1402c802710f6 0x1c2c01f81110232)) (q (w 0x236087808d0546 0x204fc2db1009 0xd9400040cd8572 0x46611680008223) (w 0x2021c0430001 0x4a4000411b824e 0x48e0918000823b 0x2092c3690001)))))) (q (q (q (q (q (w 0xd3c000412786a2 0x4ae1a980008253 0x2045c08b0001 0x194c000412d8692) (w 0x4ee53d8000825f 0x204dc09b0001 0x134000414193b2 0x4860838120809b)) (q (w 0x20a1c5710001 0x2ec0004145863a 0x41608280008177 0x20a3c5890001) (w 0x2a8400040cb8196 0x54654b8000829b 0x2040c0810001 0x176400041538956))) (q (q (w 0x5762ed800082ab 0x20afc1070cbd 0x37c00040d181a2 0x5860f4800081bf) (w 0x2072c0e50001 0x1a6400040e981d2 0x3b6076800082c7 0x20b2c1b70001)) (q (w 0x41c1dd400181de 0xd6083803481df 0x71a015c1070055 0x19142e940838106) (w 0x28606380a10146 0x33a04dc09b0105 0xcfc2f8407f80fe 0x43c067c5490147)))) (q (q (q (w 0x4cc02c408d811a 0x23606e808c80b3 0x1140718015081d 0x38e20680d1002b) (w 0x38c142803d0569 0x84c046803f0226 0x1372071c40d01a2 0x41e44188a70b56)) (q (w 0x43e42082db1091 0x16ac2748607114d 0x2c41f784c5083a 0x144037860108de) (w 0x12d439a82a30e16 0x1be08984b1139a 0x49403782a10251 0x10340688103000a))) (q (q (w 0x34401f80070226 0x23410980e3081a 0xfc036810680df 0x3a420680d100db) (w 0x12d448482a30e82 0x9c0a6800481c7 0x1c074840d01a2 0x38c20680d1007e)) (q (w 0x52013c08d00de 0x2340aa81c700f2 0x5601380430116 0x540b180450135) (w 0xc1f38210802b 0x1fc05781771316 0x71c030808b013a 0x1c2c04581550126))))) (q (q (q (q (w 0x4c443840038546 0x20ec3338848808b 0x9c00140619972 0xe0038015011a) (w 0x71c2ad80951395 0x2340a6813b190a 0x1c0018163002a 0x148c05f818c8007)) (q (w 0xf9c01e8390802b 0x20143b3890311f2 0x40404680150c8e 0xa8c385812d0116) (w 0x3b200ac0070006 0x2424151874100da 0x23400a810b096a 0xa40b58052804f))) (q (q (w 0x5740408083009e 0x12bc15186630e16 0xc080808d004e 0x37a00ac007002a) (w 0x198c032816b009e 0xc080808d095e 0x1a5c47a4027802a 0x22fc019888b10fa)) (q (w 0x24240cb87010af2 0xa629180c7096a 0xa440c80331165 0x2212014c523018e) (w 0x67401488ab010e 0x234013806500c2 0x1c00a80030202 0x5602783308007)))) (q (q (q (w 0x1804237807b0829 0x1c2c257866308b6 0x1cd40cb86f10546 0xa8c3a08045096a) (w 0xa66db838e804f 0xe00080dd0005 0x5540e38093015d 0x1ff404f87fe8067)) (q (w 0x222c16d8884807b 0x29fc31440459106 0x1ffc40287f50fee 0x1be087884280db) (w 0x22aa03cc3550251 0x53c001407b8226 0xe24052800280ff 0x11ba043c0cb0107))) (q (q (w 0x1cd41f58989170a 0x65c25a862512b6 0x1401f853d00b2 0x32c0aa815105b2) (w 0x4ac109807f010e 0x21e021808280b3 0x29401983a918f1 0x1640458003010e)) (q (w 0x4ea045c1530067 0x3c40e3408d8066 0x22c02c80cd011a 0x3192019c0030066) (w 0x12ec00f80c9014e 0x5ac027801680b3 0x65c2918635017e 0x16602c8002802f))))))) (q (q (q (q (q (q (w 0xf0c107801700d9 0x10c109804b0192 0xc019810100b2 0x5e003808700fe) (w 0x35c031807d0b19 0x1cc00780e50096 0x5c00180b30096 0x2040e3400f8106)) (q (w 0x3c00180f102ba 0x122001c0dd002e 0xa007c4c30212 0xc9434440018002) (w 0x26fc0e68273068e 0x242001c4b512e2 0x5e0118067053a 0x1af406d81091565))) (q (q (w 0x25ec1f58cdb002e 0x32140c3855b08a2 0x1c0431a8005009a 0x71c1518741032e) (w 0x4641d981510252 0x2ec15f8001081a 0x274a00bc001057e 0x149c2ac40318062)) (q (w 0x10fc58382728067 0x25c6478451009e 0x1aa021ccdb07d6 0x10c0d4863d155e) (w 0x65c25a86f112e2 0x143431e4043800a 0x1a1c12d89bd190a 0x1340c380430b3e)))) (q (q (q (w 0xa740118005081a 0x71c00b82130002 0xc09481510232 0xafc0008213002e) (w 0x229c03c81888007 0x17c03d837d1142 0xc037803d0052 0x5c1098001057e)) (q (w 0x229407587a88007 0x2edc6bc40179006 0x54a011c8a7115a 0x8c42440038006) (w 0x229c07587aa8047 0x5aa014c849100a 0x36aa021c36d006a 0xdf42e380770b2a))) (q (q (w 0x1260e884b512e2 0x65c31a80d50085 0x122021c4b512e2 0x2fc0638331101a) (w 0x13c02f82f905fe 0x12c4352804303a2 0x124420b84ee8093 0x170c311871b0b06)) (q (w 0xa1c2d985410b8a 0x17844fa808f0b9e 0x14435282a30e82 0x2294025c4b1139a) (w 0xb0c0248813114e 0x12625889cd00a2 0xd1c1c881a90011 0x1ff440286df050a))))) (q (q (q (q (w 0x4a410982a10092 0xc08881630282 0x163c00084b512e2 0x12610981628013) (w 0x16c42d984c919b1 0x157403b848f0ab2 0x11142bc89f51692 0x13641e8809108e)) (q (w 0x4a410982a11092 0x1d04161811102c6 0x25c415187710ebe 0x210425889cd096a) (w 0x2600080030012 0x8c02482db007d 0x112028c4b51212 0x165c1f584f309ba))) (q (q (w 0x13e42d584b50e6a 0x1dc445388a11676 0x14445280490546 0xe00180010012) (w 0x9ba004c1d10b8d 0xa022c4b512e2 0x2e407c4003800e 0x60c19481a904f2)) (q (w 0x21d43d187c3088e 0x269c1e480188093 0x21ec406855d0033 0x1240e880150292) (w 0x22425a8909018a 0x13c29180bf0c96 0x65c31a816b00b6 0x12600080030202)))) (q (q (q (w 0xfac086815f0099 0x74c41d8af50426 0x20e43ca83b3088e 0x12440488411092) (w 0x192c0b5804f00b6 0xc080840d0112 0x65c31a82c30382 0xa8c3b8875f0e82)) (q (w 0x12c44e684b512e2 0x131401940498002 0x269c18b855d0792 0x200c4f28b730af2) (w 0x1ff43f7880503a2 0x242402487eb0ff2 0x12d43a0875f0ee2 0xce16180010546))) (q (q (w 0x12657a83eb1565 0x1e8c1d984471106 0x269a026c8a710ea 0x52443d88e315d6) (w 0x5440684df0dba 0x1034063804d03a2 0xa8c3af87010112 0x148c05f84b51212)) (q (w 0x5ac02d804f0c96 0xc08081970c6a 0x12441d40158002 0x20e43ca83b3088e) (w 0x5ac02780151092 0x22431a87010c96 0xc080840d032e 0xb1c0a340158002)))))) (q (q (q (q (q (w 0x200c5048b728093 0x240e3834708f6 0x1ff4109812d0232 0x1fbc02482a30ebe) (w 0x10340008033002a 0xf843d140098006 0x2fc325808910ea 0x40cb86350a46)) (q (w 0x15f410f40158202 0x16440898bd50aa6 0x8c01f853f1af2 0x273405084b51212) (w 0x74408085230962 0x40018009002a 0x16fc2b184e0802b 0xf2c0cb895b0cda))) (q (q (w 0x8640dc81d10a9e 0x26a45ea87f9007a 0x1fac25889cd100a 0x24243ff8d790afa) (w 0x543fe8009096a 0x19a422440238002 0xfac011804f04c6 0x12d439a803d154a)) (q (w 0x153c1d688051352 0x1ff40e880090ffe 0x8a019c001002a 0x1cd401987f50156) (w 0x153c40289a9096a 0x1ff40e880090ffe 0x15a200ac001002a 0x98c2e283eb027a)))) (q (q (q (w 0x1bc2d58aa504d6 0x12c452b82a30e82 0x210432284b30e62 0x20e4424804f1086) (w 0x543f7808902d6 0x2408084af0cc6 0x148a001c0010006 0xbcc0254009894a)) (q (w 0x21f200ac37b0626 0x65c4ad80151592 0x3545b684c30c62 0x12bc1b6868f017e) (w 0xc000858f0ac2 0xce15081508047 0x15433d82a102c1 0xf63fa806507f6))) (q (q (w 0xc2c785610046 0x4a46d487848047 0x12a024c87d02a2 0x124150842d0626) (w 0x20342c781690202 0xa8c3b881970c6a 0x130c056404990fa 0x163c2b08049002a)) (q (w 0xc02f887d101a 0x8c000805f10f6 0x163c2b0803c802b 0x10fa00ac0150006) (w 0x18bc4ef83fd07f2 0x9431685e50bc6 0x9cc144828705ee 0x29a41098475008a))))) (q (q (q (q (w 0x65c3788085025e 0x4257868f01aa 0x22cc3e5869b017e 0x31406388ad113a) (w 0x55c05e81268047 0x9c01b8120804b 0x65c3788635031e 0x31c257868f01aa)) (q (w 0x65c31a816b06da 0x4041b680230002 0x8e0cb863502d6 0xd543ec81a502c9) (w 0x188c30a84f9026e 0x36dc0a4887b0f76 0x314080802310fa 0x65c31a836d02d6))) (q (q (w 0x592011c2a30ee2 0x40409b87d9034e 0xd5427c8001137e 0x137c058856e804f) (w 0x16c0138523018e 0x52430a880d10e2 0x36dc31182a30ee2 0x8c02f887d10f6)) (q (w 0x8e00080150006 0x412013c13f141d 0xfec507867b07d6 0x1fd40cb86f1004e) (w 0x1ffc4f281df09f2 0x560118805002a 0x4940d3811b02c9 0x11bc032867b09f2)))) (q (q (q (w 0x65c4ad87f507f6 0x40118015137e 0x174c0198010802b 0x8fc23a853d0986) (w 0x2fc0808ab10406 0x65c31a836d02d6 0x4600984b1139a 0x13c00481670131)) (q (w 0x2600180150022 0x14e43fb803b1205 0xef411f84c307be 0x240018805002a) (w 0x2600180150026 0xfac27c81050fa5 0x1bcc507846f0a1e 0x2b423e40118e2e))) (q (q (w 0x20e403a80110cc6 0x75c55f40118002 0x4441d8cb90027 0x32f441c884900ea) (w 0x243f780030002 0xc0048075047e 0x156a001c00701ba 0x464e58009990a)) (q (w 0x47c0cb895b005d 0x56001895d028a 0x5408e81230021 0xc038800302b2) (w 0x5609a8003800e 0x12ba011c11b0d19 0x13e401140278056 0x47406c83808047)))))))) (q (q (q (q (q (q (w 0x102419f8af0805f 0x1f0c01a81948067 0x27ac06287b10f96 0x1ff42bf8874806b) (w 0xac43a40378002 0x400184af0d5a 0xf602f80428077 0x31401d40458f86)) (q (w 0x12402287ba8093 0x11600a80010b1e 0x1fd43fe8ad91005 0x11600a80450f5e) (w 0xc02280a900c1 0x3d43de404581ba 0x3dc26181d7157e 0x402f87b10006))) (q (q (w 0x4c41d404b88b6 0x116c07b80a90986 0x4e40480030002 0x24b43e585ab0095) (w 0x114000803f0ac2 0x193431a80ee8097 0x39c1b685230bfe 0x3141518197099e)) (q (w 0x1eec43d82ef10fa 0x12e0258871101a 0x212442185ab0025 0x3740258cbd1072) (w 0x4e2b08001008a 0xa8c3858ca51591 0xb2009c0130fea 0x1efc3e489eb0182)))) (q (q (q (w 0x25c406280d50146 0xa8c25a803b0e16 0x17c06e85490006 0x10441d402d8002) (w 0xc01687b50152 0xb606e8013008a 0xb43dd80491071 0x191a016c0dd0026)) (q (w 0x4c2a4802d0146 0x2da009c003008a 0x4c2b08039018a 0x2a740a587bc805b) (w 0xa8c385802d0f96 0xc00985610072 0xc8401187cc805b 0x1ebc40286470c42))) (q (q (w 0x4c2b08039005a 0x11e403440238006 0xc2b080390046 0xca011c01301ba) (w 0xf7c441402d8006 0xaa019c8a70072 0xb42578033006a 0x8c00980030002)) (q (w 0x28a01ac58f01ba 0x8c01a85490006 0xf7c08b8018806b 0x1ec43e587c9032a) (w 0x74401580c513d6 0x12bc52b80350066 0x10dc00180010962 0x4e06e80230026))))) (q (q (q (q (w 0x6600180270001 0xc643528a5701e5 0x1ebc3fe88030962 0x4e01180010026) (w 0x212426783df00d1 0xc00987b5108e 0x564008401381ba 0x4403880128023)) (q (w 0x4c0018145005e 0x1e74145857a8023 0x1c00840139116 0x8e00184ba8023) (w 0x9e437803d1105 0x2d82015c1e510dd 0xbe0088003067e 0x8413c8429161d))) (q (q (w 0xc19f8023003e 0x162a00fc0110352 0x2c10880fd07ca 0x323a005c011001a) (w 0x71c14e800b0286 0x440d4802107ce 0xc01780ce8017 0x1ca4508400d803e)) (q (w 0x130408083ad0d62 0x9e429e80d314d2 0xdc01180a303a2 0xc00380a9067e) (w 0x400689bf0022 0x452006c0dd005e 0x3c437401f8086 0x2007cc8500ae)))) (q (q (q (w 0x14007805f003e 0x97200fc00d0002 0x2c14d81190b6e 0x7ec023815b016a) (w 0x494069813901c2 0x163c001801d003e 0x18402e80110352 0x1c06e800d002a)) (q (w 0xa433380268017 0x18402e89cb0b1e 0x3400080150016 0x3a005c00701ba) (w 0x3a00ac69b031e 0x2c000801500be 0x340328005001a 0x6a40128000800b))) (q (q (w 0xaa007c1250022 0x7400781010112 0x2c03280030002 0x160038005001a) (w 0x272c34d86670025 0x26fc005803f001a 0x1600380050002 0x440cf811d12a5)) (q (w 0x564002400b800a 0x5140058008801b 0x1c002800d1396 0x15240698ab0800b) (w 0xc19f802d0146 0xf82001c0050022 0x26002801101a6 0x1411f830301fd)))))) (q (q (w 0x2c07d80048017 0x2005c0030012 0x5a006c0dd0052 0x6405f84bf0036) (w 0x199c33789010062 0x36c23984c309fe 0x65c4ad800300a6 0x12d44dc84b114ae)) (w 0x2c006800101ba 0x1406180070012 0x22 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h55 h56 h59 h61 h67 h69 h95 h96 h107 h123 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3978,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z998 82),Z1877,Z3091⟩,⟨⟨Z385,Z4126,Z385,Z385⟩,(R (R Z1180 u95 95) u119 119),(R Z2088 u43 43),Z3525⟩,⟨Z618,Z1369,(R u48 Z2333 48),Z3739⟩,⟨Z777,(R Z1574 u32 32),Z2656,Z3882⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4020,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1043,(R u98 Z1932 98),Z3318⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R u98 Z2148 98),Z3572⟩,⟨Z643,(R u96 Z1421 96),(R u63 (R u48 Z2390 48) 63),Z3786⟩,⟨(R u96 Z811 96),(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4044,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u18 Z1089 18),(R Z1983 u55 55),Z3380⟩,⟨Z513,(R (R Z1286 u73 73) u81 81),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3598⟩,⟨Z702,(R Z1472 u61 61),Z2511,Z3826⟩,⟨(R u82 Z910 82),(R u67 Z1791 67),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3933⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4083,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1131,(R u56 (R u48 Z2025 48) 56),Z3465⟩,⟨Z574,(R u82 Z1328 82),(R Z2297 u61 61),Z3661⟩,⟨Z726,(R Z1521 u32 32),Z2594,Z3859⟩,⟨Z952,(R u98 Z1836 98),Z2966,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3983,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1009 82),Z1892,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z398,(R Z4131 u124 124),Z398,Z398⟩,(R u56 Z1189 56),(R u107 Z2102 107),Z3539⟩,⟨Z622,(R (R Z1390 u95 95) u123 123),(R u48 Z2342 48),Z3756⟩,⟨Z782,(R u128 (R u96 Z1648 96) 128),Z2671,Z3886⟩⟩,⟨⟨⟨Z184,Z4027,Z184,Z184⟩,Z1051,(R u98 Z1942 98),Z3324⟩,⟨⟨(R u1 Z426 1),Z4159,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1247,(R u98 Z2157 98),Z3578⟩,⟨Z660,(R u96 Z1432 96),(R u63 Z2402 63),Z3792⟩,⟨(R u96 Z820 96),(R u98 Z1742 98),Z2753,(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z293,(R Z4049 u126 126),Z293,Z293⟩,(R u82 Z1103 82),(R Z2006 u111 111),Z3412⟩,⟨(R (R Z536 u3 3) u43 43),(R u18 Z1296 18),Z2239,Z3609⟩,⟨Z706,Z1481,(R (R Z2537 u81 81) u97 97),Z3830⟩,⟨Z917,(R u34 Z1801 34),Z2912,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z334,Z4097,Z334,Z334⟩,Z1137,Z2041,Z3491⟩,⟨Z591,(R u82 Z1334 82),Z2307,Z3680⟩,⟨Z747,(R u96 Z1529 96),(R (R Z2620 u55 55) u59 59),Z3863⟩,⟨(R u67 Z963 67),(R u98 Z1841 98),Z2972,(R Z3960 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4002,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1021,Z1905,Z3197⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,(R Z1203 u32 32),(R u34 Z2122 34),Z3545⟩,⟨Z630,Z1397,Z2354,Z3761⟩,⟨(R u48 Z790 48),(R u96 (R Z1653 u95 95) 96),Z2710,Z3898⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4032 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1070 u69 69) u81 81),(R u98 Z1949 98),Z3333⟩,⟨⟨Z472,(R Z4166 u126 126),Z472,Z472⟩,Z1259,(R u107 Z2198 107),Z3586⟩,⟨(R (R Z670 u69 69) u73 73),Z1448,(R u48 Z2453 48),Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1768 u3 3) u43 43),(R u56 Z2767 56),Z3920⟩⟩,⟨⟨⟨Z302,Z4057,Z302,Z302⟩,(R u82 Z1113 82),Z2011,Z3439⟩,⟨(R u67 Z546 67),(R u18 Z1306 18),Z2243,Z3633⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z935,(R u34 Z1812 34),(R (R Z2935 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4106,(R u67 Z344 67),(R u67 Z344 67)⟩,(R Z1154 u55 55),(R (R Z2062 u112 112) u120 120),Z3498⟩,⟨Z607,Z1343,(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨Z751,(R u96 Z1540 96),(R Z2644 u123 123),Z3873⟩,⟨(R u18 Z972 18),Z1860,Z2989,Z3965⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4013 u124 124),Z158,Z158⟩,Z1027,(R u34 Z1917 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4149 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1216 96),(R u34 Z2134 34),Z3553⟩,⟨Z634,Z1404,(R (R Z2378 u112 112) u126 126),Z3765⟩,⟨Z805,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1077 18),Z1962,Z3341⟩,⟨Z501,Z1268,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3593⟩,⟨Z694,Z1464,(R (R u48 Z2460 48) u64 64),Z3809⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1780 107),(R (R Z2805 u120 120) u126 126),Z3926⟩⟩,⟨⟨⟨Z310,Z4062,Z310,Z310⟩,(R u82 Z1120 82),(R u56 Z2017 56),Z3460⟩,⟨(R u107 (R u67 Z556 67) 107),(R u82 Z1319 82),Z2276,Z3641⟩,⟨Z722,Z1509,(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨Z948,Z1824,(R (R Z2960 u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨Z353,Z4111,Z353,Z353⟩,Z1161,Z2071,Z3510⟩,⟨Z614,(R Z1363 u59 59),Z2329,Z3706⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z1569 63),(R u56 Z2652 56),Z3877⟩,⟨(R u18 Z983 18),Z1868,(R (R Z3013 u124 124) u126 126),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z3979 u124 124),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1000 82),Z1880,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z389,Z4127,Z389,Z389⟩,(R (R Z1181 u95 95) u119 119),(R u107 Z2091 107),Z3531⟩,⟨Z619,Z1370,Z2337,Z3741⟩,⟨Z778,(R u96 Z1644 96),(R u56 Z2664 56),Z3883⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4022,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1044,(R u98 Z1936 98),Z3319⟩,⟨⟨(R u1 Z421 1),Z4155,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,(R u98 Z2151 98),Z3574⟩,⟨Z647,(R u96 Z1425 96),(R u63 (R u48 Z2392 48) 63),Z3787⟩,⟨Z814,(R u98 Z1737 98),(R (R Z2750 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4045,(R Z273 u2 2),(R Z273 u2 2)⟩,(R u18 Z1094 18),(R Z1984 u55 55),Z3385⟩,⟨Z515,Z1288,Z2223,Z3601⟩,⟨Z703,(R Z1473 u61 61),Z2512,Z3827⟩,⟨(R u82 Z912 82),(R u107 (R u67 Z1792 67) 107),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3934⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4088,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1132,(R u56 (R u48 Z2028 48) 56),Z3467⟩,⟨Z587,(R u82 Z1329 82),(R Z2299 u61 61),Z3665⟩,⟨Z727,(R Z1526 u32 32),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R u67 Z960 67),(R u98 Z1837 98),Z2968,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3985,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1010 82),(R (R Z1900 u69 69) u97 97),Z3194⟩,⟨⟨Z399,(R Z4132 u126 126),Z399,Z399⟩,(R u56 Z1192 56),(R (R Z2115 u73 73) u97 97),Z3540⟩,⟨Z625,(R (R Z1392 u95 95) u123 123),(R u48 Z2343 48),Z3758⟩,⟨(R u48 Z784 48),(R u128 (R u96 Z1650 96) 128),(R (R Z2694 u120 120) u124 124),Z3895⟩⟩,⟨⟨⟨Z185,Z4028,Z185,Z185⟩,Z1053,(R u98 Z1943 98),Z3325⟩,⟨⟨Z459,(R Z4160 u124 124),Z459,Z459⟩,Z1248,(R u98 Z2158 98),Z3579⟩,⟨(R (R Z665 u69 69) u73 73),(R u96 Z1437 96),(R u48 Z2446 48),Z3794⟩,⟨(R Z825 u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2755 56),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4051,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),Z3424⟩,⟨(R u67 Z543 67),(R u18 Z1297 18),(R u48 Z2240 48),Z3613⟩,⟨Z714,Z1490,(R (R Z2538 u81 81) u97 97),Z3831⟩,⟨Z922,(R u34 Z1802 34),Z2922,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z335,(R Z4099 u124 124),Z335,Z335⟩,Z1141,Z2044,Z3493⟩,⟨Z601,Z1337,Z2309,Z3682⟩,⟨Z748,Z1532,Z2636,Z3864⟩,⟨(R Z965 u81 81),Z1852,Z2977,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4005,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1023,(R u34 Z1906 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z403,Z4144,Z403,Z403⟩,(R u96 Z1210 96),(R u34 Z2125 34),Z3546⟩,⟨Z631,Z1398,Z2362,Z3762⟩,⟨(R u48 Z792 48),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4033 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1072 u69 69) u81 81),(R u98 Z1950 98),Z3335⟩,⟨⟨(R Z484 u2 2),(R (R Z4167 u124 124) u126 126),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1260,(R u107 Z2200 107),Z3587⟩,⟨Z671,Z1449,(R (R u48 Z2456 48) u64 64),Z3805⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1770 u3 3) u43 43),(R u56 Z2768 56),Z3922⟩⟩,⟨⟨⟨Z304,Z4058,Z304,Z304⟩,(R u82 Z1114 82),(R u48 Z2013 48),Z3445⟩,⟨(R u107 (R u67 Z547 67) 107),(R u18 Z1308 18),(R u107 Z2253 107),Z3635⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R Z938 u3 3),(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4107,(R u67 Z345 67),(R u67 Z345 67)⟩,(R Z1155 u55 55),(R (R Z2063 u112 112) u120 120),Z3500⟩,⟨Z611,Z1344,(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨Z752,(R Z1551 u126 126),(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨(R u18 Z973 18),Z1862,Z2990,Z3967⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4015 u126 126),Z159,Z159⟩,Z1037,(R u34 Z1918 34),(R u63 Z3246 63)⟩,⟨⟨(R u1 Z411 1),(R Z4150 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1222 96),(R u34 Z2135 34),Z3559⟩,⟨Z637,Z1410,(R (R Z2379 u112 112) u126 126),Z3773⟩,⟨(R u96 Z806 96),(R u34 Z1719 34),Z2732,Z3906⟩⟩,⟨⟨⟨Z218,Z4040,Z218,Z218⟩,(R u18 Z1081 18),Z1971,Z3351⟩,⟨(R (R Z509 u66 66) u73 73),Z1274,(R (R u107 Z2218 107) u111 111),Z3594⟩,⟨Z695,(R Z1469 u61 61),(R (R u48 Z2461 48) u64 64),Z3813⟩,⟨(R u82 Z906 82),(R u107 (R u67 Z1781 67) 107),(R u56 Z2871 56),Z3928⟩⟩,⟨⟨⟨Z314,(R Z4063 u124 124),Z314,Z314⟩,(R u82 Z1121 82),(R u56 (R u48 Z2019 48) 56),Z3462⟩,⟨(R u107 Z557 107),(R u82 Z1322 82),Z2283,Z3644⟩,⟨Z723,Z1510,(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨(R u67 Z949 67),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨Z365,(R Z4112 u124 124),Z365,Z365⟩,(R Z1176 u95 95),Z2074,Z3517⟩,⟨Z615,(R Z1364 u59 59),(R u48 Z2330 48),Z3733⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 Z1571 63),(R u56 Z2653 56),Z3878⟩,⟨(R u18 Z985 18),Z1872,(R (R Z3017 u124 124) u126 126),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z3980 u126 126),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1007 82),Z1881,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z391,Z4128,Z391,Z391⟩,Z1182,(R u107 Z2093 107),Z3536⟩,⟨Z620,Z1381,Z2339,Z3745⟩,⟨Z779,(R u128 (R u96 Z1645 96) 128),(R u56 Z2665 56),Z3884⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4024,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1046,(R u98 Z1937 98),Z3321⟩,⟨⟨(R u1 Z423 1),(R Z4156 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1239,(R u98 Z2152 98),Z3575⟩,⟨Z648,(R u96 Z1426 96),(R u63 Z2396 63),Z3789⟩,⟨(R u96 Z815 96),(R u98 Z1739 98),(R Z2751 u125 125),Z3913⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,(R u18 Z1095 18),Z1985,Z3397⟩,⟨Z518,(R u18 Z1290 18),(R u48 Z2235 48),Z3602⟩,⟨Z704,Z1478,Z2513,Z3828⟩,⟨(R u82 Z914 82),Z1799,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3935⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4091,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1134,(R u48 Z2029 48),Z3488⟩,⟨Z588,(R u82 Z1331 82),(R Z2300 u61 61),Z3670⟩,⟨Z729,(R u96 Z1527 96),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨Z961,(R u98 Z1839 98),Z2969,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3993,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1011 82),(R (R Z1901 u69 69) u97 97),Z3195⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,(R u56 Z1198 56),Z2117,Z3542⟩,⟨Z627,(R (R Z1393 u95 95) u123 123),(R u48 Z2344 48),Z3759⟩,⟨(R u48 Z786 48),(R u128 (R u96 Z1651 96) 128),(R (R Z2699 u120 120) u124 124),Z3896⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4029,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1058,(R u98 Z1944 98),Z3327⟩,⟨⟨Z460,(R Z4161 u126 126),Z460,Z460⟩,Z1251,(R u98 Z2160 98),Z3582⟩,⟨(R (R Z666 u69 69) u73 73),(R Z1444 u124 124),(R u48 Z2448 48),Z3800⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R u56 Z2757 56),Z3918⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4053,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),Z3432⟩,⟨Z544,(R u18 Z1299 18),(R u48 Z2241 48),Z3620⟩,⟨Z715,(R (R Z1495 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3832⟩,⟨Z924,(R u34 Z1810 34),(R (R Z2933 u59 59) u61 61),Z3940⟩⟩,⟨⟨⟨Z336,(R Z4101 u126 126),Z336,Z336⟩,(R Z1151 u55 55),(R (R Z2058 u112 112) u120 120),Z3495⟩,⟨Z605,Z1341,Z2320,Z3683⟩,⟨Z749,Z1534,(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨Z970,Z1854,Z2978,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4007,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1025,(R u34 Z1910 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,(R u96 Z1213 96),(R u34 Z2128 34),Z3547⟩,⟨Z632,Z1402,Z2364,Z3763⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1074 u69 69) u81 81),Z1955,Z3337⟩,⟨Z497,Z1262,(R u107 Z2205 107),Z3589⟩,⟨Z680,Z1453,(R (R u48 Z2458 48) u64 64),Z3806⟩,⟨(R u18 Z891 18),(R u107 Z1777 107),Z2778,Z3923⟩⟩,⟨⟨⟨Z308,Z4059,Z308,Z308⟩,(R u82 Z1115 82),(R u56 Z2014 56),Z3456⟩,⟨(R u107 Z548 107),Z1311,(R u107 Z2258 107),Z3637⟩,⟨Z720,Z1500,(R u34 (R u18 Z2560 18) 34),Z3839⟩,⟨(R Z940 u3 3),(R u34 Z1814 34),Z2958,Z3945⟩⟩,⟨⟨⟨Z346,Z4108,Z346,Z346⟩,Z1156,Z2064,Z3505⟩,⟨Z612,Z1349,(R Z2327 u125 125),Z3697⟩,⟨Z755,(R u63 Z1566 63),(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨(R u18 Z974 18),Z1866,Z2991,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4017,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1038,(R u34 Z1922 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4151 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1225 96),(R u34 Z2137 34),Z3560⟩,⟨Z638,Z1414,(R (R Z2381 u112 112) u126 126),Z3774⟩,⟨Z808,(R u34 (R Z1729 u2 2) 34),Z2745,Z3908⟩⟩,⟨⟨⟨Z249,Z4042,Z249,Z249⟩,(R u18 Z1083 18),(R Z1979 u55 55),Z3352⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1282 u73 73) u81 81),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3595⟩,⟨Z697,(R Z1470 u61 61),Z2488,Z3817⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),(R u56 Z2872 56),Z3930⟩⟩,⟨⟨⟨Z315,(R Z4064 u126 126),Z315,Z315⟩,Z1126,(R u48 Z2020 48),Z3463⟩,⟨(R u107 (R u67 Z558 67) 107),(R u82 Z1323 82),Z2285,Z3651⟩,⟨Z724,Z1519,(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨Z950,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨Z377,(R Z4113 u126 126),Z377,Z377⟩,(R (R Z1177 u95 95) u119 119),Z2083,Z3521⟩,⟨Z616,(R Z1366 u59 59),(R u48 Z2331 48),Z3735⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 Z1572 63),(R u56 Z2654 56),Z3880⟩,⟨Z995,Z1874,Z3085,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3981,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1008 82),Z1886,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z395,Z4130,Z395,Z395⟩,(R u56 Z1186 56),Z2096,Z3538⟩,⟨Z621,(R (R Z1389 u95 95) u123 123),(R u48 Z2341 48),Z3749⟩,⟨(R u48 Z781 48),(R u128 (R u96 Z1647 96) 128),(R u56 Z2666 56),Z3885⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4026,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1048,(R u98 Z1938 98),Z3323⟩,⟨⟨(R u1 Z424 1),(R Z4157 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1242,(R u98 Z2154 98),Z3577⟩,⟨Z654,Z1428,(R u63 Z2398 63),Z3791⟩,⟨(R u96 Z817 96),(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨Z288,(R Z4048 u124 124),Z288,Z288⟩,Z1100,(R (R Z2005 u111 111) u119 119),Z3399⟩,⟨Z524,(R u18 Z1293 18),(R u48 Z2236 48),Z3603⟩,⟨Z705,Z1479,Z2525,Z3829⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1800 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3937⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4093,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1135,(R u56 (R u48 Z2031 48) 56),Z3489⟩,⟨Z590,(R u82 Z1332 82),(R Z2302 u61 61),Z3675⟩,⟨Z735,(R u96 Z1528 96),(R (R Z2619 u55 55) u59 59),Z3862⟩,⟨(R u67 Z962 67),(R u98 Z1840 98),Z2971,(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3997,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1012 82),(R (R Z1903 u69 69) u97 97),Z3196⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,(R u56 Z1201 56),(R u34 Z2119 34),Z3543⟩,⟨Z628,Z1394,(R u48 Z2345 48),Z3760⟩,⟨Z788,(R u128 (R u96 Z1652 96) 128),Z2700,Z3897⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1064,(R u98 Z1948 98),Z3328⟩,⟨⟨Z471,(R Z4165 u124 124),Z471,Z471⟩,Z1256,(R u98 Z2161 98),Z3585⟩,⟨(R (R Z669 u69 69) u73 73),Z1447,(R u48 Z2450 48),Z3801⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,Z2762,Z3919⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z3437⟩,⟨(R u107 Z545 107),(R u18 Z1303 18),(R u48 Z2242 48),Z3632⟩,⟨Z716,(R (R Z1496 u95 95) u125 125),Z2541,Z3833⟩,⟨Z926,(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4104,(R u67 Z343 67),(R u67 Z343 67)⟩,(R Z1153 u55 55),(R (R Z2061 u112 112) u120 120),Z3496⟩,⟨Z606,Z1342,(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z750,(R u96 Z1538 96),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨(R u18 Z971 18),Z1855,Z2984,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4011,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1026,(R u34 Z1916 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,Z1214,(R u34 Z2131 34),Z3551⟩,⟨Z633,Z1403,(R (R Z2376 u112 112) u126 126),Z3764⟩,⟨Z804,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1076,Z1958,Z3339⟩,⟨Z498,Z1265,(R u107 Z2211 107),Z3591⟩,⟨Z681,Z1455,(R (R u48 Z2459 48) u64 64),Z3808⟩,⟨(R u18 Z894 18),Z1778,Z2789,Z3924⟩⟩,⟨⟨⟨Z309,Z4060,Z309,Z309⟩,(R u82 Z1119 82),(R u48 Z2016 48),Z3458⟩,⟨(R u67 Z555 67),(R u82 Z1316 82),(R (R Z2275 u112 112) u124 124),Z3639⟩,⟨Z721,Z1507,(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨(R Z941 u3 3),(R u34 Z1815 34),(R (R Z2959 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4109,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1158,Z2070,Z3506⟩,⟨Z613,Z1355,(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨Z761,(R u63 Z1568 63),Z2647,Z3876⟩,⟨(R u18 Z981 18),Z1867,(R (R Z3012 u124 124) u126 126),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4018,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1039,Z1929,Z3317⟩,⟨⟨(R u1 Z417 1),(R Z4152 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1231 u120 120),(R u98 Z2145 98),Z3566⟩,⟨Z639,(R Z1415 u32 32),(R u63 (R u48 Z2385 48) 63),Z3784⟩,⟨(R u96 Z809 96),(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3910⟩⟩,⟨⟨⟨Z262,Z4043,Z262,Z262⟩,(R u18 Z1087 18),(R Z1982 u55 55),Z3368⟩,⟨Z512,(R (R Z1285 u73 73) u81 81),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3596⟩,⟨Z701,(R Z1471 u61 61),Z2499,Z3823⟩,⟨(R u82 Z909 82),(R u107 (R u67 Z1790 67) 107),(R u56 Z2878 56),Z3932⟩⟩,⟨⟨⟨Z320,Z4079,Z320,Z320⟩,Z1129,(R u56 Z2021 56),Z3464⟩,⟨Z565,(R u82 Z1325 82),Z2294,Z3654⟩,⟨Z725,Z1520,(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨(R u67 Z951 67),(R u98 Z1828 98),Z2965,Z3954⟩⟩,⟨⟨⟨Z378,Z4125,Z378,Z378⟩,(R (R Z1179 u95 95) u119 119),(R Z2086 u43 43),Z3524⟩,⟨Z617,(R Z1367 u59 59),(R u48 Z2332 48),Z3738⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1573 63),Z2655,Z3881⟩,⟨(R u82 Z997 82),Z1875,Z3086,Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

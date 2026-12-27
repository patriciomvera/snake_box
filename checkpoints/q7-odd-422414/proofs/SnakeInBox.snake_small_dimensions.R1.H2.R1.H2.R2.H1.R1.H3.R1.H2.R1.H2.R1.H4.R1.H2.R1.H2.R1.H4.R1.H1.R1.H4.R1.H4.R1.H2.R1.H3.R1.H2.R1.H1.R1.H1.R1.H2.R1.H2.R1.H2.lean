import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2209581 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136349106503696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 53331750412365) (lf 68727329415253)) (node (node (lf 9887797121271134789642) (lf 14630469678) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 16174686381) (lf 14094483606) (lf 3260675)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 33539064487963) (lf 133606435250403) (lf 3506491)) (node (lf 10537312397) (lf 7047094345) (lf 62129722712109) (lf 3391851))) (node (node (node (lf 79187223900077411688054791) (lf 133051108442136) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637749897) (lf 114912858284177) (lf 1135043461982863572)) (node (node (lf 3154239495) (lf 15704342582) (lf 3154239495) (lf 3154239495)) (lf 92487031301390908245950482) (lf 14698569931) (lf 3326223)) (node (node (lf 3691175955) (lf 133057014022256) (lf 3691175955) (lf 3691175955)) (lf 11658900734476825231388) (lf 127558852821190) (lf 3162443)) (node (lf 6509830173) (lf 50033081278475) (lf 132507057627309) (lf 3539313))) (node (node (node (lf 110510650499207) (lf 133051376877596) (lf 110510650499207) (lf 110510650499207)) (lf 3020251149) (lf 1728595) (lf 136905574121656)) (node (node (lf 79724190736521) (lf 13825065027) (lf 79724190736521) (lf 79724190736521)) (lf 12416622771) (lf 16980385997) (lf 3490079)) (node (lf 101715094446217) (lf 103366442483872) (lf 108807751488355205353373736) (lf 3178841)) (node (lf 1335331) (lf 1053962173263995018) (lf 13577380161132188991536) (lf 3187075))) (node (node (node (lf 5033385995) (lf 1335397) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 5973385299) (lf 16980484285)) (node (node (lf 1543675923) (lf 136353267253326) (lf 1543675923) (lf 1543675923)) (lf 1396146674501828630) (lf 778319) (lf 3522863)) (node (lf 3959644171) (lf 12027736542807803314182) (lf 59930565173323) (lf 3162467)) (node (lf 1482921) (lf 1695823) (lf 63228563054643) (lf 83572547584016)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 62128917192783) (lf 112434528969722038816768052)) (node (node (lf 112710479093899) (lf 15704342574) (lf 112710479093899) (lf 112710479093899)) (lf 132503030800529) (lf 66526963769417) (lf 3416479)) (node (node (lf 29139004497941) (lf 16241279077) (lf 29139004497941) (lf 29139004497941)) (lf 1414163272303001626) (lf 827491) (lf 3326269)) (node (lf 2214813719) (lf 14027399367) (lf 68727060930637) (lf 3539307))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 132506252353741) (lf 2039929)) (node (node (lf 113809185431691) (lf 16912449590) (lf 113809185431691) (lf 113809185431691)) (lf 133052988022946) (lf 120410617757850) (lf 3522833)) (node (node (lf 10268893319) (lf 138554706460786) (lf 10268893319) (lf 10268893319)) (lf 16980091053) (lf 127558852591782) (lf 3359055)) (node (lf 18143888220177) (lf 99740291233316286277107722) (lf 1135039063399170220) (lf 3473779))) (node (node (node (lf 110511187435657) (lf 1335342) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 12470404363979179180050) (lf 70926889558125)) (node (node (lf 97317584773263) (lf 15704342595) (lf 97317584773263) (lf 97317584773263)) (lf 12685090997) (lf 16980222109) (lf 3260709)) (node (lf 828750302635278484) (lf 811075) (lf 136904835915977) (lf 3391835)) (node (lf 811043) (lf 7315529805) (lf 132507057856721) (lf 3416479))) (node (node (node (lf 10403029131) (lf 16107044899) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 7852433429) (lf 8658067577)) (node (node (lf 3422740499) (lf 126458467762266) (lf 3422740499) (lf 3422740499)) (lf 31339772813337) (lf 12986944728738332016672) (lf 3424565)) (node (lf 120407060603019) (lf 15503794375) (lf 1630362445917274154) (lf 3359079)) (node (lf 30239724216359) (lf 12322848423588720623630) (lf 1666395090623021106) (lf 9664053264)))) (node (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 62128917192777) (lf 136905641320661)) (node (node (lf 918828891648401546) (lf 16912449582) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 12691900407449987481672) (lf 3547567)) (node (node (lf 99516339658901) (lf 131956831289446) (lf 99516339658901) (lf 99516339658901)) (lf 33539064504349) (lf 1892455) (lf 3195205)) (node (lf 1288047087359016974) (lf 14027399305) (lf 110016824881924623227781164) (lf 3342701))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 123709085524113) (lf 13872528070710125199448)) (node (node (lf 113259362508934) (lf 15033172026) (lf 113259362508934) (lf 113259362508934)) (lf 3825639475) (lf 15101288605) (lf 3424537)) (node (lf 48932092846089) (lf 1548473) (lf 62129454243913) (lf 3490127)) (node (lf 123705863938201) (lf 129207314784459) (lf 62129722695729) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 1335354) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 14295916691) (lf 1711438235534524524)) (node (node (lf 114910844559497) (lf 16912449603) (lf 114910844559497) (lf 114910844559497)) (lf 16443220149) (lf 1135030266031079580) (lf 3309863)) (node (lf 1269787) (lf 1679561) (lf 136905372803241) (lf 3318163)) (node (lf 1859747) (lf 15906480331) (lf 132506990739664) (lf 3359103))) (node (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (lf 26941189365777) (lf 2007253) (lf 8658034785)) (node (node (lf 5570453523) (lf 136354072559706) (lf 5570453523) (lf 5570453523)) (lf 66524279136281) (lf 12987084341976047943712) (lf 3506487)) (node (lf 33537051025421) (lf 127007486173319) (lf 129758144512170) (lf 3506535)) (node (lf 56628540203047) (lf 114912858300559) (lf 134156727894226) (lf 113259361976336)))) (node (node (node (node (lf 4764852231) (lf 10201374744) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 132505178595533) (lf 134706483601589)) (node (node (lf 5301739535) (lf 14630469686) (lf 5301739535) (lf 5301739535)) (lf 32439284424723) (lf 1558297154224275530) (lf 3391755)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 1612345848116297766) (lf 3342661)) (node (lf 1288081172219478030) (lf 50033081294923) (lf 139104127639757) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 10469810204) (lf 22541666230281) (lf 22541666230281)) (lf 94569476931722) (lf 8855378520966094717072) (lf 136905641238713)) (node (node (lf 44533509398537) (lf 16107044922) (lf 44533509398537) (lf 44533509398537)) (lf 4094107701) (lf 14698520733) (lf 3359007)) (node (lf 84122774184073) (lf 1515681) (lf 66528037642313) (lf 3162451)) (node (lf 10805780625) (lf 120410416439435) (lf 70926084153393) (lf 3408249))) (node (node (node (lf 1812062219) (lf 14630469667) (lf 1812062219) (lf 1812062219)) (lf 15906349229) (lf 14698569875) (lf 1711436585663037500)) (node (node (lf 7674638256168252850316) (lf 126457662455886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339772796951) (lf 6510338127) (lf 3408175)) (node (lf 6107144219) (lf 1630279) (lf 1080992019110232232) (lf 3473761)) (node (lf 1384611) (lf 14027432077) (lf 1085497268139327664) (lf 3473791))) (node (node (node (lf 13624500363) (lf 442414) (lf 13624500363) (lf 13624500363)) (lf 62125695688721) (lf 14094483606) (lf 3187075)) (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 12416524441) (lf 63229100089443) (lf 3359035)) (node (lf 86322065875085) (lf 5436416071) (lf 129207784521898) (lf 3228009)) (node (lf 88859811084653856798556166) (lf 114363102478478) (lf 2007157) (lf 126453501706256))))) (node (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 62127843434573) (lf 68727329415221)) (node (node (lf 86321394720907) (lf 15033172014) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 66526963769429) (lf 3293443)) (node (node (lf 14161436819) (lf 15435874405) (lf 14161436819) (lf 14161436819)) (lf 33539064422427) (lf 128658297348258) (lf 3522875)) (node (lf 12684861589) (lf 5436416009) (lf 68726792478797) (lf 3441003))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 132506252353743) (lf 1117027414004367540)) (node (node (lf 5301723143) (lf 16107044918) (lf 5301723143) (lf 5301723143)) (lf 92487031319405306755432466) (lf 14698569883) (lf 3375377)) (node (node (lf 3691175943) (lf 136355548954736) (lf 3691175943) (lf 3691175943)) (lf 12685058205) (lf 127558852821158) (lf 3244363)) (node (lf 2214797329) (lf 58829174300683) (lf 139104127393965) (lf 3359091))) (node (node (node (lf 92919001325703) (lf 136349911810076) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 63228026200147) (lf 16712007864)) (node (node (lf 97316511015053) (lf 14630469699) (lf 97316511015053) (lf 97316511015053)) (lf 12685058227) (lf 15101173917) (lf 3522847)) (node (lf 101715631349897) (lf 581699) (lf 136905372803303) (lf 3211609)) (node (lf 319523) (lf 1679437) (lf 13577312604388730732592) (lf 3219847))) (node (node (node (lf 5033517067) (lf 15436374118) (lf 5033517067) (lf 5033517067)) (lf 26941189316623) (lf 7852433491) (lf 139104597409980)) (node (node (lf 3422724115) (lf 138552290541646) (lf 3422724115) (lf 3422724115)) (lf 1396146674501730326) (lf 1843297) (lf 3178801)) (node (lf 6107127819) (lf 13893181639) (lf 59930564976683) (lf 3228003)) (node (lf 1482925) (lf 44535523139655) (lf 1666395641519816786) (lf 85771570872336)))) (node (node (node (node (lf 1335435) (lf 10200924184) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 53331750412305) (lf 112434676543674628493180980)) (node (node (lf 95118293082253) (lf 16107044910) (lf 95118293082253) (lf 95118293082253)) (lf 16174686353) (lf 53332287234073) (lf 3449251)) (node (node (lf 46731190542357) (lf 16643981413) (lf 46731190542357) (lf 46731190542357)) (lf 1414163272302936090) (lf 860261) (lf 3350935)) (node (lf 2214813711) (lf 15638012103) (lf 68727060930605) (lf 3178861))) (node (node (node (lf 10134610055) (lf 10469359644) (lf 10134610055) (lf 10134610055)) (lf 32438747488267) (lf 123709085556881) (lf 66528306077785)) (node (node (lf 113809185431687) (lf 548922) (lf 113809185431687) (lf 113809185431687)) (lf 1089970077883973778) (lf 15101288661) (lf 3424531)) (node (node (lf 83573018345606) (lf 138555109113976) (lf 83573018345606) (lf 83573018345606)) (lf 16980091037) (lf 127008761233574) (lf 3408207)) (node (lf 53328528777241) (lf 120410416455883) (lf 1974385) (lf 3506547))) (node (node (node (lf 110512261177481) (lf 442403) (lf 110512261177481) (lf 110512261177481)) (lf 11879686315) (lf 12470512450370236071954) (lf 70926889558077)) (node (node (lf 114910844559503) (lf 16107044931) (lf 114910844559503) (lf 114910844559503)) (lf 12416622741) (lf 1135030266031145164) (lf 3309861)) (node (lf 828746454143238280) (lf 696393) (lf 136904835915945) (lf 3473755)) (node (lf 1368227) (lf 5436448781) (lf 132507057856689) (lf 3441021))) (node (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (lf 1360113478899384334) (lf 1745107) (lf 8658067569)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 12987084341976450662432) (lf 3408183)) (node (lf 85772310036618) (lf 13490512007) (lf 1630361895557480490) (lf 3408231)) (node (lf 56628003282983) (lf 12322848423588720590862) (lf 134706483716307) (lf 9664118800)))) (node (node (node (node (lf 2617319431) (lf 113259898847256) (lf 2617319431) (lf 2617319431)) (lf 12416524455) (lf 62128917192721) (lf 136905641320629)) (node (node (lf 918828892453707914) (lf 475190) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225610018867) (lf 12691900403601361141784) (lf 3383707)) (node (node (lf 117108525703317) (lf 133056342933606) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860085) (lf 57731273482311) (lf 3227973)) (node (lf 1288081172622163990) (lf 15638012041) (lf 139104396091627) (lf 3285391))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 132505178546321) (lf 13872528070710125199416)) (node (node (lf 113259295359110) (lf 827450) (lf 113259295359110) (lf 113259295359110)) (lf 4094074931) (lf 16980336853) (lf 3391773)) (node (lf 84628054144109948558278664) (lf 1548465) (lf 62129454243881) (lf 3539279)) (node (lf 10805813393) (lf 120410282221707) (lf 70926084186193) (lf 3342709))) (node (node (node (lf 900812294652502150) (lf 1335363) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 133605361361107) (lf 14020102025498824900668)) (node (node (lf 6493974569610265067656) (lf 119860592590926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154581) (lf 1135026967093543068) (lf 3309867)) (node (lf 1946378259) (lf 1745097) (lf 132506789159081) (lf 3375457)) (node (lf 368681) (lf 13758980237) (lf 132506990739632) (lf 3383707))) (node (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (lf 62125695688749) (lf 1745045) (lf 8657969249)) (node (node (lf 82814444134824463330082835) (lf 138553095848026) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11511308765289616048152) (lf 15101206689) (lf 3522871)) (node (lf 10477894764999764770828) (lf 15503777927) (lf 1062978719843958954) (lf 3539303)) (node (lf 56628003266567) (lf 114912858267791) (lf 134156727894194) (lf 119856431841296)))) (node (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 114912858316945) (lf 139104933028053)) (node (node (lf 43433863553039) (lf 15033172022) (lf 43433863553039) (lf 43433863553039)) (lf 63225878470707) (lf 1558297154224275482) (lf 3457291)) (node (node (lf 1677910035) (lf 133056611369066) (lf 1677910035) (lf 1677910035)) (lf 68723570810909) (lf 1612345848116068390) (lf 3162439)) (node (lf 1318945) (lf 58829174317131) (lf 139104127639725) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 126454307012636) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 8855446076609906966672) (lf 16712106216)) (node (node (lf 82208726765350394861289480) (lf 16241279034) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7852204085) (lf 16980336797) (lf 3408159)) (node (lf 101715094462613) (lf 1450145) (lf 66528037642281) (lf 3227987)) (node (lf 123705863905425) (lf 129206509461643) (lf 62129454063665) (lf 3424633))) (node (node (node (lf 2885804043) (lf 14631067738) (lf 2885804043) (lf 2885804043)) (lf 15906218125) (lf 16309182611) (lf 16980549869)) (node (node (lf 7674638256168252850312) (lf 128656685744206) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 31339772698647) (lf 794719) (lf 3440943)) (node (lf 50031738724379) (lf 56630151028807) (lf 1117020816129196200) (lf 3490145)) (node (lf 1417379) (lf 1941709) (lf 1990771) (lf 3506559))) (node (node (node (lf 7453250302387237781643) (lf 475182) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695639569) (lf 1720470) (lf 3195139)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 16711622825) (lf 106993846205060452603936802) (lf 3391803)) (node (lf 103914386186389) (lf 5973286983) (lf 1941613) (lf 3309929)) (node (lf 127004935774343) (lf 114363102445710) (lf 68727597867123) (lf 128652524994576))))) (node (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 2751782921) (lf 53331750412361) (lf 68727597867093)) (node (node (lf 95117487743115) (lf 827438) (lf 95117487743115) (lf 95117487743115)) (lf 11879653521) (lf 53332287332377) (lf 3326211)) (node (node (lf 1220629) (lf 15704342629) (lf 1220629) (lf 1220629)) (lf 32439015923739) (lf 133056343859362) (lf 3277117)) (node (lf 12684861581) (lf 5973286921) (lf 68726792478765) (lf 3457387))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 32438747504683) (lf 123709085573265) (lf 1135041812513849524)) (node (node (lf 5301985295) (lf 16241279030) (lf 5301985295) (lf 5301985295)) (lf 133602810945683) (lf 14698504347) (lf 3457297)) (node (node (lf 10256632912558071889926) (lf 138554572243056) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16980091061) (lf 1044962122311188646) (lf 3293515)) (node (lf 6509830169) (lf 99739700883462732043010058) (lf 1080994218401956012) (lf 3391859))) (node (node (node (lf 110511187370119) (lf 138548935098396) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 63227623530515) (lf 136905574121656)) (node (node (lf 88520417992841) (lf 15033172035) (lf 88520417992841) (lf 88520417992841)) (lf 12148170901) (lf 16980385949) (lf 3178789)) (node (lf 6789122479188201341064) (lf 614467) (lf 132506789404873) (lf 3277145)) (node (lf 352291) (lf 5436448843) (lf 13577380161132188794928) (lf 3375485))) (node (node (node (lf 80396297311661228071944203) (lf 15704342563) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 25841409253391) (lf 7852466261) (lf 1056863)) (node (node (lf 5570207763) (lf 123159932829786) (lf 5570207763) (lf 5570207763)) (lf 1396146124410372118) (lf 53332287299617) (lf 3244337)) (node (lf 6107389979) (lf 127007486189767) (lf 1630362445917470794) (lf 3309923)) (node (lf 98967590600866) (lf 44535523139599) (lf 1666395641519816754) (lf 9663963152)))) (node (node (node (node (lf 1335443) (lf 10200989720) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 62127843434513) (lf 112434676557187076642734132)) (node (node (lf 112710479126669) (lf 16241279022) (lf 112710479126669) (lf 112710479126669)) (lf 1080961228892078224) (lf 66526963769369) (lf 3482023)) (node (node (lf 86321931657363) (lf 16912449637) (lf 86321931657363) (lf 86321931657363)) (lf 1414162721943142426) (lf 893029) (lf 3547567)) (node (lf 2214780943) (lf 13490512009) (lf 110016382146554406048989228) (lf 3244397))) (node (node (node (lf 11208351879) (lf 10469425180) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 132505178579089) (lf 66528306077753)) (node (node (lf 79174434898054) (lf 13825065018) (lf 79174434898054) (lf 79174434898054)) (lf 133052920774802) (lf 15101288653) (lf 3211543)) (node (lf 1253401) (lf 139100905906333) (lf 1908841) (lf 3440975)) (node (lf 88521223381137) (lf 129206509478091) (lf 70926084186217) (lf 3539315))) (node (node (node (lf 110512261243017) (lf 1335350) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 14698586323) (lf 70926889492541)) (node (node (lf 97316510998665) (lf 16241279043) (lf 97316510998665) (lf 97316510998665)) (lf 16443187381) (lf 1008926177527169180) (lf 3326245)) (node (lf 828750302635278472) (lf 696397) (lf 128108608430249) (lf 3490139)) (node (lf 1400995) (lf 14027432139) (lf 132507057660081) (lf 3473789))) (node (node (node (lf 13624254603) (lf 16241279011) (lf 13624254603) (lf 13624254603)) (lf 1360112928808026126) (lf 16443416787) (lf 8658067553)) (node (node (lf 3422773267) (lf 131956025983066) (lf 3422773267) (lf 3422773267)) (lf 31339772715033) (lf 12987084341976450596896) (lf 3424567)) (node (lf 119857170497674) (lf 15503843527) (lf 130307900334283) (lf 3424615)) (node (lf 56628540153895) (lf 12322848423038629232654) (lf 134706483716275) (lf 9664151568)))) (node (node (node (node (lf 1543626759) (lf 119856968712216) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 101553901350691461298487368) (lf 139104664576213)) (node (node (lf 1171471) (lf 548918) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 1794139) (lf 3424519)) (node (node (lf 954862087250813074) (lf 136354877866086) (lf 954862087250813074) (lf 954862087250813074)) (lf 33539064438813) (lf 57731273252903) (lf 3260741)) (node (lf 1288081172622163982) (lf 1044949476249747592) (lf 132507057873101) (lf 3375473))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 132506252353681) (lf 13872528070710125068344)) (node (node (lf 1187857) (lf 15435874362) (lf 1187857) (lf 1187857)) (lf 3557187605) (lf 14698586269) (lf 3490077)) (node (lf 84628054252200188107210772) (lf 1548449) (lf 66527500755017) (lf 3178833)) (node (lf 123705863938193) (lf 129206375243915) (lf 70926084186161) (lf 3252619))) (node (node (node (lf 1138699) (lf 13825064995) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 133604958691475) (lf 1711438235534524476)) (node (node (lf 7674566190327676371080) (lf 123159127523406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857885867424759956) (lf 1135030265628426396) (lf 3326251)) (node (lf 1946378251) (lf 1745101) (lf 136904835670185) (lf 3408225)) (node (lf 434217) (lf 1712333) (lf 132506990543024) (lf 3408255))) (node (node (node (lf 11476885643) (lf 16912449571) (lf 11476885643) (lf 11476885643)) (lf 26941189333009) (lf 14161600663) (lf 14167680481138641338464)) (node (node (lf 10134659219) (lf 15033213024) (lf 10134659219) (lf 10134659219)) (lf 12416622745) (lf 15101198496) (lf 3178809)) (node (lf 10478020867438799962132) (lf 1035941177416278150) (lf 129758144315562) (lf 3178857)) (node (lf 56628540137479) (lf 114363102478534) (lf 134156727763122) (lf 123154966773776)))) (node (node (node (node (lf 4764917767) (lf 128653061865496) (lf 4764917767) (lf 4764917767)) (lf 12416524425) (lf 123709085573321) (lf 139104933028021)) (node (node (lf 3154239499) (lf 827446) (lf 3154239499) (lf 3154239499)) (lf 63225610002451) (lf 1558297154224209946) (lf 3244301)) (node (node (lf 1677910023) (lf 136355146301546) (lf 1677910023) (lf 1677910023)) (lf 68723570745373) (lf 1612345298024710182) (lf 3211591)) (node (lf 2214830105) (lf 58829040082955) (lf 139104396091597) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 128653330300956) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288703019) (lf 8855446076609906933904) (lf 136905574121656)) (node (node (lf 82209907429036952849072140) (lf 16643981370) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852236853) (lf 16980386005) (lf 3440927)) (node (lf 101715631349911) (lf 12685025441) (lf 108807456308923179341512744) (lf 3277139)) (node (lf 15100813465) (lf 129207314768011) (lf 70926083956785) (lf 3449251))) (node (node (node (lf 5033287691) (lf 15033172003) (lf 5033287691) (lf 5033287691)) (lf 8707709976289488486540) (lf 1089990970819895442) (lf 139104664527037)) (node (node (lf 7674638256168252833928) (lf 131955220676686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 30239992635415) (lf 6376087631) (lf 3457327)) (node (lf 3959644179) (lf 56630151012359) (lf 1117024664621220008) (lf 3514795)) (node (lf 1482915) (lf 1679501) (lf 64329148555347) (lf 3539327))) (node (node (node (lf 15944059559947) (lf 548910) (lf 15944059559947) (lf 15944059559947)) (lf 11216124826914660876304) (lf 14094483606) (lf 3219847)) (node (node (lf 14161207443) (lf 133055940280416) (lf 14161207443) (lf 14161207443)) (lf 16711622809) (lf 106994141352965631956762658) (lf 3440955)) (node (lf 103914386186381) (lf 7047028807) (lf 68727060930667) (lf 3342697)) (node (lf 92370185240710) (lf 113813011087502) (lf 66528306159701) (lf 131951059927056))))) (node (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 44535523123217) (lf 68727597867061)) (node (node (lf 95118293049483) (lf 15435874350) (lf 95118293049483) (lf 95118293049483)) (lf 16174686377) (lf 66526426865689) (lf 3350935)) (node (node (lf 15944596496403) (lf 16107044965) (lf 15944596496403) (lf 15944596496403)) (lf 1414163272303001642) (lf 133056612294818) (lf 3309885)) (node (lf 6936696433977169445004) (lf 7047028745) (lf 59930564993069) (lf 3506539))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 58827026571307) (lf 132505178595473) (lf 1135043461982617780)) (node (node (lf 81605370723237347941498886) (lf 16643981366) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 98968060313746) (lf 120410684874907) (lf 3490065)) (node (node (lf 10268893331) (lf 136355683172466) (lf 10268893331) (lf 10268893331)) (lf 12684992669) (lf 1044962122311188646) (lf 3342667)) (node (lf 6509830161) (lf 99740291179273090748661770) (lf 1135037413930401964) (lf 3424627))) (node (node (node (lf 92919001391241) (lf 376867) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 63228026183699) (lf 2072701)) (node (node (lf 97316511015049) (lf 15435874371) (lf 97316511015049) (lf 97316511015049)) (lf 16443154611) (lf 16980287645) (lf 3227941)) (node (lf 720660063086346376) (lf 680003) (lf 132506789404841) (lf 3359067)) (node (lf 417827) (lf 7315497035) (lf 13577380161131920359472) (lf 3391869))) (node (node (node (lf 9597722763) (lf 15704809578) (lf 9597722763) (lf 9597722763)) (lf 1360113478899417126) (lf 5973385237) (lf 25636634718)) (node (node (lf 1812127763) (lf 14630559834) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 12987084341976450662480) (lf 3309875)) (node (lf 120407060603027) (lf 113812943986823) (lf 1630362445917470762) (lf 3342691)) (node (lf 1368103) (lf 12322848423588720623686) (lf 1666395641519685682) (lf 10939924496)))) (node (node (node (node (lf 89070240874630) (lf 10201022488) (lf 89070240874630) (lf 89070240874630)) (lf 7046766601) (lf 62128917192781) (lf 139104933028083)) (node (node (lf 112711552966797) (lf 16643981358) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 66526426767385) (lf 3514795)) (node (node (lf 117108257235091) (lf 128658296356966) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 958565) (lf 3178821)) (node (lf 1812127759) (lf 15638077641) (lf 110016824868412175078228012) (lf 3309933))) (node (node (node (lf 13355835527) (lf 10469457948) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 132506252353737) (lf 66528305946681)) (node (node (lf 113259362508938) (lf 14630469690) (lf 113259362508938) (lf 113259362508938)) (lf 1482805) (lf 16980386011) (lf 3375385)) (node (lf 31338296188951) (lf 1135011022027194524) (lf 66528037642343) (lf 3457359)) (node (lf 10805813401) (lf 113813212455051) (lf 62129722695761) (lf 3277173))) (node (node (node (lf 756688309946753158) (lf 475171) (lf 756688309946753158) (lf 756688309946753158)) (lf 11611234445) (lf 16309199059) (lf 68727329366077)) (node (node (lf 114910844559501) (lf 16643981379) (lf 114910844559501) (lf 114910844559501)) (lf 12685058197) (lf 1135030266031145116) (lf 3211559)) (node (lf 828750302635262088) (lf 11953940565911115726914) (lf 136905372803273) (lf 3539291)) (node (lf 1466531) (lf 1679563) (lf 132506789224625) (lf 3539325))) (node (node (node (lf 10403045515) (lf 16241680498) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 14295916693) (lf 8658034801)) (node (node (lf 5570256915) (lf 133055537627226) (lf 5570256915) (lf 5570256915)) (lf 66524279136297) (lf 106390194929471083827036192) (lf 3473719)) (node (lf 1286173) (lf 13893165191) (lf 129758144512202) (lf 3457383)) (node (lf 30239724199943) (lf 114912858300615) (lf 134706483585203) (lf 9664225296)))) (node (node (node (node (lf 2617368583) (lf 123155503644696) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 123709085573325) (lf 139104664576181)) (node (node (lf 3154255887) (lf 13825065014) (lf 3154255887) (lf 3154255887)) (lf 63225475784723) (lf 50033349713947) (lf 3178761)) (node (node (lf 954862087519248530) (lf 138553901154406) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723570860077) (lf 1612345848116297798) (lf 3293509)) (node (lf 1288081172622131214) (lf 1663051) (lf 132507057873069) (lf 3408241))) (node (node (node (lf 13745036271623) (lf 123155772080156) (lf 13745036271623) (lf 13745036271623)) (lf 90068884532266470469812234) (lf 8265082710607389065360) (lf 13872528070709319761976)) (node (node (lf 44531361882121) (lf 15704342586) (lf 44531361882121) (lf 44531361882121)) (lf 7852171315) (lf 16980336845) (lf 3522845)) (node (lf 84628054252200188107210760) (lf 1515697) (lf 66527500754985) (lf 3211601)) (node (lf 15100813469) (lf 129207314800843) (lf 70926084153425) (lf 3375481))) (node (node (node (lf 1006739467) (lf 13825761358) (lf 1006739467) (lf 1006739467)) (lf 15906250925) (lf 16309248211) (lf 1711438235534458940)) (node (node (lf 7674638247921714299016) (lf 13825253454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 6510338139) (lf 3359023)) (node (lf 3959660571) (lf 14228750536) (lf 1117024664621465768) (lf 3440993)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 132506722107568) (lf 3441023))) (node (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (lf 62125695688745) (lf 1720518) (lf 3162371)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 16711622837) (lf 1859683) (lf 3309881)) (node (lf 10478020867438799962124) (lf 1646665) (lf 1062978719843958954) (lf 3211625)) (node (lf 88858040197222780681601030) (lf 936862535504150670) (lf 133605831098546) (lf 9664503824)))) (node (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 132505178595529) (lf 136905641074869)) (node (node (lf 5301723147) (lf 15435874358) (lf 5301723147) (lf 5301723147)) (lf 63225878437907) (lf 12765570287405265141786) (lf 3326221)) (node (node (lf 3691192343) (lf 138554169589866) (lf 3691192343) (lf 3691192343)) (lf 11658900734477227950124) (lf 128108608643271) (lf 3342663)) (node (lf 2214830097) (lf 58829979639883) (lf 139104396091565) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 8855446076609772716176) (lf 16712106168)) (node (node (lf 82209907429036952849072136) (lf 16912449594) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 93091568025198314593337364) (lf 15101239453) (lf 3473695)) (node (lf 101715094462601) (lf 12416589985) (lf 108807751456828358694338600) (lf 3342675)) (node (lf 15100813457) (lf 981897982156300426) (lf 13577380161132188991568) (lf 3539321))) (node (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (lf 26941189349415) (lf 1744981) (lf 16980549821)) (node (node (lf 1204243) (lf 133054732320846) (lf 1204243) (lf 1204243)) (lf 1396146674501828646) (lf 778331) (lf 3506479)) (node (lf 6107127827) (lf 12027628456416746422278) (lf 1925227) (lf 3539297)) (node (lf 1417385) (lf 15906480269) (lf 64329148424243) (lf 3309953))) (node (node (node (lf 24740957921293) (lf 13825065006) (lf 24740957921293) (lf 24740957921293)) (lf 11879686289) (lf 1622166) (lf 3227907)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (lf 1116994424494424216) (lf 106994141370980030466244642) (lf 3473723)) (node (lf 103914386137229) (lf 5973352521) (lf 62129722712141) (lf 3359083)) (node (lf 1384489) (lf 1712209) (lf 66528306159669) (lf 133050571571216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220a496c45708ed 0x163a497c7f504f2 0x13641f349318a1a 0xd2428b49338812) (w 0x72428c49358686 0xe241fc49378386 0xd6423b493987fa 0x24f604b82689277)) (q (w 0x1ae23b4c7d30ed1 0x1ef436d46b98fa6 0x23fa4a0c76d127f 0x64a4a1c8f70a5e) (w 0x1c4056494582ca 0x252620d83f8928f 0x22c23ddc7bd0f75 0x1404290494b82ca))) (q (q (w 0x1b5e3e986d6929b 0x22d24a7c52f0c61 0x1d4a4a8c8e902ca 0x25560cb89538d72) (w 0x255e34987d10ccd 0x1d4c4acc7d30fa1 0x13bc4aec66712b7 0x1be63e986f892bf)) (q (w 0x1d4436549618ea6 0x258e1a781d70e2e 0x14744b2c68d0edd 0x25a604b87f892cf) (w 0x199c4acc9590f6d 0x25b610a855c92d7 0x1e524b7c02b07f5 0x10841ab49718fa6)))) (q (q (q (w 0x1a4436149738836 0x1e324bbc19512eb 0xd3c2c787130f6a 0x1a9e3ae86a68b1f) (w 0x15ba4bcc1f104cd 0x1b5c3ca497b8bd6 0x1f6e3ed866692fb 0x1b0c33386910fb9)) (q (w 0x1b743ce86be8d87 0x2606094847e92ff 0x23924c1c1650329 0x9a24c2c4db09be) (w 0xdb43fc4987845a 0x262e1b688e89313 0x11fa4c6c2cd0c4d 0x10641ab498f8712))) (q (q (w 0x264e1c483751323 0x65a4cac97f0329 0xa9a4cbc1a5023e 0x94433149998582) (w 0x164c2e8499b849a 0x267e30785f4933b 0x22fa4d0c5930add 0x108c27a49a38656)) (q (w 0x19f43a18492934b 0x1d0e17c814e8cfb 0x1d6a349c6930f89 0x1e7439749a78eba) (w 0x13d24d5c7d91353 0x1d7439849ad885e 0x1bb24d7c6df0e63 0x254c276468b8d16))))) (q (q (q (q (w 0x59c0b4800e9363 0x1d1e3e987469367 0x1bea4dac68f0e01 0x26e635d89b78f92) (w 0x3a4dac9b50e99 0x1d1c3e2485b90b6 0x26f643b800e9377 0x3a4dfc85f001d)) (q (w 0x10741ab485190a2 0x270e26084bd1383 0xdb41fa49c589ea 0x270625689c0938f) (w 0xd5a4e4c7d70ccd 0x1b724e5c4c1097a 0xb9c17149cd8d1a 0x274620b8356939f))) (q (q (w 0x1bc24e9c28f0611 0x1b0417189d58d1e 0x276634586bc93af 0x276e2e386910f41) (w 0x275636089d505c9 0x1f62426c84d001d 0x199c36e89dd8f3a 0x1b824efc26b0dbb)) (q (w 0x278e13589e18d22 0x1f1a4f2c4b706ad 0xbf40a749e78f92 0x1a3e34786c093d3) (w 0x792360c70f069d 0x1a1c366487790ee 0x183c31f468783ae 0x27ae30785f28d9b)))) (q (q (q (w 0x126a4f6c5010ae1 0x1ca2344c6890e92 0x27c63a989ef8fa6 0x6424f9c7c90e91) (w 0xd8c1fd419193b2 0x238c211892493eb 0x27e621789ca93ef 0x1afa4fdc60f0c75)) (q (w 0x27fe1f589fd9352 0x2806336866911fd 0x280e337867311fd 0x229a502c59d0ba9) (w 0x1bb2503c89b0ce2 0x19ac40f46ed927e 0x19f4388493f904a 0x60c08b467d869e))) (q (q (w 0x2b2167c2cf08e6 0x28261fd83f500e6 0x21fa505c7bd0e59 0x137c4784a0d89c2) (w 0x2846297851a941f 0x3a509c4e111c1 0x215c0074a159092 0x285e26d88f690af)) (q (w 0x136c47e84f911f1 0x217e26d885e9433 0x286e47b86711229 0x2876135897f032d) (w 0x11ea4c9c9930bad 0x8542eb4a1f88a2 0xe3c2ad4a218422 0x20ea511c5d50ba6)))))) (q (q (q (q (q (w 0x65a512c8b502ae 0x19c44914a278d86 0x1e6a501ca0311f6 0x9642ba4a298d1a) (w 0xf5c2d44a2b849a 0xd4c1aa843e945b 0x1dfe3e9877e887f 0x28be18c822d0615)) (q (w 0x28c60ef81e305fd 0x34a3d3c7bd0f4d 0x1e8a519c06b00e2 0x15ec2e94a358fa6) (w 0x28e61b783fa946f 0x28ee44c81f111d1 0x28f63d287c90dd5 0xff2349c6930f45))) (q (q (w 0x279c3dc47a386de 0xb7a3dcc6330ca2 0x29061368a3f8dda 0x19da521c6ed04d9) (w 0x43628a458f82 0x89c1178a4783ae 0x29263e487a4845f 0x292e2f28a3d05c1)) (q (w 0x1752526c5d511f5 0x8b41364a4f84de 0x19e433b800094a3 0x13c624684f08cef) (w 0x1e5a33cc9b70ed5 0xcc1fd479793ce 0x29562fd85e694a7 0x1bec52bc7c90db1)))) (q (q (q (w 0x22f4116888e8df7 0x296e20f835694b3 0x297601580f9001d 0x20d2348c6910e05) (w 0xc6432a47038632 0x14160e8850494bf 0xc24530c6f90f89 0x1a3634686ee94c7)) (q (w 0xff2531ca630ca9 0x1cc2bc4a65876e 0x25f41354a6780e2 0x104c13c85c694d3) (w 0x29b62c9857094d7 0x2352394c9710e51 0xedc4b8c4db09c2 0x136c44d4a6f930a))) (q (q (w 0x29ce25989e494e3 0xb8242fc85f001d 0x646178811f0322 0x1b1253ac12708f1) (w 0x29de0eb87390f82 0x220a3d2ca570f49 0x136c47c4a7989b6 0x29f63ce878494f7)) (q (w 0x1a343b74a7f8dfe 0x2a0628e82df0d1b 0x15a2541c29b0611 0x1f243c04a85845a) (w 0x34a544c6eb150f 0x17342d24a8b850a 0x2a3e3488306951b 0x9a2548c5450ba1))))) (q (q (q (q (w 0x79c2924a9392fa 0x1e0652b87808a4b 0x28fa52bc57b0ba1 0x1f0439c4a3f83e2) (w 0x1c8254ac70f0e73 0x17ec47147218f82 0x270625589c0952f 0xedc2544a9989ea)) (q (w 0x2a762be86569537 0xd5a54fc36308fd 0x2a7c23d8aa188d6 0x2a9622b84a89547) (w 0x1db2553c57d0b89 0xdb41fe4aa98f7a 0x2ab603783f89557 0xfd2557c4ad06ad))) (q (q (w 0x3e423d4ab186c6 0x2ad622c84789567 0x17442ea821b0ab5 0x2ae61b78480956f) (w 0x1892376c6ed04cd 0x2aee31d8643059a 0x2aba55ec10108f5 0x1a341714aaf8956)) (q (w 0x17e431d4abf8a36 0x190a561c52d1583 0x87c2ac4ac58a5a 0x2742563c63b0c7e) (w 0x108c1fa49d1883a 0x1b864ed86e09593 0x1c3a404c809001d 0x1c3e1a78001148a)))) (q (q (q (w 0x42c083803b006e 0x276e0d48135026e 0x29161488299148d 0x2b2e32f82d10c4d) (w 0x2b360438327030d 0x3a567c46b08f5 0x10bc1ab41d983b2 0x2b4e1c7835695a3)) (q (w 0x18f256ac3d509e9 0x1bb41724ad78a5a 0x12e02583568ddb 0x133e267835509a1) (w 0x1e7a56cc41309dd 0x115c23d479f8eba 0x2b7623885f095b7 0x18ea56fc3b707e9))) (q (q (w 0x87c31f4ae18aaa 0x25c3f54ae38c76 0xf3c2544ae590f2 0x2ba63e486ba95cf) (w 0x256633389590c69 0x25742754aeb8bf6 0x2bbe4f987d495db 0x19b4578c6670932)) (q (w 0xe843874af389ae 0xe242944af58732 0x14042f84af7871e 0xb844ec819695f3) (w 0x2bf61ed85a695f7 0x159257fc2870ba5 0xe340294b018afa 0x2c1610e8b038052))))))) (q (q (q (q (q (q (w 0x65a583c5430bad 0x2ba43a44b0995ca 0x59424e89450e93 0x2b462148ad095d3) (w 0x2c2e1cf81590939 0x175c2e8825715f9 0x1e143ce874a961b 0x2c3e0ab81928f0b)) (q (w 0x2c461ab844d077d 0x2c4e3f0819f1009 0x37406c802300a5 0xfec0168a08962b) (w 0x2ab603b8aac962f 0x1c9a58cc21d00a1 0x41d386850e16 0x2c762cc856e9637))) (q (q (w 0x16fa3adc79f0eb5 0x22023cfc5310822 0xa3c2fa4b1f88ae 0xb82591c5f91643) (w 0x2c9e0c98b2593b2 0x792594c5931121 0x2b8c56382c10b2e 0x2ca44454b2b8c7e)) (q (w 0x16fa594c66f0cd2 0x10142774b2d8812 0x2cc60d2880a965f 0x199a599c6c31289) (w 0x2ccc43d4b358faa 0x1f1c3e487d4966f 0x19443eac6670f8f 0x1c6638c834e9673)))) (q (q (q (w 0x1f6a59dc6c30325 0x1dba59ec74d0eba 0x145c4eec66713ba 0x18fa59fc88b0a5e) (w 0x2d0623d80fb1332 0x16a25a1c6110bea 0x2a426383f9084e 0x6840f187e91056)) (q (w 0x212459b82a7034e 0x3ec08c84d706aa 0x11ec07d800f08f6 0x220442484710bea) (w 0x2d160de89c4966f 0x1e745a3c7d90ccd 0x2cfe59f88869693 0x108c5a5c1bd09e9))) (q (q (w 0xd6409584df167e 0x220c23d847701f6 0x17c42fa84f7166e 0x21245a1888f08e2) (w 0x172431d4b379102 0x199c3e386569687 0x2d3634887dc8f8f 0x11da5a7c667061a)) (q (w 0x2cde59b8b5186ea 0xc64184896109d9 0x3c556887b07fe 0x17d41ba80fb051e) (w 0x6840a8847708f6 0x258642489b31056 0xc641848a610cad 0x29e44b088909367))))) (q (q (q (q (w 0x12ac25984711106 0x3a4b0cb370952 0x11ec1ba80fb0776 0x21242fb8b3788ee) (w 0x1bca4b0c9610ada 0xb843ee86f38e1a 0xc644154b538cce 0x2d5e18c87c696ab)) (q (w 0xce23b803308f5 0xfd25acc3ff07e9 0x18ca5adc3f9005e 0xcc4b04b5d85ce) (w 0xdbc01583fc92c3 0xc641844ab99572 0x16fc3ad84e696bf 0x2d8e2118b5a96c3))) (q (q (w 0x212423d80fb054d 0x14042f885f70c32 0x1bcc172496192c2 0x17d42808b2a96cb) (w 0x2ca444786110be2 0x2d424b0c84912c2 0x254c0ca4b2b8066 0x59420981a709da)) (q (w 0x25400780a90fd2 0x135c42483f916b6 0x1c411c495390f6 0x25ae4b5894e96a3) (w 0x145a5b3c3db06ad 0x25845b34b699552 0x2dae227835692c3 0x16fc3cdcb490f35)))) (q (q (q (w 0x2db60d387e89693 0x25864b0844f16cd 0x190a5b3c52f0a2d 0x2dbe2a585230426) (w 0x139a389c713069d 0x19425b8c40912ba 0x14aa5b9c5bf0f2e 0x18ea4b6c52112da)) (q (w 0x6f44054b758a86 0x2caa5bbc87905e2 0x2de64b0856f075a 0x15d403883d507f1) (w 0x2b043284b7b875a 0xd6428b852d0b5e 0x1db427383ff07ea 0x1f4c3de87530f8a))) (q (q (w 0x221c33387d10fae 0x8e2560c4d71116 0x2b04448860f1336 0xeb42ba884916f6) (w 0xfe404a8a269337 0x2cc2560c3ff09ca 0x2df6424800f024e 0x244a9841b16d9)) (q (w 0x1d4c56084ed16fa 0x135c33387d10fa6 0x266c23d8119075a 0x222c4b083ad1572) (w 0x15d23e8cb7909ee 0x2caa3e9c223072e 0x11ea3e8c3570fa2 0x21241fc8aad14ba)))))) (q (q (q (q (q (w 0x2b9c1d883d51656 0x1f461ab87d11102 0x22044a9c4df144d 0x13d404a84ad0336) (w 0x4644e883ad07f2 0x1f44441847b1656 0x59418647d186ae 0x22444e588829337)) (q (w 0x127252ec66b0ce6 0x29743e84ac182ca 0x24ec28b47d19116 0x199c3eb87bd0eda) (w 0xd5c1d6856f09ee 0x19bc3ebc4d712c2 0x2de6441888f0a5e 0x8e42fa81e30c4d))) (q (q (w 0x2b9c03a800f01fe 0x2ae42ba8b791102 0xd5c4b08849075a 0x1c5c1a74b798c8e) (w 0x221c5bc8b2a8e2f 0x199a5bcc7d11116 0x12b44404b7f89be 0x1e743ec8b7f1703)) (q (w 0x13dc1ac85170ede 0xeb420b856f07ea 0x221c445852f0cde 0x2e0e27b85f08edf) (w 0x17c42fb82c70c4d 0x2de43b78b2a970b 0x1f44447835712c2 0x2cac3eb88828edf)))) (q (q (q (w 0x1f44447852f0cde 0x22444e588871116 0x224453988810ede 0x91c2c7476f8ede) (w 0x17541258b508b1f 0xeb420c857507f2 0x147410385408fa3 0x1f4459542078a2e)) (q (w 0x21244b083570ede 0x11ec093880a8edf 0x10a455b47d1891a 0x2d460b2887a8faf) (w 0x2d0254aca95069d 0xa2c3f44b419092 0x1d325c3c1a716f3 0x2d042fa474d8eba))) (q (q (w 0x199a5a0c76f0c22 0x25ac4454b4d969a 0x137c4404b89910e 0x2e36238876e9717) (w 0x61a5c7c15b10f5 0x198c21184d10676 0xb141618b3f1446 0x1ac15383f903c2)) (q (w 0x3c2ba807500e2 0x2cac07d8359166e 0x125423d84770066 0x1dbc1aa89611092) (w 0x13dc2fa8b41111e 0x5aa268cb8d0be2 0x15d4254807501fe 0x2cac0b5c3b7096a))))) (q (q (q (q (w 0x1dbc4b084d11102 0x2e2a268cb8d0bea 0x17d42688b2b02d6 0x5ae3b78961171a) (w 0x15c42b78079077d 0x21265a6830889a3 0x2cde4438b671115 0x220a3b6ca0b0ed9)) (q (w 0x19a43388891097a 0x13dc1cb856e9417 0x2dfc4ad84ec969b 0x223c505816a92b7) (w 0x126a0b5c76f1682 0xd5a3b7c66715de 0x14042b78add079e 0x11da0b5c96102d6))) (q (q (w 0x26ac3334a0b86da 0x2bbe0df87e89357 0x5645a0c0990329 0x2e361ac83ea96ff) (w 0x4643ce847f0e5e 0x2643338a270fb2 0x2644ff81948e5f 0x140e0e885028fb3)) (q (w 0x7f2155c1cf0555 0x74428341fd8396 0x8e60e682388a0f 0xaa2156c1cf0559) (w 0x73c15342a9839e 0x26660e78998854f 0x8d24ffc4711595 0x19bc4a74235838a)))) (q (q (q (w 0x14f6285853c929f 0xd82305c50f0c15 0xd141d443618686 0xe9e1a283a68753) (w 0x8da1d2c3450749 0x142c29f4237838a 0x150628585408a7f 0x1822306c50f0c19)) (q (w 0x71c15146098a1e 0xa860e382a08547 0x16420fbc1c303ed 0x14342c645918a1a) (w 0x11261a384488b1b 0x8ca225c3470895 0x70c0fc4233838a 0xd7e1a1835e83f3))) (q (q (w 0x13ea27ec1c909f9 0x72427f44fb8392 0x265e26d899689ff 0x27a250fc127143d) (w 0x137c4a249e9837a 0x2b2e26b849c928b 0x2c6a56cc67315b1 0x7141174b1b868a)) (q (w 0x2bd61a28af4845f 0x2d825c8c4d715d9 0x13843ec4b618ce6 0x256e26d895a8fb3) (w 0x2341c6830001 0x19ec00046858d0a 0x19fe33f80008cf7 0x82000c6810001)))))))) (q (q (q (q (q (q (q (w 0x1a6c03240218d2a 0x19634c80648d03 0x75a079c6ab01e5 0x1b1c0eb46958d8a) (w 0x1a6e36481d68d33 0xafa0ebc6cb03ad 0x1c441a742bf8dd2 0xd3e38a834e8d57)) (q (w 0x19d2333c7dd0ccd 0x1f2435946758fbe 0x1963e480648d67 0x82358c7bd0d61) (w 0x1ef407940218f7a 0xafe3de82be81e7 0x1a02352c79d0d49 0x1d7435a46818f3a))) (q (q (w 0x1aa638686a88d6b 0x1d8235bc70d0d6d 0x1f0438d46c58f82 0x19ee3e1867a8d8f) (w 0x1d8a355c7c30d55 0x1ed439d46c98f6a 0x1ba63da87788d97 0x1a6233fc7b50cfd)) (q (w 0x1ed438946998f6a 0x63c980008e1b 0xd3a34dc7930d35 0x1d44392434f8f26) (w 0x1a0e3a886828e23 0x1a7a389c7510e2d 0x1c2c350469f8e16 0x1b5638586d48d43)))) (q (q (q (w 0x1a12384c70b0e11 0x72c00746858e16 0x7760ee800e8397 0x3a0e8c1d1001d) (w 0x73400741c18382 0x73e0e7800e839b 0x3a0edc1db001d 0x2184007470b90a6)) (q (w 0x1c5e431800e8e2b 0x3a38dc86f001d 0x20a4007472590d6 0x1d46439800e8e77) (w 0x3a3aec867001d 0x1c0f2400f8fce 0x2e00581e4800f 0x13f2006c00d03c9))) (q (q (w 0xd2427d41e58692 0x13f61a484fe89f7 0x13ea0f2c50903c9 0x142427e44fb8a12) (w 0x13fe1eb8a8c89fb 0x2e423b0c4df15d1 0x19b44ad47638cda 0x1e4e5b5816a8ef3)) (q (w 0x20ac3cecb8f0edd 0x1cbc3f447b58986 0x11043da47bd8336 0x28523e0c16b0f26) (w 0x1f023e1c3f900e2 0xcec27a47c189be 0x10a43eec5d50f93 0x25843e08a5d1116))))) (q (q (q (q (w 0x5ac22b88810f26 0x1f7e4cc863e8f83 0x1caa3f3c9cb1121 0x156c2eb482993e6) (w 0x214e2d3825703be 0x56c5af4861956e 0x219e07d847a90c7 0x21ae3e085030be1)) (q (w 0xd5c227835708e2 0x2c00381ce90df 0xfe404a895290e7 0x285420b819b075e) (w 0x2cac56a811901f6 0xfe24a9c47b0066 0x137c3da495b879e 0x21ac440886f0882))) (q (q (w 0x126c0ad882a8f6b 0xf6c2ea486b8986 0x2b5431f833f151b 0x19a43f34ae98852) (w 0x1f9c574888e8fcf 0x1ed43f3888f158e 0xdfc4b147b590de 0x18c423382410412)) (q (w 0xc2c2df85c10c66 0x28a43dd817502ee 0x1f343e586b70d22 0x14bc2be86550f9e) (w 0x20ac445831902b6 0x221426183d5161a 0x22241e1884710fa 0x167455b42419122)))) (q (q (q (w 0x17dc4a9888088cf 0x1f363e0886f0a06 0x1f9e2618b550ca9 0xabc2ad824110f5) (w 0xd544e5862703c2 0x223c2fc87c11102 0x2b540cd87b5110e 0x137c435424190de)) (q (w 0x21ec3f387c50e8e 0x1f9e44884411102 0x1f9a4a9c79b0b89 0x17e443782410c1e) (w 0x1f5a120c7b50f9a 0x19bc448888b0b3a 0x21bc3e6c88f0cd2 0x1f9e08c847a8faf))) (q (q (w 0x1962574c665161e 0x279c185849d0ac6 0x2ba25aac9b713e6 0x2d5435d8ad50336) (w 0x130c415815b0632 0x224433285f91112 0x1f043eb860f10f6 0x1a0c37347d790de)) (q (w 0x47c08e82a115d3 0x202c3b080e3056a 0x2b540cd81bd02ea 0x158c0ad884710fa) (w 0x218c18586590462 0xc6435b86910f8a 0x20ac3a7874702b6 0x222444084c310d6)))))) (q (q (q (q (q (w 0x21ec44884410bf2 0x19943eb87cd0c1e 0x1f042ed87b50482 0x21bc256888110de) (w 0x10a452e888a81c7 0xad62358adc8483 0x1ade2f9846d0bed 0xfb43dac9fd0329)) (q (w 0x1d345c7849c8f9b 0xf023ebc39f0fb6 0xfec1fa886b80e6 0xdb43eb887e90df) (w 0x1f5e440888908ee 0x2b7626e8a0b10fd 0x11ac440882b0fae 0x169a3ebc4ab097e))) (q (q (w 0x2d562e885d704ae 0x222c5808a7d168d 0x113c5054b5f9112 0x38c3e087d696d7) (w 0x26ec24e47d786ae 0x2e4618c815b0cae 0x2e0a5c9c61116e9 0x2645774b838882)) (q (w 0x2c2c3a78975032a 0x20ac56a819b02b2 0xcec2ea4aef8986 0x222457787d6972b) (w 0xf3c4e34b978f82 0x2c5c2944b99882e 0x2e5c5cc887e9737 0x1cfa5cbc7d701c6)))) (q (q (q (w 0x1c50a4b998d0a 0x17d25cec00b001a 0x2e861478b9f8882 0x2e8e29681e70a51) (w 0x26420687b507d1 0x222c2be87c68f6b 0x298418547c79112 0x2e9e0d187b4974b)) (q (w 0x222a5d4c5431619 0x15f44a94bab8afa 0x1f5c5cb8b8092a7 0x2e5e19d85d69703) (w 0x1f5c5c084ad1715 0x222c5c9888e8faf 0x12f4448866b0cd2 0x2e0607187d706ae))) (q (q (w 0x222c3348ba9111d 0x1f044e58a5d1122 0x1f5c5c0824101c6 0x2e3c0cf8b3a81c7) (w 0x11ec21281190fd2 0x12fc415846b1656 0x137c1ab84ab1102 0x9061ab84ab1102)) (q (w 0x2bd23e0c19f0fb1 0x126c24e87d7888e 0xd641f34a5d89ba 0x2eb63ea86549703) (w 0x56423d81191675 0x220425f882b08d6 0x13d40cd83570956 0x2ec62bd8650975f))))) (q (q (q (q (w 0x12ac44084df175d 0x297a120c24106ae 0x22444ab887b0f8a 0x22442fd8a5f9056) (w 0xd5c25e84bf111e 0x22025d7c0e3111a 0x11ac1208baf15ba 0x1a22120c3570956)) (q (w 0x2d4c52f8b350bbe 0x11ec08c8b8f10f2 0x12f431f82e71056 0x220425f847108d6) (w 0x38c44683570956 0xbec5ce42418482 0x137c120468985ee 0x9061ab84ab1102))) (q (q (w 0x195443185df0935 0x177e2ef865494bf 0x15ba56ec57b16e5 0xa6c5934baf8af6) (w 0x21e45bb887b023e 0x2e3c0cd81bd1016 0x2dde12885a8964f 0x14142b78bb38af2)) (q (w 0x2ed623b8a0b07de 0x1dea5dbc11908fd 0x2c9c4154bb98e26 0x1cc50a4b27836e) (w 0x2ef614d88789777 0x4a450a4bbf90f6 0x16244b14bc194ea 0x15f42df4bc38b16)))) (q (q (q (w 0x2f1e220847a978b 0x218a5e4c5f916e5 0x47c14d81931372 0x56c52f4bcb82b2) (w 0x2f360ac849a94bf 0x1fa25e7cad50481 0x199c0df897516fe 0x21fc0db882b0336)) (q (w 0x12025bfc881179e 0x14b42e84bcf805e 0xd825e9c63117a3 0x110423b4bd58e3a) (w 0x12645ecc35917af 0x90c2c84bdb9266 0x2e725eec56b0aca 0x2a542254bdf864a))) (q (q (w 0x2f8e30b8b9c97c3 0xd82578c39f15e1 0xfa44998be58032 0x83429e4be78812) (w 0x17744ac86310a7b 0x2f744e487bb09f2 0x1aac38687770f1a 0x2a1c1cf8af10886)) (q (w 0xa2c2ea4777966a 0x64342871e97bb 0x2f9c223805f17d3 0x15a424e893307d2) (w 0x2a1c4f9839f15e2 0x10243ed8731166a 0x111c02c8be897d7 0x127449983e917ce))))))) (q (q (q (q (q (q (w 0x6625f3c4090932 0x2bd405183eb003a 0x13ec2f18447092e 0x2f9c1cc87130eca) (w 0x16fc315852f17d6 0x1224423887d110a 0x1e9c33389750906 0x1cc459a89f31392)) (q (w 0x10244ab87950fb6 0x131c264835697d3 0x2fb60d0882b17d7 0x269c2048bef89da) (w 0x2d4424e4bf18fb6 0x2fce2c98889073e 0xffc2058b790ba9 0x2fb45fbc4ed17eb))) (q (q (w 0x21fc5f8888b17e6 0x1f6c4d38b3513e6 0x2fce26484d097e3 0x13b25f8cbf11101) (w 0x269c24e83e90316 0x2cd43ed89f30e62 0x110424c4bf9873e 0x25845fc888897f7)) (q (w 0x269c5f74bfd8812 0xe5c24c4bef8fb6 0x14042208bff8ade 0x2fc44484c0182d6) (w 0x300e110814c97e3 0x12025f8cbf11105 0x1a1c3c84c058882 0x269c5fa84e6980f)))) (q (q (q (w 0x300455b4c098fb6 0x30361418b9c9817 0x139c20284010eed 0x303e4f386508eef) (w 0x2234608c5fb1671 0x18ca609c57b12c2 0x305629d85c70412 0x1794319852f09f5)) (q (w 0x30540eb82b30572 0x162c2c487130eca 0x122424186510caa 0x1e9c3dd89e71452) (w 0x272459a8b4716e2 0xb8260bc4090bf6 0x75c07380ed05d6 0xd7410081f715ea))) (q (q (w 0x171c59f85190b16 0x1d9429784fd0b7e 0x1aac38988870d9e 0x120c1cc8c010936) (w 0x2aa44f98a290912 0x2d1c5b88af30de6 0x102433389c9166a 0x22340b584411826)) (q (w 0x21f4423888b182e 0x39e4478889110a 0x305c60cc57d0ca1 0x306e59a89e70bf6) (w 0x125427183e117e1 0x21f4423888f1836 0x2f5c2f14c1d910a 0x18ac44384fb06d2))))) (q (q (q (q (w 0x24c412385c70a5e 0x1c34389878d0eca 0x307e1bb887d110a 0x102460f839917b5) (w 0x1cc45fc888f0906 0x306c4e487a70e9a 0x3074442887d108e 0x2dc45f484090fb6)) (q (w 0x2fa64478b471452 0x11fc23b80fd08b9 0x141460ec3691837 0x164c1a8835309a2) (w 0x307e271889117e2 0x174c1a0852d16b9 0x15ec1878b5d970e 0x307c2fd86510caa))) (q (q (w 0x279c4e487bb0bb6 0x2fda60fc88f166a 0x9242c64c218b26 0x17ec2c6c6510caa) (w 0x1c343c68c211122 0x221460f84ed0802 0x279c44583e110fa 0x223c2418489166a)) (q (w 0x5452e4c1f9112 0x20ac0ac8b3b032a 0x13b420587e9035a 0x297642388850336) (w 0x30861b485450a41 0x58c1f680a30d09 0x211c43e847706b2 0x1d341cf849d0e62)))) (q (q (q (w 0x2bc422384410fb6 0x307c5fc84010e32 0x120c246880b14ba 0x125443e88850912) (w 0x269c3a6868f17d2 0x302252ec88f0fb6 0x295a604c8910b26 0x17ec31886510a5a)) (q (w 0x279c4e487bb1812 0x269c27383ff166a 0x16140eb4c098fb6 0x194432a82b9041a) (w 0x17ec57587130c62 0x222457887770886 0x139c20284011812 0x269c3dd89e714ba))) (q (q (w 0x22143ed89c9166a 0x222c447884710fa 0xd4c60e458597d2 0x297601881fc8eef) (w 0x1404575c3690a41 0x16fc296852f110e 0x2d1c5fc8a291112 0x15ec5fe8be98812)) (q (w 0x30265a8849a97fb 0xd6423b8c1d8882 0x27cc27b8501167e 0x10245fc8889166a) (w 0x2fc41a884d11116 0x138c1f08bf91112 0x222c5fe8409092a 0x2fc64478585111a)))))) (q (q (q (q (q (w 0x18ca5fec36908fd 0x7dc0eb860705d6 0xd7428c85c70402 0x22144438b3f0a5e) (w 0x27243dd8aa9108e 0x7de4458b471452 0x13f40fb850109a1 0x1aac38986cf0eca)) (q (w 0x2fa42bd858b0b12 0x2fe444480e706a2 0x12541f0887d110a 0x161444684830912) (w 0x2fc44458409111e 0x7de1a884d081cf 0xd3c0af873d0895 0x2fe44f98401093a))) (q (q (w 0x22141cf8af1166a 0x14046104be990fa 0xbe417a8b9c97e3 0x2fe60cd8b870682) (w 0x2b2c60fc0ef0895 0x13f428b83e315e6 0xd3c389873d0eca 0xc3c5fc84ed0802)) (q (w 0x269c32886570c56 0x1f6c55489f313ce 0x21f444289c9166a 0x164c44885970af6) (w 0x22244b08bf1110e 0x120c246880b17d2 0x17425fcc88d0912 0x2db2611c38b0712)))) (q (q (q (w 0x302c2278357085a 0xe3c2e94c2582d6 0x30945c38c278baa 0x1f6c4f989a717ee) (w 0x2fa4444888d166a 0x39c5fc84890906 0x2582073c88f0b0a 0x113c23d4be997e2)) (q (w 0x2b2c60f849897ef 0xfa45f283e697f3 0x14040fb8c0097cb 0x39c5b84c1f892a) (w 0x30a614585d6984b 0x13f41f185170a5a 0x1fa439e876517f2 0x1004205834f0e26))) (q (q (w 0x1944273860507fe 0x2aa44f989e7134e 0xddc4e48b350fb6 0x2fa44b08891110e) (w 0x21f4442855f0b26 0x22425f4c57b111a 0x118c1ab86510b3a 0xfb25fcc57b08be)) (q (w 0x308444385130316 0x2f842318bf90c62 0x3bc27b84050802 0x269c24e856509ce) (w 0x27cc54389e70e62 0x2cd43ed8aed0f76 0x22241cf8af11392 0x21f4442857b17d2))))) (q (q (q (q (w 0x139c1ff8c0a8a27 0x2cd43ed89f3134e 0x223444780e70a26 0x2fa6612888b0b0a) (w 0x102c3f4828b184d 0x2fa43ed89a709ce 0x39c612888b0a26 0x2f4a5f4c88f0b0a)) (q (w 0x10142008be108c6 0x127427380ef07fe 0x1f6c3dd89f3134e 0xe7c57889c9166a) (w 0x22142898be91112 0x39c2c2888f10fa 0x2e12073cc251116 0x14042b745138a02))) (q (q (w 0x18dc15d860a8b0b 0x185422785f097a7 0x2f4e5e9863097d3 0x18d25fcc6170be5) (w 0x285229ec6310a7a 0x11042f84c0b82ce 0x178c0788448984b 0x2fc40b54c2b8bca)) (q (w 0xec42b74bf188ae 0xc8c0054c2d8b2a 0x2df40948b30985f 0x2df622c8a149663) (w 0x11fa618c1190325 0x1ba43c64c3386b2 0x30d614583408dd3 0x256432a82e7061e)))) (q (q (q (w 0x30de0cd8b3513ce 0x2c3461cc51f08ed 0x13525f8c45717e2 0xef461dcaa502d2) (w 0xd441a9847b1662 0x17c45f8850302d6 0x17e42fd888d08ae 0x2bb42718647186e)) (q (w 0x1f6c4d384e707fe 0x30de6108a7297e3 0x30f625d81a11055 0x29cc61fc36908ed) (w 0x310e61e88909883 0x139c20587e917e2 0x222c3ed8aed134e 0x39c440888f16e2))) (q (q (w 0x311661f816a97e3 0x21ec18c829b14c5 0x12a40a881691056 0xcc50a83bd10f2) (w 0x30aa531c5fb0fa2 0x1ce427d858d0d26 0x1c4c36087650f1e 0x13b42198b6c8b1b)) (q (w 0x1eac02689a7072a 0x260429485e303fa 0x30841b4854509ee 0x16341e1840106ae) (w 0x157c5318441089a 0x120c244887d110a 0x16ac246880b1102 0x20aa2c6c5110bf6))))))))) (q (q (q (q (q (q (q (q (w 0xd5c33b84b502a6 0xfb402a8ae70146 0x30c41ac8a1502a2 0x1f4423d84770066) (w 0x2f923c7c84710fa 0x1ce4615856117ea 0x160c35586c10e3a 0x279c39886510af6)) (q (w 0x272459a87db0f4e 0x2214288858d1112 0x17ec241848910fa 0x1284531458d911a) (w 0x17ec328857b0ade 0x160c54a8c2a8f57 0x19443d5888909f2 0x272459a87a713ce))) (q (q (w 0x17ec2c688870a0a 0x220443e8885111a 0x30ea2c6c4830912 0x5ac1de835106a6) (w 0xf943c747ab88ae 0x11ec08c84ed032e 0x1e3c0cd8b5c8f1f 0x15ec2c1830f0d82)) (q (w 0x21f444286510caa 0x199c4ba84830912 0x2cd44f389c90f76 0xda43ed89a70e62) (w 0xa3c5a9478f88ee 0x298e2fc862f0bea 0x1e3c28182b51709 0x21e43d5888914c6)))) (q (q (q (w 0x11ec0198119142a 0x191c2c684570fa2 0x2fc4073888109c6 0x8440fe458d911e) (w 0x151461389810a52 0x1e3e2c98a7306d2 0x29cc6118bc108f1 0x14142b783bd0942)) (q (w 0x2e6223cc5930f1e 0x178c2f28c2b01e2 0x147402a862b03ea 0xd6450a88790a2e) (w 0x21f43e884770066 0x15923c7c483108e 0x1c6434a839b0b0e 0x7b402a86850cee))) (q (q (w 0x4a443c8a15053a 0x14641ac835d08fe 0x17a431585ff0a2e 0x1e3c22084590bc6) (w 0x1224423887d110a 0x123440588810906 0x30dc0f6c88709f2 0x2cd455487a7150e)) (q (w 0x11e444485071392 0x2fc4246880b111a 0x22440738881111e 0x2de42ec44798b1a) (w 0x17c4513865b0132 0x20ac4ce85030342 0x4641c4838b06d2 0x11ec23b8a730976))))) (q (q (q (q (w 0x1634448847908ae 0x29ca23cc0e71102 0x305c621458786d2 0x211c43e88850abe) (w 0x13b444780e71102 0x222c20487db134e 0x30622c6c88d08f2 0x18bc2f34a638bf6)) (q (w 0x4645df887916a6 0x3104220858708fe 0x1e9c5f880e71102 0x222453188911392) (w 0x2cd44f3888d0b1a 0x7b444784791116 0x39c446858d1112 0x1e9c554888f17e2))) (q (q (w 0x7b659a8a871392 0x20ac2c6c1691549 0xd6449981a1072e 0x115c23d84771662) (w 0x1cc44d384ed03da 0x11e444584090fb6 0x148a073c0e71102 0x145a0f6c52b0716)) (q (w 0xf3c268447997a2 0x2d762808585152b 0x11da5bcc37308fd 0xd345e94b999846) (w 0x1a1c3c887b31262 0x18dc12382090576 0x28a43dd85c7129e 0x139c5b087590eae)))) (q (q (q (w 0x26c40c947918a5e 0x2d862c98b989263 0x198a5ccc5eb09a1 0x49c50a4bc18bd6) (w 0x2f042684bd38252 0x2f961cb8bfa9783 0x16fa5f8c6c503c9 0x306a201c4030b12)) (q (w 0x2fee1a98bf58712 0x305e1a8854516a9 0x179a60cc119178d 0x12b45bf4c238882) (w 0x39c44183e10482 0x20ac18c887a96ff 0x39c4418c378962 0x17ec59a89e70caa))) (q (q (w 0x30ee448888d111e 0x6dc620cbfb09e9 0xd441a98c3b09a6 0x2dfe073888316fe) (w 0x220459a89f31811 0x11dc22084571877 0x2dfc07184f50712 0x289a621c0e71106)) (q (w 0x134c22b847b0232 0x6dc0df87e90132 0xd441a98c430336 0x39c4418b7f01c6) (w 0x272c2578c4096ff 0x310e073888316fe 0x267426885450a09 0x47457a4c478b26)))))) (q (q (q (q (q (w 0x12740c98443088e 0x6ec40581590936 0x31260cd8847110a 0x310c2578b271101) (w 0x2234073888316fe 0x2f5c61d4b27911e 0x38c25784f50712 0x2dfc0738883164e)) (q (w 0x2f8e5f18662964f 0x5340a780f5022d 0x312e60c849a9887 0x2cd44f981591676) (w 0x2204262882b0336 0x39c4418b27095e 0x12d41ab40e796fe 0x152455d4b278972))) (q (q (w 0x15e41ed8b7696ff 0x17e431e4b778ade 0x313e4ae84ec989b 0x7f2628cbb90a7d) (w 0xd62918521006a 0xffc2048ba91115 0x31565b7803498a7 0x6ac32182fd1015)) (q (w 0x39c3ed89a709da 0xa2c2ec41ab8812 0x1fa42a7863b0cb6 0xffc204840b1116) (w 0x1f6c4d380e709da 0x85c606843698af 0x15ba62cc5d30ba2 0x153c1ab4c5b8b2a)))) (q (q (q (w 0x2baa62fcabb18bb 0x11c455d4aeb8a92 0x318e2a18b7518c3 0x153c55d4c6581ce) (w 0x2caa634c35318cf 0xf846348c6b9542 0x31940738505185a 0x31b62ca85d098cb)) (q (w 0x53c08886250c7d 0x12d4593804905fa 0x69441587e91016 0x13b40cd81a1034e) (w 0x222c20487db134e 0x220444180e718ca 0x31be10b8b9c98cb 0x2e72638c2fd0c85))) (q (q (w 0x309c639c2170502 0x20ac0d08c5698eb 0x319462bca730976 0x3152632c8831102) (w 0x14b46384c778a86 0x6942df880b18f3 0x31ee4ab8c4f0f2a 0x31425becb7d08ed)) (q (w 0x27c33b4c518416 0x31f65138b3b01da 0x8cc30182950bc9 0x211c44286d50d0e) (w 0x1c6430086508467 0x171411e85330466 0xe6c3cf85670b7e 0x2d7c204857d0746))))) (q (q (q (q (w 0x13e443e88851116 0x1e9c4ab87c50f2a 0x222459a8a871392 0xc410981fc8467) (w 0x31ea293c47f0a4e 0x314c63b888b0afa 0x2244444850701ce 0x11fc08c8c7c8c07)) (q (w 0x145c360835906ba 0x180429683c3080a 0x17a455d835709da 0x110423581a10bc6) (w 0x31a45938b2b1056 0x27243a98aa90f4e 0x221c27c823312ae 0x211c43e88850c06))) (q (q (w 0x222444680e707c2 0x22046328c571122 0xe3c55d42339106 0x2c3c43d460186a6) (w 0xe2c0cd847f0232 0x20ac3008abb09ea 0x9043ed868f0962 0x8cc44084ab095a)) (q (w 0x8cc44084af01ce 0x27243d385e28467 0x315e2208ae68c07 0x187c1aa8bb118b1) (w 0x2dd455d86430bf2 0x17925d8c8910a86 0xa6c2fc8acb169a 0xbf443d863f02ca)))) (q (q (q (w 0x6942bd880b10f2 0x222c20484ed18f6 0x1d4c1f087771762 0x1f6c3a689570f8a) (w 0x223444189c90f4e 0x2d360738233092a 0xf846348c1d1655 0x8cc3ed874d01ce)) (q (w 0x16fc1cb8bae9763 0x190c0b2852d1596 0x69440582fd10f6 0x2ec4445840909da) (w 0x1e543a68b4d0a0a 0x220c4ab87db0ea6 0x64a5a6c0e70466 0x14b428d4baf9896))) (q (q (w 0x194456185be9763 0x1d544f387591452 0x307616886249587 0x31ca625cb6f1739) (w 0x2dd42e986430c3a 0x319607385930a86 0x2fba639c6890c85 0x102411984950eee)) (q (w 0x220c5a68c651116 0x31de17d864298cb 0x2e7263dc0470299 0x2a542b74c7f8c3a) (w 0x14b46394a958b26 0x32062bd859b0b7e 0x1024073855517dd 0x39c30e8b9d18e6))))))) (q (q (q (q (q (q (w 0x14140fb855897df 0x6ac5f9882a83ef 0x32045f781df03ee 0x141454a888b0812) (w 0x255c3ca83e1092a 0x220c5a68c650466 0x2b8c0fb41ab81ce 0x102464081ab0c76)) (q (w 0x255c3ca8a951116 0x220c5a68c650a0a 0x8cc24a80e707c2 0xd4c1aa82408357) (w 0x2d36282856e83ef 0x9042a18595079e 0x147c2b74bef8716 0xe2c12083db079e))) (q (q (w 0x2aec11984951836 0x2fce0d580e703ee 0x2b1c2ac81e10c49 0xe2c5f78bf318cb) (w 0x8cc24a8abb1836 0x2fbe0d581f701ce 0x306c5f7838b1395 0x6ac0fb8233092a)) (q (w 0x3206568899c97e7 0x31243f4840d0e5d 0x13d4262819b1056 0x1d344e5837717f6) (w 0x8cc24a87db0d1e 0x2fcc640888b111a 0x6ae0d581f717de 0x10242be85dd16e5)))) (q (q (q (w 0x2bc41cf888b16be 0x1776444888d0466 0xd6c02f85830e1d 0x145c2b5856506ba) (w 0x17742a1888709f2 0x1d345548a871596 0x272459a8443088e 0x21f44428af10fb6)) (q (w 0xe7c44680e7108e 0x177629682331112 0x15ec2be8c591115 0xd542fc861f0ca2) (w 0x2aec31d864306a6 0x39c1f089570f8a 0x220c44885dd1112 0xdec5f345dd8356))) (q (q (w 0x150c445893316e2 0x39c423887d0a22 0x1d343988883073e 0x8cc0d588890fb6) (w 0x2f5c578472f911a 0x221c27c851706b2 0x22344e48aa90e5e 0x14b411981ab1112)) (q (w 0x2dce2cf8c4a8e5f 0x17142df837d18a1 0x2dcc44584091266 0x18a443e88850af6) (w 0xffc5c04b738a22 0x17925c0c5d10a42 0x21ec31d85f9177a 0x2f6c5c0888a977b))))) (q (q (q (q (w 0x1ddc1ab83c316e6 0x1e54398874d0886 0x12544ab87db15e2 0x22241cf8507111a) (w 0x186c44182330356 0x39c397863b0c3a 0xc1443d45dd8bba 0x15ac31d85f90bca)) (q (w 0x1d343d38a87093a 0x13e43ed89c9166a 0x39c39785dd110e 0x6ac444839f111a) (w 0x2bbc12045dd8466 0x8cc0d5888916fe 0x1cbe2ee81f701ce 0x11e4577c3591835))) (q (q (w 0x2a1c56885650af6 0x272459a8b5f1552 0x2244397888709f2 0x22241cf888d092a) (w 0x17740fb82330356 0x1cbe2a489ca88f3 0x12545afc7771395 0x2dce2ee84790466)) (q (w 0x90c10386e90b21 0x15ac1c083c90b5e 0x2a1c1f385170aca 0x272459a87311552) (w 0x221c27c8aef0fb6 0x7dc23c864716e6 0x6ac444839f0bba 0x12540738629110a)))) (q (q (q (w 0x1f5a0d5c88d0466 0x2b4463642078886 0x5ac1c584768467 0x13b22eec45708f3) (w 0x15ec33146e98eb6 0xb241948b9c8faf 0x18241a5853e96e7 0x2e0608f819296ff)) (q (w 0x222c2f8857d1791 0x2cac62985430a3e 0x22241f0852d0716 0xd5a5e4c4771122) (w 0xda45d48bdb87aa 0x2f162048bc497cf 0x139c32883ff14ad 0x17e44ab87530f8a))) (q (q (w 0x2dc4445854316ea 0x307a52bc88301ce 0x2f142df88890af6 0x222c3ca874d0812) (w 0x14b42a189570fb6 0x220c0d580e707c2 0x10141bd83e6978b 0x2b2c23080ef17c2)) (q (w 0x22241cf8af10b06 0x17e4328857b183e 0x1f14398874d0c76 0x21f444289570fb6) (w 0x39c0d585db07c2 0x295e5e28a571106 0x22242818c2515e1 0x2fbe5a98878978b)))))) (q (q (q (q (q (w 0x2fce1a883530995 0x224452b84950ab2 0x175260fc0e715c6 0x15d4344824b07aa) (w 0x113c24c8357072e 0x2f140b589610882 0x6ac31f8c1f0a9e 0x295c3ed874d01ce)) (q (w 0x66c1a04c1f9122 0x10242e384ed04de 0x17ac5ff4c49861e 0x312e0b58bff8882) (w 0x2bc4628c4411655 0x222c2a78c4b1112 0x194432a857b1892 0xf8460f85f90c72))) (q (q (w 0x1d4c44180e70356 0x1d344ab87c50f2a 0x22442968a570fb6 0x1f6c3a68bfe94af) (w 0x19442be88890af6 0x6ac4ab87c50bf2 0x5ac1a884ca97ff 0x12542be888917fe)) (q (w 0x18ec2fc86510c22 0x1f1407381ab14ae 0x312a5ffc89112ae 0x6ac073861318ea) (w 0x11841bd8be0983f 0x3032624c4e707ce 0x102c2ec87e9042e 0x2b2c0778c4907fe)))) (q (q (q (w 0x22241cf8af10b06 0x15ec5ff888b183e 0x190c2fc86130ca2 0x1cc43a68a570c76) (w 0x255c3ed87530f8a 0x6ac2ed887d110a 0x85e441889101ce 0x177622b85dd1791)) (q (w 0x12140fa8c7d0d81 0x202c17082e30802 0x221c43c84eb09da 0x31145988bd306ee) (w 0x21f444287ab02d6 0x4644e4868b108e 0x190c173845708f6 0x1d4c10b88810bba))) (q (q (w 0x39c0d5888312ae 0x17dc1478bee94af 0x15f44458be70a06 0xb9c3288a571112) (w 0x18ec32185f90c22 0x11dc23d81190bba 0x224444180e708ae 0x1f140d582171102)) (q (w 0x22c069421792ae 0x175c2cb8c6e8bbb 0x2dcc3eb4a578ba2 0x255c3ebc7950b7e) (w 0x18fc57188830812 0x6ac307863b0a5a 0x198a5e4c0e7042e 0x1a245b98be78b3e))))) (q (q (q (q (w 0x2b8c5e4888b17df 0x6ac10b860f0c7e 0x6dc269421781ce 0xd440fb849509ea) (w 0x6ac10b80e3071e 0x2f2449688809793 0x6ac10b80e30716 0x13d40da84d29793)) (q (w 0xf845cc847697ff 0x14045754b9986a2 0x15ec5cc80e295d7 0x17e44ab87c50ca2) (w 0x13d25ccc2170356 0x2e641c48bff0f7a 0x15f4444835103ee 0x17e44ab87c50ca2))) (q (q (w 0x6ac0718bc90c76 0x1ef644880e7042e 0x255c3e28c370ca9 0x18ec2fc88910f7a) (w 0x1ef607382171792 0x1fa45ccc1bf09e9 0x85c3de83ff081a 0x2f262808c548f7b)) (q (w 0x190c3098a5716a9 0x222c568854f0c76 0x38c1a881f70f7a 0x1ef607382170356) (w 0x20ac23c84410f39 0x18ec2578881098a 0x85c07381ab0c1e 0x12bc4408bc50f7a)))) (q (q (q (w 0x1ef4307863b0a92 0x39c0d5821701c6 0x6ae18c8a5e81cf 0x65210bc36d0a41) (w 0x2544c1479d812a 0x59456547bd87f2 0x25d43a387bd072e 0x21fc275875f0ea6)) (q (w 0x94411c47bd81ce 0x15e42b7807114bf 0x2f161fc89c70a0a 0xeec5798b31178d) (w 0x145a5ffcbc5072e 0xd644438c0d89f2 0x30de1fa89c7183f 0x11045058c1f08ed))) (q (q (w 0x30dc1cb8af3183f 0x1ef63de887a9893 0x2ffc625cb51175d 0x39c43f8c491112) (w 0x1f6c3a6868f0a5a 0x312644689c91552 0x11fa629c61f0c7d 0x22424b7c36f12de)) (q (w 0x178428b4c499892 0x21e42d78af316a6 0x15bc5ff8779072e 0x1744445857d1112) (w 0x1414443864305ce 0xd64073887f1416 0x11b423d811908ee 0x15ec4e48aa91576)))))))) (q (q (q (q (q (q (q (w 0x22344ab87c50ca2 0x2244624863b0bf2 0x2ffe30d8ac68bc3 0x15bc2cc859306ae) (w 0xfd44e383630a0a 0xd8c26383569893 0x11045c784771056 0xe5c1d68499093a)) (q (w 0x307c24c4c499892 0x179260fcc37072e 0x17e444384f9177e 0x307c296863b042e) (w 0x21fc62488890a0e 0x1f6c3a685e101ce 0x22344e487a71552 0x2efe1a98bfe8bc3))) (q (q (w 0x2f4c1cb80a907f9 0x306c23f843f15e6 0x282c1b685430882 0xd5a21fc4951106) (w 0x2ed45638bff88da 0x69c3f484270836 0x1d4c27680e710fe 0x31c25dac3ff12ae)) (q (w 0x202c5fd8bb5087e 0x255c3a984ed034a 0x220c24a85e107fe 0x2ed644880e710fe) (w 0x117c36387410925 0xd641bd8c1b06be 0x124e28c8517003e 0x14b421f888709f2)))) (q (q (q (w 0x1254314888d10fe 0x2aa45da88891016 0x224463884e71392 0x1d4c27681a51016) (w 0x39c4ab85e107fe 0x11ac60d443f9106 0x2c72363ca0b06da 0x2fec60d835707de)) (q (w 0x18fc5718bee8e83 0x14143a0861b177e 0x297429547418d8e 0xdb410b854b08fe) (w 0x13e463c8492963b 0x22242838b1d110e 0x202c314888d0e82 0x13b421f887f034a))) (q (q (w 0x27243a98aa909ce 0x12542f083ff12ae 0x285221fc88301ce 0x251a249c0ab0152) (w 0xe5c1fe85730056 0x11dc23f84410932 0x17841f7856e8bc3 0x13b43a987470bc3)) (q (w 0x1d061ff80e710fe 0x1d043aa857b181d 0xe9a3a0c3ff09da 0x198a5dac6c10e42) (w 0x1a245b98bef8b36 0x69c4aa84ec981f 0xffc04a84930fd2 0x21fc1db83f507fa))))) (q (q (q (q (w 0x2c72624c11901ce 0x116423f8c490a0e 0x39c43f8a0b06da 0x2c7621f88811106) (w 0x31561fc80710471 0x2d0c62cc47106ad 0x2d0e1eb8a2d0c02 0x29cc32d838f0c75)) (q (w 0x15e41288c551686 0x2eaa5a1c3b70ade 0x17e41aa865116aa 0x2244444863b1576) (w 0xee41ac8b7c9757 0x25bc27c8c370a2e 0x31561b18a7296fb 0x178c2208c6d88ee))) (q (q (w 0x14b431d8bab0bf2 0x223444484f916fa 0x15414e86849757 0x2cc438f85e910f2) (w 0x11dc23f835f0882 0x14641ac837b003e 0xdee423887d0a2e 0x139c1bd852d1779)) (q (w 0x2cc45764bbd89da 0x2ef41ff8baa98df 0x1d4c3e28aa90f4e 0x222427c89571392) (w 0x2204073887f1686 0x2c744438505111a 0xfea21fc883087e 0xdb44e3896f1776)))) (q (q (q (w 0x2d0e0308bb4963b 0x2eae50584591639 0x2ef6276875b0b89 0xdb458e80fd08fd) (w 0x39c43f8b1d9416 0x25408c819698eb 0x39c363887e98fb 0x39c5e2887e8d8f)) (q (w 0x11ec3e88c6e978b 0xeec24c8a150882 0x21fc4b78bc5072e 0x2f163ed874d01ce) (w 0xeec637cb3108fd 0x16fc2bd856f07de 0x21fc5e283ff09da 0x28a43ed89a701ce))) (q (q (w 0x221c282852f168e 0x223c441888b0d8e 0x306a5e2c881087e 0xfe2641c35306c6) (w 0xeec2bc8c8580e2 0x1f4459887bc990f 0x321c50a845108f6 0x25bc55b859506ae)) (q (w 0x1414073887f111e 0x1d062fd874088a3 0x1d0444885930bc1 0x69c27687530e8e) (w 0x11441ff84270fd2 0x223c36385051906 0x223444080e710fe 0x114621f8883178a)))))) (q (q (q (q (q (w 0x14141b18c130add 0x21fc1db8bab07ea 0x116462445e181ce 0xdb4505847f0d8f) (w 0x15ba3a0c0e710fe 0x221c282852f15ba 0x17ec2f083ff0e82 0x21fc1db888f111a)) (q (w 0xfd22f0c88b01ce 0x11da3dec3b718aa 0x29cc1b1898f0d8e 0x21fc2f088910f7a) (w 0x114421f888301ce 0x1b1e3a088828bc3 0x15ec2c98c111121 0x223c36385050ade))) (q (q (w 0x11441db888d087e 0x11462f080e710fe 0x123423f8bd31015 0x1b1e1d68c5a8bc3) (w 0x25d43a381a71895 0x220c273875f0ea6 0x109c3f483ff1102 0xe3c21f836d12da)) (q (w 0x1144283821718ea 0x7f23a0c0e710fe 0x282a3dec5e10006 0x25b420c8357089a) (w 0x1ef43a08b1d071e 0xdb410b852b042a 0x141c21f888f1106 0x1d06073887f08a2)))) (q (q (q (w 0xd7a3dec5fb0ca9 0x1464355801f0e3a 0x14bc208840f0bfa 0x22144458b3f1712) (w 0x2aa444380e710fa 0x2cc460247d19392 0xfec1cb80730932 0x2e1c2eb4add87ea)) (q (w 0x2e1e1ac85170a5a 0x1f445d5c88715ba 0x39c43f8aed09ce 0x1d344ab875309f2) (w 0x221c4e48aa90fb6 0x14bc60f4bc5911e 0x1d34073887f1116 0x221c4e48aa90fb6))) (q (q (w 0x11ea602c881111a 0x159422084971862 0x2adc315857b0bc6 0x320c6028bab183e) (w 0x39c43f8881178a 0x1f6c3a6868f09f2 0x2a1c4e487a71552 0x22344478887166a)) (q (w 0xfd41dc8c6e892f 0x139c3e88b871757 0x13e4073887f15da 0x272455489570ea6) (w 0x2df23e8c88f110e 0x1e3c22085e30c56 0x21fc24b84950fa2 0x1e9c55484f901ce))))) (q (q (q (q (w 0x223444788871392 0x222c2138b6c892f 0x139c276837b0a5e 0x39c43f849707fe) (w 0x2aa44ab875309f2 0x223c44389c90f4e 0x1c721bdc889111a 0x1d041bd44978d56)) (q (w 0xdee21f888308a2 0x133221fc32917bd 0x2584600445186a6 0x1d066228b1f15d6) (w 0x124c3c7c39707f1 0x110422d8af30fa3 0x2df656e836302d6 0x115c5c3c36302d5))) (q (q (w 0x1d345be88811756 0x21fc448837b0fb6 0x1fa41ff84eb01ce 0x220c4ae84e70826) (w 0x11541ab4bc59116 0xdc41b28a1502d6 0x2c045c1849897bf 0x1df43d98b7e9803)) (q (w 0x171410582450d0e 0x2c725bfc2bd0b7e 0x14445bf8c0587fe 0x28a42ed8847110a) (w 0x279c32886570eb2 0x18223aac57d0eaa 0x30025bfc7130f62 0x116c44084930f1e)))) (q (q (q (w 0x19442fc85f108ae 0x2cd43e2874d150e 0x2c7428189570fb6 0x22242be80e710fe) (w 0xffc20987e91116 0x22445e2895d09ce 0x2f16445837b1106 0x183c31f8ae3181d)) (q (w 0x1d4c3a38c089803 0x2c7e5058441163e 0x106c2108b6b06ad 0x30260d38b1d0fd2) (w 0x198c249825b01a9 0x1a245b9839308b6 0x18ec5718ac70be2 0x2c743f485030c7e))) (q (q (w 0x139c0cd83ff0826 0x39c43f895d09d6 0x2f14600860f1116 0x2dce441837b111e) (w 0x21fc4ae8c0509cd 0x1352602c88301ce 0xd441a987ab1816 0xedc0b58ab90952)) (q (w 0x309424d47ab88ae 0xd6459f816509ee 0x1f6c2fc874d15ba 0x139c1ff887b1712) (w 0x39c43f895d09d6 0xd645ac879095bb 0x140c59b855f076e 0x253c2fc85f109ee))))))) (q (q (q (q (w 0x1d4c3ab87690f76 0x222c2ed8847110a 0x31545d54757910e 0x1d5c27584e707fe) (w 0x2b7444084570c8e 0x12723abc0e710fe 0x1d5a3c8c7db0e9a 0x220c5b98bc5180a)) (q (w 0x1d04444475786f6 0x1d4c3a3888f0eaa 0x39c43f88911116 0xffc60484ec8e83) (w 0x21fc3a08755963a 0x2f1c24d474181ce 0xaf42328b7e95bb 0x2d661c583f4966f))) (q (q (w 0x124c50a83bb07f1 0x104c4b787e916e7 0x18442f84b7f87fe 0x2cdc3284b89889e) (w 0x2e1c23b4b378cae 0x2db44b98b7c970f 0x116c2278b7f09da 0x22043ed874d170e)) (q (w 0x220c073887f0f56 0x2db6448888b06f6 0x2dca5becaf31101 0x124c21083fb06ce) (w 0x2db64ae8b6c86cf 0x1ebc29982450d35 0x103c30485bf0b8a 0x194459b8465057a)))) (q (q (q (w 0x1f1c3ca87c50f3e 0x2db4444857d12ae 0x22144488741110e 0x176c441884710fa) (w 0x18263ab888b06f6 0x1d06447837b1802 0x39c43f8b1f0ea9 0x22023aac37b1106)) (q (w 0xfdc1cb84a10932 0x1d3420987e90926 0x21fc4ab87db0fae 0x1104307888b01ce) (w 0xe3c2f885f30206 0x1d5456385030716 0x18ec571852d0e82 0x223c304860f0c7e))) (q (q (w 0x16fa304c37b1106 0x255c32887950c56 0x30ea3a0c57d0faa 0xdb4505892d0882) (w 0x65a3aac0e710fe 0x146c1af801d0032 0x1aac0eb871d0402 0x103c12286070e26)) (q (w 0x16fc2e0865109ca 0x1e543e2868f1552 0x255c3ed89c90f8e 0x22445b688890afa) (w 0x1224423887d110a 0x221c29780e70906 0x220c1bd87570eaa 0x3d7c6091116))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(16,127242025229758921382625287),(25,1720455),(26,127558852821160),(37,954875282531164297),(50,126033247002113479417102347),(113,133605763907630),(115,70375053058094),(121,127242468005662085500534803),(181,1094503916161794094),(200,36572035410388215885144078),(213,63145348290971402350547985950191345693),(224,80273610948643),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(242,194621209362531),(246,127008761258150),(251,123709353361454),(252,10847144907794660253702),(254,11275657350),(259,2332724719933924086383570313297926),(267,127558852821199),(279,2170465435547780508135207559380998),(281,8892389116998885998797),(282,10994736874783114616842),(283,10994736881380184383498),(284,11544125578),(288,1013422079767216174),(336,11289920813158069854226),(337,11289920815357093109778),(339,12081062034),(340,16241819827),(341,133052988022930),(342,16241811602),(346,16309305557),(351,127243722429311588778786836),(359,12684796050),(423,14794739153262386675778),(431,1468216364308684806),(432,1468229558448218118),(435,8670902070277072625710),(445,1089994263716675630),(466,12175256455500821782538),(467,12175328513094859710474),(468,12175328519691929477130),(513,111225898334040836526432333),(543,139100905865262),(548,1522266157712302098),(549,1522279351851835410),(552,1008926176990273692),(563,76473708761179823231574216),(572,1094503917705379886),(585,932325396946477102),(587,12064621030353373036610),(615,138553499271324),(616,8707921672962785788108),(632,106390195037559123614105625),(637,194620672491619),(638,194621209395299),(639,1067481768574460076),(641,15705358563),(642,16242229475),(643,16242262243),(649,76171477315286115515269330),(658,1044962122311188519),(659,1044962122311188665),(670,7627077366491404415415201427030088),(671,13282196222757367775272),(672,13282196226605859799080),(706,1094504467595583690),(707,139103724855495),(710,1094495119531548811),(711,2515288693821595292415957181939761),(712,13429788193594314162220),(750,53199119357155448965939336),(751,114852675792885822152736819),(752,7305532216464523337774),(768,1135044011537080521),(769,4722888963654916227154),(772,8855446032073913778222),(773,13724936101522781667380),(774,13724936103172250435636),(819,28992077918),(826,14905550244087023403104),(827,14351864145614343323654),(828,2941243),(829,14499438098204019736582),(830,297135835857880420980431011864),(831,14647012050793696149510),(832,128451098641342737766514699),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,136901614207022),(837,3449143),(838,2941239),(839,3514655),(840,3547451),(841,3121523),(842,14315123789751604543522),(844,14647165183078376472610),(845,14794739135668052885538),(847,3350797),(848,3350799),(850,3481873),(851,3514641),(852,3547409),(853,14499591248083033849922),(856,3449113),(857,3416349),(858,3514653),(859,133605831123122),(860,3383583),(864,14315123807345938333762),(865,19261292638),(866,3187043),(867,1085496717980852429),(868,3252579),(869,3252563),(870,139104933011640),(874,3350827),(875,3383599),(878,20335034462),(880,11179303431549678649392),(884,13614273640482575351840),(886,16624574910307145563291670),(889,3547447),(892,3383611),(893,2580783),(897,8043483046404751335483),(900,3350845),(901,80273610948675),(902,14647165200672710262850),(903,2028448957264014187361744988487686),(904,3318091),(905,14942313105852063088706),(906,80273610948709),(907,1035908187906162790),(908,15052993570294320398402),(909,1089951383434608754),(912,3187019),(914,1080944184179867760),(916,3023183),(919,1139547610560651489),(920,3514703),(924,3187027),(925,702641815480746012),(928,316950433453541338961670774864),(929,761196308224704648),(931,3383643),(932,2842911),(934,3514715),(936,1116972981198831736),(938,1094501711634743342),(939,8855446032072168898606),(941,3023201),(942,1053922586415644778),(944,409868251980627990),(945,563003285842886688),(948,3383655),(950,2941263),(951,576512435457507354),(955,133056410894537),(956,563003285842821152),(959,3383659),(960,2973999),(962,2974043),(967,114363101986891),(968,576512435457441818),(969,1094503915759140910),(971,3121521),(973,24764219486),(974,1288108114817843226),(975,111225898279994892151955529),(977,113813010628743),(978,3039535),(979,3449203),(981,76171292811810533281488942),(983,9298240000214075949102),(986,34155622747824186221346833),(988,38690238458685894813351992),(989,3449209),(990,14020102025499160502332),(992,2951834874648943869969),(993,62871780481828375611097134),(996,15101198513),(998,28412671679812289194835982),(1000,7674777860060119392302),(1001,129758143275051),(1002,25569525854),(1004,2951834874649145196561),(1005,28723642462),(1006,132506990682320),(1007,136905573687442),(1011,1720343),(1028,684627416971264024),(1044,2842959),(1060,4722789854223926706202),(1062,80273610948662),(1064,80273610948666),(1065,5111781311226231937892173995409608),(1067,927821796849270862),(1069,981864992377716826),(1071,1008886590141939807),(1072,623996742093032377856596476104),(1073,11585118278274758623261),(1075,14094327955),(1077,1053962173263995023),(1079,8634058125577939419334),(1081,810746350761476242),(1083,1135006073687965820),(1174,16309248198),(1175,1008885488952279089),(1176,38689205319400780829245462),(1177,12322934001327489499206),(1178,196819561537603),(1179,196819561537571),(1180,113813011112078),(1181,1720391),(1182,1360113478899417105),(1183,1135039057694302232),(1184,2941231),(1185,9150621011627119288416),(1186,1288079525166710806),(1187,94017909022854),(1188,932357836364718222),(1189,123151745507355),(1190,1094503917638443206),(1191,13872496542763753201752),(1192,126458467762203),(1193,38690238422652149052342320),(1194,1589822347655954446),(1195,27717009502),(1196,4722911482202540408888),(1197,114363102503054),(1198,23690477662),(1199,4722803383716452892704),(1200,1094505017351143470),(1201,2028448957264014187371642338213922),(1202,3481959),(1203,1914086473058533414),(1204,1035907085977903119),(1205,38690090862213657397018712),(1206,9150666051479267770566),(1207,13960339591),(1208,15034073183),(1209,116562259992721),(1210,3547423),(1211,1950110317845626894),(1212,11142297321521979711530),(1213,9039999100585275711690),(1214,3023151),(1215,2482463),(1216,13288808583),(1217,10551960998558575099918),(1218,15034171487),(1219,11142315338119512449038),(1220,932354533937168400),(1221,981898531575742554),(1222,1135043461982617785),(1223,14027399318),(1224,1085484072456282312),(1225,72846340956976084891861126),(1226,1364642366287462414),(1227,1288082823433101326),(1228,12416606354),(1229,1414180314733232170),(1230,1139543212648366288),(1231,1139547611231568050),(1232,1139543212648317130),(1233,103914385932346),(1234,132506252337312),(1235,3514721),(1236,3481935),(1237,22482518110),(1238,132506252288160),(1239,2744623),(1240,10589007612394208886816),(1241,38690238400107759683215386),(1242,2842939),(1243,3416379),(1244,2580767),(1245,3121499),(1246,1134987379708313724),(1247,1008886590141939808),(1248,123709756678351),(1249,139103322120399),(1250,139103322103968),(1251,127007553347786),(1252,28186771550),(1253,16980385992),(1254,3481903),(1255,1396217593001721878),(1256,123709286916303),(1257,1414228693312036890),(1258,1292563332980850710),(1259,1292563883072208918),(1260,2547999),(1261,3122240455364105195389349438561857214248787978),(1262,24093130846),(1263,4722789847626051534862),(1264,3547439),(1265,1950085030084919310),(1266,139102919491784),(1267,3416445),(1268,1121520012542247048),(1269,1139547611231699122),(1270,1094504467595583658),(1271,3383631),(1272,2892111),(1273,3416411),(1274,114363102470286),(1275,9298172437973059895374),(1276,139104395993297),(1277,139104933011688),(1278,2744607),(1279,16645005501),(1280,136354475286653),(1281,136355549806721),(1282,1139543210836205744),(1283,136354475286582),(1284,936862535235272838),(1285,15503868111),(1286,13825204270),(1287,136354072559711),(1288,13208413754460270542886),(1289,136353267253343),(1290,80273610948654),(1291,126458870415455),(1292,8929278097140443013215),(1293,1117019166458519654),(1294,28411527860064937077555214),(1295,14295441555),(1296,132505111175335),(1297,9150670557827942449320),(1298,126454307012635),(1299,576512431497592846),(1300,3481969),(1301,129206173802669),(1302,1135039063399211180),(1303,94905289007684416478355482),(1304,136351858401432),(1305,6494024117452704669832),(1306,3383667),(1307,132506721845357),(1308,114363101986951),(1309,1035947767102824487),(1310,3039543),(1311,11179190810219624415279),(1312,16926990841658739207225358),(1313,1400645325454360590),(1314,16616688732438838669006218255830958086),(1315,2028404384168011861222355525255174),(1316,3416435),(1317,35063091961344752762634262),(1318,8707872123468460720224),(1319,132506990542897),(1320,11142315338119445266446),(1321,936862532081139847),(1322,13651153631026661179442),(1323,72846451646445526441164846),(1324,136347495784491),(1325,1085484072456282316),(1326,11275657367),(1327,15906201738),(1328,3121467),(1329,114852675792889122835538027),(1330,1058466322848465038),(1331,129207784038539),(1332,1661854653933207566),(1333,111225898279992692725637137),(1334,1139543212648317098),(1335,129207650312287),(1336,15033163830),(1337,16980336840),(1338,115462009725075),(1339,12507342870528068485154),(1340,15033163822),(1341,128657893703775),(1342,3481963),(1343,2974011),(1344,31133455732197912253710374),(1345,11585073225236054728730),(1346,13355929156954310008879),(1347,3416427),(1348,2974007),(1349,6235720152578331345032),(1350,132505111470256),(1351,1950091627960090666),(1352,1085497268072218825),(1353,1661854653933240334),(1354,9335137998015014060238),(1355,9298086821201158496334),(1356,123709756661920),(1357,1058466323049865370),(1358,14020102025498623565884),(1359,13893181590),(1360,14161641672),(1361,13893206166),(1362,133605361270938),(1363,111225898334040836727767088),(1364,3449191),(1365,127007486197902),(1366,114363102093451),(1367,15101288648),(1368,114363102478537),(1369,14094131347),(1370,120409812025491),(1371,9150670557827942711496),(1372,115462614106247),(1373,1135044011537268948),(1374,10403102867),(1375,31435871654542306642804758),(1376,1558297154224209979),(1377,106696890636069211388870736),(1378,16711614569),(1379,1121530463741853896),(1380,1085491219147604166),(1381,1558298803491651610),(1382,6383294111765882896523),(1383,1745046),(1384,132506252378321),(1385,128107333427404),(1386,15101173920),(1387,136905573728361),(1388,106389641527148872540094481),(1389,16309248150),(1390,1558327940751253530),(1391,1058466322915647686),(1392,136905573867689),(1393,16712106153),(1394,9664118799),(1395,120410617782426),(1396,11326598117525976858630),(1397,1121529913650503881),(1398,576514084926324768),(1399,133055538430023),(1400,4722848419712927940687),(1401,563003285842837578),(1402,2028466290842674116885172300431366),(1403,127007620407462),(1404,1099011915513651410),(1405,28411823044005510519111694),(1406,138554371817644),(1407,132506990739625),(1408,13356005721448725102666),(1409,109412682498185),(1410,109413823348873),(1411,1121528813870252208),(1412,10552186180188875522070),(1413,12765628835850292420637),(1414,1135039612953886928),(1415,10551960980964577091606),(1416,7785453852792479875210),(1417,702645114417455128),(1418,515043509127709532471063355532),(1419,936862535235461264),(1420,900821639964467334),(1421,262466865186225991416331452422),(1422,127007553347630),(1424,134156727762995),(1425,133604756594739),(1426,1292563883072307222),(1427,14698479773),(1428,1067482312961105966),(1429,126457931743432),(1430,111225898279994892219064399),(1431,871548476862227118711013711904),(1432,680119416545198113),(1433,4722789871266356789270),(1434,27918336094),(1435,517250467903357363642553964614383215116354),(1436,576529479565672542),(1437,576512431497625622),(1438,23287824478),(1439,594280736814521845436060844078),(1440,10551960991959693344785),(1441,2150183031385254387290908018622491),(1442,139103322103961),(1443,28455207006),(1444,4722875449008146071632),(1445,15101198489),(1446,1090000867968205002),(1447,4722789853673566847002),(1448,6107283483),(1449,4722789852024635015190),(1450,9298244509318241714380),(1451,4722929492203003142173),(1452,1049453076279804105),(1453,114363102478471),(1454,8966180598543021719758),(1455,1139543762135687386),(1456,1139543212648186057),(1457,1085491219147604103),(1458,1950088878576943126),(1459,13208413754460270772294),(1460,1896072624640639046),(1461,133606166667471),(1463,136904701657257),(1464,4722875442960160981071),(1465,71032066680219524133863470),(1466,136905574195431),(1467,1135039063265132746),(1468,15503376519),(1469,1062978718568915083),(1470,8043343419422603296814),(1471,71032029511993654281642030),(1472,10551960978765553811481),(1473,134156726853715),(1474,9298276039463033012434),(1475,1094503916161851438),(1476,136905506963669),(1477,14630510638),(1478,12323321309246243069966),(1479,50030866309147),(1480,316950432973840415854866948125),(1481,1121529914053157077),(1482,132506990543009),(1483,132506722107553),(1484,15101198481),(1485,8560329696078256980112),(1486,98967590600750),(1487,134156727500883),(1488,134156726722611),(1489,127006881423399),(1490,1715904447336759322),(1491,34155622747824185818685457),(1492,9298280541963685781712),(1494,576529479565557820),(1495,12766434980183591354394),(1496,1612416766616059942),(1497,76171182140359338062610634),(1498,2150183031385254387290908018622474),(1499,1622039),(1500,13318999627365622546498),(1501,914310998302703662),(1502,316946806196395084415894945824),(1503,1139547611030405333),(1504,5132051339918259620950751416254652),(1505,20771479616325677961960456857401491490),(1507,1228883),(1508,1121529913650512103),(1509,2535585955078608774564450685657113),(1510,1558297154224275485),(1511,115458788417671),(1512,132506990542953),(1513,84122774093870),(1514,1765467133854670854),(1515,1622099),(1516,680007),(1517,14228791496),(1518,132506990542993),(1519,601709892007925292405208727598),(1520,282280555201983913344918634514),(1521,76473524271197995838799918),(1522,1558361483170791515),(1523,1139544862318100653),(1524,139104530219221),(1525,16980181149),(1526,1139520663397449761),(1527,1139544861915447469),(1528,213862662848611),(1529,138553499271369),(1530,1089990970819879113),(1531,16309198998),(1532,1139544311555596466),(1533,133055538405577),(1534,15503794326),(1535,134704336044232),(1537,8597011493599558443158),(1539,13466573562360965169186),(1542,13208386729564038815814),(1546,931042135440921994812029796393),(1547,9298244509318174605513),(1548,679959),(1549,133055538430150),(1550,1135041812513849533),(1552,132506655146185),(1553,1666447868389384242),(1554,134156727894099),(1555,132506990485680),(1556,132506722107537),(1557,111838108835827811588194388),(1558,1085496717980950733),(1559,851274898848587915),(1561,1228871),(1562,1085470876638642321),(1563,886427939908814074414440972334),(1564,128108608643282),(1566,1139531108757913633),(1567,15503868105),(1568,1089994819513163936),(1569,64079857652130375701569672),(1571,5132048865549338324706838818947273),(1574,136904768422005),(1575,576514084926259232),(1576,126457663258707),(1577,136903493353653),(1578,139102919450823),(1579,120410281820243),(1580,16443343048),(1582,1121528814004502732),(1583,9298280542513911201996),(1584,1135044011738677480),(1585,1135044011537342695),(1586,623997044361407792909817381064),(1587,9298280542513911201993),(1588,1135044011537342665),(1589,126457663291592),(1590,139102919475407),(1592,16712007833),(1593,136904768323630),(1595,16712007849),(1596,16711360617),(1597,6789163015433339715729),(1598,1288112516153196576),(1599,9335174032305966874670),(1600,9335137998015416770772),(1601,133055538389193),(1602,936862535503929483),(1603,1058470171206344843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209581,get4 s2209581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c24c83c71685 0x1f6c3ca874d0b7e 0xeb44a447c792ae 0xd9c24983570faf) (w 0x22045bf87c686cf 0x2e1c220845708b6 0x21fc43e88850abe 0x2fb23e3c52f01ce)) (q (w 0xd7a4a4c47706c6 0x158459f8519003e 0x1c744a484410932 0x13b42df857f0d56) (w 0x221c297887d110a 0x255c3ca87531116 0x272455487db0e9a 0x29a00fc0e710fe))) (q (q (w 0x15428d819703ea 0x4645e9835910f2 0x1262053c47b08ee 0x29c220845b0fa2) (w 0x103c3f487190d42 0x7c1ff84e50826 0x2224297887d110a 0x122424188870f8e)) (q (w 0x1f6c3a6868f1116 0x123440589c91552 0x7e3aa80e710fe 0x2202053cc551259) (w 0x18243d780a7003e 0x220c073887f0eae 0xeb41fa401f86f6 0x7d620c8a5a814f)))) (q (q (q (w 0x2dd450585eb042d 0x153c5aa46098a86 0x1f0a350c357083e 0xd5c2ba841912de) (w 0x2e1c22d844f12c2 0x1d5e20f8ab08eab 0x1d1c24c83970eaa 0x1fa40d384eb0ea6)) (q (w 0x1104227845b06ce 0x220c3d58b871102 0x1eae22d847a86cf 0x1ebe05484931662) (w 0xebc59887ab1429 0x1a843e1c7af07f2 0x25bc0d38b890fd2 0x255c3a984e707fe))) (q (q (w 0x18241b3850315da 0x21fc00f837b1106 0x150c5e4436781ce 0x190c3098a568f8f) (w 0xeec3aa47d18c76 0x25bc3e88a150a9e 0x113c0fa8b8708b6 0x115c5be4949970e)) (q (w 0x145c23d85610882 0xfd41fc835918fa 0x37c2308be094af 0xebc4408a150932) (w 0x14b452b83970756 0xdfc59b857b0ba2 0x176c43e888509da 0x255c3e2875312de))))) (q (q (q (q (w 0x2aa43ed874d0d1e 0x222430488871392 0x39c43f888f1292 0x1f0c3f440df8786) (w 0x21fc4b780df034e 0x2e2435040df81ce 0x140c44880df0f87 0x21fc44786091292)) (q (w 0x10643e140df81ce 0x18244a4850301be 0xd9c44780e710fe 0x7c447837b1106) (w 0xd9e235816a81bf 0xd9c304c5030569 0x153c5ba841906ae 0x198a1b3c60f0c76))) (q (q (w 0x16745ce85d504a6 0x2fa42f983570582 0x2b8c31f89490a06 0x183c31d854f16ea) (w 0xdec44780df06ce 0x37e073887f003e 0x94e50a802d0a55 0xdb44e3886b07f5)) (q (w 0x2c7422781f486cf 0xd8c43747c39416 0x1e4a443c35110d7 0xfd23aac755075a) (w 0xd8c4b783fb1776 0x2e1c22d8755083e 0x1541e1870e8eab 0x28541ab801b0242)))) (q (q (q (w 0x40c22782df05c2 0x17cc2f88879051e 0x15ec32885f90c5e 0x211c43e8885156e) (w 0x279c4e4868b0c52 0x120c1ff896f166a 0x140c27584ed0912 0x1f0c3aa89570ea6)) (q (w 0x214a00dc0e710fe 0x18be55b83f907a2 0x69c3f484270f5e 0x1d543e186290036) (w 0x6e44880e710fe 0x107c1b1892d10dd 0x21fc3aa801b06a2 0x94c1fd401b81ce))) (q (q (w 0x321c1ab8bdf08aa 0x5ae0b585010d8e 0x2bfa129c2c3054d 0x1d240cc44558a8e) (w 0xdec00d88828d8f 0x1e7200dc0df003e 0x120422b888116a2 0x13ac3af897518fa)) (q (w 0xfec1fa80730bc2 0xd5a3aac0e710fe 0x1e762ce850317d2 0x1d541b68ab712c2) (w 0x1d5631480e710fe 0x113c5f48a0b0a05 0x1d5420c83570f26 0x2ada3aac0e710fe)))))) (q (q (q (q (q (w 0x29d20b5c59302d6 0x1e4e1fd849308b6 0x1e4c1b6879d156d 0x202c3f4842702d6) (w 0x18a43aa81a5034e 0x11fa0b5c0e710fe 0x13ac3af897518fa 0xfec1fa80730bc2)) (q (w 0x21fc0b5841f06c6 0x164c61345e181ce 0x30f4437828b0eab 0x1fa41b1841f06a2) (w 0x6c0b585e1034e 0x39c43f801f01be 0x2a8200dc37b1106 0x152431d401f879e))) (q (q (w 0x5ae2968b5481bf 0x282a118c2310ad5 0xdee1b6847f01fa 0x28e22f0c2110a51) (w 0x2972249cb730926 0x1e4e290847f042a 0x18c23cec36d0a56 0xf5c1ab47af8f6e)) (q (w 0x1d6e3ad85c68f87 0x7dc423c9d109e9 0x6c0da80e710fe 0xd8c22d847690a7) (w 0x25260938146910b 0x28224b0c323030d 0x90450ac36312de 0x6c0fb89d10986)))) (q (q (q (w 0x214e42980e710fe 0x30dc447852d1575 0x279c2b7888914c6 0x222c4e48b351552) (w 0x176c28283db1122 0x214c26983cf138e 0x21fc00d81f713a2 0x176c5a64a3981ce)) (q (w 0x6c0fb89d1138e 0x30da52bc0e710fe 0x14b452b888913ba 0xf3c1ed8a390ba2) (w 0x7dc4e8885309a6 0x277600d80e710fe 0x11da4dac9b50615 0x28e61b183f50942))) (q (q (w 0x39c43f81f713a2 0x90600d84ad0482 0x7dc26949dd93ba 0x2234071835110a6) (w 0x906120801b13ba 0xd442a787d10d41 0x1f461b184768d43 0x320c4e5485388ae)) (q (w 0x90400d80e710fe 0x22142498a1493bb 0x7dc4e889dd01c6 0x21ac00d80e710fe) (w 0x27444ee80e306a2 0x6c073887f03ee 0x11045c7849a81cf 0x39a0fbc36308ee))))) (q (q (q (q (w 0x6e00d8241095e 0x1912073c61d0c7d 0xa1c3448b9d0c3a 0x9062e885d70b3e) (w 0x1754331828118fd 0x1a2431f4493887e 0x124c4eec65b0b3e 0x223c120c2410aa2)) (q (w 0x2244339888b0ce2 0x47c3b044938cda 0xf5462c8662942b 0x17242a8843f14af) (w 0x18743314a5b871e 0x2bfc140843f173a 0x167c639443f8ba6 0x223c2498a5b087e))) (q (q (w 0x2244339888b0ce2 0x2caa53ac8830cda 0xf6c6354aa188d6 0x150c2a787c90baa) (w 0x19a4447866b1116 0x187c2694b1d8036 0x13d432283db036e 0xa041438689173a)) (q (w 0x29d458e85d10bae 0x19a4447866b1116 0x2a8258ec01b1122 0x19a44478ad10a86) (w 0x222c53a8b1d085e 0x2c7e00d88910cd6 0x223c598c4710c75 0x2b4458f801b0cd2)))) (q (q (q (w 0x2244335888b163a 0x2e9a58ec01b14ea 0x202c41587e902b2 0x2c7e0de81b7037e) (w 0x126c220847915dd 0x11e653a8881097a 0x11e459fc3390c85 0x2d043ec86bb13e6)) (q (w 0xe7c0ac840d1112 0x6fc58f882b0fd2 0x220427a819b036e 0x223c58e8a7510fe) (w 0x2bea23cc01b0cde 0x223414d8b1f823e 0xb9c405860f10f2 0x18ec04c819f10f6))) (q (q (w 0x20ac5a1c64318e2 0xe3c21887e9098a 0x19bc44784791396 0x6c53a887f1116) (w 0x196c31d4479963a 0x272c2a785d1169b 0x198a5b6ca7516a3 0xcf45f14b738c2e)) (q (w 0x311c2ea85530496 0x22245948c810aea 0x27cc24e8b0b072e 0x1fa40ac8b410d76) (w 0x12f44e584c11056 0x13d40cd81b7037e 0x21fc4408b6d111e 0x11e458e801b14ea))))))) (q (q (q (q (q (q (w 0x22263988786867b 0x2c7423c89f90679 0xc2a19ec01b14ea 0x167c34444798d22) (w 0x186c52d843f0c8a 0x90420c841f06ae 0x19b4447888b1122 0xcf400d86710ce6)) (q (w 0x10fe19f86428483 0x220443d8bcb10f1 0x20ac0de880b0336 0x222c21184f5036e) (w 0x6c448833d0cd6 0x1a82322c2411106 0x191444680e306a6 0x19a4445888f0846))) (q (q (w 0xcf400d88910cd6 0x7da322c2411106 0x21e408f81930e92 0x22040de880b02b2) (w 0x272c19e89c50336 0x90444184c51056 0x153c59f41f78c8a 0x19ac334888b111e)) (q (w 0x12ac256889106ae 0x124c44184f5095e 0x2b42120c1f70036 0x220c445833d8956) (w 0x6c448866d0cd6 0x21fa322c24103ee 0x12ec4158a5b1686 0x191453984330fd2)))) (q (q (q (w 0x19cc445824103ee 0x191425788830036 0x12bc448424183ee 0x223c33886691106) (w 0x7dc00d82410c8b 0x224420f8a728483 0x19cc33684931116 0x222c3508c668927)) (q (w 0x12b444883570cd6 0x124c44184af0956 0x191424988831382 0x6e00d81f70482) (w 0x14620fbc2570cc5 0x18145e1424189ee 0x56c24d44938c0e 0xc407e81ca8c8b))) (q (q (w 0x1a861b7847e8d13 0x11fa3f4c5751141 0x15e2415c9ef171a 0xc6432b487b8a02) (w 0x14e429d8bc290ff 0x5740b08684911f 0x57c0b186829123 0x130c25f835694b7)) (q (w 0x28162168a0494eb 0x2c0c58282210c85 0x34005884c963b 0xeb44e34b29800e) (w 0x2db62ca85d49687 0x2ca25bec3cd0781 0x2c525bfc3270646 0x2e1e06e82210726))))) (q (q (q (q (w 0x2e2605580a91099 0x2e362c285011765 0x2c02315c62b0ca1 0x2ab44264b839706) (w 0xbe45944b8f81f2 0x137c0ca4bab85ea 0x88c5d24bb382b2 0x140c2fc85750caa)) (q (w 0x261422c8ab29777 0x15bc4c787c29567 0x2b41fc4bc595be 0x2f2e07c885e9793) (w 0xc645178a611539 0xdbc05583fa97a7 0x2f8e630863a97bf 0x2aea5f6c29b0bc9))) (q (q (w 0xf5c6434c0198ca 0xdbc1b1885f06ae 0x301653789710ade 0xf5c516875706ad) (w 0x15e41288c0515be 0x115c22685050ade 0x29bc4c2897108b2 0xac038885e9813)) (q (w 0x15e46028bc507fa 0x116422b844d0a0a 0x26144b88a6f18da 0xadc34c8722978b) (w 0x7ac2bf8581074a 0x159c2b585e30bd2 0x27843bf8a3504ce 0x263a15bc7a10f2a)))) (q (q (q (w 0x15ec2e2457f8232 0x178c51e82e28b03 0x190c2fc82e70eff 0x1e542c04a3d8c76) (w 0x11fa2c0c6d70aea 0x9aa36bc4770d12 0x282c4b845818b02 0x17d418c8bba980b)) (q (w 0x217c07f88b10bee 0xf545938aad106e 0xf6c53981511202 0x136c33283ab15ce) (w 0x11dc1b1836f180a 0x26ca07fc98512e2 0x1d42ba88b10af6 0x20dc07c828f10be))) (q (q (w 0x12d423d85f502a2 0x2f142388aa51202 0xdbc602866514de 0xd8c07f8357130a) (w 0x182426d897108ee 0xd8c60280ff06ae 0x147207fc97108ee 0x20da346c2e30d1a)) (q (w 0x26ce25a86550632 0x2eee0ab84b5106d 0x1a442b3864f0615 0x193e3b58a870ee6) (w 0x145c327822d14f1 0x2f8a327ca170a5a 0x11dc1b18a7301fe 0x26ca605c98512e2)))))) (q (q (q (q (q (w 0x193c28b876b13ce 0x19945dd8c0b0a5a 0x3fc50c8a7b06b2 0x29cc4808c05142e) (w 0x26144b8847706c6 0x14dc53b464f89b6 0x145c6158229052a 0x1da451a830b0612)) (q (w 0x1f3c3e283190d22 0x199425a89b3106e 0x217447a8985092a 0x23fc2fd845f09b6) (w 0x24044588bbb0c9e 0x261453d8a1914e6 0xd8c1ac8c05142e 0x3fc47e897108ee))) (q (q (w 0x1d45e5422989b6 0x29bc2bc84a908f6 0x11dc1b789850452 0x301407f850512e2) (w 0x2ab4559885e81ff 0xeac254836f07aa 0x11dc1b180ff06ae 0x9aa07fc98512e2)) (q (w 0x1d5c4c842298dc2 0x8b4549453787ea 0x24bc526464f954e 0x1dcc4f0826b04de) (w 0x29e41ed81f10a3a 0xd8c04a80a906ae 0xfd41fc885f06b2 0x113422c84db16b6)))) (q (q (q (w 0x12844b889c7142e 0x3022370c98501fe 0x1b845384991978a 0x285c22b89911432) (w 0x3fc2508971138e 0x79c2c046e1930a 0xffc2908af70a0e 0x8b44584581871e)) (q (w 0x23d424a83e1056e 0x15447e844110ba 0x286453d845910be 0x251c2c08a171322) (w 0x1fd404b898f0056 0x23ec53c8421125e 0xd5c4b88363083e 0x1284370844d07aa))) (q (q (w 0x136c4c280ff08ae 0x7c451e42b78cca 0xadc2e3894314e2 0x160450b89911432) (w 0x1104332802b128e 0xffc250845711fa 0x263c08c838f06c6 0x25c20f88fb125e)) (q (w 0xd5c21087f514f2 0x261407f844d07aa 0xff426d89710dc2 0xf541ab83630942) (w 0x1b844c280ff089a 0x3ec0e740ff92e2 0x12a42358bda856f 0x17c416382a68b03))))) (q (q (q (q (w 0x2df41fd46e18bee 0x25c622b85f690bf 0x115c2f882c70bed 0x264611f8a46930b) (w 0x115c4c282a70bed 0x14ac10a81fc930b 0xdb423f49b38a42 0x286637d830a942f)) (q (w 0x28f6458822d11f1 0xc1a526c38f0c85 0x297c2b746fb8df6 0x1e042b44a5f8af2) (w 0xa6c4284a6f84d2 0x29de1b6852a94e3 0x160253cc3590a39 0x29ee1fe83f90712))) (q (q (w 0x26ca549c36906ad 0x7ac5234ab386da 0xf6c26641eb83e6 0x13e42f14b7d8cc6) (w 0x2f1613c87ec9777 0xd7a5e5c57b0ae9 0x179a24bc343092e 0x27841334bdb9492)) (q (w 0x302614d82de980b 0x302e1a48509148d 0x11fa607c36d0a51 0x7c427d4c118716) (w 0x307e543876a9827 0x15da615c65f1839 0x9b2618c3b107b6 0xbc29546fb8df6)))) (q (q (q (w 0x40c23d402d805a 0xd444c7886a986f 0x30f60f888f69877 0x107c5aa838b07f5) (w 0xa441898306988b 0x312e25f89d09893 0x1cdc20a4c5589ea 0x1fc5234c5b8d56)) (q (w 0x13e42f24a4780fa 0x31962a785d098c3 0x17cc2f881030fbd 0x15e2633c60f0fbf) (w 0x1fc2637c57107a2 0x6a639c0a5012e 0x10342e34a0d941a 0x31f60528a2698eb))) (q (q (w 0x20ca61ecc3d1135 0x20fa63fc8ad02ae 0x15c2644c8b902ae 0x10241f44c8b8b2e) (w 0x2cb63398b2c991b 0x199a320c38f0c81 0x1c38d4a8f951e 0x1c4284c8f8016)) (q (w 0x20ac3a94c918016 0x32460068c909057 0x128e251846b08b9 0x324e2f986b71319) (w 0x174c2eb83d70b4d 0x325e280852a992b 0x188a64cc5010a45 0x1140a3462388e2)))))))) (q (q (q (q (q (q (q (w 0x102c20988dc808b 0x32762cb8a229937 0x1236478848d1029 0x175a64fcc110ab5) (w 0x1d9c0f24ca195a2 0xe7c1f34ca38d0e 0xbdc17d800687cf 0x2a5e54b88de994b)) (q (w 0x198a653cad509a5 0x13e444f4ca98c1e 0x36c1ec80929957 0xf6c2d243d981a6) (w 0x2e7e2fc8b9e8b4b 0x32b61a8835309a5 0x4aa2d2c5a50cc5 0xd5a657c47b0066))) (q (q (w 0x13d2215c42b0862 0x4c01e4cb187fe 0xd4421e4013870a 0x102427643858876) (w 0x10f629785c08877 0x6e4659c049028d 0xd4c5688c16996b 0x84c1088340982f)) (q (w 0x32e62a185d2996f 0x31da65dc7a70bd1 0x164c3314c778aa2 0x32fe17b863e997b) (w 0x2a1c2b34cc18c3a 0x1272661c22d166a 0x10cc1ab4cc5873e 0x306c0028374998f)))) (q (q (q (w 0x15f45a44cc988ba 0x14043ef4b498cd6 0x333611685669997 0x319a433c10310cd) (w 0x15141ab4ccf8a02 0x15241ab4cd18b2a 0xec01c896299a7 0x33561db83f88077)) (q (w 0x280448086711255 0x13e44b38b4699af 0x1e460ad879092cf 0xaaa66cc38f0ab9) (w 0xaae16385ef0206 0x17be1a983550871 0x11ea66dc39f123d 0xe2c59542ab8556))) (q (q (w 0xe440284cdd88ee 0x171c44785c499bf 0x10c094814c99c3 0x108c21a8c7299c7) (w 0x31161a88c4499cb 0x2e02673c5511929 0x343ae4b81833a 0xbec17b8ca50016)) (q (w 0x11dc1c5864299d3 0x145628a826a99d7 0x2e3a676c0cd029d 0x5240a7802501a2) (w 0x33be1a08ced030e 0x33c614382811651 0x35444b83d307f1 0x21e404a80a515ca))))) (q (q (q (q (w 0xa1458183fa87a7 0x29457283d3112e 0xf4e43c833b012a 0x225a679c1571059) (w 0x21e40528ae50836 0x88c11687e88837 0x171c3d089e104d2 0xf341eb889b0ce6)) (q (w 0x21e420d83ff15aa 0xe3c2e788a318b2 0x18fc449833b04de 0x106e19b86430a5a) (w 0x22842b88c870471 0x1704204857d112e 0x14144ab87950b8e 0x187430988a90b52))) (q (q (w 0x173e45186731652 0x69c20986e90b8d 0x173c374c27f0fd6 0x19cc23883570a92) (w 0x14b431f826f1146 0x3fc19b86430436 0xcec20d84f51136 0x153c30f83568b9f)) (q (w 0x190c31f85cf19e2 0x5740f545cf866e 0x9ac0ca822b044a 0x1f6c4e6868f04d2) (w 0x69c454866d168e 0x1fac157861d113e 0xa2c678854315ca 0x9bc44e884b112a)))) (q (q (q (w 0x2c9c416461f90f2 0x6544c181571132 0x464587882c8fd3 0xf4c44b814919de) (w 0x21e419987e9014a 0xa3416985cf06a2 0x226c30f821b03c6 0xcec20d84f501fe)) (q (w 0x224c19b863f0c86 0x225c5a188a087a7 0x171c2e084090afa 0x2d0e33986bf1452) (w 0x225c0a880a50331 0x52467781870232 0x694416880d011a 0x22a45a183d30342))) (q (q (w 0x78c30e82d3051a 0x1564296833304de 0x228c10d85cf06a2 0x13d407f889b0c3e) (w 0x18fc321833b0836 0xf4e43c8893066e 0x19cc1e986e91651 0x3fc44d861f1146)) (q (w 0x14b410d841b09ea 0xcec137863f0c86 0x313a1e9c893066e 0x106e33787eb0826) (w 0x173e13f82851651 0x173c678841b1145 0x2264258882c8837 0x1b0c0ca898302ae)))))) (q (q (q (q (q (w 0x19bc449841b1136 0xf4c4538cf11146 0x53220dc5cf15ca 0x13d40cc83910232) (w 0x12fc44c835702ca 0x1f6c34784b10986 0x67c44d880d105a 0xcec20d81a70346)) (q (w 0x228c3378893066e 0x2b941e988a719e2 0x226220dc5cf0fd6 0x138426f88971532) (w 0x94028461f81fe 0x53c0a480d10dd3 0x32b426984731687 0x10ac1464cf587aa))) (q (q (w 0x1d345d74cf795a2 0x2034380819d0d1e 0x226467a81570612 0x12ac416828f0632) (w 0x12f425f82d51152 0x1f2467b847108e6 0x7844498333066e 0xcec30f841b03c6)) (q (w 0xa2c67088a28f93 0x25d451487e915ca 0x694278875f0eb2 0x9bc44e884b112a) (w 0x1d645a1880c8eb3 0xffc1a9845f08e6 0x1fa6088814e8eb3 0x10845a1c0a5112d)))) (q (q (q (w 0x25d42bf8b09032e 0x20340d284f10ebe 0xd5c26a83910fd2 0x21e419b88a90eb2) (w 0xabc0f088a71126 0x226c19d861f0836 0xffc1e987c9140e 0x12ec41644d587aa)) (q (w 0x5940ab889909e3 0x20343f4882c8eb3 0x15fc49881a50342 0x2c261ff861f0722) (w 0x20b445181a11779 0x295c5f5857b0b9a 0xffc26a87591612 0x224c199833704de))) (q (q (w 0x226c19d861f0836 0x13561e987c9140e 0x11ec44b801f07f1 0x65408c8095014a) (w 0xa2c3f547598326 0x13b421d840b1146 0x21e436187589613 0x1f24503833b0c3e)) (q (w 0x2e223acc4d507a6 0x11dc23f8a0901fa 0x225c1b1896f07f6 0x226c19d861f1612) (w 0x13541e987c9140e 0x2944fa88969613 0x1d7c4ba8195012a 0x187c43c87591612))))) (q (q (q (q (w 0x2c2226ac4d50676 0x22644168b2712ba 0x224c26a816502ae 0x1f24503833b0c3e) (w 0x1b0c0cc44d587a6 0x5440a481190eb3 0x33b444b8187014a 0x2034416811119de)) (q (w 0x69c0d281a10fd6 0x1f2444d8a0709aa 0xf4c43c8333066e 0xf4e19d861f0836) (w 0x18fa20dcb5b1791 0x95c27f44d588e2 0x187e2388c2a89ff 0x4a080c1010945))) (q (q (w 0x137c5604013840a 0x128e3358aa6840b 0x1ef23e4c00d10e5 0x19ac54e47bd8cd2) (w 0x257626e8b0a90e7 0x2d0254ec4df1799 0x137c4c14aa789c2 0x2b060e48c0a9307)) (q (w 0x2f8221dc6730875 0xd145da4b09868e 0x2d063358bd29617 0x339a5adc1df1939) (w 0x19bc4b54b8983be 0x2dc63398b7092d7 0x30523dac4e10f69 0x14345e14baf8cde)))) (q (q (q (w 0x223e285888e976b 0x7aa249c50d0925 0x19ac56141eb8386 0x2bc00180b09587) (w 0x2c6339879e815f 0x3232201c66b0805 0x136421d479f89b2 0x298e3378a628877)) (q (w 0x2bc25b8c4d916e1 0x13845d34af189ba 0x2ef61a88c46974f 0x2112327c66b0c9d) (w 0x17ca5e1c9010342 0x2f3a5e6c6b70c4e 0x13e428c4bcf8056 0x2f861db8a7a97a7))) (q (q (w 0x302e471840b1005 0x2e422d3c3510b4d 0x169c2ad4b91873e 0x1db63b683ea8b4f) (w 0x305629181ed0ab9 0x15c42b780790471 0x1a545f885669857 0x1fd420688d497e3)) (q (w 0x323618c87bc988f 0x32762b88c6f0b51 0x3386489852f124d 0x1c005800d0ea1) (w 0x339e1cf856a8ea3 0x14a676c9bb0ca9 0x1e142b540538726 0x2c00681d08f0b))))))) (q (q (q (q (q (q (w 0x340e54cef800e 0x189623686248397 0x2d62600c4711801 0x18ca5acc559071e) (w 0x115c0194cf58a5e 0x5540a9868499f3 0x18403e817699f7 0x21cc3cb84a299fb)) (q (w 0x1e5e30d863e8947 0x33fe64e82570ae1 0x1ef22d3c5a71929 0x1952680c6690faa) (w 0x1f145cfc49b173e 0x340e3ed89570e9a 0x341617d854b0c85 0xb82683c2fb0c79))) (q (q (w 0xbdc6774d098536 0x341e31e8d071a17 0x34363ed873107d9 0x343e03a80791549) (w 0x12b42558a3906ad 0x2052688c0ff1473 0x34466888d1389be 0x3fc68889c11a25)) (q (w 0x345627088129a23 0x344044d119a22 0x1d7268bc0070016 0x3466006800b000e) (w 0x346e00680070399 0x34005800710ad 0x23640f888969a3b 0xf1c23184969a3f)))) (q (q (q (w 0x19742e94d2186fa 0x15443214d238c7a 0x167452b85d49a4b 0x34a630d83571a4f) (w 0x198c2ce879706ad 0x34a6321854f1a52 0x34ae33185cb0c79 0x20d2696c94104d5)) (q (w 0x6544c18d2f82ae 0x34ae6958d289a63 0x99a699c5430069 0x7c43d2c5e50f4a) (w 0xa6c699871709f2 0x8b4677826f07a6 0x34644288281173a 0x1c64781cd14da))) (q (q (w 0x1874677800d0016 0x349469585f90c1e 0x3132694cd290502 0x1464695c5e50a5a) (w 0x13e40f889650f4e 0xc1c38b86ff0dfa 0x2e7414d822d1a66 0x32441878a6d1a32)) (q (w 0x1f244f58c8f039a 0x34005800719de 0x2ca469483250652 0x34d669483250652) (w 0x179469bc7a70d79 0x8b40ab883c9a73 0x1aec4db83070612 0xe7c4724d3b9a62))))) (q (q (q (q (w 0x5946974d3d91aa 0xa1c2a88d229a5f 0x198a691cd291a6a 0x2a2416f4d298c72) (w 0x1d82544c1f1199a 0x106c66e4d35873e 0x24c19c82fd170e 0x29cc5f5846b0782)) (q (w 0x153c2a185c906ae 0x2c2c9859d0b96 0x348c17b82fb0b3e 0xa6c27c8a889a7f) (w 0xd438b8c911513 0x27ac38d8d3f13ba 0x1f2400680071a32 0x167c5948cef0016))) (q (q (w 0xbdc173857b0b26 0x2ee24eecd2305f6 0x82c2a083c708c6 0x15ac2f485e506fa) (w 0x2a2413385190a3a 0x25944e684f9045a 0x1bac52486ef14fa 0x2ee60f8829b05be)) (q (w 0x32445dc8a6d19d1 0x1c2c38b89eb191e 0x16ac0e781cd0e2a 0x33bc59482e70c52) (w 0x1c69182f705f6 0x2c69182fb05ee 0x3469182f705f6 0x34cc69182fb05ee)))) (q (q (q (w 0x348c17b82fb19de 0x348c17d82f7173a 0xd5c23580328e17 0x174c31c8be6973b) (w 0x1c2c19482811a46 0x7c455f470b93ba 0x224c11688a093bb 0x3400389be957f)) (q (w 0x5644174be78016 0x68c0d287f499d3 0x9a44bf89829a47 0x3506005800e9a7f) (w 0x2c00680070e2d 0x323e0068c8e9a87 0x47c04b81f11439 0x351640787ed116a))) (q (q (w 0x26be13489af07d1 0x34fa6a3c3970ad1 0x30143334d3f812e 0x34fa6a4c1f1180b) (w 0x175a69fc22d034e 0xe2c4964d4b884e 0x353e1c4892c9a9b 0x3ec0e783b919b9)) (q (w 0x33e449685f50a3e 0x35341ab8471056a 0x115c5738adb154a 0x10ec05289549aa3) (w 0x1f3627087cc92ab 0x26426a9c66b168d 0x2646135826700b6 0x11ea6aac1571701)))))) (q (q (q (q (q (w 0xf7c2d442b7856e 0x80c15d81d687bf 0x29446a4d578a1e 0x2a763a48a9c9ab3) (w 0x356e0c3808d0995 0x357631081f51339 0x261c45081f1121d 0x15f46664d5f84d6)) (q (w 0x358e00482a69ac3 0x1aba4dac9b50939 0x25c0ca46af8d72 0xb445e64d6582ca) (w 0x2cbe2448b2e9acf 0x328a6b4c76503c9 0x139a651c5fb0c0e 0xbac343462b8c56))) (q (q (w 0x7c428c4d6b85de 0x2541fd4d6d8a5e 0x1e3e04a878e9adf 0x1c626b8ca7d0acd) (w 0xee43444d739ad6 0x2a41dc83f89aeb 0x35e60b086769aef 0x18f25b1c3b716c5)) (q (w 0x35c46a94d7b8a86 0x147c1fd4d7d8afa 0x17526bfc4230bae 0x11e43334d81886a) (w 0x28de2968a3688f3 0x360e2ca83ad0ae9 0x36162ca83b10ae9 0x10aa6c3c42509e9)))) (q (q (q (w 0xb926c4c4f5097e 0x126a6c5c11903ce 0x33b622085f919da 0x2e7e4f389f3173d) (w 0x363618589b90331 0x13d265fc613197d 0x48c33b4d8f8856 0x541bf870e9b23)) (q (w 0xf2c02b846901c2 0x64c27584ed0caa 0x1f140bb8175032a 0x1be435a868f134e) (w 0xc640ab83090e02 0x24c202bc66d09b6 0x38633684db02ca 0x29ca234c74912b9))) (q (q (w 0x118c30646b5984e 0x308e2fc8c228c1b 0x33d26c9c54f1941 0x1b0c5534d958cde) (w 0x36664ba8aa69b2f 0x146428e837d0a81 0x366e2bd8ccc8a83 0xb7a6cec28b1a95)) (q (w 0xb926cfc2ef03d2 0x35e26d0c26d031e 0x7a434a8d7982ba 0x31246d0831703de) (w 0x1bcc4f08b4f060e 0x36426d1c6670d22 0x13f42a04d918242 0x7bc0f48a449b4b))))) (q (q (q (q (w 0x139a6d3c2250456 0x8b45474da98912 0x36ae13b8492951f 0x36b634a86c509f5) (w 0x17a26d7c43509e9 0x1ecc27d85e50c1a 0x183634a86870d8a 0x75c27d85ff0bc9)) (q (w 0x27434147b38eca 0xe0429f4db18142 0x91412485c50b82 0x36ce2c985d48a7f) (w 0x272a6dac2fd0c7d 0x9a26dbc4f5149a 0x5945cf4db992fe 0x299c03a8a7a9b77))) (q (q (w 0x274c6dd4dbd8af2 0x8126ddc16513a7 0x95c2ba4dbf873e 0x168462e42578496) (w 0x331a62ec5d50bae 0x370662e8cc7885a 0x18cc31b84650c15 0x182e603859088cb)) (q (w 0x175a31bc3c70b21 0xfda603c5450866 0x2944c14dc3872e 0x371e2a983569b8b) (w 0x15a2542c39f1509 0x10c44e5478f8f1e 0x8b450c89869b93 0x372e2fd88449433)))) (q (q (q (w 0x14a2151cae90545 0x25fc1364ae986b2 0x3b41514dcd832e 0x25c3f140ed838e) (w 0x373e1c980508547 0x326c3f884090ff9 0x374633588fa9937 0x109c2a882890bad)) (q (w 0x374e05281968513 0x1c6268dc00b1a35 0x1e6c2e34cfb99f6 0x277e0f889de8f37) (w 0x375649185931239 0x1d6e204875b0875 0x23b26ebc3d5086d 0x11f26ecc83f02b2))) (q (q (w 0x11a45d94ddb86ea 0x230c57888c888d3 0x25d45d94347868e 0x7c4696851a9bbb) (w 0x377e14788489a5b 0x3786469815b1065 0x2eca6f1c5430c85 0x141c2914de58d1e)) (q (w 0x27cc1e2849c9bcf 0x34a6f4cb35189e 0x346a04deb808e 0xb1c3e44d41800e) (w 0xc002816c9bdb 0x37c60b288929bdf 0x5126f9c4710995 0x296448e4df58222))))))))) (q (q (q (q (q (q (q (q (w 0x496356812494b3 0xb92356c1110291 0x20c06a4a439486 0x37e614d88489bef) (w 0x228a6fdcd3d11f1 0x10146d44dfd8876 0x1274103849a9b53 0x37fe309863e840f)) (q (w 0x2372700c473028d 0x1cea701c8db0afa 0x38160058007001a 0x2c003800d0e49) (w 0x216446189629c0f 0x232c4b14e0991ce 0x32524b1c869120e 0x362705c5d304b2))) (q (q (w 0x184c31e4e0d87fe 0x266e116899a8c7b 0x1e1611687850409 0x346a4ddc9bb0ca1) (w 0x6844174e0f8496 0x384e0f88bd29c23 0x25740d08ddd0e9d 0x2464385891c9bbb)) (q (w 0x5643da4e15923e 0x35943fd47b5873e 0x35943f84e17916e 0x2940d08d309c33) (w 0x386e45788d3106a 0x33ba70ec28119dd 0x2eca70fc329064a 0x69c3f14e219362)))) (q (q (q (w 0xc942d24e238342 0x7f460a4e2583c6 0x38a60ab8a2e9c4f 0x38ae45e892b1086) (w 0x2492716c1a70fd9 0x2462717c6730cda 0x17d2718c8b9045a 0x78c1464e33854e)) (q (w 0x2944564e3583c2 0x1bee11686fa9c6f 0x1fc25e2cbc51171 0x2a9a71cc8dd04f2) (w 0x6845874e3b82ae 0x33ce67988929c7b 0x112a71fc1a70fe1 0x67c41b47398e72))) (q (q (w 0x1fb40ab87e29c83 0x391664482791c87 0x23aa723c3bd03b1 0x69c0704e179c2e) (w 0x2c003885a9c93 0x6844024e4b801a 0x164c22a4e4d834a 0x23c40b288bc9c9f)) (q (w 0x21ec12885849ca3 0x394e04b87ec90f7 0x395613f828b1c0d 0x395e0d381a50fc1) (w 0x3966469809b0fe5 0x1fcc72c827904d5 0x380c32b4e5991da 0x11cc08a4e5b91c6))))) (q (q (q (q (w 0x9fc1a04115830e 0xc8c6474e5d8366 0x39861db8a5e9cbf 0x398e19383231c95) (w 0x2cea732c7c913d5 0x30aa733cc7d18fe 0x9e43274e698b26 0x15d2735c0970826)) (q (w 0xefc2bb4e6d945a 0x93e127808f04b6 0x39721dfc3cf00f5 0x122c5844577864e) (w 0x126c27580f1090a 0x26dc4f987531336 0x38435d86b9078a 0x5940d289450ec2))) (q (q (w 0x22fc0b288f28ec3 0x39be1ea84ca9cbb 0x1fb2582cb0508fd 0x64c04b87f302ca) (w 0x2d044194e71832e 0x30be1938c2e9ce7 0x1ffa715ce2b1239 0x234a73ac8df0816)) (q (w 0x247a70cc8ad1c32 0x271a73bc8bf045a 0x336450587771aea 0x30541b6821712da) (w 0x278e13789e292db 0x72e00580070395 0x29471b816511a5 0x169266cc1970326)))) (q (q (q (w 0xca45f741f783ee 0xd5a311c62317df 0x151c64a4d75872a 0x39e60ef8287192b) (w 0x39ee0d78c2f0681 0x22ba73ec32f0681 0x36273fc82f02b2 0x9bc1a04e818166)) (q (w 0x29ae2978a6a9d07 0x1e6a2c6c3bd0b19 0x251441a479b8a5e 0x15f459c4e85961e) (w 0x26564ca82689d0f 0x2382744c87311d9 0x14a745c8010136 0x96c1ef40538442))) (q (q (w 0x355e0e18d5687bf 0xf9a72ac2851ca9 0x135c32243e789ba 0x38f626d8e3c9d1b) (w 0x2cba311c1e30c45 0x19bc21e4b2f89b2 0x36a63388da8887b 0x328a535c66f14d5)) (q (w 0x6b46c34ca38392 0x364e1a98d929d1f 0x36226d3c1c71b4d 0x67c3da4e91835a) (w 0x1436286860a8f6b 0x255226dc4db1261 0x68402b460b89b2 0x74e0e9853e80af)))))) (q (q (q (q (q (w 0x31f229fc1c71489 0x135c710493189c2 0x291626e8d0c92ab 0x18aa63ec4e11b2d) (w 0x135c6dd462b8ce2 0x2cbe3388b2e89af 0x195226cc4d91b51 0x13746624d0d8cda)) (q (w 0x328e2878ca2998b 0x1d6a6b2c4df1ac9 0x19ac4a9475b8ce6 0xa0e1418dc092a7) (w 0x81a4aac1a112a9 0x19b426b420789ba 0x137620583e889af 0x1372128c2511a35))) (q (q (w 0x365e3f688ad0136 0x11ea32ec65d0be5 0x29ac4764da98202 0x29ae47487f311e2) (w 0x19126ddc57d11f1 0x9e43fd4dc18e92 0x2862710c22d1c62 0x2112749c09704f2)) (q (w 0x68c40a4e9582b6 0x68c3f14e978fe6 0x3a660cf8bb28fc7 0x200c4798845012e) (w 0x3a760ce88449d37 0x2f9a74fc19d107d 0xc8c1a04ea18646 0x2c4c0ce87e29d47)))) (q (q (q (w 0x1f6c3478d308fc7 0x3a9612c8c9c9627 0x288a753c9751a61 0x39043fa45a78b4e) (w 0x337c0a74e239c46 0x3a7c40f4cdf89ea 0x3a7e0ce88369c83 0x2fc31981310c61)) (q (w 0x1e843cc86a90f76 0x4c6297840d18ea 0xd7a3ccc359176d 0x2a9c3fe4ea98e3e) (w 0x36ac2df4eab9912 0x24d449b86330b8e 0x2e8432245bf8a5e 0x1be637c87470612))) (q (q (w 0x24d66568d4f09e9 0x24de0cd81bf1d55 0x25b25d0c28f10c5 0x85c53b8a17042a) (w 0xc640ab8308842b 0x20840ce884092db 0x2b3e567842a9b57 0x2a4a61fcc3f06ad)) (q (w 0x246a755c47f15aa 0x38a642088bb1c52 0x2eca756cce509e9 0x22bc41787ed012e) (w 0x3abe147899a9767 0x22f445c81311159 0x2c4c4078bc50fda 0x289463e87f88263))))) (q (q (q (q (w 0x4c6639813111b2 0x2b62758c1b7126d 0xb9c7414ad9834e 0x3ad614283409d67) (w 0x17d275bccff0681 0xd8c4f24eb988e2 0x22b459988d293cb 0x4340d681449d77)) (q (w 0x3afe07c8abc9d7b 0x61a760c44f0be9 0x12406a4ec3835a 0x1f6c3a68adc9d8b) (w 0x321256ecb3b0232 0x119c1ab4c8580f2 0x73c5368bcc88cf 0x73e0e881cd03ba))) (q (q (w 0xfd41a883d1156d 0xde428d4ec790de 0x29b41268e689d93 0x1ad633086b49d97) (w 0x132a766c4711319 0x109c6bb4ecf856a 0x3b4608c8ada9aef 0x3b4e26f84e111a5)) (q (w 0x299452f83710a09 0x23621b8c003076e 0x138446e4ed589c2 0x3b6626f88e89daf) (w 0x238a76dc4df11e5 0x137c42d4edd89c2 0x3b8626f88ec9dbf 0x22bc3f98d2f1d25)))) (q (q (q (w 0x220626f88eb1102 0x3b02749c9d107e9 0x1cc1fd4ee38c2a 0x113c23a8e929dcb) (w 0x1c0c4574e9381fe 0x6dc0df84df1102 0x3b94749470381fe 0x3fc22789d108ea)) (q (w 0x3a4e3088ac69103 0x2eea773cbf713a1 0x1da451a8b6717b2 0x23aa5ecc4f90f8a) (w 0x137c3f94ee989be 0x2f665ec8a629dd7 0x237a776c4750951 0x138446d4eef89c2))) (q (q (w 0x2f662fd8bd89de3 0x199432886931775 0x3bce26f88ee8d27 0x3bae77082791dd5) (w 0x146a77ac6010871 0x3be62978ef79866 0x220623b88811dbd 0xd8c55b83db10c1)) (q (w 0x3244a348619d8e 0x360c1fc80c98baa 0x3bee1c583749dbf 0x3bf6419887f1159) (w 0xdec36b81d114ed 0xfec039837b86da 0x3bfe27088ac8daf 0x22b277ece031df9))))))) (q (q (q (q (q (q (w 0x2742780c83312da 0x138444b4f03889a 0x1496296852489c3 0x3fc17881bd1a29) (w 0x137c44c4d1589c2 0xeec4b7837a9e0b 0x137c4574f07938e 0xbc40de8d1289bf)) (q (w 0x2e2a689cf0501fe 0xce431f4f0983e2 0xd9c1d7837a9e17 0x1a4c76a4f0d938e) (w 0x11042fc85490afa 0x33ac31f86431dae 0x13d468a8a1318d2 0xb9c76e8eef01fe))) (q (q (w 0xb8c29286329e1f 0x1f3c3e586f30f76 0x3b5c23f8a630232 0x3fc3328c1706d2) (w 0x3b742fd8ef109c2 0x12bc66e8b548a4b 0x18ca3e5c0ff095a 0x2eec51a87b702d6)) (q (w 0x2f6476b87cb0882 0x3b742fd84ad0cca 0x3bc476a80ff095e 0x12ac1ab84af0a4a) (w 0x3c2a0b5c0ff095a 0x3b5422086930bf2 0x3b5c2a48cdd0afa 0x5ac5098c691576)))) (q (q (q (w 0x141c76e8eef09ea 0x12ac1ab8ef11e1e 0x5ae07f84af095a 0x1524349c50516ed) (w 0x31a467586430942 0x12bc27a8d151426 0x3fc25584ad06ae 0x7f23e5c2e702d6)) (q (w 0x14a41ca8a21004e 0x2e8c31940278a8a 0x28d437987b705c6 0x2ddc27b85e30f5a) (w 0x11042508119004e 0x19941b4847708fe 0x264a2f1c0ff095e 0xcc66e8a218676))) (q (q (w 0xa6c77f4a6388ee 0x19443e28a3514aa 0x1104250856f0af6 0x178c27a866514c6) (w 0xd5c2578edd0bf6 0x138407f84ad0956 0x4646848efe946b 0x12bc5bb84a108f6)) (q (w 0x1efc37980ff09c2 0x28d476b852f0c66 0x19942f18ed50a0a 0x12ac256835709c2) (w 0x3b742fd87cb02d6 0x178e77780ff095e 0x337428284a116ed 0x284c6348abb0a92))))) (q (q (q (q (w 0x12b41ab84af0bc6 0x28e40b580ff0956 0x4f4657416b81fe 0x25c45c280fb19d6) (w 0xd5c257893508f6 0x12c422b84ab095a 0x35345cb45e381fe 0xd5c25884af126a)) (q (w 0x5ac07f84ab095a 0xb8459186328f7f 0x1dcc3b486f30f6e 0x199468a852f16ce) (w 0x7c450647cb89c2 0x284c67582e70d1a 0x13dc3df8ed70f96 0x46425889350bc6))) (q (q (w 0xd6425784e108f6 0xd5c49683691daa 0x115c07f84ab095a 0x214c1ab45e382d6) (w 0x12ac256816b0bc6 0x33dc1a0416b81fe 0x53c0f081e3059e 0xb9c1788d111886)) (q (w 0xd5c1c884f30962 0x178e07f84ab095a 0x149677785070a49 0x2ddc0f384f70efd) (w 0x110427085250a52 0x3bbc76e85fb08ee 0x2f645bb8ef08a4b 0x178c2928ed50a0a)))) (q (q (q (w 0x46450984590942 0x3bbc4c7860108ee 0x3b5c2578edd09c2 0xd5c1c4838f15a2) (w 0x5ac07f84ab095a 0x13844e080fe89c3 0x353c1ab44e182d6 0x12b40b584e10a4b)) (q (w 0x346a0b5c0ff0956 0x12841fb44e18502 0x271c1e783668943 0x3fc21188610bc7) (w 0x3b62346c16b1da6 0x1a34770821517b2 0x3bcc5078ee90a0e 0x3b4c64189cb1db6))) (q (q (w 0x2ada10ac16b01fe 0x1dfe1e783db138e 0x1f3c3798f0905c5 0x2adc08c857b0ca2) (w 0x3c1c23d8d131db2 0x1dfc1ab846b09ea 0x17ec78286650846 0x283c07f89cb1db6)) (q (w 0x2dda3dfc16b1da6 0x1f2e07f89cb079e 0x13d468989dd1715 0xd640b58f0501fe) (w 0x11ac23d84770232 0x141429787cb06ae 0x3b845078f071db2 0x3b4c64182150f7e)))))) (q (q (q (q (q (w 0x1a4a3e5c16b1de6 0x11ac23b8a0b07de 0x8543df87cb13a2 0x3b4c07f8c831396) (w 0x21aa10ac16b1de6 0x3fc34689cb0982 0x1c0a1f7c16b1da6 0x3fc4e58edb02d6)) (q (w 0x13d40b583ef1dc2 0x5ac769888701fe 0x113c505860887df 0x3b4c07f83ef13a2) (w 0x2a021f7c16b042a 0x13dc1ac828f1e12 0x11c415a84770bea 0x3c143bf8357089e))) (q (q (w 0x3c1c76c8a0f1a26 0x5ac769821507de 0x2e1400f8b768c13 0x47c688468d856a) (w 0x1dcc37982e3037a 0x3c1407f81f10a32 0x5ac770852f1a26 0x182434684f71716)) (q (w 0x8545078f071db2 0x3fc4e58ed307de 0x182607f84f502d6 0x221454f896f1101) (w 0x3b4c10a860906c6 0x3c24172460982d6 0xa3c5b387730de6 0x11dc2fa8ed906b2)))) (q (q (q (w 0x11c408c84f70a02 0x2714770868d089e 0x108c20e89d11dce 0x8541f7860909e6) (w 0x3c1476980ff141e 0xa6c26f421582d6 0x145c3b58a4918c2 0x17e42388c1b06b2)) (q (w 0x13e478282e70c7e 0x8545f1852d1de6 0xfbe07f816b1396 0x2541ed8a4f04d5) (w 0x7c23583f906ae 0x1bcc171811908f6 0x7c428c877313c2 0x2e2c0b58f051da6))) (q (q (w 0x3b6477984f907de 0x272c5f1852d1dd2 0x85407f896f1e1a 0x2b1a1f7c16b1da6) (w 0x272c1f784df9802 0x85407f896f1e1a 0x2e2a1f7c16b1da6 0xd6404a826f1a5a)) (q (w 0xf6c56483f90baa 0x14b476c8f05079e 0x25bc78689cb161a 0x18260b58ed301fe) (w 0x7c413581bf1dd5 0x2e2c0b58f0501fe 0x17e432887cf13c2 0x3b8456380950afa))))) (q (q (q (q (w 0xd5c1e7860907f2 0x3b6428183ef056a 0x3b4c332896f1e1a 0x272c76d821509ea) (w 0xfbe0b58ee901fe 0xd5c1e783db0add 0x3242b9460988e2 0x3261e783db07f2)) (q (w 0x11dc08c835913b9 0x3241ab846b08f6 0x2e2c304863f05ce 0x3b644b784f51e0a) (w 0x3b4c1f78f070a0a 0x272c10a8be30a5a 0x3b7a064c0ff02d6 0x2a02332c3cf07b6))) (q (q (w 0x13dc1ac82e7051e 0xad423b863f0bea 0x19941ab844f08e2 0x13d47828b8b03e2) (w 0x8547838ed912de 0x3240b58ed301fe 0x6fc4a340c987de 0xf3c1ed83f90aea)) (q (w 0x324563847106ae 0x3b4c1f78f0712de 0x3fc10a816b09ea 0x4f43668cac8193) (w 0x25bc095413d8362 0x320c4428a9f027a 0x85476984f50192 0x2b1a064c16b01fe)))) (q (q (q (w 0x274423584711416 0xfbe211813d883a 0x5ac76982150192 0x66c27a40c981fe) (w 0x36c12a809281ff 0x2a4c496416b81aa 0x4dc084803a842b 0x28bc449403b826a)) (q (w 0x11da332c8a1105a 0x8445c444a18942 0x84669985430a46 0x1a4e5c9844f1655) (w 0x2aba381c38908ed 0x1804588476b9a9e 0xf7e1ef85748eff 0x51c0a682cb022d))) (q (q (w 0x19bc33489248f7f 0x238c66288f28f97 0x3a544794861923e 0x221e59e8cc49103) (w 0x11fa507ce8911d5 0x20f2017c02f0056 0xc644198835198a 0x1aec4db89f30616)) (q (w 0x284e0648d2f1d0a 0x28d6334866b1245 0x28e677e866b11b9 0x204c40a857d1721) (w 0x3240ce8e41103a 0x28d43ea8a38949f 0x2643f947d58192 0x3aec0648b33144e)))))))) (q (q (q (q (q (q (q (w 0x59424d4a398192 0x2644014a638192 0x1d245314a8187d2 0x6dc27a4a9f928a) (w 0x12fc5c5cad11647 0x205c69e8a149723 0x1fc250ac89b11f2 0x235446d88d31a7e)) (q (w 0x395c6918816972f 0x34d407088f89747 0xe7c0b289b481c3 0xc644da4bbb8192) (w 0xe7c5ecc0c902b6 0x20d42be8b5697c7 0x2d5e0648a3511da 0x15a4662830310e5))) (q (q (w 0x255c53e874d0f8a 0x15f43358d530fb6 0x3245764c018192 0x34466df88ec98c3) (w 0x340a689cb3d0c89 0x134a681c0c91bbe 0x2d7428083db056a 0x34b60ad8d029a2b)) (q (w 0x34ce27a84350fe5 0x284c6c6819b1d59 0x1914220847b0232 0x28bc11687010e9a) (w 0x378446d8319141a 0x32447188d31066 0x2eee1168bba9427 0x29451789b91a61)))) (q (q (q (w 0x2cd269fc0c91a5e 0x27cc5ec88430cd2 0x5941cf8cc5045a 0x19a46814bd98192) (w 0x2f6441e891d0632 0x25d46e24bd982ca 0x2cac220849b0e9e 0x2b446538ba90336)) (q (w 0x284c0b28bd90d26 0x2f660648a0d195a 0x34fc0cd819f1a65 0x28345ec88eb106a) (w 0x10d45cc4bd99426 0x25d45068e9b1a67 0x23cc4408cc50e9e 0x284e5098bd9123e))) (q (q (w 0x134c27983db1729 0x3454595846b194e 0x274a509ccad1426 0x284a4e9c6bb136e) (w 0x11045784a139722 0x88c1378d48972b 0x147c09386e097b3 0x298a6a4c47708f6)) (q (w 0x1d246624d4d967a 0x7c436e826c8e93 0x59444346dd8192 0x14041ed8ece9b7f) (w 0x2a842654ddf96ba 0x27cc6288a629bc3 0x377c5f98e57966a 0x2a361ea8a8c9d13))))) (q (q (q (q (w 0x39be5d48b931cdd 0x221e46a888711f1 0x2b760b280c915b9 0x6a443c0c9110d) (w 0xa3c0648b4f045a 0x132c23584710bea 0x236c3f8828b151a 0x11c44cc85f49d2b)) (q (w 0x2a341a084cb143e 0x11043fd881d0516 0x27cc1878a63198a 0x3240b28b351a06) (w 0x221c0d281a71d2a 0x221e0b28add0336 0x340e1ea83db156d 0x9bc1458b971419))) (q (q (w 0x221e5098886972f 0x1fd45068099130d 0x2a3446a826f0516 0x1d3c15a89e10996) (w 0x34f473782050a06 0x221c3368a0111f2 0x340c6f048879426 0x37866ef8bf31403)) (q (w 0x3245098e89110d 0xf3c12b8a8c9d2b 0xcfc6ff8cee9d5b 0x2a342b782870502) (w 0x278c546433f87b6 0x7c453184cb0e9e 0x2834220846b014a 0x235447b889b1656)))) (q (q (q (w 0x221c6ef8e950cda 0x376a443ca1317e6 0x35224f1c00501f6 0xa2c54684cb08d6) (w 0x102c2468b0d0fe6 0x23946278aed07fe 0x287c7194a0d8192 0x132c17a846b08e2)) (q (w 0x1fcc1458a8d0682 0x66c0d281a7102a 0x133c73c8e63141a 0x1b72506c8d311ca) (w 0x352644c80a5045a 0x140c15a8d030995 0x2a32506cbf3141a 0x69c6274ddb8516))) (q (q (w 0x132c6ed87f30816 0x28347378503056a 0x378406488d311ca 0x284c44388e50cda) (w 0x1fcc2bd8bdc941b 0x1004202840b166e 0x230c6278aed07fe 0x19b459a89e711ce)) (q (w 0x37cc31f4aed8192 0x20543f982fd1bb6 0x18a457681a5034e 0x221c47288d3141a) (w 0x2182443ca130bb6 0x28360648cd7167a 0x28024f1c9e31331 0x5945f98a0d1bbe)))))) (q (q (q (q (q (w 0x2806509888711e6 0x132c6ed8c0b1501 0x1d2c28189a9056a 0x247c4308e6f073e) (w 0x32447988e31202 0x2f412f8540941b 0xc84040823503aa 0x13f41868309047e)) (q (w 0x1c24362877b01e2 0x1c4c57a869f0daa 0xe6423087190d82 0x81453184e90742) (w 0x27cc55486a50ea6 0x1af435f86b9136e 0x2a9c1ae835b0d76 0x302c40187d90132))) (q (q (w 0x238c48688d110ea 0x18fa0eac0c902ca 0x11ac23885f513c6 0x200c0d381d4847f) (w 0x245c11f84cb1bb6 0x18a4506855f1bbe 0x240447981651402 0x133c0b78bf3110e)) (q (w 0x7562ed85ab1426 0x20f41adc39f1801 0xc0424d44e9907e 0x11dc3168b530882) (w 0x263c1c48b490232 0x2ce40db84f507fe 0x396c3ea889714ea 0x380c46e88db11c2)))) (q (q (q (w 0x28d459a89e713e6 0xc64696462d8192 0x1c262208a628d3f 0x10e43bdc38908ee) (w 0x130c0db84f50856 0x18b434f84e9097e 0x75451a8b3513e6 0x333400d44e98192)) (q (w 0x298c22085f109ee 0x380c46d8b390bf2 0x28d459a8a8713e6 0xd6c688462d8192) (w 0x664052823486b7 0x3c407586d5169e 0xe6418b8b090e32 0x298c26b84830742))) (q (q (w 0x2dc426c8165040a 0x23e44828919123a 0x269c316834706b6 0x1f6c4ba869113e6) (w 0x28d42ed8667166a 0x29f454240f18192 0x75427480f0868f 0x328c1cd8b0081e3)) (q (w 0x254c13d852f1c12 0xffc3f983171692 0x13d41bb8431141e 0x2a1c4f386070c0a) (w 0x2cd474381b714ea 0x23c44768a3516ae 0x2dc213dc0c911d6 0x239406484090e82))))) (q (q (q (q (w 0x23b447888eb04f6 0x75451a80f111a6 0x144c5f28b8c81e3 0x10c427a427b8192) (w 0xe662208d4c86b7 0x28d46568d151cad 0xe6e06480f103aa 0x7b475581df14b9)) (q (w 0x2d7428085a90d1a 0x13a60db84c3097e 0x2cd44f9877b06ad 0x130c0db84f50192) (w 0x75451a839b097e 0x13a62748d148737 0x28d4078839b1d11 0x377a1cdc0c903aa))) (q (q (w 0x6f4653460589d2 0x2cac6aa846b102a 0x18b60648cad106a 0x1fcc2e382790035) (w 0x29d427a843107fe 0x14bc44c862d036e 0x25d4478860511d2 0x23b44ab87950cce)) (q (w 0x18ca316c0c903aa 0x124c5da86550572 0x1b1427e85190402 0x13642e384830d82) (w 0x23942048b71165a 0x1edc55484030c5a 0x27244f389a70f2a 0x176c59a87db12ae)))) (q (q (q (w 0x216447388c30abe 0x1814474852f11a6 0x7544768a3501e2 0x3c6064839b11e2) (w 0x130c100ccd30c75 0x39cc46d439b897e 0x38c45f1440391ba 0x2662249c919107e)) (q (w 0x33ac2fb860581f6 0x33b4563462d88f6 0x32465681651656 0x15f44dd8cc48d1b) (w 0x4644c784f48dab 0x149a3a0c1990336 0x15241b48a4d0bd6 0x32b411f8ca68a4f))) (q (q (w 0x34ec2358b208ef7 0x36d419c8a4f194e 0x1f56064801b0c7e 0x329c3e7819b1d4d) (w 0x1f542fc84710caa 0x100c5dd80a5107a 0x1f5606481650036 0x33142be83470e95)) (q (w 0x100c18c8493107a 0x75468a81650faa 0xd1e06480f10036 0xe6c61f852709e9) (w 0x12fc26181b714ea 0xd1e07883470737 0x31cc0b289d31305 0x100e064819b0366))))))) (q (q (q (q (q (w 0x396c0b2822d1749 0x26dc26b452791b6 0x371450a86bb09af 0xf745c347d59746) (w 0x30e415a488787aa 0x1f5444384cb08d6 0x18fc31d82fd066e 0x2eb23eac0c90036)) (q (w 0x133c20187d50bf2 0x100e064801b0a4e 0x149e31d851f0be1 0x38448c840911f1) (w 0x17e43288e03198a 0x11ec23b81190a4e 0x27cc4f38a630882 0x31cc0b289830d76))) (q (q (w 0x32400d819b0366 0x225c08f87608ca3 0x235446b88db1026 0x3abc2f947618192) (w 0x1e143a784f70d22 0x1e160b2839f198a 0x10240d2811f01c1 0x246447c881d1142)) (q (w 0x18fc17e87610f0a 0x15dc3f840e18bb6 0x34743b08e6b05fa 0x1d8646a88dd11b6) (w 0x182a3eac0c91b7d 0x1d6a443c1a5023e 0x14b413787fb034e 0xbf463883410aee)))) (q (q (q (w 0x34644508887103a 0x1d843ea891911f2 0xc3c32880e10c26 0x34142ed801b0806) (w 0xd1c6ef80c9099e 0x20f2070c0f103aa 0xc64419883f0daa 0x6a1a3c1650d1a)) (q (w 0xe643164403814a 0x1f7c2fc834714ea 0x75407080f10a06 0xe3c59143478192) (w 0x18b6563863b195a 0x2a7c402811f1059 0xc640cd81bd0882 0x32b4346877b1656))) (q (q (w 0x19460ea80f101c2 0x329412783270229 0x17ac09580031bde 0x263c17e847708b6) (w 0x29d427a8a4d0712 0x18b43098651036e 0x38407881d5068e 0x93e0648d4c822b)) (q (w 0x4545f98b2b0882 0x345424940e181c2 0x2374078801b0736 0x384336866b11f6) (w 0x370208ac0c903aa 0x20fc5958eb10882 0x75446e8cad0ef6 0x68c54f43478192))))) (q (w 0x11dc08c881f0882 0xe244c782fd0ffa 0x29d427a8a4d0856 0x18b42388347036e) (w 0x19b433588fb022a 0x38607881d501c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1188999232510689289),(13,770094),(15,14161633480),(16,127242025229758921382625287),(19,1085494517749588166),(22,127008760782983),(23,1171591),(25,1720455),(26,127558852821160),(29,209530010094338696736556621852831749666599765115322385),(34,7416311777694326096007),(37,954875282531164297),(41,128103306305670),(43,309515236545801054768156917789),(50,126033247002113479417102347),(83,1058460275534569670),(87,13825605775),(88,13577312604388663763017),(100,95),(111,136905574113481),(112,76171292735239437702357051),(113,133605763907630),(115,139104932528309),(118,282270278373146871828672757766),(120,76171477315276767987998779),(121,127242468005662085500534803),(127,15101198369),(128,16242073755),(146,14462490561363849658374),(152,22655951781148822115645286126131902340236633825312),(158,1121528263711793359),(181,515044717463179285298995609736),(200,36572035410388215885144078),(213,63145348290971402350547985950191345693),(224,80273610948643),(229,98967590600871),(230,94018043199622),(231,74962367019223544285446278),(232,124804368777350),(233,911232676960712175905661231149),(234,9298253520364847611963),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(242,194621209362531),(245,2089335797133173826439968242941962),(246,127008761258150),(250,132505379938511),(251,9335151511563211866289),(252,10847144907794660253702),(254,11275657350),(256,1121530463137726668),(258,190221619118139),(259,7017998479299016757760075512365062),(264,9298280541963685781730),(266,1094501717742616780),(267,127558852821199),(276,316946806048744545341571121166),(279,2170465435547780508135207559380998),(280,13355924648406880313355),(281,8892389116998885998797),(282,10994736874783114616842),(283,10994736881380184383498),(284,11544125578),(287,9187573049874940805320),(288,1612413468148555814),(295,70374851756091),(296,130304208887976),(297,12685041810),(299,129206173704365),(317,57494222599009442308622323437616595035),(321,1121528812594897041),(324,1121528812259319953),(336,11289920813158069854226),(337,702640709861343247),(339,12081062034),(340,16241819827),(341,16443138198),(342,16241811602),(346,16309305557),(347,115460734533766),(351,127243722429311588778786836),(359,12684796050),(414,132506252435665),(415,75264598474127205539070113),(423,14794739153262386675778),(429,123708548317329),(431,1468216364308684806),(432,1468229558448218118),(435,8634116677870720508108),(440,8929282597998270988423),(445,127007485673606),(450,1080987069898670224),(460,950329896428331067),(461,1121529913382019229),(466,12175256455500821782538),(467,12175328513094859710474),(468,12175328519691929477130),(479,7563930766829495091339),(489,1450038),(492,435806883542358030672054009992),(495,9298240006266356580493),(499,12322906976431257542726),(503,136904298864847),(513,6308880399),(525,936862535503708298),(533,123709286916241),(541,1585329197751590944),(542,13577348635934797389872),(543,136904768364705),(548,1522266157712302098),(549,1522279351851835410),(552,1008926176990273692),(554,132506990731433),(562,7627107077052457967525339045756980),(563,76473708761179823500034248),(564,3948013102772791779342),(572,4722789854223926640666),(582,9150566928848098377817),(587,30226244894692669781499910),(592,986402681496584334),(593,4612194984014522056752),(615,138553499271324),(616,8707921672962785788108),(618,16711852216),(619,126039482375448200147861563),(620,1585333595798102089),(621,4722803376016112959510),(622,100948885029553636389298190),(623,9298280542513844240584),(624,1085466478122459304),(628,5111781311830805532668081364222158),(632,139102918197276),(637,194620672491619),(638,194621209395299),(639,130307833077937),(641,15705358563),(642,16242229475),(643,16242262243),(646,307042983687456028022492430370),(649,76171477315286115515269330),(650,91277773661069779199713294),(658,1094495120203063500),(659,9187577560622601748679),(667,1085484072322023622),(670,7627077366491404415415201427030088),(671,2028404386284037923462673126735878),(672,891425031574052344718489354278),(699,101166680875153),(703,14027399191),(704,986403230916870298),(706,1094504467595583690),(707,139103724855495),(710,1094503916765421707),(711,2515288693821595292415957181939761),(712,13429788193594314162220),(722,9335151511563211866284),(723,623996742093032377854448730280),(735,4193041052453414041352769845756149384232763439),(743,98967925956662),(750,53199119357155448965939336),(751,114852675792885822152736819),(752,1044962120431968425),(753,1053969321029140687),(759,1080981022584717456),(768,1135044011537080521),(769,4722888963654916227154),(770,12416606359),(772,134705946837192),(773,4169401053256077279254),(774,4125806661722910743014263376384913609589063714),(783,16443654333),(785,1139547061408850093),(786,1135041812513841332),(789,7708187196958688130282974520000592),(790,76171514213280611273810138),(791,5111781311226121239401238533570702),(795,13429788193594314154028),(798,1121529913448792245),(800,1121530461661241528),(802,12765570287405265018909),(807,309519165923712734181814820878),(814,9335147006313780191410),(818,94909310618605151255388186),(819,28992077918),(826,14905550244087023403104),(827,14351864145614343323654),(828,2941243),(829,14499438098204019736582),(830,297135835857880420980431011864),(831,14647012050793696149510),(832,128451098641342737766514699),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,116009685147786),(837,3449143),(839,3514655),(840,3547451),(841,9187573055922254758088),(842,14315123789751604543522),(844,14647165183078376472610),(845,14794739135668052885538),(847,8965694149300729634845),(848,13892763783),(850,3481873),(851,3514641),(852,3547409),(853,14499591248083033849922),(854,6789217058629136621718),(855,2351385),(856,3449113),(857,3416349),(858,1139543211574272176),(859,133605831123122),(860,3383583),(864,14315123807345938333762),(865,19261292638),(866,3187043),(867,1562800749489078286),(868,3252579),(869,3252563),(870,139104933011640),(875,8523332624589384106118),(878,4722830383870988599310),(880,133605831098514),(884,900812294585450633),(886,16624574910307145563291670),(889,3547447),(892,8377239354493023089999500712058906),(893,32340979549720044529565710),(897,14094573769),(900,190229672321083),(901,16980582641),(902,14647165200672710262850),(903,2028448957264014187361744988487686),(904,3318091),(905,14942313105852063088706),(906,80273610948709),(907,1035908187906162790),(908,15052993570294320398402),(909,1089951383434608754),(912,3187019),(914,1080944184179867760),(916,3023183),(919,1139547610560651489),(920,3514703),(924,1751962932847730706),(925,702641815480746012),(928,86446498042554359652499470),(929,761196308224704648),(931,3383643),(932,1292591923034972186),(934,3514715),(936,1116991675178483832),(938,1139543212648112304),(939,132505044336841),(940,576512431094939662),(942,1053922586415644778),(945,563003285842886688),(948,3383655),(949,133605764063441),(950,13245185627274198171662),(951,576512435457507354),(955,133056410894537),(956,563003285842821152),(957,5111783787710515123504012596609180),(959,5111783787407582620261363098411146),(960,2973999),(962,73753440596047395708952623),(967,109415461452963107158966287),(968,4722789871267363643421),(969,127008761233575),(971,139104932765880),(972,581655),(973,38690090848697360352673840),(974,15503999183),(975,12322934001327489499150),(977,113813010628743),(978,287236849347309189185243791398),(979,3449203),(981,16308682899),(983,15200693644017212915800),(985,549957784193497929607120731413282958934050),(986,4169446095851568209937),(988,38690238458685894813351992),(989,3449209),(990,1711436585998639164),(991,64078972100324597892792456),(992,2951834874648943869969),(993,130306356682952),(995,1121529914053189863),(996,98968060395688),(997,138554572284025),(998,2914918868503589240846),(1000,14094557385),(1001,129758143275051),(1003,1058459725644046478),(1004,2951834874649145196561),(1005,28723642462),(1006,132506990682320),(1007,136905574211810),(1009,85772108693537),(1011,1720343),(1012,6789217058629136621704),(1028,684627416971264024),(1044,2842959),(1045,13024076907665464877070),(1059,123709286899872),(1060,4722789854223926706202),(1062,80273610948662),(1064,80273610948666),(1065,133605361311945),(1067,927821796849270862),(1069,981864992377716826),(1071,70730204160228680669446282),(1072,104581381609640746623664154),(1073,11585118278274758623261),(1075,1466515),(1077,8634058125577939419337),(1079,8634058125577939419334),(1081,1711436585461702716),(1083,1135006073687965820),(1085,1094503917571096749),(1087,14020102025498287628317),(1088,9298140883638609731611),(1090,133604555956371),(1091,4169401053256614273049),(1092,2974031),(1095,2535600816102142132265419658395682),(1096,15089733922307694616582),(1174,16309248198),(1175,1008885488952279089),(1176,576504186167099414),(1177,12322934001327489499206),(1178,9298253511567613362332),(1179,86447051552999803890565199),(1180,113813011112078),(1181,1720391),(1182,1360113478899417105),(1183,1135039057694302232),(1184,2941231),(1185,9150621011627119288416),(1186,1288079525166710806),(1187,94017909022854),(1188,720660062952120456),(1189,123151745507355),(1190,1094503917638443206),(1191,13872496542763753201752),(1192,126458467762203),(1194,4722803382066648162318),(1195,27717009502),(1196,4722911482202540408888),(1197,114363102503054),(1198,1558304301049831453),(1199,4722803383716452892704),(1200,6678442016945235722380),(1201,594245071879327059109264850984),(1202,3481959),(1203,38689869460746878073749542),(1204,1035907085977903119),(1205,4464634545523806421080),(1206,1414199006430904349),(1207,13960339591),(1208,133605831172274),(1209,116562259992721),(1210,3547423),(1211,1950110317845626894),(1212,11142297321521979711530),(1213,9039999100585275711690),(1214,3023151),(1215,2482463),(1216,13288808583),(1217,1288079525166710798),(1218,133605831172242),(1219,11142315338119512449038),(1220,932354533937168400),(1221,981898531575742554),(1222,1135043461982617785),(1223,14027399318),(1224,3367548648892260790728930442054176270729756678),(1225,72846340956976084891861126),(1226,28411527860067136100843534),(1227,1288082823433101326),(1228,12416606354),(1229,11585037213481465954351),(1230,1139543212648366288),(1231,1139547611231568050),(1232,1139543212648317130),(1233,103914385932346),(1234,132506252337312),(1235,3514721),(1236,3481935),(1237,22482518110),(1238,132506252288160),(1239,232756908816962640674497576974),(1240,10589007612394208886816),(1241,127008761233542),(1242,28413114401664562478006298),(1243,3416379),(1244,2580767),(1246,1134987379708313724),(1247,1008886590141939808),(1248,123709756678351),(1249,139103322120399),(1250,139103322103968),(1251,127007553347786),(1252,28186771550),(1253,16980385992),(1254,3481903),(1255,1396217593001721878),(1256,123709286916303),(1258,1292563332980850710),(1259,1292563883072208918),(1260,2547999),(1261,3122240455364105195389349438561857214248787978),(1262,31435871654542306642878486),(1263,38689426680315922522431502),(1264,3547439),(1266,1139531116476752071),(1267,3416445),(1268,1121520012542247048),(1269,1139547611231699122),(1270,1094504467595583658),(1271,3383631),(1272,2892111),(1273,3416411),(1274,114363102470286),(1275,9298172437973059895374),(1276,139104395993297),(1277,139104933011688),(1278,2744607),(1279,16645005501),(1281,136355549806721),(1282,1139543210634641553),(1283,136354475286582),(1284,936862535235272838),(1285,15503868111),(1288,13208413754460270542886),(1291,15503843478),(1292,32340979549718945017839630),(1293,1117019166458519654),(1294,28411527860064937077555214),(1295,14295441555),(1296,72846340956976084891738246),(1297,9150670557827942449320),(1298,126454307012635),(1299,576512431497592846),(1300,3481969),(1301,129206173802669),(1302,1135039063399211180),(1303,94905289007684416478355482),(1304,136351858401432),(1305,6494024117452704669832),(1306,136355549028477),(1307,132502963200105),(1308,65894057876144377401966614),(1309,1035947767102824487),(1310,1053965464549842987),(1311,11179190810219624415279),(1312,16926990841658739207225358),(1313,16624574905800796888285198),(1314,4722776353871411855374),(1315,16616688715103144019930474951534026758),(1316,3416435),(1317,35063091961344752762634262),(1318,136903225057464),(1320,11142315338119445266446),(1321,936862532081139847),(1322,13651153631026661179442),(1323,1139540462124204220),(1324,136355146301483),(1325,14942272563556993163270),(1327,129207784521866),(1328,3121467),(1329,190221619183675),(1330,1058466322848465038),(1331,129207784038539),(1332,1661854653933207566),(1333,7464540824947335925644485429248047),(1334,1139543212648317098),(1335,32644945066119525420056590),(1336,5387070839946763231283),(1337,16980336840),(1338,15101132957),(1339,127008761307302),(1340,1612398074918617126),(1341,986402131404865678),(1342,3481963),(1343,2974011),(1345,11585073225236054728730),(1346,109411771653779054783848495),(1347,3416427),(1348,284758853980834193189330411567),(1349,6235720152578331345032),(1350,16174915760),(1351,38689574254271261716135983),(1352,1085497268072218825),(1353,127007821758663),(1354,9335137998015014060238),(1355,9298248997517256466510),(1356,123709756661920),(1357,1058466323049865370),(1358,157786026164253),(1360,126458133070024),(1361,13893206166),(1362,133605361270938),(1363,1288072926284955665),(1364,3449191),(1365,127007486197902),(1366,114363102093451),(1367,15101288648),(1368,114363102478537),(1369,127008761307270),(1370,120409812025491),(1371,9150670557827942711496),(1372,115462614106247),(1373,1135044011537268948),(1374,10403102867),(1375,128646484713515),(1376,29922832695026112912244742),(1377,13024522781073219616848),(1378,16711614569),(1379,1121530463741853896),(1380,1085491219147604166),(1381,1558298803491651610),(1382,6383294111765882896523),(1383,123709085106321),(1384,132506252378321),(1385,128107333427404),(1386,15101173920),(1387,136905573728361),(1388,12987016787982040104977),(1389,16309248150),(1390,70374851567648),(1391,1058466322915647686),(1392,136905573867689),(1393,16712106153),(1394,9664118799),(1395,120410617782426),(1396,127558852329543),(1397,1121529913650503881),(1399,133055538430023),(1400,576519582283087951),(1401,563003285842837578),(1403,127007620407462),(1404,1099011915513651410),(1405,28411823044005510519111694),(1406,138554371817644),(1407,132506990739625),(1409,109412682498185),(1410,101715027345545),(1411,1121528813870252208),(1412,34458075586179676921987090),(1413,262473514573395310948597170186),(1414,1135039612953886928),(1415,10551960980964577091606),(1416,7785453852792479875210),(1417,65892213129660720711204878),(1418,515043509127709532471063355532),(1419,936862535235461264),(1420,900821639964467334),(1421,262466865186225991416331452422),(1422,136902553567369),(1423,28411823044005510519136270),(1425,15101198493),(1426,1292563883072307222),(1427,14698479773),(1428,98967590600758),(1429,126457931743432),(1430,13577312604388730871887),(1431,12987052816778052313120),(1432,16712007893),(1433,4722789871266356789270),(1434,27918336094),(1436,576529479565672542),(1437,576512431497625622),(1438,23287824478),(1439,16712007841),(1440,37783101309035418944249882),(1441,113253321924623),(1442,139103322103961),(1443,28455207006),(1444,4612194984016132948048),(1445,15101198489),(1446,139104932962536),(1447,4722789853673566847002),(1448,1139547611097473232),(1449,4722789852024635015190),(1450,9298244509318241714380),(1452,8855486620551492485288),(1453,9150670557278186635437),(1454,8966180598543021719758),(1455,1139543762135687386),(1456,1139543212648186057),(1457,8892389113150192607367),(1458,1950088878576943126),(1459,13208413754460270772294),(1460,1896072624640639046),(1461,133606166667471),(1462,1085496716772876464),(1463,136904701657257),(1464,62128917250127),(1465,1139544312226742453),(1466,136905574195431),(1467,1135039063265132746),(1468,15503376519),(1469,1062978718568915083),(1470,76473561110659443088392348),(1471,103915124400182),(1472,10551960978765352484889),(1473,896342341883292443312474710090),(1474,9298276039463033012434),(1475,70427603630808318149271692),(1476,9298280541963685331113),(1477,132506252378269),(1479,7674777865008324853814),(1480,16175079581),(1481,1121529914053157077),(1482,950329897300746319),(1483,596757829361123991310320648251),(1484,15101198481),(1485,8560329696078256980112),(1486,13691846791),(1487,8458366497383761163935109255495706),(1488,11585361491348481859613),(1489,123155504037921),(1491,4169319985712596197393),(1492,9298280541963685781712),(1493,101716369547318),(1495,113652604392412726822567977),(1496,1612416766616059942),(1497,86446239585502833955692576),(1499,1622039),(1500,163354646046384696539016463816118745096239),(1502,626470808782878213465190285513),(1503,1139547611030405333),(1504,5132051339918259620950751416254652),(1505,1135030261869674529),(1506,1080943079298834479),(1507,1228883),(1508,7674777890846378377350),(1509,129206173646957),(1510,9298276039463032750258),(1511,14094033031),(1512,132506990542953),(1513,13208386729564038815782),(1514,1765467133854670854),(1515,1622099),(1516,53501276880937933108338735),(1517,1878064824006098994),(1519,114363102011527),(1520,1058466322848104590),(1521,37782879876059936313393181),(1523,1008905284121591904),(1524,139104530219221),(1525,16980181149),(1526,13651113095330338922551),(1527,139104597401773),(1528,492747810991224017340240771176099479879714),(1529,138553499271369),(1530,1089990970819879113),(1531,16309198998),(1532,1139544311555596466),(1533,133055538405577),(1534,15503794326),(1535,134704336044232),(1537,8597011493599558443158),(1538,4722789847626051567654),(1539,1085494517279621265),(1540,11437499272096421175334),(1542,13208386729564038815814),(1543,127558852665510),(1544,15638012054),(1545,13060772240176380764199),(1546,9150666051479267508390),(1547,9298244509318174744777),(1548,679959),(1549,133055538430150),(1550,1135041812513849533),(1551,2974055),(1552,132506655146185),(1553,1666466566462398514),(1554,134156727894099),(1555,132506990485680),(1556,132506722107537),(1557,129758144512172),(1558,1085496717980950733),(1559,103915124400267),(1560,1058470171944525994),(1561,1228871),(1562,1085470876638642321),(1563,12013715603),(1564,128108608643282),(1565,1053962173465305238),(1566,1035951066040360999),(1567,127007821807820),(1568,1089994819513163936),(1569,64079857652130375701569672),(1570,9298244509316563935374),(1571,8265069165717538734161),(1572,11585118260682304167978),(1573,123709085573277),(1574,136904768422005),(1575,576514084926259232),(1576,126457663258707),(1577,136903493353653),(1578,123708950970525),(1579,120410281820243),(1580,16443343048),(1581,2271877492634163252127011237855298),(1582,9187564032779745624237),(1583,9298280542513911201996),(1584,70375254458400),(1585,1135044011537342695),(1586,1121528814205796553),(1587,139104933011682),(1588,1135044011537342665),(1589,126457663291592),(1590,139102919475407),(1591,129207784546474),(1592,16712007833),(1593,113259361722383),(1594,111225898279992691517685777),(1595,16712081577),(1596,16711360617),(1597,6789163015433339715729),(1598,576504185160417297),(1599,113260167282715),(1600,9335137998015416770772),(1601,133055538389193),(1602,114363102224523),(1603,1058470171206344843),(1604,131951865233435),(1605,1085496717980573866),(1606,14020088512500852023325),(1607,1089970077414260850),(1608,98967590600762),(1609,9298276039463032791218),(1610,76171219020334484220641449),(1611,1094503917571063974),(1612,1094503917638443174),(1613,1080977169931051089),(1614,9298240006267967209642),(1615,1117020816128934038),(1616,1085495068646342832),(1618,136901614207111),(1619,9298172442926768193692),(1620,1139547611231781052),(1621,1035891143395270710),(1622,138553096478876),(1623,14094106770),(1624,15100805201),(1625,7416311777694326096017),(1626,905307647808536721),(1627,103365435777184),(1628,1121528814205984944),(1629,1896078671618916402),(1630,1139544862318485692),(1631,16712097973),(1632,16980582581),(1633,38689611206327097360867375),(1634,1558304301049831450),(1635,132505379938449),(1636,73148498570860252624437448),(1637,1121530463943221479),(1638,13355929156955920621615),(1639,1139547611231772903),(1640,8892398125847945208020),(1641,1121524415823773900),(1642,1058466322915647630),(1643,138555109933185),(1644,86446239810655326795202582),(1645,9298212923638247186507),(1646,128108541395150),(1647,557128634464950065476003823750),(1648,9150675058121249792105),(1649,828755250907390087),(1650,1085491219280551951),(1651,13355924648408021327914),(1652,85768014348315),(1653,136903292166328),(1655,124806650757288),(1656,132503232192566),(1657,10469425179),(1658,113643749955257346237980728),(1659,8301989711201145553064),(1660,16309248135),(1661,2028448957264014187361745726824454),(1662,85836500474483299611451403),(1663,9298240006267967250602),(1664,563016481593081916),(1665,1117025214175748296),(1666,16711999657),(1667,1121530463204958380),(1668,11437499272096421175318),(1669,1121521114201555112),(1670,1711436585662947388),(1671,133605361016971),(1673,4722789871267900514333),(1674,76171292811814381505069212),(1675,810742502202212376),(1676,1053941280395296874),(1677,98967590625448),(1678,927840490828922958),(1679,1035941169227751463),(1680,2373311826293802140042169214885894),(1681,123154966257689),(1682,136905372401833),(1683,9335137981520594567344),(1684,9335174027362258354361),(1685,111834825621627466419028018),(1687,119857236893723),(1688,86446239585475346231984142),(1689,16175079569),(1690,3948013102774603743254),(1691,3039519),(1692,1292596872448065586),(1694,8265123242997524987979),(1695,4421951568671201013072014170390557),(1696,810742502202146832),(1697,1035926881885814886),(1698,4665330586136624708362962993537056),(1699,1630414672786972714),(1700,539780546702720620008397299759),(1701,1085495067438088337),(1702,576512435457507387),(1703,133605361328329),(1704,133606300934298),(1705,233104854622302),(1706,10551960980966120595481),(1707,1819518574713471015),(1708,1008919572671488015),(1709,41875225666782005104206695762565955729),(1710,614092315121309640780722897103),(1711,91282533492991351870316558),(1712,109412398870107956040917039),(1713,12081062027),(1714,10551947470166701637649),(1715,76171477324297712480788658),(1716,222109000056931),(1717,123617129618052973334986786),(1718,108203325476538538166509615),(1719,114363102445583),(1720,1914089222441812010),(1721,20106601885204116591857456178595725346),(1722,8560244127685135614088),(1723,1085487920612253835),(1724,14351864159359312551942),(1725,1121530463808970936),(1726,4612194984015730294826),(1727,72846304049984285953097870),(1728,1085497267669303441),(1729,1085496716705767594),(1730,1085496717511073962),(1731,123708950970513),(1732,123705796829329),(1733,1396207703839662130),(1734,28411970635968100255842318),(1735,123709286514833),(1736,14351864157160289263626),(1737,1121528813467541680),(1738,13872496542763753201720),(1739,827006211235443371109331189807),(1740,1950102071508418577),(1741,13356510121307851415599),(1742,132506722099345),(1743,11437526291494759424041),(1744,767614100285683728870908674075),(1745,174245343079428345645767602044337928880162),(1746,59822521789457141373682874577469112358),(1747,247607957310063223079140941863),(1748,16241614998),(1749,1089956881932107809),(1750,262474119626695491017844785186),(1751,132506251952273),(1752,14942159963120948363279),(1753,1139543212648169648),(1755,1139547610023395488),(1756,1292559484488859662),(1757,8634085101539662078048),(1758,8670987648569691422859),(1761,936862535235256395),(1762,10551947481162623344672),(1763,1085495617529675945),(1764,139103322120337),(1765,9297861641219789971484),(1766,28411490944058791521599502),(1767,1049431081818857606),(1768,1080987064529297504),(1769,10551960991960700026902),(1770,9335169524304802873450),(1771,1008921229322158224),(1772,1080983767806246939),(1773,16174915729),(1774,3948040130970779885582),(1775,76171292811814381907820750),(1777,136905372786872),(1778,1932094270068727822),(1779,1089999768255258790),(1780,38689205319406831163146266),(1781,53198971783200660266270860),(1782,134702188298408),(1783,14631002247),(1784,6107349019),(1786,55617266144289887205113992),(1787,62870046285209169762017416),(1788,38689869402176441069002778),(1789,8634085152673193787467),(1790,12987588745133709246496),(1792,959354691829022856),(1793,8855491110951476633678),(1794,810742502202245148),(1795,1080962878159519856),(1797,9298244509318241558704),(1798,6493974569610265067601),(1799,98967926169768),(1800,85768417001505),(1801,108203104088588605979025455),(1802,1053910490579599466),(1803,708172432675113965813150113824),(1804,708167596529113642929278541856),(1805,708167596529167687775148523567),(1806,1085492316847087784),(1807,139103456174248),(1808,72544182901655031775617067),(1809,123155772473377),(1810,1139544862251368629),(1811,9150666051479267508358),(1812,94909606117808148738621487),(1813,94909975115782900746747951),(1814,79171347234849),(1815,138554572284001),(1816,1080992560945946667),(1818,131953543487632),(1819,113253590360079),(1820,8855364976073895190575),(1821,10551893426970166534161),(1822,1288082823701569558),(1823,927820694585720865),(1824,1080949682677350433),(1825,85771570864144),(1826,8855139796090580492315),(1827,8670956114573656211590),(1828,37782510941179011878010897),(1829,981883686357368922),(1830,85772108308513),(1831,1139543212648358057),(1832,136354072559643),(1833,79168729899023),(1834,98967925956720),(1836,747788327321254800621033611302),(1838,138553095847963),(1839,8929075406574271570034),(1840,1058470171944542346),(1841,981888633891168346),(1842,76473745663672969002844328),(1843,62265435670816832381779990),(1844,1139543212648317100),(1846,76171182131337843545833642),(1847,623997044398305785206686875866),(1848,86446239531432149898231830),(1850,8929151952371149709393),(1851,1135035757279698987),(1852,1135039612953878697),(1853,6789194545029046280331),(1854,76169115848285464615452828),(1855,119857236885531),(1856,515045322516402917370663878790),(1857,103366442352689),(1858,86446239585475346231984150),(1859,4722929496602325114974),(1861,9150512881256066572303),(1862,12765583798204147130397),(1863,1013423726149181585),(1864,123705595469969),(1865,9187573055373639852232),(1867,981868291314892833),(1868,1288079523153321998),(1869,86447494243329625943932975),(1870,1134992876326101017),(1871,1008892084880678937),(1872,8264992619920727711840),(1873,828761849050955933),(1874,76171182140359338062487722),(1876,1837511533753065478),(1878,132506923409581),(1881,103364830896177),(1882,846777896358117521),(1883,623994324019996167825358405792),(1884,133604958683314),(1886,55616380669045303061651592),(1887,1269907),(1888,134156727787698),(1889,56825306493165181198278796),(1890,62871558931738411075223692),(1891,614091105900292572028834799814),(1892,13208337187767570735142),(1893,1139543212648317117),(1894,138555110105273),(1896,16309248023),(1905,139104530112690),(1906,936862535571259531),(1907,1094498418536603798),(1910,986399382424469655),(1914,623997044361407779714067169424),(1915,1612371136950886438),(1916,13208544363248182157350),(1917,1049465170840576134),(1920,11585483105583132950578),(1921,1013430326843285711),(1923,129208120115407),(1925,16712106145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x456238852708ed 0x66c69f434788d6 0x3454653801b11d6 0x234c1cd8347106a) (w 0x124e06480f101c2 0x1fcc3e78d2f1b31 0xc640cd81bf0caa 0x149e46988350ef6)) (q (w 0x2ce4475857b09a1 0xe2423b85eb1d0e 0x130c0db8a7509ea 0x124c31685f90a4e) (w 0x75407088ed0cd6 0x3a0a249c0c901e2 0x29440a864f05fa 0x398c204801b034a))) (q (q (w 0x10ec064819b1a0a 0x377c475857d1586 0x239420484cf01e2 0x38447688d30926) (w 0x3a1c475452783aa 0x19ac59585eb16ee 0x2b1c2fc80e111da 0x8fc26583cf03aa)) (q (w 0x124c0788bf30a4e 0x9ec48f40e18192 0x32459a8af113e6 0x329c0df8e9a81e3) (w 0x29f42b584f7056a 0xe7c3a7874b12ea 0x220448f88611cee 0x6c47988e31a2a)))) (q (q (q (w 0x19bc078423f8192 0xe6c61f892b0882 0x23cc11f84bf0986 0x38447181d5124a) (w 0x26a4201879e81e3 0x247c1cf82050e96 0x23cc07889011bbe 0x38447181d5124a)) (q (w 0x2a9c40140f18192 0x1d3c0cd81bf12ea 0x11042358645194e 0x32b442288811656) (w 0x8fe06488f311c6 0x298a13dc7cb1255 0x11040b280990d8e 0x263c40184770232))) (q (q (w 0x29d427a842b0712 0x238c11f84bf036e 0x32407880e111e6 0x2cac7178398847f) (w 0x3c411f8bf31202 0x32407081d511e6 0x3c66dd88fa81c3 0x3a0eacc2515e1)) (q (w 0x26c4ef423f8136 0x124e5ca8b848733 0x32457886451079 0x130e0648b3513e6) (w 0x3a12293c369004d 0x130c220847b0232 0x18b606487db0d1e 0x1a3c3f98d2f154d))))) (q (q (q (q (w 0x18b606487db0c5a 0x10c621881bb09e9 0x255a327c36b1301 0x24cc41b46518192) (w 0x11dc0ad8359107e 0x27cc3988441198a 0xe7c59a87db0986 0x3a34419468d8192)) (q (w 0x812363c8d511a6 0x2faa36ac8f91a7a 0x3ec2fb475b8a4e 0x140c3b0c47b0dc2) (w 0x1f2e220877b987e 0x32459a89f314c6 0x1f5607084c70992 0x20cc58480eb161d))) (q (q (w 0x34c2430c0c911ae 0xdfc230886107ca 0x127427684eb1bd2 0x1a3c4d386d514c6) (w 0x59459a87db13e6 0x275c0c943e58192 0x4344a446d58192 0xf6c5f484cc90c3)) (q (w 0x1142461cb5d0a02 0x11ac266445186a2 0x24ce4e58b2b1a06 0x25260648d13106d) (w 0x120c596858f0b8d 0x13642048b710a5e 0x20e4418883f1076 0x1d3432286c71086)))) (q (q (q (w 0x255c3ed87530f2a 0x23522c7c0c909c6 0x254e47c88e50f0a 0x23b446e87851231) (w 0x386c33886c29377 0xf92361c0c911e2 0xf964a986c30bb6 0x19c447087851c29)) (q (w 0xa9c192834093a7 0x13347718a1f1332 0x388c726828b151a 0x1b0c4e983e50336) (w 0x6c2d5864712a6 0x2b4429349e38192 0x3844f184bd1396 0x19c44e988f093c7))) (q (q (w 0xc9415349d392a6 0x17cc5f489cb16fa 0x278c28185f108b6 0x8b41864a0181c2) (w 0x1d3c4ba86911c2e 0x283606481650936 0x34c4507c9b90619 0x2834475822d1a5e)) (q (w 0x26b40cd81bf18e6 0xa3c2208a0108a2 0x278c28185f30be2 0x23524f1c0c90036) (w 0x280650188f90d1a 0x11ec2fa8127054d 0x387c0238742941b 0xa9c08b8b7d0be6)))))) (q (q (q (q (q (w 0x3934506845b08d6 0x254c1f2819b1c46 0x38944e58a030036 0x45e06480e113c6) (w 0xf96470866f11b9 0x1d0e48e866f1231 0x254e478866f11d9 0x2834509c0fb0255)) (q (w 0x283623d80330bea 0x234c69780a50eb1 0x23c23acc0c9049e 0x19bc1f287430f0a) (w 0xda423f81190eb2 0x116c15385f30a06 0x6c4dd8a0d0882 0x140a3acc0c91c4a))) (q (q (w 0xd4c1a885f1187e 0x278c3ac81168f0b 0x6bc65b411781c2 0x2bdc018812b03fa) (w 0xcac281875b131e 0x23ac6a488e88eb3 0x1f6c3a68a6311a6 0x1d64610875b8192)) (q (w 0x191c2d5801b13a6 0x1e1422d8441098a 0x32408b80e117d6 0x131450187d48eb3) (w 0x1f560708759022e 0x13dc3ea8cc311d5 0x280c153801b0be6 0x1e1422d87591c4a)))) (q (q (q (w 0xcac331857b17d6 0x3240708117098a 0x235433888e0822f 0x2f9c33887508eb3) (w 0x1f5614382810f0b 0x392c68c8ddd17cd 0x2e5c1408c731c0a 0x2adc22a8a8d0516)) (q (w 0x18541ab8a571396 0x45c30b89ff0cb6 0x26ee06480e10036 0x59424d89770e9d) (w 0x37324e9c0c918e6 0x205411681f1023e 0x274c47588e91132 0x140c63987610882))) (q (q (w 0x149c0cd81bf037a 0x26ec2288ad1135a 0x38400d81170c2a 0x2cf436345278192) (w 0x68473346c78192 0x20f24ddc0c91066 0x1f6c346868f1c7a 0x280c50089bb0192)) (q (w 0x1a3436188e48d1b 0x32423d81190036 0x130e50184c28d1b 0x20d447681a10875) (w 0x19443a984c311ca 0x280c34684410d8e 0x130e29380e11396 0x10c4316819f0fe5))))) (q (q (q (q (w 0x1f6c3478d55102a 0x93c46988351132 0x19bc400462d8192 0x263c27a81bf126e) (w 0x1a3669a8aa70232 0x13d41ff840307d1 0x25d44d4868d0336 0xe7c0b2874f0e96)) (q (w 0xf943a1895314c6 0xd443bd84410c5a 0x149c26184510192 0x100e07081170c2a) (w 0x8b452c867111f1 0x2392261c0c90036 0x298c293c8f10ce2 0x130c13686d913e6))) (q (q (w 0x1d6450380a503e2 0x308400d875b1436 0x3534469462d8192 0x280c6a6468d8192) (w 0x26044d946c38192 0x123400d875b06d2 0x1b0c47288ed16e2 0x17ac3168a030d1a)) (q (w 0x131430a877b0882 0x3842018beb0992 0x1d5208bc0c9022e 0x2d7449989ad0676) (w 0x114449944038b26 0x100e2c98b5d0806 0x32bc2fc80fb0be9 0x66c0df81bd0262)))) (q (q (q (w 0x11dc61f838909ea 0x7b2098c0c908f6 0x123628083690f26 0x20d43f9819f1625) (w 0x18b606488d3014a 0x18b21adc1bf06b5 0xd6c0988441049e 0x245433789108263)) (q (w 0x7c42db88a2849f 0x26a41f5851d0a2e 0x66435e86bf1552 0x1d8408c835909ee) (w 0x16de064847b08ee 0x1d3c4ba87411305 0x93c2db844114c6 0x4c41f2895302ca))) (q (q (w 0x272c246835b18e6 0x100c00d84c1097a 0x4c606480e1022e 0x163e501858f1291) (w 0x16de535897d1cb1 0x102470d81a11361 0x234c472883511da 0x11ac26683c30b1e)) (q (w 0x230c5018b2b0882 0x191c201813108a2 0x38408b801b0abe 0x2d841ab41318192) (w 0x23622c7c5931782 0x29447088dd16ce 0x1a3c55481650332 0x18b606487db1392))))))) (q (q (q (q (q (q (w 0x294204876d16cd 0x23c447288ed11d2 0xd6427b862d11a6 0x11ec23b87610232) (w 0x13142c78a030036 0x131c1958357091a 0x45c07081310992 0x1e54596462d8192)) (q (w 0x146433187690af6 0x1fa2346c4f70bd6 0x2f02363c2a71332 0x1a3436385f30cb6) (w 0x20542db81af0092 0x23a444381f10a5e 0x23c447288ed1132 0x110422d86c311a6))) (q (q (w 0x163c1ab848d0c5a 0x131426484c70656 0x38408b801b0262 0x103440041178192) (w 0x11ac23b41318cde 0xf6c2a4851f06ae 0x387c5f78ca90a06 0x2b8c3ef82f719de)) (q (w 0x45c30786cd0c76 0x230c68140e181c2 0xa042ea411788a2 0x18b60ad86f88b6f) (w 0x152e281854b1a0d 0x2e0a316c0c90c59 0x3a1c5788a870bf2 0x31aa346c39f166a)))) (q (q (q (w 0x27cc4ae46c39a06 0x22dc45688af166a 0x1be606480e1105e 0x1be2346c0c90d19) (w 0x38445f88bd0cd2 0x9ee51a827a8df3 0x2cd44f98c510935 0x32413d882f02b2)) (q (w 0x1be468a80e10d86 0x1b0e07088af195a 0x22bc4178a9d1765 0x2cac22081bf01c6) (w 0x2b446538ba90336 0x133c65680e10d26 0xd1c74946938d86 0x22e43da87ec868f))) (q (q (w 0x1be645688b7105e 0x1aa40ca81710179 0x171425187a112ea 0x15f4335840d04f2) (w 0x20d447588ed0fe6 0x31cc37c88d311e6 0x3240df819b01c6 0x3843498347194e)) (q (w 0x38e26786c3195a 0x134c595801f067d 0x38c68a8aa1194e 0x5c626786c3195a) (w 0xcfe3fc81f10fd5 0xf6c0b8897b158d 0x2cac550801f09a6 0x32b436180e31a2a))))) (q (q (q (q (w 0x5c60ef8c9481c7 0x29d21a3c46b1d71 0x1d240ca44a3982e 0x160c2b244cf8192) (w 0x117c15a8b0909ee 0x3bc1458a8d0996 0x26a466284d91b2e 0x2d1c4f98a870ea6)) (q (w 0x22c45798b3512ae 0x6c45985db0946 0x22b445b839f01c6 0x32407088bf0cd2) (w 0x140c15a84928acb 0x22fc45e86690aca 0x124e07088ad116e 0x365a251c4a31cdd))) (q (q (w 0x132c3368ddb1356 0x6c1cf8b8b1162 0x32445688b7117e 0x235433688e28acb) (w 0x140c15a85648b07 0x38c24980e10946 0x159a249c0e1115e 0x128e47188db1c06)) (q (w 0x1a32078c0f11201 0x22e445688b70cd6 0x22bc24980e1117e 0x13dc52f449381c2) (w 0x2f141cc88b48acb 0x26b427488930fda 0x38c53a81b706b6 0x22f433488ad0926)))) (q (q (q (w 0x32400d80e1117e 0x120c1398d7289d3 0x10245b8879b0b7e 0xf541ed8ab71172) (w 0x136455084cb0786 0x269c3ca87b71552 0x224c3ed89571392 0x2fcc6ef88b1116a)) (q (w 0x22f4334801b09d2 0x22b445988ab117e 0x32424980e1109e 0x6c5e2839889d3) (w 0x2e2c3f688b90cd6 0x22fc45a889306b6 0xe6c25f80e1115a 0x13a406480e314ea))) (q (q (w 0x24440f888a281c7 0x2cac2f58ac68733 0x2f6400d439b96ee 0xf3c1ed8a8d0aea) (w 0x22c4336839b0192 0x38445f88b51126 0x377c55084cb079e 0x124c27480e317e6)) (q (w 0x38bc6e8890081c7 0x13d40cd8bb28737 0x6c04d83e907fe 0x26a41ad80c90fda) (w 0x12643a7874b12ea 0x1dec45b8441073e 0x131425e84c1115e 0x31d2249c0c91396)))))) (q (q (q (q (q (w 0x2f14337852f14d2 0x26c45e84031172 0x6c07088ad0fda 0x342a201c0c901c6) (w 0x319c3668ae117de 0x7c4201860f0933 0xd6c00d848d116a 0x38c26289cb0926)) (q (w 0x3240708893115a 0x22dc28181d48807 0x22b471b8ddc83ab 0x124e45b88af0036) (w 0x384064882f1162 0x1f2c57844cb8806 0x131c45e8671116e 0x100c45884cb0992))) (q (q (w 0x38c07088ad115e 0x384249882e8997 0x37c0ea44938192 0x22e4339849317d6) (w 0x38c265860f0e16 0x100c45888ad115e 0x38dc4aa40df81c2 0x6c08b88b90812)) (q (w 0x22b44578aa1099a 0x114445888bd0ce2 0x38407188c3105e 0x45e20180df0192) (w 0x182c21d81191055 0x61a0eac0c90812 0x263c03784938276 0x9bc1a080dd01a6)))) (q (q (q (w 0x218442880830452 0x7540d387ed0092 0x221c40781af0c9e 0x22d40f8852f1c6e) (w 0x6c45c8409091a 0x37c44988ad0b1e 0x100c45888bd0ce2 0x3845f584c70992)) (q (w 0x32407181170656 0x183c2288ac681c3 0x12645f541178e16 0x3843078ccf022e) (w 0x37e071840301be 0x374a070c0c91391 0x38e08f80c913ae 0x1dba08bc9750f11))) (q (q (w 0xa1c27041d58192 0x11463078ae28807 0x3322246ccef1cc9 0x126606f8b2b1542) (w 0x218a265ca9711c1 0x1ef2270cc8d14c2 0x64a274c30914c2 0x3240cb41938192)) (q (w 0x13be06484ee832f 0x652275c0c909d5 0x3240cc41958192 0x1276064849c8333) (w 0x13b224dc0c90935 0x32427344ed8192 0x127e064849e89cf 0xfaa1f4c0c907d1))))) (q (q (q (q (w 0x3241f643eb8192 0x163e0648a2687db 0x2bea305c0c91439 0x324587468d8192) (w 0x1aa60648b528d27 0x199a361c0c912b1 0x32459a46678192 0x1d0606487da8df3)) (q (w 0x2d3a3a4c0c9168d 0x32459d475b8192 0x6ae06481aa8ed3 0x257a00dc0c90035) (w 0x3243c8476d8192 0x191606486448edf 0x259a3bdc0c91691 0x32430147918192))) (q (q (w 0x1e4e0648c4e8c07 0x2e023d0c0c912d5 0x3244d747b58192 0x1f2e0648b388f7b) (w 0x35123edc0c91a61 0x324680482b8192 0x2126064884890c7 0x3552443c0c91369)) (q (w 0x3246a948c38192 0x24de0648d7c9267 0x2e7a4a4c0c9151d 0x3246d149558192) (w 0x25660648d8c92af 0x3012315c0c90c55 0x3244ef495f8192 0x25ae0648de892cf)))) (q (q (q (w 0x25da23cc0c908f1 0x32458f49778192 0x25f60648df892f7 0x26524c0c0c91c2d) (w 0x32474349958192 0x26be0648e189357 0x2c4a4d8c0c91b99 0x32426e49b58192)) (q (w 0x26ee0648e8489bb 0x399a4e4c0c91ce1 0x32466c49d38192 0x1e6e064879a93af) (w 0x374a4efc0c91665 0x32456c49e38192 0x28066f287408193 0x19b4490870b1251))) (q (q (w 0x7c43054a0d8ce6 0xd5c2388f0a942b 0xcec5464a1d934a 0x31a250ec9a5143a) (w 0x2874632854f169a 0x2abc24c4a1d8846 0x2d446348c63144f 0x10bc53a4a4f943a)) (q (w 0x29864fc8a4e94bb 0x1f4a534c2f718a5 0x38a418583e90b2e 0x1aec35f89b71352) (w 0xc640cf8157032a 0x29a444688bb191e 0xffc568884118ee 0x29844948a1d11be)))))))) (q (q (q (q (q (q (q (w 0x293c52e84350ffe 0x293c21a87ff0132 0x2a9a50eca1d11be 0x224a527c7010d1e) (w 0x7c4521482b9056 0x364c2a7843e94bb 0x29861408c5c887f 0x95e2cb82570ba9)) (q (w 0x183c31d854f1395 0x2e2c21f893494d7 0xc6445a443f86a6 0x29ac21f49359076) (w 0x269406f443f943a 0xcec54683569503 0x33bc06f82b5134a 0x2a5e2cb8502951f))) (q (q (w 0x134c2ea8543056a 0x29ac0db84f3167e 0x2a3c5408281151a 0x287463b843f197e) (w 0x20ba21fc43f155e 0x22bc45688b708d2 0x287660e863e88d3 0x176c3858c69155d)) (q (w 0x28644874a6b887e 0x24d649a8a25116a 0x286621485c909a1 0x2a060c9894519d1) (w 0x2424c801f1791 0x11b422e8ad1000a 0x6fc321863f0a86 0x11ec19c870b18d2)))) (q (q (q (w 0x126621f85db14d6 0x3f422e846d1e15 0x126421f85db14d6 0xdd42a18b3e951f) (w 0x1c2c019847718d2 0xdd6547843f0bb6 0xf3c1e086091e15 0x4ac00480ad07f2)) (q (w 0x12640df81bd0066 0x29ac0db8cad151e 0xdd42118c630a0a 0xdd621f85db0e16) (w 0xdea24cc099032d 0x1e641f54609805e 0x2a3e2578bfa8f33 0x1c6254ecc19093d))) (q (q (w 0xfaa54fc4850916 0x272c26f4aa786b2 0xd8c2508c829587 0x2ba41f544a19586) (w 0x2b6605483fa9587 0x103c570c75309d9 0x18fc2a78bfe95d3 0x2941f54aed8c86)) (q (w 0x158e2b1826895e3 0x2fa57ac40109d9 0x27f41f540bf8826 0x1566608855895f7) (w 0x1a12580c1570329 0x36e40cb4b098236 0x972589c097161f 0x27c42764b1f810a))))) (q (q (q (q (w 0x2cb62cb8cb89643 0xc8c0be8a8b191d 0x82c4af417d864e 0x253c116851b05e6) (w 0x11842318b1b06be 0x1cf4225834d0696 0x19ec00086f70e3a 0xb8c14c82911b62)) (q (w 0x2aac48981f105ca 0x127405280a111be 0x1bcc3db89650332 0x19443a4868f0e9a) (w 0x22940ea87410cce 0x54408c886d119a 0xa1464740018ce6 0x4ec08880d30aee))) (q (q (w 0x4490434d8272 0x4fc73d40018516 0x223400080d3008e 0x5a403b88bb11de) (w 0x208402a808300de 0xbd464740018ffe 0x2a2e142814f0e7b 0x2cce1a680d304fe)) (q (w 0x21040bc808b1515 0x1cf617c873c82f3 0x2ccc04581790682 0x1c6c015802502fa) (w 0x1ffc41080f90002 0x49c38d40019082 0x5e642080830252 0xc8c64782851bd5)))) (q (q (q (w 0x5e41a68187064e 0x3d416741799082 0xc8c6478047029e 0x25820bec73d0682) (w 0x30c1428c8f0222 0x124c2bb40c382fa 0x5e4061808b064e 0x20843ff88410002)) (q (w 0x66c0d281a70342 0x30e4c783568003 0x11cc0a080dd07aa 0x22c1938577030e) (w 0x31ec647417984fe 0x5f60bc873d0222 0x5140c380471cbd 0x5f60bc873d02fa))) (q (q (w 0x4440bf8eb5191d 0x3a8c647434d8e7a 0xd340a28047019a 0x3360bc873d02fa) (w 0x69c0d087ff1082 0x36a20bcc0010336 0x2082000c1790002 0x199a000c001034a)) (q (w 0x5f60cc817992ea 0x23f41a6c19b1b11 0x369c17144938002 0x124c0d187fe8e7b) (w 0x9aa249cdab1042 0x3fc47e49619b4e 0x67c42040ff8002 0x3fc21a87ff14ea)))))) (q (q (q (q (q (w 0x447e819b135a 0x15ec3e9876e81ff 0xc6443f88ef08f2 0x21047148aaf02ae) (w 0x1dbe45d8e9106b6 0x79c53a8af709e9 0x21044b3826b1226 0x1ffc13c819f012e)) (q (w 0x273434887c50ede 0x19ac49986670ca2 0x447e819b1252 0x248444688a50926) (w 0x67c3ff40ff81fe 0x13144e5884106b6 0x600088fd01fe 0x157207fc0a91bed))) (q (q (w 0x8b43ad449383c2 0x13bc4f883ea8abb 0x2544fa44ef8812 0x25c3ff8421111b) (w 0x9e449e49f194e6 0x19c45068926927b 0x20a641483e8941b 0xfa242fc85f07f9)) (q (w 0x1d544e547298e52 0x8cc2a384669517 0x8ce1a883550852 0x1f02214cdc71901) (w 0x25946064467881a 0x26457d84988f83 0x7c414d87a495f7 0x924121830a8f4b)))) (q (q (q (w 0x9264fe83e88487 0x1e92599c9ad1395 0x2b442e84b3589f2 0x2ce625780de966f) (w 0x12bc4e584f31779 0x2cf614d897a9677 0x224a5a3c0970329 0x2d266af88b512ce)) (q (w 0x22ba5a6c9b90615 0xb2431f4a819502 0x2a064dd8a808593 0x13425a7c59314ad) (w 0x238a268c56f079a 0x2f6c37c4b518cd6 0x2d5e052819896a7 0x17525b0c19f18f9))) (q (q (w 0x26b453a4b67884e 0x2dde2a385d696e3 0x2df6046842d01b9 0x1d2231ec2f70c79) (w 0xe1c01e4b8194fa 0x104c05f8229041e 0x9e413586df0d4e 0x104c276403d8ce6)) (q (w 0x32400980be841f 0x2fe21889ca8027 0x3260f1861d0b49 0x272c25e85451941) (w 0x1a9e0d88b70870f 0xfa25c1c7310e81 0x38ec4164b8b872e 0x66c0df81b70fd6))))) (q (q (q (q (w 0x9b47108bc4971b 0x1743874b9584d6 0x191410280eb08c2 0x65400a874d12d6) (w 0x55c3b487410d1e 0x1c3e3c98c6106fe 0x4d25cbc3c50749 0x3ac07281930d5e)) (q (w 0x1d5c59340e58896 0x112e43188a6826b 0x222a357c5fb0f95 0x13d40df87fd012e) (w 0x376424e4b9f87fe 0x23ea5d2c4af11da 0xf144b14bad9962 0x4dc340837f090e))) (q (q (w 0x1ac418a80b90a7e 0x1afc5238959161e 0xa640f48da70d7a 0x1b540f786930522) (w 0x3224178811f0322 0x232c451888b1172 0x248c41f890710d2 0x1ff40db819b173e)) (q (w 0x2eb40de881f037e 0x42c0b940b991f6 0x1aec4f98ba4826f 0x6dc41f8155032a) (w 0x23ec5d68b9f0336 0xe410480ba8d03 0xc7408589630076 0x232c0bb81730636)))) (q (q (q (w 0x22e201cc90710d2 0x2ee0bb803b8632 0x20fc03e81550336 0x5de0df87fd036e) (w 0x1acc0bb86811249 0x2e7c0aa81950d76 0x2eb40db883f0336 0x2e94492415591f6)) (q (w 0x65435d89f3036e 0x23ec5d68b9f0336 0x42c01d817482ef 0x207c0db883f0077) (w 0x65435d86b3037a 0x2442340cb9f0336 0x41c2a4868506ba 0xb9c55781330c86))) (q (q (w 0xe44ed88ed016e 0x124423f8119093a 0x20fc0df87fd10d2 0x18a40de881f036e) (w 0x1aec4f986b302aa 0x1afc35286bd0d62 0xd3c3a28719032a 0x1cdc20a87cd06b2)) (q (w 0x2e40bb86810d56 0x2eb40cd89071196 0x23b20aac8fb173e 0x27cc1bb8aaf093a) (w 0x2ea1aec1950d76 0x5dc1ae81550796 0x2e7c0ca86bb0d66 0x2eb40db883f0336))))))) (q (q (q (q (q (q (w 0xc7434a40bb91f6 0x322405d41558636 0x2ee47d8bad036e 0x23ec5d681b71911) (w 0x23741f1851a82ef 0x222c5ac891103e2 0x14b42aa85491146 0x2aa405d8397167e)) (q (w 0x66c0bb81950d7a 0x23ec05c8bad173e 0x23ec1f08a268637 0x2dc099435d8636) (w 0x2de085813708c2 0x41c32c873902a9 0x276c09985610406 0xdfc1c1851b0a2e))) (q (q (w 0x46405b8c5b0702 0x176c23b847b06b2 0x126c49284df0882 0xe9c56389cb0bf2) (w 0x232c488835d172e 0x6fc3fe890710d2 0x6f440f81b7107e 0x1acc05d83c50172)) (q (w 0x1ac435d89e713e6 0x5dc0ca86bd1552 0x23ec5d68b9f0336 0x271c46e40b78636) (w 0xd761ff8407026f 0x2ec1cb83ff026d 0x4244b14137816e 0x276c099807f0406)))) (q (q (q (w 0xd3c3a284910072 0x110c08e80370042 0x249424d8921040e 0x2abc4e588ed01be) (w 0xd7409b83e107c6 0x21a4465831b016e 0x20fc0df87fd120e 0x18a40de881f036e)) (q (w 0x2ec1e283970172 0x1ac435d89f30d66 0x65435f86a50d7a 0x2eb45cf819b02ee) (w 0xec386403991f6 0x241c465835d0077 0x6dc41f81bf0ffa 0xf141cb81bd103e))) (q (q (w 0x65435d86b30176 0x2eb45cf819b02ee 0x1c4433a872311f6 0xea03fc0b90c52) (w 0x20fc48388cb080e 0x2e7c0ca86bb0d66 0x196410181548077 0x13f424d856101ca)) (q (w 0x2abc2fc85db11da 0x146c28b8ac709be 0xd2c1c0837f06f2 0x244401d841506ee) (w 0x19d439a864700fe 0x1c4439086c90d96 0x1ff448388690e46 0x207c0db883f037e))))) (q (q (q (q (w 0xf1405c8629037a 0x1aec4f389f30176 0x5dc0ca86bd1552 0x23ec5d68b9f0336) (w 0x15420d88dc8077 0x6fc1ff803b0072 0x2ec1cb88fb175a 0x265413a896280ff)) (q (w 0x222c084810b063a 0x12bc67e8173124a 0x1fc20383a111da 0x1acc1e281bd103e) (w 0x66c0bb81950d76 0x1f405d8063173e 0x6dc41f803b0072 0x23ec5d681bf0ffa))) (q (q (w 0x8c0a1804e8073 0x14a41fd8213018a 0xd9427a8643072a 0xf1c286403b8a92) (w 0x18e5c0856a809f 0x1fe47681651171 0x2de12c866115f9 0x1d6a05dcb650ccd)) (q (w 0x25d40cb40c58536 0x4264dc896c81cb 0x1d02085c29b1186 0x26e40cc411d8cd6) (w 0x137a099c96d02ae 0x4de2108973177e 0x50e4a281651539 0x35c06c81b900a5)))) (q (q (q (w 0x1b414581559a96 0x5ce1fd836f07f2 0x36a0a1c14311dd 0xd5c0d98a1f00a6) (w 0x5541e8825b0126 0x1c6c14585d716ce 0xfec1b1836f07f2 0x19cc56e405382e6)) (q (w 0x55600081bf11fa 0x23f4137867312bd 0x7c40aa84f501b2 0x246c477822d114a) (w 0xfe464383b900da 0x244c00d88bb0a0a 0x14c49083fb06da 0x2c7419b80da82ab))) (q (q (w 0xd5c50f8643167e 0x5cc1d5814282e7 0x284428d89270a5a 0x199c4f98aa912ea) (w 0xd641cb86f901c2 0xdbc0aa871b1176 0x14c49088a503e2 0x6c00083f906c6)) (q (w 0x50e1fd836d1226 0x19cc49384a111f9 0x14c49081430cde 0x259a029c3fb06da) (w 0x229400d809704f2 0x128447e86730287 0x244c02987ff0b56 0x50a0aac3fb06da)))))) (q (q (q (q (q (w 0x244c0aa89270cde 0xfec029836d0ffe 0x5560008adc8287 0x5440b28be111dd) (w 0x14e213805282e7 0x285a0bbc1791305 0x5e40ca425b8232 0x7b4593884082f3)) (q (w 0x6540f388ef02ae 0x25d4489826d1b8a 0x433386dd13c2 0x157c283822d014a) (w 0x248421f89268637 0x23ba18ec66b0cd2 0x21042578157099e 0x23f418e8929098a))) (q (q (w 0x2294000831b141a 0x26b218dc01b014a 0x119a1a5c9cb1676 0x24841ad87ff15de) (w 0x272c25e84af0696 0x1314420815707c2 0xd3e19a8b328697 0xc6e18d834b1235)) (q (w 0x23bc0ab84bb1081 0x199c4ba8dc5032a 0x418d88fd141a 0x13b218dc01b014a) (w 0x21040d780cd1cea 0x20840ca815102ae 0x46408f875312ea 0x19b449886510cce)))) (q (q (q (w 0x2941f088a50002 0xd2e18d89290036 0x23bc0ab84b11081 0x199c4ba8dc5032a) (w 0x24a41a588fd063a 0x6c00080a50636 0x59425888ee8637 0x1ffc74788208697)) (q (w 0x6540c98097023e 0x1ffa1a5c0010696 0x65441080970ede 0x22ec00081571186) (w 0x19443e2801b114a 0xd76333869112ea 0x25d41ae834b1081 0x237c00d88a50cce))) (q (q (w 0x1da21a5c8bb0636 0x2084420811f02ae 0xd2c4948b45098a 0xc6c46f88a50002) (w 0x366c48d434b9176 0x26541378a8b0baa 0x14fc362809d03ca 0x369c18583150d2a)) (q (w 0xa440f881e903de 0x249c17882e105c6 0x2424466870b0846 0x47c00d800110da) (w 0x1aec54389b702ae 0x208446186bd0d16 0x229418d88df168a 0x272a1aec4c51082))))) (q (q (q (q (w 0x182c0f889130076 0x6fc3ff809704f2 0x47c00d800109ea 0x270c4528b451042) (w 0xd74490866f124e 0x237c1a5831d1252 0x210201dc8bb0636 0x27c425d819502ae)) (q (w 0x24a4000815511de 0x25d445d831b11be 0x23f4506801b0cce 0x4c01e41558076) (w 0x6bc06687ff04f2 0x35e441088410d2e 0x464091815102ae 0x23342c78195132e))) (q (q (w 0x1a8c452800110da 0x199c4ba86510ea6 0x351a009ca0d0036 0x246c53d822d0afa) (w 0x5440b2817311de 0xffc3bd84fc807b 0x33843b281f10a32 0x36c44898143026e)) (q (w 0xf43b4812104b6 0x4c04a80970ffe 0x3845438aa902aa 0x21b446689210df2) (w 0x237c00d88a50002 0x23f450688bb0636 0x14c3ff40138076 0x237c00d8095012e)))) (q (q (q (w 0xf600988bb0636 0x4d41dc896f0e35 0x11ec226845903ea 0x23bc420858f0232) (w 0x5e4000816502ae 0x23f45068013007a 0x418d88df0076 0x19c04940019176)) (q (w 0x36f2009c0db01ba 0x1ca42e2403b876e 0x14e553847e807b 0x32ca066c11f13bd) (w 0x88c3de4135835a 0x50e04b8994826f 0x2d3a0aacc8306ad 0xfb20b9cdb30eaa))) (q (q (w 0x25c305425b814a 0x10602080d48637 0x274218ec1b901b9 0x11b422e434b977e) (w 0x27f412d435d8c7e 0x311c47d437993c6 0x83456043819936 0x22fc58088448707)) (q (w 0x24bc5d1831a8743 0x19c445843ab8fea 0x160a1e2ca590986 0x225a1e5c7590e16) (w 0xf341fd4407908e 0x24bc305441587fa 0x183c0fb441b91f6 0x42608486928843))))))))) (q (q (q (q (q (q (q (q (w 0x1d42236c1bf1b0d 0x2372248ce070cde 0x19a443b44a196a2 0x19c440044c38ea2) (w 0x55c0a144df8fea 0x145e33488e08287 0x19660fa8ee50a6d 0x26c233acdc71941)) (q (w 0x114c2fa46818446 0xbe41a044538c2a 0x83a34bc1b9050a 0x19cc574420f8ce6) (w 0x1aae0dd8d868d47 0x340a358c3531541 0x19ac4d546c986a2 0x1c463368c608d97))) (q (q (w 0x1dfa38dc66f0f35 0x19a42df4721879a 0x1ca633684ec8b7f 0x1aba277c67309dd) (w 0x108c50c46af8cd2 0xbe417a80068e6b 0x1ce61ed8ca88e6f 0xfe23a2c97317bd)) (q (w 0x11da3aac9390f86 0x1e0413647598bd6 0x4c405c476f8ad2 0x210c0ab88bc8173) (w 0x1ff2098cc890cde 0x24723bdc8010cde 0x1dfe42188f112ba 0x1e6e478866911e5)))) (q (q (q (w 0x1f3640186691001 0x1ffe45e8669117d 0x210a410c8290939 0x1e6c0ad88810cd2) (w 0x210c337883e9053 0x22e433788bc9083 0x2114335883e908f 0x1bc039858090db)) (q (w 0x160630285f480e7 0x22067268e9f102d 0x222e40a811f1131 0x23fc178811f0d51) (w 0x6e402848a5902e 0x22b20a5c14b0292 0x226a45dc8d302ca 0x33445848a5914a))) (q (q (w 0x2336472889b102e 0x65246fcd630471 0x26c2477c7db1cfe 0x1bc0b648fd823e) (w 0x244e66d88f29213 0xf2c489866d1bf5 0x47c3b449138736 0x1e4a48dc89b102e)) (q (w 0x10da490c1a70816 0x175c2ce8cc70712 0x22241f449278ba6 0x24a60938ebc9113) (w 0x9462b782510af1 0x2c0a49cc3590a35 0x35e06c80d7035a 0x9424a2c4091171))))) (q (q (q (q (w 0x1f7a4aec50116de 0x3b943ab49638c26 0xab24cbc36303ea 0x3b944e349ab81f6) (w 0xdb4505846b13a2 0x138614d84e09387 0x1754296857b0f71 0x269451347b98bae)) (q (w 0x31cc28a83ea93b7 0x12bc06f8c408a2b 0x27f64e289f19396 0x51a506c39f07d1) (w 0x39fa165c14d0596 0x67c41e4a199a5e 0x12c0094a478ff6 0x8b423c4013850a))) (q (q (w 0x2a761ac8af08097 0x2262214c4bd0851 0x11442464aa19be2 0x2a9e13c892288a3) (w 0x20fc42187a11075 0x2ba61ba886c95bb 0x1b5e4b786d7138d 0x14624e3c5db18d1)) (q (w 0x2c1a577c20d0406 0x1ada578ccb907ae 0x37a15bc44f056e 0x39e470e436786ce) (w 0x2ea45c98cc6963b 0x22dc27c88b49677 0x2d6665588a096a3 0x8da5b2c22d12f1)))) (q (q (q (w 0x115c5e742378da6 0x10c62188aae9703 0x11e25cbc52f1c25 0x373a5cfc8491b4e) (w 0x2c5c64b4ba58442 0x2c5e4e8836510de 0x155a5a7cb4f1339 0x25c3fe4ba9934a)) (q (w 0x2ed61d68a5e9767 0x294a0dac1b51b11 0x7d47634a538056 0x23c1ed825c9777) (w 0xeec6428574811f 0x19c43368e14977b 0x148c10f8c149783 0x139c2d786ae9793))) (q (q (w 0x20b2273c6510ea6 0x20e441783171ad6 0xacc3d945af904e 0x18cc67a853b111e) (w 0x16bc2c585fb0cde 0x1e9c2c487190e26 0x20e407088630d5e 0x1b2c3378831104e)) (q (w 0x19443db853b8bf6 0x210c33784830912 0x139c3d74589906e 0x19bc41b85890ca2) (w 0x30fa273c8430bf6 0x11042218835095a 0x117c3b384fb0c06 0xae42c5888f0d0e)))))) (q (q (q (q (q (w 0x209c41c88630d5e 0x17ec365866f1062 0x19bc31a8631041a 0x1eda106c5fb0f42) (w 0x16ac56e820d0ca2 0x210c2fd84e70cde 0x9bc0de8340841b 0x201431985c705ce)) (q (w 0x19bc247853906fe 0x3acc2e34443861e 0x1b1427d852f19ea 0x13d41ff8baf0d2a) (w 0x6f433788271072 0x20145a986030566 0x110c29d848708c2 0x1e543db830f0b16))) (q (q (w 0x83432888630d5e 0x210c2fd866f0d96 0x3a942b8420d89ce 0x25e46d88d688887) (w 0x792243c22d130e 0x75c3628db10dba 0x121c13982770d2a 0x2fd2243c22d1ac2)) (q (w 0x27fc2fa448f81be 0x1d6461044ad84a6 0x2bac5aa83570712 0x2e4c5ba89fb06ae) (w 0xd9a273c54315e2 0x172c27f85290b0e 0x10541ab453987b6 0x14ee1b686d6882b)))) (q (q (q (w 0x2dac0fa458981be 0x18fa2c5c0df0b12 0x113c308847b0b02 0x1d5c2d7c3570b03) (w 0x95c11c46118776 0x8e620c8d83075a 0x105212bc7031655 0xc9c006441586da)) (q (w 0x4541ab46318646 0x11dc28f8760822b 0x1b2e5988ca68c6b 0x2c4a381c33d09e9) (w 0xbc45924713823e 0x2d1a3abc11f0f6a 0x25840a14759833e 0x1e8658086bf139a))) (q (q (w 0x1e3a3d7c03b1cc1 0x1e3e3a4858f14fa 0x127a447c11f13c5 0x1d340af876901d6) (w 0x2c841f440eb8e82 0x2b8224fc4a9072e 0x127c0a881950d72 0x25861cb8aca893f)) (q (w 0x2a7a4ffc4591535 0x86c2f04a9f9612 0x270c5ce837a8bc3 0x6621bdc4f50872) (w 0x11142f449c382ca 0x1e3433b870d052e 0x16c42c8850d0f16 0x17400c82470416))))) (q (q (q (q (w 0x2f4c136895f06fa 0x1d244b2866713c2 0x18c1e386f91492 0xc64407405d89f2) (w 0xc64431429790c6 0xc645c88804888b 0x19a432887c50caa 0x16464078823104a)) (q (w 0x2b6c67c8a130be9 0x18b43e245b188ae 0x15ec402831910fe 0x203c3348ab714ea) (w 0x16c406f8423102a 0x16442fd80010bf2 0x2022316c823104a 0xd4c386c885132e))) (q (q (w 0x37c211896f0c5a 0x17e42fd80010b62 0x164641188250b22 0x26b22d8c353132d) (w 0x1644513854f167e 0x18b41ba89a48c5b 0x108c29d45918b22 0x1e2e496858a8c5b)) (q (w 0x1e2c60d8027155d 0x2802013c47708d6 0x66c0df87e10132 0x162463188230cd2) (w 0x29d45578805102a 0x209427a802706d2 0x9e2c8862d1026 0x20121f3cb8307cd)))) (q (q (q (w 0x2b4441184bf052e 0x318c4128001004e 0xf9c40a42978b22 0x19a4409881d155e) (w 0xf9c28082b487cf 0x113c411847706b2 0x2b4421782971726 0x1644316802707fe)) (q (w 0x25bc3864027904a 0x12bc25e84f301be 0xa5e0138b331396 0xe2c1b58a211665) (w 0x12bc14b89cb1836 0xf9e01384bd004e 0xf9c5af84af004d 0x27ea013c027052e))) (q (q (w 0xa6c00042978e5e 0x1626768881487cf 0x37a2c8c45d195d 0x1e6424c470d8ed6) (w 0x56440a476b8132 0x204c12b8b6108ae 0x3bd4547843882b3 0x56c4be478b87aa)) (q (w 0x2054412866b0632 0x6d455789cb100a 0x1c34000878b06b6 0x9c40f880f101a) (w 0x2094335817c8f33 0x11045318815095e 0x27cc23f84770232 0x2c043ec86bb06b2))))))) (q (q (q (q (q (q (w 0x1f84206809902ae 0x2c8c0cd81bf100a 0x207c409879909ea 0x21223ccc80f004e) (w 0x320a3ecc66b0632 0x1f6441289cb095e 0x9c40f80010536 0x20140ab8799101a)) (q (w 0x140a442c80f1646 0x183c22887df17de 0x1da214bccbf052e 0x19ac0ab869f0b12) (w 0x20144428297104a 0x207c27a8b230336 0x1e6409e880f004e 0x277c40a413d804e))) (q (q (w 0xdec08c844d0336 0x105c2128a171416 0x19bc407841d13a2 0x4f44118027103e) (w 0x2054270882486f7 0x12fc4028aaf1396 0x208c407880d06a6 0x362c2944451827a)) (q (w 0x16261c4838f131e 0x10e456a819b0ed5 0x114421587e10b12 0x1d044ba86f30e62) (w 0x203c000829b0cce 0x203409e88230cde 0x207c1bd881307fe 0xdee1bd870d004e)))) (q (q (q (w 0x1a4c0ac81191dcd 0x6dc0df88050fc2 0x199c4ba880f0336 0x4f4411866f06f6) (w 0x20120acc027103e 0x29d41a388251742 0x10744e889c5102a 0x1a440ac870d1382)) (q (w 0x208c337880f0cce 0x566013881f027a 0x209440a84e11009 0x10744e289c114ea) (w 0x4f4411880f101a 0x2092228c1590002 0x2fec22084af14aa 0x414d8a2704ae))) (q (q (w 0x56407087a7101e 0x4f4411866f101a 0x1144013881f06f6 0x1f8413c801a82b3) (w 0x1e542e38159037e 0xdec40d852f0ca2 0x9c40f866f07fe 0x272a0acc13d1046)) (q (w 0x25d44128b01111a 0x19bc14d86670fb2 0x66c406813d1046 0x13d40db880502ae) (w 0x9c40f8159101e 0x2054220864486f7 0x1d3408c8adb08f6 0xdec00087410ed2))))) (q (q (q (q (w 0x208c013881f0cde 0x20140ab819b027a 0x203c0ac84f5036e 0xdec63e881286f7) (w 0x6fc40287e102ae 0x56427a819b036e 0x203c09e88230cde 0x2a12013c027103e)) (q (w 0x325c000413d8af6 0x29f409e866282b3 0x3314443874b061e 0x255a09ec22d073e) (w 0x88c4ab437b845a 0xdec40e83bd00f6 0x114640388111032 0x299c27b8cbb01c1))) (q (q (w 0x19b41bd881d08a2 0x110414d84bb104a 0x4ac56d847b0002 0xc004808302d2) (w 0x203440c8811100e 0x2ca228c80f1016 0x1626017880913fe 0x61c1f483331c19)) (q (w 0x11ec25480f5072e 0x10458840f588b2 0x13dc52f8c310e42 0x110452a85e91046) (w 0x29407a8809195e 0xa6c2c48be11026 0x2094000880d101e 0x2bb464e40419016)))) (q (q (q (w 0x17a441184f7194a 0xa6c412844114aa 0x207a07ac80f101a 0x32ba2e3c79f1852) (w 0x207a07ac00501ea 0x1aa43cf82e7186a 0x12a408c8397030a 0x3d4404845908f6)) (q (w 0x294020808b011a 0x11442c48be11026 0x3843d387410e62 0x414d89570446) (w 0x2044407880b1032 0x2034412866d100e 0x2943f3817c8083 0x202c5e783711026))) (q (q (w 0x129c2b285e881eb 0x59c40480f50882 0x3843d3804102a2 0x203c40680010536) (w 0x106412866d08a2 0xb940be83050db9 0x12044098119014a 0x7c428e835914ca)) (q (w 0x261427b85011036 0x203c40680051702 0x259433386f308ae 0x2942e340f58e92) (w 0x2c9c1cb88131a9e 0x59c5528d511536 0x1d0439880f51012 0x10422b88250cda)))))) (q (q (q (q (q (w 0x2c9a020c4511016 0x44b88503180e 0xa2c1bd828f0536 0xa4414c848681eb) (w 0xdec4f08a7d0536 0x8520b3c6670e92 0x207a0c2c4b9096a 0x25c4000437182ce)) (q (w 0x207407a837088a3 0x201c41280410cda 0x202c40688191022 0x1c2c40f4041901e) (w 0x3d633886731046 0x22045d184bb0081 0x2092020c19b102e 0x207ac66d01ea))) (q (q (w 0x9c40b437189ae 0x1fac04c889688b3 0x19cc61e83aa8133 0xe6452143ab8036) (w 0x6c1d58bb31146 0x228c339889a8757 0x3d607a8816890f 0x129e40081a711fd)) (q (w 0x239226bc2f705a9 0x50a2b2c8ed0ce6 0x1fac4508893045a 0x394a2c4c01b105a) (w 0xa8c3b4858f02ae 0x19cc51e42a38b1e 0x6c1e2870b1c62 0x55c262883c878b)))) (q (q (q (w 0x11b43fd45c78332 0x1916052809711b6 0x55c178873d0ead 0x1cf636680008e43) (w 0x7c43148e770c1a 0x9940cc86bb1492 0x8940f486951af2 0x24146d381ef038a)) (q (w 0x6c55f822d1192 0x38c42f2843e8e97 0x19b4335864b11f2 0x26dc52483090e96) (w 0x35e427d81990d76 0x71434386950ece 0x7bc0f48265044a 0x23244828da703e2))) (q (q (w 0x1d2e00d8abf045a 0x276a3ccc6731781 0x141c1088b71195a 0x10fc1ba85db0e06) (w 0x24643cc88f90e16 0x20f40b287568fb3 0x1e6447c88a1036e 0x34244ec85c68fbf)) (q (w 0x23e44508645023e 0x1f7c59947e18f32 0x228414d879911f2 0x228417887e08fbf) (w 0x1af434587208fc3 0x6dc41e88c3023e 0x23e446489051142 0x1e6447c8b330f32))))) (q (q (q (q (w 0x20160de8b328e43 0x19a473b8721103a 0x23e445b87d914b2 0x1d2a390c9190f32) (w 0x25ec3a5c2e705d2 0x191408f87a10c16 0x207441e87fb1c42 0x66c0de81b7037e)) (q (w 0x22dc46489051142 0x23e439085ab0e86 0x37245ca47a18f32 0x232448288a11b4e) (w 0x16ac3d084f5116e 0x23e4390866b123e 0x1d2c17048098f32 0x1a2c4e6880905ca))) (q (q (w 0x47c2e386bd0d7e 0x247c45b88a10c8a 0x1c842d587430cd6 0x171e40e879911f2) (w 0x2b542f78a4d06ad 0x13d42e382fd017e 0x1d0c48f87a1138a 0x23e439085ab0cd6)) (q (w 0xbf46db45c78f32 0x191459988468c8b 0x1c0c35384d28c8b 0xbf445c84d515aa) (w 0x191473b87ff0cd6 0x39da322c5c7045a 0x8b41e288b10cda 0x318c4ed43c58b8e)))) (q (q (q (w 0x10fc5b88cad0bb6 0x1ffc33588b90e06 0x171c11683c51cee 0x11a40ce882e8e43) (w 0x271471b84af098a 0x8b41e28645101e 0x238a234c7210b8e 0x1c3463145178a2e)) (q (w 0x19ac3fe4645944e 0xa4c11747219006 0xb840f481ef053a 0x19ac451474b85c6) (w 0x19b443b47a19152 0x19ac486480997ce 0x9e450a480b920e 0x204604b8925122e))) (q (q (w 0x2216451866f114d 0x41c0a9831f02e9 0xba434d822f0e0a 0x89c11681c512f6) (w 0x182c0f781e90cd6 0x47c0cb86bb0d66 0xa5c0004153812e 0x1a2c0a982d70e96)) (q (w 0x25c0cb860b0d7a 0x1fb45e28e77023e 0x6fc335880f105e 0x38c442381bd036e) (w 0x2afc45988ab078a 0x11a40cd85c7045a 0x22d419d838682a7 0x1af434582e303e2)))))))) (q (q (q (q (q (q (w 0x1ffc04b82f1032e 0xdd440787ed14b2 0x8b41e281bd037e 0x54c234819b0b8e) (w 0x23dc336891682a7 0x2094334882282eb 0x1a6e66b81bd063f 0x1ace401866d0fe9)) (q (w 0x47c1e281bd101d 0x8b4234889302a6 0x1e6447c41538b8e 0x25e44a08e12878b) (w 0x226c33688a888d3 0x1c1656b84688b8f 0x202417b82c70c7d 0x1d2e140828719ae))) (q (q (w 0xcec08f814901e9 0xb1408c870b140e 0x1c2c3c282c10e96 0xb1614382810e96) (w 0x198c2e585391bcd 0x1bb40f381f11436 0x281c3c282c7058a 0xa3c0a9874b0e16)) (q (w 0xb16140828704de 0xb1429cc33b1665 0x350c51f89788b97 0x33c467784c30422) (w 0xa3c0a982e70582 0x1bb6140828704de 0x1d2e4548669114d 0x1a6c3e68b13023e)))) (q (q (q (w 0x1e6a3ccc19b06ea 0xc340b288878e06 0x25c13486d9136e 0x54c3cc87cd0ffe) (w 0x37b42e586ed0c7e 0xa1c1458281058a 0xa9a162c26f051e 0x1bb671a85cb90ce)) (q (w 0x674720866b1049 0x363c376488d90da 0xe6c19d833709aa 0x47c013433b84f6) (w 0x1b6c34582e10ddb 0xcea455c09704d2 0x50c3bd433b858a 0x66c0db81bf1082))) (q (q (w 0x50e0cf81429193 0x93c3bd82851829 0x99c4bc875903ce 0x1bfc38089cd0d1e) (w 0x13144208131061a 0x10842f68a03108e 0xf4c0fb82c70552 0x54c13782c50676)) (q (w 0x2f2412742c5851e 0x1a2c16f81e703e2 0xb9c098830d0dfa 0x22144238341098a) (w 0x207c0c889228677 0x4c43bd8279012e 0x6f40db81bf1192 0x211c442833b0336))))) (q (q (q (q (w 0x167433a8dec8323 0x64456885d50b3e 0xcee14785ed0c2a 0x254c2b38a7f1335) (w 0x15ec1c388470e86 0x17c433184f70a06 0xa9c081833b095e 0xb1414781530552)) (q (w 0x108676380de8677 0x18564e583870716 0x23be50c8a0f11dd 0x250615689ab186d) (w 0x12bc27985d70c2a 0xb0416385a50682 0xcee162833b03c6 0x1c2c06482970551))) (q (q (w 0x3242e5433b8676 0xd4469345a59406 0xad42c585028b97 0x286a30ac35714e6) (w 0x290c52e81e715ee 0x107c639857f140e 0x24b4210441f8866 0x107c2eb85450716)) (q (w 0xb1414785cb0c2a 0xcec0a985a50e16 0x25ec40f433b9282 0x107e455809704f2) (w 0x1a6c04b897b0e95 0x10860df819b0f9a 0xdd43d0841f0e41 0x66c0de81bf0842)))) (q (q (q (w 0x15a41ac8dc2883f 0x14b42bd817513ba 0x36745b38a7d160e 0x160c35986ef084e) (w 0x254052809705c2 0x335c1cd897b023e 0x2cec69142e18b8e 0x3d40f882e102ea)) (q (w 0xb0417e8a410552 0xf14147815305ce 0xcec1cd85c719ae 0x17b428342e1858a) (w 0x18fa219c2111af6 0x5d452e81190556 0xa3c0a982e10866 0xcec2e38cd70736))) (q (q (w 0x146c60f85688557 0x5d41ac839703e2 0xfec1fc857b0a5a 0x109c5b38d9d160e) (w 0x29404b85830d66 0x335c2e382ab012a 0xb140a9839b078a 0xdd427a42ab8676)) (q (w 0x145c622862e85c3 0x25467282e1014a 0x87417e8b0285c3 0x109406d834107f6) (w 0x25c2508721037e 0x109604a827b014a 0x29428b8d7f0f39 0x109467282e1160e)))))) (q (q (q (q (w 0x1f8c47742e1812a 0x10965578a751696 0x2e643ff828f182e 0xa9c0818b848867) (w 0x10940f183530552 0x2e64219850315fa 0x40e3ff828f0baa 0x34bc410839f148d)) (q (w 0xcf453a879b11de 0x10d421783ff0ffe 0xa3c08184230a2e 0x176c16082a88207) (w 0x40c1ba843f0682 0x2f1409989248207 0x1c843768b0f04f2 0x6f40db81bf15d2))) (q (q (w 0x4ce3d0827b0336 0xd044cc8605186d 0xaac17081030266 0xa3c0a982c50676) (w 0x3641ee80128207 0x2544e28c730856 0x10ac26080128553 0x40c43382528027)) (q (w 0x245c33589108207 0x25c0cf89948557 0x2d9c12c8808858b 0x160c359828b0512) (w 0xa2666b80a5012e 0xcee45886711179 0xf76458866d117d 0x141a212c2d10c7d)))) (q (q (q (w 0x10ce2a182110c7a 0x1bcc3488da10619 0x28dc2b3457f93c2 0x15fc3b9878917a6) (w 0x427c83dd0536 0x171c0f883c502a6 0xfa44b889128b4b 0xffc0fa80970b06)) (q (w 0x20241418a610d66 0x17cc35b8b890c26 0x14442818cd70206 0xa0c04b86b28b07) (w 0x184c4f0880904da 0x17cc35b8b890e66 0x335c08181530b06 0x144428185c703e2))) (q (q (w 0x19b441b45a58b4a 0x47c30545ed908a 0x230ac0f51746 0x135c2fc8613166a) (w 0x50c2f686150222 0x1acc404809707ba 0x9bc143828b0502 0x40c0a981f10b4a)) (w 0x135e2e38cd7078a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,626465669777949941298262933649),(13,46),(15,14161633480),(16,127242025229758921382625287),(19,15100739608),(22,127008760782983),(23,1171591),(25,1720455),(26,127558852821160),(28,1080934836585889873),(29,1058470171944542347),(30,316946806196318514975489785870),(32,1008926723255050264),(34,7416311777694326096007),(37,4722848401019082498074),(39,307042983687451524422865059874),(41,1504284744283185166),(43,309515236545801054768156917789),(46,11693395901397533929811390012770551132068507861026),(49,576519582752784426),(50,126033247002113479417102347),(57,986403230782185611),(63,131956025983003),(71,7564011843719496286365),(76,113259361779727),(83,1058460275534569670),(87,13825605775),(88,13577312604388663763017),(91,15906717885),(92,74962255901851660701016143),(93,576490992228941846),(95,139103321661585),(97,116562259968150),(98,4722884429266077171738),(100,9335174029561348718773),(102,4722776342875020197913),(107,515043206896254627164032450700),(111,16309240014),(112,3440768),(113,23878351220449002249256985),(114,238046415077390),(115,139104932528309),(117,576510785048805395),(118,282270278373146871828672757766),(120,9298240005718076661856),(121,127242468005662085500534803),(122,123155503915032),(127,62871780292669494613074056),(128,16242073755),(129,128654873993263),(132,4611951758295341178902),(133,4612203964823819755545),(138,9187573050424495276232),(139,2973983),(142,28723617905),(146,14462490561363849658374),(152,1117024659453255707),(153,5111761499347095715273127332495374),(154,7416298266895443984529),(155,51684530623402246461054990),(158,626471408301412014253217800218),(161,2176931999321182937105),(165,60453080139239443955613830),(169,128651517878315),(170,1089990970819862732),(172,1058472919313989746),(179,21270183513565901759080624585122897954),(181,515044717463179285298995609736),(184,9298244509318174343337),(185,1139543212648005808),(186,1135033564968001638),(187,576510784042172430),(188,70370891874318),(190,70370489188366),(194,133606166716573),(200,344406966260196979200167136170474975125546),(201,157232310468630),(202,157232310468622),(203,157232310435854),(204,157231907782670),(213,7708172398800220013494626989596701),(218,15100780689),(224,80273610948643),(229,98967590600871),(230,94018043199622),(231,74962367019223544285446278),(232,124804368777350),(233,911232676960712175905661231149),(234,70374851756058),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(242,194621209362531),(245,2089335797133173826439968242941962),(246,127008761258150),(250,132505379938511),(251,9335151511563211866289),(252,10847144907794660253702),(254,11275657350),(256,1121530463137726668),(258,190221619118139),(259,7017998479299016757760075512365062),(262,9150287690829002579996),(263,1585329197751205905),(264,9298280541963685781730),(266,1094501717742616780),(267,127558852821199),(276,316946806048744545341571121166),(279,2170465435547780508135207559380998),(280,13355924648406880313355),(281,76473708761182573151494313),(282,10994736874783114616842),(283,14905446625006609326090),(284,1085496716705767562),(287,44131105699797614385815567),(288,1612413468148555814),(289,1414190210337841178),(292,1292577078822649870),(295,1117024664419311718),(296,1058470170803470504),(297,12685041810),(299,126457931768014),(301,1504245711217672239),(317,138555110064257),(321,1121528812594897041),(324,623994625845456064273090732047),(331,139104933011681),(336,11289920813158069854226),(337,5756032739715620012054),(339,12081062034),(340,42041399433798561845933724318331953167),(341,1135039062928793702),(342,16241811602),(346,16309305557),(347,1094498968560287878),(351,127243722429311588778786836),(354,1771099123350293921809),(356,136905573769397),(357,815239503753166984),(359,12684796050),(368,623992510262160721020803473423),(397,1771099121151471960081),(398,7674638252319962136712),(399,1135043455740813336),(413,136354475286586),(414,132506252435665),(415,1035907082286850064),(419,16309199026),(421,76473745650164372164190415),(422,123705595404321),(423,139104395993277),(429,15101141137),(430,9187568539678109270162),(431,1468216364308684806),(432,1468229558448218118),(435,8966171589143871226060),(440,126035128894307208792604731),(442,136905372737697),(444,2914918868504595922966),(445,21270183498708504413061611276277768226),(448,1080987069696835665),(449,259997331267128355574866067462),(450,1080987069898670224),(451,1139543212379873456),(460,1080990361922691111),(461,138554573062273),(464,10552672603038189617166),(466,12175256455500821782538),(467,12175328513094859710474),(468,12175328519691929477130),(469,4868347824999926533880703590154262),(479,7563930766829495091339),(482,128657893892202),(485,1085490669324083278),(489,1450038),(492,435806883542358030672054009992),(494,138553498542138),(495,9298240006266356580493),(498,1117024662808698958),(499,133044866834483),(500,1504246261309063182),(501,1504246261309030414),(502,1504245711217672206),(503,136904298864847),(513,132503232192683),(515,1013426475128963126),(522,1040448076048302222),(525,4868332945538872244789372994633742),(527,623989787817617568316323651626),(528,623996741502407749189553766447),(530,136901882740917),(532,9335137998014946836649),(533,123709286916241),(536,123709756219537),(537,9298280541963685781685),(541,1585329197751590944),(542,13577348635934797389872),(543,136905372737650),(545,9298240006267967348906),(546,563016481592795165),(548,1522266157712302098),(549,1116961434782629942),(552,124259512238194),(553,1139544311086096562),(554,132506990731433),(556,10201333784),(562,7627107077052457967525339045756980),(563,4169319983513774276625),(564,284758551638698822890219233322),(566,15101190289),(572,576493741612023834),(579,131956428775478),(582,9335174031206992150696),(583,981901281026752713),(584,9150666023438097121409),(585,1117024664621220021),(587,30226244894692669781499910),(588,1288072926284922897),(589,190221619183642),(590,190221619118106),(591,542281210535329704456755609614),(592,1135039061318180942),(593,896344759624742151614636867626),(595,1117015862554853409),(598,1117026312345067666),(609,9298276004824792498305),(613,9298276038911934242894),(615,3948013102772791754766),(616,8707921672962785812686),(618,16711852216),(619,623994626214548576132286701615),(620,1585333595798102089),(621,4722803376016112959510),(622,12322861933837510909966),(623,1117015862554927120),(624,37783396492986988307603485),(627,1121529914053157040),(628,37783396492969945877331994),(629,1585337444088872992),(630,1585337444088807456),(631,34155733468823776454246414),(632,139102918197276),(637,194620672491619),(638,194621209395299),(639,130307833077937),(641,15705358563),(642,16242229475),(643,16242262243),(646,307042983687456028022492430370),(649,76171477315286115515269330),(650,55501394621795361887564946971713470511),(651,1135043459364692046),(658,1094495120203063500),(659,1117015867520983130),(667,1085484072322023622),(668,139104395993265),(669,15503851727),(670,7627077366491404415415201427030088),(671,2028404386284037923462673126735878),(672,891425031574052344718489354278),(677,9187577555674530676905),(684,1080992019109970070),(686,4722848400468722704410),(689,91277921253038966408863758),(690,1080987070502019162),(699,101166680875153),(703,130868396936809776339566630),(704,16712098005),(705,55500380592952063422092504061061161007),(706,1094504467595583690),(707,139103724855495),(708,8633778867206401425440),(709,133606837903578),(710,1094503916765421707),(711,70370891841550),(712,1089990970819412114),(723,623996742093032377854448730280),(727,136905506783432),(728,132505044328587),(731,132506990543021),(735,511845831598309714870363812961930837426223),(739,138553498542134),(741,1139543210634739888),(743,98967925956662),(750,53199119357155448965939336),(751,114852675792885822152736819),(752,127006882013353),(753,1053969321029140687),(758,1135030261869715484),(759,1080981022584717456),(768,1135044011537080521),(769,576524531696156754),(770,12416606359),(772,127007485714570),(773,1771099121151471960078),(774,4125806661722910743014263376384913609589063714),(776,75264598474127205673304203),(783,16443654333),(785,1139547061408850093),(786,1135041812513841332),(789,940940819941246109653683413072),(790,132506655137999),(792,103915124400275),(794,133606301032658),(795,13429788193594314154028),(800,1121530461661241528),(802,76171514199761564645048520),(807,13490135175),(808,3383424),(812,1085484072321990795),(814,9335147006313780191410),(818,94909310618605151255388186),(819,3539072),(826,8892344070006086434985),(827,14351864145614343323654),(828,2941243),(829,14499438098204019736582),(830,297135835857880420980431011864),(831,14647012050793696149510),(832,6308998163284021657614),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,116009685147786),(837,3449143),(838,2066283061724913516558),(839,3514655),(840,3547451),(841,1288061931168702486),(842,14315123789751604543522),(843,103365435662481),(844,14647165183078376472610),(845,1135043456344793112),(847,8965694149300729634845),(848,13892763783),(849,1855545175393804320),(850,3481873),(851,132506251927705),(852,576491542320398358),(853,123708950913169),(854,6789217058629136621718),(855,68727597850732),(856,15436783822),(857,1135030261064409104),(858,1139543211574272176),(859,133605831123122),(860,3383583),(864,14315123807345938333762),(865,576527280542253112),(866,3187043),(867,6604655040650330390664),(868,136355616964813),(869,76171514159229168602316956),(870,139104933011640),(874,2066283055127843782678),(875,127007553347782),(878,4722830383870988599310),(880,133605831098514),(884,900812294585450633),(886,123705259122711),(889,3547447),(892,3408000),(893,32340979549720044529565710),(897,132506252435616),(898,41377170732345492574115432407444611114),(900,190229672321083),(901,16980582641),(902,133605763981518),(903,2596396046595079620666413895909405),(904,68725987016736),(905,16624501118824501647450129),(906,80273610948709),(907,1035908187906162790),(908,15052993570294320398402),(909,544997684231667760),(912,1135039057157431312),(914,1080944184179867760),(916,1585335794821365792),(919,1139547610560651489),(920,3514703),(922,72846451650959024357851345),(923,101716369547399),(924,1139547611231527100),(925,702641815480746012),(926,139104932528242),(928,3506304),(929,1117024664687747178),(930,116562125267079),(931,3383643),(932,3473536),(933,138555109154870),(934,3514715),(936,1116991675178483832),(938,1067469673812541582),(939,4464359791306953932825),(940,1288055333897584657),(941,576493191252230170),(942,1053922586415644778),(944,16309305554),(945,563003285842886688),(948,70370891874326),(949,12323713114717175414801),(950,576514084523606048),(951,32644945066118975328665614),(955,133056410894537),(956,563003285842821152),(957,1117024658647949328),(959,104581234035688153591775311),(960,2973999),(962,9150593965844059193473),(965,75264561576129961202925712),(967,515045622976736181873918869526),(968,4722884455657577693222),(969,70375254392864),(971,139104932765880),(972,5111763975227174353631102317748266),(973,1135043460169998426),(974,15503999183),(975,12322934001327489499150),(976,138554572283958),(977,113813010628743),(978,2353044271366085089298874074783786),(979,3449203),(981,16308682899),(983,129207784661199),(985,549957784193497929607120731413282958934050),(986,1288059731944095769),(988,596749969572003696644126048312),(989,3449209),(990,24181431311148993462222862),(991,64078972100324597892792456),(992,15680250435441118732358),(993,130306356682952),(995,1121529914053189863),(996,98968060395688),(997,70377133736044),(998,1135043455203942416),(1000,14094557385),(1001,129758143275051),(1002,9150670551227517247617),(1003,1058459725644046478),(1004,1121524958733664362),(1005,10552519480646496944142),(1006,132506990682320),(1007,42041724006807375241025648087682998297),(1008,5132029024654580487837171184951321),(1009,85772108693537),(1011,1720343),(1012,6789217058629136621704),(1023,138555109154874),(1026,139104395993241),(1028,9298167918433735606401),(1029,138554572284005),(1032,5111761500856887597461936594403345),(1040,3357667752821003599886),(1044,76171477202652687275352091),(1045,69518843086589820649463840),(1056,1117024659453255708),(1059,136355549028410),(1060,576493741612089370),(1062,80273610948662),(1064,80273610948666),(1065,133605361311945),(1067,927821796849270862),(1069,981864992377716826),(1071,8634058125027579117706),(1072,720662262310920328),(1073,68727597850684),(1077,8634058125577939419337),(1078,1135039057962737692),(1079,8634058125577939419334),(1081,1711436585461702716),(1083,1135006073687965820),(1085,1094503917571096749),(1087,14020102025498287628317),(1088,123155772538913),(1090,136355549028406),(1091,76171477306273413936980058),(1092,1634850650502807566),(1093,119856968712215),(1094,9298239962832291504161),(1095,10551893424772149936153),(1096,15089733922307694616582),(1106,9150593950447943024690),(1117,119860592492571),(1121,1288061932712206361),(1124,5030631860932489033582286196826154),(1126,8265123213312120324128),(1135,98968060395691),(1143,65892212818888156025978894),(1150,16624464202816157068238862),(1156,119857170497679),(1165,8264825962540426330138),(1168,70375254384657),(1171,626470506219332373586554446000),(1172,6789108968389117878408),(1174,16309248198),(1175,1008885488952279089),(1176,576504186167099414),(1177,28455182449),(1178,579425457376132966859451785230),(1179,563012083009732650),(1180,1612398074985766950),(1181,1720391),(1182,1360149213027319825),(1183,1135039057694302232),(1185,9150621011627119288416),(1186,1080917242319331386),(1187,94017909022854),(1188,4722848401019082522671),(1189,123151745507355),(1190,1094503917638443206),(1191,13872496542763753201752),(1192,126458467762203),(1193,1117024663614005338),(1194,1032515441575166157706720935962),(1195,21270183481367067735327128900281384994),(1196,2213875024314650247182),(1197,114363102503054),(1198,9187573052624927801524),(1199,576487143736950822),(1200,1558357078010716186),(1201,136905506963637),(1202,3481959),(1203,4722830383871055749134),(1204,1035907085977903119),(1205,4722803382066446860314),(1206,1414199006430904349),(1207,13960339591),(1208,133605831172274),(1209,116562259992721),(1210,3547423),(1211,238046415110158),(1212,11142297321521979711530),(1213,2066283061724913541134),(1214,4722884429816101527578),(1215,2482463),(1216,86446830160536372779540512),(1217,1288079525166710798),(1218,133605831172242),(1219,11142315338119512449038),(1220,932354533937168400),(1221,981898531575742554),(1222,1135043461982617785),(1223,14027399318),(1224,3367548648892260790728930442054176270729756678),(1225,72846340956976084891861126),(1226,1771099123350495248398),(1227,1085484072322015371),(1228,12416606354),(1229,11585037213481465954351),(1230,1139543212648366288),(1231,1139547611231568050),(1232,1139543212648317130),(1233,103914385932346),(1234,132506252337312),(1235,3514721),(1236,3481935),(1238,132506252288160),(1239,86446239810682816666394656),(1240,1734183115005916004366),(1241,127008761233542),(1242,8043483048051938164750),(1243,3416379),(1244,2580767),(1245,10552519480646496944150),(1246,1134987379708313724),(1247,1008886590141939808),(1248,123709756678351),(1249,1288079525166628878),(1250,139103322103968),(1251,1135044011469906035),(1252,10552519474048621871126),(1253,16980385992),(1254,3481903),(1255,1396217593001721878),(1256,123709286916303),(1257,7600761190282103619606),(1258,1292563332980850710),(1259,10552519508133482332182),(1261,1085493969134616736),(1263,576510784042172438),(1264,3547439),(1265,1288072927291637782),(1266,1139531116476752071),(1267,3416445),(1268,1121520012542247048),(1269,1139547611231699122),(1270,1094504467595583658),(1271,3383631),(1272,139103322095776),(1273,3416411),(1274,114363102470286),(1275,9298172437973059895374),(1276,139104395993297),(1277,139104933011688),(1278,16980385952),(1281,136355549806721),(1282,1139543210634641553),(1283,136354475286582),(1284,936862535235272838),(1285,15503868111),(1286,12322906976431257542670),(1287,1292565532004139034),(1288,13208413754460270542886),(1291,15503843478),(1292,14631010331),(1293,1117019166458519654),(1294,9298280542511964856504),(1295,14295441555),(1297,9150670557827942449320),(1298,126454307012635),(1300,3481969),(1301,129206173802669),(1302,1135039063399211180),(1303,94905289007684416478355482),(1304,136351858401432),(1305,6494024117452704669832),(1306,136355549028477),(1308,65894057876144377401966614),(1309,1035947767102824487),(1312,16926990841658739207225358),(1314,4722776353871411855374),(1316,3416435),(1317,35063091961344752762634262),(1318,136903225057464),(1319,1418677315478700049),(1320,11142315338119445266446),(1321,114363102060679),(1322,13651153631026661179442),(1323,1139540462124204220),(1325,14942272563556993163270),(1326,31131869222130632009891854),(1328,1121528812595183789),(1329,190221619183675),(1330,1058466322848465038),(1331,129207784038539),(1332,16711852213),(1333,136905372737755),(1334,1139543212648317098),(1335,32644945066119525420056590),(1336,5387070839946763231283),(1337,16980336840),(1338,15101132957),(1339,127008761307302),(1340,1612398074918617126),(1341,986402131404865678),(1342,3481963),(1344,1288149350664634390),(1345,11585073225236054728730),(1346,109411771653779054783848495),(1347,3416427),(1348,284758853980834193189330411567),(1349,1139543212648308912),(1350,16174915760),(1352,1085497268072218825),(1353,127007821758663),(1354,9335137998015014060238),(1355,1085497817761079469),(1356,123709756661920),(1357,1058466323049865370),(1358,1504311682318065711),(1359,16617317561419301641822431885672923142),(1360,14630174747),(1361,13893206166),(1362,133605361270938),(1363,9150665990444492906513),(1364,3449191),(1365,127007486197902),(1366,114363102093451),(1367,15101288648),(1368,114363102478537),(1369,127008761307270),(1370,120409812025491),(1372,115462614106247),(1373,1135044011537268948),(1374,10403102867),(1375,128646484713515),(1376,29922832695026112912244742),(1377,100953866267494516076961806),(1378,16711614569),(1379,1121530463741853896),(1380,1085491219147604166),(1381,1558298803491651610),(1382,6383294111765882896523),(1383,123709085106321),(1384,132506252378321),(1385,128107333427404),(1386,15101173920),(1388,936862535235281035),(1389,16309248150),(1391,1058466322915647686),(1393,16712106153),(1394,9664118799),(1395,120410617782426),(1399,1612345298024603689),(1401,563003285842837578),(1402,12987084341975443939360),(1403,127007620407462),(1404,1099011915513651410),(1405,2951834874649145163793),(1407,132506990739625),(1408,1288061931168702478),(1410,101715027345545),(1413,262473514573395310948597170186),(1414,1135039612953886928),(1415,1771099123350495215630),(1417,1771099123350495215633),(1418,515043509127709532471063355532),(1419,4929197529995626847322148047495312),(1420,900821639964467334),(1421,262466865186225991416331452422),(1422,76171219020334487643259057),(1423,71333560125763489681776779),(1427,14698479773),(1428,98967590600758),(1429,126457931743432),(1430,9187564045425672847533),(1431,12987052816778052313120),(1433,139104395993248),(1435,1085497268139466964),(1436,139104530211022),(1438,34758794281953104350093326),(1439,16712007841),(1440,37783101309035418944249882),(1441,113253321924623),(1442,139103322103961),(1443,1288055334098911249),(1444,91282533493029285021474830),(1445,15101198489),(1446,1292566082363932698),(1447,9335137998015416565948),(1448,1053968764360220730),(1449,576524531696025650),(1451,1288072927291588630),(1452,1053968764360220726),(1453,9150670557278186635437),(1454,8966180598543021719758),(1457,8892389113150192607367),(1458,91277847448039477437923375),(1459,1085497266461343889),(1460,1896072624640639046),(1462,1085496716772876464),(1463,136904701657257),(1464,132506251952285),(1465,1139544312226742453),(1467,1085494517749383337),(1468,15503376519),(1469,1062978718568915083),(1470,72845344589573134576918664),(1471,103915124400182),(1475,70427603630808318149271692),(1476,9298280541963685331113),(1477,1504313881341321230),(1478,10552551008594010005558),(1479,7674777865008324853814),(1480,16175079581),(1482,91282754871981364071415822),(1483,886401642377635721902182293551),(1485,8560329696078256980112),(1486,13691846791),(1487,2596396037224760788993072257359898),(1489,123155504037921),(1490,128102769434758),(1491,4169319985712596197393),(1492,74961998034796980729086112),(1493,101716369547318),(1494,1080951879016120401),(1496,1612416766616059942),(1497,1080943082922696719),(1498,1058470171139219594),(1499,1622039),(1500,163354646046384696539016463816118745096239),(1501,614091105900292572029103235270),(1502,1062978718636040331),(1503,1139547611030405333),(1505,1135030261869674529),(1506,1080943079298834479),(1507,1228883),(1508,9150666051479267647654),(1509,129206173646957),(1510,9298276039463032750258),(1512,132506990542953),(1513,13208386729564038815782),(1514,1765467133854670854),(1515,1622099),(1520,1058466322848104590),(1521,37782879876059936313393181),(1523,1008905284121591904),(1524,139104530219221),(1525,16980181149),(1526,13651113095330338922551),(1527,139104597401773),(1528,492747810991224017340240771176099479879714),(1529,138553499271369),(1531,16309198998),(1532,1139544311555596466),(1533,133055538405577),(1534,15503794326),(1537,8597011493599558443158),(1539,1085494517279621265),(1540,11437499272096421175334),(1543,127558852665510),(1545,13060772240176380764199),(1546,9150666051479267508390),(1547,9298244509318174744777),(1548,679959),(1549,133055538430150),(1552,132506655146185),(1553,1666466566462398514),(1555,132506990485680),(1556,132506722107537),(1557,129758144512172),(1558,1085496717980950733),(1559,103915124400267),(1561,1228871),(1562,1085470876638642321),(1564,128108608643282),(1565,1053962173465305238),(1566,1035951066040360999),(1569,64079857652130375701569672),(1572,11585118260682304167978),(1573,123709085573277),(1574,136904768422005),(1578,123708950970525),(1579,120410281820243),(1580,16443343048),(1583,9298280542513911201996),(1584,70375254458400),(1585,1135044011537342695),(1587,139104933011682),(1590,139102919475407),(1591,129207784546474),(1592,16712007833),(1593,113259361722383),(1595,16712081577),(1596,16711360617),(1597,6789163015433339715729),(1599,113260167282715),(1602,114363102224523),(1603,1058470171206344843),(1604,131951865233435),(1605,1085496717980573866),(1608,98967590600762),(1609,9298276039463032791218),(1611,1094503917571063974),(1612,1094503917638443174),(1615,1117020816128934038),(1619,9298172442926768193692),(1622,138553096478876),(1626,905307647808536721),(1627,103365435777184),(1628,1121528814205984944),(1630,1139544862318485692),(1631,16712097973),(1632,16980582581),(1634,1558304301049831450),(1635,132505379938449),(1637,1121530463943221479),(1638,13355929156955920621615),(1639,1139547611231772903),(1640,8892398125847945208020),(1641,1121524415823773900),(1642,1058466322915647630),(1643,138555109933185),(1646,128108541395150),(1647,557128634464950065476003823750),(1649,828755250907390087),(1651,13355924648408021327914),(1653,136903292166328),(1655,124806650757288),(1657,10469425179),(1659,8301989711201145553064),(1660,16309248135),(1661,2028448957264014187361745726824454),(1663,9298240006267967250602),(1666,16711999657),(1668,11437499272096421175318),(1670,1711436585662947388),(1671,133605361016971),(1675,810742502202212376),(1676,1053941280395296874),(1677,98967590625448),(1678,927840490828922958),(1679,1035941169227751463),(1680,2373311826293802140042169214885894),(1681,123154966257689),(1682,136905372401833),(1684,9335174027362258354361),(1685,111834825621627466419028018),(1687,119857236893723),(1689,16175079569),(1691,3039519),(1692,1292596872448065586),(1696,810742502202146832),(1697,1035926881885814886),(1703,133605361328329),(1704,133606300934298),(1707,1819518574713471015),(1708,1008919572671488015),(1709,41875225666782005104206695762565955729),(1710,614092315121309640780722897103),(1714,10551947470166701637649),(1715,76171477324297712480788658),(1718,108203325476538538166509615),(1719,114363102445583),(1720,1914089222441812010),(1722,8560244127685135614088),(1723,1085487920612253835),(1724,14351864159359312551942),(1728,1085497267669303441),(1729,1085496716705767594),(1730,1085496717511073962),(1731,123708950970513),(1732,123705796829329),(1735,123709286514833),(1736,14351864157160289263626),(1738,13872496542763753201720),(1742,132506722099345),(1743,11437526291494759424041),(1744,767614100285683728870908674075),(1746,59822521789457141373682874577469112358),(1747,247607957310063223079140941863),(1748,16241614998),(1750,262474119626695491017844785186),(1751,132506251952273),(1752,14942159963120948363279),(1764,139103322120337),(1765,9297861641219789971484),(1770,9335169524304802873450),(1771,1008921229322158224),(1777,136905372786872),(1783,14631002247),(1786,55617266144289887205113992),(1790,12987588745133709246496),(1792,959354691829022856),(1794,810742502202245148),(1795,1080962878159519856),(1797,9298244509318241558704),(1799,98967926169768),(1800,85768417001505),(1801,108203104088588605979025455),(1807,139103456174248),(1809,123155772473377),(1810,1139544862251368629),(1811,9150666051479267508358),(1813,94909975115782900746747951),(1814,79171347234849),(1818,131953543487632),(1819,113253590360079),(1820,8855364976073895190575),(1822,1288082823701569558),(1823,927820694585720865),(1824,1080949682677350433),(1825,85771570864144),(1826,8855139796090580492315),(1827,8670956114573656211590),(1828,37782510941179011878010897),(1829,981883686357368922),(1830,85772108308513),(1831,1139543212648358057),(1832,136354072559643),(1833,79168729899023),(1834,98967925956720),(1838,138553095847963),(1841,981888633891168346),(1844,1139543212648317100),(1846,76171182131337843545833642),(1852,1135039612953878697),(1853,6789194545029046280331),(1854,76169115848285464615452828),(1856,515045322516402917370663878790),(1861,9150512881256066572303),(1862,12765583798204147130397),(1864,123705595469969),(1867,981868291314892833),(1868,1288079523153321998),(1869,86447494243329625943932975),(1870,1134992876326101017),(1872,8264992619920727711840),(1876,1837511533753065478),(1878,132506923409581),(1883,623994324019996167825358405792),(1887,1269907),(1888,134156727787698),(1889,56825306493165181198278796),(1890,62871558931738411075223692),(1892,13208337187767570735142),(1893,1139543212648317117),(1894,138555110105273),(1905,139104530112690),(1907,1094498418536603798),(1910,986399382424469655),(1915,1612371136950886438),(1916,13208544363248182157350),(1917,1049465170840576134),(1920,11585483105583132950578),(1921,1013430326843285711),(1923,129208120115407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209581 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc58e84e70a0d 0x2e2440444e78422 0xa244d88881064e 0x139c0ba84d703e2) (w 0x3d408f815319ae 0x2d3446145a58b8e 0xc8c1ee85ed02ae 0x2e8a30ac30f0b8e)) (q (w 0xa242d289b10516 0x7c407a811f0c2a 0x171c273817509ae 0x10922d2c15319ae) (w 0x5d426b85a505fa 0x2f4a212ccd709ce 0x160c70580010a5a 0x1cc436d8aa90666))) (q (q (w 0x1094144826d0dbe 0x139c0ba81f109ae 0x54c2e383c519ae 0x7c404b88fc8513) (w 0xdd434d874b0f9a 0x359c2f944258336 0x26dc183829b0002 0x7c404b826d0db2)) (q (w 0x54c3a587cd0ffe 0x1444281830f0206 0x13542ed8a1c89af 0xcc426b843f09cf) (w 0x19a448a44d78512 0xb441644583922e 0x17642a88d428593 0x20ec2bd83ff064e)))) (q (q (q (w 0x26c5f18a85141a 0x29f416489a511b2 0x23a418386ff1352 0x227c48787030536) (w 0x84448b87f9116a 0xdd421f85db0a0e 0xa2426b830f02a6 0x55c0cf8a4e8593)) (q (w 0x130c19188431c56 0x12ac3cd45518ffe 0x17544218ad117c6 0x145c2a88259064e) (w 0x39e43ff87cd02a6 0x247426b85830512 0xa244d282c90cd2 0x55c08f89588aa3))) (q (q (w 0x1a6c42185a5812e 0x54c3348551036e 0x1ffc3e6874b061e 0x21122a8c2890592) (w 0x1d2c0db869b0b4a 0x67c5a68b008b4b 0x21142ecc09702ae 0xc9c26146158ffe)) (q (w 0x39e42a886150646 0x135c16487cd0b06 0x3602164c30f02a6 0xb2614482c9016e) (w 0x19a44868bf1123d 0x54c3ff8e2b0536 0x19226bc1c70e96 0xacc03e84d7009e))))) (q (q (q (q (w 0x211420f853f0602 0xbc448688d10b4a 0x26dc5438e2b0cd2 0x65c0e181ef0d76) (w 0x9c413a811f1362 0x1f34212874b0ffe 0x6fc1ba869b0f32 0x16ac0a9819b036e)) (q (w 0x107e164828905c2 0x1e3426b863700c9 0x14fc34c8a8700fa 0x914188830d0d76) (w 0x55c0a1819f1602 0x243446888450c2a 0x16ac0a98e2b0cd2 0x1ffc164828905c2))) (q (q (w 0x1d2c0f481ef0386 0x3a6c334877e80cb 0x305c2118517155e 0x1c04347874d0512) (w 0xa2420f84f500ca 0x305c53a87cd0b06 0x162a032c2890b06 0x290414d8001155e)) (q (w 0x54c2c18c1700ca 0xb241a082e705c2 0x13d421a87ff0e96 0xf9a032c289083e) (w 0x7c42818a411926 0x1d2c3ff80650a22 0xa24170810302a6 0xb2420f834105ce)))) (q (q (q (w 0xb8c08f880e80cb 0x339c44b407d9812 0x22845ac8899134a 0x1b6c543868b00fa) (w 0x10fc0a9826d0db2 0x2dc43f184ce80fb 0x13d44d284351a3e 0xf9e450889302ca)) (q (w 0x245c0858b711075 0xf9c0f888b51036 0x141c108807d1476 0x10fc17e8a6b0bb6) (w 0x107c1a082e700ca 0x19614482c905c2 0x1e645b880971269 0x54c032828b04de))) (q (q (w 0x176c2838211122e 0xfe203ec289087e 0x1f419f42c98846 0x10fc2ed85070422) (w 0xf9e032828b0512 0x1941f381f107a5 0xd64564889687cf 0x147444c8397073e)) (q (w 0x227c5ac87030ad6 0x2cda20fc43f1142 0x1e92212c2f709aa 0x109443b8c910c92) (w 0x11a42b3852d0af6 0x1b64543843f09f2 0x1f43fc442584ce 0x2aa420f87d9084a)))))) (q (q (q (q (q (w 0x99c36c86db150e 0x176c283821107ce 0xa0414385ab087e 0xa2c144826f0f32) (w 0x247203ec15300ca 0x2c32133c91f0cd2 0x21f3c4231752 0x339c27c841f81be)) (q (w 0x17dc0004425892a 0x145c2128886899f 0x25e436c8a8707ce 0x9bc3cc82870b06) (w 0xa2c3a581530512 0xf9e03e826700ca 0x29d43cd88291989 0x9a436c89f3155e))) (q (q (w 0x1f340a9826f0136 0x1ffc13380650516 0xa241f38c1700fa 0x108c55785e280cb) (w 0xf9c60b80650a2e 0x21aa032c28900fa 0x19426089cb095e 0x9bc1c38d1e80fb)) (q (w 0x31cc08f8b0f1362 0x272c599835b0336 0x27e45a58813112e 0x1944fc815300fa) (w 0x2f4c33c830680fb 0xe2c5dd42678536 0x1e12144c55b06a6 0x36721f3c329064a)))) (q (q (q (w 0x137c70984258a5a 0x29742bf80970ee6 0x135e503829b03e2 0x17942f4850b1a41) (w 0x384c28e85670ad6 0x48c3b987890f5a 0x7c427c84d70afe 0x281c14d879d1436)) (q (w 0x141c19d83cb0e16 0x1c2c1e281530bb6 0x1e1226bc07d00ca 0x7d432d85518b6e) (w 0x1c2c35b85f317f2 0xd946ce8b9a8ab7 0x11ac1ab81f50a8a 0xd9633185f50b3a))) (q (q (w 0x11c430b81f50aa1 0x156c28183650cb6 0x40c1f384d70002 0x194385807d0796) (w 0x2dc32d836489af 0x196c2ea436588aa 0x140c1a385f303ea 0xcea1b2c28706ca)) (q (w 0x295c0f8830f04ce 0x1754613852d1436 0x1c2c5038aff08aa 0x151c10b4267850e) (w 0x367404b84de842f 0x2aa41368e130a5a 0x159c3c4878313c2 0x85c50d81f109f2))))) (q (q (q (q (w 0x1c2c50383c50af6 0x135c1b285070002 0x40c032807d0796 0xd94000826702a6) (w 0x1f41e283cb09ae 0x1f6032810302a6 0x85e2ea8c2714ad 0x2a942934365850e)) (q (w 0xfa45068151072e 0x1b7c4db87310616 0x137c04d826d0db2 0x281c0f883ff198e) (w 0x175413380010d6e 0x286c1b2830f0676 0x40c0a984550a06 0xf1403e80650e16))) (q (q (w 0x25c42934267850e 0x2943b78365873e 0xf1403e810302a6 0x281c0f882670af6) (w 0x144428180650e16 0x1546444856889af 0xe7c29384530a49 0x40c0a980a50aa2)) (q (w 0x16742bd83c500fa 0x286c5bb83ff04ce 0xa1c032870b09ae 0xf84259892688a7) (w 0x1e042b344d7850e 0x14960f884f904da 0x15441cf84d70a4d 0x2ddc29083ff0e16)))) (q (q (q (w 0x2942928a1b0a8e 0x15ec22980010a0e 0x1f40a9828704ce 0x1943858a07078a) (w 0x141c6108a1a84cf 0x29cc50385db0a4a 0xffc2a8839f0a4e 0x1c2c1e2807d02a6)) (q (w 0x353c000445380ca 0x149c539845309af 0x54c1ff8551073e 0x19438583c500fa) (w 0x1dbc1b2800088a7 0x140c50d81f10a4a 0xf1403e810302a6 0xd96032870b140e))) (q (q (w 0x2a1c2b384f71841 0x175c13782690db2 0x114c1e281530a8a 0xd64295452186ca) (w 0x1e1c0f3873107da 0x15461cf85690ede 0x141c2a88a730a4d 0xf1403e81530bb6)) (q (w 0xd9429080650e16 0x1e1414085ca8aa3 0xf9c35b8bf906ae 0x29cc1b3455b8e16) (w 0x2784134826f0b96 0x156c27b85670f12 0xd9429085510002 0xf14081815308a6))))))) (q (q (q (q (q (q (w 0x194385826707ce 0x20dc0ad833a86cb 0x29cc2938beb198a 0x149c1cf84dd0e16) (w 0x137c1e28a9114e6 0x11a21b3c70b0516 0xf141b38a1b17a2 0x1cc436c89f3140e)) (q (w 0x54c13782690dbe 0xa043c28b730002 0x1f405283650af6 0x194385826707ce) (w 0x179414d833a86cf 0x158433185f908a7 0x41b383ff0f7a 0x1e1436c8a4916e6))) (q (q (w 0x54c137828104d2 0xd942bd8a07078a 0x1f413383e7014a 0x15ec10b80650e16) (w 0x99c1f380a506ca 0x99e03e80650e16 0x99c03e83e11671 0x1f7c40e436580ca)) (q (w 0x16ac0b2813d1baa 0x4f603e80650e16 0x23a440a82f11511 0x4f444c88eb11e2) (w 0x4f62bd80650e16 0x224c45a8e370a49 0xe1c5a5813d116e 0x12bc25e865b15a2)))) (q (q (q (w 0x15ec03e83e102a6 0xd94000826700ca 0x37543f0881c827b 0xd9e032870b0b56) (w 0x226440a8e97111d 0x1a3c5a58367150a 0x9a436c86df150e 0x1f41f0815318e6)) (q (w 0xd942bd800104ce 0x4f4145826f09fe 0xe7c04d8a6e86cb 0xd9445b88af0fda) (w 0x4f4137828b095e 0x1f403281530af6 0xa2c6c0413d84ce 0x1942178a5686cb))) (q (q (w 0x4f43ee8267027a 0x2fc68b413d84ce 0x17644ac8d41023e 0x324459480a502ae) (w 0xcac19483251c0a 0x1940a9813d061e 0x99a03ec26700fa 0x19d209ec065069e)) (q (w 0x4f414385cb097a 0x196032826700fa 0x33342b5839d0a19 0x7c40f781e50d06) (w 0xa6c477407d8532 0x54c50c8995178a 0x19cc458413d80ca 0x19cc41b42679172))))) (q (q (q (q (w 0x19ac45c434f907e 0x6dc43683a11602 0x24621b3c39b0336 0x2eb21c3c91f0cd6) (w 0xe761f485690b66 0x9b436f868f06cd 0xc1a1d0c06502a6 0x19cc5f344dd8a7e)) (q (w 0x9e41cc44ff9c0e 0x54c1368269067e 0x17643bd450d80ca 0x280c0a981bf0a43) (w 0x12bc4a9452580ca 0x1c822a8ca0302b6 0xc94064455b812e 0x1fd43398bb28193))) (q (q (w 0xa1427f4561812e 0x17e4382456984fe 0x16b45dc87a505ce 0x2a1c2b58567068a) (w 0x13e423486d90a16 0x2442234c62912f2 0x25a22bfc8f70ce6 0x11a60cd882b08d2)) (q (w 0x26c40f381ed17d5 0x54c0d985610756 0x283a0f6c19b00ca 0x7b41a788c302ae) (w 0x141c0a9812d023e 0x19413380010536 0x55c5078b0083db 0x6bc0dc834f0ac2)))) (q (q (q (w 0x54c0cd81ed01ea 0x19413380010536 0x159425d834e83db 0xc344cd81570757) (w 0x158413486d9136e 0x3240a9826f0ad2 0x19413380010536 0x230c4cd83aa8193)) (q (w 0x1bc4375868f136e 0xbf407a811f1a12 0x7b4064834105ce 0x19413380010536) (w 0x140c23582008193 0x27ac307899f0e72 0x4f2064c1030192 0x13d4437819b18e6))) (q (q (w 0x12bc260838f0716 0x27f20f6c35b098a 0x44e581ed167e 0x32606481ed852e) (w 0x32606481ed0789 0x6fc0f6cdc909e9 0x226474c882c8403 0x16221d5c4af098a)) (q (w 0x1fac13c816f033e 0xeaa2b4c0651146 0x2b9449e86df0d1e 0x8043f588a302a6) (w 0x3260648065090e 0x121c41682010ad1 0xeae064832b00ca 0x9a42958a9d1c71)))))) (q (q (q (q (q (w 0x79c4e689a90a1a 0xa6c18386fb0dfe 0x1940a980010a0e 0x183c2a5848c8ad3) (w 0x16f401c454b93d6 0x194639856904d2 0xa6c18386ff139a 0x1fe22b4c1530002)) (q (w 0x25c23485b91c26 0x2d143ce850d1766 0x27344b28569138a 0x54c14d83070dfe) (w 0x41d5830f00ca 0xca4192854b0a0e 0x11a627181030192 0x25c0cf84af0279))) (q (q (w 0xeac195882f0fda 0xca4192854b0002 0x1fea09ec1030192 0x4f4234883d0bb2) (w 0x324195830f02a6 0x1942b0850c827b 0xc1c37f89cd16de 0x4f413384ff0536)) (q (w 0x54c2a580010a0e 0xca418780650206 0x4f61d580c9064a 0x15fc27c8d2b1c25) (w 0x1bf44b287a716de 0x141c14d83070dfe 0x13fc17d854b0002 0x40c0a983c504ce)))) (q (q (q (w 0xc94194830f00ca 0x4f2064c3ab0192 0x1dea064c0c90402 0x1a3c42081310eb2) (w 0x232436f84c50026 0x12f4442815312f2 0x3240328a03108e 0x14344bf87588207)) (q (w 0xaa4420877b027b 0x280c25e84c50026 0x4f2154c0c900ca 0x6dc3bd8841012e) (w 0x64418082a9037e 0x1444281810304de 0x194501884702a6 0x13c2b341038192))) (q (q (w 0x1b140f2804f8ad6 0x241c35d8695150e 0x9e43ac831110d2 0x6dc3bd8e451082) (w 0x1d0c3238153037e 0x19450181ff108e 0x13a09ec2450192 0x13dc43486bb150e)) (q (w 0x2f2418882790eb2 0xd0442081310ef6 0x4f42628cb70026 0x191c0a9826f048a) (w 0x7fc42384bd0e86 0x324081824f1406 0xb143bd404f80ca 0x131400988410262))))) (q (q (q (q (w 0x211c25e81531192 0x40e06480651406 0x4f600985211081 0x211c25e8153098a) (w 0x64606480651406 0x6440db85251081 0x211c5018103009e 0x4f2027c0c900ca)) (q (w 0x13c187832b066a 0x211c50184bd02a6 0x3892027c0c900ca 0x2fc17f41038c2e) (w 0x4f6194827f0682 0xf9429f83a30739 0xc341368b4503de 0x2a1c4e689a905fe))) (q (q (w 0x1aec35f8341136e 0x9bc13a89071196 0x25c16282790eb2 0x138c3a1888502a6) (w 0x4f43bd83290476 0x154450181030922 0x64603280c9108e 0x644154c4c51081)) (q (w 0x64603280c91406 0x25ec13686c500f9 0x27340eb869505e2 0x232c491881f150e) (w 0x1aec35f8869120e 0x1d64188827504f2 0x14940988097058a 0x6fc0db877b1082)))) (q (q (q (w 0x8ec0c8819b037a 0x280c32381530922 0x3244238743110a 0x1f603280010206) (w 0x13e03e81df009d 0x32450180bf004d 0x230c3ac877b00ca 0x4c418687010d1e)) (q (w 0x13c423829b02a6 0x1940648841110a 0x13c2628a02809f 0x1762027c0650192) (w 0x24f45e289250632 0x1afc16e89cd1626 0x1e840a983670266 0x6dc43687210336))) (q (q (w 0xe6c0df855b0742 0x1ed203ec04f00ca 0x22e440f8a2f1372 0x1c4a064c9251912) (w 0x13546c741338346 0xe6c13d83370323 0xb1603e8065009e 0x16d413b81f117e1)) (q (w 0xc5417082691362 0xc2c14d8291061e 0x26dc54389cd061a 0x55c46186bb0d7e) (w 0x47c3358875117e 0x54c446893f0192 0x21b41c3880b0f42 0x1941cd807d1b12)))))))) (q (q (q (q (q (q (q (w 0x642064c2c5009e 0xe6c13d80c905fa 0x32603e8065009e 0x2b5427a84d515a5) (w 0x159a162c2fd18e2 0xc34326829b03ca 0x1a543b38d7912b2 0x7bc4db8c490d0e)) (q (w 0x249435d878903e2 0x3944d888691196 0x9e41388bc5032e 0x4cc08f81a304ea) (w 0x1c842ad82c5127e 0xe6c1c3807d0192 0x13c13d87a11016 0x3262027c15300ca))) (q (q (w 0xd040008ccb0c72 0xc34187829b00cb 0xe6434a8d7912b2 0x26c462481e703de) (w 0x65c35d89b7009e 0xaaa03ec8cb10d2 0x110c27e85010a82 0x1a1c1a087670efa)) (q (w 0xa6c14882e70002 0x88c12f82e505c6 0x2f14434892500fa 0x9bc13a827904e2) (w 0x1e84314804f0abe 0x2aa434587211016 0x1f62ad81970d7a 0x1a7421c83c30101)))) (q (q (q (w 0x135434c89d1149a 0x1a3417382e909ea 0xe46d380bd12da 0x202c271866b1196) (w 0x71435286bb136e 0x1afc4e6826b03d2 0x8ac112855b032e 0x47c0d1807d0266)) (q (w 0x3ada01cc7210f42 0x41848501061e 0xba434a860d1af2 0x23446d3868d05ce) (w 0x13c2af82250072 0x29244db880b0c52 0x4cc11181c50d76 0x7c415581ef03d2))) (q (q (w 0x1afc4e6807d04d6 0x68c08f855b032e 0x22fa01cc7a10e42 0x9aa03ec8b90cd6) (w 0x75c3728db104fa 0x89417182ed0d32 0xc2c14c82911b4e 0xc6408488691196)) (q (w 0x26dc0ab811f0cd6 0x273435e868b0d76 0x642040c8c30d7e 0x33fa05ec2e305ce) (w 0x18341a080010a02 0xc2417382e9061e 0x7c46d382ab0d1a 0x47c314855f017a))))) (q (q (q (q (w 0x1aec52489b702ae 0x21d446186bd0d16 0x3624436808111a2 0x202c01c80b5009e) (w 0x1f411282230f42 0x7a417682e28103 0xa6c03282aa817b 0x9bc0f381f1061e)) (q (w 0x2c3c4d88959061a 0x1aec4db81570102 0x230c35e868b017a 0x13c01c8d8910da) (w 0x1963d0811f00fa 0x1940528d870941 0x1f401c8d89111a 0xa5c60d4039927e))) (q (q (w 0x13d425789cb0712 0x13d410089c50bde 0x1cd436540398072 0x176c631850509ea) (w 0x1c2c21f8a6b16e2 0x30a201cc04f0072 0x34dc4614065886a 0xa6c28785090bca)) (q (w 0x2f63978b3e8103 0x2fb400040c98072 0xf3c2b7858509ee 0x15242fc8c5907b6) (w 0xce459f807d0c7e 0x65c35d8a4906ea 0x13c064855b023e 0xe41ba81bf0336)))) (q (q (q (w 0xa6c03e40c9804e 0x1d9c3be854109fa 0xb9417182b10d0e 0x9d4138868b1552) (w 0x19ac30586bd10d2 0x47c40881f1032e 0x202c390855b0556 0x20aa03ec04f0abe)) (q (w 0x2ed40aa4133978a 0x1e5c1a587af190e 0x13c14b85050672 0x6fc1ba802700fa) (w 0x32431480390336 0x2cfc0028efa82a7 0xce43cb8c1b0b22 0x9c064807d052e))) (q (q (w 0x54c314819b06ea 0x1f42578039037e 0x6fc0cd86290192 0x1f6013803906ea) (w 0x14541cb8bcb0b85 0x225c5d3846707c6 0x55c02785050f5e 0x1fac13c81430446)) (q (w 0x3ca064c89f1126 0x46c14f8107088e 0xa5418440f382ae 0x3cc44c41078622) (w 0x225428881eb0192 0x50c1158225113a 0x1fac13c826b1126 0x227a064c00115ca)))))) (q (q (q (q (q (w 0x408380c9017a 0x28a44e689a9052e 0x1aec35e86bf136e 0x2b944498b0102ae) (w 0x1f445187a1105a 0xdd40db81bf0336 0xc6a01cc0270072 0x1f3403ec11f0346)) (q (w 0x1d2c13d826f0516 0xa6c7608000817b 0xd0417282c305a2 0x38c35e82e70d16) (w 0x145c3e681a3111e 0x13d4211843515a2 0x1d2c3ff811f017a 0x32601c827b063e))) (q (q (w 0x842c18359192d 0x4401b851903fa 0xa6c29f800109fa 0x175c29687ff0456) (w 0x242c343876709e6 0xb9417182f1119e 0x1af40e2868b1552 0x65c13a82711362)) (q (w 0x1f404b811f017a 0x3240cd81bf0f9a 0x157c13d874b063e 0x861578039009e) (w 0x1b5403e82f1154d 0x2214098877b023e 0x66c0df81b702e6 0x1b5201bc04f0682)))) (q (q (q (w 0x47c0b28841033a 0x12bc4428953098a 0xdc17382cd197a 0x211a05ec325009e) (w 0x2f602780bd1516 0x2a2c064c66f103d 0xe402780bd1046 0x38e0108539017b)) (q (w 0x78c25e8cf709e9 0x2f40718e35037e 0x14e40b940218042 0x1ffa05ec04f064a) (w 0x6a4071c74b167a 0x68c07140f3908a 0xc7c3a582f10237 0x50e01c83650f9a))) (q (q (w 0x140461541538002 0x7c42c1815302ab 0x13c0f180390e96 0x27dc3cc84f482a7) (w 0x54c04d826504c6 0x16ac01c83650f9a 0x27dc27a41538cd2 0x26c6d787cc8323)) (q (w 0x6462d580390322 0x98c0c881bf0f31 0x1adc668419184ca 0x38c0008c990a02) (w 0x13c0cd8421051e 0x1d2c0f8858303ce 0x140415a8cd081c7 0x172427a41e59932))))) (q (q (q (q (w 0x29d407987cc83d7 0x427a842f086a 0x54c0c880e303ca 0x13c0f3866905e2) (w 0x1d2c0f88583063e 0x38e05e80390042 0x13d421a811b0f99 0x6a408487fe81e7)) (q (w 0x29d421a88430f9a 0xb6c16b89ad09ea 0x843a5831f01e6 0xe405e80e31256) (w 0x210c08587fe81e7 0xc7c079811b836e 0x38c05e892b0e96 0x19474540f38072))) (q (q (w 0x25401a856d0592 0x7c42c1804f01e6 0x2f401c80210e96 0x46c0f5406581c6) (w 0x24ac18f874b00ca 0x19601c80bd01c6 0x13c03281e50001 0x1d2c0f8858303ce)) (q (w 0x19605e80390042 0x108442182db0211 0x24ac3a5819b036e 0x42c53a884281e7) (w 0x24ac18f874b0072 0x42a287ff0072 0x1d2c0f8858302aa 0x42601c804f03c6)))) (q (q (q (w 0x75c34180ef0611 0x1794112822b0c96 0x1a4452482690bd2 0x2b0c399872b13c2) (w 0x43ff829b09ee 0x79c15780350e96 0x24ac0f781e90386 0x160c0aa890b119e)) (q (w 0x9bc0f1874b03e2 0x3a2c28b83ff0ba6 0x2f408485d10846 0x13c03283650042) (w 0x4da032c0e30072 0x2f62b78571072e 0x89404087570c19 0x1aec4db8a49061a))) (q (q (w 0x2104098819d0d26 0x47c000829b098a 0x93c4238c150a02 0x221401381e903e2) (w 0x70c032827b146a 0x157c157802103ce 0x2c5a010c04f0072 0x9b2032cb5d06b6)) (q (w 0x1d3c4e682050fa6 0x25c6b289770d7e 0x7c4027877b0fc6 0x4f2040c885049e) (w 0x34bc0328081037e 0x130431184bd108e 0x12bc4a989cb098a 0x13c01084910b36))))))) (q (q (q (q (q (q (w 0x33bc73440658072 0xca40b94081809e 0x13c03280810502 0x3cc13640658042) (w 0x4111829b0286 0xfa41cb887b0aea 0x223c35f89cd1352 0xc7c3a583410336)) (q (w 0xffc17f87ff16b6 0x175421185170136 0x165c1b287cd0502 0x9ec02780210986) (w 0x223a040c03900ca 0x28ac3f183970492 0x17541ff831f0e96 0x9ec02785970502))) (q (q (w 0x20419387cd0136 0xd942ea84230a2e 0x9ec26182810b2e 0xe4027802100ca) (w 0x2434334890a8043 0x1df414d8da480cb 0x1a5434387ff0d8a 0x9c40e282e905e2)) (q (w 0x1f44d882e305ca 0x16ac027855f03e2 0x2aa4345806504f6 0x1d2c08f81970d7a) (w 0x4aa032c1a3012e 0x11dc29480fd03f6 0x145c57d835908fe 0x2ddc2a3862d07fe)))) (q (q (q (w 0x47c0d180650b06 0xc7c1438d330f9a 0x7fc01c827b0e96 0x15344e540658042) (w 0x84c01b407d8a52 0xe4010806503ce 0xf9405c8afa806f 0x20605a835906da)) (q (w 0x19472784e300fa 0xdc02780390042 0x208a01bc11f0346 0x12f4009407d8192) (w 0x1dec0df84c50027 0x221403e81df006e 0x13c01080651c9e 0x47c04040378072))) (q (q (w 0x138c26285e10fc6 0xa14442877b00fa 0x1947278039006e 0x27b201bc04f0042) (w 0x414785010cba 0x88c4db8a830612 0x25c0cb85d90d76 0x1dec0d48551023e)) (q (w 0xc3c442807d108e 0xe401b832b1082 0x13c01080651c9e 0x2040df80128103) (w 0x840ef80370656 0x16e428c401380ca 0x284362860b09fa 0x8ac112853f0d2a))))) (q (q (q (q (w 0xa6c0f8804f0abe 0x274139853e806f 0xdc13689790142 0x248c467890b10e2) (w 0x273417482f105ca 0x1afc36a868b1552 0x230c0ce81570d7a 0x221408f884703e2)) (q (w 0x19401081ff0552 0x4e0098039049e 0x1f201bc2330851 0x8403280370026) (w 0x27c2009c04f0072 0x4c13d8b45037a 0x8440280128043 0x2e742398cde806f))) (q (q (w 0x26b43538ad5194e 0x11541b284c305ea 0x8400981bd0e06 0x30e42b74039806e) (w 0x20a404d8821072e 0x2b4453a851708d6 0x174c61383ff0846 0x1e6c01c82810baa)) (q (w 0xd943e681bd0e06 0x4c01087ff009e 0x9466f4039806e 0x130c17a8149029e) (w 0xbe473e4025837a 0x1734239802503c2 0x1a9c5a58357086a 0xe42cb8595135a)))) (q (q (q (w 0x13c00981bd006e 0x26b44ed40258042 0x940108013037a 0x4e00981bd058a) (w 0x15c41e78cd30a09 0xd0410d8e0f0aea 0x1874366865b0cbe 0x11c402780130736)) (q (w 0x32fc28240218c7e 0xf3c756856f1012 0x378c2a783570b2a 0x11c4010870b18ee) (w 0x8631f804f0026 0x78c65f85051855 0x20245348356804b 0xbf40108c70806f))) (q (q (w 0xd5c2aa84fe8073 0x13dc2b88c6f0b36 0x292418685e50446 0x435d829b136e) (w 0x1b3430d81571602 0x99c2b0834f01ce 0x13c00984870736 0xe40d781b90336)) (q (w 0xbf431f85f918e2 0x31bc645803680cb 0x146413684f70446 0x1af435f8aa9139a) (w 0x5d404b8b0103e2 0x171c1ee86b30bda 0x1c2c63b8de30a9e 0x6bc638852d00ca)))))) (q (q (q (q (q (w 0xbf401c819b0372 0x317a01bc04f0026 0xe63858cbf14d2 0x29435984270795) (w 0x322a032c013012e 0x1bbc11189650482 0x7c402782e514ba 0x2061a3800080fb)) (q (w 0x19403e828f0536 0x174c1ab81750a5a 0x165c6138cb90baa 0x13c01c88090502) (w 0x171c08f83dd18ee 0x4c01b80f50e16 0x348c34085748073 0x298414183cd00ca))) (q (q (w 0x14440f880251012 0x1c2c2e3811f18ee 0xd54009803701ea 0x19602780390b2a) (w 0x5d43e385431575 0x1c2c01c835500ca 0x292a01cc013009e 0xd42fc82e709ee)) (q (w 0x196682863b0c86 0x34e203ec3311a51 0x66c2b789bb09ee 0x845f58a73079e) (w 0x166403e863f0bf2 0x99c14d806506a2 0xe6c0278ccf0002 0x121c01b80f5023e)))) (q (q (q (w 0x13fa010c0130072 0xd5c30d8a6917de 0xa6c03280210a92 0x13c6678d050002) (w 0x121c08f82670736 0x4c01b80f50072 0x2b8c17b84fe8043 0xe6c0278bef0c7e)) (q (w 0x2f5c2f340658026 0x13dc1ac8c670002 0x259452485190a36 0x47c17286ef0dd6) (w 0x15fc0f8803701ea 0x1942fc84870042 0x14b400980390736 0x12ec102856480fb))) (q (q (w 0x230c128834f072e 0x190c347874d05f6 0xa6c172807d0de2 0x187430780010a0a) (w 0x842bf81f100ca 0x121c1cd8267023e 0xdc07a804f0072 0x30d45d140218026)) (q (w 0xa2c5b340378336 0x388c5db8b128073 0x5cc14584df04de 0x2d3c4d0851f17d6) (w 0xd5c1e785750446 0x393c1f38cbd08e2 0x8466b8a030b26 0xfa2032c04f0026))))) (q (q (q (q (w 0x27844d482690fa6 0xffc13787ad0f52 0x35741e580a51522 0x2dcc23880650a8a) (w 0x164c0b982810f0a 0x13c72783e7197a 0x4c0108a0319ae 0x17e42298a0680fb)) (q (w 0x1e145b98001197a 0x393c1f381730502 0x280c0278cd70b26 0x1f603e80130042) (w 0x29403e84f70179 0x2a446ae83ff0796 0x1e145b980650a8a 0x32f4137828108e2))) (q (q (w 0x164c72783e702e6 0x84501804f19ae 0xa0461540658026 0x280c03ec59302e6) (w 0x13c009802119ae 0x335c501804f1d96 0x210a05cc0130042 0x8400988370ce2)) (q (w 0xc2c3e9849c817b 0xcec35a852702b6 0x1dcc3488287061e 0x14b428c87710e9a) (w 0x13c2c98e1f15fe 0x13dc50381f11406 0x2f40328a1b0172 0x4c0108cd70656)))) (q (q (q (w 0x5cc5b987d4817b 0x19405c8505017a 0x845018cd70b26 0x4e00d804f0026) (w 0x37a010c7ab0001 0x13e0008d870862 0x21240ea87c50bbd 0x5e2032c0130ca2)) (q (w 0x52205cc013014a 0x1fa408883910dd2 0x186457c40bd83c2 0x8fc42b40c98a26) (w 0xa6c13280ba81bf 0x205dc013018a 0x1ab440940e393da 0xc1a077c119023e))) (q (q (w 0x9943be869503a6 0x22446bc820303e2 0x3bc05d8d0905ca 0x230446b885511ba) (w 0x18a415780a50142 0x1e545a1829b05ee 0x3843458e370ca2 0x3be00986670d22)) (q (w 0xa6c78080e711c5 0x3bc0528b431c6e 0x4c17b86670d22 0x122c3518cfa81cf) (w 0x1c443288769090a 0x330447140ef8026 0x20cc409811f01de 0x230446b885511ba))))))))) (q (q (q (q (q (q (q (q (w 0x6e46ac80a50142 0x39c0cd81b3037e 0x39e000828b1686 0x31ca077cbb10c85) (w 0x115c00040e781ce 0x3d6152800081e7 0x2084c6130001 0x17cc000410b8c2e)) (q (w 0x4c62f880008237 0x209bc5f50001 0x176c310413d8a02 0x54e2ed85068287) (w 0x11720adc5eb0001 0x4c31941758bb6 0x646227800082f3 0x17120d4c45b0001))) (q (q (w 0x4c32b41d38026 0x7ae00985c083cb 0x13b20fdc0130ca5 0x4c32a42338026) (w 0x9062ed82ac847f 0x2124c0130b1d 0x176c282424f954a 0x97e0098c6084a3)) (q (w 0x2131c0130d51 0x176c60d42678a26 0x9d65f4800084e3 0x194213dc94d0001) (w 0x4c36142838026 0xa66009853c852f 0x38214fc0130ccd 0x4c37c40e18026)))) (q (q (q (w 0xaa60098740854b 0x1d6a155c0130e91 0xad400042ad8026 0xb160098768856b) (w 0x20d5c0130355 0x176c3bb42d78b0a 0xba6496800085c3 0x2fea17fc5db0c01)) (q (w 0x214c000430b8bb6 0xc7e4c28000861b 0x187a19ac0130ed9 0x176c08043398bb6) (w 0xcee00987908203 0x21a3c0130c05 0x2f34000434b93d6 0xd9667c8000869f))) (q (q (w 0x136a1b3c0130f25 0x4c3e5436d8026 0xe1e370800086eb 0x21221cdcd0f0001) (w 0x3544000439d8026 0xeae56d80008743 0x25221e1c0131489 0x255400043c58026)) (q (w 0x4c23243cb8026 0xf8e009895687bb 0x259a1f2c01312bd 0x4c49843e78026) (w 0x10a6009896a8843 0x25f2217c01308f1 0x4c4da44358026 0x111e57c8000887f))))) (q (q (q (q (w 0x274a227c01310fd 0x3b8c00044538026 0x116e00989de88af 0x20e7c1cf0001) (w 0x4c36e445d9dce 0x119e3b0800088cb 0x75210ac2150001 0x4c34f41d58026)) (q (w 0x4c51c44698002 0x12162ed84ca88f3 0x2bd2114c0130451 0x4c5a444878026) (w 0x12464fd80008917 0x189224eccbf0001 0x4c06244a18bb6 0x33600980cc818b))) (q (q (w 0xf225ecc990001 0x4c031403d8026 0x1306009870e80c7 0xd720bec01302f9) (w 0x4c5a9435d8bb6 0x132e2ed8da88987 0x2246c48d0001 0x258c00044db92ba)) (q (w 0x13b600987b889bf 0x2292279c0130ab9 0x4c0bb44ff8026 0x13ae00984ea82ef) (w 0x2332280c58d0001 0x4c48d45058026 0x12e009804a8a0f 0x2286c013173d)))) (q (q (q (w 0x4c49044ad895a 0x45608a80008a27 0x228ac6110001 0xadc00045178b02) (w 0x14865fb8000856f 0x1e3a292c6350001 0x4c24f45278026 0x3ae00980ea893f)) (q (w 0x202ec01300b9 0x176c3c545298e1a 0x14f62d780008a73 0x59a1bdc01306f5) (w 0x61400041678026 0x4e00982a2830b 0x2151cb730001 0x55400041038206))) (q (q (w 0x6064800082ab 0x35c2064c5db01cd 0xaaa073c2ab09f2 0xd64475898b0f82) (w 0x22dc19d88b48a87 0x23fc74688428a8b 0x15364ea81988a97 0x2f4a2a7c1bd0dd9)) (q (w 0x384c44945518a5e 0x98a2aac8b7116a 0x68441e455b8536 0x158614d84f28abb) (w 0x1d344d384d9040d 0x2fc3f542078552 0xf4e1e9834089b3 0x123a2b2c13b131d)))))) (q (q (q (q (q (w 0x12ec2638beb12e6 0x6840d3882d0fd6 0x123e0cd89fd1136 0x226c262819d1059) (w 0x226a2b4c80d034a 0x15a40d0819f09b2 0x15fe0d3889a89b3 0x160626c882d098a)) (q (w 0x173c045848f0639 0xcac1e982f51756 0x2fac2c087eb0092 0x66c2b484d9105a) (w 0x20b40d0889a891f 0x1354187844a89b3 0x123c454819b07a6 0x229c22288928897))) (q (q (w 0x13d4215844b05fa 0x123c454819b009e 0x674406819f0fd6 0x53a215c82d09b2) (w 0x4442e7444b8336 0x66c06d84d58896 0x5fc1a044d98856 0x66c0a7842b0336)) (q (w 0x135406940cf819e 0x10ac0cd84d9019e 0x32c0c18340819f 0x32e0cd842b019e) (w 0x1bc07c802b1099 0x66c065814e82ff 0x20c2e780dc8197 0x32c0cd802b109a)))) (q (q (q (w 0x10ac225810d0222 0x32e0cd814d019e 0x32c215808b1755 0xd361a6842a819f) (w 0x2dfc069817f030d 0x66c17a82f90b9e 0x33c065813b0856 0x173c01780d282ff)) (q (w 0x66c0bf80cf0596 0x1c404780c28897 0x374069844b109a 0xbe45d585cf16fe) (w 0x51c1658113021a 0x66c06580cf02fe 0x1c404740c38856 0x44c0868357109a))) (q (q (w 0x2dfc215819b030e 0xc8c761408f8856 0x10ac0478b290222 0x1bc75f884c811f) (w 0x11c01f8049011e 0x23e06180c1018e 0x30c0238b7f0855 0x66c09f83d28183)) (q (w 0x132c063c0c30182 0x66c060842b030e 0xd5c4b9895a8197 0x23c065841f0a42) (w 0x30c024842b164e 0x2eac0a4408f818e 0x10ac0cd808f0116 0x173c1a0408f818e))))) (q (q (q (q (w 0x10ac0cd81110282 0x23e06180c1011e 0xf62be839f0079 0x227c45082e104f5) (w 0x26c13c871b007a 0x22644f488a710f2 0x12c41c783890722 0x22a445183850872)) (q (w 0x23c3f5842b091e 0xf644b83d507fe 0x10ac01e86a70afd 0x1faa01ec08f0fd6) (w 0x10ac01e8c4b0afe 0x2d2c2bf403d811e 0xf604787eb007a 0x60c53a856507a5))) (q (q (w 0x226c01e819b09ea 0x10ac04787eb034e 0x20340d187ea807b 0x226a047c34d007a) (w 0xf4406808f034a 0x23e04a8248807b 0x224a04dc1b718a9 0xa7a060c03d02ee)) (q (w 0xc2c20f40c392ea 0x13d453a841d0962 0xfac1ac8270818f 0x31542038099081a) (w 0x6d43f584b1097e 0x228c08e87311146 0x2e4426288a9036e 0x33e258841e8197)))) (q (q (q (w 0x85a08ec1b7018d 0xca40bfc59f0502 0xd3604b83e684f7 0x23c21c7c9650555) (w 0x1d4c119439f8a96 0x52458c8e0087a7 0x5dc44c440788e6 0x2cc06d440d9126)) (q (w 0x30a42a983930512 0x5cc5f58cc7180e 0x1c2c00480050516 0xbe400640058656) (w 0x3e4144c14905ea 0x2e8c048810d030e 0x1324195827b000a 0x240cd84c70976))) (q (q (w 0xd5c024831c800b 0xa2218ec28b198e 0x24c18e8127021e 0xa2c50242898012) (w 0xe4c14488808727 0x1413d819b1c46 0xa2601f814e800b 0x10ae17a82f90015)) (q (w 0x2c225c221029d 0x198416783250ba6 0x1cea26ac42b0682 0xf6226cc9bf0342) (w 0xfc18e8e010056 0x220426a809309b2 0x388c145839304f6 0x46a049c0050336))))))) (q (q (q (q (q (q (w 0x59410b85610cb6 0x744428885b0eba 0xd0400d87371332 0x3a18ec28b02e6) (w 0xd021c9c9bf034e 0xe4c39b8007050e 0xc7404881870222 0x12ec002819b02da)) (q (w 0x9ec049832b0992 0xe341384091891e 0x4442d8814f083e 0x13541ab82870016) (w 0x140cd80910856 0x24c26484bb098e 0x9c408d409184f6 0x30a432d85030716))) (q (q (w 0xd5c6638217180e 0x144cc84c9098e 0x12ec1458173006e 0x244049832b1746) (w 0x24665b81fc800b 0x24e0018a931365 0x220402082e117d5 0x2ec0be4027804e)) (q (w 0x22c40b2801b0177 0x5b626284bb11ca 0x66c3f181ed1101 0x47c0d2816c83db) (w 0x9c0b6c1ed091e 0x9c1288578804f 0x3141cb881d0446 0xa6c0b282051336)))) (q (q (q (w 0xaa4348874d101e 0x12ec0b68815053e 0x9e0f6801b091e 0x5b6711819b13f9) (w 0x9e0b680bf004d 0x2fe41a81a111c9 0x1a540f4827704d5 0x2ec0b6c18d1b22)) (q (w 0x278418a83110456 0x220c14f8435018a 0x231447d88b102ae 0x123c0d0885d11ea) (w 0xc84122826883db 0x179210bc3030572 0xf1411284fb1aae 0x1d943838217060e))) (q (q (w 0x5740f881ef0d06 0x98c17281610316 0x1bcc4f0829b0176 0x3843d3829f0d22) (w 0x302460985e4842f 0x5b43b282b9057a 0x314112822b0d06 0x4840c484f3086a)) (q (w 0x1bcc3d382170246 0xa6c14f80e113c2 0x20bc41f801b0313 0x7b441388391062) (w 0x140f6c48f0c8e 0x3ec1d54005804e 0xeaa07dc31f08a2 0xffc1b6421781f2))))) (q (q (q (q (w 0x226c54d8151171e 0xc345058aaf0a06 0xd9407d80f3007a 0x226a15ec3ab0232) (w 0x22a4257899d1bfa 0x1ae44f38753089e 0x15d4349857b0d76 0x14041cd8893105a)) (q (w 0xf425280f9109a 0x225c1d5811906ca 0x3ec09e825719ba 0x21e207cc0f3057a) (w 0x3e4127839706f2 0x4641748359007a 0x3e615e88970756 0x8fc3e789750d25))) (q (q (w 0xc641d58119007a 0x29cc4548b27105a 0xba407d850306d2 0x4dc1478056847f) (w 0x2274449823f0bf2 0x20b407988951096 0x22a4557889b164e 0x3ec281836914e6)) (q (w 0xa7a02bc0f905d2 0x8fe17280f98de6 0xa92021c0430289 0x95e439814593ce) (w 0xaaa15ec57d01cd 0x9e41a643119352 0x2a44b983f6863b 0xde604b8248869b)))) (q (q (q (w 0x1fea1c5cd6f0491 0xe6e3f587f91c26 0x155a18dc2790635 0xe544de8a6d091a) (w 0xe5c1ab8af30092 0x7640e881db03ba 0x4ac4df885b039a 0x14ec56c83f5014e)) (q (w 0x3f422089730e8a 0x35d2053c19108ea 0x15e4637855707e2 0x7340ec81d1039e) (w 0xf664e18bc4839f 0x123613581d30731 0xf6412481a70fe5 0x1e5434789e1091a))) (q (q (w 0x15ec14182a9053e 0x69c18d43d98aea 0xc6e3f988ed1476 0xfd400d83ff07b1) (w 0x73c1dd865900e2 0x26ca0e7c0950322 0x1f0c2ba43d9827a 0x28244a383bb0722)) (q (w 0x24bc114448d815a 0x73c47d8943187a 0x2824246865907fe 0x3f408c801b015a) (w 0x4a41ec80a70322 0x19020e7c09508ea 0x56c1eb835705fa 0x251c1dd8a670aea)))))) (q (q (q (q (q (w 0x73c0c880ad1412 0x56e09480a708ea 0x216c1c9845b10a1 0x4a40ad83fd0776) (w 0x29c23a80fd0232 0x141422d831a82b7 0x46400d8ba30266 0x7d40188159014e)) (q (w 0x4ac4b7819108ea 0x126a053c0fd02b6 0x11ac13841339432 0x29e23a80a702b7) (w 0x1d7a0e7c1a5101d 0x388c20d823301ca 0x7f40ef8a2d0976 0x6c2ba8af703ce))) (q (q (w 0xec038807304a2 0xffc5328095076e 0x7442bc40e595be 0x14dc4b980e5039a) (w 0x29941db8adf0056 0x46405380f3089a 0x17a2053c47501fa 0x213438b84f914e2)) (q (w 0x3f4220802b0eba 0x1c5c18e800e81cb 0xff2007c84d0e4a 0x29dc07087a701ca) (w 0x29c07981530d12 0x313440041e788ea 0x13e42a8852d068e 0x2aa418e87fb0736)))) (q (q (q (w 0x65a114c1f101c2 0x1ff447d8bb3034e 0x7c44e782288467 0xde2114c29f0de6) (w 0xc6e3fc88f7034e 0xf41a3cae50491 0x1a3c119831b0452 0xd3400d8ab30552)) (q (w 0x46429b81e70006 0x54c22684750882 0xd1a0f3c0a701e6 0x8cc09482291746) (w 0x46400d800f0636 0xaa434780fd0882 0x79c1dc868914ee 0x3e07980a702a6))) (q (q (w 0x294c1fd8393011d 0x3f408c800f03ea 0x79c1dc844d08ea 0x1e9c07283fa801f) (w 0x11d4007897301c2 0xee43448a77089a 0x3cc053815303ce 0x182457b8414801f)) (q (w 0x23e23a86d70d12 0x56a072c9cd0555 0x7a0adc00f08ea 0xd3404181ad1d8a) (w 0x6a0d6c9730152 0x79e154868f1392 0x79a114c1190715 0x464114819112e6))))) (q (q (q (q (w 0x79e23a815b001e 0x1f943fd81671005 0x8a63f687ef0fee 0xd340d683af0999) (w 0x1fb453187f2835b 0x23e44c388b0868f 0xd1c0d3809704f2 0x1a3c3a689e10466)) (q (w 0x6b400d82a9053e 0x29c00784410232 0x11d40ad81910cb2 0x79c07e80030256) (w 0xe4c0948ba2835b 0x92404a885e8467 0x11d407e81190466 0x3e0d680a7001e))) (q (q (w 0x3c4b9847507f5 0x2142007c15b0322 0x1d7438b8465045a 0x6c00780950056) (w 0x6b404780a701fa 0x79c01e815b0322 0x23e78183fa801f 0xfec20b83c107f9)) (q (w 0x1aac056408f811e 0x3f4047802b0256 0x2b2047c00f08ea 0xac09584f50376) (w 0x15e2053c0fd001e 0x7340e880a707e2 0xae04780fd0056 0xfec1fe841d003d)))) (q (q (q (w 0x7e00784750056 0x6f427a846b13a1 0x7c001812b0057 0x22f2007c00f01fa) (w 0x9e45b2401f873e 0x1fd447b88b111f6 0xd9c4f0889b11f2 0x104c1cc408f853e)) (q (w 0xee40b484a8814f 0x56e00787d081fb 0x5f20d6c00f08ed 0x14b42a1855502ca) (w 0x2784245826f0bae 0x299c070829f1552 0x6ee1f9809504a2 0x44c0f3c4ad030d))) (q (q (w 0x140c6c183570a2a 0x1bc03381bb08ce 0x282c07e81af00e2 0x1c60d781e680cf) (w 0x7ec47989c3117d 0xaa4141868f0f8a 0x1fe472489168377 0x79e47b88e9116a)) (q (w 0x28ec0f88ae50181 0x79c0708aa90a3a 0x6c23384c709ee 0xa6c71688b08183) (w 0x272401e81f105ca 0x1a2c154868f0636 0x109c060823381c2 0x19c1fc83ff03ea)))))))) (q (q (q (q (q (w 0x282c07e801b0136 0x59405d406786b2 0x30644f88e9116a 0x31c445c8a111179) (w 0x146c172852d0536 0x116c449427983e2 0x30413c803d1132 0x4640708aa90d16)) (q (w 0x3f450583590036 0x306001812b001e 0x44431386c7026d 0x9e60c384730272) (w 0xc8c313811300e1 0x1c612981370656 0x15d404a857b0375 0x2da407041bb80f6))) (q (q (w 0x321451983ff03ce 0x31c429682210376 0x2c18781af00e2 0x17e419583231456) (w 0xf7a038c253026e 0x1d4736406b80d6 0xcac0358071155a 0x202038ca2b0666)) (q (w 0x1d5451681e3054e 0x1bc55680750aea 0x14f41ed8b7a8377 0x140c03581bb04f2) (w 0x2fac0078a0b08ce 0x119c27b850300e2 0x6bc08c80670182 0x3f40ad8a0b0136)))) (q (q (q (w 0x4ac0d68359001e 0x30423b40678006 0x19c1dd850308ce 0x2bfa035c00f1416) (w 0x2dc215800b0896 0x44c0c38323064e 0x1b403585b106ae 0x19c1dd8077075e)) (q (w 0x19e001812b035e 0xfaa035cc7302f9 0x1ac15488bb0e62 0x11dc1ac801b18e6) (w 0x53c023838100e3 0x29d4215800b02ea 0x61c1918327083e 0xd441aa80890972))) (q (q (w 0x11ac0384077835e 0x46403b83570232 0x2c9c001812b00ce 0x1340238a750702) (w 0x1c6001812b00ce 0x90425d814305a9 0x5d420f407785d2 0x21c041828c816f)) (q (w 0x1c473d8c2f030e 0xc09581af027e 0x53c566842a80e3 0xc09581af00e2) (w 0xb8408e823280e3 0x122a060c41f0107 0x6c0a9809301ca 0xc7c10a85028127))))) (q (q (w 0xd5c06083bd0126 0x2bc639807b079e 0x21c12585770036 0x1ee0d7834104de) (w 0x12ec0368c7104f1 0x1b60d780f3049e 0xc1d98e470125 0xe1477683948127)) (w 0x1b404984b1164e 0x1a5c13781130272 0xd04088800b0436 0x36c1af0276)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,76171477279255118063509618),(2,139098690838561),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,14161666199),(9,702640709861376022),(13,46),(15,104581233990652157318070354),(16,10067533938),(18,1121526065359798453),(19,1139534411252785185),(21,123709219791001),(22,127008760782983),(23,1171591),(25,1720455),(26,127558852821160),(27,8892339553210977157153),(28,132506990534801),(29,1058470171944542347),(30,442401),(32,1008926723255050264),(33,55616823422429918951276679),(34,7416311777694326096007),(37,481918149437284378),(39,1013397887357427826),(41,1504284744283185166),(43,14697775158),(46,1382802750310584181911351040286974821047517218),(49,58830449360938),(50,4612203982416341590042),(51,932331444663107723),(53,927820691229851670),(54,21924966771986693566006721618441377580608530767886),(56,72541342148154260957839499),(57,986403230782185611),(59,41210510241982017197717557580666142866),(61,288593678583395898313474669387509440536598),(62,1139543212648317116),(63,131956025983003),(64,14295646322),(65,65893873467259235313508374),(71,594281949503941147151430967328),(72,103365301502086),(76,113259361779727),(77,15101190301),(83,72544035116045354106413073),(87,13825605775),(88,13577312604388663763017),(91,981901281160970386),(92,43433863675930),(93,4243016879570935824406),(94,63173163291923003515019408),(95,1008926173768138785),(97,287),(98,517946396431958042),(99,15100805277),(100,75263233144817881511747599),(101,123705595158582),(102,409860005374984217),(103,123708883837042),(107,515043206896254627164032450700),(111,62265066808017147323080719),(112,420),(113,1062978720179241074),(114,303),(115,517973337956999210),(117,50032745381907),(118,282270278373146871828672757766),(119,13208990254245236752422),(120,9298240005718076661856),(121,14698569842),(122,99517816004722),(124,311),(125,15168397426),(127,62871780292669494613074056),(128,14161240179),(129,1139542662825025650),(131,11585073224685896048666),(132,136905640812658),(133,139104664068210),(138,9187518995683692052594),(139,2973983),(141,134155586650226),(142,1843357),(146,14462490561363849658374),(152,134155586912370),(153,1558365328307347538),(154,7416298266895443984529),(155,134154512908402),(158,129208120270962),(161,1135043461982617715),(162,381),(165,60453080139239443955613830),(169,15705333875),(170,1062978720179257458),(172,1058472919313989746),(179,2535581007247792619711620637384738),(181,515044717463179285298995609736),(182,3367566349224661081091790417276970943113256970),(184,9298244509318174343337),(185,1139543212648005808),(186,981901281160478835),(187,50031738748942),(188,1693419988130267192),(190,1745010702),(191,139104395690157),(194,127008291135602),(196,168799163937384779213455618639567203344412),(200,14295916658),(201,157232310468630),(202,157232310468622),(203,157232310435854),(204,157231907782670),(212,14161174642),(213,940939013525403965817992208413),(218,15100780689),(224,80273610948643),(229,98967590600871),(230,94018043199622),(231,83569393745953),(232,124804368777350),(233,1657386792527724592),(234,6107578394),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(242,208915598770236),(245,1657386792527921200),(246,9335133488363374272545),(250,132505379938511),(251,9335151511563211866289),(252,10847144907794660253702),(253,1711436585663037500),(254,11275657350),(256,16980385937),(258,190221619118139),(259,2454456318477612327347872306774022),(262,9150287690829002579996),(263,1585329197751205905),(264,9298280541963685781730),(266,1040451924674576498),(267,120406926319730),(276,76170960360528606516338704),(279,2170465435547780508135207559380998),(280,13355924648406880313355),(281,69521499751050090746601494),(282,10994736874783114616842),(283,14905446625006609326090),(284,1085496716705767562),(287,30239925518358),(288,12013682803),(289,1414190210337841178),(292,2147663886),(295,120410080493682),(296,15436898419),(297,12685041810),(299,68727060914236),(301,1504245711217672239),(303,6510280736),(305,30790016974870),(307,76171477279255118197964914),(312,119860996128883),(314,139103389261938),(317,16980517037),(321,413),(324,6789122479188067098759),(331,66528238829624),(332,931039717331005828323848421448),(335,432),(336,11289920813158069854226),(337,1139540460714762354),(338,416),(339,12081062034),(340,428),(341,424),(342,32438948806682),(346,15168348274),(347,1017930623036211314),(350,4612203994514123972650),(351,127243722429311588778786836),(354,2147696662),(356,1085491219147604110),(357,815239503753166984),(359,12684796050),(363,1062978720179503218),(368,127008224387187),(383,1135044009322422387),(389,119860794826867),(390,120410416423026),(392,335),(398,508963386433069073),(410,53332220182560),(412,16443220083),(413,517972787932479526),(414,132506252435665),(415,1035907082286850064),(419,1558365327501967376),(421,1139547610090455154),(423,9298276030114096889970),(429,15101141137),(430,9187460449436949430387),(431,1468216364308684806),(432,1468229558448218118),(434,14697947250),(435,6510215200),(438,436893146467745814),(440,126035128894307208792604731),(442,8389558380),(445,2535566149850446600698311792255010),(448,1080987069696835665),(449,259997331267128355574866067462),(451,124258907996274),(455,359),(457,8264798949741574537249),(460,1080990361922691111),(462,32989308665882),(464,128107802738802),(466,12175256455500821782538),(467,12175328513094859710474),(468,12175328519691929477130),(469,14698070130),(479,7563930766829495091339),(481,409871001766641678),(482,481918149437308975),(485,126037084298727963754987546),(489,226505905537056),(494,931043344219167655751412285492),(497,2535548808413768866215935795871778),(498,26391433527334),(499,463901001410535438),(500,1504246261309063182),(501,1504246261309030414),(502,1504245711217672206),(503,136904298864847),(513,132503232192683),(515,64382679312768550460063878),(518,119850391568398),(527,14631420018),(528,43433863675926),(530,132505043869801),(532,436899196801646618),(533,101716369547403),(535,32989308600346),(536,123709756219537),(537,9298280541963685781685),(538,517946946456313882),(541,1585329197751590944),(542,13577348635934797389872),(543,981870484633419790),(545,9298240006267967348906),(546,563016481592795165),(547,1099007517198532722),(548,1522266157712302098),(551,1711436585125765149),(552,124259512238194),(553,927827288299667478),(554,132506990731433),(555,139102516559986),(556,10201333784),(557,50031738748950),(558,1013424829016227954),(562,463901001343385614),(563,15168323698),(564,563012631691485213),(566,15101190289),(572,8043708236829399711766),(578,9298276019114752237646),(579,1585320400450592800),(581,11142887389280432676878),(584,139104932921458),(585,1117024664621220021),(587,30226244894692669781499910),(588,1288072926284922897),(590,16711590002),(591,66196436693305054948753422),(592,1135041810433212531),(593,896344759624742151614636867626),(595,1117015862554853409),(606,1058473471284396146),(608,247617327665806401165731299357),(609,63779392602162),(613,10403102835),(615,124258908258418),(616,8707921672962785812686),(619,120410550640754),(621,9187537021626939244658),(622,427411269541433626037819477481425268195334),(623,136904365744242),(624,37783396492986988307603485),(627,1135044007980105843),(628,37783396492969945877331994),(629,193520556769312),(630,72845455270018332964585528),(631,34155733468823776454246414),(632,139102918197276),(633,481917599077490714),(637,194620672491619),(638,194621209395299),(639,1117015863091527730),(640,1058466319492538482),(641,15705358563),(643,1008889885857415194),(646,247607957346974727824092749850),(649,6510206993),(651,16711852146),(656,14295416946),(658,128108608503922),(659,62871780058454819286024214),(660,123709085565042),(667,1085484072322023622),(668,75264487721590875659305075),(670,136902889504882),(671,2028404386284037923462673126735878),(672,891425031574052344718489354278),(674,8634112117636982063142),(678,2029367048981885141006),(679,123705863102487),(680,108203325485551235583762470),(682,108207494967626950399967279),(684,1080992019109970070),(685,517946396499173398),(686,1053928081825996833),(688,4243233054552609906714),(689,91277921253038966408863758),(699,101166680875153),(707,139103724855495),(723,623996742093032377854448730280),(735,511845831598309714870363812961930837426223),(750,53199119357155448965939336),(759,1080981022584717456),(770,12416606359),(789,940940819941246109653683413072),(792,103915124400275),(802,76171514199761564645048520),(807,13490135175),(818,94909310618605151255388186),(827,14351864145614343323654),(829,14499438098204019736582),(830,297135835857880420980431011864),(831,14647012050793696149510),(833,14942159955973048975366),(834,15089733908562725388294),(837,3449143),(839,3514655),(840,3547451),(841,1288061931168702486),(842,14315123789751604543522),(843,103365435662481),(848,13892763783),(849,1855545175393804320),(851,132506251927705),(855,68727597850732),(856,15436783822),(860,3383583),(864,14315123807345938333762),(868,136355616964813),(886,123705259122711),(889,3547447),(897,132506252435616),(900,190229672321083),(906,80273610948709),(908,15052993570294320398402),(909,544997684231667760),(916,1585335794821365792),(920,3514703),(923,101716369547399),(926,139104932528242),(931,3383643),(934,3514715),(936,1116991675178483832),(938,1067469673812541582),(942,1053922586415644778),(945,563003285842886688),(949,12323713114717175414801),(956,563003285842821152),(975,12322934001327489499150),(977,113813010628743),(979,3449203),(983,129207784661199),(985,549957784193497929607120731413282958934050),(989,3449209),(991,64078972100324597892792456),(996,98968060395688),(1003,1058459725644046478),(1005,10552519480646496944142),(1009,85772108693537),(1011,1720343),(1012,6789217058629136621704),(1062,80273610948662),(1064,80273610948666),(1067,927821796849270862),(1069,981864992377716826),(1072,720662262310920328),(1073,68727597850684),(1083,1135006073687965820),(1088,123155772538913),(1093,119856968712215),(1096,15089733922307694616582),(1117,119860592492571),(1135,98968060395691),(1156,119857170497679),(1172,6789108968389117878408),(1175,1008885488952279089),(1177,28455182449),(1179,563012083009732650),(1180,1612398074985766950),(1181,1720391),(1182,1360149213027319825),(1185,9150621011627119288416),(1186,1080917242319331386),(1189,123151745507355),(1191,13872496542763753201752),(1192,126458467762203),(1200,1558357078010716186),(1202,3481959),(1207,13960339591),(1209,116562259992721),(1210,3547423),(1212,11142297321521979711530),(1216,86446830160536372779540512),(1217,1288079525166710798),(1219,11142315338119512449038),(1220,932354533937168400),(1222,1135043461982617785),(1223,14027399318),(1224,3367548648892260790728930442054176270729756678),(1225,72846340956976084891861126),(1227,1085484072322015371),(1228,12416606354),(1229,11585037213481465954351),(1233,103914385932346),(1234,132506252337312),(1235,3514721),(1236,3481935),(1239,86446239810682816666394656),(1246,1134987379708313724),(1248,123709756678351),(1251,1135044011469906035),(1252,10552519474048621871126),(1253,16980385992),(1256,123709286916303),(1259,10552519508133482332182),(1264,3547439),(1265,1288072927291637782),(1266,1139531116476752071),(1271,3383631),(1274,114363102470286),(1284,936862535235272838),(1285,15503868111),(1286,12322906976431257542670),(1291,15503843478),(1292,14631010331),(1295,14295441555),(1297,9150670557827942449320),(1298,126454307012635),(1301,129206173802669),(1302,1135039063399211180),(1304,136351858401432),(1305,6494024117452704669832),(1309,1035947767102824487),(1316,3416435),(1320,11142315338119445266446),(1322,13651153631026661179442),(1325,14942272563556993163270),(1329,190221619183675),(1332,16711852213),(1337,16980336840),(1338,15101132957),(1339,127008761307302),(1340,1612398074918617126),(1341,986402131404865678),(1342,3481963),(1344,1288149350664634390),(1345,11585073225236054728730),(1347,3416427),(1350,16174915760),(1353,127007821758663),(1354,9335137998015014060238),(1355,1085497817761079469),(1356,123709756661920),(1358,1504311682318065711),(1359,16617317561419301641822431885672923142),(1360,14630174747),(1361,13893206166),(1364,3449191),(1365,127007486197902),(1367,15101288648),(1368,114363102478537),(1370,120409812025491),(1372,115462614106247),(1374,10403102867),(1375,128646484713515),(1376,29922832695026112912244742),(1378,16711614569),(1379,1121530463741853896),(1381,1558298803491651610),(1383,123709085106321),(1384,132506252378321),(1386,15101173920),(1394,9664118799),(1395,120410617782426),(1399,1612345298024603689),(1407,132506990739625),(1408,1288061931168702478),(1410,101715027345545),(1413,262473514573395310948597170186),(1418,515043509127709532471063355532),(1421,262466865186225991416331452422),(1422,76171219020334487643259057),(1423,71333560125763489681776779),(1427,14698479773),(1429,126457931743432),(1430,9187564045425672847533),(1431,12987052816778052313120),(1440,37783101309035418944249882),(1441,113253321924623),(1442,139103322103961),(1443,1288055334098911249),(1445,15101198489),(1448,1053968764360220730),(1451,1288072927291588630),(1452,1053968764360220726),(1457,8892389113150192607367),(1458,91277847448039477437923375),(1459,1085497266461343889),(1462,1085496716772876464),(1468,15503376519),(1470,72845344589573134576918664),(1475,70427603630808318149271692),(1476,9298280541963685331113),(1477,1504313881341321230),(1478,10552551008594010005558),(1482,91282754871981364071415822),(1483,886401642377635721902182293551),(1489,123155504037921),(1490,128102769434758),(1493,101716369547318),(1496,1612416766616059942),(1502,1062978718636040331),(1503,1139547611030405333),(1505,1135030261869674529),(1507,1228883),(1513,13208386729564038815782),(1514,1765467133854670854),(1520,1058466322848104590),(1523,1008905284121591904),(1525,16980181149),(1529,138553499271369),(1534,15503794326),(1537,8597011493599558443158),(1540,11437499272096421175334),(1543,127558852665510),(1548,679959),(1553,1666466566462398514),(1555,132506990485680),(1556,132506722107537),(1557,129758144512172),(1558,1085496717980950733),(1559,103915124400267),(1561,1228871),(1565,1053962173465305238),(1566,1035951066040360999),(1569,64079857652130375701569672),(1578,123708950970525),(1579,120410281820243),(1590,139102919475407),(1591,129207784546474),(1592,16712007833),(1593,113259361722383),(1595,16712081577),(1596,16711360617),(1597,6789163015433339715729),(1599,113260167282715),(1608,98967590600762),(1615,1117020816128934038),(1619,9298172442926768193692),(1622,138553096478876),(1626,905307647808536721),(1628,1121528814205984944),(1634,1558304301049831450),(1635,132505379938449),(1642,1058466322915647630),(1647,557128634464950065476003823750),(1649,828755250907390087),(1653,136903292166328),(1655,124806650757288),(1657,10469425179),(1663,9298240006267967250602),(1666,16711999657),(1668,11437499272096421175318),(1670,1711436585662947388),(1675,810742502202212376),(1676,1053941280395296874),(1677,98967590625448),(1678,927840490828922958),(1679,1035941169227751463),(1682,136905372401833),(1696,810742502202146832),(1697,1035926881885814886),(1708,1008919572671488015),(1709,41875225666782005104206695762565955729),(1718,108203325476538538166509615),(1723,1085487920612253835),(1724,14351864159359312551942),(1730,1085496717511073962),(1731,123708950970513),(1736,14351864157160289263626),(1738,13872496542763753201720),(1742,132506722099345),(1743,11437526291494759424041),(1744,767614100285683728870908674075),(1750,262474119626695491017844785186),(1751,132506251952273),(1752,14942159963120948363279),(1765,9297861641219789971484),(1771,1008921229322158224),(1777,136905372786872),(1783,14631002247),(1786,55617266144289887205113992),(1794,810742502202245148),(1797,9298244509318241558704),(1799,98967926169768),(1800,85768417001505),(1809,123155772473377),(1811,9150666051479267508358),(1819,113253590360079),(1822,1288082823701569558),(1823,927820694585720865),(1824,1080949682677350433),(1825,85771570864144),(1829,981883686357368922),(1830,85772108308513),(1832,136354072559643),(1833,79168729899023),(1834,98967925956720),(1838,138553095847963),(1841,981888633891168346),(1853,6789194545029046280331),(1856,515045322516402917370663878790),(1864,123705595469969),(1870,1134992876326101017),(1872,8264992619920727711840),(1876,1837511533753065478),(1889,56825306493165181198278796),(1892,13208337187767570735142),(1893,1139543212648317117),(1894,138555110105273),(1915,1612371136950886438),(1916,13208544363248182157350),(1923,129208120115407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209581 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a044c089077d 0x9a411180890106 0x107c08c829f13c2 0x6c0578c7300da) (w 0x9bc03d800b0d2e 0x19c0d781190682 0x1c408981110276 0x1c40c180030256)) (q (w 0x1ae035801a80db 0x5ec215814f008e 0x5440d78327185e 0x54434b806a80e3) (w 0x1ee08c817c80d7 0x6c639806d02a2 0x1fa4005408380ce 0x6bc1a0857701a2))) (q (q (w 0x4fc19b80d28113 0x6c064817c8127 0x90416a84710286 0x4440248beb083e) (w 0x15dc044800b01aa 0x6bc04180930682 0x1ac034806f02a2 0x19c036816900e2)) (q (w 0x1a608c80030256 0x1360268047086d 0x16540268183029d 0x1a9c57f8e0b0bae) (w 0xbe414383410656 0x11bc0a7404d835e 0x88454683571656 0xa1c02685470aa6)))) (q (q (q (w 0x1fa2026c1af05f2 0x1fa2035c003174a 0x2da036c00300a2 0x53c1c6847700ee) (w 0x1ac321806d06a6 0xa2c140800b0222 0x1ae61781af1cf6 0x34c036cc7300f5)) (q (w 0x21c0c3815100de 0x4ec09f842b0502 0x6c0268c2f00d6 0x4ac0d7806700d2) (w 0x114420f404d8006 0xb9c4cc88510ab6 0x464094884d03a2 0x3e41714067809a))) (q (q (w 0x29dc6a181f100d3 0x4645d581cb19de 0x76a035c2f505ce 0x2a5c51140718252) (w 0x6c038806a80ef 0x2df2033c04d00ce 0x2da035c1b30516 0x169a041c3550972)) (q (w 0x288c2d08a230b2a 0x15d40128402810f 0x16541e78a8d0d92 0x6c06f83c2804b) (w 0xf3468e85d50516 0x15cc1ac8397075a 0x1c6c2885b0a56 0x2c0e5800d19de))))) (q (q (q (q (w 0x2262ca84551a36 0x9404482811519 0x147c1aa82708113 0xf542e884b91856) (w 0x9404481e302aa 0x2c7454640258b2a 0x10d2044c5030992 0xb6c0bc409382ae)) (q (w 0x20dc0ab8506815f 0x3060cd81b30372 0x84465c84331639 0x282c0078a1681a3) (w 0x2304188825a81ab 0x21f41a2834301aa 0x11ec08c836c81bf 0x7c41c7851c81f3))) (q (q (w 0xd0c06f88c710fa 0x4641d540df8692 0x3e61ff80f881fb 0xd206fc0df1129) (w 0xd6153813d03c2 0x4ae04f81630329 0xb1209cc1570171 0x73209dc817023e)) (q (w 0xedc12741438352 0x24040da880282ab 0x56e74e81a50346 0x50a0bdcbfd06ad) (w 0xb5c1da847b16f2 0x9d40bd8c6f0b32 0xadc1334143827a 0x60e09e80090352)))) (q (q (q (w 0xd615384930069 0xd41a781e11c4d 0xe1c0c8817b06a2 0xd65bc8183027a) (w 0xd20bdc52102f5 0x1e416b817b0b2a 0x31bc5bc8183039a 0x136a01ac13d02f6)) (q (w 0x4f40bd83b509be 0x237a01ac143006a 0x12f407a81fd03be 0x7340d48525099e) (w 0x5ec6378b79006a 0x17c6c84035827a 0x3ea03cc0df0172 0x42c22340f58a06))) (q (q (w 0x17e408d40018002 0x19ec2028bd48287 0x1cc409183e907da 0x5ee06f82a90492) (w 0x2de4018837302b1 0x23ec21887fc8063 0x20fc72081a1033e 0x39607289868307)) (q (w 0x6a0d1c12708f5 0x6c462a41ad8172 0x6ee06f822e8363 0x1a0a0e5c0df0cfd) (w 0x37c34241cd81be 0x79e06f86c083a3 0x19da108c0df0e31 0x37c33d421b81be)))))) (q (q (q (q (q (w 0x8be06f8a5a8443 0x2642120c0df1121 0x37c1f1424b81be 0x9c606f8db084cf) (w 0x14fa13ac0df1b21 0x37c6bc427981be 0x3b606f80ec851b 0x130215bc0df0cf9)) (q (w 0x37c28642d581be 0x59e06f816685b7 0x137202ec0df00b9 0x37c54f42e981be) (w 0xc6e06f837a8623 0x6220b6c0df02d9 0x2402640df81be 0x6260d082d4809b))) (q (q (w 0x2e5216ac3b914f5 0x31b218fc0950152 0x83c3f541018202 0xfda107c8a31136) (w 0x11ac00789e5131e 0x8a43fe43338952 0x20dc22788b08453 0x388a078c0f11202)) (q (w 0x30f21a1c4af0976 0x265c114831f034e 0x1ebc14f89e1164e 0x12ec25a80d504a2) (w 0xb54054801b1c46 0xd1601e83b9049e 0x12c44e08b4b0fc5 0xb5405483450693)))) (q (q (q (w 0x2abc4e08ab0868b 0x263c039434d8772 0xb541dc800f07ea 0x3c4053822880e7) (w 0x2a4107808f063e 0x269c1a6834505aa 0x1f1414f89e10552 0x6c128803b0506)) (q (w 0x2a32047c3b9049e 0xa7c4f0848b04de 0xd8c5938357011e 0x94401d807313ca) (w 0xb5404a801b01aa 0x12a422683b9049e 0x1ae41e940738772 0x30f404b854c811f))) (q (q (w 0x35dc71180f90fea 0xa9c08c81e3145a 0x12cc040847b051e 0x1d5402b80f30956) (w 0xec2ba8cd504a2 0x54400d83b90012 0x1cc037816900ea 0xcfc19d87f88013)) (q (w 0xaa43478b470ff6 0xb24711835901f6 0x5441dc8d7707fa 0x140c039806f02d2) (w 0x1fb201dc01b0012 0x2d1c57287fb0ac2 0x6c154868f032a 0x1cc0a880fb00eb))))) (q (q (q (q (w 0x3d2053c0090a06 0x40445440a98012 0x1a440b481510cca 0x6c0048073053e) (w 0x14c4754833a81e3 0x213c2aa81f103a2 0x3e62b088b9116a 0x367c2ac86431239)) (q (w 0xb9c187824b0d2e 0xa6c21a810704c2 0x20740f880c51812 0x241448788b7107a) (w 0x48408f80f910ca 0x4640ca801501e2 0x278437986911552 0xa7c07082c50d1e))) (q (q (w 0xf8405380a90552 0x6c0b4815100aa 0x5603980090076 0x7c407c829d05c9) (w 0x5f445a88b70142 0x2aa414f86f30176 0x41c0b640a781c2 0x241445b883d04e6)) (q (w 0x63407c848b10ca 0x2aa405381210246 0xa7c07089e10d22 0x5401e81830152) (w 0x1541f080090076 0x1cc0b481510036 0xee4039806f1556 0x5629a8ec88013)))) (q (q (q (w 0x37d2016c1530059 0xa1413f88770e6e 0x200c01f808d01a6 0x66c4808bc3034e) (w 0x26f4327835715aa 0x56c41285210336 0xbc4de403b8042 0x120201dc03b0042)) (q (w 0xa2c5b6405582ea 0x1024029406f885a 0x69c401806f124a 0xaac4d480a51202) (w 0x2b52029c19b15aa 0x14c00d406f8336 0x66c1ea80d880a7 0x24040d38803011a))) (q (q (w 0x2e5c49240739786 0x8c016806b122e 0x2f0c039801b0166 0x2aa448f81a71006) (w 0x2404454805301c2 0xec49588e300de 0xfa42b181d28047 0x249400d8409014a)) (q (w 0x26a4011826f0516 0xa0c15589e10f2a 0x238c029891f053e 0x1bc48081a71006) (w 0x6c06f88be8047 0x21d4486828b124a 0x132c0c3402d9152 0x11c4de810d0c62))))))) (q (q (q (q (q (q (w 0xb403980dd0156 0xd5401d819b12e6 0x20945e1808d0342 0x24040d38803034a) (w 0xb4c250402d80de 0xbf423d863f0292 0x694412802d0046 0xec0cd806f1202)) (q (w 0xd5c1b589bc8047 0x26f2016c11301ee 0x51c1ab8029143e 0x11fc23d802d026a) (w 0x8e011819b1786 0x20940118acf1695 0x218402a402382b6 0x29d425f83910712))) (q (q (w 0x21144808b4b0962 0x8c401819f034e 0x66c01d815b104a 0x16545de82388047) (w 0xe8c118402d8832 0x14e0d387fc8077 0x39a02ac409093d 0x23c4c1405d80ba)) (q (w 0x1be200836680d7 0x97a039c2210249 0x9d4047c1e70906 0x29e154868f0256) (w 0xb2a054c11f0841 0xb92055c129007e 0x1bcc14d8c09025e 0x14041b28e808167)))) (q (q (q (w 0x614593850309ae 0x5b2069c41f01f6 0x3144f083130456 0x37c05d829f086a) (w 0x13442ea40f1807a 0x2cb42cb825116ce 0x158440e80f1103e 0x9fc00d880f02ca)) (q (w 0x201c40c803d0476 0xda07cc16f102a 0x31dc68b82f70646 0x3c418b84348203) (w 0xd02078c03d01be 0x3c2092c28505f6 0x6c407812f82ca 0x206407c8101103e))) (q (q (w 0x5bc5d18815100e 0x104726849d01f3 0xa92080c4e3034a 0xcac407882506e2) (w 0x345c0928153861e 0x2e8c40a819b0202 0x6940208e4d01f2 0x1ec582410189c6)) (q (w 0x25cc06c80dd012a 0x203c0b2851701a6 0x404045827f0aee 0x10440a819b01f2) (w 0x69472684e31746 0x366518857680f7 0x205414281530681 0x253c23181d481f3))))) (q (q (q (q (w 0x103c00c84970316 0xf9c00a84e50812 0x7c4297871b0a36 0x38455482830f6e) (w 0x15ec16b881c802b 0x1e7c0e98a0d072e 0x35440980a50812 0x1e5439880151036)) (q (w 0x205440c82830552 0x207c1a0801b04de 0x3e468b8323006e 0x66c020803d1046) (w 0x39345d1807b01b2 0x5f200ac1a509c6 0x76404a81a90fce 0x25cc10e80ff01b6))) (q (q (w 0x36e22081d48033 0x3e616682c1026d 0x206c07fc4f71ad9 0x367460782b5103e) (w 0x3e468b821f0032 0xe5c2208ab90122 0x5941028a63066e 0x2e8c72680d9101e)) (q (w 0x138c0208815002a 0x2aa4154874d0036 0x1ec411819b01c2 0x10420f803d034a) (w 0x5419884e3034a 0x59414d84e8802b 0xc3c195880f104a 0x81c091855a8033)))) (q (q (q (w 0x59441188071032 0x54e078801a8203 0x207c00d812f039d 0x138c4038819006e) (w 0xf4726801902de 0x201c40c8152806f 0x59400a8e4d02de 0x6942718041102a)) (q (w 0x13b42138812825f 0x5cc41285fb0202 0xa2c00d8561103a 0x2e8c0b2812f103e) (w 0xb9c01e8e4d0032 0x1ec4118015006e 0x6942718041102a 0x143c34a4015839e))) (q (q (w 0x89411585e50436 0x6656081c50536 0x10bc112822b04f1 0xde14f86910612) (w 0x10617f86450a71 0x239203dcc3d05c5 0x1d3422080f314c6 0x22c42ad82a901f2)) (q (w 0x1ee09e807a81f3 0x2f9c19180f90681 0x47c47f80d905e2 0x15dc75040d988b2) (w 0xc345f940f98682 0x25cc5c38b150922 0x22c2ad80d30a2e 0x3e417382f717ce)))))) (q (q (q (q (q (w 0x47c0cd88b101b2 0x34e01e801508b2 0x9a4123830105d1 0x35642b38b570076) (w 0x148c60784f711aa 0x29f41718c3d03de 0x1a3c4f086f30d22 0x13fc154829f0556)) (q (w 0x47c47a88b1045a 0xbec00d88f908b2 0x7fc173821f0426 0xd3c0b885028077) (w 0x13fc0b3828f11f6 0x23e40f088f510ba 0x59c47d40d99202 0x23d442e803d1712))) (q (q (w 0x362080c90111f2 0xcac08084ff0536 0x66c01d83411162 0x34c00d8015007a) (w 0x1bcc03d834e8077 0xa7c178828f0536 0x1ee08f88ff09fe 0x46c2bd85f903f5)) (q (w 0x2b1428c40d99856 0x13dc09e88f7187a 0x3843e28aa901b2 0xa3c14d89010506) (w 0x30f411f40d983be 0x1ec06c8d050203 0x5422c811f0036 0xcac18781e1007a)))) (q (q (q (w 0x54458819b0682 0x1a203dc03b01a6 0x156c25e8069987a 0xb9c10f82131162) (w 0x47c069803b00f6 0x6c00a8459007a 0x1a400d403b836a 0x40c0b3890080d3)) (q (w 0x1a4018807b91f2 0x22c42ad88f510ba 0x2f9c145801b11f6 0x1a52018c27f050a) (w 0x3c4133828d044a 0x34e01e80df0536 0xbc417688ff093a 0x21740b780110062))) (q (q (w 0xabc08f88fb11ea 0x9fc0da88b117ce 0x6c01d828b050a 0x4601e801508b2) (w 0x34c14f81ef0165 0xbc417688ff093a 0x23d442e8459007a 0x22c4157801b11f6)) (q (w 0x217403d4031802a 0x1ee45888fb11ea 0x401a847502b1 0x156c24e806900f6) (w 0x22c400881fd0062 0x9fc0da8be7023e 0x5bc01d828b050a 0x6c00a8459007a))))) (q (q (q (q (w 0x29450c817c8023 0xd6c5578d871066 0x67401e811f0036 0x116400888810336) (w 0xc2c27a4011802a 0x66c0678a750962 0x445d187e30136 0x56110871c8023)) (q (w 0xc653a830b019d 0xee422820d107d 0x1fcc40184e10fd9 0xfbc01d819f1002) (w 0x13d456a8cad0872 0x66c01e80c7004e 0x200c22287ec80d3 0x10401d819f1002))) (q (q (w 0x9c27a80690692 0x6a013c19b018e 0x11ac50c847b00da 0x9c4d2833d15a2) (w 0x9e0cd80c709ea 0x266415381e119bd 0x49c09484730102 0x13d4294845d13a2)) (q (w 0x66c00880270083 0x2ec71b817c804f 0x2b3c08c801b1432 0x10c402784f51b0e) (w 0x66c0088027009f 0x440138e91007a 0x4a402681d8804f 0x1b613a817c80d3)))) (q (q (q (w 0xbe449480690299 0x1ee0cd8011008e 0x206191832710ed 0x139a017c02f03b5) (w 0x218c3a840b385fa 0x20467780fb0166 0xc3c1958323064e 0x130a059c07b0022)) (q (w 0xa6c2fd82631832 0x12ec43b40bb9922 0x33bc3a880fb0176 0xbf4173807b007a) (w 0x66c059834105ea 0xbc2ee40bb8022 0x372017c1db007e 0x61c5938141131e))) (q (q (w 0x22c017804d02d2 0x2cc1a080110176 0x32d4593402f8336 0x440178127021a) (w 0x22c55e8ec2805f 0xfe093810d001a 0x2346ad890901ad 0x2dc1ab8beb12e6)) (q (w 0x11ec23f813508d6 0x2dc4b980dc8117 0x44c0a0847b0302 0xd0417a803f0116) (w 0xbd401f80670117 0x66c00880270682 0x19201fc02f00f6 0x3c42b408d82ca)))))))) (q (q (q (q (q (q (q (w 0x6c0cc80a5070e 0x46404683cb0d76 0x32440b2800719de 0x2a0c0a18d0c811b) (w 0x1d3c3a386910f8a 0x32440b28cef14c6 0x2045f3808d178e 0x30bc3188e6304a6)) (q (w 0xc3c1958323064e 0x9c01e802f007e 0x49c0a4402f80f6 0x1340a4403f8222) (w 0x444144803f03ba 0x33fc3ae403f85ea 0x3ec06f81670c8e 0x383c648816f007a))) (q (q (w 0x2c0e0871519de 0x133a040c007001a 0x1f24677816501b6 0x204725816501e2) (w 0x1c00687150382 0xfc6488e550016 0x1ec0cd801102de 0xbc00d827f0516)) (q (w 0x38140d08be6801b 0xa6c0d48136805f 0xc64313839d051e 0x8203dc1570c8e) (w 0x1ec480827b03da 0xbf401e8a1f024e 0x440cd827f0682 0xd5a010c1a11162)))) (q (q (q (w 0x37412e83890b46 0x76c09f80851466 0x1ee019847b08ee 0x110407981d5017d) (w 0x9ec0f6845700f6 0x68445881570022 0x66c13f83411332 0x3cc76681368103)) (q (w 0xe7414d846911ca 0x26640408bc30632 0x68445881570042 0x9fc1a082fd007a) (w 0x9c0068697005e 0x2c7a010c0110336 0x4fc038857b1466 0x5e429084e50c56))) (q (q (w 0x4dc2fc898d052e 0x1d4c32382e70336 0x20614187c50f6e 0x202042c7e71a11) (w 0xf404281a31332 0x9fc1a082fd05ce 0xa7c37980110336 0x372c14d84c28103)) (q (w 0x3cc09980be810b 0x2042208085011b 0xf432382a90e9a 0xd0417e8843106e) (w 0xbc0cd882f04fe 0x3401380110d2e 0x28640ea40818042 0x21622080f3017e))))) (q (q (q (q (w 0x49c302845700f5 0x9ec0f6808508f6 0x9fc1a08081108a 0x4434b802f0336) (w 0x86010800d004e 0x7c477c811905c5 0x115c087825280f7 0x11c040cc43029e)) (q (w 0x157447c4085865e 0x34002832e8167 0xc6c00d40058042 0x384441388390536) (w 0x22c205bc03d0342 0x2dc049c8370126 0x28aa05bc03d0166 0xaa40c587311716))) (q (q (w 0x6847088833086a 0x2dc2ea83ff0126 0x9fc01e830f16ce 0x340138bc304b2) (w 0x2de01080050652 0xec17e83390c7d 0xca400680110342 0x24c05b8021000a)) (q (w 0xc3c0068027007a 0x21401740058042 0x66c008800d000a 0x21601080270662) (w 0x23ec41b8b410165 0x33ac29e40939786 0x146407983b11286 0x24cc234896511ca)))) (q (q (q (w 0x38c27b88f7187a 0x2f0c0498a2b0886 0x214194824d04b2 0x22c40ab801b0662) (w 0x9c006883711f6 0x1472042c0050042 0x3ec07984f71276 0x7c44b28371017e)) (q (w 0x20ec00d8933054a 0x68441f803d01c6 0x2dc12b80b2816f 0xca412682591786) (w 0x20fc708830f004e 0xbe404040b38342 0xbe017832f008e 0x440cd80850166))) (q (q (w 0x140108027001a 0x11dc28f8b2a808f 0x17546638191056a 0x9645b385d3184e) (w 0x11c14580050042 0x66c0108005005e 0x16013800d0022 0x17542bd814503c9)) (q (w 0x8609b8191198e 0x218c47f81a11085 0xb0c5e1863f0042 0xd04187832505a2) (w 0x9c006819b0516 0x86008800505ea 0xa940798371017d 0x684708803b026e)))))) (q (q (q (q (q (w 0x3cc472402f9786 0xa9421a83cb026e 0xbc41b88b102ae 0x9c5e1830f007a) (w 0x11e0d0883e805f 0xb44161863f005d 0x66c1a0802f864a 0x4400282f5001a)) (q (w 0x11c47d40818042 0x1417a802e808f 0xbe00680210022 0x20ea042c4410119) (w 0x4098808d81fe 0x1d34554855d010a 0x210c15480e102ce 0x11c01e863f0076))) (q (q (w 0x209c708801b0042 0x1417a81a11072 0x340138bc30022 0x404684ce8167) (w 0x1d34554855d010a 0x210c15480e102ce 0x3844023803d0076 0x2f0c0d08839104e)) (q (w 0x286462b83568003 0x3c402484c302a2 0x29a4084814f0536 0x17e416382d30002) (w 0x84023803d0166 0x209c708801b004e 0xbd400681a11072 0x60cd8011000a)))) (q (q (q (w 0x102441d8f071065 0x1e540e9843d07fe 0x18fc2bd88430506 0x7b408582a30206) (w 0xbd40d0802f0002 0x11c1378011000a 0x204013800d0042 0x14b425e89428003)) (q (w 0xa0c048879503d6 0x40c31f857b0156 0xc940f6810b0546 0xbe00882f50336) (w 0x5543d1821703b9 0x2546ac8009076e 0x11a44f0826b11ca 0x10d4049829f05b6))) (q (q (w 0x55c0178bc30632 0x447a88371162 0x11c1378005007a 0x6c013800d0042) (w 0xa3403640018102 0x8940f481ef0d2a 0x2784134826b0456 0x1fd404b8005853e)) (q (w 0xf442e88f51162 0xd0400d826f055e 0x388c0cd82f50646 0x3600880270002) (w 0x1fdc3f280050fd9 0x86157803d034e 0x25bc093804d03b9 0x44417a80bd0292))))) (q (q (q (q (w 0x34010801b18e6 0xc8c1a0826f0036 0xbd401380011c46 0x1a006c19b0022) (w 0x8609487370086 0x44093804d0725 0xbe01380011c46 0x5f201dc2f90291)) (q (w 0x1fd401b80970246 0x4a402240379162 0x1161c6847e8087 0x2c9c021802f028e) (w 0x471180110336 0xec0284047804e 0x4008819b008a 0xbc0cd8147005e))) (q (q (w 0x37bc0c3403b8022 0x84193804704aa 0x4711819b001a 0x116008803b004e) (w 0x1edc5bc8d9511ed 0x23ec20f85fb0506 0x1b609486a08093 0x3654040c1a70ff1)) (q (w 0x14c14187b716f2 0x107c2fd82e70092 0x2fac011804700da 0x129c09480030086) (w 0xc9c022834105fa 0x388c006803b0042 0x9c00080110336 0x1246eb84ec8093)))) (q (q (q (w 0x129c036841f0bf6 0x1141a082e705fa 0x10c1938beb0046 0xec00181290042) (w 0x388c008819b008e 0xe00680270002 0x2de4327808706ad 0x86094834105f2)) (q (w 0xc9c1988ce3000d 0x44c006819b0042 0x471180110006 0x863238629004e) (w 0x84017898f1bad 0xc08984ed03ea 0x9c0008e230022 0x35040d38be68043))) (q (q (w 0xe4a011c2870502 0x82003c0070016 0x9c000800d0046 0xd5c01280888017) (w 0x16845494021984e 0x19c677807708fe 0x794187834105f2 0x1f141a780210af6)) (q (w 0x8c15381130506 0x44001810d0336 0x3401380011c46 0x2c2fd86470c52) (w 0xb9c16783408017 0x66c001810d0016 0x4711800d0046 0x1a005c011004e))))))) (q (q (q (q (q (q (w 0xcac13d834105f2 0x860118e230336 0x9648081a71005 0x34941a08327000d) (w 0x9400584a705fa 0x340cd80230042 0x388c0088003021a 0x300a005c0270002)) (q (w 0x8663882fd00d2 0x53423f80291749 0x8c02680708047 0xbf46388021000e) (w 0xc086800d0336 0x9c0008e230022 0x44094802e800f 0x1d340d38346801b))) (q (q (w 0xdc00d40218552 0x22c4472816511ea 0xd041878b270042 0xe3402881ff0432) (w 0xf423d847f0882 0x440cd800d029a 0x8601380011c46 0x534010802908fd)) (q (w 0x8600680110336 0xa443038313057d 0x22c400280e105d6 0x1fd404b885d11ea) (w 0x20c0d38988800b 0x3843798aa900f6 0x129c7118357053e 0x16fc040402380a6)))) (q (q (q (w 0x27bc3dd8aa90f2a 0x31cc71f83eb0e5a 0xddc1b183690702 0x11ec23f83590046) (w 0x1c2538113007a 0x2c02982e7001a 0xc08680210036 0x9c0008e230022)) (q (w 0x6c49780048043 0xf400384a7020a 0x4005802111f6 0x22c2001c003004e) (w 0x5bc01e803501be 0x23d442e800d1c46 0xc00d800b11f6 0x22c2002c0270002))) (q (q (w 0x24bc04b88f901ca 0x1fd2003c7f50036 0x1c00288f7063a 0x2c47d8001007a) (w 0x2822002c01b004e 0x107c327898f06c6 0x1fb406f834317d6 0x6c0d387f70fca)) (q (w 0xc012800500a6 0x388c0b7800b001a 0x4401e80270002 0xe4b983f88003) (w 0x1627a8c550061 0x1ac47580f3093d 0x22dc000801b014a 0x378c46d89190812))))) (q (q (q (q (w 0x22da003c2fd01aa 0x1d3415b846114c6 0xaa41ba837f0792 0x448287630ef2) (w 0x140c07d88eb025a 0x18a439e891f000e 0x1e17e863f0bf2 0x2e1628c1903a9)) (q (w 0x1a4c3ae804d1079 0x360198119024e 0xa6c261844108f6 0x1c154868f116e) (w 0x417e863f0bf2 0x1343ae40079142 0x4623d8033024e 0x6c14584bb1301))) (q (q (w 0x17e4195834103ee 0x110452a84c3123e 0xa7c4ba81af0022 0x22dc14d82a51492) (w 0x367c11a40219142 0x9d40e686950da6 0x10d4083805b062a 0x55c0918121018a)) (q (w 0x8e14d8e3d1602 0x6c6cf807b1b59 0x8ec196817f1232 0x17a468c891f0bfe) (w 0xbe417a8a550986 0x44010844105ce 0x22dc14d8023107a 0x2284000890510ca)))) (q (q (q (w 0xa7c34886f312ea 0xa945248007123a 0x130a008c0e11552 0x412f40218882) (w 0x119c38488ea8047 0x1d3400888b701f6 0x2a012c5030552 0x121c053402782ca)) (q (w 0xa6141875308b6 0x23ac079800d0755 0x122406a88db0052 0x2194154868f0046) (w 0x24744508001120a 0x22dc0128011000e 0x406688b6800f 0x23ac4508007103a))) (q (q (w 0xb9c1ac80ee801b 0x46400782e308ee 0xa6c08f82e4801f 0xa7c37988b701f6) (w 0x140c48781f1001a 0x1c40e88a101aa 0xd4c10a400d8036 0x228400080a88023)) (q (w 0x3446d8007103a 0x57c16240078036 0x17c0308062801b 0x12442a48a728047) (w 0xa625d8836804b 0x1b42003c00711f1 0x2392017c1f9039a 0x5840be40319296)))))) (q (q (q (q (q (w 0x7e43678221013e 0xa6c68482e505de 0xcd2019c29f0de6 0x70c13640358822) (w 0xaec0fd4037838a 0xf60e887668077 0x62444c404389fa 0x22744258893105a)) (q (w 0x2cbc05340459136 0x121c45988bd1126 0x11e45882a9134e 0x12615082710dcd) (w 0x31ca026c2b301d2 0x2540bb4051836a 0x16e0da8a1880a7 0xaa44ba87310ed5))) (q (q (w 0x13aa030c40b053e 0x121c59782110906 0x1a6091819680cf 0x1a3c0cb805108a5) (w 0x239c34a40518552 0x2a8a035c165051a 0x12bc014406d875a 0x25cc4fa83568053)) (q (w 0x1f5c03bc52100e3 0x20608c87f900f7 0x23fa041c0fd0589 0xfe202ac92300aa) (w 0x22b2036c45d00da 0x28c0344085928a 0x21e042836680d3 0xd5a008c3510021)))) (q (q (q (w 0x94461686b1138e 0x1f6765807c8113 0x96a046cc3304b5 0xb844e54091872e) (w 0x1423584d28127 0x4642a7847b15aa 0x2a040db8004813f 0x24c154868f013e)) (q (w 0x24e10088a8800b 0x46423f8369155d 0x80c0e1802e8147 0x28c028801a805f) (w 0x2641ad8aae80a3 0x12c422940a39602 0x2640d58092814f 0x1f143a686910127))) (q (q (w 0xa0c154829f087e 0x224c065882d1132 0x16028841f000a 0xaa434789d70035) (w 0x2ae210801a80a3 0x18fc17e80271115 0x11ec22085e70bf2 0x2ce08c80e10f4e)) (q (w 0x2cc02840b78536 0xd72028c41f0536 0x11ec5bc814b01ee 0x203c5fe82fd1a0a) (w 0x22b40558119023e 0xca028c41f00a2 0x22ec0ae8859002e 0x116c4eb82e51ca2))))) (q (q (q (q (w 0xaa43478249058a 0x2ce14d80e10d16 0x120c2fe84ef0531 0x1c7c3be821106c2) (w 0x29405c806f0482 0x23944698b2f0036 0x9c478885911ce 0x1428880b30246)) (q (w 0x107c14187b70ea6 0x86c047402780a2 0x1a40958047001a 0x22bc4568b2f090e) (w 0x22cc42788bd1162 0x1d4c3478051004e 0x3600282830552 0x3455081ad112d))) (q (q (w 0xa6c5e38a54801b 0x2945808028804f 0x46401389010036 0x57401940279162) (w 0x1a401382c513c6 0xaa4070868f0f4e 0x144447f88b110ba 0x9f2013c00d000a)) (q (w 0x261c0f482450876 0x5ec1d483c514a2 0xa340b087270dc6 0xdc05c806f0482) (w 0x2784014c01b014a 0xa0c14f80610ea6 0x48424a85110536 0x14b405740338246)))) (q (q (q (w 0x21402f8c2904da 0x17ec39481d107fe 0x11e42788b300ce 0x11c45f858708fd) (w 0x1fb400d8e370172 0x1843a987b713c2 0x48c0908283053e 0x9c01988bd0232)) (q (w 0x11345494027801a 0x2aa019c47b08fe 0x8ac01e4027804e 0xc6c13385e509f6) (w 0x215446b88e3090a 0xf607087a70536 0x158411282710f65 0xaa434780c5032a))) (q (q (w 0x3843458d9f0f4e 0x12ec63f40478536 0x48c00d803d008e 0x238400685110242) (w 0x9c42a88ad11ae 0x7e425d803c808f 0xbbc00b82210d9e 0xb9402c815d18fe)) (q (w 0x11c12482c504c6 0x215414d80e10d16 0x144401388e1115a 0x3407e8027801a) (w 0x852023c0ab007b 0x31fc0798ae7096a 0xf402382c502a2 0x11ea013c00d004e))))))))) (q (q (q (q (q (q (q (q (w 0xf617e863f1846 0x11e45888170536 0x1254288829b0051 0xa7c4f082830ea6) (w 0x184154868f00d2 0x6c0428a9c8053 0x203c17e8de308fe 0x48408f80470052)) (q (w 0x1cc400680050232 0x9c07087a70552 0x57401782e48053 0x2aa017c29b1a12) (w 0xf440940298052 0x22b414d8119023e 0x4940648d1c807b 0x6cc183830f0682))) (q (q (w 0xbc63982650aee 0x16463f82e7002e 0x9241628d0905ca 0xa4456829b007a) (w 0xa7c34587a70d22 0x5e013851101c2 0x92400b80fd0019 0x128a014c01b014a)) (q (w 0x3441168193022e 0x2b9c1ed800702a2 0x4408a84f7027a 0x6c07980fb004a) (w 0x5c01480fd115a 0x160068005004e 0x2d0c58084b91059 0xaa434780330036)))) (q (q (q (w 0x14449800d0232 0x35400288970156 0x360de8a98800b 0x1c0a008c45b1131) (w 0x40024017837a 0x2afc49b88a8800b 0x965ac88a11146 0x7c4481831b122d)) (q (w 0xa6c2b08da10386 0x384345822d004a 0xfda012c29f13c2 0x2544b9816b071a) (w 0x2c042598a73096e 0xe5c3f584bb105a 0x2d64451856b127a 0x2784154868f045a))) (q (q (w 0x941528a87053e 0x20ea013c009000a 0x36840ab81f10976 0x8b4013829b0ac2) (w 0xa7c4f080e10d16 0xcca013c005004a 0x29cc08c80950996 0x12ec4168e3d1602)) (q (w 0x2d6444d856b072e 0x2a1c154868f045a 0x1c0028025054a 0x24f40d987f88053) (w 0x55c1cc81f11076 0xa414d85611b42 0x1a2c003822d004e 0x1414f89e101c2))))) (q (q (q (q (w 0x2d0c58084f0804f 0xe6421d8d1e8053 0xa6c2b08da1187a 0x1d4c11680270052) (w 0x1a2c154868f0506 0x9414f89e101c2 0x1c1a013c005000e 0x3a414a8321039a)) (q (w 0x12c12180a1013a 0x39c0b7845b1336 0x11444c8aa1081a 0x1a44116889f1096) (w 0xa60028001053e 0x15844cd8a3b1b41 0x401380290536 0x278434880250c8e))) (q (q (w 0x14070829f0d16 0x245a012c007045a 0x9e2013c90302ce 0x3d2014c27704e6) (w 0x6c012802f800a 0x13cc026804a8067 0x2264425840d08b6 0x6c01280071542)) (q (w 0x239c0b340458066 0x59403f8e5d10b2 0x142c2848518808f 0x38455480270052) (w 0x9e11683e5038e 0x274013800b11d9 0x13cc0ca812305ba 0xaa43478047058a)))) (q (q (q (w 0x36840508028804f 0x2d940f8846511ce 0x25440b2816100fe 0x2784070868b045a) (w 0x82c13c4047853e 0x5bc00f83dd0a16 0x1ec422082450642 0xd2c26783e50e0e)) (q (w 0xb7416c809d04e2 0x48c0e3828f0522 0x13cc02581950242 0x9c3238047058a) (w 0xaa43db868f0e9a 0x1428180450506 0x6c0128007045a 0x112200fc0010066))) (q (q (w 0x962f485e508c6 0x2a82013c00b11d1 0x2f8446a403380ae 0xea40464045812a) (w 0xdc03782410e4e 0x4640c78123007a 0x3843d382a90e62 0x11e0b0829f13c2)) (q (w 0x1362108d1f05c9 0xaec470802100a9 0x8941048ac105d6 0x7c423283e71812) (w 0x1d9c39f802509f6 0x63c01b8241008e 0x1e9c2af816102ba 0x48c24a829f13c2)))))) (q (q (q (q (q (w 0x7c12887af009a 0x6c070868b0536 0x3244704021800a 0x1a5413f8d9f1a3a) (w 0x1a5c17382b90682 0x89413a8c090372 0x204c3f8809d061e 0x31442a88d71a3e)) (q (w 0x2e45a38195086a 0x1ebc026811f0042 0xaa4347801b003e 0x1412880e10d16) (w 0xcac22140218536 0x6e41f3826f0682 0x63c445822305ce 0xb946d08c090fe6))) (q (q (w 0x1fc50c8a3b063a 0x1a2c00d816512a2 0x94414f89e101c2 0x190a023c29b000a) (w 0x18a417981ff0ab2 0xb9c08f8119000a 0x23846cf869480a3 0xe9c565405591ae)) (q (w 0x18649188f10d46 0x1440308d9f0031 0x302437a87230572 0x894132821b0396) (w 0x484091809d038a 0xb140ca8435018a 0xa6c01080470172 0xa0c00d801f0abe)))) (q (q (q (w 0x1a2c154874d0d1e 0x25e200cc0e10f4e 0x2374010c3050052 0x2f8402688d911ae) (w 0x92421080950142 0x1a2c0a8816101fa 0xa614f89e101c2 0x31e472840618106)) (q (w 0x1ac27e82eb0a32 0x89413b876705be 0x11941f38241060a 0x1a2c0c781231116) (w 0x28ec4a880e11552 0x1a60b28859000a 0x92417280a10041 0x1fc51d88e700d2))) (q (q (w 0x1a2c0b2816112a2 0x1414f89e101c2 0x1a600588d28043 0x1a2021c1c90085) (w 0x7c453c40698172 0x1a4040806b88fe 0x48c04a809d0086 0xb140ca81190242)) (q (w 0x640308021168e 0x1a3c00d801f0abe 0x140708aa90552 0x9bc63d80f88033) (w 0x55c0c7883707ce 0x23ec18e87f50182 0x46460482e711ee 0xa6c080811f08b2))))) (q (q (q (q (w 0x384345801b187a 0x367c47f4061800a 0x9d437b80510d2a 0x27413882b9044a) (w 0x1840ca8435018a 0xa6c60481010242 0x38434582a90d1e 0x6461e885d11ea)) (q (w 0x82028c0050036 0x862af80050052 0x235408c809500f5 0x8405c82c5032a) (w 0x23ec18e87f500a2 0xaa4347801911ee 0x66002801b003e 0x2a843d7843b112d))) (q (q (w 0x2efc2508ac68053 0x1461a98a6908f6 0x74201ac4890069 0xd41088b0b01d6) (w 0x1c422f8051114e 0x1f5c3d788990852 0x46404a80a1013a 0xb140ca88970fd6)) (q (w 0x1a3c01480b9168e 0x94414182a90ea6 0x2274002801b0abe 0x2262014c8a31096) (w 0xcc030c0570016 0x6400f889b0052 0x12ec48b40198002 0x7c44818a250636)))) (q (q (q (w 0x5946d081c31476 0x1a2c11685610536 0x1414f89e101c2 0x3f423288e8803f) (w 0x3ec4e44029831e 0x8b428181650052 0x7c00282a90d1e 0x2ec44c940698036)) (q (w 0x1a84137852106b2 0x1fc408c83e508fe 0x2d1c16282dd0ff2 0x8b403484f30172) (w 0x38455482a90d1e 0x1a600d801f000a 0x1a3c4f180fb1175 0x7c0b280290552))) (q (q (w 0x149a037c005045a 0x1bc2138b670af6 0x1411681650052 0x23a2037c28b003e) (w 0x9f4105800b1dee 0xf9407d86e3048a 0xb7408c809d04ea 0x12c1628195038e)) (q (w 0x1a405a806f09e6 0x3843478aa9003e 0x1428185ab0552 0x2b92034c01b045a) (w 0x29445e98b43084a 0xc44039406f8036 0x1c9c1d2842109d6 0x5940b0815d0482))))))) (q (q (q (q (q (q (w 0xa0c3a9884b113a 0x8b444f80e7078e 0xe444b4073800a 0x7cc03980b900ea) (w 0x15ec55489e100de 0x39c070829f00c6 0x227c00d822d16b2 0xca01cc00500d2)) (q (w 0x652031c03900d2 0x1a3c07482b30092 0xaa4279804b058a 0x1a4425803900c6) (w 0xe600c80070036 0x130c224846104bd 0x89410481d70576 0x7c423283e71812))) (q (q (w 0x1cfc012850909f6 0xdc12081cd0ece 0x59414d8123031e 0x1e9c345815d02c2) (w 0x9614f89e101c2 0x13417287af1475 0x38434580250036 0x94400d855f02ca)) (q (w 0x1ebc01e40258536 0x2e407080b70f4e 0xe400d8251004a 0xe0c28e4037800a) (w 0x11fc01383590a36 0x302415c80550f5e 0x8940ca827504ca 0x1a2c55481c50456)))) (q (q (q (w 0x38406284350d1e 0x2e414d82510552 0x48c09081190036 0x1401c8025006e) (w 0x1401c8025058a 0x75c1758540804b 0x1a2c55482df15de 0xc14112877501c2)) (q (w 0xa413a81cd0086 0x28ec42c88e911ce 0x4840b2816101fa 0x1ac01340298246) (w 0x4641d580e11552 0x1a3c0ca809d0086 0x48c00d80050552 0xa4013c55f0242))) (q (q (w 0x6c2af85ab000a 0x31cc14585d28053 0x93c5f083a10ada 0x146201bc09501f6) (w 0x22ec51d87f3084a 0x25c021803712a2 0x3841248aa90142 0x544210855f000a)) (q (w 0x6c0b2816102ba 0x6401c80250052 0x6401c8029058a 0x2442b74025804a) (w 0x1abc120857b003a 0x224453401d80ce 0x1ebc44b8421003a 0x1d4c425889d1542))))) (q (q (q (q (w 0x94403e88a90506 0x7600d82a90e62 0x109c44c896107f1 0x225c3f580950f5e) (w 0x7405c8b47032a 0x944154868f0e9a 0x94019801d8036 0xa601c80050032)) (q (w 0x64012801d00c1 0x760148039000a 0x226c003801f0035 0x1a542bd803a803f) (w 0x89460482090ae2 0x1a2c1f382230606 0x356413a82670f8a 0x30f4480828301c2))) (q (q (w 0x6c03e87af0202 0x217447a81610062 0xa6c002825111ee 0x6400e801f1136) (w 0xa2c34b80f8804b 0x20dc3fa82e7035e 0xc3c18c8b471812 0xe7409d868f0d16)) (q (w 0x30f448082a901c2 0x7c012801b00fa 0x226c00c82510536 0xc200fc005003a) (w 0x9600e801f005e 0x6c21080450491 0x54401880fd004a 0xd02012c01f003a)))) (q (q (q (w 0x367408d8c9f0c72 0x1fd413786970182 0x2d9446a828f061e 0x2e4279804b168e) (w 0x6c34789e10232 0xaa414f813b058a 0x226c00c8503000e 0x7c002801d11ee)) (q (w 0x25403b4007804a 0xb45a381950fea 0xb1446a868f0232 0x1c00d80b90552) (w 0x6400e801f004a 0x541af40078002 0x17200ac1230242 0xa4c0dd4019857a))) (q (q (w 0x92417280a1053a 0x203a00ec0e10d16 0x6400e811f18e2 0x15442968533117a) (w 0x213c45985550a8a 0x7c40708aa9116e 0x6600288b51126 0x2c42dd80150a35)) (q (w 0x22a00ec57d0ef2 0x9bc00e89a30d2e 0x63c50c816307ce 0x1e5445b88b1109e) (w 0x7c40708aa90506 0x47c40781b90232 0x22bc45a831d0fda 0x14281889301f6)))))) (q (q (q (q (q (w 0x1c200ec0070032 0x65404a8003079e 0x148404383e1003a 0xaa434788b10232) (w 0x1445a831d0fda 0x22e400d80191126 0xac40764003800e 0xb8c050809d003b)) (q (w 0x7e162824905ca 0x6c0f880190006 0x3843458893116a 0x400388b9000a) (w 0x146c1ac85368007 0x17541ab852d07a2 0x660fa8c3b0bae 0x9628180fb083d))) (q (q (w 0x9bc1458e530915 0xa6002829f13c2 0x9407d85210031 0x38455485030232) (w 0x1445a889303e2 0x7c00380030052 0x1a2c44988b503e2 0x66002800701c2)) (q (w 0x6a00ec01d05c5 0x8c03a40198032 0x213c1f08d9d002a 0xdf42968b51116e) (w 0x22d444981f10a8a 0x140708aa90aaa 0x1b8c289827c802b 0xf9c11380790416)))) (q (q (q (w 0x544568e3708ca 0x22c445a884f0aaa 0x16ac0708aa9116e 0x224c00280190006) (w 0x1fb200ac01b000e 0x38dc04b852d1b3a 0x92400d80050aaa 0x3845548019002a)) (q (w 0xe0008003000e 0x7c4050801d05c9 0x8da00ac01b00b2 0x22bc02f823d045e) (w 0x63c07e846507ce 0x213c091801b004e 0x1c4498005116a 0x5200cc0030abe))) (q (q (w 0x38416282490d16 0x1c4498005116a 0x8da00ac0010032 0xf9c02f823d039a) (w 0x484091818f08ca 0x22f401a81e68033 0x22bc22f80510852 0x1f5c13a87af00e2)) (q (w 0x65404a809d1c6e 0x22cc18e87ed0032 0x157c45888b5109e 0x22e400a82510006) (w 0x46400282a90d1e 0x7600d80071126 0x3242007c00f00a1 0x16a41958697007e))))) (q (q (q (q (w 0x7e2bb81b31856 0xbc445e800f00e1 0x1f5c173801f101e 0x6c0f8823305c6) (w 0x224c45a8be11502 0x1a3c00a82510006 0x384554868b0552 0xb14124809502a2)) (q (w 0x3e0028007003a 0x9240078e370035 0x3e0008007003a 0x10a4565809d1635) (w 0x1ebc00c88af032a 0x22d442783e10036 0x944001855f1162 0xaa43a6868f002a))) (q (q (w 0x224c0908123000a 0x6405c4015800e 0x5445680198036 0x224c00288b5109e) (w 0xe001855f000e 0x109c296893907f5 0x38dc04b87ed1b3a 0x92404a801b03e2)) (q (w 0x22d40708aa90006 0x3c0038893000a 0xdbc20340038002 0x329c015847d195a) (w 0x2d140d8804f1532 0xc08c86ed0a9e 0x2a02007c893000f 0x54404a8be10136)))) (q (q (q (w 0xc00782c50492 0x6200ac2a90d1e 0x1445a884f0abe 0x5445680ab1126) (w 0xc04d8a18802b 0x200438d87f88033 0x9841ff83ef0ffa 0x13d46c38b47032a)) (q (w 0xa6c2a78047055a 0x1ebc00d80150006 0x14154868f04a2 0x10fc2368ae4803b) (w 0x74162401f8196 0x9443d7801f008e 0x7600a8003000a 0x36001800d0dd9))) (q (q (w 0x84162401f80ae 0x8600d801d002a 0x7e00e801f00ae 0x1bb42a78d870081) (w 0x14c03640238006 0xc08c80231132 0x7600f801d002a 0x7c00e80210021)) (q (w 0x2ad43df4011802a 0x17bc21c83910712 0x10c406384f515aa 0x46400186ed0a9e) (w 0x32c051882c803b 0x7e00a8003003a 0x2e44d78e91009d 0x1bb42a7801b008e)))))))) (q (q (q (w 0x1a3c00f80150006 0x10fa010c0110552 0x32c44c882d0126 0x1d34348801f0042) (w 0xaa414f87c50d1e 0x4400a80030506 0x7c07e841e803f 0x29c00d401f8022)) (q (w 0x16c23c40218006 0x840018023858a 0x4600a8011003e 0x3354557835b0159) (w 0x26211800916c6 0x203c45680a90035 0xc00480171126 0x30c5c6401f8022))) (q (q (w 0x5c3768703112e 0x44004801f0042 0x6400540098006 0x108c5a580091116) (w 0x6416280030022 0x27c011400b8012 0x141288a950006 0x54008800b0012)) (q (w 0x22a418c80648033 0x32c44c8aa1105a 0x2a5400180150032 0x2c004800504a2) (w 0x58022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,33),(1,224),(2,15771525152),(3,13891985431),(4,15772377120),(5,15772278816),(6,120410415226903),(7,13892010007),(9,702640709861376022),(11,132506252435609),(13,46),(14,1080984320917037079),(39,8301755494881853317175),(58,1053921485359677466),(76,113259361779727),(77,15101190301),(83,8302021234740544405526),(142,1843357),(156,355816809309667357),(187,50031738748942),(202,157232310468622),(335,432),(340,428),(354,2147696662),(527,14631420018),(553,927827288299667478),(566,15101190289),(588,1288072926284922897),(679,123705863102487),(839,3514655),(886,123705259122711),(934,3514715),(1005,10552519480646496944142),(1009,85772108693537),(1182,1360149213027319825),(1234,132506252337312),(1264,3547439),(1292,14631010331),(1356,123709756661920),(1375,128646484713515),(1394,9664118799),(1408,1288061931168702478),(1478,10552551008594010005558),(1593,113259361722383),(1599,113260167282715),(1634,1558304301049831450),(1657,10469425179),(1731,123708950970513),(1751,132506251952273),(1825,85771570864144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2209581 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x140058009083d 0x26c00140058002 0x2e54c80028013 0x228c55f893d0fd5) (w 0x2c0df8013001a 0xc14f89e10012 0x2e000801b000a 0x6c001801d014d)) (q (w 0x4e441640118016 0x44449811d112e 0x4005801b0006 0xc23680128017) (w 0x2b9458040118012 0x44007800d105a 0x6c4d281bf0962 0xc00582a90d1e))) (q (q (w 0x12c44d281bf0fc6 0x36001800b002e 0x652008c4b10005 0x114c63986ed19e6) (w 0x2c00b8daf0036 0xc00682a90d1e 0x126472140138022 0xaa434782c518fe)) (q (w 0x224c5c68896802b 0x4c0df80150a9e 0xc00682a90d1e 0x36bc3f1400d8022) (w 0x5c008800d0336 0xa005c0030016 0x1c162400d9b0e 0x1a3c00787db15ca)))) (q (q (q (w 0x1e50c82a9058a 0x36004800b001a 0x3400181bf000d 0x1e000800b0012) (w 0x1bb2004c11d0005 0x286400182c5009e 0x3312006c00b0012 0x226444b82a90e9a)) (q (w 0x1c002800d1142 0x3600580091432 0x1c0028075083d 0x3400580091432) (w 0xc2a782c4800b 0x226404c8176801b 0x4002400f9126 0x1c006800e8003))) (q (w 0x2864000819b037e 0x1800b0012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h55 h59 h61 h95 h96 h97 h107 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2209581 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3916,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),Z2013,Z2971⟩,⟨⟨(R Z272 u2 2),(R Z4024 u87 87),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1223 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3323⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1453,Z2525,Z3595⟩,⟨(R u110 Z715 110),(R u34 Z1811 34),Z2757,Z3803⟩⟩,⟨⟨⟨Z113,Z3937,Z113,Z113⟩,(R u82 Z1012 82),Z2044,(R Z3012 u114 114)⟩,⟨⟨(R u15 Z317 15),(R Z4045 u91 91),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1259,(R u110 Z2307 110),Z3390⟩,⟨⟨(R u15 Z524 15),Z4162,(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1526 u32 32),(R (R Z2641 u119 119) u123 123),Z3661⟩,⟨(R u15 Z781 15),Z1867,Z2795,Z3832⟩⟩,⟨⟨⟨Z174,Z3958,Z174,Z174⟩,(R u18 Z1082 18),Z2064,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z380,Z4079,Z380,Z380⟩,(R u82 Z1316 82),(R u110 Z2369 110),Z3465⟩,⟨Z605,(R (R u96 Z1658 96) u128 128),Z2673,Z3725⟩,⟨Z830,(R Z1903 u97 97),(R Z2881 u55 55),Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4003,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,(R u34 Z2119 34),(R u110 Z3223 110)⟩,⟨⟨(R u1 Z408 1),Z4112,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3543⟩,⟨(R u15 Z632 15),(R Z1770 u43 43),Z2706,Z3765⟩,⟨(R u82 Z907 82),Z1958,Z2932,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3921,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),Z2019,Z2989⟩,⟨⟨Z282,(R Z4029 u87 87),Z282,Z282⟩,Z1227,Z2240,Z3331⟩,⟨⟨Z471,Z4147,Z471,Z471⟩,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3604⟩,⟨(R u15 Z725 15),(R u98 Z1826 98),Z2767,Z3809⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,Z2051,Z3071⟩,⟨⟨Z330,(R Z4049 u91 91),Z330,Z330⟩,(R (R Z1283 u91 91) u93 93),(R (R Z2328 u111 111) u125 125),Z3399⟩,⟨⟨(R u107 Z547 107),Z4166,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u96 Z1541 96),(R (R Z2645 u119 119) u123 123),Z3680⟩,⟨Z788,Z1877,(R Z2805 u114 114),Z3839⟩⟩,⟨⟨⟨Z185,(R Z3982 u87 87),Z185,Z185⟩,(R u18 Z1094 18),(R Z2086 u43 43),Z3188⟩,⟨⟨Z387,Z4093,Z387,Z387⟩,(R u82 Z1325 82),(R u110 Z2375 110),Z3493⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1669 1) 34),Z2681,Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),Z2897,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4009,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z420 1),Z4127,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1397,(R Z2457 u46 46),Z3566⟩,⟨Z653,(R u107 Z1780 107),(R (R Z2724 u55 55) u61 61),Z3784⟩,⟨Z922,(R Z1982 u55 55),(R (R Z2938 u59 59) u61 61),(R Z3900 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R u82 Z997 82),Z2028,Z2994⟩,⟨⟨(R Z296 u66 66),(R Z4033 u87 87),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,(R Z2244 u43 43),Z3339⟩,⟨⟨Z497,Z4154,Z497,Z497⟩,Z1506,Z2594,Z3633⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1838 98),Z2779,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z2055,(R Z3092 u59 59)⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z4056 u93 93),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u18 Z1290 18),(R u110 Z2359 110),Z3434⟩,⟨Z585,(R u96 (R u95 Z1633 95) 96),Z2653,Z3686⟩,⟨Z816,Z1886,Z2872,Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3986 u93 93),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),(R u107 Z2094 107),(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z398,Z4101,Z398,Z398⟩,(R u82 Z1332 82),(R u110 Z2379 110),Z3505⟩,⟨Z618,(R u98 Z1735 98),Z2691,Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4013,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1185,(R u110 (R u98 Z2160 98) 110),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z426 1),Z4131,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1404,(R Z2461 u46 46),Z3578⟩,⟨Z679,Z1791,(R (R Z2748 u119 119) u125 125),Z3791⟩,⟨Z935,Z1988,(R (R Z2959 u123 123) u125 125),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3932,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),Z2040,Z3001⟩,⟨⟨(R u15 Z309 15),(R Z4040 u91 91),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1247,(R (R Z2297 u46 46) u61 61),Z3363⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1510,(R (R Z2616 u55 55) u59 59),Z3641⟩,⟨(R (R u15 Z750 15) u31 31),Z1854,Z2787,Z3828⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,(R (R Z1070 u87 87) u93 93),Z2060,Z3112⟩,⟨⟨Z372,(R Z4061 u93 93),Z372,Z372⟩,(R u18 Z1299 18),(R u110 Z2364 110),Z3460⟩,⟨Z593,(R u96 (R u95 Z1638 95) 96),Z2664,Z3697⟩,⟨(R u96 Z820 96),Z1893,Z2877,Z3859⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3997,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1120 82),(R u107 Z2103 107),(R (R Z3202 u46 46) u61 61)⟩,⟨⟨Z403,Z4108,Z403,Z403⟩,Z1344,(R u63 Z2390 63),Z3538⟩,⟨(R u15 Z622 15),Z1746,(R Z2696 u114 114),Z3761⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),(R Z2911 u128 128),Z3884⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4017 u87 87) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1192,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3318⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1437 96),Z2499,Z3589⟩,⟨Z702,(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3795⟩,⟨Z940,(R (R Z2008 u111 111) u119 119),Z2965,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3917,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),Z2014,Z2972⟩,⟨⟨Z275,(R Z4025 u87 87),Z275,Z275⟩,Z1224,Z2235,Z3325⟩,⟨⟨(R u65 Z452 65),Z4141,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1455,(R (R Z2537 u97 97) u114 114),Z3596⟩,⟨(R u110 Z716 110),(R u34 Z1812 34),Z2761,Z3805⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z2045,(R Z3015 u114 114)⟩,⟨⟨(R u15 Z318 15),(R Z4046 u91 91),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1260,(R u110 Z2309 110),Z3392⟩,⟨⟨(R u15 Z529 15),Z4163,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u96 Z1538 96),(R (R Z2642 u119 119) u123 123),Z3665⟩,⟨(R u15 Z782 15),Z1868,Z2799,Z3833⟩⟩,⟨⟨⟨Z175,Z3959,Z175,Z175⟩,(R u18 Z1083 18),Z2070,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z382,Z4083,Z382,Z382⟩,(R u82 Z1319 82),(R u110 Z2370 110),Z3467⟩,⟨Z608,(R u34 (R u1 Z1663 1) 34),Z2678,Z3726⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R Z2882 u55 55),Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4006,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1135,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4113,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1366 u31 31) u59 59),Z2435,Z3545⟩,⟨(R u15 Z633 15),(R u107 Z1777 107),Z2710,Z3769⟩,⟨(R u82 Z910 82),Z1959,(R (R Z2933 u59 59) u61 61),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3922 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),Z2020,Z2990⟩,⟨⟨Z287,(R Z4030 u87 87),Z287,Z287⟩,(R u96 Z1228 96),Z2241,Z3333⟩,⟨⟨Z472,Z4149,Z472,Z472⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3613⟩,⟨(R u15 Z726 15),(R u98 Z1828 98),Z2768,Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3943 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,Z2052,Z3085⟩,⟨⟨Z333,(R Z4051 u93 93),Z333,Z333⟩,(R Z1286 u93 93),(R u110 Z2356 110),Z3405⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4167,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u96 Z1542 96),(R (R Z2646 u119 119) u123 123),Z3682⟩,⟨Z790,Z1880,Z2859,Z3840⟩⟩,⟨⟨⟨Z186,(R Z3983 u91 91),Z186,Z186⟩,(R u82 Z1103 82),(R Z2088 u43 43),Z3190⟩,⟨⟨Z389,Z4095,Z389,Z389⟩,(R u82 Z1328 82),(R u110 Z2376 110),Z3495⟩,⟨(R Z615 u108 108),(R u34 Z1720 34),Z2682,Z3738⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1918 34),Z2898,Z3876⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4010,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1154 u31 31) u55 55),(R u110 (R u98 Z2148 98) 110),(R u63 Z3266 63)⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,(R Z2458 u46 46),Z3574⟩,⟨(R (R Z665 u79 79) u93 93),(R u107 Z1781 107),(R (R Z2726 u55 55) u61 61),Z3786⟩,⟨Z924,(R Z1983 u55 55),Z2946,(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3928,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z998 82),Z2031,Z2995⟩,⟨⟨(R Z298 u66 66),(R (R Z4034 u91 91) u93 93),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1239,(R Z2247 u43 43),Z3341⟩,⟨⟨Z498,Z4155,Z498,Z498⟩,Z1507,Z2597,Z3635⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1841 98),Z2781,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,Z2056,(R Z3093 u59 59)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4057 u93 93),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u18 Z1293 18),(R u110 Z2361 110),Z3452⟩,⟨Z587,(R u96 (R u95 Z1634 95) 96),Z2654,Z3688⟩,⟨(R u96 Z817 96),Z1887,Z2873,Z3849⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3991,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),Z2096,(R Z3199 u61 61)⟩,⟨⟨Z400,Z4104,Z400,Z400⟩,(R u82 Z1334 82),(R u110 Z2380 110),Z3524⟩,⟨(R u15 Z619 15),(R u98 Z1736 98),Z2692,Z3758⟩,⟨(R u18 Z890 18),(R u98 Z1938 98),(R (R Z2907 u119 119) u128 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4014,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1186,(R u110 (R u98 Z2161 98) 110),(R u63 Z3272 63)⟩,⟨⟨Z429,Z4132,Z429,Z429⟩,(R Z1420 u32 32),(R u110 Z2476 110),Z3579⟩,⟨(R Z693 u46 46),(R u107 Z1792 107),(R Z2749 u119 119),Z3792⟩,⟨Z936,Z1991,(R (R Z2960 u123 123) u125 125),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),Z2041,Z3003⟩,⟨⟨Z310,(R Z4041 u91 91),Z310,Z310⟩,Z1248,(R (R Z2299 u46 46) u61 61),Z3366⟩,⟨⟨(R u15 Z513 15),Z4159,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1519,(R (R Z2619 u55 55) u59 59),Z3642⟩,⟨Z777,Z1855,Z2788,Z3829⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,Z1076,Z2061,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z374,(R Z4062 u93 93),Z374,Z374⟩,(R u18 Z1303 18),(R u110 Z2365 110),Z3462⟩,⟨Z594,(R u96 (R u95 Z1640 95) 96),Z2665,Z3701⟩,⟨Z821,Z1894,Z2878,Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3998,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1121 82),(R u107 Z2106 107),(R u110 Z3220 110)⟩,⟨⟨Z404,Z4109,Z404,Z404⟩,Z1349,(R u63 (R u15 Z2392 15) 63),Z3539⟩,⟨Z628,Z1752,(R Z2697 u114 114),Z3762⟩,⟨(R u82 Z902 82),(R u110 (R u98 Z1948 98) 110),Z2912,Z3885⟩⟩,⟨⟨⟨Z244,(R (R Z4018 u87 87) u93 93),Z244,Z244⟩,Z1201,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3319⟩,⟨⟨(R u65 Z446 65),Z4137,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1438 96),Z2511,Z3591⟩,⟨Z703,(R u34 Z1801 34),Z2753,Z3799⟩,⟨Z953,(R (R Z2009 u111 111) u119 119),Z2966,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z973 18),Z2016,Z2977⟩,⟨⟨Z276,(R Z4026 u87 87),Z276,Z276⟩,(R u96 Z1225 96),Z2236,Z3327⟩,⟨⟨Z459,Z4143,Z459,Z459⟩,Z1464,(R (R Z2538 u97 97) u114 114),Z3602⟩,⟨(R u110 Z717 110),(R u34 Z1814 34),Z2762,Z3806⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3939,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,Z2046,(R Z3016 u114 114)⟩,⟨⟨(R u15 Z320 15),(R Z4047 u91 91),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1271,(R u110 Z2311 110),Z3395⟩,⟨⟨(R Z536 u43 43),Z4164,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u96 Z1539 96),(R Z2643 u119 119),Z3668⟩,⟨(R u15 Z784 15),Z1874,(R Z2802 u114 114),Z3835⟩⟩,⟨⟨⟨Z176,Z3960,Z176,Z176⟩,(R u18 Z1087 18),Z2074,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z384,Z4085,Z384,Z384⟩,(R u82 Z1322 82),(R u110 Z2371 110),Z3488⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),Z2679,Z3729⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),(R Z2883 u55 55),Z3873⟩⟩,⟨⟨⟨Z218,Z4007,Z218,Z218⟩,Z1141,(R u34 Z2131 34),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z415 1),Z4124,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1367 u31 31) u59 59),Z2453,Z3547⟩,⟨(R u15 Z634 15),Z1778,(R (R Z2721 u55 55) u61 61),Z3773⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1962,(R (R Z2934 u59 59) u61 61),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3923 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),Z2021,Z2991⟩,⟨⟨Z288,(R Z4031 u87 87),Z288,Z288⟩,(R Z1231 u87 87),Z2242,Z3335⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3620⟩,⟨(R u15 Z729 15),(R u98 Z1829 98),Z2776,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3944 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,Z2053,Z3086⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z4053 u93 93),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R (R Z1287 u91 91) u93 93),(R u110 Z2357 110),Z3424⟩,⟨Z565,Z1546,Z2647,Z3683⟩,⟨Z814,Z1881,Z2870,Z3841⟩⟩,⟨⟨⟨Z187,(R Z3984 u91 91),Z187,Z187⟩,(R u82 Z1107 82),(R u107 Z2091 107),Z3192⟩,⟨⟨Z391,Z4097,Z391,Z391⟩,(R u82 Z1329 82),(R u110 Z2377 110),Z3496⟩,⟨(R Z616 u108 108),(R u34 Z1723 34),Z2683,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),Z2901,Z3877⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4011,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),(R u63 Z3267 63)⟩,⟨⟨(R u1 Z423 1),Z4129,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1402,(R Z2459 u46 46),Z3575⟩,⟨(R (R Z670 u79 79) u93 93),(R u107 Z1789 107),Z2732,Z3787⟩,⟨Z926,(R Z1984 u55 55),Z2947,(R Z3902 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3930,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),Z2032,Z2997⟩,⟨⟨Z300,(R Z4036 u91 91),Z300,Z300⟩,Z1242,Z2276,Z3343⟩,⟨⟨(R Z509 u66 66),Z4156,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1508,Z2604,Z3637⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1850 u108 108),Z2782,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,Z2057,(R Z3094 u59 59)⟩,⟨⟨Z353,(R Z4059 u93 93),Z353,Z353⟩,(R u18 Z1296 18),(R u110 Z2362 110),Z3456⟩,⟨Z588,(R u96 (R u95 Z1635 95) 96),Z2655,Z3689⟩,⟨Z818,Z1888,Z2874,Z3854⟩⟩,⟨⟨⟨Z194,Z3993,Z194,Z194⟩,(R u82 Z1114 82),Z2100,(R (R Z3200 u46 46) u61 61)⟩,⟨⟨Z401,Z4105,Z401,Z401⟩,Z1337,(R u110 Z2381 110),Z3525⟩,⟨(R u15 Z620 15),(R u98 Z1739 98),Z2693,Z3759⟩,⟨(R u18 Z891 18),(R u110 (R u98 Z1942 98) 110),(R (R Z2909 u119 119) u128 128),Z3882⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4015,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1188,(R u107 Z2211 107),(R Z3290 u32 32)⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1432 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3581⟩,⟨(R Z694 u46 46),(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3793⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1010 82),Z2042,Z3004⟩,⟨⟨(R u15 Z314 15),(R Z4042 u91 91),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1251,(R (R Z2300 u46 46) u61 61),Z3375⟩,⟨⟨(R u15 Z517 15),Z4160,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1520,(R (R Z2620 u55 55) u59 59),Z3644⟩,⟨(R u15 Z778 15),Z1862,Z2793,Z3830⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3956,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1077 18),Z2062,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z377,(R Z4063 u93 93),Z377,Z377⟩,(R u18 Z1306 18),(R u110 Z2367 110),Z3463⟩,⟨Z597,(R u96 Z1646 96),Z2670,Z3703⟩,⟨(R u96 Z822 96),Z1898,Z2879,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3999,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1126,(R Z2115 u97 97),Z3221⟩,⟨⟨Z405,Z4110,Z405,Z405⟩,Z1355,(R u63 Z2396 63),Z3540⟩,⟨(R u15 Z630 15),Z1765,(R Z2699 u114 114),Z3763⟩,⟨(R u82 Z903 82),(R u110 (R u98 Z1949 98) 110),Z2920,Z3886⟩⟩,⟨⟨⟨Z249,(R Z4020 u87 87),Z249,Z249⟩,(R Z1208 u32 32),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3320⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1439 96),Z2512,Z3593⟩,⟨Z705,(R u34 Z1802 34),Z2755,Z3800⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2010 u111 111) u119 119),Z2968,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),Z2018,Z2978⟩,⟨⟨Z281,(R Z4028 u87 87),Z281,Z281⟩,(R u96 Z1226 96),Z2239,Z3328⟩,⟨⟨Z460,Z4145,Z460,Z460⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3603⟩,⟨Z718,(R u34 Z1815 34),Z2763,Z3808⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,Z2047,(R Z3017 u114 114)⟩,⟨⟨Z323,(R Z4048 u91 91),Z323,Z323⟩,(R (R Z1282 u91 91) u93 93),Z2320,Z3397⟩,⟨⟨(R u107 Z542 107),Z4165,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u96 Z1540 96),(R Z2644 u123 123),Z3670⟩,⟨(R u15 Z786 15),Z1875,(R Z2804 u114 114),Z3837⟩⟩,⟨⟨⟨Z184,(R Z3981 u87 87),Z184,Z184⟩,(R u18 Z1089 18),Z2083,Z3177⟩,⟨⟨Z385,Z4091,Z385,Z385⟩,(R u82 Z1323 82),(R u110 Z2374 110),Z3491⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1668 1) 34),Z2680,Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),(R Z2884 u55 55),Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4008,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1394,(R Z2456 u46 46),Z3560⟩,⟨Z651,Z1779,(R (R Z2722 u55 55) u61 61),Z3774⟩,⟨Z917,(R Z1979 u55 55),(R (R Z2935 u59 59) u61 61),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3924 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z986 18),Z2025,Z2992⟩,⟨⟨Z293,(R Z4032 u87 87),Z293,Z293⟩,Z1235,Z2243,Z3337⟩,⟨⟨Z489,Z4153,Z489,Z489⟩,Z1500,(R u34 (R u18 Z2561 18) 34),Z3632⟩,⟨(R u15 Z735 15),(R u98 Z1837 98),Z2778,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3945 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,Z2054,Z3087⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z4055 u93 93),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,Z1288,(R u110 Z2358 110),Z3432⟩,⟨Z571,(R Z1551 u93 93),Z2652,Z3684⟩,⟨(R u96 Z815 96),Z1882,Z2871,Z3847⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3985 u93 93),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1108 82),(R u107 Z2093 107),Z3195⟩,⟨⟨Z395,Z4099,Z395,Z395⟩,(R u82 Z1331 82),(R u110 Z2378 110),Z3500⟩,⟨(R Z617 u108 108),(R u34 (R Z1729 u2 2) 34),Z2690,Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),(R u110 (R u98 Z1936 98) 110),Z2904,Z3879⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,(R u98 Z2152 98),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1403,Z2460,Z3577⟩,⟨Z671,(R u107 Z1790 107),(R (R Z2747 u119 119) u125 125),Z3789⟩,⟨Z934,Z1985,Z2948,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3931,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),Z2039,Z2998⟩,⟨⟨(R u15 Z308 15),(R Z4038 u91 91),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1245,Z2294,Z3351⟩,⟨⟨(R Z510 u66 66),Z4157,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1509,(R (R Z2615 u55 55) u59 59),Z3639⟩,⟨(R (R u15 Z749 15) u31 31),Z1852,Z2783,Z3827⟩⟩,⟨⟨⟨Z146,Z3952,Z146,Z146⟩,Z1048,Z2059,(R Z3096 u59 59)⟩,⟨⟨Z366,(R Z4060 u93 93),Z366,Z366⟩,(R u18 Z1297 18),(R u110 Z2363 110),Z3458⟩,⟨Z590,(R u96 (R u95 Z1637 95) 96),Z2656,Z3690⟩,⟨(R u96 Z819 96),Z1892,Z2876,Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3994,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1115 82),(R u107 Z2102 107),(R (R Z3201 u46 46) u61 61)⟩,⟨⟨Z402,Z4106,Z402,Z402⟩,Z1343,(R u63 Z2385 63),Z3536⟩,⟨(R u15 Z621 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2695 u114 114),Z3760⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4016,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1189,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3317⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1433 96),Z2488,Z3586⟩,⟨(R Z695 u46 46),Z1799,(R Z2751 u125 125),Z3794⟩,⟨Z938,(R Z2006 u111 111),(R (R Z2964 u123 123) u125 125),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),Z2043,Z3007⟩,⟨⟨(R u15 Z315 15),(R Z4044 u91 91),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1254,(R Z2302 u61 61),Z3380⟩,⟨⟨(R u15 Z518 15),Z4161,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1522 u32 32),Z2623,Z3651⟩,⟨(R u15 Z779 15),Z1866,Z2794,Z3831⟩⟩,⟨⟨⟨Z172,Z3957,Z172,Z172⟩,(R u18 Z1081 18),Z2063,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z378,(R Z4064 u93 93),Z378,Z378⟩,Z1311,(R u110 Z2368 110),Z3464⟩,⟨Z599,(R u96 Z1649 96),Z2671,Z3706⟩,⟨(R u96 Z823 96),(R Z1900 u97 97),(R Z2880 u55 55),Z3864⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4000,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1130,Z2117,(R u110 Z3222 110)⟩,⟨⟨Z406,Z4111,Z406,Z406⟩,(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3542⟩,⟨(R u15 Z631 15),(R Z1768 u43 43),Z2700,Z3764⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z2922,Z3891⟩⟩,⟨⟨⟨Z261,(R Z4022 u87 87),Z261,Z261⟩,(R u96 Z1222 96),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3321⟩,⟨⟨(R u65 Z449 65),Z4139,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1444 u91 91),Z2513,Z3594⟩,⟨Z714,(R u34 Z1810 34),Z2756,Z3801⟩,⟨Z970,Z2011,Z2969,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

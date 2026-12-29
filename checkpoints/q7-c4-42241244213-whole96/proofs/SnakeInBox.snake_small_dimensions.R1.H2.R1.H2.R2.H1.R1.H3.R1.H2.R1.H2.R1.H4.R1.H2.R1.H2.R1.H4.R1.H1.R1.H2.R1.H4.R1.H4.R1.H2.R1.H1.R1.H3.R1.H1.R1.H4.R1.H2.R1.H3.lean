import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 11437260579666835947542) (lf 7047274537) (lf 17314234374)) (node (lf 100066162573463) (lf 1745101) (lf 3309861) (lf 100066162573463)) (node (lf 10738720918) (lf 13893189830) (lf 3375485) (lf 10738720918)) (node (lf 129205167055019) (lf 119311441666201) (lf 128655075131446) (lf 129205167055019))) (node (node (lf 1400987) (lf 11511025036863824265240) (lf 15906717868) (lf 1400987)) (node (lf 119307280490633) (lf 7047028807) (lf 3391803) (lf 119307280490633)) (node (lf 10805829777) (lf 12470512451469814947858) (lf 102264245534736) (lf 10805829777)) (node (lf 3154468903) (lf 761947) (lf 1753174) (lf 3154468903))) (node (node (lf 5301854215) (lf 103366643761306) (lf 16443408564) (lf 5301854215)) (node (lf 50031738740763) (lf 1486237360290627659) (lf 3424599) (lf 50031738740763)) (node (lf 10847144912192706764806) (lf 16443416787) (lf 126454038577176) (lf 10847144912192706764806)) (node (lf 1466419) (lf 6376087639) (lf 1466419) (lf 1466419))) (node (node (lf 99516339658901) (lf 4228341791) (lf 3326211) (lf 99516339658901)) (node (lf 121508719730837) (lf 14027432139) (lf 3391851) (lf 121508719730837)) (node (lf 11879653513) (lf 119311441748119) (lf 113260301500446) (lf 11879653513)) (node (lf 3825639475) (lf 133606435250403) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 581639) (lf 101717107957911) (lf 59930564976683) (lf 581639)) (node (lf 1253401) (lf 56630687948871) (lf 3309867) (lf 1253401)) (node (lf 2214846493) (lf 5436465169) (lf 3359103) (lf 2214846493)) (node (lf 4094009387) (lf 12765570287955625001034) (lf 119859250413626) (lf 4094009387))) (node (node (lf 10537279629) (lf 12416639129) (lf 1666395641519816754) (lf 10537279629)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 3547567) (lf 7969714099905612644488)) (node (lf 10805780625) (lf 133605361377491) (lf 126453501706256) (lf 10805780625)) (node (lf 96768768688294) (lf 761933) (lf 133055537627226) (lf 96768768688294))) (node (node (lf 114910844559497) (lf 4094124077) (lf 206715166064696) (lf 114910844559497)) (node (lf 12550643867) (lf 13893214411) (lf 3490139) (lf 12550643867)) (node (lf 127005875364007) (lf 14564368533) (lf 100066027552796) (lf 127005875364007)) (node (lf 63225878470707) (lf 6376054815) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1237015) (lf 11732412989545260630046) (lf 3547567) (lf 1237015)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 3285391) (lf 8117414157133615939724)) (node (lf 8560118009301034123400) (lf 118761685926038) (lf 128653464518686) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 1892455) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 110511187435657) (lf 101167352135830) (lf 129758144512170) (lf 110511187435657)) (node (lf 84122774184073) (lf 127007486189767) (lf 3359031) (lf 84122774184073)) (node (lf 18143888220177) (lf 114912791199888) (lf 3473791) (lf 18143888220177)) (node (lf 15906218155) (lf 120960977617098) (lf 133053390143546) (lf 15906218155))) (node (node (lf 95118293082253) (lf 1531963) (lf 134156727894226) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 3211591) (lf 7969822190145161560200)) (node (lf 1482925) (lf 1744981) (lf 85772107743256) (lf 1482925)) (node (lf 1450033) (lf 121510666338508) (lf 1450033) (lf 1450033))) (node (node (lf 936845490254913676) (lf 12685107381) (lf 778303) (lf 936845490254913676)) (node (lf 14698143899) (lf 129207314800843) (lf 3490145) (lf 14698143899)) (node (lf 126456052433063) (lf 1761367) (lf 119857237147676) (lf 126456052433063)) (node (lf 133602945179827) (lf 1585318752055656480) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 30238650327059) (lf 1515697) (lf 3522841) (lf 30238650327059)) (node (lf 2214846491) (lf 1695823) (lf 3539315) (lf 2214846491)) (node (lf 58827831894059) (lf 5973401685) (lf 102266258800686) (lf 58827831894059)) (node (lf 12416622741) (lf 127008828350631) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 109962438312073) (lf 31339772813337) (lf 7315742797) (lf 109962438312073)) (node (lf 119307280507017) (lf 126457663258823) (lf 3522871) (lf 119307280507017)) (node (lf 88521357631641) (lf 63228026216531) (lf 85771570872336) (lf 88521357631641)) (node (lf 15906349229) (lf 120410617757850) (lf 128656685744206) (lf 15906349229))) (node (node (lf 3154370577) (lf 11584834534455803985946) (lf 2007157) (lf 3154370577)) (node (lf 50029725442067) (lf 15638012041) (lf 3359055) (lf 50029725442067)) (node (lf 56628540153895) (lf 6241853525) (lf 102264782405656) (lf 56628540153895)) (node (lf 11879702673) (lf 778331) (lf 11879702673) (lf 11879702673))) (node (node (lf 3422773267) (lf 12684992669) (lf 3195139) (lf 3422773267)) (node (lf 1286173) (lf 1679437) (lf 3342691) (lf 1286173)) (node (lf 11879653543) (lf 12617996333166656897046) (lf 133051376877596) (lf 11879653543)) (node (lf 133053122248883) (lf 63229100089443) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 100615985504407) (lf 630857) (lf 3490079) (lf 100615985504407)) (node (lf 88521357615255) (lf 114912858300615) (lf 3424633) (lf 88521357615255)) (node (lf 12550774955) (lf 729173) (lf 113261912113206) (lf 12550774955)) (node (lf 9002857885867424759956) (lf 127558852591782) (lf 9002857885867424759956) (lf 9002857885867424759956))))) (node (node (node (node (lf 73735) (lf 11437260579666835849238) (lf 15638249672) (lf 73735)) (node (lf 117658348617879) (lf 14228750536) (lf 3162407) (lf 117658348617879)) (node (lf 10671571094) (lf 1712209) (lf 3391869) (lf 10671571094)) (node (lf 15772016811) (lf 119311374647496) (lf 1490998) (lf 15772016811))) (node (node (lf 1663131) (lf 12416639157) (lf 15906472108) (lf 1663131)) (node (lf 119309428007061) (lf 5973352521) (lf 3522875) (lf 119309428007061)) (node (lf 88521223381137) (lf 12470512453668838203410) (lf 113259361976336) (lf 88521223381137)) (node (lf 11142112670088899674150) (lf 6241869853) (lf 126458467762266) (lf 11142112670088899674150))) (node (node (lf 5301985311) (lf 102816283967642) (lf 206715971502168) (lf 5301985311)) (node (lf 10404224882845128286226) (lf 1486246156383649867) (lf 3490135) (lf 10404224882845128286226)) (node (lf 100617059377319) (lf 14295916693) (lf 128653061865496) (lf 100617059377319)) (node (lf 32439284441139) (lf 6376087631) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 117108525703317) (lf 4228309039) (lf 3449251) (lf 117108525703317)) (node (lf 6936696433977169445004) (lf 14832738507) (lf 3441003) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 119311441649815) (lf 117658348077086) (lf 15637815465)) (node (lf 4094107701) (lf 15705358563) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 1122313) (lf 101717107859607) (lf 1630362445917470762) (lf 1122313)) (node (lf 84628054144109948558278664) (lf 12027664488512367419398) (lf 3457327) (lf 84628054144109948558278664)) (node (lf 18144022437905) (lf 114912858316945) (lf 3383707) (lf 18144022437905)) (node (lf 4094042157) (lf 12765570287955625000986) (lf 126456320278586) (lf 4094042157))) (node (node (lf 11611021453) (lf 12416622745) (lf 1666395641519685682) (lf 11611021453)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 3178821) (lf 7969822190145161576596)) (node (lf 160532187676712) (lf 119861130461395) (lf 128652524994576) (lf 160532187676712)) (node (lf 11812593834) (lf 761885) (lf 1884262) (lf 11812593834))) (node (node (lf 792721505079361672) (lf 4094124061) (lf 208914994790460) (lf 792721505079361672)) (node (lf 14698127515) (lf 129207314784459) (lf 3318163) (lf 14698127515)) (node (lf 100067236446375) (lf 16443482325) (lf 102265050841116) (lf 100067236446375)) (node (lf 63225610002451) (lf 6375989279) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 30238650343447) (lf 1548473) (lf 3383707) (lf 30238650343447)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 3482023) (lf 8117414155484147122316)) (node (lf 1400875) (lf 118761685827734) (lf 1294366) (lf 1400875)) (node (lf 12148170901) (lf 1612345848116297766) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 110512261177481) (lf 101167352037526) (lf 129758144315562) (lf 110512261177481)) (node (lf 101715094462613) (lf 127008023060679) (lf 3408183) (lf 101715094462613)) (node (lf 2214830105) (lf 114912791167120) (lf 3506559) (lf 2214830105)) (node (lf 12685025453) (lf 990912328639266970) (lf 117661569302606) (lf 12685025453))) (node (node (lf 112710479126669) (lf 32439015923739) (lf 134156727894194) (lf 112710479126669)) (node (lf 1269787) (lf 14027399305) (lf 3342663) (lf 1269787)) (node (lf 12081004712) (lf 5973385299) (lf 86871619387416) (lf 12081004712)) (node (lf 11879702701) (lf 121510666338460) (lf 11879702701) (lf 11879702701))) (node (node (lf 936845490254913672) (lf 12685107373) (lf 25636356158) (lf 936845490254913672)) (node (lf 120409073901723) (lf 14698537163) (lf 3514795) (lf 120409073901723)) (node (lf 1384489) (lf 48934106587159) (lf 126454307012636) (lf 1384489)) (node (lf 133603213615283) (lf 1585318752055590944) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 47832446984211) (lf 1515681) (lf 3244315) (lf 47832446984211)) (node (lf 2214846487) (lf 5436465227) (lf 3252619) (lf 2214846487)) (node (lf 1342130966160048171) (lf 5973401673) (lf 113261375242286) (lf 1342130966160048171)) (node (lf 16443187381) (lf 127558852821190) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 1269901) (lf 31339772715033) (lf 7315742765) (lf 1269901)) (node (lf 119309428007063) (lf 126458200129735) (lf 3178809) (lf 119309428007063)) (node (lf 10805829789) (lf 50033618214931) (lf 86871082516496) (lf 10805829789)) (node (lf 15906218125) (lf 1810525) (lf 1687630) (lf 15906218125))) (node (node (lf 5301854225) (lf 11584834533905444192282) (lf 958579) (lf 5301854225)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 3162451) (lf 50031738724379)) (node (lf 30239724199943) (lf 6241820693) (lf 113259898847256) (lf 30239724199943)) (node (lf 11879686289) (lf 778327) (lf 11879686289) (lf 11879686289))) (node (node (lf 5570256915) (lf 851282596235411612) (lf 3227907) (lf 5570256915)) (node (lf 103914386186389) (lf 5436448843) (lf 3359079) (lf 103914386186389)) (node (lf 12416524455) (lf 12617996333166656798742) (lf 95668115193886) (lf 12416524455)) (node (lf 133053390684339) (lf 194620672491619) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 118208171548823) (lf 178126521466952) (lf 3522847) (lf 118208171548823)) (node (lf 87971601793174) (lf 114363102478534) (lf 3449251) (lf 87971601793174)) (node (lf 129205167038635) (lf 729161) (lf 117659958689846) (lf 129205167038635)) (node (lf 1499191) (lf 127008761233574) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 188423) (lf 11437260579116744491030) (lf 15638003880) (lf 188423)) (node (lf 117659959230615) (lf 1630279) (lf 3211559) (lf 117659959230615)) (node (lf 1318945) (lf 5436465229) (lf 3416479) (lf 1318945)) (node (lf 15772115115) (lf 119311240331416) (lf 113262180548666) (lf 15772115115))) (node (node (lf 1663147) (lf 101717107974297) (lf 1990771) (lf 1663147)) (node (lf 119309428007049) (lf 5436416009) (lf 3277119) (lf 119309428007049)) (node (lf 10805813401) (lf 133605092925651) (lf 117657408552976) (lf 10805813401)) (node (lf 97318524510375) (lf 6241869853) (lf 128657491050586) (lf 97318524510375))) (node (node (lf 5436219409) (lf 1548349) (lf 206715971502136) (lf 5436219409)) (node (lf 10671595675) (lf 120410416455883) (lf 3359067) (lf 10671595675)) (node (lf 127005338443943) (lf 14832836821) (lf 1245208) (lf 127005338443943)) (node (lf 63225878454323) (lf 6376087583) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 116560313385109) (lf 4228309023) (lf 3482023) (lf 116560313385109)) (node (lf 8117288054694580748428) (lf 15906480331) (lf 3457387) (lf 8117288054694580748428)) (node (lf 12416524425) (lf 118211661586583) (lf 119857371365406) (lf 12416524425)) (node (lf 3825639445) (lf 16242229475) (lf 3825639445) (lf 3825639445)))) (node (node (node (lf 22541666230281) (lf 100617327796375) (lf 1630361895557480490) (lf 22541666230281)) (node (lf 84628054252200188107210772) (lf 12027736546106405347334) (lf 3522863) (lf 84628054252200188107210772)) (node (lf 2214846489) (lf 114912858284177) (lf 3408255) (lf 2214846489)) (node (lf 11879686315) (lf 12765570287955624935450) (lf 128655343566906) (lf 11879686315))) (node (node (lf 11611119757) (lf 12416524441) (lf 1666395090623021106) (lf 11611119757)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 3293509) (lf 7969822186296669536392)) (node (lf 1417385) (lf 133055269994707) (lf 1179664) (lf 1417385)) (node (lf 11812593830) (lf 121510733455517) (lf 1917034) (lf 11812593830))) (node (node (lf 936836693155217544) (lf 4094074909) (lf 208914994659388) (lf 936836693155217544)) (node (lf 120409073885339) (lf 14698520779) (lf 3375457) (lf 120409073885339)) (node (lf 126455515512999) (lf 14832803989) (lf 113260167282716) (lf 126455515512999)) (node (lf 11289920815357093109778) (lf 6241853473) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 47830836387863) (lf 1548465) (lf 3277077) (lf 47830836387863)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3391859) (lf 8117414157133615890572)) (node (lf 32438747504683) (lf 118211594469526) (lf 133051511095326) (lf 32438747504683)) (node (lf 16443154611) (lf 1612345298024710182) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 109961364504713) (lf 100617260679318) (lf 129207784521898) (lf 109961364504713)) (node (lf 119307280507029) (lf 127008023109831) (lf 3424567) (lf 119307280507029)) (node (lf 2214830097) (lf 114912656949392) (lf 3539327) (lf 2214830097)) (node (lf 15906250925) (lf 120960977617050) (lf 119860592590926) (lf 15906250925))) (node (node (lf 2080514055) (lf 11584834534455804051498) (lf 134156727763122) (lf 2080514055)) (node (lf 32437673631771) (lf 15638143177) (lf 3244363) (lf 32437673631771)) (node (lf 1368103) (lf 6241820755) (lf 95667712540696) (lf 1368103)) (node (lf 97318524526737) (lf 121510666272924) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 7674638256168252833928) (lf 12685107357) (lf 3162371) (lf 7674638256168252833928)) (node (lf 14698373275) (lf 15772278987) (lf 3539297) (lf 14698373275)) (node (lf 3825541159) (lf 12617996333166656897094) (lf 128653330300956) (lf 3825541159)) (node (lf 133603213631667) (lf 1585318751787155488) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 30238650327047) (lf 1450145) (lf 3359007) (lf 30238650327047)) (node (lf 2080595991) (lf 5436465223) (lf 3375481) (lf 2080595991)) (node (lf 102816082665643) (lf 729175) (lf 1425454) (lf 102816082665643)) (node (lf 16443220149) (lf 127558852821158) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1400973) (lf 3825655849) (lf 130307900154029) (lf 1400973)) (node (lf 119307817394325) (lf 1646665) (lf 3277113) (lf 119307817394325)) (node (lf 88521357598865) (lf 63228026183699) (lf 95667175669776) (lf 88521357598865)) (node (lf 8707709976289488486540) (lf 6241869909) (lf 133054732320846) (lf 8707709976289488486540))) (node (node (lf 5301985297) (lf 103366643826858) (lf 134706483601589) (lf 5301985297)) (node (lf 32437673615379) (lf 1663051) (lf 3277139) (lf 32437673615379)) (node (lf 56628540203047) (lf 14564368595) (lf 117657945423896) (lf 56628540203047)) (node (lf 11879653521) (lf 778319) (lf 11879653521) (lf 11879653521))) (node (node (lf 29139004497941) (lf 4228341815) (lf 3260675) (lf 29139004497941)) (node (lf 103914386137229) (lf 7315497035) (lf 3424615) (lf 103914386137229)) (node (lf 11342766217) (lf 12617996332616565440534) (lf 100066161770526) (lf 11342766217)) (node (lf 133053390700723) (lf 194621209362531) (lf 133053390700723) (lf 133053390700723))) (node (node (lf 118209782161559) (lf 1679561) (lf 3178789) (lf 118209782161559)) (node (lf 87971601793174) (lf 13960339658) (lf 3187075) (lf 87971601793174)) (node (lf 15772000427) (lf 729113) (lf 119858981978166) (lf 15772000427)) (node (lf 34638441930791) (lf 1908841) (lf 34638441930791) (lf 34638441930791))))) (node (node (node (node (lf 319495) (lf 101717107957927) (lf 1925227) (lf 319495)) (node (lf 117659959279767) (lf 56630687899719) (lf 3309863) (lf 117659959279767)) (node (lf 18144022470681) (lf 5436465225) (lf 3506557) (lf 18144022470681)) (node (lf 1053944579064430763) (lf 1794139) (lf 117660227125306) (lf 1053944579064430763))) (node (node (lf 111062084173964) (lf 12416639145) (lf 1666395641519816786) (lf 111062084173964)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 3350935) (lf 6789122479188201341064)) (node (lf 10805813393) (lf 133605361361107) (lf 119856431841296) (lf 10805813393)) (node (lf 96768768688294) (lf 761941) (lf 1785946) (lf 96768768688294))) (node (node (lf 97316510998665) (lf 4094124085) (lf 206715971371064) (lf 97316510998665)) (node (lf 102815008792731) (lf 129206509478091) (lf 3391835) (lf 102815008792731)) (node (lf 127005875314855) (lf 16443449557) (lf 86871887822876) (lf 127005875314855)) (node (lf 32439284424723) (lf 6376054863) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 116560313417877) (lf 4228243487) (lf 3514795) (lf 116560313417877)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3539307) (lf 8117414157133615939732)) (node (lf 15637749897) (lf 118761685926086) (lf 126454441230366) (lf 15637749897)) (node (lf 12416622771) (lf 16242262243) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 92919001391241) (lf 101167352135846) (lf 129758144512202) (lf 92919001391241)) (node (lf 84628054252200188107210760) (lf 118211393167559) (lf 3309875) (lf 84628054252200188107210760)) (node (lf 2214846481) (lf 114912791199944) (lf 3441023) (lf 2214846481)) (node (lf 12684992683) (lf 12765570287405265141786) (lf 1523770) (lf 12684992683))) (node (node (lf 13758603405) (lf 833265998702641304) (lf 133605898215603) (lf 13758603405)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 3342661) (lf 7969822190145161576584)) (node (lf 1482921) (lf 133055538430163) (lf 133050571571216) (lf 1482921)) (node (lf 11745444006) (lf 121510733389981) (lf 1982578) (lf 11745444006))) (node (node (lf 936845489248239752) (lf 4094009373) (lf 208914457788476) (lf 936845489248239752)) (node (lf 12550660251) (lf 15772262603) (lf 3440993) (lf 12550660251)) (node (lf 126456052383911) (lf 16443416725) (lf 117658213859356) (lf 126456052383911)) (node (lf 102816619602099) (lf 1585318752055656528) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 47832447000599) (lf 1548449) (lf 3490073) (lf 47832447000599)) (node (lf 1302559) (lf 8707854109071898132620) (lf 3424627) (lf 1302559)) (node (lf 58827026571307) (lf 1777753) (lf 100067235512366) (lf 58827026571307)) (node (lf 12685090997) (lf 128108608643271) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 109962438246537) (lf 1515577) (lf 1941613) (lf 109962438246537)) (node (lf 101715094462601) (lf 117661570236615) (lf 3473719) (lf 101715094462601)) (node (lf 2214797329) (lf 1728595) (lf 83572547584016) (lf 2214797329)) (node (lf 12684992653) (lf 120960977551514) (lf 126457662455886) (lf 12684992653))) (node (node (lf 5301739527) (lf 11584834534455804051482) (lf 133605831098546) (lf 5301739527)) (node (lf 50029859676187) (lf 14564270217) (lf 3342667) (lf 50029859676187)) (node (lf 30239724216359) (lf 7852433491) (lf 100065759117336) (lf 30239724216359)) (node (lf 11879702697) (lf 121510263619740) (lf 11879702697) (lf 11879702697))) (node (node (lf 1812111379) (lf 12685058205) (lf 3187075) (lf 1812111379)) (node (lf 981886983952629915) (lf 15772377291) (lf 3309923) (lf 981886983952629915)) (node (lf 7046897705) (lf 103366625961301253300994070) (lf 1277980) (lf 7046897705)) (node (lf 102266796671155) (lf 1859683) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 47832447049751) (lf 103366442483872) (lf 3440927) (lf 47832447049751)) (node (lf 86441664369572614550798358) (lf 12322848423588720623686) (lf 3408249) (lf 86441664369572614550798358)) (node (lf 11745468587) (lf 5973401625) (lf 102266795671606) (lf 11745468587)) (node (lf 16443154581) (lf 1044962122311188646) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 1663117) (lf 3825655833) (lf 15906717900) (lf 1663117)) (node (lf 101715094446217) (lf 5436416071) (lf 3309881) (lf 101715094446217)) (node (lf 10805829785) (lf 12470404365078758055954) (lf 100065222246416) (lf 10805829785)) (node (lf 1433647) (lf 6241869901) (lf 119861129461846) (lf 1433647))) (node (node (lf 3154370567) (lf 103366643826842) (lf 16443654356) (lf 3154370567)) (node (lf 50029859659795) (lf 58829979639883) (lf 3359063) (lf 50029859659795)) (node (lf 10847144907794660253702) (lf 14832804051) (lf 119856968712216) (lf 10847144907794660253702)) (node (lf 797232803100295312) (lf 778271) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 10182981059645553156114) (lf 4228341807) (lf 3293443) (lf 10182981059645553156114)) (node (lf 121506572181645) (lf 6241787981) (lf 3457383) (lf 121506572181645)) (node (lf 15637749927) (lf 119311441748167) (lf 102265185058846) (lf 15637749927)) (node (lf 1482805) (lf 194621209395299) (lf 1482805) (lf 1482805))) (node (node (lf 118209782210711) (lf 1745097) (lf 3260709) (lf 118209782210711)) (node (lf 10738720922) (lf 13960339654) (lf 3219847) (lf 10738720922)) (node (lf 12550791339) (lf 119311441764505) (lf 126456051843126) (lf 12550791339)) (node (lf 11437260579666835947558) (lf 7047274569) (lf 11437260579666835947558) (lf 11437260579666835947558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0a2d8c32906cd 0xc0c17e45b3855e 0xc0415382fc8b6b 0x16e614283668b6f) (w 0x136a2ddc0390a51 0x142c23a44db8a16 0x16f61be854088eb 0xbf22dfc37d0a89)) (q (w 0x13ec27c45c18616 0x171615783848b87 0xa0a2e3c3e107e5 0x13ec26745c98702) (w 0x133227cc4f90b97 0x142422945cd88ea 0x142c27a446b88d6 0x133428585088b9f))) (q (q (w 0xf542e8c4530a13 0x12b426584808ba7 0x13d2240c27b0256 0x137a2eac44708d6) (w 0x17661f685d788ca 0xe422e7c5cf0921 0xd9418045db85a2 0x177e0af84048bbb)) (q (w 0x16ca2f0c3290721 0x179617f85e385c2 0xa0a2f3c2e105fd 0xa0a2f4c30b061a) (w 0x16dc14d45eb85de 0x11a423d45ed8602 0x17be0c081ae88f7 0x8f22f8c13d0345)))) (q (q (q (w 0xe8c2ab45f383aa 0x144c22945f58b4e 0x17e623c84670bef 0xbfa2fdc28505fd) (w 0x17a417d45fd861a 0x17962f283008bff 0x18062cf82950b45 0x10c2301c07f0205)) (q (w 0x18161928369068e 0xdaa0f9c1f30881 0x75a157c2a7055e 0x5241fa460783ce) (w 0x182e11581328c13 0x1342306c07b0201 0x118c24a460f89a6 0x12562e683d288c7))) (q (q (w 0x1312308c25d0abd 0x184e26684c58a16 0x114a30ac4c50a01 0x8b4305450f8a1e) (w 0x17261bf85c88c17 0x164a30bc11f01fd 0x158a30cc5610792 0xf1e30c83cb078e)) (q (w 0x13021e5c50b0921 0x11de23b849189f6 0x144225fc50b097d 0x122e229848b09d6) (w 0x6aa246c4690919 0x12fc266461982ee 0x140a30ec35b0c37 0x119c23c461f8a0a))))) (q (q (q (q (w 0x11e606780fe88cf 0xe62310c4ab04f5 0x8411e46238bba 0x33c0814625847e) (w 0x18a60c084128c4f 0x1042315c07f0201 0x5240d6462d87c2 0x12e628584b88c5f)) (q (w 0xbfa263c505098d 0xa3c17f450b852a 0x156c13085708c63 0x99c12f855e8ae3) (w 0xb4c1c845718ae2 0x19e0f580668c67 0x144a31ac17f0355 0x73c11e451389a6))) (q (q (w 0x664209463784a2 0xba42114639831e 0x9fc14083148c77 0x18fe21d84468c7b) (w 0x190612581710471 0x8be0968131045d 0x12a277c4fb09dd 0x46407e4643803a)) (q (w 0x11a427840fd80f6 0x15f409e85a28233 0x112627a844889e3 0x19160f381ef047d) (w 0x6aa27bc61f09ed 0x13f422a464782ea 0x4ac000847d0c93 0x111a0b7c16f0c97)))) (q (q (q (w 0x1414276464d86fa 0x193e15b801689db 0x2328c11f0a75 0x3fa22ac45708aa) (w 0x10ec21544578236 0x194e1de859c8857 0xe5232ac3bd0af1 0xef42ca465781a6)) (q (w 0x4f410146598772 0x11a623484a28cb7 0x40a251c21f0c99 0x4f41f6464d80d2) (w 0x119623284968cbb 0x105224bc2d50601 0x158232fc0210046 0x6ba330c3bd077e))) (q (q (w 0x6aa331c13502d6 0x8407f46658302 0x139627584e48ccf 0x63e0c781930355) (w 0x137a0c9c1590355 0x1414270446588ca 0x13860de804a89bf 0x165a275c3bd0b09)) (q (w 0xef43284669877a 0x13f425d4651843e 0xca41cc44bb8956 0x137627d84dc8cd7) (w 0x6aa27dc2950601 0xd1414146678cce 0xb9c15783690cdb 0x126408c842c8cdf)))))) (q (q (q (q (q (w 0x6aa08cc20507b2 0xadc14146718042 0x8c17e4673868e 0x19de0c181ae8ceb) (w 0x9ec00086490955 0x70c0e3864a8957 0x19e60fa84408c93 0x19ee016825901c5)) (q (w 0x90a33ec0d101fd 0x94c120467f83aa 0x4e00982828d03 0x15ca2ccc3bd0b31) (w 0xaa414b4573877a 0xecc14083b48d07 0xed601183008767 0x10c2342c32906d1))) (q (q (w 0xc9c1ca86878696 0x1a2e16882fa8d13 0x1a362b780390a3d 0xf42347c1b90355) (w 0x1a4e07b86918b9a 0x1a561cc82e30729 0x175234bc3f107c9 0x17441e845d58876)) (q (w 0x1a6e263850c8d33 0xe8434ec4530712 0x8c1c8469f8772 0xab400c46a1872a) (w 0xf520b2c1650d47 0x3da352c35b0c36 0xe32353c0c104c2 0x8f2354c2bf016e)))) (q (q (q (w 0xf520fac1ed03ea 0x2d407b46ab8b9a 0xa541b646ad84c2 0x1ac61d0838c8d5f) (w 0x114a0c9c193035d 0x184c1e846b38a1a 0x129c25b46b58716 0xb0e00082c308c2)) (q (w 0x17b225bc11d0201 0x75421946b78046 0x12de03d84b68d73 0x130626085cb07a1) (w 0x19fa2e5c6ab01ed 0xc1c1ea467f830a 0x1aee1be83d08d57 0x3ea35ec12101f5))) (q (q (w 0x144c26140fb823e 0x1a9a289c35b08a6 0xeac34c45f98bf2 0x1b061d086988d7f) (w 0x114c28185050a19 0x12be257827a8a07 0x114a286c2650add 0x134c26145118a22)) (q (w 0x1dc13285128987 0x8ec23485148a27 0x41407f456f88a6 0x126625484988d87) (w 0x1b1622982010a2a 0xc0c17d46c7843e 0x134c283844e8d93 0x141e1e884d189a2))))) (q (q (q (q (w 0x108a365c1210201 0x126410246cd8322 0x1b4614c83668d9f 0x10c421b81ed0881) (w 0x1b560a6820e8da7 0x1b5e107812f0299 0xf4a36cc3e10da5 0xa641b546db8c26)) (q (w 0x1b7e03b80f68dbb 0x133e267849106b1 0xfca370c227041d 0x177c1fd46e3852e) (w 0x141435945df87e6 0x141611c84a18942 0x8ea372c2d505f9 0x3041c646e78182))) (q (q (w 0xd6c30d83ce8dd3 0x12b6256827a8dd7 0x114a165c2cb0721 0x12ec13d46ed878a) (w 0x12ee26984c884f7 0x103a264c0d50731 0x402377c411004a 0x128411b46f180f2)) (q (w 0x1436286855a8943 0xe84376850907a5 0x114c34d838a8a13 0x1bb612a823e8d37) (w 0x18b2379c29506cd 0x18b61f0840f004a 0x1a9a37ac34b0cf1 0xee435846a7878a)))) (q (q (q (w 0x194632886608d63 0x1a92330c2650dbd 0xee436046a58776 0x1b7e1dd86ea8d83) (w 0x1ad22e5c3bf0b95 0xefc28446b58772 0x42e08586a68a13 0x222fc45f0001)) (q (w 0x1164000446188c2 0x116e22d800088b3 0x4aa000c45d0001 0x11fc095445d88fa) (w 0x9a625282688257 0x11ba229c51508a5 0x12a4238446f89a6 0x11f627e848288e3))) (q (q (w 0x116a22cc4ff08b1 0x13a4000445b89e6 0x4ae274812a8003 0x12b222fc4cb08bd) (w 0x129c230447f8996 0x120e1e4866088c3 0x144a252c25f0c81 0xb2417e44a78792)) (q (w 0xffc20084808953 0x120622f848e87ff 0x10da247c33f0d0d 0xe32256c4330682) (w 0xe9405d844f0c2a 0x31407f44cb8496 0x13a61d286a889a7 0x10d2279c4410869))))))) (q (q (q (q (q (q (w 0xc5c1ca44fd862e 0x3da27fc3590166 0x1052289c5f708ce 0x17ec1ad45158d9a) (w 0xc5c1b445fb8922 0x2dc1d2838a8c2b 0x9ee13d83208c83 0xda2190c2bf0d39)) (q (w 0xcbc1b3466180f6 0x1a761f0840e8d0f 0x4ca354c00508c1 0x3c0b446eb84ae) (w 0x1be603380ac8def 0x1bee1fd82ab07e9 0x1b5a267c4cf07a1 0x76236bc44103e6))) (q (q (w 0x90c37ec24103d2 0x125624a80f68dff 0x614380c0c90481 0xd5614483548e07) (w 0x1c16129817b0481 0x1c1e13f82930d0d 0x83a384c0690c29 0xeb4141470b83aa)) (q (w 0xbb436643af875e 0xf4a366c40f082a 0x13441e945d18ba2 0xfd2268c3ab0496) (w 0x79c0ed470d8296 0x178a387c2150426 0xb9c2d945e3867a 0x76411e45b3868a)))) (q (q (q (w 0x143c27784268e23 0xf44309838c884f 0xd5618c83548c27 0x5ee0ea817b0479) (w 0xa0a389c06b01ed 0xc4025471585ce 0x1c660ea86d48e2f 0xbf238dc0f50715)) (q (w 0xa541f9471d85a2 0x9e613c828c8e3f 0x176a146c2bd0601 0x17421a0c34b0682) (w 0xb5427d47218606 0x64431d871c8e47 0x1132207c40f082a 0x13e41e847258876))) (q (q (w 0xbee16982fa89f3 0x4e6200813907d5 0x19b2200c2d10b69 0xff41fc42e385c6) (w 0x170616385c08b6b 0xc04393c02301fd 0x1cae0f481d68e53 0xbf2396c37507a9)) (q (w 0xcf4197472f85a6 0xfcc15a85de8e63 0x1cd617482828e67 0xd6217dc29505f5) (w 0xa3c1b347378632 0x141e1d585068e73 0x188e16986230205 0x105239dc37d0d81))))) (q (q (q (q (w 0x614121473d87c2 0x1d0602185788e7f 0x90a3a1c0bd08c1 0x1ad23a2c24103d2) (w 0xcf421847478746 0x53c0d74749868e 0x1d360c1874b8326 0xfd23a7c4250d2d)) (q (w 0x74c11e4751828a 0x1d5612c86ea8ea7 0x145634e83e10a29 0xa0a3abc1450351) (w 0x4542a347598522 0x1d7609a83fa8eb7 0x17923afc2e70629 0xba4372435f86be))) (q (q (w 0x119623283ec8ec3 0x6aa3b1c3bf0ad5 0x1cc41b5476584ea 0xe5c19f87148e63) (w 0xbf415387158732 0x7b40eb47678602 0x1d2a3b4c4370862 0x843b2476b8042)) (q (w 0x178c1b5476d8202 0x31422b45e385fe 0x1dc614a874a8edf 0x8c3b9c0210602) (w 0x19f43b1477581fe 0xda415482988eef 0xca421b477986da 0x10c40f684368ef7)))) (q (q (q (w 0x62432541ed8652 0x7b40eb84368efb 0x3443b1477f8652 0x194431f47818cb2) (w 0xef42cd463f86fa 0x1e1613782408f07 0x1e0c3c3c2d30ecd 0x40a3c4c76301a2)) (q (w 0x8123c5c7630eda 0x16a40e483d908ca 0xf8c09781d7086e 0x180414a8365029e) (w 0x942d28301050a 0x6ac2c481350306 0x114413a8635035a 0x1e2c03f857d00d2))) (q (q (w 0xee43c483bb0b3e 0x1fc3ba87630f06 0x1e0c3c4859f0f16 0x53e3b183bb0772) (w 0xfcc1fd815f0295 0xfce138804a8297 0x1032232c3b90b4d 0xa541fd459f87ae)) (q (w 0x16a614283ec8b4b 0xa0a300c77708c9 0xa540a547758526 0x56c0ed82108eef) (w 0x56e387814d025e 0x1c3e3b180d108c9 0x7fa3c1c48d0345 0xb4c27d47898392)))))) (q (q (q (q (q (w 0x13ec2f186ae8f17 0xcf41af45e3852a 0x1c3c311846486bf 0x1e0408144658ec6) (w 0x16c2311c4650ec6 0x111c141836f0526 0x70421a84390696 0x1a422886510402)) (q (w 0x1a541ca807f0caa 0x188c07c84650cb2 0x12642e186010ec6 0xf8c20684e709c6) (w 0xaf403f877f07ae 0x53c2b981710462 0x3e41cc82d70b32 0x19643b186230c02))) (q (q (w 0xef429d44e388ca 0x13d431f860089cf 0x72432882010796 0x1a422884e30ca6) (w 0x1ec273807f0caa 0x11943b186230c02 0xf2c3c284ea8797 0x3e432c8399004a)) (q (w 0x11943b186230c02 0x114409e81188797 0x4640a586688233 0x9040c2859907ce) (w 0x15cc0e081d903d2 0x180407c8069029e 0xc5c3b1807f0caa 0xca4329862306ca)))) (q (q (q (w 0x46623286590796 0x914249861f0e49 0x1c9427b844489c7 0x4d41fb83fd0876) (w 0x114432884e30406 0xfde1cd82450c02 0xfdc271865b0cd1 0x15cc30084510ca2)) (q (w 0xf9c1cb839b029e 0x90c11f8185004a 0x180407c80690232 0xd943b1807f0caa) (w 0xf2c19486530c46 0x10aa08cc4650cb2 0x1944100849309da 0xc5c034860108a2))) (q (q (w 0x194c08c84eb0392 0x188c03f86550652 0x119432c83cb0ec6 0x53e0cc84228233) (w 0x18c21e5c38506d1 0xcfc1cb43f7855e 0x8fa222c4c9065a 0xcfc196446584de)) (q (w 0x4641dd85a0865b 0x70c12382348233 0xf64214424784ba 0x104417284148777) (w 0xf4021851a85cb 0x158401c85228927 0x139e02784e38926 0x13ae13382630ab9))))) (q (q (q (q (w 0x15227bc07706b1 0x2d42a645238066 0x155a2b9c5850ac2 0x16662c7856b016a) (w 0x902300c4e30ae9 0x53e1728411029e 0x11441d186db0719 0x188e0d981328c3f)) (q (w 0x18442ae463f836e 0x19461ba86b48c23 0x194e13282610aed 0x902275c4eb0a19) (w 0x1864099450d82fe 0x184632986108cab 0x194e21984ad03e5 0x2ec15f83090c3d))) (q (q (w 0x111e27c84468cb3 0xa5a0c7c18f0481 0x7bc11e44f98df6 0x194618c865083df) (w 0x63a32dc33f0655 0x79c0f7418f82ea 0x7be184859a83cf 0x19a629c81130a95)) (q (w 0x14fa35ac37d0a61 0xbf43bc46db86fa 0x152a387c07f0292 0x9742c147638746) (w 0x1e1626c83dc8f03 0x199a17bc2bf05ed 0x8fa3c6c1210372 0xcbc1e5478f83b2)))) (q (q (q (w 0x1e3a1e5c27d0502 0xf42ca46458c8a 0x10ec2ce478f8a4e 0x111e22884468f23) (w 0x160c3c9c2630ae9 0x130626087368f2b 0x147628e82630a3d 0x1e5e2b582650b05)) (q (w 0x10e427e479988f2 0x1946089865089fb 0xda23cdc06f0d49 0x654323479d8102) (w 0xc4413e83128c8f 0xc4e00880a88623 0x10123cfc2bf0719 0x5c420547a1856a))) (q (q (w 0xb1c3b0869c8f47 0x6640758546858f 0x105c21184cb0336 0xb1c16a85148997) (w 0x1d8616b832a858f 0x1b4a249c04f0925 0xf8413f82930ec2 0x191c0ea870c8ec3)) (q (w 0x4cc20284cb0abe 0xa0c256848f0822 0x108a265c3e105ca 0x10f41a784cb025a) (w 0x8c14b83250862 0xa0c16b85650786 0x9420882e50ec2 0xb1c2b083e1057a)))))))) (q (q (q (q (q (q (q (w 0x10f61408514869f 0x744265c6530421 0x1c3609784050e1a 0xfd40b181670925) (w 0x4cc21981d7028e 0x1b4c1b2870d0882 0x156c21e828305d2 0x60c0c2801d052e)) (q (w 0x1a740c882c70ac2 0xa5e1f0834f082a 0x68c27181b1009d 0x742ad85710916) (w 0x10540b58183030a 0xf1c15682a7069e 0x1bec09a8293058e 0x145214bc3e1052e))) (q (q (w 0x57c012840504fa 0xa5c2e383e107f6 0xb1e1ba8442854f 0xba621984ad0881) (w 0x4c40a4864703ad 0x105416a84e6869f 0xd3c2ad83e1054e 0xac415c84410866)) (q (w 0xfec0af840504fe 0x65409882970b8e 0x104417284230336 0x144214bc3e1054e) (w 0x6aa153c3d90bb2 0xac420242b98366 0xdd41be853c869f 0x14ec1bb8592878f)))) (q (q (q (w 0xd9c15586d0887b 0x124e0ed820e8917 0x180a273c37d0a65 0x139c1e3807f0eda) (w 0x14d2273c78104c2 0x139e12f84e706fa 0x160c29ac11f0de1 0x9842b5825d09ce)) (q (w 0x139e0c181aa84bb 0x1c4a2adc0cf0c05 0xe542fa4107820e 0xab400b45718736) (w 0x4ca2e3c36b015e 0x2c22ecc1bb037a 0x1841c2464780c2 0xf1437446f18692))) (q (q (w 0xf261e484f68dd3 0x19021e0c3c10e6d 0xf0c27443c5878a 0xd561e1835489d3) (w 0xc8227bc1150cb1 0x193435243218786 0x19661cd83948c83 0x141a352c2d10ecd)) (q (w 0xc242a6450788a2 0x88c099470d8a32 0x13641ef4713844e 0x136c354835507da) (w 0xf3c36f84cd097e 0x7a4108435588a2 0x190614486408d53 0x14b239bc0250bd9))))) (q (q (q (q (w 0x11441ea876183de 0xfd437d84048edb 0x1fc32085a08df7 0x4143c0825d01f2) (w 0x9417e46418612 0x199c130856a8f4b 0x1ea601281aa8f4f 0xc0c29681ef05fa)) (q (w 0x1eae3d3812103df 0x1c3c2d0828906a9 0xe8c30f8317057a 0x97427b80bb0e8e) (w 0x1e040a485ab026a 0x344320810286ab 0xc6c38785a089ef 0x187c1aa8317057a))) (q (q (w 0x13dc2d380bb0e8e 0x41412e83110b36 0x14b43c081490b56 0x16dc301829a86ab) (w 0x6ac01280210602 0x6b40a4855706aa 0x1e9c090811b0f02 0x15d4130856b0f56)) (q (w 0x97c2ba429b84be 0xd561d1861284bf 0x13de33b81d107cd 0xb9620882e50845) (w 0x17b227cc4f907f5 0x18f42e2461385aa 0x9d4080461f86d2 0x1bea3a3c29b0e1f)))) (q (q (q (w 0x88c10781d107ce 0x6dc0a486770266 0x97c14d87810366 0xd5622883548f4f) (w 0x8c2f6807f0e1d 0x1c3e3c0829b0f4e 0xb4c2d380bb06a9 0x46c2f68557057a)) (q (w 0x1c3c30180ff020a 0x1c3e3d3878104ba 0x14b4081864101fd 0x166c3d385ab0372) (w 0x190614d825f0e1e 0xd6c25f84cd0ed9 0x15142d081110512 0x1d1c034807900fe))) (q (q (w 0x166c32080c50aae 0x6e429685ab0e1e 0x1e0412e84510f4e 0x9842b5825f0536) (w 0x4461288624818b 0xf8a12ec07d0421 0x1c2c12fc2e9028e 0xeac223426183aa)) (q (w 0x564385429b86fa 0x73c09944478e32 0x190621d85ae88a3 0x10c2387c0230481) (w 0x6f422847478652 0xc0c028476d8376 0xdb4154866c8f03 0x65420842a986d2)))))) (q (q (q (q (q (w 0x58c37d441185ca 0x196618b86588f4f 0x844109814708a1 0x140e28187248f57) (w 0x14041c584fd0899 0x11362fb846b0976 0x15a227ec1b70ead 0x13f214bc56d052e)) (q (w 0x72410044fd8302 0x84012866a8403 0x18c631882828adb 0x15e23d6c2270265) (w 0x15422cbc597027a 0x98c2bb47af816a 0x3043d747b1818a 0x14bc01e859c8f5f))) (q (q (w 0x1dc035853c8a5f 0x15dc0b885808a7b 0x45408985168f67 0x1e2606287888f6b) (w 0x1ede05d80c10a8d 0x15ea3dcc0b70a95 0x14de29e853700da 0xe5229ec78308a5)) (q (w 0x15ee19486950552 0xaae15582b50b61 0x16c41f782d30915 0xaac14182e3091e) (w 0xca41ca86950cd6 0xad63be81a28557 0x1282171c21704ed 0x6040c943ef818a)))) (q (q (q (w 0x8f413681aa8917 0x71c10244a18302 0x1e0e20881aa8efb 0xec23ddc347087d) (w 0x1ef607380e30066 0x6a23dfc2670ad5 0x17ca3e0c23d040e 0x1422f9c25302f2)) (q (w 0x11aa0cdc19b032a 0xe9c23f47c38232 0x1f160c0878288ff 0xe9e1d483a7095d) (w 0x754174818503e9 0xdec35541f58d72 0x11fe1d4847e8d57 0x18bc30481490f4d))) (q (q (w 0x68c00381408c13 0x68e12282768283 0x103a205c4e50815 0x1014371440f85a2) (w 0x12860ea84a0880b 0xf9433284fd0c45 0x1d943cc86370942 0x115a0c0c1810f8a)) (q (w 0x44c28344a1818e 0xffe1ff83ea89fb 0xcae21b84ad0655 0x153c1d583090ba1) (w 0x113c204838c895b 0x113e03a84548813 0x31406083a10929 0x1d7c17e4507877e))))) (q (q (q (q (w 0x10c2c946238b6e 0x1b8e01c85248c6f 0x7fe10e813703fd 0x11523afc0f50409) (w 0x4dc22e87a7817a 0x91c3af82490276 0x11a424c856f046a 0x113a09bc0c508a6)) (q (w 0xdec1e7413b80e2 0x92601f845e848f 0x14921bdc5370ac5 0x1ba2227c593007a) (w 0x65420947c5857e 0xe6c34c47c7831a 0x1f2e062846a8f93 0x7322acc43b0ab1))) (q (q (w 0x5fc38041cd8902 0x1c061ba83d08903 0x732236c00108d9 0x1074209405980b2) (w 0x1076144865c839b 0x1cb23e6c0390a59 0x1c0638083ab0e1a 0x1652349c0b70d25)) (q (w 0xf441ea83a10612 0x1d063a0855c8e5b 0x14ca3e7c0430b35 0x1f461a8853700de) (w 0xd4e25d83530715 0xccc16d803f0955 0xa8c1c5838d063a 0x1acc2e88699098e)))) (q (q (q (w 0x144a151c0b70746 0xb6e34c85f706a6 0x15aa18ec3a30d25 0xe8429343538086) (w 0x155c05b85a68d27 0x1f5601c85268fa7 0x1a4a16dc0c105b5 0x10c2af47d78072)) (q (w 0x7041f747d98b0a 0x1f760a384928fb7 0x15da3efc3030929 0x4402647e18182) (w 0x1f96014804a8fc7 0x89611281d104b9 0x30a3f3c1c907dd 0x30e02d845b08e6))) (q (q (w 0x91a239c1350a79 0x74c11f4247860e 0x1b9e0b886e68fd3 0x138a3f5c18d0265) (w 0x4242a547ed837a 0x1fc602185648fdf 0x1652256c4ad0a49 0x5641fa47f18fe2)) (q (w 0x43c28c47f382c6 0xd4c2cd47f58212 0x163c0b885ac86a7 0x1f437c825c8fef) (w 0x4bc09881be8df3 0x1fd43ad851a8ff3 0x1e643d885748eb7 0x1fee08486ac8f63))))))) (q (q (q (q (q (q (w 0x145a3fec7cd0ad5 0x42429847ff8072 0x44c2a34801821a 0x14ea400c8010a66) (w 0xdf428b480386fa 0xf441e988030612 0x201e09384e2900b 0x1ed429881170a31)) (q (w 0x1cf40c8869c8f6b 0x1a761be85388323 0x2012404c3ab0aad 0x6ec099480b8742) (w 0x203e0218594901b 0x14ca408c5bf07a1 0x145a409c10f022e 0x146e409851b021a))) (q (q (w 0x155a40ac2070df5 0x19240bc5450226 0x206607180e9069a 0x206e1d086910d4d) (w 0x49c40ec1bb04ed 0x144c24884fe903f 0x143a27fc06d0a1e 0x5b40a045fb8bf6)) (q (w 0x174c18185fa8283 0x161440d85948bf7 0x20861d085a69037 0x1efc02185730a25) (w 0x1a641cd84fe9047 0x7d227fc377021a 0x94c0bd41f587c2 0x13fe3df84fe82f7)))) (q (q (q (w 0xddc08686c1101d 0x4343df84ff0bf6 0x1b32036c06d06ee 0x13fe1cb8399085e) (w 0x1b64302820d0ef5 0x1b3619483e10df6 0xe6c07b85cd1021 0x13fc36cc3910166)) (q (w 0x1b543bc806905ae 0x1efc2d083290d9a 0x67c044810d00da 0x1b6636c839889ff) (w 0x138c0938345076d 0x19cc27185c5009a 0xb3400f83470d42 0x1a41f886d90b62))) (q (q (w 0x8441078437086a 0x15ca339c3290f7e 0xebc23d80f70086 0xfe4408829309aa) (w 0x15ec155839b041a 0x1efc36c80230d42 0x1d2436942ab8652 0x84c342836d07e2)) (q (w 0xca433982ab00d2 0x9fc1a386d08557 0xf8c3a386d30ce7 0x13fc2d083290556) (w 0x13fe044810d00da 0x7ca3bdc7490709 0x8243bc46738ce6 0x1a82339c673086a))))) (q (q (q (q (w 0xaa2407c1f30696 0x6c1c8819d05da 0x8242bd856d0046 0xca440784350266) (w 0x88c2d0827104d6 0x1b62154c06d09fe 0x1b4c03486890046 0x1a26036863689ff)) (q (w 0x4b41f0856d05c9 0x1a416b86d8901f 0xb5e194880f0ef2 0xaac1f184ff0ef1) (w 0x89c344832905ae 0x43404487bf0552 0x1a43ef86748553 0xaae059814d0426))) (q (q (w 0x19d216bc34103e5 0xb5c21a82090cde 0x19ac366839b0556 0xaae19482d10bb6) (w 0xf8c369848f0c65 0xca4155878b05af 0xd0631d84128557 0xb44335856d0cea)) (q (w 0xaac096878b05ae 0x67c15485a10652 0xaa6036810d0f7e 0xaae3ec86a70fe1) (w 0x17d440884d508f6 0x131438d87f085af 0x17d416b8811099a 0x18ce40380ec89ff)))) (q (q (q (w 0x141e34e85070db5 0x202c34986db0e59 0x133435d466f900a 0x142344c5f508ea) (w 0xb9c27181bb024e 0x206a366c6330762 0x1b6603480431006 0xb436646db8422)) (q (w 0x744099806504b2 0x1b431b83250db6 0x434154831709fe 0xd3c02846cd8112) (w 0xd9427183f90062 0x9f41d84215842a 0xdac01683850c66 0x194c10a820b07e2))) (q (q (w 0x856192822300ca 0x4cc10a842f1029 0x88c139827104d6 0x22418b84ff0d9a) (w 0x43403682a90c6e 0x18ce12c881e842b 0x1b3610983f106d9 0xb5c38dc63309c5)) (q (w 0x1b34149877a85af 0xb5c034836d06d2 0x1b6e36d81d10266 0xc3e187805309c5) (w 0x7cc13f82810032 0xa0418741f3886a 0xda414986a3070a 0x9c40f9820906da)))))) (q (q (q (q (q (w 0x22410a86db04e6 0x43403682a90c6e 0x13fc38d813283e7 0xb5a10ac10d0112) (w 0xc5c3bc813300d2 0x67c36a81d1042a 0x1b415486370112 0x67210ac1f3021a)) (q (w 0x841d882e70336 0x138c01887bd01da 0xc9427f813300ca 0xaa431b8089062e) (w 0x9cc111810d00da 0x19cc10a826b04e2 0x1b431b81f3042a 0x10bc1b283fa8337))) (q (q (w 0x51c36c821283e7 0x171436e4215844e 0x49c0148055055e 0xc5c19284ff09c6) (w 0x84c3bc815d02b2 0x66c10a82270db2 0x1b408680890c6e 0x20841e8419b8552)) (q (w 0x1484373852a842b 0x135423480390a4e 0xb5e086837d042a 0x1a6434e87fb0d69) (w 0xf4a187c5f50d12 0x11d623a84cd0fae 0x163c23a86a70fa9 0x1b5414a82ff0606)))) (q (q (q (w 0xd3c17f4475833e 0x1b9227fc29507f2 0x4cc0be81cd062a 0x18de16a8497051e) (w 0x11d40e081d105ae 0x66c2d08069021a 0x11d63df806d0552 0xc9421a83470de5)) (q (w 0xbfc170830d0506 0x1bca1a3c29509f6 0x8340f983f90f42 0x12a1a3c295068e) (w 0x640dd819d04de 0x7c1868133083e 0xbfc16a82e1004a 0x1c8402742e18602))) (q (q (w 0x6ec319802b0bea 0x74417086a30266 0x67c23a83470daa 0x66c2d0810d0112) (w 0xc363df806d0552 0x10bc1a3c73306d5 0xbfa23ac6af052a 0x11d40a645c58b8a)) (q (w 0x168418682110426 0xc360cd806d033e 0x43404487bf061d 0x19ce1be8214861f) (w 0x1efc26581c105ad 0xdaa344c3e30552 0x59600c8165056e 0x73437285b70629))))) (q (q (q (q (w 0x13fc1f182d502fa 0xac351804a82fb 0x194c3d6817d05c2 0x88c04482090416) (w 0xdaa0bec27104e6 0x1abc14a8325070a 0x22431b83f70d12 0x1b42d0817d0446)) (q (w 0x12a105c19b061a 0x22409981650056 0x9cc138817d0416 0x1b418682230b42) (w 0x30429041658336 0x5f607b80390a4e 0xc0431e836509e5 0x4bc105c2d50dca))) (q (q (w 0xc362fa85d085c3 0xc5403282eb01da 0x1b9431183030c7a 0x9d413682d50f7e) (w 0xa5400a840302d2 0xb841068497051e 0x66c154810d0112 0x16840b28227025e)) (q (w 0x11b402f401580da 0x22c01f805703ca 0x172c26a8471011e 0x12c005850707aa) (w 0x7418680d9024e 0x18ec14184130662 0x1b942e085b70606 0x1a416a8015037a)))) (q (q (q (w 0x66c154810d0112 0x2e3df8165025a 0xe14377842f06d1 0xa3c372863d0c76) (w 0x49c1864015892e 0xc0c31d84130c86 0x56416a80150dca 0x2c108821302ba)) (q (w 0x66c154810d0112 0x16840b28227025a 0x1b82005c06d0f7e 0x1f4a00ac12f04be) (w 0xc0c02585cb024e 0xbfc00f816706de 0x7cc27d83f906ce 0xb5c0de810d052a))) (q (q (w 0x9a02fc0690382 0x172c1b380b305f2 0x4c28383250e92 0x14402583030616) (w 0xf8c18781270052 0x83416b81bd00be 0xaa4086808900d2 0x1b43df85a10336)) (q (w 0x7040cf812d030e 0x4e0b2800b002a 0x1814141830b0951 0x11d41fb83e30d12) (w 0x168400580150026 0x2e036819b02ca 0x1254025820b0ec1 0x2cc06a801b0bea))))))))) (q (q (q (q (q (q (q (q (w 0x4bc0ae826f04aa 0x1b5422386250cfe 0x84403485a103ea 0x7540bd87130e16) (w 0x4442f981328027 0x89c130401583aa 0x4c00ac111002a 0x1efc0cf800b03aa)) (q (w 0xe4a005c06d021a 0x1f5c1e840138196 0x17e2ea85ae804f 0xd1a045c5d50b39) (w 0xbec38340d9852a 0x1c7c39985df069e 0xe543394165852a 0x2cc30782ff06ca))) (q (q (w 0x144c2fb83030736 0xdf43e785d30d32 0x1efc2d0810d00d2 0xcf42e2416780da) (w 0x1f3c357829506d6 0x59c03685a10112 0x2c0cf815a82f7 0x1f720b3c17b02ce)) (q (w 0x73c088417b825e 0x85c021808a8223 0x3dc2fa86908117 0x18cc38280b301aa) (w 0x61e08880690266 0x83409982530c49 0x61c1f381110df6 0x18920c3c4e30f7e)))) (q (q (q (w 0x61e0c3826b0412 0x1b320cdc7050265 0x8c20a86970e62 0x73c0c2819b01aa) (w 0x107a0f2c2110426 0x1a040ce80d50796 0x94c0dd81790056 0x73c0f284e30266)) (q (w 0x16840c3808b0422 0x1b400581670f7e 0xf9a044c089021a 0x2242d081650e46) (w 0x902044c00b00da 0x1a428980b302f2 0x534109408b84a6 0x1b54228808b030f))) (q (q (w 0x22c10b805e8117 0x4343df819f0112 0x9da005c1670016 0x15c4044c255024e) (w 0xbfc2968365037a 0x144c18180b30072 0x89c03485d30d32 0x14b400f804e8117)) (q (w 0x174c181803905fa 0x22c109815d02b2 0x2c11385a10f9e 0x59c036810d0f7e) (w 0x1b614a836a8017 0x1122005c37d0015 0x1d8c2c4408b88d6 0x2e005856a82cf))))) (q (q (q (q (w 0x20020cec3630d05 0x15120f2c13304ae 0x1d5413b41f38016 0x8942024209824a) (w 0x108c09986e504fa 0x138a105c3e10c76 0x1f24076425f8bf6 0x4a403082570052)) (q (w 0x17ec41142618266 0x84403482a98f7e 0x4cc11281d10b42 0x1f340f987bf04c2) (w 0xb5e3c085d284c3 0x6ec01582e18f7e 0x7cc3e6812904c2 0x6640ca82768057))) (q (q (w 0x6661f086ef0416 0x83a105c10f0a59 0x8240e881b108e6 0x4ca130c7f70266) (w 0xbe62d082eb844a 0x155c319819904c1 0xac08281090416 0x97a015c1f30f7e)) (q (w 0x4943f241998f7e 0x98612d827684bf 0x3c0de825f0252 0x1a4096812f0332) (w 0x96a0ccc07d0b42 0x6f413b804b0052 0x414087852d001e 0x4b40a382130332)))) (q (q (q (w 0xae0f9802b025e 0xc0c3b0868b004d 0x1a5c23585d3099a 0x1fe40c684930822) (w 0x144a013c19f037e 0x11c05980a700d2 0x4ca023c0ed01ce 0x1a641cd804700c2)) (q (w 0x5ec13b80270c66 0x15140bd8755024a 0x9e3df800b0056 0x127423e81410255) (w 0x110c0ab82210936 0x12342c7805f0c82 0x77c23584f508a6 0x1d5413b81b1008f))) (q (q (w 0x2c1f48545024a 0xac0bd81fb0f7e 0x5ec29686330266 0x9e013810f0056) (w 0xfa400581fb008d 0x6c40bd81330f7e 0x1f3409482770376 0x11e015800b0a8a)) (q (w 0x1682095c1090aad 0x1aa412e80690552 0x65c16b414183d2 0x4a43df814104b6) (w 0x11c095826d0f9a 0x9c023c00b0a8a 0x6c43fb853c804f 0xf9c37d813504ee)))))) (q (q (q (q (q (w 0x5ec3aa812502f6 0x1efc005802b0a8a 0x171a013c047004e 0xdd42d0402b80fa) (w 0x2ac03081da808f 0x506023807d04ba 0x76c00b81eb0159 0x1f412e836b0526)) (q (w 0x2ac1a18066815b 0x11c03e825d06d2 0x49400b86f880cf 0xc940a3802b0526) (w 0x1f41b4821306d6 0xdbc1ba87ff0dc6 0x18cc1ba82f88333 0x6fc00784e0837f))) (q (q (w 0x4a403381290052 0xdbc005819903e6 0x2b43714199804e 0x5ec1b787ff06ea) (w 0x4a41b78140815b 0x2b42a2812900ce 0x2c013836f0332 0x2b603e815a804f)) (q (w 0x11a0a0c07d030d 0x74409940ad815a 0x1f920bdc6d502b7 0x4a40bd800f037a) (w 0xb820c3c19f0c66 0x6ec13b81970256 0x1f34094818702f6 0x5ee0f9819f004e)))) (q (q (q (w 0x4bc09681bd04c1 0x16841ba817a832f 0x67c0c381970282 0x1f340f98129004e) (w 0x5ee0a684928283 0xb9400e802101c5 0xb920c3c25700c2 0x5ec00781bd0c86)) (q (w 0xf940948633030e 0x1f642b9823a830f 0x18ec23486e50086 0x1044377845302d6) (w 0x70409881e904ee 0x61c0cb86d502f6 0x7cc094814107ca 0x1f3401387bf033e))) (q (q (w 0x16b432083ba82f7 0x6662d581878b5e 0x13b40cf86d50382 0x127c11041bf8d66) (w 0x61c392847f03c2 0xd6c14385af00be 0x84412e80690b42 0x17dc261850103f6)) (q (w 0x76c23586b309da 0x9dc12280ad0b56 0x4bc0a9849302b2 0x1efc0cf8125037e) (w 0x7cc013817b0016 0x13b40c340ad8282 0x7040a9c5ab0d66 0x1f3409481970daa))))) (q (q (q (q (w 0x67c0f98141015a 0x15ac013817b0f7e 0x9c1148544804f 0x1a9c2a8400b8016) (w 0x202434c40278d5a 0x155c15185a6815b 0x75431241418b5e 0x7540fa801482b3)) (q (w 0x5ee0648680802b 0x58c1fa418782f2 0x6340bd41bf828e 0x44412a82770266) (w 0x9dc38183e7037e 0x5ee1148255024a 0x4440cd80d50281 0x2c0f9801502f6))) (q (q (w 0x36429241418f7e 0x36610a84e306ea 0xc0c09481bb00a1 0x17d401c85d101b2) (w 0x1a04106801b01aa 0x4cc12981790c4a 0xf9c23586fb099a 0x540bd81410222)) (q (w 0x3663df800b03e6 0x16841ba85fb0f9d 0x4b43d5806900fa 0x8a400587bf01b2) (w 0x12b42c940d983e6 0x50623584cd0e02 0x9da0c6c0470159 0x1c0a0cdc255024a)))) (q (q (q (w 0x94c13b41bf84aa 0x1b540e781330eda 0x76e0948229039f 0x14e2e9830300a5) (w 0x66c029836f00cd 0x4a40ed81bd001e 0x2c0f982290f9a 0x14e06c819f0f7e)) (q (w 0x12a033c2531039 0x66c33f87f50036 0x1c6422383e302ba 0x1c2c088801505d2) (w 0x56082822903aa 0xb1a06cc20b00a5 0x1f40b485a107fa 0x1eac0a381bd001e))) (q (q (w 0x11ac08884f50266 0x4243df817b0ab2 0x364033819f002a 0x7cc1148053020a) (w 0x4140e740158016 0x155a033c19f0016 0x5403381bd0336 0x8a4029810901b2)) (q (w 0x2e2b5800b03e6 0x562fa83c70d31 0x1d82029c3ab0e19 0x153a033c30305fe) (w 0x2a06cc53106ee 0x8c0c841118ede 0x7440a386030266 0x51e03f82110426))))))) (q (q (q (q (q (q (w 0x5ee181872f0ec1 0x8520c8c0c50b1d 0x15120bdc3d502f6 0xf1c0bd852d022e) (w 0x1334005811b0c56 0x16fc056417b88d6 0x5ee0c8817b0f6a 0x520e7c12109a5)) (q (w 0x3441954015902e 0x1bec08080ff041a 0x1ca20a3c3e1028e 0x12fc2c2835b050a) (w 0xf441aa84cd057e 0x152c2c685890226 0xf1c00a80c50a72 0x1a403f80b30b42))) (q (q (w 0x19f408080ff0bea 0x4840e78197028e 0x1a620a3c17b0016 0x64400a41db902e) (w 0x53433e821300fe 0x67c0e78197028e 0x51e005817b0242 0x53600581cf02f5)) (q (w 0x16442a586510b11 0x2cc00a80c50a72 0x168433e80ff0bea 0x5340a3862b0242) (w 0x14d40bd800b0242 0x51e13980158016 0xf1c2c780c50159 0x8a408880ad8f6a)))) (q (q (q (w 0x51c005862b002a 0x14415980188223 0x1c4c0dd80198096 0x89c11480ff0036) (w 0x2c0888121002a 0x152c21d829a802b 0x19a406285390b22 0x13042274111818a)) (q (w 0x18620a3c78f0a5e 0x7ec3e8414d836a 0x65e062823682f7 0x8d20dac0c50471) (w 0x31413441e9818a 0x7d61e182f683e7 0x1aaa083c265020d 0x3142b7420b877a))) (q (q (w 0x8d61df84948443 0x141211bc3b90639 0x99c3af4239818a 0x94e08f860c8477) (w 0x7fa100c0c50401 0xef412341ff84c6 0x96e1e1879e848f 0x119211bc109046d)) (q (w 0x9cc0ea821101f2 0x986169844484bf 0x4842cd803d0a59 0x187410a42658016) (w 0x13e41fd8261050a 0x40c1f38069041a 0x9bc11f8241030a 0x47c1e381050b42))))) (q (q (q (q (w 0x836005801504be 0x51a10ac26104c9 0x85403485f50e6e 0x46c090826f0482) (w 0x83408f83c7020a 0x40c005801504be 0x2c00a80cf0016 0x5423c800a828f)) (q (w 0x156c0054147828e 0x161a005c147002a 0x4941e3401586ea 0x4143b081410ba6) (w 0x1d6c0c8818c8283 0x42e085856a828f 0xa2a0a0c5fb0281 0x1d0c1f582a10966))) (q (q (w 0xf64153803b006a 0x16b42d5852d0b1e 0x144c28784dd0b5e 0xcd409a83fe831b) (w 0x7040e28427041e 0x112c20c841b07b2 0x16b40cc858f0a06 0x13742d585af0c82)) (q (w 0x1acc287850109da 0x716122819108d6 0x13a41c6828d0b09 0x16242a58167016e) (w 0x1a403f810a841b 0x14b410885a70a8a 0x6e40e881ed044a 0x42e2c783e30c7e)))) (q (q (q (w 0x1c7c2d2815f02c9 0x92c05a819682cb 0x8961b78614842b 0x97e122816b03d1) (w 0x1d92005c00b0ae9 0x99623c826182fe 0x18d2134c26d0c69 0x69411e42738372)) (q (w 0x5d40994287841e 0x9c4113826b0f82 0x114414342238446 0x9a413b81b3036e) (w 0x2c111800b04c2 0x51c03c80ac8447 0x51e269856a815b 0x88c113c19102a5))) (q (q (w 0x434409851684c3 0xa1e0c1841084d3 0x7041f2800b04c2 0x43c03385d284c3) (w 0xdd41ad852d050a 0x6440a385f70986 0x9841088069015a 0x2c0dc82750b42)) (q (w 0xa1c11340ad8446 0x6320a3c3e50382 0x4d40d282e50322 0x83c034856b04d2) (w 0x18ac0a3821104ba 0x88c1f280ad06a2 0x2c0dc81b304ea 0x130c0c885f6815b)))))) (q (q (q (q (q (w 0x1a418b837506b2 0x18fc0e884cb086e 0x2b400582230b42 0x119c085414787c6) (w 0x51c2c780c50bee 0x42e056800b0446 0x51e0db81b302b5 0x1e603c84d30f69)) (q (w 0x39c0adc01b01d9 0xf3c1cd80790eb6 0x10d403381f70ba6 0xd641ad8317050a) (w 0x1a42fb84c30c1e 0x8440dc82750322 0x88c05681470266 0xdd400581b70366))) (q (q (w 0x1b943b040798b42 0x16fc2e941a58606 0x1b920fbc58f018a 0x7da113c2d50682) (w 0x51c12e81a50a36 0x2b408580790c56 0x88c00582750372 0x139c062815280f3)) (q (w 0x2c03c81c10b1e 0x4140a040ad8446 0x1684085c19106ea 0xd44082818c8283) (w 0x163c06282230282 0x50403f856b09ce 0x88c03c82770016 0x83c09a821100d2)))) (q (q (q (w 0x1664289407f815a 0x49c090856b0322 0x2b4108806900fe 0x1e413b81050446) (w 0x6b40a1865480ff 0x2c03c807f03a2 0x9dc111810a815b 0x2b4108806900f2)) (q (w 0x7bc0fb410b8b42 0x88c056810b04ba 0x1e413b81050016 0x7440a68132815b) (w 0x84409480828217 0x4840d681430216 0x1e413b807f015a 0x8342c640838016))) (q (q (w 0x131423580c50ad6 0x10dc1b28811099a 0x60c2b683e30bea 0x42c10880830356) (w 0x48409481ad0286 0x41403f80ad024e 0x88c005807904ee 0x6440f785d280f3)) (q (w 0x9b42d083750446 0x1d5203fc00b00f2 0x1d6c0d680838286 0x9b4137866700fe) (w 0x71203fc00b00f2 0x88c03c826d09ce 0x88c0c840ad8016 0x5062b681aa8217))))) (q (q (q (q (w 0xac29f85090a65 0x42c2e9836f06fa 0x50c0f7826f0c56 0x1fc0568141035a) (w 0xae005807904da 0x146c03e80830425 0x1fc315802b0eb6 0xae03c826f0016)) (q (w 0x6ac2e9801d0f01 0x168413783750322 0x88c03c826d0056 0xbac00c407d8016) (w 0x2b40a681ab003a 0x9bc03e81ad0286 0xac005807904da 0x152c3d782388033))) (q (q (w 0x4402882090e2a 0x190c0108025003a 0x5340f281ab02d6 0x424137826d048a) (w 0x199c0d681430ad6 0x1e4136826f0446 0x4600c802b0016 0x83c31784f70c7d)) (q (w 0x4400581490c12 0x194c27383e28023 0x17a00cc1ad040e 0x85c11181910b7e) (w 0x2a015c0110452 0xac00882710032 0x44138800b0c5e 0xbf40ca863a8017)))) (q (q (q (w 0x60c16a81ab0826 0xc5c1cd84ce8023 0x38a00cc399072e 0x193c053402b8246) (w 0xe8c2a9405f8156 0x1f60c1878280f3 0xec203fc2bd0d91 0x8542c24083891e)) (q (w 0xdea056c5610a9a 0x173c100410b82f6 0x50e3ba85b08283 0x15da02ec05d0119) (w 0x51e2c08549094a 0x15a20a4c17f0e95 0x5362b285610642 0x54e08c80c10715))) (q (q (w 0x5ee2d387c50ad5 0x46406287db0899 0x137c2cf8768831b 0xec20cac6b3062e) (w 0x1a7a0d2c27d04fe 0x46411880c5032a 0xf841768082832b 0xbcc37440838c5a)) (q (w 0x92c05d818c838b 0x151403486c6831b 0x65433083690466 0xc8412d8583062e) (w 0x31435984c7057e 0x46400585ad0232 0x6540bd85ac832b 0x31435984c70b36)))))))) (q (q (q (q (q (q (q (w 0x5ee2d3839b0232 0xc5c1c580b308ad 0x31435984c70da2 0xc5c0a9856b0232) (w 0x6941d9839b0da2 0x5ec04186b3098e 0x20e2d38119018a 0x131c2cd81c50ad5)) (q (w 0x17dc30783cf0d66 0x94c2d38119018a 0xe6c0d2836f070a 0x150a041c083068a) (w 0x17dc190860f0d76 0x181c323417b8232 0x75436b419583ae 0x4f428f41c58d72))) (q (q (w 0x4642e841d18a52 0x96c01b80c283ab 0xf4c26684c50712 0xde08c82bf0612) (w 0x3f2061c37904f5 0x95424040c7818e 0x66a0f2c58f01fb 0x1e740f7c22d0fda)) (q (w 0x7bc1c241f78aea 0x8fc21781f7068a 0x5ea0f7c57504aa 0x66a0bdc105024a) (w 0x7440c822d0fe6 0x32411f81d30482 0xc5c2cd817b04aa 0xe6c0f7848f0da6)))) (q (q (q (w 0x56425084eb0192 0x9040bc813304aa 0x954064823f03a6 0x20c0d281e50b1e) (w 0x15e20acc5a70766 0x70402185970476 0x118c1c580b3047e 0x15d4359850f098e)) (q (w 0x3f40e28797029a 0xe6c2c782550942 0x1b4c18b83b30106 0x4640ac83e3091e) (w 0x20c2c7414d8b4e 0xcfc1a286d08107 0x20c0df814c82b3 0x4f42c140838766))) (q (q (w 0x46434d414d8b56 0x3de08c80f682f7 0xf420dfc11907a9 0x4641c641c58232) (w 0x7be08c838a83cb 0xf4a0fbc1190711 0x4641e742078232 0x83e08c835a841b)) (q (w 0xd62108c11906b9 0x4641c742138232 0x8a608c83568447 0x1b12119c1190d31) (w 0x46422942538232 0x98608c850e84bb 0x17da134c1190d65 0x464288426f8232))))) (q (q (q (q (w 0x88608c822084f7 0x134213ec1190a25 0x4643e542878232 0xa4e08c85d2851b) (w 0x41a14dc119054d 0x4641f741078232 0xa9e08c84088547 0x14f209bc119026d)) (q (w 0x46416d42a98232 0x8e608c8238858f 0x1f9a16bc1191021 0x46401342db8232) (w 0x5f608c817c804f 0x22a170c1190cdd 0x46435f408b8232 0x76e08c81da85cb))) (q (q (w 0x17e2005c1190015 0x46400c42eb8232 0x46625d826e8033 0x157217bc4c3041d) (w 0x15d2085c5370216 0x11dc10842f9835a 0x3dc35387b885f7 0xc3601480e48617)) (q (w 0xc3e182839f040d 0x16e19a805b0955 0x15e19d80570955 0xc76137860f0419) (w 0x16cc058432b86ea 0x33c39f433181ca 0x7ac04e8064866b 0x7407580e90692)))) (q (q (q (w 0x1960648241047e 0x5ea04ec1710441 0x79c38840eb8632 0x9c185858883cf) (w 0x6361d2818c804f 0x712083c0b7020d 0x954120430b8742 0x5d60ba82b88677)) (q (w 0x1d6215cc4e504f5 0x17a417e82ff058a 0xcf61d081d4858b 0x160418c82bf0445) (w 0x12ba18cc57d0af2 0xc021a0c37106e6 0xeac0ea4345804a 0xbde17b826e868f))) (q (q (w 0x936126824f08b9 0x1032127c4c304dd 0x3042c742b98572 0x61437e43498b4e) (w 0x1b3c12e4335866a 0xd4621d8428869f 0xc8a110c1c90441 0xc8e10782110666)) (q (w 0x19b2189c1230625 0xade05380ab056e 0x145a199c12900a9 0x1964109435586ee) (w 0xd5e13084910466 0xb1a167c2cf0825 0xa540a442c78742 0x16841bb879a86b3)))))) (q (q (q (q (q (w 0x41408f853f06b2 0x7ec06285890f32 0xbf41818301050a 0xd6e068876686b3) (w 0x16840b380150dbd 0x134c010874b09f6 0x7ec07f810100d2 0xbf41818301050a)) (q (w 0x83a1aec0c506b6 0x16821b8c37700de 0x14e425f83710c3e 0x133426281ef062e) (w 0x3e40628303040e 0x59c09083590166 0x41417e811b06b6 0xc04142835d023e))) (q (q (w 0x7f408840f9818a 0x16342c883d907da 0x162c26d8769018a 0xdc42d0829507c6) (w 0x59c10384cd097e 0xbf4181811b06b6 0xd7408f8539020a 0x15ac18081fb050a)) (q (w 0x40c1b28183018a 0x168414a80f90e96 0x81c26684bf06e2 0x46c08f81670a72) (w 0x7ec062835d020a 0xbf41818301050a 0x21207cc56b06b6 0x1e6408f817f0ee2)))) (q (q (q (w 0xc04313856b03f6 0x1c9a07cc0f90ad6 0x15ac07c87a904ea 0x160a07cc7930b36) (w 0x3e607c81118016 0x3bc0fdc00b0f2d 0x179c18040f981f2 0x17a417f41fd8506)) (q (w 0xd6e1ba81c486b3 0x9da1aec375037d 0xdce09481bd045a 0x5f21bbc2630be1) (w 0x3bc155417d84ce 0xaae06282ea84cf 0xda0acc27f02b1 0x1bd421a40378076))) (q (q (w 0xdee03087ea85d7 0xe162db873505f9 0x366149834701b1 0x14e14980530465) (w 0xd1e299873b0ac9 0xe2629f806b0af9 0x1d5a06bc15b01ad 0x16120adc75102c6)) (q (w 0x58e2b085950182 0x16215dc2bb0bd5 0x814101805983c2 0xe2e0db860083c3) (w 0x39a1c6c00b0c21 0xcb41cc40d781ae 0x48c351432d872e 0xe9a027c051009e))))) (q (q (q (q (w 0xe3e0e281bf060e 0x2a208cc11904b5 0x152a054c0af03e2 0x1ebc2c480b70f6e) (w 0x2de0b88238815f 0x20a0f8c7e10af9 0x1cc3be43938cd6 0xe5e18b81f680e7)) (q (w 0x5560ab815507d5 0x55e192837f06d1 0x15a1bbc17106ed 0x9443f44057854a) (w 0xe8e1288752854b 0x8421d3c3a10655 0x1cac1754211849e 0x3ee03d80fa85d7))) (q (q (w 0xc940fec29503f9 0xf428e43ab8de6 0x1ec40fd80f90242 0x197a1d9c5750016) (w 0x6041d943b987c2 0x86402e41818322 0x13f420d845d0c9a 0x2cc05c8455049a)) (q (w 0x16b40fa825b0012 0x46c2fa818101f2 0x1354238838703f6 0xc2c26684c50972) (w 0x2c0c88799020a 0x1e64090852c80bb 0x8660fd800b0322 0x864184805d0b05)))) (q (q (q (w 0x1761be800b01f2 0xde28c80370aa9 0x7cc326821b011d 0x2405980b90002) (w 0x3bc07c81f504b6 0xdc006819f0b5a 0x135423880c50242 0x81c26684c50972)) (q (w 0x46c2fa80f90612 0x1e64082838703f6 0x86402e837d0016 0xecc07c80c5006e) (w 0x17d409081050302 0x2c0c887990236 0x47c2a2838703f6 0x7ec00581910f32))) (q (q (w 0xde09080fe801b 0x31407b80350f4d 0x17613686f6806b 0x83a05cc2f50525) (w 0x80a062c28906ea 0xcfc21a4181843e 0x92c15141f38696 0xe741cf862083eb)) (q (w 0x8662f48630841f 0xbfa09bc171026d 0x10dc2d7421b8c7a 0x191c1598016849b) (w 0xebc009412f825e 0x6841a7401385a6 0x96e13182210392 0x16ba131c4250e21))))))) (q (q (q (q (q (q (w 0x74c2d742898652 0xa8e21985ae83a7 0x16ba159c4310b5d 0xf842d742f5886a) (w 0xd3e212843e8653 0x16ba1cec42507cd 0x10940ec439f885e 0xcbe212832e83b3)) (q (w 0x16ba192c3250b5d 0x10940ee4327864e 0xece21283e483bb 0x1a1a1ddc6d30b5d) (w 0x123c2d743bd884a 0xf0e2d885ae877f 0x16ba1e5c77f0b5d 0x14542d741ed83da))) (q (q (w 0xf4621286fe879f 0x16ba1e9c4250c89 0x1d1c2d742e985d2 0xf863b485ae87ab) (w 0x16ba1f2c56d0b5d 0x15ec2d743e78d0a 0xfbe39e85ae87db 0x6620b2c42502c9)) (q (w 0x20c2d74199884a 0xfd62f085ae8107 0x16ba0a1c1430b5d 0x10943c8418d831a) (w 0x79e21281e687ef 0x1eea19ac4250669 0x109419643f9884a 0xe4e1c985ae865b)))) (q (q (q (w 0x16ba152c2a50b5d 0xee42d743a38746 0xbae17585ae8773 0x16ba1d5c3ab0b5d) (w 0x7cc2d7415782ae 0x341d2811883e7 0x92c15381b4801b 0xee205dc0bb074a)) (q (w 0xf64205411985b6 0xa6c2c542a784f6 0x72404e43b98b1a 0xb9608982e487f7) (w 0xf021fec0cf01f5 0x37402543ff849e 0xa041a682b6880b 0x10260848550856f))) (q (q (w 0x102e07980f104b5 0x8fc07381eb03b1 0x3940d28016881b 0x5dc09980610c8e) (w 0x93c1094411803a 0x7c01180e4849f 0xc3220fc3010833 0x3e410841238246)) (q (w 0x1ff42ba430d85e2 0x109e0058086884b 0x1882217c10f0a4d 0xe841d48589006a) (w 0xa4c19c869308ce 0x39201ac1d504de 0xd9424b40e5824a 0x17742134339884e))))) (q (q (q (q (w 0xd140d7443185a6 0x10ce1a2874a835f 0x94347877702a1 0x2c17f863d0602) (w 0xd941de8339073a 0xce6218842706c2 0x9e0be8123004d 0x10240f7825b02cd)) (q (w 0x4142c1841f015e 0xed417880f9004e 0x15d413784670976 0xbc407c8081035e) (w 0xd0c2b5831700d2 0xd841b283bd067e 0x2c21383390862 0x10241e28556804f))) (q (q (w 0x9bc25d8105083e 0xf42057c2f101f2 0x3e413e80b3004a 0x9c057830105e2) (w 0x1a41de8343067e 0xd941b0800b062e 0x9e2b584270862 0xe401f81d103c1)) (q (w 0x3e40a485750d1a 0x9f424c823105e2 0x2be17880f904ba 0xac438f839f0485) (w 0xbfc18083ab004a 0x1a41ac80af076a 0x9c192856b06c2 0x2be005842706ca)))) (q (q (q (w 0x119c0be84330ae9 0x48e17880f904de 0x3e40fe829d0069 0xc0c2f4812305e2) (w 0x1a405782ff064a 0xd94013856b0862 0x18fa01ac00b084e 0xd1420c81ab00c2)) (q (w 0x17a43ad84250602 0x109c1b28027064a 0x2c01a81050102 0x7c3f18282806b) (w 0xbfa057c5ff0592 0xd62138365006a 0x149a091c2c90761 0xc020a9c52102a6))) (q (q (w 0xc9421880350246 0x9e2138365004e 0x1ca201ac5e9015d 0x186c11440af86ca) (w 0xf1c1274123837e 0xc5c03482f101f2 0x128c2a241678b42 0x170c1f182a30872)) (q (w 0x1e40fb417d84c2 0x70410284f1027a 0x118c13784bb02fa 0x1d2c2ba858304c2) (w 0x75203cc2f101f2 0x1e428583030bea 0x8c01280ff0236 0xc5c03482f101f2)))))) (q (q (q (q (q (w 0xd941de82bd0016 0x9c0b382d306c2 0x3fc090821a80f3 0xd9401380790046) (w 0x185a03cc2d502ce 0xc0401380790046 0xd9410885a080f3 0xbc407c8079050a)) (q (w 0x21203cc31700d2 0x1e4082800b015e 0x41439440af804e 0x484142830c8243) (w 0x1ec2d0831700d2 0x9e03c8027015e 0x4f401c829b0a55 0x1e62b585bb0b06))) (q (q (w 0xf4c0ec812f0f49 0x20409286250482 0x1e2057c2550192 0x3e401386f30b72) (w 0x160a03cc76f05e2 0x4d41dc81e90392 0x104412281b7035a 0x188c305828501d2)) (q (w 0x740128177068a 0x1d2c3b5812502d6 0x15d43b780af0102 0x3e412e846900f2) (w 0x1e601386f305e2 0x6b4025815d0411 0x182c00e81250372 0x1e41f0412182ee)))) (q (q (q (w 0x1d2c0c183e30242 0x9c00586f30292 0xd8c1bf85e480f3 0x16dc00980788243) (w 0x484379874b004a 0xe62009c0270016 0x1ce203cc2d30196 0xbac071412f804e)) (q (w 0x59e092800b01ca 0x168c2c580c104b5 0x163a0bbc5670afe 0x160c09e82050392) (w 0x2c130846302ee 0x9041bd802a82ef 0xdcc1e982770052 0x5dc12a80af0192))) (q (q (w 0x3e42ba812500d2 0x1e4379801305e2 0x2c0438081004e 0xeec1a580e880f3) (w 0x9041f1801d0566 0x2be12a80c90e06 0x184220819505e9 0x3a4071834d0122)) (q (w 0xb400e822681f3 0xc5404b871682ef 0x4b43e381cd0412 0x49433a8021044e) (w 0x2440b48132825b 0x95c31c826b04da 0x5dc09680f902ce 0x100c05783e107c6))))) (q (q (q (w 0x4c3798151024a 0x1e4013800b025e 0x4e00580870102 0x8c19d807907c1) (w 0x4c16a83e3004a 0x2c04380270de6 0x2c04080870242 0x1cac33c82f48027)) (q (w 0x1e6005808301ae 0xb9c0de86eb01ad 0xbc319804d0096 0x1082025c0c90196) (w 0x2be06b82ef04b2 0x1054057839b0419 0xe341d9826f0c1e 0x1cca07cc7610622))) (q (q (w 0x8417682cf073a 0x15d40a286768243 0x95c12c813309c6 0x3e409080d7015e) (w 0x8c017836f00f2 0xc4406480210196 0x17241bf81250096 0xdbc3b0831c8097)) (w 0x9541c680e50736 0x1724017812501c6 0xf3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910801926),(5,183),(6,481935193209544730),(8,15772278959),(9,113810057961623),(10,117660227149882),(12,66196141802109452939427862),(19,14161666199),(21,56825306493165181198278796),(26,7822351841238105399441),(27,10671571089),(35,1753177),(37,2419923531772538173947469817168146468409868424),(39,62871485216827957417484428),(41,7600761199080948351008),(43,28110514020868485755772934),(44,4206118888923669422086),(45,3431468238265322266630),(46,70124671235663605653512337),(47,55616786528941771532173456),(50,990911227651121309),(51,13288734801),(54,1040450275608486038),(57,93694961032858202682998803),(60,4401815260474814783945269029535888),(62,15772434607),(63,113812741693515),(65,995415378846400626),(68,842274297200484497),(69,57180510732344),(78,481917599077490714),(84,7969808679346279465096),(86,94908277736063161128828978),(91,481918149437284378),(92,396360202683138080),(93,114860719424477891580616733),(97,34457669766817254566592530),(98,1540287703248658454),(99,968376734893449369),(107,544759510679549847462653173908),(108,7895909108657810817056),(117,4243165518152533000218),(123,10551816850933027127318),(125,118208171557017),(126,12550791325),(131,10551947467966604615705),(133,963870386419859479),(136,54),(140,71032914996212449377968154),(145,26599578134329821912891414),(149,10469253151),(155,3947868974391784497183),(156,1612345298024587305),(157,213858702843927),(160,13909362977973501091862),(161,69823546729544850863652978),(163,777497073694674804761036185626),(164,126456388042927),(165,1040455772025569454),(166,126456051392551),(167,1058470169796755610),(169,856720400505489511869548060688),(170,1612345298024603689),(171,968391028141899890),(172,1035949424760234190),(173,1040455770481967273),(177,8043708259925788049435),(178,1040455773166624883),(183,32340684347767820887670790),(186,12550791341),(189,414381199000584218),(192,11437260579115939078166),(195,12550774941),(198,62678270173213),(199,102816082665626),(200,1523775),(201,11745444009),(203,1414163272303001626),(204,1666460520423514162),(205,842274297200484505),(206,119310837670039),(209,101166882226237),(210,14832845001),(218,1414163272302936090),(223,193519952724000),(226,193520221224992),(231,10671595665),(233,102816485367922),(234,50582904094752),(236,100067639189619),(237,702645110928244798),(238,102266796662899),(242,1558296054712582170),(243,6936818046562150465651),(246,1017933926738862194),(248,8043618185727237677083),(249,121510330515570),(250,32438948700186),(253,1294399),(255,1396146124410445865),(256,11437499272096421175318),(259,193520221159456),(261,193519348686880),(262,193520221225040),(263,213311497658440),(264,391858252256100374),(265,1540279456911474710),(266,1414162721943052317),(268,968390482010407057),(272,517946396431958042),(273,1558295504352788506),(274,118207567044691),(279,101717040799896),(281,50583440965664),(282,27808245609429035710103574),(283,3357703772269288071190),(284,32989308600346),(285,93693780387187691532574747),(291,193520221151305),(292,222654258995218),(294,124258908258418),(297,279253966913945622),(301,4243016879570935824406),(302,3539006),(303,1414234198319259698),(304,3440702),(305,6936818044912748806259),(306,12550791327),(307,708167596529302768272017711126),(308,3407934),(311,3506238),(313,12550791313),(316,12027736546106740891654),(317,3473470),(318,279240771163602966),(323,486432744180809757),(324,120410953375858),(326,3383355),(329,48383880839200),(331,1040418382992457758),(333,4243233078742872473638),(338,102816485163122),(339,4243237584543737692202),(340,279249568330498086),(341,409860003831472150),(343,118211527385238),(346,50179614501320403205255507223513284614),(347,8154420248466060157078),(348,481939041164967978),(349,39216931939441972540383522010923368584),(353,3911061066183835009030),(354,1040451924674601105),(355,3357699268671539773471),(357,1058466873409683661),(363,193524247789600),(365,517946946456313882),(368,12987489725870190493728),(369,103365905481785),(370,48382672609305),(372,124256894992498),(378,134154512908402),(379,396364600662540310),(380,11812519982),(381,1292580927314640918),(389,193520154116128),(391,1585317101915709472),(392,14027440272),(393,65289410557456870878118033),(396,7018293144695921571928420030791706),(400,3948017612972844769342),(401,846853145309220564801958363154),(402,118211795902578),(403,120410819158130),(404,129208120270962),(405,50583374004286),(406,986405979695562867),(407,119860996235379),(408,4239479217460481894408915371786376),(409,7674638252319962136712),(410,8670811987840037240947),(413,102815746990234),(414,50033148280864),(416,224306345467980),(418,13893157035),(419,8043492068445533765662),(420,119859249930267),(423,16443408499),(424,203417369460786),(425,13825720367),(426,684626314170916880),(427,66194370617440249982484502),(429,193520221216800),(430,193519885615136),(431,119311441748175),(440,1540278906014588953),(441,103365435662481),(443,91277847448039477437923375),(450,130306356666570),(452,8043600154838469697559),(453,927838841360072848),(454,12483543103),(455,1837662167919878176),(457,8154429267762761384050),(459,1558361475721683018),(462,15705333875),(465,102816485294194),(467,50033618190398),(471,121510733349021),(473,15436898419),(476,579425458482892557694504747046),(479,124259646742642),(480,12618090910408166268950),(481,986407080079966322),(482,1558295504352436253),(483,14362542169),(484,12617969311018801094687),(485,8338914727845095194738),(487,1058472919716937842),(488,842273197286178931),(490,1099002568590942322),(496,1017928976990388338),(498,120410953048178),(499,986407080079573106),(502,986406526230118514),(503,1058472919582457970),(505,833253901725696136),(506,990912328974811250),(507,113257550340174),(508,16443449459),(509,4243233054552609906714),(510,118210050646169),(511,4243161012903638188054),(512,129207314800721),(514,57128238951367436309504136),(517,4243016879570935881759),(518,544750443698991235197847158899),(519,129207784661199),(526,108202661326189092844003375),(530,11678236816),(533,203417369329714),(535,981863889644036127),(542,963883580156223566),(554,26105495558),(556,26373931014),(557,26642366470),(558,213308745809960),(559,27179237382),(560,27447672838),(561,3449143),(563,3514655),(564,3547451),(567,3514649),(572,12550668447),(573,3547423),(577,10551929453568162258970),(581,129205167055017),(582,3547439),(588,3547447),(592,12550660253),(593,206715971100697),(595,396364600662482975),(599,224306009833544),(603,118208171548817),(605,3514715),(609,3514711),(611,3416411),(612,120410617757883),(622,3449191),(623,3416427),(624,761196307687768200),(625,113260302041135),(631,3449203),(632,8486484158686758821927),(637,127008023109834),(646,103366643802266),(653,86871620321313),(657,62871706577752443885592712),(667,963870386016215063),(696,115459191160925),(697,7600896314770914394139),(715,8486430115490425069607),(724,1612398074918617126),(729,14832836817),(730,127006881923177),(731,13893189833),(734,126454038577241),(735,1245273),(736,129206509478033),(739,534855083523247076908274466960),(740,119311441690777),(742,2892063),(747,3481959),(748,12081045649),(749,1058466873409683663),(751,127008761249990),(753,127008023109782),(756,116562259992721),(758,126458200187082),(759,129205167055014),(762,14631010397),(766,113812943978641),(768,113261375897744),(771,102266998014131),(773,12416549017),(774,118208238706841),(775,3514721),(777,129208053055695),(779,10671571097),(784,213310893555784),(786,12617998514),(788,1062978718233223343),(793,101166680875153),(794,12550799535),(797,15906513068),(798,14295900304),(799,12081045679),(801,792727553399988360),(803,65288783476248604570755208),(804,2176963526717732093958),(805,234211372563578886),(811,990912328639144095),(813,121510666354899),(814,13208332681418425950255),(815,15772434587),(817,11744403495),(818,129205167063215),(824,11812593819),(826,13960339611),(829,779210707002671252),(830,14698152095),(832,102815948423322),(841,119856431865872),(842,120410617782426),(848,14765744338),(850,129207314800794),(856,190221619118106),(858,85772108242972),(859,126458200187035),(862,87421510402193),(864,50033685151776),(865,10671570977),(869,10671538321),(886,102816283861146),(888,977391082450165909),(889,1040450275608510671),(893,127008760987814),(900,118761684885527),(903,111613048217770),(907,6494033124652764766344),(910,129207314809039),(915,13624410271),(917,103916332564659),(923,126458200187051),(928,927841589400092719),(929,1842004685268148230),(930,102816485294234),(934,129208052793519),(935,124807925784691),(938,12684951709),(941,86871888756769),(942,127008761233447),(944,13825605713),(946,11745444001),(947,120410416431258),(949,126456052441243),(951,1302685),(953,7933032307880862539931),(955,8523413693780991590574),(956,1035946125889749142),(962,224308023312483),(963,14698537114),(964,11437499272096421175334),(966,11745353873),(967,981897978128842799),(970,12215238719),(977,13355929156955920621615),(978,13960339627),(985,8633913996085943459883),(986,85772108693537),(993,3383358),(999,13824811039),(1001,119857236664347),(1004,927843788423381039),(1015,837755296490463263),(1024,86871888822305),(1028,1278045),(1030,98967926145169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4cc03c81bd0665 0x38c198825704b2 0x2642e4802f0096 0x6741b080950136) (w 0x2c0408125010e 0x138c17c402f8026 0x3c0ae81610026 0x7e2025c00b0102)) (q (w 0x1e61e181dd069e 0x1e204ac32f0105 0xe4c0d2800b07a2 0x5c13f82ad003e) (w 0xa409280e701c6 0x38c016801d0266 0x21c04b804b0eaa 0x4c0058081024a))) (q (q (w 0x19ec305401d805e 0x204092801d0162 0x180200ec02f0016 0x49413b81b30c66) (w 0x4cc1b9838a803f 0x4c0928277003e 0x20400e80610126 0xa141dc401f8016)) (q (w 0x108417482bb0392 0x6ac0c1802507c6 0x9640348583040a 0x118c0af81350622) (w 0x6dc0d6814504c2 0x18403180dd0c02 0x1d54009802f0122 0x1cac00e80e10102)))) (q (q (q (w 0x7c12a838d0016 0x7c3aa80dd09c2 0x204092801d0122 0x69c300401d8016) (w 0x2c4007815d02c2 0x9643aa80db0c16 0x9da00fc021024a 0x49411683730716)) (q (w 0x5c0d280d6804b 0x182c099864700c2 0x180409281ab0366 0x84009801f004a) (w 0xbc00e80cb0192 0xd3a016c00b0102 0x20c0ee81f90696 0x9c4048813301ae))) (q (q (w 0x494028804d0376 0x32400f80250036 0x4c017801d0196 0x12e00580870102) (w 0x18cc02486470265 0xfca024c12504ee 0x4940258049012e 0x7400f80250036)) (q (w 0x2c0408013005e 0x1bc0c04013805a 0x762f185a08037 0xb7c0468057011d) (w 0x1bcc013806c803f 0xb602d8212804b 0xa1414a84a70b41 0x168403485e2805f))))) (q (q (q (q (w 0x12e03f81e48093 0x185a026c26503f5 0x1343ca405181a2 0xd52026c1910016) (w 0x13406c80530612 0x16e026829280af 0x8cc183813b041d 0x14b2036c04d0526)) (q (w 0x15d4067803d006e 0x1be02686c0807b 0x1bc405085d900a9 0x1e4064802a80f3) (w 0x4242ab82550066 0x83418183fd0ad6 0xe041b785a70742 0x155a015c1050b92))) (q (q (w 0x43c08a856b018e 0x183c037802b0a5a 0x1341b785a704de 0xcec0bf84248057) (w 0x53a03cc0c9018e 0x6141f783290046 0x155c084856a8047 0x13405c82f680ff)) (q (w 0x2461ec85ac811b 0x24e0d4825f04ed 0x6a04bc04d0465 0x3da04cc04d027a) (w 0x134101409b809a 0x2be02682048143 0x1f0a058c04d04a5 0x13412e40b9809a)))) (q (q (q (w 0x3660268260818f 0x9ba06dc04d04d1 0x13413d40dd809a 0x396026832081c3) (w 0xa6a073c04d04f9 0x1340ea40f7809a 0x456026823481f3 0xaa2090c04d0569)) (q (w 0x13411b412d809a 0x22e026808a825f 0x5ea0a2c04d03b5 0x134075414f809a) (w 0x576026832a81d7 0xd5a0afc04d0571 0x13417b4161809a 0x5a602682c682cf))) (q (q (w 0x1ca029c04d00a5 0x1341a34073809a 0x5ee02683a682ef 0x8420bec04d05c9) (w 0x13419e4181809a 0x64602682a68307 0xffa00dc04d0035 0x1264050404d809a)) (q (w 0x160c2ba814d018e 0xf6132803c832b 0x15d20cec0250b36 0x88c02187d301fa) (w 0xc5c06d82bf098e 0x166c1f383690b4e 0x18d207ec2950b5a 0x74c02185750c7e)))))) (q (q (q (q (q (w 0x69614a856b0b36 0x6920d3c2cd0991 0xf614a859b007a 0x15140ce836f02f9) (w 0x1284067855701f6 0x4bc0d385a681f7 0x1a41b785c906c2 0xf9401e8242825f)) (q (w 0x676144836701aa 0x6963e9810901cd 0x2042ab812f033a 0x1a42b5800b0026) (w 0x4c0d285568103 0x652097c06901de 0x9940058583043e 0x1a403d854501f6))) (q (q (w 0xb4c0ac83b681f7 0x35426483950d2a 0x20409780130512 0xfb2040c0fb0ad6) (w 0x17d40a740fb81aa 0x190a097c5a70fa6 0x49403c833b0bb2 0xdac14c82ad025e)) (q (w 0x3ec3bc802b062e 0x1e920acc081054a 0x1e603c833b0bd2 0x4bc0848225012d) (w 0x1e4097c5570bea 0x20407d815702b2 0x15d40a680ae80f3 0x954376850d0382)))) (q (q (q (w 0x151403581070aae 0x119c2d3858300f2 0x3ec063849901ba 0x4ba03cc00b0102) (w 0x20407d80790192 0x194192809480f3 0xf41b5836d0bc6 0x3ec03c82550dda)) (q (w 0x131c06d40658102 0xf41b68317078a 0x20407d80790b4e 0xd4a01ec0650aae) (w 0x90c0bf85750bc6 0x2040778079007a 0xf4081856a807b 0x1ac073403d8102))) (q (q (w 0x2c2c185451002 0x3f41b540658ad6 0x1e401180650056 0x2cc06480cf0ad6) (w 0x8e04080fb007a 0x1dca015c0950cb5 0xb4c3b3800b05a6 0x42c1ba8122807b)) (q (w 0x9d431f83830152 0x5c1c883170b42 0xa0c2f482e70eb6 0xbf418182850b6e) (w 0x2c06880870196 0xc0401086710326 0x18f200bc2d3007a 0x19c417e80170372))))) (q (q (q (q (w 0xbec241401785a6 0x5c3b3403d80ee 0x43c2b5401785a6 0x1e618180f880cb) (w 0x7cc0eb81310c75 0x184c1d9838507ea 0xb4c20784130e3a 0x1e1c06a80210016)) (q (w 0xf8c1e586b68103 0x2c3c380d50102 0x2a603b8582812b 0x11a406580b3028d) (w 0x2c3c380d5018e 0x3ee00b85750102 0x85207ec3fb0b1d 0x3f42c685550392))) (q (q (w 0x254063846901f6 0x5c2ba80cb0166 0x15ac3c380d50102 0x1fba040c78701a2) (w 0x32c06a80b304b6 0x160c03b80170aea 0xb4c04084fb0b42 0xbd204ac00b0f0e)) (q (w 0x1a841a582b70c0e 0x1d6c40082c5064e 0x13ec04380d50196 0xb4c08280d10016) (w 0x7d2043c0810f0e 0x2542a3855f0392 0x32c0598583010e 0x2c3c380d101aa)))) (q (q (q (w 0x104c20b8286810f 0x5c2ba83fb0ad2 0xbf418180210166 0xb4c005855d010e) (w 0x3442af80cb0a8e 0x2da04ac78701aa 0x157c04a82970496 0x2cc00b85750a8e)) (q (w 0x20406880d50196 0x92c11c40958f0e 0x15d43d985490aee 0x3ee03b80e681a3) (w 0x32c059801701a2 0x168404a808701aa 0x1e1c169808109f6 0xe6c08a40178016))) (q (q (w 0x1dc01e83170bb6 0xc0c18082850166 0x168404a808705fa 0x1e1c169801709f6) (w 0xa1c2bb403d8102 0x104c20b803d0a92 0xbf41818087002e 0x1e1c01080cb01aa)) (q (w 0x133200bc2d30016 0xa241ca40218172 0x6fc001801e807b 0x183c047809b038a) (w 0x1ac086846f08ce 0x7e10f853a8007 0x31a032c0650a59 0xf3407540818932))))))) (q (q (q (q (q (q (w 0x21e07980f10782 0x25a047c6650ae9 0x188204ac62106f2 0x1b609d806d06f2) (w 0x512068c10d0ad5 0x1d82079c6b50bea 0x1a4a07ec20d039e 0xdf407e4107839e)) (q (w 0x44c08b80f3020e 0x3ce05c84cd01a2 0x3cc07ec1050cf9 0x4f405040f381a2) (w 0x13ec06385530932 0x1a43c687270aea 0x20043da86cb043e 0x2c2c18113020a))) (q (q (w 0x1dbc06840f381e6 0x102c2c140d181e6 0x8bc31940f38016 0x3442a241078016) (w 0x4360b6864a81a3 0x65c11c816d0c91 0x1892089c0c708d2 0x95c01480e303d6)) (q (w 0x45e22c84b0822b 0x29a091c25b0fb1 0x3c1168013080a 0x41406881bd06e6) (w 0x27c38b860a801f 0x1d52053c27701ae 0x3c099412f801e 0x41409782770456)))) (q (q (q (w 0xabc02a414581a2 0x3a407183af013e 0x51401880130196 0x414097827701a2) (w 0x17a4019804e8063 0xc4c19f802b0506 0xce06b836906d6 0x172405285b30a45)) (q (w 0x152019c0d70066 0x29c06f802b0bd2 0x18c051809f06d2 0x34400982770066) (w 0x1d54018800f020a 0x61c099402b801e 0x344015819b0456 0x32408a402b801e))) (q (q (w 0xac0078105101a 0x16cc33a80828063 0x7741fc81f88067 0x38c07680cb0066) (w 0x18400980290156 0xc4099800b0456 0x6ec007810501a2 0xc5c12640298056)) (q (w 0x3c3aa80288057 0x3e2b581090aae 0xa6087869302a5 0x344306800f00c9) (w 0xd7c1b6400f820a 0x1c240a7403186d6 0x2cc0b0403381ce 0x1560208742809f))))) (q (q (q (q (w 0x3da030c0bf01cd 0x2ba031c0070012 0x122c2ba40838392 0x28e0ba8574813f) (w 0xb2052c18f0ae9 0x130c14f800905be 0x3740b380e7012e 0x117c243400980b6)) (q (w 0x804057821d027e 0xb606384990392 0x1ba041c0770105 0xc62053c589002a) (w 0xdd400440ab8906 0x6040e0802a8013 0x34623084d88057 0x6ac2ba40d787be))) (q (q (w 0x3e417981e481bf 0x15dc105806c81c7 0x1b606e860f061e 0x392071c3a101c5) (w 0x16341ad82470186 0x2fc18783a10616 0x9400a40bf8182 0x1dc00e40c386de)) (q (w 0x17f42ef401d80d2 0xea410340e5805e 0x117c24440e9860a 0x3a41a040ed82e6) (w 0x39c02084cd0e86 0xe3a07bc08d0172 0x3a410584af06f2 0x4263ae808281d3)))) (q (q (q (w 0x39c1cd80b30079 0x13c0734115812e 0x39a097c375009f 0x1c4230405580aa) (w 0x38a0a2c05500ea 0x38e06e84bb0182 0x17042a081570431 0x1a42bf852900d6)) (q (w 0x53e200835c828f 0xe84037836f0065 0x26c05980188067 0x12e025815c8033) (w 0x3a20a9c30b0b4d 0x165405c8055099a 0x133405f40558556 0xe5a05fc0b901ce))) (q (q (w 0xe841f084bb05e6 0xca42c480dd0306 0x1542c48585017e 0x51407440558016) (w 0xca05fc0b9099a 0x3bc05f859502c6 0x16240368584828b 0x1560058055028a)) (q (w 0x3de15580f70b29 0x3dc00a808d0b09 0x5602a85a100ee 0x15f42bc80e30aed) (w 0x56005801500ab 0x2bc05e80070059 0x37423380e704ce 0x38e0e480d908c6)))))) (q (q (q (q (q (w 0x165207bc0c10065 0x1dc2d080f7017e 0x5600a83e901c6 0x18422a820f0129) (w 0x82c187804100da 0x133400a85890b0a 0x15200ac00b0172 0x3a200ac0150016)) (q (w 0x2e4266805588c2 0xb2030c07500e2 0x39c0218041017a 0x72c02a402d87d2) (w 0x6e40d68135015e 0xec02085750a42 0x36402184cd08c6 0xb6030802d0172))) (q (q (w 0xda42e480cb0d29 0x724056842b062e 0x11a406c84ef0b0a 0x3441ed403b818e) (w 0x7241fb81370852 0x14ea020c0d909de 0x1dc03585a10076 0xb400a80ef00d2)) (q (w 0x1214020813e8077 0x2f410e800708b2 0xec07380b1015e 0x16140e480d908c6) (w 0x1a82003c3e9005a 0xf9c1b780970736 0x1c00a80690512 0xfb2016c0770b42)))) (q (q (q (w 0xdd4046403b8026 0x2d42ab803b0b42 0x5407780e70166 0xee01680070b1e) (w 0x1a541b783ad0285 0x16841448115007a 0x39c0598573025e 0x1c016803b01de)) (q (w 0x74003c111002a 0xbfc181805a802b 0x9414a836f003b 0xee00485a0805b) (w 0x1e00a8007005a 0x6200ac02f0039 0x1c08840198b9a 0x4d42da808a800f))) (q (q (w 0x57c2308784803b 0xdd400c402d82e2 0x128a00cc2d1029e 0x14fc21d821f0282) (w 0x1561ba802e8083 0x1362c480c30099 0x168406c84630211 0x2c0038583001e)) (q (w 0x1b61eb835080c3 0x13bc02681c900c2 0x160c03b80d900aa 0x1c00785a10016) (w 0x3c4091404d802e 0x2c2c1807701de 0x134003800f0b42 0x6dc03686fa809b))))) (q (q (q (q (w 0x85c04181350126 0x2c423184ef08d2 0x4140e480d9018e 0x1684005858300ee) (w 0x15d4003858f001e 0xb741a0404d809a 0xf7418087a3005e 0x118401684d7057a)) (q (w 0xfa404e81c70492 0x15601f80db09be 0xf3a030c0c1085d 0xc6c15e82c305b2) (w 0x3c2d080290d62 0x3c402a4029880e 0x160c00785a10b5a 0xca41ba80e480ab))) (q (q (w 0xe4014852680db 0x154078803f00da 0x160c2ba80dd0976 0x1c00785a10016) (w 0xa600b82f1009a 0x2bc14283f10055 0x6b40d58135068a 0xae06c84630372)) (q (w 0x5ec1ba802f00cd 0x1dc087802b0a4e 0x3c2d0800b0b06 0x5c0268029000e) (w 0x24a014c5750f9e 0x2c40578217026a 0x31c23480d908c6 0xbe0dc80648057)))) (q (q (q (w 0x2840da82170345 0x6b40d5813502d6 0x3642318077020a 0x3c2d080c708d2) (w 0x3c4026c00b0b06 0xa400380ef005e 0x85c05840078b1e 0x160c0e481368053)) (q (w 0x165a017c5ad0016 0x8ea02ac23b0086 0x1dc097406789e2 0xf2c2d0811100db) (w 0x2c1f18575005e 0xb8c050408b800e 0x2361bb813d0362 0x3c405b82450b56))) (q (q (w 0x31c24680d908c6 0x24e0058583020a 0xb419182790581 0x23425e84b50962) (w 0x914000845b08b2 0x27405b803f038e 0x160c03b80f10086 0x118c246808b020a)) (q (w 0x37406c80c70986 0x2c1c383cb0b42 0xbc2d6800707c6 0xcc2d0402d8aea) (w 0x7c4017c57d02d2 0x169a045c00b005a 0x120c2d080958066 0x22c06e84670692)))))))) (q (q (q (q (q (q (q (w 0x1dc049402d805a 0xb400785a10b06 0x16b4003800b0aea 0x10a419b831e805b) (w 0x7240cc408b885a 0x24e00380d909de 0x24c1e5806d0b41 0x1c08883e30016)) (q (w 0xf642d5406d8692 0x72400084bd0116 0x13bc00583870796 0x168a000c5a101b2) (w 0x404a408b8066 0x39c2d0807100ea 0x16b41f1806d0906 0x1c08880dd08ce))) (q (q (w 0x1b600385aa8003 0xbfc1ca83ad0bd1 0xf242cd8285062e 0x19402380c5094e) (w 0x168403b80ef00fe 0x3c06e84c30b06 0x1b4059800b0002 0x198c04140478692)) (q (w 0x1b606c84630442 0x43c02681b90a59 0xb40008047009b 0x1c1d9807d0003) (w 0xfb40098556805b 0x1dc004401381de 0x2cc1a480130b42 0x2c2c1802d016a)))) (q (q (q (w 0x1c40c480ec8013 0x160c00282db0442 0x101c0cf800901ce 0x1de2002c00b0002) (w 0xdbc04b839b0bb6 0x1682009c28907ce 0x39c03480130152 0x24003800b000a)) (q (w 0x442ca40058002 0x1dc2d080bf0066 0x2400080e7000a 0x14004800b005e) (w 0x10c2cb80ae800b 0xecc20780548013 0x36423181c90002 0x2c00380050aea))) (q (q (w 0x78c0ff845c8023 0x165c0b6813b0f12 0x4402182db0442 0x4005840f0012) (w 0x1406c84630aea 0x260e480070766 0x15d400580c100cd 0x72400380d908c6)) (q (w 0x78c0ff810c8023 0x1c403a81a10f12 0x4407382db0442 0x118c2ba81c90012) (w 0x166a004c00501b2 0x4605980430d4a 0x176c16585c90a75 0xa241b780970736))))) (q (q (q (q (w 0x1a403585a107ce 0x4402180e70906 0x16a2008c0dd08ce 0x1f3c0a38031027a) (w 0x1c403a85a101ae 0xe4073848300d2 0x2c00480110692 0x119c2ba8001080e)) (q (w 0x1406c84dd01ba 0x166a002c111000e 0x37426185ab018a 0x160c00785a100ee) (w 0xb442f640098016 0x1c002800f0012 0x3c400240098002 0xac0dc80608023))) (q (q (w 0x724079857500da 0x160c2d08077020a 0x2c002800f0012 0xe84142804a8027) (w 0x12ec2d18375094e 0x160c00785a101ba 0x62c090402b8016 0x35c0aa81130c92)) (q (w 0x2bc05080730386 0x1f3c01f802b027a 0x4c008804d0aea 0x31c23184dd091a) (w 0x1c000840701b2 0x160c00785a100ee 0x600280090016 0x1d403881170515)))) (q (q (q (w 0x3d4019400580ee 0x28401f8058800f 0x42c74009815e 0x26c09e80088003) (w 0x15aa004c47b0932 0x4e33e80118002 0x1e2015c76b01fd 0x1dbc33a802d8bea)) (q (w 0x5c000856b01fe 0xc632f80fe805f 0x1ec02083a105ad 0x374307810100d2) (w 0x4c000856b0b1e 0xce1ba81528003 0x29c019828d0999 0x600980010b42))) (q (q (w 0x6343b081cf0aad 0x19f42c785a70306 0x160c0088001005e 0x942de40018016) (w 0x202407c401386de 0x155c2df817c805f 0x4408f811b0a8a 0x15c21e40018002)) (q (w 0x4c1e3403980a6 0x1060dc85748027 0x15d2023c19f02a1 0x64c2ba404b82fe) (w 0x14e3148574809b 0x1dda02ac19f0295 0x18fc2ba4057833e 0x1862f7857480b3)))))) (q (q (q (q (q (w 0x15d2033c7650ae9 0x56c2ba406b84e6 0x1c60a4857480db 0x15d2039c74d0ae9) (w 0xac2ba407584ca 0x1de00785a08057 0x1e6000800f0c25 0x1ee00880fd0001)) (q (w 0xc2039c00b00e5 0x414039841d07ae 0x1dc06c84dd0022 0x16ac00080790b36) (w 0x414005802a8063 0x232015c0110002 0x2cc03480b7048a 0x126424680ff0202))) (q (q (w 0xac2c785ab018e 0x41400880310b5a 0x1dbc008402b8002 0x3fc05981188063) (w 0x41401885570496 0x163c008802b0002 0x2ec2d340018b5a 0x11a426380310aae)) (q (w 0x2e406380db0a02 0x444000807b0b1e 0x46142801c8003 0x21200ec2d10659) (w 0x2442d5402b823a 0x6c00883708063 0x130c0638499043e 0x8c4000401181ba)))) (q (q (q (w 0x4035875a8037 0x1ce02c80de80d7 0x203cc1d30001 0x614000407b84a2) (w 0x20e06a800080fb 0x2046c0cd0001 0x33c000409181a6 0x25606480008127)) (q (w 0x204dc2550001 0x904000409d847a 0x29e11f80008143 0x2025c04b0001) (w 0x189400040a982f2 0x14e0298000815b 0x2057c6810001 0x294000406180c2))) (q (q (w 0x2c63878000814b 0x2044c0890001 0x98c00040b583ce 0x2ee32b8000816f) (w 0x205ec33b0001 0x27c000408f811e 0x28e0518000813f 0x205fc3350001)) (q (w 0xa9400040c187a2 0x3161d180008187 0x2038c0710001 0x103400040c98e8a) (w 0x1d603a80008197 0x2066c4790001 0x6c00440018046 0x29402681328013))))) (q (q (q (q (w 0x314039401b8192 0x11041df86a08047 0x1360f683d50512 0x1ce092812705c1) (w 0x1c200dc04b0035 0xcc2d040718016 0x4ca019c0b9099a 0x1cc2fa40a5815e)) (q (w 0x3aa039c761040e 0x6a067c565074a 0x1ec09940d18106 0x42a03dc09f0146) (w 0x39c034836d00be 0xcbc02080670ad6 0x14c3a784230502 0x2c409881eb00c2))) (q (q (w 0x23c05b809d016a 0x12c059809f00f6 0x14e00d80d10cbe 0x155c06780fb0b05) (w 0x1c40b285a1012a 0x14c1ce801b0166 0xdbc2e3405f81a2 0x1d84170805b0456)) (q (w 0x183c020805900e6 0x37c036806901ba 0x1c407380ab0b42 0xe74025801b0166) (w 0x37425d846701a2 0x151a020c05300be 0x15942b0800d012a 0x34402f80410ad2)))) (q (q (q (w 0x3600d80b300a6 0x6c006809500d5 0x1d4005804b0046 0x6e0138102801b) (w 0x1e9400b800f0059 0x764053809b0e6e 0x9e1a9800c8047 0x192a011c0c10046)) (q (w 0x5bc0c880630836 0x8c03e80c8805b 0x72c01f802c8083 0xc42d681990272) (w 0x13bc07085d703be 0x12016c5ab01b2 0xb42b540058542 0x8c00680410b06))) (q (q (w 0x8c1d9865e8047 0x1684041808a805b 0x2cc06e84670906 0x197400283ea807f) (w 0x4f407085d70062 0xfc05980e70086 0x15ac0068023005a 0x120c02440058b06)) (q (w 0xb6063847b01ce 0xec012836f0029 0x14013802d01ea 0x32002c5830ad6) (w 0x2c002402d8086 0xc63e7800c800b 0x7201dc12b0009 0x760468005001e))))))) (q (q (q (q (q (w 0xa4400e839d00a9 0x23404d80cb075e 0x14082800d0076 0x4aa00ec0310016) (w 0x2c00e8023011a 0x21c2d3401d800a 0x7403b80dd0986 0x3fa002c56b000a)) (q (w 0x1200ec1030056 0xba011c10501fe 0x1401b876f0ec2 0x2fa015c0050126) (w 0x14b2017c0050016 0x53409680f9008a 0x1dbc06085f502d6 0x1401b800b001a))) (q (q (w 0x341ce8057002e 0xae015802f0016 0xae01580930009 0x40c066811f0109) (w 0x24c002802b0016 0x140498023000a 0xe6c046803c800b 0x1e00383888047)) (q (w 0xa015c0810131 0x14ec00f80dd06fa 0x340058741005a 0x4c00a40038ad6) (w 0x151a00ac00307d2 0x5f404b85630046 0x5429981770022 0x1400183e90026)))) (q (q (q (w 0xa008c00b0b06 0x2c08585a10032 0x4c03785a2802b 0x4c00380088027) (w 0x140068017018e 0x1e00580110006 0x3406380090025 0x42c0088003000a)) (q (w 0x1e00380150016 0x168408583c7009d 0x1c1f18005009a 0x14da003c00b0022) (w 0x1c00980090002 0xc002800d018e 0x158a001c00b0022 0x14cc2b3802b0002))) (q (q (w 0x44002800d0006 0x1af2001c00b0b06 0x17d416b400780d2 0xe400381608013) (w 0xc04885a10ede 0x60028000800f 0x244144857105ad 0x1334001876f0012)) (q (w 0x1a004c0050172 0x17d405d80910036 0x241e380970736 0x222001c0030ede) (w 0x1e409981bd0052 0x160c00280ad0382 0x26c005800f0216 0xc400851b020e))))) (q (q (q (q (w 0xc04986c2800f 0x1e25b8003800e 0x262d0802106b5 0x4601380510005) (w 0x1c009c0930039 0x1e3a003c0270016 0x4400387610306 0x2c0094007801a)) (q (w 0x1d840ae400f801e 0x1dc00885f5001e 0x1e013876f000e 0xdfc01a400f802e) (w 0xc0948025052a 0x442fa80088023 0x4ca008c00f000e 0x25406180bd0152))) (q (q (w 0x4404d83730027 0x172008c003000a 0x28405284030c16 0x19d4062828f015e) (w 0x11c00287a505fe 0x2e005800d0006 0x183c0058303040d 0x4400385f501ba)) (q (w 0x140094007801e 0x1c002c09b06e6 0x3c2fa80090006 0x1403f8003000a) (w 0x401940058006 0x140324001801e 0x47c06640018002 0x30002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h48 h55 h56 h59 h61 h62 h67 h69 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R Z1364 u59 59),(R u60 Z2656 60),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R (R Z559 u67 67) u73 73),(R u98 Z1739 98),Z3495,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3873,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨Z1064,Z2258,Z4045,Z1064⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z1415 u32 32),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u69 (R u65 Z237 65) 69)⟩,⟨Z606,(R u34 Z1802 34),Z3591,Z606⟩,⟨(R u96 Z811 96),(R Z2088 u33 33),Z3902,(R u96 Z811 96)⟩,⟨(R u7 Z1141 7),(R u62 (R u48 Z2332 48) 62),(R (R Z4120 u56 56) u120 120),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z318 7),(R (R Z1497 u95 95) u125 125),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u7 Z318 7)⟩,⟨Z634,(R (R Z1874 u5 5) u33 33),Z3719,Z634⟩,⟨(R Z941 u17 17),(R u98 Z2151 98),Z3934,(R Z941 u17 17)⟩,⟨Z1235,(R u63 Z2394 63),Z1235,Z1235⟩⟩,⟨⟨Z497,(R u63 Z1569 63),Z3327,Z497⟩,⟨Z716,(R u98 Z1932 98),Z3803,Z716⟩,⟨(R u82 Z1008 82),Z2200,Z3969,(R u82 Z1008 82)⟩,⟨(R u18 Z1290 18),Z2525,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1370,Z2710,(R u7 (R u1 Z101 1) 7)⟩,⟨Z565,Z1763,Z3524,Z565⟩,⟨(R u48 Z781 48),(R u48 Z2020 48),Z3880,(R u48 Z781 48)⟩,⟨(R u18 Z1081 18),(R Z2297 u61 61),Z4055,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z275 69),(R u96 Z1426 96),(R (R Z2934 u59 59) u61 61),(R u69 Z275 69)⟩,⟨Z613,(R u98 Z1827 98),Z3620,Z613⟩,⟨(R u96 Z820 96),Z2102,Z3912,(R u96 Z820 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 (R u48 Z2343 48) 62),Z4130,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z398,(R u62 Z1509 62),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z398⟩,⟨(R u69 Z652 69),(R u69 Z1882 69),Z3739,(R u69 Z652 69)⟩,⟨Z961,(R u98 Z2158 98),Z3944,Z961⟩,⟨Z1248,(R u63 Z2401 63),Z1248,Z1248⟩⟩,⟨⟨Z512,(R Z1574 u32 32),Z3339,Z512⟩,⟨Z721,(R u98 Z1943 98),Z3823,Z721⟩,⟨Z1021,(R (R Z2219 u111 111) u123 123),Z3976,Z1021⟩,⟨(R u82 Z1319 82),Z2594,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1390 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z185⟩,⟨Z593,Z1778,Z3572,Z593⟩,⟨Z788,(R (R Z2061 u112 112) u120 120),Z3884,Z788⟩,⟨(R u82 Z1109 82),(R (R Z2323 u111 111) u125 125),Z4062,(R u82 Z1109 82)⟩⟩,⟨⟨Z287,Z1447,(R (R Z2959 u123 123) u125 125),Z287⟩,⟨Z617,(R u98 Z1837 98),Z3644,Z617⟩,⟨(R u82 Z910 82),Z2117,Z3918,(R u82 Z910 82)⟩,⟨Z1182,(R (R Z2376 u112 112) u126 126),Z1182,Z1182⟩⟩,⟨⟨(R Z403 u71 71),(R u96 Z1527 96),(R u63 Z3246 63),(R Z403 u71 71)⟩,⟨(R u69 Z659 69),Z1892,Z3762,(R u69 Z659 69)⟩,⟨(R (R Z969 u67 67) u81 81),Z2170,Z3951,(R (R Z969 u67 67) u81 81)⟩,⟨Z1265,(R (R u48 Z2458 48) u64 64),Z1265,Z1265⟩⟩,⟨⟨Z524,(R u128 (R u96 Z1650 96) 128),Z3439,Z524⟩,⟨(R u7 Z726 7),Z1958,Z3841,(R u7 Z726 7)⟩,⟨Z1038,(R u48 Z2224 48),Z4018,Z1038⟩,⟨(R u82 Z1328 82),Z2636,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1397,(R u62 Z2761 62),(R (R Z191 u66 66) u67 67)⟩,⟨Z600,(R (R Z1795 u67 67) u97 97),Z3579,Z600⟩,⟨Z804,Z2076,Z3896,Z804⟩,⟨(R u82 Z1120 82),(R (R Z2328 u111 111) u125 125),Z4109,(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z308 7),(R Z1471 u61 61),Z2965,(R u7 Z308 7)⟩,⟨Z625,(R u98 Z1841 98),Z3680,Z625⟩,⟨Z926,(R u34 Z2128 34),Z3924,Z926⟩,⟨(R u96 Z1216 96),(R u63 (R u48 Z2385 48) 63),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u96 Z1540 96),Z3319,(R u1 Z423 1)⟩,⟨Z671,Z1905,Z3774,Z671⟩,⟨(R u82 Z997 82),(R Z2193 u59 59),Z3958,(R u82 Z997 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2499,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z544,(R u34 Z1719 34),Z3465,Z544⟩,⟨Z751,Z1985,Z3860,Z751⟩,⟨(R u69 Z1057 69),(R u60 (R u48 Z2235 48) 60),Z4038,(R u69 Z1057 69)⟩,⟨Z1337,(R (R Z2645 u119 119) u123 123),Z1337,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1366 u59 59),(R (R (R Z2694 u114 114) u120 120) u124 124),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3498,(R (R Z560 u67 67) u73 73)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z2011,Z3874,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u69 Z1065 69),(R (R Z2270 u112 112) u124 124),(R (R Z4046 u56 56) u120 120),(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u96 Z1421 96),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u69 (R u65 Z238 65) 69)⟩,⟨Z607,(R u34 Z1810 34),Z3596,Z607⟩,⟨Z814,(R Z2089 u33 33),Z3906,Z814⟩,⟨(R Z1151 u55 55),(R u48 Z2333 48),Z4127,(R Z1151 u55 55)⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1499 u95 95) u125 125),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u7 Z320 7)⟩,⟨(R Z639 u5 5),(R (R Z1875 u5 5) u33 33),Z3722,(R Z639 u5 5)⟩,⟨Z948,(R u98 Z2152 98),Z3935,Z948⟩,⟨Z1236,(R u63 Z2396 63),Z1236,Z1236⟩⟩,⟨⟨Z498,(R u63 Z1571 63),Z3333,Z498⟩,⟨Z718,(R u98 Z1936 98),Z3805,Z718⟩,⟨(R u82 Z1009 82),Z2205,Z3970,(R u82 Z1009 82)⟩,⟨(R u18 Z1299 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨Z141,Z1375,(R (R Z2722 u55 55) u61 61),Z141⟩,⟨Z587,(R Z1768 u33 33),Z3540,Z587⟩,⟨Z782,Z2041,Z3881,Z782⟩,⟨(R u18 Z1087 18),(R Z2299 u61 61),Z4059,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z276 69),(R u96 Z1432 96),(R (R Z2935 u59 59) u61 61),(R u69 Z276 69)⟩,⟨Z614,(R u98 Z1828 98),Z3632,Z614⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2112 u73 73) u97 97),Z3913,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u62 (R u48 Z2345 48) 62),(R (R Z4154 u56 56) u120 120),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z400 u71 71),(R u62 Z1510 62),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z400 u71 71)⟩,⟨(R u69 Z653 69),Z1886,Z3756,(R u69 Z653 69)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2160 98),Z3945,(R (R Z964 u67 67) u81 81)⟩,⟨Z1251,(R u63 Z2402 63),Z1251,Z1251⟩⟩,⟨⟨Z518,(R u128 (R u96 Z1645 96) 128),Z3341,Z518⟩,⟨Z722,(R u98 Z1944 98),Z3830,Z722⟩,⟨Z1023,(R (R Z2221 u111 111) u123 123),(R (R Z3977 u56 56) u120 120),Z1023⟩,⟨(R u82 Z1322 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z186,(R (R Z1392 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z186⟩,⟨Z594,Z1780,Z3574,Z594⟩,⟨(R u48 Z790 48),(R (R Z2062 u112 112) u120 120),Z3885,(R u48 Z790 48)⟩,⟨(R u82 Z1113 82),(R Z2324 u111 111),Z4103,(R u82 Z1113 82)⟩⟩,⟨⟨Z288,Z1464,(R (R Z2960 u123 123) u125 125),Z288⟩,⟨Z618,(R u98 Z1838 98),Z3651,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2119 34),Z3919,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1210 96),(R (R Z2378 u112 112) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨(R Z404 u71 71),(R u96 Z1528 96),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z404 u71 71)⟩,⟨Z660,(R u69 Z1893 69),Z3763,Z660⟩,⟨Z970,Z2174,Z3955,Z970⟩,⟨Z1268,(R (R u48 Z2459 48) u64 64),Z1268,Z1268⟩⟩,⟨⟨Z528,(R u128 (R u96 Z1651 96) 128),Z3445,Z528⟩,⟨(R u7 Z729 7),(R u7 Z1962 7),Z3854,(R u7 Z729 7)⟩,⟨(R (R Z1046 u5 5) u17 17),(R u48 Z2228 48),Z4022,(R (R Z1046 u5 5) u17 17)⟩,⟨(R u82 Z1329 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1402,(R u62 Z2762 62),(R u69 (R u65 Z225 65) 69)⟩,⟨Z601,(R (R Z1796 u67 67) u97 97),Z3581,Z601⟩,⟨(R u96 Z806 96),Z2077,Z3897,(R u96 Z806 96)⟩,⟨(R u82 Z1121 82),Z2329,(R (R Z4110 u56 56) u120 120),(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z309 7),(R Z1473 u61 61),(R u62 (R u60 Z2966 60) 62),(R u7 Z309 7)⟩,⟨Z628,Z1850,Z3697,Z628⟩,⟨Z934,(R u34 Z2135 34),Z3928,Z934⟩,⟨(R u96 Z1222 96),(R u63 (R u48 Z2388 48) 63),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1551 u126 126),Z3321,(R u1 Z424 1)⟩,⟨Z703,(R u34 Z1906 34),Z3784,Z703⟩,⟨(R u82 Z998 82),(R Z2195 u59 59),Z3963,(R u82 Z998 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z545,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3467,Z545⟩,⟨(R (R Z771 u71 71) u95 95),(R (R Z2005 u111 111) u119 119),Z3861,(R (R Z771 u71 71) u95 95)⟩,⟨Z1058,(R u60 (R u48 Z2240 48) 60),Z4039,Z1058⟩,⟨Z1341,(R (R Z2646 u119 119) u123 123),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1367 u59 59),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z562 u67 67) u73 73),Z1746,Z3500,(R (R Z562 u67 67) u73 73)⟩,⟨Z777,(R u48 Z2013 48),Z3875,Z777⟩,⟨(R u69 Z1069 69),(R (R Z2275 u112 112) u124 124),Z4053,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1423,Z2912,(R u69 (R u65 Z239 65) 69)⟩,⟨Z611,(R u34 Z1812 34),Z3610,Z611⟩,⟨(R u96 Z815 96),Z2093,Z3907,(R u96 Z815 96)⟩,⟨Z1156,(R u62 Z2339 62),Z4128,Z1156⟩⟩,⟨⟨(R u7 Z363 7),Z1500,(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u7 Z363 7)⟩,⟨(R u69 Z646 69),Z1880,Z3733,(R u69 Z646 69)⟩,⟨Z950,(R u98 Z2154 98),(R (R Z3936 u56 56) u120 120),Z950⟩,⟨Z1242,(R u63 Z2398 63),Z1242,Z1242⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u63 Z1572 63),Z3335,(R (R Z509 u66 66) u73 73)⟩,⟨Z719,(R u98 Z1937 98),Z3806,Z719⟩,⟨(R u82 Z1010 82),Z2211,Z3971,(R u82 Z1010 82)⟩,⟨(R u18 Z1302 18),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨Z158,Z1381,(R (R Z2726 u55 55) u61 61),Z158⟩,⟨Z588,(R Z1769 u33 33),Z3543,Z588⟩,⟨(R u48 Z784 48),Z2044,Z3882,(R u48 Z784 48)⟩,⟨(R u82 Z1103 82),(R Z2300 u61 61),Z4060,(R u82 Z1103 82)⟩⟩,⟨⟨(R u69 Z281 69),(R u96 Z1437 96),(R (R Z2938 u59 59) u61 61),(R u69 Z281 69)⟩,⟨Z615,(R u98 Z1829 98),Z3639,Z615⟩,⟨(R u82 Z906 82),(R (R Z2114 u73 73) u97 97),(R (R Z3914 u56 56) u120 120),(R u82 Z906 82)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2362,(R (R Z4158 u56 56) u120 120),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z401 u71 71),(R u62 Z1519 62),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z401 u71 71)⟩,⟨Z654,(R u69 Z1887 69),Z3758,Z654⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2161 98),Z3949,(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1260 u17 17),(R u48 Z2448 48),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z519,(R u128 (R u96 Z1647 96) 128),Z3417,Z519⟩,⟨Z723,(R u98 Z1948 98),Z3835,Z723⟩,⟨Z1025,(R (R Z2222 u111 111) u123 123),Z3978,Z1025⟩,⟨(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1393 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),(R (R Z189 u66 66) u67 67)⟩,⟨Z595,Z1789,Z3575,Z595⟩,⟨(R u48 Z792 48),(R (R Z2063 u112 112) u120 120),Z3886,(R u48 Z792 48)⟩,⟨(R u82 Z1115 82),(R (R Z2325 u111 111) u125 125),Z4104,(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1469 u61 61),(R (R Z2961 u123 123) u125 125),(R u7 Z305 7)⟩,⟨Z621,(R u98 Z1839 98),Z3665,Z621⟩,⟨Z917,(R u34 Z2122 34),Z3922,Z917⟩,⟨Z1211,(R (R Z2379 u112 112) u126 126),Z1211,Z1211⟩⟩,⟨⟨Z405,(R u96 Z1529 96),Z3317,Z405⟩,⟨(R u69 Z664 69),(R u69 Z1894 69),Z3764,(R u69 Z664 69)⟩,⟨(R u18 Z972 18),(R Z2191 u59 59),Z3956,(R u18 Z972 18)⟩,⟨Z1274,(R (R u48 Z2460 48) u64 64),Z1274,Z1274⟩⟩,⟨⟨Z529,(R u128 (R u96 Z1652 96) 128),Z3460,Z529⟩,⟨(R u7 Z735 7),(R u7 Z1965 7),Z3858,(R u7 Z735 7)⟩,⟨Z1051,(R u60 (R u48 Z2229 48) 60),(R (R Z4030 u56 56) u120 120),Z1051⟩,⟨(R u82 Z1332 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u60 Z1403 60),Z2789,(R u69 (R u65 Z226 65) 69)⟩,⟨Z604,Z1799,Z3585,Z604⟩,⟨Z808,Z2083,Z3900,Z808⟩,⟨Z1126,(R u48 Z2330 48),Z4111,Z1126⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1495 u95 95) u125 125),Z3001,(R u7 Z310 7)⟩,⟨Z630,Z1852,Z3703,Z630⟩,⟨Z935,(R u98 Z2145 98),Z3929,Z935⟩,⟨(R u96 Z1225 96),(R u63 (R u48 Z2390 48) 63),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z471,(R u63 Z1566 63),Z3323,Z471⟩,⟨Z714,(R u34 Z1911 34),Z3787,Z714⟩,⟨(R u82 Z999 82),(R Z2196 u59 59),Z3964,(R u82 Z999 82)⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z548,(R u98 Z1735 98),Z3488,Z548⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3866,(R (R Z773 u95 95) u111 111)⟩,⟨(R u69 Z1059 69),(R u60 (R u48 Z2242 48) 60),Z4040,(R u69 Z1059 69)⟩,⟨Z1346,Z2647,Z1346,Z1346⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1369,Z2700,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z564 u67 67) u73 73),Z1754,Z3505,(R (R Z564 u67 67) u73 73)⟩,⟨Z778,(R u48 Z2016 48),Z3878,Z778⟩,⟨(R Z1071 u81 81),Z2276,Z4054,(R Z1071 u81 81)⟩⟩,⟨⟨(R (R u69 Z244 69) u71 71),(R u96 Z1425 96),(R (R Z2933 u59 59) u61 61),(R (R u69 Z244 69) u71 71)⟩,⟨Z612,(R u98 Z1826 98),Z3613,Z612⟩,⟨(R u96 Z817 96),Z2096,Z3908,(R u96 Z817 96)⟩,⟨(R (R Z1176 u71 71) u95 95),(R u62 (R u48 Z2341 48) 62),(R (R Z4129 u56 56) u120 120),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z391,(R u62 Z1507 62),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z391⟩,⟨Z647,Z1881,Z3735,Z647⟩,⟨Z952,(R u98 Z2157 98),Z3940,Z952⟩,⟨Z1247,(R u63 Z2399 63),Z1247,Z1247⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u63 Z1573 63),Z3337,(R (R Z510 u66 66) u73 73)⟩,⟨Z720,(R u98 Z1942 98),Z3809,Z720⟩,⟨(R u82 Z1012 82),(R (R Z2217 u111 111) u123 123),Z3975,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1389 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z184⟩,⟨Z590,Z1777,Z3560,Z590⟩,⟨(R u48 Z786 48),(R (R Z2058 u112 112) u120 120),Z3883,(R u48 Z786 48)⟩,⟨(R u82 Z1107 82),(R Z2302 u61 61),(R (R Z4061 u56 56) u120 120),(R u82 Z1107 82)⟩⟩,⟨⟨(R u69 Z282 69),(R Z1444 u124 124),Z2958,(R u69 Z282 69)⟩,⟨Z616,(R u98 Z1836 98),Z3641,Z616⟩,⟨(R u82 Z907 82),(R (R Z2115 u73 73) u97 97),Z3915,(R u82 Z907 82)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2364,(R (R Z4162 u56 56) u120 120),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z402 u71 71),(R u62 Z1520 62),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z402 u71 71)⟩,⟨(R u69 Z658 69),(R u69 Z1888 69),Z3760,(R u69 Z658 69)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2163 98),Z3950,(R (R Z967 u67 67) u81 81)⟩,⟨Z1262,(R (R u48 Z2456 48) u64 64),Z1262,Z1262⟩⟩,⟨⟨Z522,(R u128 (R u96 Z1648 96) 128),Z3437,Z522⟩,⟨Z724,Z1955,Z3837,Z724⟩,⟨Z1027,Z2223,Z4017,Z1027⟩,⟨(R u82 Z1325 82),Z2623,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1394,Z2753,(R (R Z190 u66 66) u67 67)⟩,⟨Z599,(R (R Z1794 u67 67) u97 97),Z3577,Z599⟩,⟨(R u48 Z795 48),Z2064,Z3895,(R u48 Z795 48)⟩,⟨(R u82 Z1119 82),(R (R Z2326 u111 111) u125 125),Z4108,(R u82 Z1119 82)⟩⟩,⟨⟨(R u7 Z307 7),(R Z1470 u61 61),(R (R Z2964 u123 123) u125 125),(R u7 Z307 7)⟩,⟨Z622,(R u98 Z1840 98),Z3670,Z622⟩,⟨Z922,(R u34 Z2125 34),Z3923,Z922⟩,⟨(R u96 Z1213 96),(R (R Z2381 u112 112) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z411 1),(R u96 Z1538 96),Z3318,(R u1 Z411 1)⟩,⟨(R Z667 u73 73),(R u69 Z1898 69),Z3773,(R Z667 u73 73)⟩,⟨(R u18 Z985 18),Z2192,(R (R Z3957 u56 56) u120 120),(R u18 Z985 18)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2488,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z531,(R u96 (R Z1653 u95 95) 96),Z3463,Z531⟩,⟨Z747,(R Z1979 u55 55),Z3859,Z747⟩,⟨(R u69 Z1052 69),(R u48 Z2230 48),Z4034,(R u69 Z1052 69)⟩,⟨(R u82 Z1334 82),(R Z2644 u123 123),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u60 Z1404 60),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u69 (R u65 Z227 65) 69)⟩,⟨Z605,(R u34 Z1800 34),Z3586,Z605⟩,⟨(R u96 Z809 96),(R Z2086 u33 33),Z3901,(R u96 Z809 96)⟩,⟨Z1129,(R u48 Z2331 48),Z4114,Z1129⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1496 u95 95) u125 125),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u7 Z317 7)⟩,⟨Z631,Z1866,Z3716,Z631⟩,⟨(R Z940 u17 17),(R u98 Z2148 98),Z3930,(R Z940 u17 17)⟩,⟨(R Z1231 u120 120),(R u63 (R u48 Z2392 48) 63),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R Z484 u2 2),(R u63 Z1568 63),Z3325,(R Z484 u2 2)⟩,⟨Z715,(R u34 Z1916 34),Z3789,Z715⟩,⟨(R u82 Z1000 82),Z2198,Z3965,(R u82 Z1000 82)⟩,⟨Z1288,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1288,Z1288⟩⟩,⟨⟨Z557,(R u98 Z1736 98),Z3493,Z557⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3868,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u69 Z1063 69),Z2253,Z4044,(R u69 Z1063 69)⟩,⟨(R Z1363 u59 59),(R u60 Z2655 60),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

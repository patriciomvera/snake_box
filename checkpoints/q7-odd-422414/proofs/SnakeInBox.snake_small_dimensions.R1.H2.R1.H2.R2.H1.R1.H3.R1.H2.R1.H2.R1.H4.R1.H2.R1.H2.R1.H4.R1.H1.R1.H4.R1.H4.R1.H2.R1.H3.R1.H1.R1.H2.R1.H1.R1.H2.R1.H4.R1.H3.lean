import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s1864824 : Store4 := (node (node (node (node (node (lf 286727) (lf 614467) (lf 3473761) (lf 286727)) (node (lf 50029859676187) (lf 1728595) (lf 10201333784) (lf 50029859676187)) (node (lf 11879653543) (lf 827491) (lf 12483035194) (lf 11879653543)) (node (lf 12148170901) (lf 112434528969722038816768052) (lf 12148170901) (lf 12148170901))) (node (node (lf 1663131) (lf 1646665) (lf 3285391) (lf 1663131)) (node (lf 51131384569869) (lf 16443449557) (lf 95668115193886) (lf 51131384569869)) (node (lf 15772115115) (lf 127558852591782) (lf 128656685744206) (lf 15772115115)) (node (lf 66524279136281) (lf 3195139) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13892968591) (lf 58829979639883) (lf 3449251) (lf 13892968591)) (node (lf 18143888220177) (lf 1794139) (lf 12482723875) (lf 18143888220177)) (node (lf 96768768688294) (lf 130307900334251) (lf 15705350250) (lf 96768768688294)) (node (lf 103366643826858) (lf 3260709) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 30238247673863) (lf 1504246261309063182) (lf 100065222246416) (lf 30238247673863)) (node (lf 10773348927599370633250) (lf 121510733389981) (lf 11677958190) (lf 10773348927599370633250)) (node (lf 1466419) (lf 202317119488048) (lf 1466419) (lf 1466419)) (node (lf 483383) (lf 3178821) (lf 483383) (lf 483383)))) (node (node (node (lf 13745036271623) (lf 11953940565911115726914) (lf 3162467) (lf 13745036271623)) (node (lf 10671595675) (lf 63228026183699) (lf 95667980976156) (lf 10671595675)) (node (lf 12416589993) (lf 1876195) (lf 128655343566906) (lf 12416589993)) (node (lf 16443154581) (lf 1693419988130267224) (lf 16443154581) (lf 16443154581))) (node (node (lf 1171471) (lf 7047028745) (lf 3457393) (lf 1171471)) (node (lf 1302559) (lf 14497235142) (lf 113260301500446) (lf 1302559)) (node (lf 11879686315) (lf 7047274569) (lf 14630518874) (lf 11879686315)) (node (lf 12416639157) (lf 3350935) (lf 12416639157) (lf 12416639157))) (node (node (lf 82209907429036952849072140) (lf 15772278987) (lf 3219847) (lf 82209907429036952849072140)) (node (lf 88521357631633) (lf 120960977617098) (lf 100067235512366) (lf 88521357631633)) (node (lf 1450033) (lf 1062978719843958954) (lf 133056342933606) (lf 1450033)) (node (lf 1548349) (lf 3162411) (lf 1548349) (lf 1548349))) (node (node (lf 12282224791) (lf 114363102445710) (lf 9664462864) (lf 12282224791)) (node (lf 125356406571176) (lf 1585320401323032608) (lf 119858981978166) (lf 125356406571176)) (node (lf 133603213615283) (lf 1666395641519685682) (lf 133603213615283) (lf 133603213615283)) (node (lf 450591) (lf 3424585) (lf 450591) (lf 450591)))) (node (node (node (lf 109962438246537) (lf 125358554317000) (lf 3457383) (lf 109962438246537)) (node (lf 14698127515) (lf 16309248211) (lf 119857237147676) (lf 14698127515)) (node (lf 102816082665643) (lf 1892455) (lf 13825065027) (lf 102816082665643)) (node (lf 101717107957927) (lf 68727329366109) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 10671497359) (lf 13490512009) (lf 3359091) (lf 10671497359)) (node (lf 87971601793166) (lf 1777753) (lf 15369224222) (lf 87971601793166)) (node (lf 12685025453) (lf 7047028777) (lf 14630748250) (lf 12685025453)) (node (lf 12416622745) (lf 3522833) (lf 12416622745) (lf 12416622745))) (node (node (lf 7674638256168252850312) (lf 100344827939109294114947084) (lf 3441021) (lf 7674638256168252850312)) (node (lf 10805813401) (lf 1810525) (lf 119858445107246) (lf 10805813401)) (node (lf 11215841098488869093392) (lf 8389501005) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 68723570810909) (lf 3162419) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 84628054144109948558278664) (lf 53331750412305) (lf 9664659472) (lf 84628054144109948558278664)) (node (lf 127005338443943) (lf 63229100089443) (lf 126456051843126) (lf 127005338443943)) (node (lf 133053390684339) (lf 134156727763122) (lf 133053390684339) (lf 133053390684339)) (node (lf 12685025441) (lf 3457359) (lf 12685025441) (lf 12685025441)))) (node (node (node (lf 1269903) (lf 12027736542807803314182) (lf 3359083) (lf 1269903)) (node (lf 120409073901723) (lf 14564368595) (lf 128653330300956) (lf 120409073901723)) (node (lf 129205167038635) (lf 1612345298024710182) (lf 13825212494) (lf 129205167038635)) (node (lf 101167352037526) (lf 1711436585662906428) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 113810124972175) (lf 15638143177) (lf 3252619) (lf 113810124972175)) (node (lf 18144022470673) (lf 66526963769369) (lf 10604183582) (lf 18144022470673)) (node (lf 1433647) (lf 1630362445917470762) (lf 983136) (lf 1433647)) (node (lf 4094124083) (lf 3522845) (lf 4094124083) (lf 4094124083))) (node (node (lf 46731190542357) (lf 15906513101) (lf 83572547584016) (lf 46731190542357)) (node (lf 319523) (lf 68725987057749) (lf 126455514972206) (lf 319523)) (node (lf 11879702673) (lf 7315726385) (lf 11879702673) (lf 11879702673)) (node (lf 12685107373) (lf 3309885) (lf 12685107373) (lf 12685107373))) (node (node (lf 7969822190145161576596) (lf 6510223377) (lf 100065759117336) (lf 7969822190145161576596)) (node (lf 126456052383911) (lf 133606435250403) (lf 12214829110) (lf 126456052383911)) (node (lf 7852204085) (lf 68727329415221) (lf 7852204085) (lf 7852204085)) (node (lf 1515681) (lf 3318163) (lf 1515681) (lf 1515681))))) (node (node (node (node (lf 548871) (lf 680003) (lf 3490145) (lf 548871)) (node (lf 50029725442067) (lf 63228026200147) (lf 128653061865496) (lf 50029725442067)) (node (lf 12416524455) (lf 860261) (lf 12483076154) (lf 12416524455)) (node (lf 16443154611) (lf 134705476960436) (lf 16443154611) (lf 16443154611))) (node (node (lf 1663147) (lf 5436416071) (lf 3375473) (lf 1663147)) (node (lf 85837127663781805736280084) (lf 16443482325) (lf 100066161770526) (lf 85837127663781805736280084)) (node (lf 1417261) (lf 127008761233574) (lf 133054732320846) (lf 1417261)) (node (lf 66524279119897) (lf 3227907) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 113811198828687) (lf 129207314784459) (lf 3473785) (lf 113811198828687)) (node (lf 53328528777241) (lf 1558296054712647754) (lf 13825064995) (lf 53328528777241)) (node (lf 96768768688270) (lf 129758144512202) (lf 16242221170) (lf 96768768688270)) (node (lf 103366643826842) (lf 3309861) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 100615985504407) (lf 1504246261309030414) (lf 102264245534736) (lf 100615985504407)) (node (lf 1417385) (lf 121510263619740) (lf 102266795671606) (lf 1417385)) (node (lf 92484965266054652776169490) (lf 1990771) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 483375) (lf 3293509) (lf 483375) (lf 483375)))) (node (node (node (lf 22541666230281) (lf 1679561) (lf 3342691) (lf 22541666230281)) (node (lf 102815008792731) (lf 12470512450370236071954) (lf 100066027552796) (lf 102815008792731)) (node (lf 15637815465) (lf 1908965) (lf 133053390143546) (lf 15637815465)) (node (lf 1499191) (lf 1693419988130267192) (lf 1499191) (lf 1499191))) (node (node (lf 43431850270727) (lf 99135754527527676485877768) (lf 3482023) (lf 43431850270727)) (node (lf 88521357615255) (lf 14497235094) (lf 119857371365406) (lf 88521357615255)) (node (lf 12684992683) (lf 7047274537) (lf 126458467762266) (lf 12684992683)) (node (lf 101717107974297) (lf 3449251) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 82209907429036952849072136) (lf 15772377291) (lf 3375485) (lf 82209907429036952849072136)) (node (lf 10805829789) (lf 120960977617050) (lf 102266258800686) (lf 10805829789)) (node (lf 3288719377) (lf 129207784521898) (lf 15704457322) (lf 3288719377)) (node (lf 68723570860085) (lf 3244331) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 100066162573463) (lf 113813011087502) (lf 15369109520) (lf 100066162573463)) (node (lf 1368103) (lf 1585320401054597152) (lf 12214599734) (lf 1368103)) (node (lf 133603213631667) (lf 1666395090623021106) (lf 133603213631667) (lf 133603213631667)) (node (lf 385055) (lf 3457357) (lf 385055) (lf 385055)))) (node (node (node (lf 109962438312073) (lf 1630279) (lf 3506535) (lf 109962438312073)) (node (lf 120409073885339) (lf 133055538430163) (lf 10469769244) (lf 120409073885339)) (node (lf 11745468587) (lf 1612345848116297798) (lf 786499) (lf 11745468587)) (node (lf 100617327796375) (lf 68727329366077) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 11745239183) (lf 14564335817) (lf 3424627) (lf 11745239183)) (node (lf 87971601760398) (lf 66526963769429) (lf 126454441230366) (lf 87971601760398)) (node (lf 15906250925) (lf 108807751456828358694338600) (lf 1876064) (lf 15906250925)) (node (lf 12416524441) (lf 3473689) (lf 12416524441) (lf 12416524441))) (node (node (lf 5570256915) (lf 14027432139) (lf 3473789) (lf 5570256915)) (node (lf 10805813393) (lf 68725987057755) (lf 11677728814) (lf 10805813393)) (node (lf 11879702701) (lf 8389500973) (lf 11879702701) (lf 11879702701)) (node (lf 68723570745373) (lf 3211577) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 84628054252200188107210772) (lf 5436465169) (lf 9664692240) (lf 84628054252200188107210772)) (node (lf 127005875314855) (lf 106993846205060452603936802) (lf 128655075131446) (lf 127005875314855)) (node (lf 1482805) (lf 133605831098546) (lf 1482805) (lf 1482805)) (node (lf 1548465) (lf 3342675) (lf 1548465) (lf 1548465)))) (node (node (node (lf 1400975) (lf 15503794375) (lf 3441003) (lf 1400975)) (node (lf 14698373275) (lf 14832804051) (lf 133051376877596) (lf 14698373275)) (node (lf 12550791339) (lf 127008828350631) (lf 13825253454) (lf 12550791339)) (node (lf 1515577) (lf 1711436585126035516) (lf 1515577) (lf 1515577))) (node (node (lf 113811198713999) (lf 1663051) (lf 3375481) (lf 113811198713999)) (node (lf 53328528793629) (lf 14564368537) (lf 10604216350) (lf 53328528793629)) (node (lf 97318524510375) (lf 1630362445917274154) (lf 1015904) (lf 97318524510375)) (node (lf 4094124075) (lf 3178789) (lf 4094124075) (lf 4094124075))) (node (node (lf 116560313417877) (lf 15906611405) (lf 85771570872336) (lf 116560313417877)) (node (lf 352291) (lf 68725987057741) (lf 128654538260526) (lf 352291)) (node (lf 11879686289) (lf 202317388120144) (lf 11879686289) (lf 11879686289)) (node (lf 12685107357) (lf 3244351) (lf 12685107357) (lf 12685107357))) (node (node (lf 7969822186296669536392) (lf 114912791199888) (lf 102264782405656) (lf 7969822186296669536392)) (node (lf 3825541159) (lf 128658297356515) (lf 12482797626) (lf 3825541159)) (node (lf 7852236853) (lf 68727597867093) (lf 7852236853) (lf 7852236853)) (node (lf 1450145) (lf 3375457) (lf 1450145) (lf 1450145))))) (node (node (node (node (lf 1161964990027153414) (lf 811075) (lf 3514795) (lf 1161964990027153414)) (node (lf 50031738724379) (lf 50033483997203) (lf 10201563160) (lf 50031738724379)) (node (lf 11342766217) (lf 893029) (lf 15369453626) (lf 11342766217)) (node (lf 16443187381) (lf 66528306077785) (lf 16443187381) (lf 16443187381))) (node (node (lf 42333143965709) (lf 7047028807) (lf 3408241) (lf 42333143965709)) (node (lf 85837127663781805736230924) (lf 14564253847) (lf 102265185058846) (lf 85837127663781805736230924)) (node (lf 4094009387) (lf 1908841) (lf 13825409102) (lf 4094009387)) (node (lf 66524279021593) (lf 3293443) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 1187857) (lf 129207314800843) (lf 3506553) (lf 1187857)) (node (lf 53328528777233) (lf 1558296054712647706) (lf 786467) (lf 53328528777233)) (node (lf 96768768655502) (lf 129758144512170) (lf 1876088) (lf 96768768655502)) (node (lf 103366643761306) (lf 3326245) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 10671562903) (lf 114363102478534) (lf 113259361976336) (lf 10671562903)) (node (lf 1482921) (lf 1585320401323098192) (lf 12214362166) (lf 1482921)) (node (lf 102816619602099) (lf 1666395641519816786) (lf 102816619602099) (lf 102816619602099)) (node (lf 483359) (lf 3342661) (lf 483359) (lf 483359)))) (node (node (node (lf 40133852274697) (lf 1745097) (lf 3359079) (lf 40133852274697)) (node (lf 120407194837147) (lf 16309199059) (lf 102265050841116) (lf 120407194837147)) (node (lf 1400875) (lf 1941733) (lf 12483231802) (lf 1400875)) (node (lf 3825655859) (lf 1693419988130136120) (lf 3825655859) (lf 3825655859))) (node (node (lf 43432789811215) (lf 14027399367) (lf 3506545) (lf 43432789811215)) (node (lf 88521357615247) (lf 14497136790) (lf 10603986974) (lf 88521357615247)) (node (lf 11611234445) (lf 8121032777) (lf 133055537627226) (lf 11611234445)) (node (lf 12416639145) (lf 3482023) (lf 12416639145) (lf 12416639145))) (node (node (lf 6493974569610265067656) (lf 1679437) (lf 3391869) (lf 6493974569610265067656)) (node (lf 10805829785) (lf 120960977551514) (lf 11677491246) (lf 10805829785)) (node (lf 3288702993) (lf 1941613) (lf 16241361010) (lf 3288702993)) (node (lf 68723570860077) (lf 3309867) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 1253401) (lf 1712209) (lf 128652524994576) (lf 1253401)) (node (lf 88858040197222780681601030) (lf 12986944727638820388896) (lf 12214640694) (lf 88858040197222780681601030)) (node (lf 102266796671155) (lf 134156727894226) (lf 102266796671155) (lf 102266796671155)) (node (lf 1432176570965278750) (lf 3359055) (lf 1432176570965278750) (lf 1432176570965278750)))) (node (node (node (lf 1171597) (lf 56630151028807) (lf 3211625) (lf 1171597)) (node (lf 12550660251) (lf 5973385299) (lf 15369207836) (lf 12550660251)) (node (lf 129204361732267) (lf 1612345848116297766) (lf 15704342595) (lf 129204361732267)) (node (lf 101167352135846) (lf 1711436585663037532) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13892722831) (lf 15638077641) (lf 3473779) (lf 13892722831)) (node (lf 87421510402190) (lf 53332287332377) (lf 128653464518686) (lf 87421510402190)) (node (lf 15906349229) (lf 128108407095464) (lf 15704342624) (lf 15906349229)) (node (lf 833265998702641304) (lf 3522841) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 15944596496403) (lf 15906480331) (lf 3506557) (lf 15944596496403)) (node (lf 10805780625) (lf 53332555816989) (lf 11677769774) (lf 10805780625)) (node (lf 97318524526737) (lf 130307900154029) (lf 97318524526737) (lf 97318524526737)) (node (lf 11658617006051033448476) (lf 3244349) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 84628054252200188107210760) (lf 6510223433) (lf 86871619387416) (lf 84628054252200188107210760)) (node (lf 127005875364007) (lf 106994141352965631956762658) (lf 133053121708086) (lf 127005875364007)) (node (lf 3825639475) (lf 2007157) (lf 3825639475) (lf 3825639475)) (node (lf 1548449) (lf 3359067) (lf 1548449) (lf 1548449)))) (node (node (node (lf 1663119) (lf 15503843527) (lf 3457387) (lf 1663119)) (node (lf 1286173) (lf 16443416787) (lf 10469998620) (lf 1286173)) (node (lf 129205167055019) (lf 127558852821190) (lf 15369617486) (lf 129205167055019)) (node (lf 31339772813337) (lf 3162371) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 11745353871) (lf 50033081294923) (lf 3408249) (lf 11745353871)) (node (lf 53328528793625) (lf 14564270233) (lf 11677319203) (lf 53328528793625)) (node (lf 97318524510351) (lf 1630361895557480490) (lf 15436914790) (lf 97318524510351)) (node (lf 4094124059) (lf 3195173) (lf 4094124059) (lf 4094124059))) (node (node (lf 1237015) (lf 1695823) (lf 86871082516496) (lf 1237015)) (node (lf 417827) (lf 68725987057693) (lf 133052584837166) (lf 417827)) (node (lf 11879653521) (lf 202317388120112) (lf 11879653521) (lf 11879653521)) (node (lf 12685058205) (lf 3350935) (lf 12685058205) (lf 12685058205))) (node (node (lf 7969822190145161576584) (lf 114912791167120) (lf 113259898847256) (lf 7969822190145161576584)) (node (lf 3825606697) (lf 133056343867619) (lf 113262180548666) (lf 3825606697)) (node (lf 12416622771) (lf 68727597867061) (lf 12416622771) (lf 12416622771)) (node (lf 103366442483872) (lf 3408225) (lf 103366442483872) (lf 103366442483872))))) (node (node (node (node (lf 4764852231) (lf 696393) (lf 3539297) (lf 4764852231)) (node (lf 10404224882845128286226) (lf 63227623530515) (lf 86871887822876) (lf 10404224882845128286226)) (node (lf 15637749927) (lf 958565) (lf 126456320278586) (lf 15637749927)) (node (lf 16443220149) (lf 66528306077753) (lf 16443220149) (lf 16443220149))) (node (node (lf 95118293082253) (lf 5973352521) (lf 3441009) (lf 95118293082253)) (node (lf 6936696433977169445004) (lf 14161600663) (lf 10603749406) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 8121032807) (lf 13825441870) (lf 4094042157)) (node (lf 11511025036863824265240) (lf 3326211) (lf 11511025036863824265240) (lf 11511025036863824265240))) (node (node (lf 26939175837705) (lf 14698537163) (lf 3187075) (lf 26939175837705)) (node (lf 53328528744465) (lf 1558296054712582170) (lf 15704342563) (lf 53328528744465)) (node (lf 96218677297294) (lf 129758144315562) (lf 1876092) (lf 96218677297294)) (node (lf 102816283967642) (lf 3211559) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12282175639) (lf 114363102478478) (lf 119856431841296) (lf 12282175639)) (node (lf 1482925) (lf 1585320401323098144) (lf 113261912113206) (lf 1482925)) (node (lf 133602945179827) (lf 1666395641519816754) (lf 133602945179827) (lf 133602945179827)) (node (lf 450607) (lf 3342663) (lf 450607) (lf 450607)))) (node (node (node (lf 92919001391241) (lf 1745101) (lf 3408231) (lf 92919001391241)) (node (lf 12550643867) (lf 133605361361107) (lf 113260167282716) (lf 12550643867)) (node (lf 10994520702001000833058) (lf 2007269) (lf 12483264570) (lf 10994520702001000833058)) (node (lf 3825655847) (lf 1693419987324829752) (lf 3825655847) (lf 3825655847))) (node (node (lf 43433863553039) (lf 15638012103) (lf 3539313) (lf 43433863553039)) (node (lf 87971601793174) (lf 14094483606) (lf 10604027934) (lf 87971601793174)) (node (lf 15906218155) (lf 8121032745) (lf 14630715482) (lf 15906218155)) (node (lf 12416639129) (lf 3383707) (lf 12416639129) (lf 12416639129))) (node (node (lf 7674638256168252850316) (lf 6241787981) (lf 3416479) (lf 7674638256168252850316)) (node (lf 10805829777) (lf 120410617757850) (lf 113261375242286) (lf 10805829777)) (node (lf 3288670225) (lf 8389501035) (lf 1015928) (lf 3288670225)) (node (lf 68723570860061) (lf 3211569) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 84626873552489231146975240) (lf 6510223439) (lf 133050571571216) (lf 84626873552489231146975240)) (node (lf 100617059377319) (lf 1859683) (lf 15369420854) (lf 100617059377319)) (node (lf 133053122248883) (lf 134156727894194) (lf 133053122248883) (lf 133053122248883)) (node (lf 1548473) (lf 3408207) (lf 1548473) (lf 1548473)))) (node (node (node (lf 1400973) (lf 56629748359175) (lf 3342697) (lf 1400973)) (node (lf 14698143899) (lf 7852433491) (lf 126454307012636) (lf 14698143899)) (node (lf 12550774955) (lf 1612345848116068390) (lf 119860592590926) (lf 12550774955)) (node (lf 101167352135830) (lf 1711436585663037500) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 96217938927759) (lf 14027399305) (lf 3342709) (lf 96217938927759)) (node (lf 1318945) (lf 53332287234073) (lf 133051511095326) (lf 1318945)) (node (lf 8707709976289488486540) (lf 1630362445917470794) (lf 16241279072) (lf 8707709976289488486540)) (node (lf 1531963) (lf 3244315) (lf 1531963) (lf 1531963))) (node (node (lf 29139004497941) (lf 14832771277) (lf 3383707) (lf 29139004497941)) (node (lf 725166411895472272) (lf 68725718605853) (lf 15369355310) (lf 725166411895472272)) (node (lf 11879702697) (lf 130307430383788) (lf 11879702697) (lf 11879702697)) (node (lf 12685107381) (lf 3277117) (lf 12685107381) (lf 12685107381))) (node (node (lf 84628054252200188107194376) (lf 53331750363153) (lf 95667712540696) (lf 84628054252200188107194376)) (node (lf 100067236446375) (lf 106994141370980030466244642) (lf 12214796342) (lf 100067236446375)) (node (lf 4094107701) (lf 68727597867123) (lf 4094107701) (lf 4094107701)) (node (lf 1515697) (lf 3473755) (lf 1515697) (lf 1515697)))) (node (node (node (lf 1400987) (lf 126457663258823) (lf 3506539) (lf 1400987)) (node (lf 33537051025429) (lf 14295916693) (lf 10603487262) (lf 33537051025429)) (node (lf 15772016811) (lf 127558852821158) (lf 126457662455886) (lf 15772016811)) (node (lf 31339772715033) (lf 3187075) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 13892837519) (lf 58829174317131) (lf 3424633) (lf 13892837519)) (node (lf 53328528793617) (lf 119311240331416) (lf 12214255651) (lf 53328528793617)) (node (lf 97318524477583) (lf 130307900334283) (lf 15704342629) (lf 97318524477583)) (node (lf 102816351084699) (lf 3227941) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 30238247673875) (lf 1504246261309063238) (lf 95667175669776) (lf 30238247673875)) (node (lf 811043) (lf 121510733455517) (lf 11677925422) (lf 811043)) (node (lf 797232803100295312) (lf 202317387923504) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12684992669) (lf 3547567) (lf 12684992669) (lf 12684992669))) (node (node (lf 1269787) (lf 114912656949392) (lf 119856968712216) (lf 1269787)) (node (lf 7046832169) (lf 133056612303075) (lf 119859250413626) (lf 7046832169)) (node (lf 12685058227) (lf 68727329169461) (lf 12685058227) (lf 12685058227)) (node (lf 581699) (lf 3440993) (lf 581699) (lf 581699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1546234814b09a5 0x8422a9c26f04bd 0x115c20645558466 0x1566220843e8aaf) (w 0x109e21f8441084d 0xc72119c233057d 0xaf410842bf85f2 0x10fc22083fe857b)) (q (w 0xe342aec2eb0ab7 0x158619383888abf 0xc4c2b1c5570875 0x11722b2c3270ac2) (w 0xfe41e1456784f2 0x15a610480e107c6 0xcd2208c3ad0821 0x94c2aa456b820e))) (q (q (w 0x155622b842284a7 0x12922b6c16b0381 0xbaa2b7c4a1023a 0xf422b8c279018e) (w 0x1a405a43d1888e 0x6160c283828ae7 0x72e1be81cb072d 0xd6c2bac5550819)) (q (w 0xd3c19383170aef 0x50c00e83468af3 0x15f60fc80b28af7 0x3a22bfc0f5063d) (w 0x113c1fe45818362 0x1940574583889a 0x161e03280b28b0b 0x2c22c4c5850941)))) (q (q (q (w 0xf4264458b8086 0x163e01e84e08b1b 0x100a2c8c3af0895 0x10ac1f84593880a) (w 0x16560f084a487e3 0xfec2cbc45707e9 0x166e10e82648b33 0xaf22c0c1b30b01)) (q (w 0xfc28c42bd8576 0x167e08981428b3b 0x2d22d0c44f0899 0x54c07445a38086) (w 0x169e2a384e10b4b 0x169e2d3815709c1 0x3a22d4c3e10411 0xea41e245ab8a8e))) (q (q (w 0x1040a343a981c2 0x16b601e80b0878b 0x16be0e1801f0381 0x16c61d783ed04c5) (w 0xfea2d9c11d068d 0x160c17645b18b62 0x16de17c83448b6b 0xfec2dcc45707d9)) (q (w 0x12840f284ca8b77 0x7ac0f184a48b7b 0x3d419045bd8b7a 0x16fe19383168643) (w 0x15d41b045c18966 0x15d625983270b82 0x170625b82f10969 0x12e202dc18100b5))))) (q (q (q (q (w 0x46c0a145758aea 0xeb421445c38082 0x14ec16b8528875b 0x4d41a345298926) (w 0x83c13f45c58256 0x115c20c45c7841a 0xd6c213838e8b93 0x38c07381b4884f)) (q (w 0x8ec14082ce8b97 0x173e22084328b9b 0x10c22e8c5550831 0x174419c45d388ae) (w 0x174c21145d586b6 0x10c62c884308baf 0xcea2c8c55b05d9 0x11422e8c35f0ba2))) (q (q (w 0xeae21f83990756 0xe7221fc5a10879 0xae41c64451888e 0x176e1bb84b88bb3) (w 0x17761b385d30875 0x122edc5db0975 0xce21cec39f073a 0x10921cfc3af0832)) (q (w 0xa6c17143af8b42 0x10661a6839a85c7 0x16442ecc1a10bb1 0xc2417e45918572) (w 0x177e16e839485fb 0x12022f0c0210695 0x178e29c81a1019a 0x179600d801d0695)))) (q (q (q (w 0xbb42f3c55b071d 0xfb62aa83ec8bd3 0x2c22aac11d0285 0x10722f5c01f0036) (w 0x4c40a1441d8856 0x4040a1412b8256 0x10cc220841a8263 0x9e419385e88867)) (q (w 0x17b61a7839a8bd3 0xd7a2f7c291059d 0x87413545f1869e 0x17d600c82668be7) (w 0x17de0a1801f0161 0x50a2fcc04304cd 0x47c0a345fb803e 0x17fe021826a8bfb))) (q (q (w 0x824002845107c1 0x154006800908a3 0x304039807500b2 0x30601880b080e7) (w 0x71a300c2ef06dd 0xc2417d460382d6 0x181613c82ea85f7 0xdb2303c4050859)) (q (w 0xa3e14782cb0546 0xdca304c1590285 0xc6c17e460b82d6 0x2c0d280748c1b) (w 0x184601082c88c1f 0x9bc13085bb05c9 0x18561a783368c27 0x185e1208081058d)))))) (q (q (q (q (q (w 0x61e0c181870381 0xc9c15c855d071d 0x186610e82ae8abb 0x51a30dc2d3058d) (w 0x842fa41318262 0xb142cc82e68beb 0x181e30384028c3b 0x2c230fc16b06dd)) (q (w 0xa442684621811a 0xbac2dd825e8c47 0x189e137835a8c4b 0xb9a301c1210c05) (w 0xf9410446298572 0x18ae0f484c887cb 0x16f430582ef0ac9 0xae4269456589b2))) (q (q (w 0x19c03484770aca 0xa8415482ab0426 0x9fa2b2c4df06ea 0x1a40598267019e) (w 0x5ac10785bd007e 0x128213fc56506e2 0x11dc032856583d2 0x113c21e85d90c17)) (q (w 0xd341698395089a 0x134c27083750992 0xe3a316c2a10556 0x136419383130ac6) (w 0x68415782130c5f 0x1ac01f826a8c63 0xaec23b8631054a 0xdb417784c90562)))) (q (q (q (w 0x18ac250406b8c5a 0x11dc0d0862e854b 0x84c26482a500ca 0x182a315c2ab0552) (w 0x1ac155862b0572 0x18b41b682ef0992 0x1ae268827f09be 0x134a13fc5770625)) (q (w 0x9bc213406b80d6 0xd3426481a1064e 0x1a42de442788ee 0xdc426f842702d6) (w 0xac415082bb09a6 0xaee26c82af0552 0x109e193826f04fd 0x1ac267821f0575))) (q (q (w 0x25c04d85bc80d7 0x87a035c06b059e 0xdb415082a90492 0xb92035c06b067e) (w 0xcfe1ad82bb8c0e 0x154a097c12f06ad 0xe54226844f07de 0x8ec269834d05a6)) (q (w 0x874267812f0696 0x135c10782a90426 0xdb427082a106ea 0x4be268806b05f2) (w 0xa8c0978611051d 0x1ae03582f906da 0xdb41b981830705 0x1282107c4d7025f))))) (q (q (q (q (w 0x9e40f4845f0072 0x103422b842306b6 0x84c26f83270626 0x1364264826504ce) (w 0x84c15882a884cb 0x137c1938427067e 0x994267826f051f 0xfc2de426589b2)) (q (w 0xa3c26c42a184ce 0x5ac15084cf04de 0x99617782d304ca 0x78426581870705) (w 0x180a147c4d70992 0x137a150c2a10bea 0x133c137835b064e 0x113c212828f0542))) (q (q (w 0xdc41ba8395089a 0xd34107834104ca 0xb4c26c825904aa 0x135c035821109c2) (w 0xb24268420f89a6 0x84412d8255041e 0x4ba107c4d700d6 0x135c035820f05f2)) (q (w 0x4be2cc82e880d7 0x1592107c28d0421 0x99612c8267007e 0x7a403f80b70b11) (w 0xfdc20082c505d2 0x10a415c842b08ee 0x133c137835b067e 0x1ac140834d04ca)))) (q (q (q (w 0xb4c26c84df064e 0x87c156426589c2 0xac415c847700ce 0xa84267826f067e) (w 0x138416982650992 0x137c193834d04b2 0x135c10784d909a6 0x954107426580d6)) (q (w 0x188c03584d704ca 0x111c1f0420f80d6 0xc4a132c2090812 0x6f4265428f864e) (w 0xfd4090839b058a 0xfec202845708aa 0x133c13782e50806 0xbe41a582810b36))) (q (q (w 0x1e20dec4e105a6 0xff415382e9016e 0x113419a844f063a 0xe0c0c4839501ca) (w 0xe520c4c375030a 0x3da150c35b075e 0xcd4074831f02ce 0xb26090816c8547)) (q (w 0x39417c831f01e6 0xa9c0cc82c88627 0x160418981070646 0x6241b782a301ca) (w 0x166c23b84cf04de 0xb4c0de82b10572 0x9641aa834b09c2 0xd3426b821104aa))))))) (q (q (q (q (q (q (w 0x137c10782f900d6 0xc8a0c4c06b051a 0x188a0dec31d0ad6 0x1ae269806b0312) (w 0x8220c4c27908bd 0x156c1c4420987c6 0x9842dd82e8841f 0xa8e2d882ea84b3)) (q (w 0x132a164c09b059d 0x8c1a1431383c2 0x13621aac3450683 0xbe41a0428f851e) (w 0x3ac18a43418b6e 0x2bc00c80b286e3 0x616187818487c3 0xcd2187c30f0705))) (q (q (w 0xc341ab43358616 0x8660ff821886af 0xe02199c3030665 0x3740b14381860e) (w 0x36606c80ec81bb 0x43a076c2030515 0x37c17a410f81b6 0x80e06f82f282c7)) (q (w 0x17f2145c0df05ed 0xe9400242f3807a 0xbde1d3800485eb 0x121c1c3a10009) (w 0xeec07040058746 0xe8e1de80e08743 0x3821d2c3bf01c1 0xf0c07043a78782)))) (q (q (q (w 0x7b61ed81ec81c3 0x942115c3e90455 0x1104115425187d6 0x94621582508457) (w 0xed21d8c3df0761 0xf7c1dc43b587be 0xeee22384088773 0xe0a1dec4470791)) (q (w 0x11241d143838892 0x1621c80048747 0xe9a1d2c4390749 0xfe417a43a78842) (w 0x8261fc820885eb 0x58a17bc3dd05ed 0x8141014163840a 0xa2e102828a8407))) (q (q (w 0x80a0b1c30102c5 0xc0414542038602 0xbfe18482fe8517 0xc060f080690991) (w 0xdca113c2270ad1 0x185a14ec36f053a 0xb413043bf85ae 0xd7c1d783968783)) (q (w 0xf261ba861e8787 0x16f21edc5a1081d 0x97a180c4cb0602 0xe321eec35b07da) (w 0xd442b443ab8756 0xd3c1ad43df86a6 0x3b610380ec87c7 0x862103c4d701d1))))) (q (q (q (q (w 0x3f41c54219800e 0xe521f4c32f06c2 0xa4c15443eb869e 0xfd610183668553) (w 0x866130821904bd 0xb321a1c2f90685 0x100e05883f9803a 0xb9a202c3a9082d)) (q (w 0x10361cc84098b06 0xb321f5c37707d5 0x1ea207c09b0496 0x8bc18f407b80b6) (w 0x5fc0b7422f8646 0x71220bc1c7038a 0x109e0908421811e 0x10a60ec81190389))) (q (q (w 0x836106821b0551 0x86e0b0828106d1 0x652154c23b0599 0xb74174442b82d6) (w 0x110616d83e48873 0xb7e17082df0421 0xb8604680c90805 0x94a201c5830735)) (q (w 0xef408742538532 0xc9418e43bd8742 0xb9c2cc82c6888f 0x5ac08c81c08893) (w 0x113e2c9841e889b 0xf8a108c2570421 0x994145445784de 0x15961dd83a08aa7)))) (q (q (q (w 0x32405845698516 0x87418e456b8072 0x16061d183ce8aef 0x160e13c80c505d1) (w 0xba42c4c60706bd 0xd2c00d82668b63 0xb322dbc4cf0492 0x166a2ddc2450bea)) (q (w 0xddc1cc459b848e 0x8e611c81bc8c17 0x99a2adc55b05cd 0x8405842498492) (w 0x185e06584888c23 0x2c2311c23b04d5 0x181c175462b8bea 0xa64149462d86b6))) (q (q (w 0x8e611c831c8c5f 0x1c2107c20f05d5 0x181c1b046318012 0x18d613c86050c67) (w 0x100e16e840305cd 0x181231bc2bb06c1 0x103231cc2790b12 0x314206463b85ba)) (q (w 0x63406e440d85ba 0x80c1b28367050e 0xea41d0840b07a2 0xbbc18a40dd87be) (w 0xa1e1bb83aa831b 0x70a1e8c10f0671 0x86e04982cb0436 0x18f61be837b07bd)))))) (q (q (q (q (q (w 0x73c197832d01b9 0xe242b081d303a2 0xe641f58395071a 0x16841fd85d306ee) (w 0x3761ff855907fa 0xf7c1dd817507e9 0xb6c196834f0b52 0xe242b0839705b2)) (q (w 0x174c1bb8399071a 0x15641fe85a107f6 0x6941c7417587fe 0xcb41b042d9865e) (w 0xbe40de427584ea 0xd3c1a384f287eb 0x98411d85a9869a 0x18fe1d683f106be))) (q (q (w 0x11e2320c11d09e5 0x190e06684f70572 0x11e22c2c58508f1 0x190c2c2406580ca) (w 0x1612321c4f70572 0x190c31c8571016e 0x13e42d4863f0802 0x1184273814b04e2)) (q (w 0xfc00e801b0032 0x163427580290062 0x163615c84f68b0b 0x18fe245808d09d1) (w 0x164c17380c300c9 0x16a41cd464388aa 0x190e32184f9039e 0x19627b82b900c9)))) (q (q (q (w 0x122c01082d50c86 0x138c04b84e90112 0x190e2758095003e 0x16a2322c10d0285) (w 0x2ca320c34f0c82 0x16142308643019e 0xb74169863e8c87 0xcb419783de8c7f)) (q (w 0x52c2fd84c88c8f 0x17ee32185850292 0x74427a82830c8d 0x18f427883990686) (w 0xd841a6832d064e 0x13b425f84e506be 0xd8419785f109e6 0x10041d684f70bf6))) (q (q (w 0xb1c11d83fd0b42 0x1fc04b84e9058a 0x9e417483fb0b2e 0xa0e27c863f0c86) (w 0x13ac14180890915 0x122c06284ea8507 0xa0e32182830112 0xfd417a821709e1)) (q (w 0x8ac038821300aa 0x13cc0708221001a 0xd4c31e84f50c8e 0xdec1bb837d069e) (w 0x1394277840d0736 0x16841ff84ed097e 0x101c1da860f07fa 0x122c16e827905da))))) (q (q (q (q (w 0x33423c84f90196 0x13dc067846100ba 0x2dc05a84eb00ca 0x1762c282830162) (w 0x13cc264814b0be1 0x10360e281210236 0x103427181cf00b9 0xbb420083ad03ea)) (q (w 0xb74067846104f2 0x19427c80cb0916 0xa0c05880b7016a 0x182202ec4eb0b0a) (w 0x5fc0e34065823a 0x13bc0744283838a 0x103616a861c85db 0x712223c2ef088d))) (q (q (w 0x3e40a34585823a 0x183e08f85fb8262 0x166617385990585 0xffa30ec1690381) (w 0x3406382eb0456 0xe3c2b18316801b 0xe161c283948457 0xbb22b1c0f10281)) (q (w 0x19231fc1d903ae 0xfa40ba40658076 0xd9c0b081c10392 0xbbc17c84f506ee) (w 0x174c27684bf09ca 0x10b41ff855907f6 0xf0425143e98b26 0x13a4122809909ce)))) (q (q (q (w 0x16e411d807f0c36 0x24c24542458b2e 0xba416982dd09d2 0xbb2122c24507f6) (w 0x51a1e0c1b10366 0x314243464381d6 0x9e42da85ec8c93 0x192e0fd81428b6b)) (q (w 0x2d20e3c193038d 0x18bc15640b5812a 0x193604a80b08c5f 0xb3c166829b0421) (w 0x60c0b64211845a 0x192a0b6c37306da 0xab20c1c0b3003e 0x105a116c26904a6))) (q (q (w 0xae42f442538236 0xdb60fa81c48537 0xf42b945e98236 0x193e07a81988c97) (w 0xc74191810701ed 0x194612d835681ef 0x99a329c21d0645 0x65a108c26b0422)) (q (w 0x68414d465582e2 0xc2c2bb853c8537 0x8b430c430b8612 0xdaa116c21d0be6) (w 0xd222e6c33d0b9a 0x90e12182cd04b6 0x167209ac13506ad 0xb321a4c27904e6)))))))) (q (q (q (q (q (q (q (w 0x10fc1cb459d85a2 0x186609b80e8887f 0x28e04180550145 0x9561a282550695) (w 0x128a316c26f0c59 0xb9a32bc1eb03ce 0x9bc130465985ba 0x6fe0df85e08cb7)) (q (w 0x9541a281350389 0xb1a0dfc1bf026b 0xf32097c2d5025e 0x3a2087c10f05ea) (w 0x55c2d243cd8a86 0x197628280e88b4b 0x197e27f81e109d1 0xc4a2cac5950945))) (q (q (w 0x640a1431383ce 0x7a40f284e28cc3 0xa9632b82a48cc7 0x712332c095015d) (w 0x19a604a86678236 0x45c335c0950389 0x1982334c669040e 0xc4c32e85ad0226)) (q (w 0x1740f381e10cd2 0x198e33185948cd3 0x444336c6610389 0x19c625880e90cdf) (w 0x19c40f4866f0781 0x7e433482a50cc6 0x6c40d981f703de 0x12c407441b1835e)))) (q (q (q (w 0x17c41f682608367 0xe2a1e0c2730482 0x12dc2e085db0bba 0xfb625c816102d6) (w 0x12da21fc43f0715 0x10fc1ba85db06de 0xd3c1f681c10392 0x12e419384b50976)) (q (w 0xdbc14e818487db 0x10fe2ad838c830b 0x966138824104b1 0x40e08481030281) (w 0x712084c5570629 0x1272095c1110256 0x18e22adc2d305aa 0x30c23b45dd8296))) (q (q (w 0x30c24646698912 0xae423f466f88f6 0x642be447f8a5e 0x7e4057452f80d2) (w 0xa8a297c52f00d2 0xae428642a384e2 0x19ce13c855c8afb 0x13642698675818e)) (q (w 0x19de26f847708be 0x19e628082d50919 0x19ee0f0852f00b9 0x142233ec06100e5) (w 0x94411d834307a2 0xd5c1cd81d5004a 0x8240b1824d05b6 0x3841eb83cb0776))))) (q (q (q (q (w 0x5341d383a50742 0xcb428586470c72 0xb641be837706f6 0x16842ac85d9071e) (w 0x10041fe83ff0b92 0x9e42b8850707f6 0x66c15c850f0ce6 0x130428184fb0b96)) (q (w 0x79c28681b108f6 0x96297867b09c6 0x9361d4840b02c5 0x982128c24104bd) (w 0x9428042618482 0x31c28040258cf6 0x19ec0d8847b004a 0x56401b85f6804b))) (q (q (w 0xc4c0128463019e 0x96297867b09c6 0xde2e485d30b99 0xa0419e843306d5) (w 0xb4416682cb0476 0xbc401b83fb05d2 0xc4e04c81c4806f 0xd0e26881e709d1)) (q (w 0xe9e26981e709d5 0x156c24882dd0a61 0xf461bb852c8797 0x254058801b0389) (w 0x940fc81ef07af 0x105e00d8416804b 0x105c219c01d0bdd 0x106220bc2a50162)))) (q (q (q (w 0x136c1fe83470b42 0xd24062825905d2 0x156c244845f099e 0x7401f80310b1e) (w 0xe9c0f380290036 0x7240ed805d0162 0xf5c20b8343054a 0x79c2304343854a)) (q (w 0x2541a1434988be 0xacc1f44343854a 0xd3408e834509e2 0xd7c27983270c8e) (w 0x10041d685f106c2 0xf5e0b9827905d2 0x17921f4c11b0281 0xfec25a8557031a))) (q (q (w 0x31425582e904b2 0x94c137845d0bde 0x12a40148033003a 0x46c2e181430cc2) (w 0xc9c25d84ad05ba 0x3ac07884b90966 0x7640eb81b307d2 0x6c4243834303fa)) (q (w 0xbe406e84b681e3 0x12cc159856f068a 0xc9c32384b5069a 0xeb41b085f106be) (w 0x31413c82e90802 0x12e425d84ad05ba 0x54c22e81b302e6 0x3c40a4815702b2)))))) (q (q (q (q (q (w 0x129c257848708ea 0xd0c09c81b7093e 0x11841eb82ec81e3 0x5240ab815902a6) (w 0x63627684bf09ca 0x118212cc01d0b51 0x189c13c84e700ca 0xe6c22983ad06b6)) (q (w 0x158c278832704b2 0x13e427b811d0286 0x18fc0e4834309d6 0x3c028406583fa) (w 0x9e427384610076 0x164c174826d04de 0x19427985ed08aa 0x6340fe81c90c7e))) (q (q (w 0x13e427580bb05ba 0x122c23c81b109ee 0x1961a180f103d2 0x1934078c03d0685) (w 0x3c60788064831b 0x196078864d00c9 0x7a423a808b0b59 0x3c6032834308f2)) (q (w 0x9660d981e905d9 0x76c0fe813d0841 0x3c40d880650686 0x23e0478064827b) (w 0x55c12c816904a6 0x6c40ed81fd02a6 0x3c603280f10686 0x76c078808f0385)))) (q (q (q (w 0x22c058408f80ca 0x196032813d011e 0x22e12082730ba1 0x14a2047c34d0b65) (w 0x7a427540f18796 0x23c25a413d895a 0x16cc12281c4811f 0xd341a784f3023a)) (q (w 0x2f415c82790c72 0x13dc27c813d08c2 0xd0c0fe814902b2 0x9160f4818d00ca) (w 0x9140bec17d0b5d 0x46c081424583ae 0xd0c03681b50207 0x50a0dac24500ca))) (q (q (w 0x13cc08e85b3003a 0x16841cd85ed069a 0xae416e82e707fa 0x13dc09e848b017a) (w 0x6d40fe81c903b6 0x7a40c680650686 0x9620dac1e909f2 0x9140da815302ae)) (q (w 0x18e20dac18d0686 0x18f2122c2b9018e 0x156413a838d05b2 0x15c420083ff075a) (w 0x4f40d082b9048a 0x56422e84bb0972 0x128c03283430292 0x6d425784a7093e))))) (q (q (q (q (w 0x5f40fe4259831a 0xcc0a1417d83ae 0x40c33842b38236 0xb6c1cd81c903fa) (w 0x9140a680e10412 0xdec1be832d0c8e 0x15641c682d9071e 0x15c41fe83ff0b42)) (q (w 0xae40be82b308ba 0x12e425d813d0342 0x127c25180650686 0x6340da84af094e) (w 0x23c1af406584b2 0x93c113408f8be2 0xd6c09380fd02ee 0x40e1ae8397072a))) (q (q (w 0x5f613d820b04f9 0x113c0c6c26f05d1 0xc9c1ae41b58c2a 0x93e12084aa844f) (w 0xb2a12cc241058d 0xa74187427b8126 0xec133427d86de 0xb2e0d88078853b)) (q (w 0x198a11ac2350669 0xbb60f081b700ba 0xc52187c431072d 0xc521a1c4350822) (w 0x6c0a043d787b6 0x5c60b8819487b7 0x11d425c82b90959 0x192c01e818287d3)))) (q (q (q (w 0xbb40f283e900d2 0x134c15c84de8307 0x60e0f1818308ee 0x334208c06307c1) (w 0x2ca20cc4c9082f 0x17403180cd007a 0x78c0f081830832 0x121c13c84388833)) (q (w 0x2dc06a80d108ba 0x16940ef81fc8863 0xa7c0c0805b0366 0x104c2c984310596) (w 0x3d42598327062e 0x66410980eb01de 0x19c1558197055a 0x12c425684bb0972))) (q (q (w 0x6c420c85950b7a 0x6dc15881e50306 0x77c0ee81b28307 0x106608f857a8827) (w 0x15ca0a2c3db0289 0x8c400843db812a 0x198a008c2ad00fa 0x31c14d4435807a)) (q (w 0x43e06d810e8537 0x18f21efc30507bd 0x9dc0064305860a 0x334218400d856e) (w 0x149c138847284ef 0x10e60e784028863 0x10e2227c01f0ae5 0x6a407444398306))))))) (q (q (q (q (q (q (w 0xc341aa4491835a 0x6a410344a38612 0x16842f64207835a 0xc7c11783348a53) (w 0xc941098320845f 0x14be1a784ba866b 0x4da2adc26f0959 0x104c01384b5022a)) (q (w 0x30c25d8487069e 0x12b42b882eb08ba 0x60c2ad835b069a 0x11142c98443075a) (w 0x3d425984b9064e 0x6a40d981b108ea 0x794176814501de 0xd3c08a84b4826f))) (q (q (w 0x117401d84bb0286 0x12b40f281830ae2 0x164c22183ad06b6 0x6cc0d88475088a) (w 0x4dc25480ef0352 0x3d42598327071e 0x12e40c182ed028a 0x4b4027411583ca)) (q (w 0x15c422e803b0286 0x12a408a826d095a 0x6a423a81b3026e 0x11142c980ef0362) (w 0x12e41938183071e 0xbb40a280f50966 0x88c132411583ca 0xb942f6837b0516)))) (q (q (q (w 0xe6c1a883ab050e 0x12b425d848705ba 0x4540fe81c90826 0x16842c98315062e) (w 0x10ec21e84450aae 0x3bc0758183071e 0x12e419384af094e 0xbb40a280f50966)) (q (w 0x8c133411583ca 0x117401d8609025b 0x9b413782790952 0x5e42b24137895a) (w 0xd841cc828b01fa 0x155c1d685a1062a 0xff406e834f06a6 0xb9419f83fb0802))) (q (q (w 0x12ec24382dd026e 0x7f40e48413095a 0x12cc19381150336 0x129c24f84af0972) (w 0x3bc075818303ca 0x456176814501ea 0x15840ba81790ad1 0x2c209bc3ff0ab2)) (q (w 0x17da0bac03d0112 0x45608a8223807a 0xf4176844f0285 0x3f418284ba84cb) (w 0x16fc1b0838f042a 0xffc2ab83ad0ab2 0x83c31683fb0802 0x2dc075818305d6))))) (q (q (q (q (w 0x12e4193849f094e 0xbb40a280f50966 0x79413281150ab6 0x79413284a9095a) (w 0x117401d8268842b 0xbac302803b84da 0x8ac22282130b26 0x2dc0c181e5071e)) (q (w 0x84c01d422b864e 0x164c2df82eb0c0a 0x79421d84450aae 0x4dc084403b8306) (w 0xb9c1a7835307f6 0x60c0e782dd0872 0x159c1b04109864e 0x100423a83ad01aa))) (q (q (w 0x42417382d901fa 0x2dc0c1803b05ba 0x794257849f094e 0x4da01dc22b064e) (w 0xd6c0a6834f0726 0x155c1d6831506c2 0x69410783fb0802 0x117423a82790ae2)) (q (w 0xec24380d301a2 0x127c25380b70306 0x12b419381e5095e 0x12e408a80eb0976) (w 0xbb40a280f50966 0xee10a81e504ca 0x85401d822b0959 0x45413284b90966)))) (q (q (q (w 0x7940a280eb01ea 0xe4124403b85da 0x9bc13c84cf08be 0x16f40c182e504da) (w 0x4560f1803b036e 0x1344267826d0b75 0xe44169862706b6 0x78c01d811505a2)) (q (w 0x122417084d0842b 0x8ae16882dd05a6 0xe6c11d81bb0675 0xfc22f822b04ce) (w 0xd6c267826d04f2 0x85426d834f08ae 0x78c01d81b70b7a 0xd6c1158188842b))) (q (q (w 0x18c0574189872a 0x134433b80cb011a 0xb74169822b0912 0x6241a784db022a) (w 0xeb42c984d3042a 0x110c22285c90b42 0xc9c1c7843b087a 0x16f417681830622)) (q (w 0x78c01d84df036e 0x2341fc862080c7 0xb4c24484d10196 0x7f2046c2d105ba) (w 0xdbc24481910196 0xbe40e481cf063e 0xddc18284dd0736 0xc94197832d06ea)))))) (q (q (q (q (q (w 0x16842ac838f071a 0x60c08a83fd07fe 0x136426f84cd097a 0x16f4269808d00c6) (w 0x78c176803b036e 0xce416c824c815f 0xfec1ff85c90ab2 0x133c01c804e8313)) (q (w 0x117c136826f004e 0x11dc0c4857105ca 0x7340fe81b1040e 0x17b40e581c90376) (w 0x12f4176818307d6 0x78c1a784df09aa 0x6dc01d85bd0196 0x117c2fa856a804f))) (q (q (w 0x9b41378279099e 0x9c22a859305ca 0x6dc2de808d0306 0x19a2013c1e30076) (w 0x122421c80b70822 0x2bc26d834f004e 0x18c0db85bd09a6 0x9e176803b03c6)) (q (w 0x11e03b80470149 0x78c01d802709c1 0x18e1808198804f 0x29610b83c701b1) (w 0xc1408483a3001a 0x6940d1863b06a6 0x11dc22f81cf0872 0x32c06680cf0912)))) (q (q (q (w 0x12f40f08183016e 0x134c27084cd09aa 0xc9c0db85bd004e 0x2be0f1803b09be) (w 0xe8c14780a50629 0x7840c18305026e 0xc9c26684d5097a 0xfec2ab835309be)) (q (w 0xff42d0839902f2 0x7241a784db022a 0x23426c80af03fa 0x16f4270819b09a6) (w 0x9c0f1803b036e 0xc5413a8552814b 0xdec05280fb01fa 0xeb42d0860b0732))) (q (q (w 0xfec20083fd0aae 0xd441a784db022a 0x134c04684cd09aa 0xc9c0db85bd09c2) (w 0x2bc0fe81c909be 0x66c01d81e309b2 0xe431540a5804e 0x9bc13c84cf08be)) (q (w 0x29419f80d984da 0x60c26c8327015e 0x1384269808d09be 0x78c01d81b70b7a) (w 0xe4067862a814b 0x9bc13c84cf08be 0x3201cc4d304da 0xfd40a881a70426))))) (q (q (q (q (w 0x137411083cf07a6 0x5e41bb83050746 0x136c1b0838901fa 0x78419f834f06a6) (w 0x133426a84bd09ae 0x156420083ad09be 0x29401c82e507fe 0x9c26984e1011a)) (q (w 0xec0f181b70b7a 0x185c0fe400d8306 0xe1c1cc81c9039e 0xb941fe85a1001a) (w 0x1384269808d0072 0x16f426f80270336 0x60c0f181b70076 0xd9c1a084dc801b))) (q (q (w 0x5dc1d083bb0406 0xd4c1cc84db0372 0x78c26a84bd0be2 0x5241af834d0622) (w 0xac0254027801a 0xe1c01384e08077 0x16841fd85d303c6 0xb9420083ad07fa)) (q (w 0x1382013c32f0306 0xcb4013838d060a 0x78c26684bd065e 0xeb41af83ff0ab2) (w 0x5240c182e50802 0x10141994027801a 0x78c01384de8097 0x29611584e0804f)))) (q (q (q (w 0x81c0af810100c5 0x78c176800d036e 0x39c04685a680c7 0xe401380a500c6) (w 0x78c0db85bd001a 0xd82013c1e309a6 0x16f400681490072 0xaec01381e3036e)) (q (w 0x134c270808d0072 0x78c0db85bd0306 0x5240c18636804f 0x1384269808d001a) (w 0x137c19381b70b7a 0x3640f1802709b2 0x6dc2de81fb09a6 0x1122013c00d03c6))) (q (q (w 0x116c233808505aa 0x184405b80cb048e 0x117423280430306 0x794013800d02b2) (w 0x117423285f90476 0x79413c826f02b2 0xe61368027001a 0x9cc28c85f50ae5)) (q (w 0xbb401e815908d2 0xe41368027001a 0x11a4139851880c7 0xe403184ac810b) (w 0x190c2ba403983ca 0x5240f2821d0046 0x84c013800d0072 0x9c020826904ce))))))))) (q (q (q (q (q (q (q (q (w 0x236020802680c7 0x60c17282d30975 0xc9c25c40a583ca 0xc9419084b3015f) (w 0x15c420083ad06c2 0x5240c1806708ea 0x9c0ac845d0072 0x36617681e5001a)) (q (w 0xb2c15e80910485 0x31423a84ab090e 0x15c405285c1016e 0x155c2c9831505d6) (w 0x2bc1b08423085a 0x604075813b05fa 0x65c0cc84b302ce 0xe40a481830c9e))) (q (q (w 0x6a40ac845d0962 0x9c0ab81530366 0x24617681e5001a 0x6542fe816705fd) (w 0xc9c25980f5063e 0xa41b083250972 0x31c20082a3075a 0x36423a82130ae2)) (q (w 0x5240c1809100ce 0x6a40ac845d0072 0x9c0ab81530366 0x12b417681e5001a) (w 0x18e0f280630952 0x362052c6010629 0x3ac07a85750426 0x59c0cb8195018b)))) (q (q (q (w 0x6cc0d480390292 0x34013815702a6 0x3660f284ad05da 0x340a480c505d9) (w 0x3160f28039004e 0x60c2b8806708e9 0x79425682ed08ba 0x39e013800d02b2)) (q (w 0x12cc11785fd05fd 0x10041d68361064e 0x52404680c501ce 0x12b40ab84b90072) (w 0x18c006815902fa 0x12b404881e5004e 0xd5a01cc0d903ca 0x3a2031c34504aa))) (q (q (w 0x171c119408d8a8a 0x4fc05940918556 0xbb40fb81fb0332 0x1a401c8027001a) (w 0x19b2006c03905da 0xae421f4027823a 0x3160eb85ae8073 0x61206cc067032d)) (q (w 0x3cc17d40e782d6 0x3ee0b5842b04fa 0x3f615c82dd087d 0xd3c17883d7072d) (w 0x42618484908203 0x15142a183770a8d 0x3a209bc0e9022b 0x594074413f8612))))) (q (q (q (q (w 0x11bc139852282ef 0xd9c2eb835c82f3 0xef20bec2f1064e 0xf540ea4183824a) (w 0x7a42454185874a 0xfa431c41a3890e 0x34406980b708ba 0x6963318065027a)) (q (w 0x118423c824509ed 0x34409e81a503d2 0xd4c0e981a301a6 0x49e3318065024e) (w 0xa440ea817302dd 0x24c13d83d90386 0xb4c16d84e90412 0xba415b82b505a2))) (q (q (w 0x19405b800d0ae2 0x9e427684e50392 0x8841bc804a82df 0xb7c01b836907d6) (w 0xb3427a828105a2 0x8ec0a785ef059e 0xd3c19d85f106b6 0x43408e816109e6)) (q (w 0x2dc04981c50386 0x13bc27684bf00ca 0x5ec0c2403784f2 0xd3c2f88395029e) (w 0x109c279404b801a 0xdc27482d30096 0x13b425f81c9054a 0xfec2e985c904f2)))) (q (q (q (w 0xff42d08401075a 0x1184068847902de 0x68c032813d01a6 0xb1a0b7c663024e) (w 0x24c04784ab0476 0x9c0e2814900fe 0x168402584b5023a 0x10041fe8597075a)) (q (w 0x2dc15282e907f6 0x12bc24f81270392 0x5bc0f4845d04f2 0x1940d1813d01a6) (w 0x24c333404b8cc6 0x7a402582d30956 0xa940d1813d02de 0x13a2025c1c90cc6))) (q (q (w 0x4f2047c4ab03d2 0x5ce025816f85ba 0x5ee27a837709ed 0x5ec0f485db096d) (w 0x61601081c482f7 0x69627381e90951 0x13ca0d3c5f30bf5 0x38415f8209047e)) (q (w 0xcbc0bd837b09e2 0x74409384f7064e 0x13b425f84e50096 0xff42d083950426) (w 0x19043138225064a 0xeb4152865b0476 0xfec2dc82630802 0x198c03280b7031a)))))) (q (q (q (q (q (w 0xb409e826f02e6 0x5420bdc1e908c2 0x189c1af80ff0b02 0x9c279415184de) (w 0x1140ac8151069e 0x7a425f84ed02f6 0x49c0e48657054a 0x10041d6804b03a2)) (q (w 0x198c03280b7031a 0x12da022c13d02e6 0xbbc2d2836702d2 0x7041a2802702c2) (w 0xd3c1c984b5023a 0x174c0e482a5069a 0x19405b818d07f6 0x12c409e81730cc6))) (q (q (w 0x8fc1044151808a 0x12d41bd832d036a 0x9c25c85db02c6 0x3841d4840b015e) (w 0xd7c1ca814901fe 0x127c25781510c4e 0xeb42d08045094e 0x9bc0c6840107fa)) (q (w 0x198c03280b7054a 0x12c0e881270392 0x198a022c13d02e6 0x1140d282a50b86) (w 0x9dc13c8588815f 0x5240ac80d708ba 0x198c03282a5015e 0x12e09e804b013a)))) (q (q (q (w 0x56423082790b61 0x12c0f485c30292 0xa9403280b7027a 0x5cc02281a50cc6) (w 0x12d40f484f2808b 0x4740c285b28097 0x1141a6834f0096 0x11615286630392)) (q (w 0x198c03281f10831 0x7ec33640af854a 0x12c08e80af024f 0x194152834d069e) (w 0x7ec03240af8cc6 0x1920b1c66302a3 0xa94336816983ea 0x11820b1c1630cc6))) (q (q (w 0x6941368279053a 0xcec0c682e90476 0x112c22a85c90b26 0x11403280b70bda) (w 0x474025810d015e 0x5ce152866302c6 0x112c2e482a90675 0x174c1d6803682f7)) (q (w 0xfec200814d0b92 0x5ec2c682eb0c72 0x24c230847904f2 0x23c0ed80d301a2) (w 0xb4416e82d30346 0x2bc03280b702e6 0x58c08e804b021a 0xde09e82a50cc6))))) (q (q (q (q (w 0x4f2049c0930599 0x7a4331806504ee 0xa740d24173806e 0x4f4174818d04da) (w 0x198c03280b7054a 0x4f413c82e882f7 0xcec11d817b08ba 0x2dc2f6844b0b92)) (q (w 0x434057804500ca 0x198c0b1811d0096 0x5ee01b81e9054a 0x117409e83e90c09) (w 0x198c03280b701a6 0x616036803703d2 0x6140d1816f02f5 0x23c04981a282df))) (q (q (w 0xb4409e82d305ba 0x168419d85ed0476 0x5bc1fd83fd0b92 0x12c08680af008a) (w 0xa943318163023a 0xff416e8528811f 0x3440b9813d0346 0xdc0f4808f08ea)) (q (w 0x1140b1811d0096 0xde33182a500ca 0x3fc0a583a503d9 0x3413c835b06be) (w 0x6cc0bb80c4808b 0x7f4025c15d02b6 0x74c022845d01aa 0x16842f681c903a2)))) (q (q (q (w 0x62c20083fd075a 0x12c400684a5006e 0xd3c0d884af093e 0x12e258804a808b) (w 0x6cc007806700f9 0xac40fe81d903ae 0xb9405b808f8096 0x6c400684a505d2)) (q (w 0x14400781b2815f 0x7f401a81d903ae 0x23a007c0b70096 0x34252803704ee) (w 0x12a400782e70362 0x1174057826d04de 0x129401b80450b06 0xda007c1b1001a))) (q (q (w 0xd623a81b101b2 0xaac30682550579 0x11603382af0332 0xa64156860d037d) (w 0x19c02281990526 0x5ac09084b10582 0x6c400784b5006a 0xdc00684a508ea)) (q (w 0x17143288346806b 0x26c125840f038a 0x12d409080350956 0x342528475001e) (w 0xebc2f8400f895a 0xd2022c5ed006b 0x12dc22e83eb04f2 0x5ac0a484b50096))))))) (q (q (q (q (q (q (w 0x16bc0fe84270972 0x129401b81db01a2 0x11d425681b1001a 0x5da007c00f090e) (w 0xb9a01ac15b02ba 0x76c210405181ba 0xd1c0108602811f 0xd3c2ed84b5096e)) (q (w 0xfa4201863b069a 0x72400684a5006e 0x12b424380c300da 0x15b425b40af801e) (w 0x12e415c82e701ba 0xdc24380c3015e 0x127c253800d094a 0x23c00784ad095e))) (q (q (w 0xfaa057c00d094a 0x6ca09ec2b90812 0xdc0d481ad022e 0x7f20adc00d094a) (w 0x121c0ed815b0096 0x2dc06380c308ba 0x12e00684a5006e 0x56e00681210949)) (q (w 0xe5425b82ef0791 0x12d41a7813d0672 0xff42e485a102b6 0xfa417384b907f6) (w 0x1b400684a5006e 0x3c057804b021a 0xa54081400f895a 0x112c1c4838b06ca)))) (q (q (q (w 0x17242ac85cf0846 0x170419383390836 0xd3c257849f094e 0x12ca025c4b7096a) (w 0x66c17f822f07da 0x7640e081910ada 0x3425281a90366 0x40e144839c815f)) (q (w 0x12cc18882fd0bc1 0x174c1b382ef045e 0x176c1f4838d0876 0x7140b08191015e) (w 0x12e40d8819b0382 0x6cc0ec856d096e 0x2be00684a50352 0xdf400783a90881))) (q (q (w 0xcb425684bb06f6 0x129c1c6838f05b2 0x11d40cd84af093e 0x6c425c83e90246) (w 0x12ac04984868247 0xb4416982dd0476 0x12ec1a7800f0676 0x172400684a5095a)) (q (w 0x46425a81230876 0x6a40d980af021a 0x12a049c00d094a 0x6b4049404b8bb6) (w 0x24c0fc80648127 0x12ea049c00d094a 0x23c24340af806e 0x1294256800f05ba))))) (q (q (q (q (w 0x5f2007c4bb001a 0xc9c080408f869e 0x75c0d980f30966 0x2bc00684a503b2) (w 0x4061bb80eb0392 0x46603181330689 0x9b4007801b0259 0x12dc08081948247)) (q (w 0x3140d984bb01f6 0x45c05780930386 0x129409084b5003e 0x10aa080c00f001a) (w 0x9fc2bc85c101d6 0x12ec1098327069e 0x17cc13584b30246 0x12d400d80230126))) (q (q (w 0x3c00684a50242 0x5ac0804123815e 0x4b6057800d094a 0x3cc259804b0975) (w 0x1294090810d015e 0x4b425b800f001a 0xc9c2e085d48097 0x129409084b5021a)) (q (w 0x12a42ad800f001a 0x93a09ec12d0246 0xa9c19283dd0592 0x12cc191831f0426) (w 0x14bc0258199027a 0x45c04984b102ee 0x156c05784b50046 0x4b417f81230952)))) (q (q (q (w 0x3c00684a50242 0x158a007c4b90202 0xd9a025c11d02ae 0x8c2f74093861e) (w 0x19423d4101803e 0x15040744123801a 0x4f609f827c825b 0x1474074415b835a)) (q (w 0x58e00684ca82bb 0x5be00681e709c5 0x3a2059c0690165 0x7ac00741738a7a) (w 0x6c00a861882f7 0x7040c88140830b 0x76408b856c8283 0x3403284fc822f))) (q (q (w 0x9f409081868323 0x9320c3c61f02d6 0xb920d1c37706fa 0x42c0a241a5870a) (w 0x42e2bf80f5045e 0x186a0d8c11f0789 0x47c0a141b380fe 0xe7c21d41b58bca)) (q (w 0x6e6019859e836f 0x3020ddc33504c5 0x7d409340c18112 0x6fe0148644824f) (w 0x4ce0948133068d 0x4ca0e1c0f50289 0xddc24e4133803a 0xb4c1cc41c58936)))))) (q (q (q (q (q (w 0x9e413784648397 0x2bc0f484f8839b 0x3742c14037806e 0x9c428b40af85ba) (w 0x73e17382eb05a6 0x7560c686070c4d 0x78613786330319 0x78e23982d308cd)) (q (w 0x6620b8c0f302e1 0x59c06c4105820a 0xedc04341ab8356 0x41403e4005800a) (w 0x2ec05f845a80fb 0x19c03d80d8810f 0x21c324845c80f7 0x4160b78162810f))) (q (q (w 0xa94066816f80ca 0x7b618680e883d7 0x124a0f8c0bf08d5 0xae429240b98172) (w 0xae422c420388fa 0xba4101827108e2 0xae42a7420785ce 0x15f423d4209890a)) (q (w 0x123c16e8526842b 0xb9c1698430842f 0xb4c104422185d6 0x80a104c221040e) (w 0x88617382e904de 0x8ae05f80c708e9 0x8ac22e80bd08b1 0x119433a851e8457)))) (q (q (q (w 0x13f2117c47d0a4a 0xbe40c3423383ca 0x8ee0ec844c830f 0x396072817105f9) (w 0x78c298847f039d 0xaba0b8c2070412 0x98a0e7c1990636 0x6a40ad41e384de)) (q (w 0x9f408b813e82b7 0x3ea08bc16b018a 0x3ee0628117035a 0x83208bc00d0a19) (w 0x8e40de82350b36 0xc4410e830b0aee 0x3160b280c4837b 0x4d6214813f0269))) (q (q (w 0xd2c306862f039d 0x48409a809b0042 0x26e0cb819902ca 0x1434283867508c5) (w 0x73e33c84fe826b 0x81e0fe80350b5d 0x39e22682fb01cd 0xd520bfc17f01b1)) (q (w 0x7740ef813f03da 0x5fc0338654827f 0x1e414f805a82ff 0x16e03380d90556) (w 0x46203cc14903f9 0x4fc0fe815f0252 0x7b6006865c8253 0x16ba104c14b0c69))))) (q (q (q (q (w 0x61c07d420d82d6 0x61e0ed820681f7 0x81e0ed80d103f9 0x14340a5834f0489) (w 0x52e23d84630a12 0x13042868215015d 0x8d600684fb0a06 0x4a407185eb00c5)) (q (w 0xd0428340e38196 0x1774104834d064e 0x143410a814b018e 0x3423d850f08c6) (w 0x57c09980b08253 0x32c09f81fd0112 0x8d424680e301ca 0x143c231850b0296))) (q (q (w 0x5ec09c8129001a 0x33c01880b28113 0x5ec20b808902f6 0x22609a847a8063) (w 0xc201fc03f0459 0x1a41f0403183f2 0xc4071c17b0167 0x13c11b80128063)) (q (w 0xddc07e4013809a 0x143c285850d091a 0x34337800d08f6 0x13e0aa81b8809b) (w 0x60a060c0c90181 0x30c07e40c981b6 0x39606f81a28187 0x188207ec0cd0b0d)))) (q (q (q (w 0xc1c07241298196 0x15cc00d836c81cb 0x6c05683da8037 0x1994018817b0037) (w 0xc60bd80690062 0x11ea099c3270c69 0x14d2063c463018e 0x2841f54135869e)) (q (w 0x10941d885a10092 0xbc1af83c3085e 0x15442348519010a 0xbe1a783770272) (w 0x12627f82d70919 0x2860ec81d70119 0x151c2a1808f0a79 0x15040b08177022a))) (q (q (w 0xbc40db408f82ee 0x4740314115869e 0xb5c0e2406383b2 0xe5c1e8839b072e) (w 0x11a405c84ac827f 0x18142314087810e 0xdc40ca40b98a02 0x52e21181610aae)) (q (w 0x5ac17d80c504f9 0x17b42ce813e818b 0xbc4049413f869e 0xc9c1ad817906ee) (w 0xa041644093869e 0xddc1df83690a56 0x24c2a4851f092e 0x114c2cb85d3075a)))))))) (q (q (q (q (q (q (w 0x5ca049c13f0896 0x4de09b838b064e 0x4fe0a9815703d9 0xd3c0be814b044d) (w 0x141c1bb82f1064e 0x34287850b0a12 0xb1c31184fc8297 0x12340248081077e)) (q (w 0x9e4107404989fe 0x118c1bb83270572 0x142c283847b0a02 0x14dc01f802e8103) (w 0x33c29a84930a66 0xc405b817b00d2 0x194c08381bc805f 0x34280403f8aee))) (q (q (w 0x7842dc81ba820f 0x5c40e6823307f6 0x14ea0aac00f020e 0x141a0afc4e10062) (w 0xdaa099c50d0266 0x58414080eb0686 0x6bc06c82ab0332 0x11ec178832700ce)) (q (w 0x5c628585070a12 0xae424480d108ed 0x2dc150820f05ba 0xae406e862882f3) (w 0x354244847705ba 0x9e422f80dd81a6 0xc9c1bb834f02f2 0x136426e84d309b6)))) (q (q (q (w 0x137c26a84bd099a 0x5f605b815f02f6 0x5e41a681210689 0x9bc2db418389a6) (w 0xc9c1bb818304da 0x137c26c84dd09a6 0xbf400d817d02f6 0xb74028417d82be)) (q (w 0x3cc04d802e80a3 0x57c03480cb0332 0xc429c817b03f2 0x344244402f82fa) (w 0xae42d084770bbe 0x84c13182a307de 0x5e40168325063a 0x136c01f834f099e))) (q (q (w 0x13741bb80b705fe 0x26a016c27909be 0x35a01fc19901e6 0xb401f8067084e) (w 0x134c0fc81f508be 0x134c00d80dd0942 0x135425e84cd09ba 0x57c0be802f09be)) (q (w 0x6e0fa820d016e 0x1e2016c0bb00a1 0x9e42af86390336 0xd4008402f817e) (w 0x16c06c820700fa 0xae423b8067035e 0x6c07140358562 0xd3c21384da807f))))) (q (q (q (q (w 0x135c0c3845f005e 0x128426e837709a6 0x1342017c1db0166 0x174c16882d30436) (w 0x11dc21d80bd0072 0xbc0cd81af071a 0x1354016848903b6 0xddc26984cd097a)) (q (w 0x2cc250815f09ba 0x137c26b84d3006a 0x1aa017c01b007e 0xd1c1ab820b02f6) (w 0x2cc09086030042 0xbc00d80c50476 0x6e017816b01f6 0x6c0b18031020d))) (q (q (w 0xbe08d81268037 0xc60bb808f0a89 0x18c08e811903f9 0x51433081c6806b) (w 0x4ec0e040398236 0x45409b403f832a 0x23409681730b56 0x5040868111079a)) (q (w 0x7dc0d681ef004e 0x4f2013c19b0352 0x3bc2d781d703b2 0x56a028c16b0856) (w 0x5ac02881ef01ce 0xfc01a803080a3 0x5240fd815302ae 0xc60fe805105fa)))) (q (q (q (w 0x4b42d581610125 0x3bc0cb801d0142 0x51401c81430cc2 0x3c159811b0b86) (w 0x7cc0ed81d703b2 0xd405980310392 0x6c02882fd005e 0xbc0288026805f)) (q (w 0x5942d240278036 0xbe07a81950386 0x7bc08481110281 0x42c184802f03ee) (w 0x1432013c01b004e 0x462017c00d0296 0xbf40a4802f023e 0x4ca017c01b004e))) (q (q (w 0x342318215018e 0x524013813f0356 0xbe017801b02b2 0x83c15881b502e1) (w 0xc9c13c837700da 0x141c231850b0102 0x3417e850d0a1e 0xbc0fe80b70036)) (q (w 0xb42464031804e 0x140c27d84c10a16 0x3410a800d0a1e 0x33c06a800f022e) (w 0xbc0fe803101a6 0xd340c2402d804e 0x44c1d6814306b6 0x197419382790802)))))) (q (q (q (q (q (w 0x141428384630172 0xa34118807a8063 0xaac0688041043e 0xac410a8143055a) (w 0x2dc32e80310226 0x59c0a280ef0326 0x9c01781fd005a 0x8c0a140318036)) (q (w 0x7340208267006b 0x34018403984da 0xf40f284b88063 0x143404681130286) (w 0x59c0a280ef0062 0xb4017801b004e 0xdd42ab80a48063 0xc9c2b8820f07f6))) (q (q (w 0x141c231847b042a 0x36401c8117001a 0x9c018819501d6 0xbc0fe80b70036) (w 0x13c0f64031805a 0x124284403982ce 0x165c006800f0a1e 0xa9c135822107f6)) (q (w 0x8c17d83cb06e6 0xcc0a1811f0202 0x5140778039032e 0xc406980cf01aa) (w 0xbc0fe80b7005a 0x1422011c0270036 0xd6c1a6834f0832 0xc9c13c8401075a)))) (q (q (q (w 0x143c28384630172 0x7c4074402d801a 0x42017c0ef0826 0xac410a806700fa) (w 0x9c00d800d005a 0x4601181f503e6 0x4040a186610865 0x9c0088116805b)) (q (w 0x19c01781988023 0x21c11581df03ba 0x7d400d80b30022 0x5fc00940118046) (w 0x7d40198143002e 0xbe0f9814501de 0x5c00981ab03d9 0xbc02780330286))) (q (q (w 0x7d4008814501de 0x9c00d802303e6 0x552008c027020e 0x96c16683cb00ce) (w 0x29c1a3808706ae 0xa400a8019003a 0x17f4179811f0362 0x54c0fd8149004e)) (q (w 0xbfc0c081f302b2 0x193c18485a502ce 0x3d408581950386 0x9c08380110036) (w 0x197402780888023 0x66c013801b001a 0x440d681af0352 0x4c0fb81c28027))))) (q (q (q (q (w 0x9c08380110036 0xb4c20481ca8023 0x5608c81428027 0x17ea00bc11f0bca) (w 0x84c22340198236 0xeb4128833708ae 0x112c22985b90b92 0x9042f6834f04de)) (q (w 0x112c0d284568037 0x107c2e485930846 0x146200ec26f069e 0x2641664023845e) (w 0xbe0e485ec804f 0x46c095813101d1 0x36c06f833c8063 0x7640a9866c8067))) (q (q (w 0x179c32c40398222 0x7440e983a0807f 0x12600881688083 0x80410283370a29) (w 0x1460f4800e809f 0x157202dc1210cd5 0xb8c167406384de 0x7340424067859a)) (q (w 0x1ae30382e880d3 0x66021821d0031 0x17fc0c5800d09fe 0x141404b821080db) (w 0x95c0334079801a 0x17e403c80270132 0x69a013c0430252 0x10c0c5858b003e)))) (q (q (q (w 0xb141408090803f 0x9b417483fb0b2e 0x1fc055800d0a02 0x9c0e780cf00da) (w 0x33405b85f90196 0x132033c00d003e 0x142c1788319031e 0x155c0b6800d0a12)) (q (w 0xfec10e82fb0a0e 0x32c01381cf05d2 0x33405b85f904da 0x62c109801f0a02) (w 0x47c006800f0bfe 0x19c2fd85a3054e 0x17fc021818b043a 0x62c00c401f801e))) (q (w 0x7c00785ff001e 0x7ec010858a8033 0x3c00c8043006a 0x85c03585f08033) (w 0x2ac05a401f8a4e 0x5740eb8585015a 0x3427e804b0072 0x43))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163425615864568328805763137542),(6,59),(7,1294366),(8,183),(9,37783211944481459865616416),(10,1058470168991449230),(11,15772434607),(12,113811197976606),(13,571966081029748775686446374972),(14,109714630361040410286719055),(15,510078448240581768719651700768),(16,71032915225959259138416718),(17,8486430099002180091960),(18,1515679),(22,133605361057967),(23,1711471770639097948),(24,8412557569709665632398),(25,199018785882147),(27,1491102),(29,673463562802440916150167601159),(31,309521583664748076135027572765),(32,117270416639030957860732957),(34,4612167954170420625456),(35,3167086949730206889318536343312767618132377617),(36,1548475),(38,8929061886978222202936),(39,199027308986435),(40,1294391),(45,129205234262175),(46,12215115830),(49,36573806509514315025088537),(50,12550848672),(52,13825605713),(57,381132868086438622484051445136945460723729),(69,32644945142697761582694417),(81,703177750965524787600633831443),(87,20771641890457788126435815243479490577),(96,10671595665),(97,37783396497493886268317721),(99,6862873421734660751393),(100,30225396254380090710122536),(112,14905419600110310195234),(114,37783396502000237560561704),(118,1522279351784644626),(120,14631010397),(123,1040455772025569454),(126,10671562894),(129,117572279118532840689778694),(130,12483739822),(135,19949416053143706691321862),(145,100066296791064),(147,102816082641057),(151,29319808793404826892607514),(154,128651249950816),(168,12550848689),(183,12215238816),(186,96218006151325),(196,32245729223884262799930292821476816203740468232217),(198,1585320401323024416),(200,113261912784974),(217,12765845025675239186506),(223,96768767647759),(230,113259362132049),(234,3984965147614998290464),(240,3837359667078278545440),(241,1504255607157866510),(245,12215238809),(257,927825092632322126),(260,3837359664877107675153),(266,837753100084912186),(267,927827291655610446),(268,100957333674368742474727496),(273,96768768606367),(296,12322906976431257542726),(297,1089973926376104090),(300,12765628834750780792858),(304,12322906976431257542670),(321,102816485294234),(333,36573806509521461783502865),(338,12215238814),(364,1693419986250702873),(378,1823994135250616326),(379,1842008533760098310),(382,16242229475),(383,16242262243),(386,309521584144417456451582492706),(393,986391685037899935),(409,13282196222757367775272),(420,100067236249616),(448,13724918087124272185396),(449,1769950939722170374),(462,1751936541212688390),(464,14315123789751604543522),(467,12215238752),(468,15089887040847405711394),(470,3481969),(472,3547409),(474,3547417),(476,3547421),(480,37782879876059935574990862),(494,3984965138268276998214),(495,309517956149306867213540851746),(497,1657393389530579024),(498,15052993570294320398402),(504,3481935),(513,37782916796574629366071325),(518,29319808829438021958082586),(526,3481963),(538,102266796630159),(552,247613398103517356855681761286),(593,1925349),(682,1058448728581857422),(684,3449209),(687,36574286124865180886564896),(705,1585320401322614801),(712,299616551934913576221182001177),(715,3383643),(716,29319845736440270149992480),(720,3416445),(722,125356406612143),(726,96218006151322),(730,309517352166102489903113961489),(732,3383631),(740,3383659),(748,13872496542762679066649),(753,725166957623975991),(756,102816082567322),(760,1657393389530382384),(775,1058472368484507790),(777,3579082729849184927758),(778,1630371791766306890),(781,12765709902292852490266),(782,1094478076094881962),(786,29319698112943136233275424),(788,12987052816778924392473),(790,3984965147614729855008),(792,693273019548548698589418889223),(796,3984933617466851196945),(815,119859251167322),(817,12483739806),(822,846779546095444138),(826,4464575989929402900497),(830,3122240455364105195389350213347628507411390471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1864824,get4 s1864824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1864824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x534336810d0311 0xd3c057837d0292 0x13f428d8527003e 0x123c2618511001a) (w 0x6842af867505d6 0x64405b852508fa 0x7e29082030316 0x7c2938217005d)) (q (w 0xff42d080210a42 0x80c0d082eb0046 0x32c05b81cd0a4a 0x11f428c80cf08ca) (w 0x640c58191019a 0x12402d4019801e 0x7e0f3800d0996 0xcbc0e980c90311))) (q (q (w 0x341a7829b0b6a 0xddc15c803f03ce 0x18a40d080c306fa 0x11dc26a84bd05ba) (w 0x33c22f80b703d6 0x19426980cb0912 0x136c0c5800d0996 0x137c0f384e1003e)) (q (w 0x174007801903ce 0xda007c00f0022 0x3c05480198022 0x3a00fc08b001f) (w 0x25401840218782 0x6000867c8047 0x2011c03d0045 0xb4c00d40018006)))) (q (q (q (w 0x6e003839c8007 0x1872013c1a100c5 0x3b410c402f83ae 0x14c17b83e707e6) (w 0x8a018c61b0586 0x122408d80950506 0x3400c81e7091a 0x8e008848b092a)) (q (w 0xcac1f2837f01c1 0x79c02e40358652 0x137a01bc0110032 0x11dc00884c9004e) (w 0x2dc007803703d6 0xe6008816f074e 0xc41b182ff01ed 0x984128802b0426))) (q (q (w 0x165c2dc84db0482 0xba425e84cd07f6 0x3c067834904e2 0x2dc16080cb01e2) (w 0x136400c816f074e 0xc601b80110072 0x41401881f500b5 0xc600c801102de)) (q (w 0x44032811d024d 0x11ea01fc0310073 0x138c05b80cd0b22 0x68402640438022) (w 0x3428684e30246 0x18e21a80fc8097 0xddc13780430096 0x274008800f0a1a))))) (q (q (q (q (w 0xc4006850b0032 0xbe400b404b85a6 0x3401f85070096 0x32c0ba40178062) (w 0x3400b803f091a 0x183a00bc0310032 0xc440188011086a 0xbc17e403f802e)) (q (w 0x4742aa85a5002a 0xc4401f84a3007a 0x560188019002e 0x3400a80390a01) (w 0x75428040158062 0x6cc2804017816e 0x165c01481fb0162 0xd7423184230042))) (q (q (w 0xc400c814902b2 0x14241a7800f0482 0xbe192800d002a 0x140416980170445) (w 0xd3c00780310032 0x5e00680150a12 0x10a017c325005e 0x72409281fd01ca)) (q (w 0x141c30a833b0006 0xcbc169801d04de 0x6400b8501064e 0xd3c286800f0482) (w 0xe00680150a12 0x440a3831d01f1 0x185410982ef02ae 0x108c2dc85c904be)))) (q (q (q (w 0x7c2f88029021a 0x56423182730042 0xd3c01780030292 0x5428482410062) (w 0x64012800f001a 0xb0c02982c68007 0x108c0158597021e 0x17c4010801f024a)) (q (w 0x11a42898241008a 0x4e40068535026a 0x32c07880150062 0x97406780690582) (w 0x440018065001e 0x16422840178032 0xcc403a807700be 0x2e18180010016))) (q (q (w 0x7600881510005 0x7e29a82b90a95 0x1407f81d10191 0xd7c1cd800700a6) (w 0xb0c019804f0676 0x1684128826104b2 0x16e42cb85c9075a 0x341fd840107fa)) (q (w 0x5401881390152 0x1a416080cb01e2 0xc032825d019e 0x90418180190022) (w 0xcea002c34f001e 0xfc420e8261037e 0x97406780690062 0x3c1a78241003a)))))) (q (q (q (q (q (w 0x4400180650032 0x184004806e803b 0x14c04f8041073a 0x114c12c82c30736) (w 0x53c00e83b307ee 0x13ac2628513002e 0x140c684690926 0xc0c00f8241069e)) (q (w 0x33c05b8015001e 0xc03280cb01e2 0x8616080190022 0xcec0038053021d) (w 0x53413082590586 0x5c2dc85970b92 0x75421181ff08d2 0x9041a783e307ba))) (q (q (w 0x2dc0188139001a 0x1a416080cb01e2 0x194007825d019e 0x1e00c80110006) (w 0x13aa012c015003e 0x7c002818d0bc6 0x5400780250042 0x19406580f1016e)) (q (w 0xb0400c80110006 0xba40028006803f 0x2dc00a84810906 0xb0406580f1019a) (w 0x3c12e80cf00d2 0x64008800300ca 0xe7403086308043 0x14c04f8041004b)))) (q (q (q (w 0x964161839b01fe 0x13ac2628513002e 0xfdc22984690926 0x1400e818d0766) (w 0x2dc0078241069e 0x19406580f1019e 0xb0400c80110006 0x161818021003e)) (q (w 0x184c2cc80530035 0x5e007812f0c4a 0x78c1c0802b0205 0xa5c1f28225065a) (w 0x9200dc4370606 0x6c2068083013e 0xe841d48017047a 0xe540e981d101fe))) (q (q (w 0x1a405b84030c72 0x8400f800f04ba 0x145426384f30606 0xfec2dc8407076a) (w 0x12642c183fd0b42 0x1429a80cf08da 0x19406580f1002a 0xb0400c80110006)) (q (w 0x26004803a802f 0xd41be82290665 0x67402b801300ee 0xbdc20a83a10082) (w 0xc0c1c1839d05ea 0xa1411483de8027 0x17c16281d100e2 0x2dc04180a300aa))))) (q (q (q (q (w 0x131c2798021003e 0x101c1dc83b50a2a 0x12642c183fb0b2e 0x1429a80cf08da) (w 0x19406580f1002a 0xb0400c80110006 0x13cc00f8013002e 0xd4c1da8515098e)) (q (w 0x5c1ac800906a2 0x3c42c184070762 0x14d4010846d0582 0x5406580050932) (w 0x3c12e80cf00d2 0xc03280b70032 0x67c00540098022 0xed400b83510012))) (q (q (w 0x14d42368583080e 0x13cc26385150932 0x3c405b8015000a 0x19406782c10196) (w 0x7c00c80110006 0x15c02340058042 0x17c1ce83a10082 0x152a000c00100e6)) (q (w 0xed41dc80010342 0x101c1a98351029e 0x11b42c1862d03c2 0x145429f84990a6a) (w 0x1400384f3098e 0x540078021003e 0x32c07880cf016e 0x64008800300ca)))) (q (q (q (w 0x94c26e40018582 0x142c00884f503ce 0x42a64005801a 0x13d402880990a5a) (w 0x3428580050022 0x13640f384f0800b 0x197c001850e800f 0xd8c0264003801a)) (q (w 0x1601680048013 0x2e274800109f1 0x4e04a85e90b59 0x6270800109a1) (w 0x2a00ac0130031 0x4c266400b83ce 0x3402881e709f6 0x4c00884e48027))) (q (q (w 0x600580008027 0x7ac23b81e708f1 0x5e0f384f68017 0x135425e82b9015d) (w 0x1740f384df09c2 0x32c1a483a70046 0xa940b7800b019e 0x5400cc0130022)) (q (w 0x4403186628037 0x2406080c6803b 0x8541bb81a10abe 0x11ec280850d04de) (w 0x138c331850f003a 0x3c00680190036 0x5c26f40098022 0x9c10484c8801b))))))) (q (q (q (w 0x1c00683270572 0x3c1a4800b016e 0x19415283a7019e 0x136a003c0150022) (w 0x74c072833900b6 0xc14189839b021a 0x4270804905ba 0x17640d0838f065a)) (q (w 0xdc2648489097a 0x17242d0855905b2 0xbac1fd83fd07fe 0x1c188800d0572) (w 0x33c0658069074e 0x2dc00a82a50016 0x44007825d00ca 0x7ec00240018026))) (q (w 0x2408280970b5a 0xc00880010cc6 0x10022 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h56 h59 h61 h69 h95 h96 h107 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864824 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u34 (R u1 Z1666 1) 34),Z3761,(R u1 Z10 1)⟩,⟨Z622,Z2064,(R Z3931 u112 112),Z622⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2551 18) 34),(R Z4056 u112 112),(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),Z2989,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1799,Z3823,(R u69 (R u65 Z238 65) 69)⟩,⟨Z691,(R u98 Z2157 98),Z3963,Z691⟩,⟨(R u69 Z1069 69),(R (R Z2645 u119 119) u123 123),Z4109,(R u69 Z1069 69)⟩,⟨Z1404,Z3319,Z1404,Z1404⟩⟩,⟨⟨(R u69 Z342 69),Z1866,Z3861,(R u69 Z342 69)⟩,⟨Z788,Z2276,Z3985,Z788⟩,⟨(R (R Z1177 u95 95) u119 119),Z2733,Z4144,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3493,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z520,(R (R Z1982 u47 47) u55 55),Z3901,Z520⟩,⟨(R u18 (R Z900 u2 2) 18),Z2364,(R Z4033 u126 126),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1235,Z1235⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3632,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩⟩,⟨⟨⟨Z146,(R u34 (R Z1729 u2 2) 34),Z3765,Z146⟩,⟨(R u69 Z646 69),Z2083,Z3943,(R u69 Z646 69)⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2577 82) 98),Z4060,(R u82 Z1007 82)⟩,⟨(R u82 Z1334 82),(R (R Z3092 u59 59) u64 64),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z300,(R u34 Z1815 34),Z3829,Z300⟩,⟨Z724,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3969,Z724⟩,⟨(R u82 Z1103 82),(R u56 Z2653 56),(R Z4124 u112 112),(R u82 Z1103 82)⟩,⟨(R u96 Z1421 96),Z3328,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z377,(R u69 Z1894 69),Z3868,Z377⟩,⟨Z805,(R (R Z2323 u111 111) u125 125),Z4017,Z805⟩,⟨Z1182,(R Z2751 u125 125),Z4155,Z1182⟩,⟨Z1500,Z3517,Z1500,Z1500⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z2009 u111 111) u119 119),(R Z3909 u112 112),(R u107 Z557 107)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2459 u47 47) u64 64),Z4040,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1268,(R (R Z2935 u59 59) u61 61),Z1268,Z1268⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3654,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3789,(R (R Z190 u66 66) u67 67)⟩,⟨(R u69 Z653 69),(R u107 Z2102 107),Z3951,(R u69 Z653 69)⟩,⟨Z1051,Z2594,Z4079,Z1051⟩,⟨Z1369,Z3194,Z1369,Z1369⟩⟩,⟨⟨(R u69 Z328 69),(R u98 Z1829 98),Z3833,(R u69 Z328 69)⟩,⟨(R (R Z774 u95 95) u111 111),Z2223,Z3974,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u56 Z2666 56),(R Z4132 u126 126),(R u82 Z1113 82)⟩,⟨(R u96 Z1432 96),Z3399,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z404,Z1929,Z3876,Z404⟩,⟨(R u96 Z815 96),Z2329,Z4024,(R u96 Z815 96)⟩,⟨(R Z1203 u32 32),(R u56 Z2767 56),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1519,Z3553,Z1519,Z1519⟩⟩,⟨⟨Z587,Z2020,(R Z3916 u124 124),Z587⟩,⟨Z950,Z2499,Z4044,Z950⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2961 u123 123) u125 125),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u96 Z1646 96),Z3684,(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z1770 u43 43),Z3801,(R u69 (R u65 Z231 65) 69)⟩,⟨Z660,(R u98 Z2145 98),Z3956,Z660⟩,⟨Z1058,(R (R Z2620 u55 55) u59 59),(R Z4105 u112 112),Z1058⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3200 u61 61) u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z335,(R u98 Z1839 98),Z3854,Z335⟩,⟨Z779,Z2242,(R Z3979 u124 124),Z779⟩,⟨Z1129,(R (R Z2722 u55 55) u61 61),(R (R Z4139 u112 112) u124 124),Z1129⟩,⟨(R u31 Z1448 31),Z3458,(R u31 Z1448 31),(R u31 Z1448 31)⟩⟩,⟨⟨Z472,(R u98 Z1943 98),Z3895,Z472⟩,⟨(R u18 (R u1 Z833 1) 18),Z2341,Z4028,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u96 Z1216 96),(R u56 Z2872 56),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u96 Z1528 96),Z3603,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z614,(R u56 Z2031 56),Z3923,Z614⟩,⟨(R (R Z967 u67 67) u81 81),Z2525,(R Z4049 u126 126),(R (R Z967 u67 67) u81 81)⟩,⟨(R u18 Z1303 18),Z2972,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3756,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u34 (R u1 Z1668 1) 34),Z3762,(R u1 Z11 1)⟩,⟨Z625,Z2070,Z3935,Z625⟩,⟨(R u82 Z998 82),(R u34 (R u18 Z2557 18) 34),Z4057,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R (R Z3017 u124 124) u126 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u34 Z1800 34),Z3826,(R u69 (R u65 Z239 65) 69)⟩,⟨Z694,(R u98 Z2160 98),Z3964,Z694⟩,⟨Z1076,(R (R Z2646 u119 119) u123 123),Z4111,Z1076⟩,⟨Z1410,Z3321,Z1410,Z1410⟩⟩,⟨⟨Z346,Z1886,Z3862,Z346⟩,⟨Z790,(R (R Z2297 u47 47) u61 61),Z3993,Z790⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),Z4148,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3495,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z544,(R (R Z1983 u47 47) u55 55),Z3902,Z544⟩,⟨(R u82 Z906 82),(R (R Z2381 u112 112) u126 126),Z4034,(R u82 Z906 82)⟩,⟨Z1256,Z2912,Z1256,Z1256⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3639,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩⟩,⟨⟨⟨Z158,(R u98 Z1735 98),Z3774,Z158⟩,⟨Z647,(R Z2088 u43 43),Z3944,Z647⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2583 82) 98),Z4062,(R u82 Z1009 82)⟩,⟨Z1341,(R (R Z3093 u59 59) u64 64),Z1341,Z1341⟩⟩,⟨⟨Z307,Z1824,Z3830,Z307⟩,⟨Z751,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3971,Z751⟩,⟨(R u82 Z1107 82),(R u56 Z2654 56),Z4127,(R u82 Z1107 82)⟩,⟨Z1423,Z3333,Z1423,Z1423⟩⟩,⟨⟨Z378,(R u69 Z1898 69),Z3873,Z378⟩,⟨(R u96 Z806 96),(R (R Z2325 u111 111) u125 125),Z4018,(R u96 Z806 96)⟩,⟨(R u56 Z1192 56),(R (R Z2752 u119 119) u125 125),(R Z4160 u124 124),(R u56 Z1192 56)⟩,⟨Z1507,Z3521,Z1507,Z1507⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z2010 u111 111) u119 119),Z3911,(R (R Z559 u67 67) u73 73)⟩,⟨Z917,(R (R Z2460 u47 47) u64 64),(R Z4041 u112 112),Z917⟩,⟨Z1274,(R (R Z2938 u59 59) u61 61),Z1274,Z1274⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3675,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1746,Z3791,(R (R Z191 u66 66) u67 67)⟩,⟨Z654,(R (R Z2115 u73 73) u97 97),(R Z3952 u112 112),Z654⟩,⟨(R u69 Z1052 69),(R (R Z2615 u55 55) u59 59),(R Z4085 u112 112),(R u69 Z1052 69)⟩,⟨Z1381,Z3195,Z1381,Z1381⟩⟩,⟨⟨(R u69 Z329 69),(R u98 Z1836 98),Z3837,(R u69 Z329 69)⟩,⟨(R (R Z775 u95 95) u111 111),Z2235,Z3975,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2671,(R Z4134 u112 112),(R u82 Z1115 82)⟩,⟨(R u96 Z1437 96),Z3436,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1932 98),Z3877,(R u1 Z424 1)⟩,⟨(R u96 Z817 96),Z2332,(R Z4025 u112 112),(R u96 Z817 96)⟩,⟨(R u96 Z1210 96),(R u56 Z2768 56),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1520,Z3582,Z1520,Z1520⟩⟩,⟨⟨Z588,(R u56 Z2021 56),(R Z3917 u126 126),Z588⟩,⟨Z952,Z2511,Z4045,Z952⟩,⟨Z1288,(R (R Z2964 u123 123) u125 125),Z1288,Z1288⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3706,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u107 Z1780 107),Z3805,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u69 Z664 69),(R u98 Z2148 98),Z3958,(R u69 Z664 69)⟩,⟨(R u69 Z1063 69),Z2636,Z4106,(R u69 Z1063 69)⟩,⟨Z1394,(R (R Z3201 u61 61) u64 64),Z1394,Z1394⟩⟩,⟨⟨Z336,Z1852,Z3858,Z336⟩,⟨Z781,(R u107 Z2253 107),(R Z3980 u126 126),Z781⟩,⟨Z1156,(R (R Z2724 u55 55) u61 61),(R (R Z4140 u112 112) u126 126),Z1156⟩,⟨(R u31 Z1449 31),Z3488,(R u31 Z1449 31),(R u31 Z1449 31)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1948 98),Z3896,(R (R Z510 u66 66) u73 73)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2343,Z4029,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u96 Z1222 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u96 Z1529 96),Z3609,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z615,(R (R Z2061 u112 112) u120 120),Z3924,Z615⟩,⟨(R u18 Z972 18),(R (R Z2537 u81 81) u97 97),Z4051,(R u18 Z972 18)⟩,⟨(R u18 Z1306 18),Z2977,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3758,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u34 (R u1 Z1669 1) 34),Z3763,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z628,Z2071,(R Z3939 u126 126),Z628⟩,⟨(R u82 Z999 82),(R u34 (R u18 Z2560 18) 34),Z4058,(R u82 Z999 82)⟩,⟨(R u82 Z1329 82),Z3085,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z262,(R u34 Z1802 34),Z3827,Z262⟩,⟨Z697,(R u107 Z2205 107),Z3965,Z697⟩,⟨(R u18 Z1081 18),Z2647,(R Z4112 u124 124),(R u18 Z1081 18)⟩,⟨Z1414,Z3325,Z1414,Z1414⟩⟩,⟨⟨Z353,Z1892,Z3863,Z353⟩,⟨Z792,(R (R Z2299 u47 47) u61 61),(R Z3999 u112 112),Z792⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R Z4150 u124 124),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3496,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z2005 u111 111) u119 119),Z3906,(R u107 Z545 107)⟩,⟨(R u82 Z907 82),(R (R Z2456 u47 47) u64 64),Z4036,(R u82 Z907 82)⟩,⟨Z1262,(R (R Z2933 u59 59) u61 61),Z1262,Z1262⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3641,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z1736 98),Z3784,Z159⟩,⟨Z648,(R u107 Z2093 107),Z3945,Z648⟩,⟨Z1023,(R u98 (R u82 Z2586 82) 98),(R Z4063 u124 124),Z1023⟩,⟨(R u31 Z1342 31),(R (R Z3094 u59 59) u64 64),(R u31 Z1342 31),(R u31 Z1342 31)⟩⟩,⟨⟨Z309,(R u98 Z1826 98),Z3831,Z309⟩,⟨Z752,(R (R (R u107 Z2221 107) u111 111) u123 123),(R Z3972 u112 112),Z752⟩,⟨(R u82 Z1108 82),(R u56 Z2664 56),Z4130,(R u82 Z1108 82)⟩,⟨(R u96 Z1425 96),Z3335,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z400,Z1905,Z3874,Z400⟩,⟨(R u96 Z809 96),(R (R Z2326 u111 111) u125 125),Z4020,(R u96 Z809 96)⟩,⟨(R u56 Z1198 56),Z2753,(R Z4166 u126 126),(R u56 Z1198 56)⟩,⟨Z1509,Z3524,Z1509,Z1509⟩⟩,⟨⟨Z565,Z2011,Z3913,Z565⟩,⟨Z938,(R Z2461 u64 64),Z4042,Z938⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2959 u123 123) u125 125),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R u31 Z1574 31) u32 32),Z3680,(R (R u31 Z1574 31) u32 32),(R (R u31 Z1574 31) u32 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1752,Z3794,(R u69 (R u65 Z221 65) 69)⟩,⟨(R u69 Z658 69),(R u34 Z2119 34),Z3954,(R u69 Z658 69)⟩,⟨Z1053,(R (R Z2616 u55 55) u59 59),Z4093,Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3198 u61 61) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u69 Z330 69),(R u98 Z1837 98),Z3839,(R u69 Z330 69)⟩,⟨(R (R Z776 u95 95) u111 111),Z2236,Z3976,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z2699 u120 120) u124 124),(R Z4136 u112 112),(R u82 Z1120 82)⟩,⟨(R Z1444 u124 124),Z3439,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨Z460,(R u98 Z1937 98),Z3878,Z460⟩,⟨(R u96 Z820 96),Z2333,Z4026,(R u96 Z820 96)⟩,⟨Z1211,Z2789,Z1211,Z1211⟩,⟨(R Z1521 u32 32),Z3601,(R Z1521 u32 32),(R Z1521 u32 32)⟩⟩,⟨⟨Z590,(R u56 Z2028 56),Z3919,Z590⟩,⟨Z961,Z2512,Z4047,Z961⟩,⟨(R u18 Z1290 18),Z2965,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3733,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u107 Z1789 107),Z3806,(R u69 (R u65 Z233 65) 69)⟩,⟨Z671,(R u98 Z2151 98),(R Z3960 u126 126),Z671⟩,⟨Z1064,(R (R Z2641 u119 119) u123 123),Z4107,Z1064⟩,⟨Z1397,Z3317,Z1397,Z1397⟩⟩,⟨⟨(R u69 Z340 69),Z1854,Z3859,(R u69 Z340 69)⟩,⟨Z784,(R u107 Z2258 107),Z3981,Z784⟩,⟨Z1158,(R (R Z2726 u55 55) u61 61),Z4142,Z1158⟩,⟨(R u31 Z1450 31),Z3489,(R u31 Z1450 31),(R u31 Z1450 31)⟩⟩,⟨⟨Z512,Z1958,Z3897,Z512⟩,⟨(R u18 (R u1 Z838 1) 18),Z2345,Z4031,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 Z1225 96),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u96 Z1538 96),Z3613,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z616,(R (R Z2062 u112 112) u120 120),Z3928,Z616⟩,⟨(R u18 Z981 18),(R (R Z2538 u81 81) u97 97),Z4053,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),Z2978,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3759,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u34 Z1720 34),Z3764,(R u1 Z101 1)⟩,⟨(R Z639 u5 5),Z2074,Z3940,(R Z639 u5 5)⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2561 18) 34),Z4059,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z3086,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z287,(R u34 Z1810 34),Z3828,Z287⟩,⟨Z718,(R u107 Z2211 107),Z3967,Z718⟩,⟨(R u18 Z1087 18),(R u56 Z2652 56),(R Z4113 u126 126),(R u18 Z1087 18)⟩,⟨(R Z1415 u32 32),Z3327,(R Z1415 u32 32),(R Z1415 u32 32)⟩⟩,⟨⟨Z365,(R u69 Z1893 69),Z3866,Z365⟩,⟨Z795,(R (R Z2300 u47 47) u61 61),Z4007,Z795⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R Z4152 u126 126),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3500,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z2008 u111 111) u119 119),Z3908,(R u107 Z548 107)⟩,⟨(R u82 Z910 82),(R (R Z2458 u47 47) u64 64),Z4038,(R u82 Z910 82)⟩,⟨Z1265,(R (R Z2934 u59 59) u61 61),Z1265,Z1265⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3651,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩⟩,⟨⟨⟨Z184,(R u98 Z1739 98),Z3786,Z184⟩,⟨(R u69 Z652 69),Z2096,Z3949,(R u69 Z652 69)⟩,⟨(R Z1044 u5 5),(R u98 (R u82 Z2587 82) 98),(R Z4064 u126 126),(R Z1044 u5 5)⟩,⟨(R u31 Z1346 31),(R (R Z3096 u59 59) u64 64),(R u31 Z1346 31),(R u31 Z1346 31)⟩⟩,⟨⟨Z310,(R u98 Z1828 98),Z3832,Z310⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3973,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u56 Z2665 56),(R Z4131 u124 124),(R u82 Z1109 82)⟩,⟨(R u96 Z1426 96),Z3341,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z403,(R u34 Z1916 34),Z3875,Z403⟩,⟨(R u96 Z811 96),(R (R Z2328 u111 111) u125 125),Z4022,(R u96 Z811 96)⟩,⟨(R u56 Z1201 56),(R u56 Z2755 56),(R (R Z4167 u124 124) u126 126),(R u56 Z1201 56)⟩,⟨Z1510,Z3546,Z1510,Z1510⟩⟩,⟨⟨Z586,(R u56 Z2019 56),Z3915,Z586⟩,⟨Z948,Z2488,Z4043,Z948⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2960 u123 123) u125 125),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3682,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1756,Z3800,(R u69 (R u65 Z226 65) 69)⟩,⟨(R u69 Z659 69),(R u34 Z2125 34),Z3955,(R u69 Z659 69)⟩,⟨(R u69 Z1057 69),(R (R Z2619 u55 55) u59 59),Z4104,(R u69 Z1057 69)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3199 u61 61) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z334,(R u98 Z1838 98),Z3849,Z334⟩,⟨Z777,Z2241,Z3978,Z777⟩,⟨Z1126,(R (R Z2721 u55 55) u61 61),(R Z4138 u112 112),Z1126⟩,⟨Z1447,Z3445,Z1447,Z1447⟩⟩,⟨⟨Z471,(R u98 Z1942 98),Z3881,Z471⟩,⟨(R Z825 u112 112),Z2339,Z4027,(R Z825 u112 112)⟩,⟨(R u96 Z1213 96),(R (R Z2805 u120 120) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u96 Z1527 96),Z3602,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z591,Z2029,Z3922,Z591⟩,⟨(R (R Z964 u67 67) u81 81),Z2513,(R Z4048 u124 124),(R (R Z964 u67 67) u81 81)⟩,⟨(R u18 Z1299 18),Z2966,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3738,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1795 u67 67) u97 97),Z3808,(R u69 (R u65 Z237 65) 69)⟩,⟨Z677,(R u98 Z2152 98),Z3961,Z677⟩,⟨(R u69 Z1065 69),(R (R Z2642 u119 119) u123 123),Z4108,(R u69 Z1065 69)⟩,⟨Z1402,Z3318,Z1402,Z1402⟩⟩,⟨⟨(R u69 Z341 69),Z1855,Z3860,(R u69 Z341 69)⟩,⟨Z786,(R (R Z2275 u112 112) u124 124),Z3983,Z786⟩,⟨Z1161,Z2732,Z4143,Z1161⟩,⟨Z1490,Z3491,Z1490,Z1490⟩⟩,⟨⟨Z515,(R (R Z1979 u47 47) u55 55),Z3900,Z515⟩,⟨(R u18 (R u1 Z840 1) 18),Z2362,(R Z4032 u124 124),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1231 u120 120),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u96 Z1540 96),Z3620,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z618,(R (R Z2063 u112 112) u120 120),Z3930,Z618⟩,⟨(R u18 Z983 18),(R (R Z2539 u81 81) u97 97),Z4055,(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),Z2984,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3760,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

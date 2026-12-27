import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (lf 548871) (lf 12282380454) (lf 1062978719843958954) (lf 105565599039546)) (node (lf 792721505079378060) (lf 598083) (lf 8120901689) (lf 131956428636256)) (node (lf 8117414157133615890572) (lf 50033618214931) (lf 3342661) (lf 8117414157133615890572)) (node (lf 12550758539) (lf 123709890977949) (lf 95667712540696) (lf 12550758539))) (node (node (lf 13356032135) (lf 1414162721943142426) (lf 16175194347) (lf 123158187999296)) (node (lf 86321931657363) (lf 15638012103) (lf 1949918) (lf 86321931657363)) (node (lf 53328528777241) (lf 14832803989) (lf 3514795) (lf 53328528777241)) (node (lf 1360113478899417126) (lf 15101321435) (lf 95667980976156) (lf 1360113478899417126))) (node (node (lf 86321394720907) (lf 68723839311901) (lf 1990771) (lf 15705071722)) (node (lf 720660063086346376) (lf 8043708269824413548682) (lf 3195173) (lf 720660063086346376)) (node (lf 15100813457) (lf 123709622493337) (lf 3309941) (lf 15100813457)) (node (lf 62125695688721) (lf 16309379299) (lf 12885426211) (lf 62125695688721))) (node (node (lf 13892722831) (lf 1441187618913452064) (lf 139104933028053) (lf 138552290541646)) (node (lf 14698111115) (lf 1504245711217672206) (lf 3359035) (lf 14698111115)) (node (lf 30239724216359) (lf 8191345281055680184474) (lf 95667175669776) (lf 30239724216359)) (node (lf 92487031301390908245950482) (lf 13282196222757233557544) (lf 136351119769646) (lf 92487031301390908245950482)))) (node (node (node (lf 1597575) (lf 35737953558553) (lf 62129722712141) (lf 12482953274)) (node (lf 5570256915) (lf 1679555) (lf 16712106200) (lf 16107044965)) (node (lf 14966546583) (lf 981901281160872082) (lf 3408207) (lf 14966546583)) (node (lf 129205167022219) (lf 139103322218709) (lf 10201096216) (lf 129205167022219))) (node (node (lf 109961364447366) (lf 103366643826858) (lf 1958123) (lf 133053792796736)) (node (lf 10268893331) (lf 1663051) (lf 3293443) (lf 10268893331)) (node (lf 35736342700049) (lf 5839151175) (lf 3178857) (lf 35736342700049)) (node (lf 97318524510375) (lf 1827035) (lf 10469531676) (lf 97318524510375))) (node (node (lf 10537279629) (lf 12685107357) (lf 134706483716275) (lf 16643981379)) (node (lf 32437539397651) (lf 761933) (lf 3162407) (lf 32437539397651)) (node (lf 106113677893777) (lf 136904298930329) (lf 3342711) (lf 106113677893777)) (node (lf 16174686383) (lf 958565) (lf 100067235512366) (lf 16174686383))) (node (node (lf 113811198697611) (lf 12953551008) (lf 138555110105300) (lf 15704342614)) (node (lf 1286173) (lf 1071978770998018190) (lf 3522875) (lf 1286173)) (node (lf 12282355879) (lf 53332555817045) (lf 9664225296) (lf 12282355879)) (node (lf 133603213598867) (lf 136905372803273) (lf 12214362166) (lf 133603213598867)))) (node (node (node (lf 106662426919046) (lf 66524816023593) (lf 139104127639757) (lf 133053390143546)) (node (lf 14161191059) (lf 1745101) (lf 1711436585662906428) (lf 136355146301546)) (node (lf 999887088542466190) (lf 7852433429) (lf 3391835) (lf 999887088542466190)) (node (lf 1941675) (lf 139103322218653) (lf 119856968712216) (lf 1941675))) (node (node (lf 13624254603) (lf 1548349) (lf 16040714415) (lf 13826023502)) (node (lf 100615582834823) (lf 113813212455051) (lf 3514795) (lf 100615582834823)) (node (lf 10805813401) (lf 66526963769431) (lf 3391851) (lf 10805813401)) (node (lf 1071953480082866318) (lf 1585320401323098144) (lf 119857237147676) (lf 1071953480082866318))) (node (node (lf 43433863536651) (lf 16980123837) (lf 133605831098546) (lf 13825130574)) (node (lf 10537361555) (lf 15906480331) (lf 3408175) (lf 10537361555)) (node (lf 123708011454609) (lf 1794139) (lf 3391869) (lf 123708011454609)) (node (lf 12953460881) (lf 16040878247) (lf 13087653934) (lf 12953460881))) (node (node (lf 13892968591) (lf 581699) (lf 942167) (lf 16912449622)) (node (lf 103914386186389) (lf 7584096335) (lf 3408193) (lf 103914386186389)) (node (lf 3825541159) (lf 68725718605901) (lf 119856431841296) (lf 3825541159)) (node (lf 3825639475) (lf 1630362445917470762) (lf 119858981978166) (lf 3825639475)))) (node (node (node (lf 11208351879) (lf 33539064422427) (lf 16980517101) (lf 13087801408)) (node (lf 12013756563) (lf 1646665) (lf 139104597278908) (lf 138554572243056)) (node (lf 122056126677134) (lf 14832836821) (lf 3318163) (lf 122056126677134)) (node (lf 1941693) (lf 8265136760400524181660) (lf 131951596797976) (lf 1941693))) (node (node (lf 11476885643) (lf 33539064504349) (lf 1085498367919587504) (lf 14631329882)) (node (lf 1253401) (lf 120410416439435) (lf 3375385) (lf 1253401)) (node (lf 10805780625) (lf 66526963769429) (lf 3285391) (lf 10805780625)) (node (lf 35737416622121) (lf 123709958095008) (lf 133051376877596) (lf 35737416622121))) (node (node (lf 96216999387275) (lf 1581121) (lf 112434528969722038816768052) (lf 128656685744206)) (node (lf 102814874558603) (lf 15906480269) (lf 3162419) (lf 102814874558603)) (node (lf 811043) (lf 1558295504352788506) (lf 3539325) (lf 811043)) (node (lf 1080969475564880016) (lf 130857051930790) (lf 123156980039726) (lf 1080969475564880016))) (node (node (lf 97316511015049) (lf 1630403) (lf 2039929) (lf 136354072559706)) (node (lf 8117288054694580748428) (lf 7584096329) (lf 3547567) (lf 8117288054694580748428)) (node (lf 1400875) (lf 68725987057693) (lf 133050571571216) (lf 1400875)) (node (lf 3825655859) (lf 130307900137643) (lf 131953610063926) (lf 3825655859))))) (node (node (node (node (lf 9518817198302440800262) (lf 12282380438) (lf 1071985919098699946) (lf 12482797626)) (node (lf 792721505079361672) (lf 630851) (lf 136905641238745) (lf 133055940280416)) (node (lf 14966595739) (lf 102158438002440724053245970) (lf 3162443) (lf 14966595739)) (node (lf 15772115115) (lf 139103053766869) (lf 100065759117336) (lf 15772115115))) (node (node (lf 84122371432583) (lf 103916399648939) (lf 1974511) (lf 12885729344)) (node (lf 117108525703317) (lf 15638143177) (lf 3162371) (lf 117108525703317)) (node (lf 35736342732817) (lf 16443416725) (lf 3539297) (lf 35736342732817)) (node (lf 1360113478899417102) (lf 15101321423) (lf 100066027552796) (lf 1360113478899417102))) (node (node (lf 9731940491) (lf 11658900736126696718364) (lf 7852679251) (lf 16107044931)) (node (lf 972865490711134356) (lf 8634004080183119200394) (lf 3260709) (lf 972865490711134356)) (node (lf 15101075617) (lf 136903762026649) (lf 3342709) (lf 15101075617)) (node (lf 62126769446929) (lf 133056612294850) (lf 704547) (lf 62126769446929))) (node (node (lf 113811198713999) (lf 1441187618913386528) (lf 138555110105330) (lf 14630469718)) (node (lf 14698373275) (lf 999912930287337614) (lf 3391803) (lf 14698373275)) (node (lf 30239724199943) (lf 999920078253867162) (lf 100065222246416) (lf 30239724199943)) (node (lf 102816619585683) (lf 16712081641) (lf 138550143057966) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 66524816023607) (lf 139104396091627) (lf 123157785346106)) (node (lf 5570453523) (lf 1745091) (lf 16712007896) (lf 16643981413)) (node (lf 14966546575) (lf 1089987672217763986) (lf 3490127) (lf 14966546575)) (node (lf 1450155) (lf 123709890928797) (lf 13087473688) (lf 1450155))) (node (node (lf 1812062219) (lf 103366643826842) (lf 16040943823) (lf 136352327729216)) (node (lf 100615582834835) (lf 58829979639883) (lf 3326211) (lf 100615582834835)) (node (lf 53328528744465) (lf 5839151127) (lf 3211625) (lf 53328528744465)) (node (lf 97318524477583) (lf 1827023) (lf 13087506460) (lf 97318524477583))) (node (node (lf 13758603405) (lf 16980091067) (lf 134156727894226) (lf 16644595832)) (node (lf 32437539397643) (lf 893005) (lf 3211559) (lf 32437539397643)) (node (lf 123705863938193) (lf 136903761928345) (lf 3187075) (lf 123705863938193)) (node (lf 106114751783057) (lf 16040927459) (lf 102266258800686) (lf 106114751783057))) (node (node (lf 11745222791) (lf 106115489988768) (lf 991347) (lf 16107044950)) (node (lf 85837127663781805736280084) (lf 8781650092016033906830) (lf 3277117) (lf 85837127663781805736280084)) (node (lf 11745419399) (lf 68725987057755) (lf 13087408144) (lf 11745419399)) (node (lf 102266796662930) (lf 136355549880520) (lf 13087719478) (lf 102266796662930)))) (node (node (node (lf 2617368583) (lf 66524816023577) (lf 16980484331) (lf 136351925076026)) (node (lf 10403111059) (lf 116561924391106) (lf 1711436585126035516) (lf 138554169589866)) (node (lf 122056529363094) (lf 14564368595) (lf 3473755) (lf 122056529363094)) (node (lf 1548465) (lf 139103053717661) (lf 123155503644696) (lf 1548465))) (node (node (lf 10403045515) (lf 35738222026805) (lf 1974385) (lf 704579)) (node (lf 12282159251) (lf 129207314784459) (lf 3547567) (lf 12282159251)) (node (lf 10805813393) (lf 53332287348761) (lf 3457387) (lf 10805813393)) (node (lf 1071953480082833550) (lf 123709890961569) (lf 123155772080156) (lf 1071953480082833550))) (node (node (lf 43433863536647) (lf 139101174472861) (lf 2007157) (lf 119860592590926)) (node (lf 10537361547) (lf 13758980237) (lf 3457327) (lf 10537361547)) (node (lf 8265006124671490523280) (lf 1558296054712647754) (lf 3416479) (lf 8265006124671490523280)) (node (lf 16174817457) (lf 130857454813382) (lf 113261375242286) (lf 16174817457))) (node (node (lf 7600842263877932630150) (lf 614467) (lf 942135) (lf 123159932829786)) (node (lf 121506572230797) (lf 6510206993) (lf 3473729) (lf 121506572230797)) (node (lf 7046766631) (lf 68725718605853) (lf 123154966773776) (lf 7046766631)) (node (lf 3557187605) (lf 1630362445917274154) (lf 123157516910646) (lf 3557187605)))) (node (node (node (lf 13355835527) (lf 1414163272303001642) (lf 16175177933) (lf 113262583201856)) (node (lf 14161240211) (lf 729161) (lf 139104060407996) (lf 136355683172466)) (node (lf 1318945) (lf 16443449557) (lf 3375457) (lf 1318945)) (node (lf 1941645) (lf 9298167940976811344028) (lf 133051108442136) (lf 1941645))) (node (node (lf 13624369291) (lf 68723570860085) (lf 132507124990128) (lf 15033172035)) (node (lf 48932092846101) (lf 129206509461643) (lf 3490077) (lf 48932092846101)) (node (lf 12953329817) (lf 66526963769417) (lf 3375473) (lf 12953329817)) (node (lf 62125695688745) (lf 123709958062240) (lf 136349911810076) (lf 62125695688745))) (node (node (lf 9731956871) (lf 35738221944865) (lf 139104933028083) (lf 131955220676686)) (node (lf 12550627475) (lf 1062970472097464460) (lf 3309875) (lf 12550627475)) (node (lf 434217) (lf 122610379350227) (lf 3383707) (lf 434217)) (node (lf 1466419) (lf 1908841) (lf 128654538260526) (lf 1466419))) (node (node (lf 6493974569610265067656) (lf 1663171) (lf 8121131097) (lf 138553095848026)) (node (lf 8117414157133615939732) (lf 7584096273) (lf 3178821) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 123709890978005) (lf 136349106503696) (lf 58827831894059)) (node (lf 3825655847) (lf 1071986469458690250) (lf 133053121708086) (lf 3825655847))))) (node (node (node (node (lf 1138823) (lf 12282282134) (lf 1941613) (lf 13087752250)) (node (lf 3422724115) (lf 696387) (lf 136905574121688) (lf 136354475212896)) (node (lf 14966595735) (lf 133605361361107) (lf 3244363) (lf 14966595735)) (node (lf 15771984011) (lf 139103053766861) (lf 102264782405656) (lf 15771984011))) (node (node (lf 110511187435657) (lf 103916399648923) (lf 16175194319) (lf 128655746220096)) (node (lf 116558434312338) (lf 14564270217) (lf 3187075) (lf 116558434312338)) (node (lf 53328528777233) (lf 5973401683) (lf 3162467) (lf 53328528777233)) (node (lf 1360113478899384334) (lf 1843423) (lf 102265050841116) (lf 1360113478899384334))) (node (node (lf 112709673787531) (lf 12953559227) (lf 7718330419) (lf 16107724912)) (node (lf 972865490711134344) (lf 1679437) (lf 3309861) (lf 972865490711134344)) (node (lf 88521223381137) (lf 136904298930377) (lf 3252619) (lf 88521223381137)) (node (lf 12953460911) (lf 827491) (lf 15033172003) (lf 12953460911))) (node (node (lf 11745222795) (lf 1441187618644951072) (lf 136355885498580) (lf 15033172054)) (node (lf 120409073868947) (lf 1071970524325265550) (lf 3473723) (lf 120409073868947)) (node (lf 10846928731713944436742) (lf 999920078253801626) (lf 102264245534736) (lf 10846928731713944436742)) (node (lf 133603213631667) (lf 16175145161) (lf 102266795671606) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 35737953542169) (lf 132507057873101) (lf 128655343566906)) (node (lf 10403094675) (lf 1679561) (lf 2072701) (lf 131957099724906)) (node (lf 14966513807) (lf 7852433491) (lf 3162451) (lf 14966513807)) (node (lf 1548459) (lf 139103322218701) (lf 113259898847256) (lf 1548459))) (node (node (lf 9597722763) (lf 103366643761306) (lf 1958095) (lf 138551351017536)) (node (lf 10268893319) (lf 99739700883462732043010058) (lf 3350935) (lf 10268893319)) (node (lf 53330676293657) (lf 1777753) (lf 3342697) (lf 53330676293657)) (node (lf 792729753094504590) (lf 1843297) (lf 113260167282716) (lf 792729753094504590))) (node (node (lf 1171471) (lf 139100906021021) (lf 134156727894194) (lf 16912449603)) (node (lf 50031738724379) (lf 7315628109) (lf 3309863) (lf 50031738724379)) (node (lf 123705863905425) (lf 1008925627771322520) (lf 3219847) (lf 123705863905425)) (node (lf 132504104607919) (lf 15638225095) (lf 105564793733166) (lf 132504104607919))) (node (node (lf 13892706439) (lf 12953452704) (lf 991319) (lf 16241279062)) (node (lf 121506840682651) (lf 6510207053) (lf 3350935) (lf 121506840682651)) (node (lf 12282290311) (lf 53332555816989) (lf 113259361976336) (lf 12282290311)) (node (lf 133053122240658) (lf 1925227) (lf 113261912113206) (lf 133053122240658)))) (node (node (node (lf 9597689991) (lf 94300641405253634983526424) (lf 15906726093) (lf 138550948364346)) (node (lf 12013723795) (lf 13893181639) (lf 139104597410012) (lf 133057014022256)) (node (lf 122056529363086) (lf 14832804051) (lf 3490139) (lf 122056529363086)) (node (lf 1450125) (lf 139103053652125) (lf 10201374744) (lf 1450125))) (node (node (lf 11476787339) (lf 35738222026781) (lf 1657386792527921200) (lf 1597526)) (node (lf 12282159239) (lf 129206375243915) (lf 3383707) (lf 12282159239)) (node (lf 12953329821) (lf 48934106505241) (lf 3506539) (lf 12953329821)) (node (lf 1071952929991475342) (lf 123709958095064) (lf 128653330300956) (lf 1071952929991475342))) (node (node (lf 9961593089371192508422) (lf 16980091037) (lf 68727597867093) (lf 123159127523406)) (node (lf 12550643867) (lf 15906611405) (lf 3506479) (lf 12550643867)) (node (lf 319523) (lf 1558296054712647706) (lf 3473789) (lf 319523)) (node (lf 16174686353) (lf 130857454813350) (lf 11677646894) (lf 16174686353))) (node (node (lf 1187857) (lf 680003) (lf 712759) (lf 128657491050586)) (node (lf 121508719763613) (lf 7583948817) (lf 3506497) (lf 121508719763613)) (node (lf 3825606697) (lf 68725987057749) (lf 128652524994576) (lf 3825606697)) (node (lf 7852171315) (lf 1630361895557480490) (lf 12214640694) (lf 7852171315)))) (node (node (node (lf 11208417415) (lf 1414163272303001626) (lf 16980484301) (lf 12885606464)) (node (lf 14161436819) (lf 860233) (lf 1139544861982818492) (lf 138554706460786)) (node (lf 18143888220177) (lf 14564368533) (lf 3408225) (lf 18143888220177)) (node (lf 1062952877965000844) (lf 9298167940976811278492) (lf 136349643374616) (lf 1062952877965000844))) (node (node (lf 13624500363) (lf 68723570860061) (lf 132507124957360) (lf 15033983072)) (node (lf 48932092911641) (lf 129207314768011) (lf 3522845) (lf 48932092911641)) (node (lf 15100813465) (lf 66526963769369) (lf 3457393) (lf 15100813465)) (node (lf 35737416622097) (lf 1859683) (lf 138548935098396) (lf 35737416622097))) (node (node (lf 96216999387271) (lf 35737953509409) (lf 136905641320661) (lf 133054732320846)) (node (lf 14698111123) (lf 1695823) (lf 3326259) (lf 14698111123)) (node (lf 1315106070263562274) (lf 122610245066955) (lf 83572547584016) (lf 1315106070263562274)) (node (lf 32439284441139) (lf 66528037642313) (lf 131953073193006) (lf 32439284441139))) (node (node (lf 720655664502898824) (lf 1728707) (lf 8121131065) (lf 15033213024)) (node (lf 8117414157133615939724) (lf 1728595) (lf 3195205) (lf 8117414157133615939724)) (node (lf 12550791339) (lf 123709890977997) (lf 138548129792016) (lf 12550791339)) (node (lf 3691405351) (lf 1071986469458690218) (lf 136351656640566) (lf 3691405351))))) (node (node (node (node (lf 1204359) (lf 100617260679318) (lf 68727060930667) (lf 113262180548666)) (node (lf 3422773267) (lf 11953940565911115726914) (lf 16712106216) (lf 138553498501216)) (node (lf 14966595727) (lf 133605361344659) (lf 3359055) (lf 14966595727)) (node (lf 102816082649227) (lf 139103053766813) (lf 105563317338136) (lf 102816082649227))) (node (node (lf 109960827576454) (lf 102816351084699) (lf 16175194287) (lf 131954281152576)) (node (lf 116558702747794) (lf 15638012041) (lf 3227907) (lf 116558702747794)) (node (lf 53330676293661) (lf 5973401671) (lf 3342691) (lf 53330676293661)) (node (lf 1360112928808026126) (lf 14967070927) (lf 105563585773596) (lf 1360112928808026126))) (node (node (lf 10537246859) (lf 106115557187741) (lf 7718199347) (lf 16241942642)) (node (lf 1269787) (lf 6241755211) (lf 3326245) (lf 1269787)) (node (lf 106113677893785) (lf 123709622395033) (lf 3309943) (lf 106113677893785)) (node (lf 11879702673) (lf 860261) (lf 16643981347) (lf 11879702673))) (node (node (lf 13892706443) (lf 12953551024) (lf 138554908754132) (lf 827478)) (node (lf 8043618171440365453450) (lf 1071978770998050958) (lf 3506491) (lf 8043618171440365453450)) (node (lf 100617059360903) (lf 1810525) (lf 105562780467216) (lf 100617059360903)) (node (lf 133602945163411) (lf 16712016073) (lf 105565330604086) (lf 133602945163411)))) (node (node (node (lf 1597587) (lf 35737953443865) (lf 16175177963) (lf 131953878499386)) (node (lf 12013707411) (lf 1745097) (lf 1711436585663037500) (lf 133056611369066)) (node (lf 87971266216078) (lf 6241820693) (lf 3359067) (lf 87971266216078)) (node (lf 1400973) (lf 123709890863261) (lf 10201251864) (lf 1400973))) (node (node (lf 10403029131) (lf 102816283967642) (lf 1958063) (lf 13825065027)) (node (lf 12282175639) (lf 129206509478091) (lf 3482023) (lf 12282175639)) (node (lf 53330676293649) (lf 48934106603545) (lf 3359083) (lf 53330676293649)) (node (lf 1071953480082866342) (lf 6510321697) (lf 10469687324) (lf 1071953480082866342))) (node (node (lf 43433863553039) (lf 12953559197) (lf 134156727763122) (lf 16913031292)) (node (lf 50031738707987) (lf 14832738507) (lf 3359023) (lf 50031738707987)) (node (lf 123708011454617) (lf 1117012018828214424) (lf 3375485) (lf 123708011454617)) (node (lf 132503030849681) (lf 15638225063) (lf 11677491246) (lf 132503030849681))) (node (node (lf 113811198697607) (lf 1597507) (lf 991287) (lf 16643981398)) (node (lf 86322065875085) (lf 6510207049) (lf 3375425) (lf 86322065875085)) (node (lf 100067236438150) (lf 68725718605909) (lf 9664380944) (lf 100067236438150)) (node (lf 133053390676114) (lf 1630362445917470794) (lf 12214517814) (lf 133053390676114)))) (node (node (node (lf 10134610055) (lf 1531963) (lf 139104396091597) (lf 12885450816)) (node (lf 14161207443) (lf 927851487757353094) (lf 139104597409980) (lf 136355548954736)) (node (lf 122056529330318) (lf 16443416787) (lf 3539291) (lf 122056529330318)) (node (lf 1941681) (lf 9298167940976811344076) (lf 128653061865496) (lf 1941681))) (node (node (lf 13624270987) (lf 68723839311931) (lf 132507124990184) (lf 14630469699)) (node (lf 819738705199775878) (lf 129207314800843) (lf 3244303) (lf 819738705199775878)) (node (lf 15100813469) (lf 66526426882073) (lf 3539307) (lf 15100813469)) (node (lf 1450033) (lf 1013431976714764448) (lf 131951865233436) (lf 1450033))) (node (node (lf 9731956875) (lf 1135012671898730652) (lf 68727597867061) (lf 13825253454)) (node (lf 14698127515) (lf 14832738445) (lf 3522863) (lf 14698127515)) (node (lf 417827) (lf 1558296054712582170) (lf 3506557) (lf 417827)) (node (lf 132504104607889) (lf 130857454583974) (lf 119858445107246) (lf 132504104607889))) (node (node (lf 2214731791) (lf 811075) (lf 1684412238985347126) (lf 131956025983066)) (node (lf 6936696433977169445004) (lf 7584096333) (lf 3522881) (lf 6936696433977169445004)) (node (lf 7046897705) (lf 68725987057741) (lf 131951059927056) (lf 7046897705)) (node (lf 1499191) (lf 130307900334283) (lf 128655075131446) (lf 1499191)))) (node (node (node (lf 13355901063) (lf 1414163272302936090) (lf 1135039063399416012) (lf 119859653066816)) (node (lf 29139004497941) (lf 14564270279) (lf 1958111) (lf 138555109113976)) (node (lf 35736342732825) (lf 16443482325) (lf 3490145) (lf 35736342732825)) (node (lf 1433647) (lf 9298154428528259072156) (lf 138548666662936) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 35738221977629) (lf 132506990739632) (lf 15704342595)) (node (lf 84628054252200188107210772) (lf 8634058124478226456770) (lf 3178789) (lf 84628054252200188107210772)) (node (lf 12953329809) (lf 136904298930389) (lf 3482023) (lf 12953329809)) (node (lf 62126769446959) (lf 13060808269526108487714) (lf 12214255651) (lf 62126769446959))) (node (node (lf 11745239183) (lf 1441187618913452080) (lf 139104664576213) (lf 136353267253326)) (node (lf 12550627467) (lf 5302214671) (lf 3211577) (lf 12550627467)) (node (lf 1368103) (lf 999920078253867210) (lf 85771570872336) (lf 1368103)) (node (lf 32439284424723) (lf 66528037642281) (lf 133052584837166) (lf 32439284424723))) (node (node (lf 792713258540826760) (lf 1859779) (lf 8121032761) (lf 128657893703776)) (node (lf 8117414155484147122316) (lf 50033618231379) (lf 3293509) (lf 8117414155484147122316)) (node (lf 11745452171) (lf 139103322218715) (lf 85772107743256) (lf 11745452171)) (node (lf 100617327796375) (lf 1071986469458493610) (lf 138550679928886) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a862b981c10bb1 0x1a8e0e081c30b99 0x1a8c2b081bf0acd 0x1a14178865e8d47) (w 0x156c27746a58d2e 0x1a0419e85988d4f 0x12cc27b46a98d2e 0x1aae1e083d289ef)) (q (w 0x1382356c55b099d 0x1abe28d84e18ab6 0x57427f85190989 0x1a9c26746b1850e) (w 0x1ace2ad853a899f 0x1ad614982af05cd 0x16da35bc1bf04c9 0x11b42ea46b9846a))) (q (q (w 0x11d42fe46bb8bc2 0x11bc2f746bd88da 0x68a35fc6bd0cde 0x7a400846c182f6) (w 0x1b160a081168d87 0x78425f854b09b1 0x8dc12f44d982ba 0x115c11d848e8d8f)) (q (w 0x6ec1ef843488af 0x6340c884968377 0x1b2e27084ee8d93 0x1b361d28143022d) (w 0xee2367c40b086d 0x116c22746d18742 0x1b561a383ba8da7 0x1b5e2a885530a39)))) (q (q (q (w 0x17ba36cc3490775 0x194236dc113015e 0x45236ec11500e2 0x18d400846df80e2) (w 0x147a371c0650dc3 0x1b9627a851f8a42 0x13c2285c5210a15 0x143a373c5510aa6)) (q (w 0x1bae28d86e98ab6 0x138a258c4b109cd 0x12c428a46ed8aa6 0x1bbe374854e8963) (w 0x42378c64f0021 0x18f400846f38c32 0x1bde30280108deb 0x9b237cc0d101a6))) (q (q (w 0xa4a37dc2690326 0x6ba37ec38d0712 0x12bc26946ff82d2 0x1c0627981a509a7) (w 0x1c0e13d827d06bd 0x1c16338846d0d3d 0x1c1e30e84750bcd 0x302384c5eb0021)) (q (w 0x12cc26b470b815e 0x1c360e2826a89af 0x18742f7820b0cdd 0x1c3e23a85fe8417) (w 0x15421c2c3850525 0x153426045518aa6 0x1a1226fc15d09be 0x452388c66508da))))) (q (q (q (q (w 0x13ec143471380ce 0x1c5e1d284a08e2b 0x1c66304846d0c25 0x131a38dc3490d7d) (w 0x44a256c15d095a 0x1c7606d84c78152 0xd2438fc45b0911 0x99c0c582288e43)) (q (w 0x4ec3854723848a 0x8ac01c82288e17 0x45401a822e8e4b 0x1b94131472781be) (w 0x1c41d581188e53 0x187423886288e57 0x1cbe23886828e5b 0x116c22647318cca))) (q (q (w 0x1cd61e083fc8e67 0x1282380c70104c5 0x156c28347378746 0x14462a985108a0f) (w 0x122c1f486fd0769 0x1cee1f1866a8e73 0xa4a39ec1d304d5 0xae41af473f859e)) (q (w 0x1d060b481b48573 0x1d0e11b82350b79 0x1d162dc82350c21 0x178a3a3c1870369) (w 0xf623a4c5a10482 0x8523a5c27904fe 0x18c4008421589be 0x2ac0f1820289bf)))) (q (q (q (w 0x1d36151843c8157 0x19ca3a7c4af0a79 0x1d462d9868706e6 0x1d4e0c6819907fd) (w 0x87a2adc55b0a5d 0x9923aac23d02f6 0x1acc2974757837a 0x14ba359c3f1086a)) (q (w 0x1b9c13047598d4e 0x1d762ad854e8eb7 0x12fc3afc54b0945 0x69a3b0c15d0006) (w 0x1e4060476382f6 0x68c267826280f3 0x129425180028ecb 0x12d429783f08947))) (q (q (w 0x14be229848e894b 0x138e271855309a1 0x1782365c6cb043d 0xd8a3b3c61302f6) (w 0x12cc274476981c6 0x13a6270854e8967 0x100a3b5c06d022d 0x100a3b6c0390076)) (q (w 0x196a01bc035006e 0x12bc279476f85f6 0xbec2b744af8a7a 0xe0e1c183848a7b) (w 0x6c21c2c53f0a65 0xfca3b8c18d0326 0x154c298477382f6 0x154e1f284368a63)))))) (q (q (q (q (q (w 0x14323bac31f0935 0x140a286c4fb0a96 0xa1c15684fb0a96 0x1dde0a181128a07) (w 0x15da3bcc43d0c4d 0x6fc3bdc5dd037a 0x1a8c3bd477d833e 0x1dfe20384928ef7)) (q (w 0xb9a3c0c2f50c4d 0xdf414947838862 0x1e1e11e85a68f0b 0x1e0a3c4c3190525) (w 0xbd42b3478380e2 0x1e3609b83b88f17 0x81a3c7c3450525 0xdec3c2479183b6))) (q (q (w 0x10c403882ea8f0b 0x1e4e2c5801085d7 0x12d625a854f0925 0xa1c001875f09f5) (w 0x77e0ef876089f7 0xeea3afc0570229 0x1d861468291069e 0x1e5608a80930d99)) (q (w 0x8b23cbc1e5045d 0x10a43344799848a 0x1e7618d84948f37 0x1e7e33180cd0b5d) (w 0x1e862e482090b01 0x1e8e02b81410229 0xec23d2c29f052d 0xa441ce47298e52)))) (q (q (q (w 0x794103439b8736 0x1e9e0f28202873b 0xd8c3d4c31f0895 0x4f438e47ab860a) (w 0xdfc24c47ad874a 0x1cd621487348f5f 0xee23d8c1e508a1 0xec16147b382a2)) (q (w 0x98201dc36306be 0x12d428742c38482 0x101c1f7436386a6 0x1ed61f1843c896b) (w 0x51c13447b7893e 0xc0417f84fa8f73 0xd1c1a082928603 0xcfe19f878e8683))) (q (q (w 0x13ee21e8197086d 0xd4c299853f0a25 0x42299c2ab07ea 0xa229fc16b02fe) (w 0x1e3e0418081002a 0x45a3ddc36b06ad 0x35c08a47bd8272 0x1f0620984688f7f)) (q (w 0xa84184844b0916 0xff414b87a5051e 0xfaa3e1c3c1093e 0x1f1622e840f881e) (w 0x112c1898489081d 0x1762207c2930f8a 0x174418447c785e2 0x1f243e0844a8f93))))) (q (q (q (q (w 0xf4c207828f07ce 0x1f0c1e0849f0ba2 0xff415d82bd056a 0xf0424f85d10806) (w 0x4e408742bb8016 0xaea3e0c057081f 0x94c13442bb830a 0xb9624f82e48f87)) (q (w 0x127c3e4c1910805 0x11bc2e447cb8782 0x11742f0801103ce 0x17441fb844b08a2) (w 0xa1a15dc2bb0f96 0x841ea43f78a02 0x112c3e283d308df 0xaee24f82bb0782))) (q (q (w 0x124a280c42b0941 0x5341dd45e18dce 0x1f2e11e821c8f8b 0x12823e6c11b0771) (w 0x122a15dc4290576 0x105414947cf865a 0xaee2e882bb082b 0x80a3e8c2f50ac1)) (q (w 0x7c10347d3812e 0x10a425047d587b2 0x122418b84148faf 0x122220ac4150626) (w 0x105415d47d98626 0x8414b42bb8ba2 0x1aea20ac3d307aa 0xf8c24242bb8576)))) (q (q (q (w 0x1f7622d84948fb7 0x1f7e0bc82a907fd 0x1f86159837d06bd 0xbd41dc814b0ac1) (w 0x174c3e385dc8fc7 0x13fe27f82868fcb 0xa1a234c4690895 0x148428a450d8a1a)) (q (w 0x143e353850e8a2b 0xeea353c3890929 0x8aa3f3c3b90632 0xed23f4c0d5048e) (w 0xf42e882c10742 0x1fac1d183b48fd7 0x112c148831b063e 0xed424184148fd7))) (q (q (w 0xabc24d8469074a 0x17443f58293059e 0x10a41fd818d0896 0xabe15d87350782) (w 0xf04225845d0d75 0x86c27484908fd7 0x99c2e585cd046e 0x114c0bc818b0306)) (q (w 0x126c2f1836b03b6 0x1cd4228818d0896 0x175c16782af0bb2 0x17443f582930566) (w 0x10a415d83c107f6 0x1fae1f18436855f 0x127c0898033022d 0x29e04780a68fdb))))))) (q (q (q (q (q (q (w 0xa5a184c27d0611 0x9ec160429784f2 0xc2e13e830a8583 0x1e0a15fc27b057d) (w 0x9643bd47838756 0xbae1d582ea8ef7 0xab23d2c2790f49 0xf1c1f042ad84e6)) (q (w 0x11661e4845887c3 0xc0a0f0c15703c1 0x5540b2430384ea 0x5660ac83be82ab) (w 0x1e8a0b2c3a70571 0xe8c1dd42b9874a 0x55e0ab84d8877f 0xc0226cc3a50771))) (q (q (w 0x12a4001430184ea 0x12ae25580028953 0x572001c4a70005 0x13040ae44a7897e) (w 0x1306261815c897f 0xa1a0aec4c502b9 0x151c23b428789fa 0x11de2a484768987)) (q (w 0x12f225dc5210975 0x152c29244bd89f2 0x13262a584c8898b 0xa1a25fc54d097d) (w 0x151400142878a9a 0x130629c84c08007 0x13fa254c5190951 0x13b426e44f98a32)))) (q (q (q (w 0x12ae27684aa89bb 0x5661e2827702b1 0x421e2c27f0021 0x191c00844ed84de) (w 0x13fe322801089fb 0x4228cc64b0021 0x15ac00845218c82 0x14e604e83088a4b)) (q (w 0xa5c1ec820302dd 0xc240038097013a 0xe8c1d082c10522 0x10a41fd803d0fae) (w 0xaec15783c10e6a 0xabe06687ca812f 0x98215dc3670771 0x63411543a3846a))) (q (q (w 0x8122a3c22f0a8b 0xc543d4454982be 0x113418b84508a97 0x12141e584a08a9b) (w 0x108c25047a38d76 0x12823e5c5dd0f53 0x1fc62e987ef885a 0xc6418f87a30a95)) (q (w 0xed419f86ba8f47 0x174414987a30ba2 0x1e8e0cc84988ba3 0x1d7425a46a78d4e) (w 0x1fd606a822a8fe7 0x33424986ef06ad 0x1f6a3fbc23d06e6 0x2cc1e247f988ba))))) (q (q (q (q (w 0xf7435847fb816a 0xe942e843dd87be 0x17460a087d087bf 0xfba358c7cb0776) (w 0x153c234855b077a 0x1d241b1849305fa 0x12341488367071e 0x1d262f0826286c7)) (q (w 0x1ac61d286b10fe1 0x12d23e5c3e30915 0x8c413447d1877a 0xe142aa84930ffb) (w 0xc2423483bd096a 0x1d841b187ad0b9a 0xd9c24683510522 0x16843fb85cb0766))) (q (q (w 0x1f8a1b1c407071e 0xee21d9c5a1071e 0x17222aac38f0296 0x8aa2d0c1e508ea) (w 0xe143e84761848a 0xd5c184851308a2 0x16843b080c701b6 0x1fdc2e5837306a2)) (q (w 0x16862ea85db080e 0x1e8406381790f2d 0x156c161835707e6 0x15642a784f70dd2) (w 0x1734120811f0926 0xd8c1a485810b42 0x1fdc2e583730522 0xf7c1dc85db080e)))) (q (q (q (w 0x174404b85dd0d62 0x25c2ed82ab0bba 0x1fc42ee83df0766 0xb0e0ba8156812f) (w 0x25e3d483a5012d 0x25a1b1c2fd089d 0xbd42e94097874a 0x5042b084a1085a)) (q (w 0x1aec20e87dc8767 0xf7c04b85e3071a 0x1e00380e6812f 0x15660f380b30405) (w 0x80a2b0c3e309f5 0x6dc3a4458183b6 0xf8c21b843d080a 0x7942a287968b43))) (q (q (w 0xee41d985dc8a8b 0xe843d483a106fa 0x172e0b682048767 0xf7c04b83b30bad) (w 0xece2a88490812f 0xf7e2ef84710ba9 0x4207dc0a301f5 0x16c08b45d18032)) (q (w 0x176e3d184948baf 0xc0a2f1c1270e51 0xe5414943038a1a 0x1ac624d850d8726) (w 0x1e723a4c1790e69 0x4b413047618632 0x1e860eb826a8f3b 0xfea355c4290d55)))))) (q (q (q (q (q (w 0x108436747d18782 0xb3416383ee8d9f 0xb36256852c858f 0xec2296c6d70761) (w 0x1f4236bc2610dca 0x10a43e8c3c10f92 0xf6415083d48fc7 0x178e11a85e28543)) (q (w 0x8b23ffc2a30d9d 0xc2a400c18901b2 0x80a401c3650136 0xf9427d48058132) (w 0xf9436744fb8846 0x201e0f282008d9f 0x1faa3e4c7c907f5 0x1ea2404c4290816))) (q (q (w 0x840b7480b8752 0x172a010c3d507a6 0x108c2b0416f816a 0x203619684888ac3) (w 0xf4a1f4c3e90525 0xa7c20a480f87ce 0xd0c149441587a6 0x200c1af48118696)) (q (w 0x204e11b82609007 0x10f240ac23704c5 0xf3c10248178846 0x206e063810e9033) (w 0x8a23adc75b0921 0x11420c1c1e50306 0xa8c3554307860e 0x8dc2d0481d853e)))) (q (q (q (w 0x1f1c2b085dc903f 0x79411545dd8d76 0x2086024807a8f8f 0x1132411c419092d) (w 0x25a29cc44b0a72 0x1aec1ef85dd07ce 0x209e1228266904b 0x25c1a288250915)) (q (w 0x25e35d83df0bba 0x177603081330229 0xa4a35dc0970fe1 0x105c40847f1881a) (w 0x55e0f88156904b 0x7c627c854108b1 0xd5a2a0c2cf0f11 0x1d8414947898a2a))) (q (q (w 0x9aa3b0c40b0ffe 0x46c13447ff826a 0x174c1d586ba9053 0xa544074097812e) (w 0xe9c3f745d3885a 0x203e05981128d77 0x802415c4b1043d 0xd1437e482d83b6)) (q (w 0x119a417c3bb0772 0x20ce24388318636 0xfda41ac0af022d 0x3341aa483785ee) (w 0x20ee17985ec9073 0x8b241ec2fb0ac5 0xbc42f6483f830e 0x210e06887089083))))) (q (q (q (q (w 0x17b4422c2f50ac5 0x17e417885f2908f 0x212e17885f89093 0x213612083790e51) (w 0x158a427c2f30ac5 0x16c42748519076 0x214e1e08402909f 0x210a42ac8410bf1)) (q (w 0x20f42fc484381a6 0xcf410986d6907b 0x8dc365881490af 0xe3c1c5829290b3) (w 0x178e1b685e290b7 0x2176119820d04c1 0x12b20dcc1b902b9 0xc4c225485f8422))) (q (q (w 0x1740d948618636 0x218e1e0886080bb 0x17ca432c3130611 0x62c0da48678772) (w 0x4dc08a41b58366 0x21ae1b383b090d3 0x1bae1d886eb06a5 0x100c1fe82d10581)) (q (w 0x21b60f4822a85a3 0x21be07e808d0201 0x20e04182a70f1d 0x9b23c7c2a30525) (w 0x2641144871827e 0x3343aa4873845a 0x21de42285f890eb 0x8f43aa84e90efd)))) (q (q (q (w 0x21e60af81a489d3 0x21ee04a80170021 0x98a43ec1c90875 0x25400846cb8d96) (w 0x22060f5845090ff 0x812441c2f50ae5 0x9ec175488582d2 0x4b42c842eb84f2)) (q (w 0x2226271821a910f 0xe62445c0e10229 0x133c0d0488d85aa 0x6400d83d8911f) (w 0x2d405986e09123 0x7e00f83d89127 0x20b244ac42d05cd 0x20b60d0821b02be))) (q (q (w 0x21fa44bc4d70966 0x22661028201016a 0x86a44dc3e307a9 0x1fc20eec1dd0476) (w 0xcfa11dc43b0e9a 0x4523f8c2e70562 0x1e3c243489d81a6 0x100411181ea8f1f)) (q (w 0x104424a8497059e 0x88c13e878e8447 0x116c226844b013a 0x88e22d848910c2) (w 0x100630382f50ac9 0x1952226c2f10c35 0xbc4313478f9106 0x22861788664913f)))))))) (q (q (q (q (q (q (q (w 0x1992424c8490bd9 0xde41d848a388ea 0x14e41ae87d0914b 0x218422587d70852) (w 0x17c423a866286bb 0x229e387867090c3 0x1222451c8a30be5 0xbc4328435d86ba)) (q (w 0x45a455c66b1153 0x131a456c0ad00d6 0xbc427f48af81ba 0xcc2e844df89be) (w 0x15922e8c1b1035e 0x22ce30388b185e6 0x8b23b5c3ab0ed5 0x174245ac18101be))) (q (q (w 0x186a2e8c22d10e6 0x21f245bc56705ea 0x1ac379487d884e 0xbcc30d48b980ca) (w 0x22f617985669177 0xf6245fc2a1052d 0x22f430d48c18782 0x230e09c85d6917b)) (q (w 0x81a232c77508c9 0xbcc30347758132 0x21f620c887c918b 0x231e0be87710459) (w 0x1dba231c46508c5 0xdb42de446585e6 0x36c37a476f86d6 0x19da464c60b01be)))) (q (q (q (w 0x10f2465c65305e2 0x19429248cd884a 0x189a292c06b00be 0xbc42bb444d889a) (w 0x2346178858c919f 0x19ea469c2f30af5 0x19ee3b785b106f2 0x8b23b7c2f30ca5)) (q (w 0x235606f8115006a 0x21ee08a887b0455 0x21ea46bc45b092d 0x2a4087487b91aa) (w 0x114c1b148d581b6 0x1954441868086c7 0x236e179856e91b3 0x233e23288cf0ad9))) (q (q (w 0xa3c1cf48d991b2 0x19ec3a8439f851a 0xe7e1cf83b88cf7 0x1d4600b801d0365) (w 0x6ba46ec33f0911 0x237e24f8191032e 0x10da470c1510775 0x108c2a944378832)) (q (w 0xf8c21184388aa7 0xf8c211843691c7 0x23961558356886f 0x136c0aa815b03c1) (w 0x4c04384a9099a 0x6840d1821b043e 0x97c27786ad09c2 0xac10f415b82f6))))) (q (q (q (q (w 0x133635684e10346 0x5ec12f815b09de 0x13360bd84cc82b7 0xb8a26dc17b07e1) (w 0x95424e42e385ca 0xe941dd42e58a1a 0x239e0cc843a893b 0xcde19883370b25)) (q (w 0xcdc2ce83330d09 0x199419e858e866f 0x2cc3ba880e91d3 0xcdc474866e8eeb) (w 0x16341998650866f 0x1d06217874091d3 0x23ae33f83330b2d 0x6ba476c2f10b31))) (q (q (w 0x2540f748ef806a 0x6ca0f7c2050402 0xd041dd48ef91de 0xcb4245833691e3) (w 0x23d621784a091e7 0x1324143800102a9 0x5cc1f085290a56 0x91c1344001878e)) (q (w 0xa1e1c086d082e7 0x1c221e3c38f11e1 0xee2264c0a9015a 0x9fc1e145298282) (w 0x14ae21187ea8787 0x13222a0c27b0a81 0xeac2ee44c9815e 0x1efe1d487be8bbb)))) (q (q (q (w 0x22ba3f5c0ad1185 0x1c0c01d48af8752 0xc0e13a83028077 0x21320f8c3c903e1) (w 0xeac1744703824e 0x168621185a085d3 0xfec1fe803d0581 0x1f861d087e0807b)) (q (w 0x45a426c12d10ad 0xe943ca4857803a 0xf0423782968f2b 0x14003446f8d56) (w 0x1aae28f83b0800f 0x230e33082f30af9 0x23de2af82f30b59 0x1dfa3fbc2ab0fed))) (q (q (w 0x34440748f98aa2 0x2cc0f3820691f7 0x230e24888c2840f 0xfaa47ec1210b4d) (w 0x1dda1f5c3d50542 0x15041dc4777874a 0x6c40c780808a83 0x2cc402880e91ff)) (q (w 0x240e1d484a09203 0x1cd2482c0af0225 0x4d43e149078316 0xb3616683e08f87) (w 0x15c15c802f00f9 0x22640b3801087c3 0x2cc05a801082cf 0x1b1602f86c49213)))))) (q (q (q (q (q (w 0xf62485c1690401 0x2cc40248bf917e 0x24362388664900b 0x10ea487c2ab07e9) (w 0xa9c01449118832 0xd961d08364854f 0x10ea489c0930455 0x106424d49158842)) (q (w 0x10642318822922f 0x15e417a865c88c7 0xc5c23349198d2a 0x16ec1b98678862f) (w 0x247615483569237 0x109c48fc1cf0361 0x248e124822c9243 0x8a2492c42907fd))) (q (q (w 0x74101492783ca 0x119a00ec1e5100e 0x24c101446783ca 0x24ae20284349253) (w 0x1242496c19707f9 0x122a1aac35506c6 0x10b439b43639066 0x142e28582e08e6f)) (q (w 0x21ca3c1c2a90f05 0x133c12f483382fa 0xf8c24344cf8346 0x9440e9826690e7) (w 0x24c622d8486925f 0x24ce32a82ab0ce5 0x24d62f2817b0bed 0x24de09281210ab9)))) (q (q (q (w 0x194249cc2a907e5 0x108c1ea493b88e2 0x24fe09f826a927b 0x98a00bc0170225) (w 0x68404b4941837e 0x57c0bc81b70352 0x250e2a9850c8353 0x122c295840d1021)) (q (w 0x116426e8542881b 0x19b20f0c1f503c2 0x12720fac47308ea 0x11ce09e84598692) (w 0x67226ec4531019 0x189a016c035005a 0x1b1a2a1c77d0d46 0x18d41a045e18bc2))) (q (q (w 0x11a23bec5af071e 0xa2e13f827d0516 0x247a4a2c181124d 0x4f436a491f80be) (w 0x20ae41583568dab 0x12924a3c46d0cc5 0x10d4262853b02b2 0x11ac108847f094e)) (q (w 0x66c0cb808088ff 0x1dc040856e894b 0xd9c07e40778236 0xe940a18114894f) (w 0x252615b8650898b 0x4544a5c0d30dc1 0x21ee43d8112929b 0xcec41b494f81aa))))) (q (q (q (q (w 0xebc3bf43398672 0x153c2778237102a 0x12441b586628677 0x20de44481a0875f) (w 0x2c60b680b10409 0x10d417c81770599 0x68c009815482ef 0xbc44a441558342)) (q (w 0x1adc119885e859b 0x140a35bc1bf04c6 0xdac1bb837505e2 0xb36166866286eb) (w 0x15443bf82f906e9 0xf721bac26309e2 0x123c22b843508aa 0x156c2a8874f058e))) (q (q (w 0x178427784f109e6 0xb1e20382370d8e 0xc3422180890605 0xdac3dd83530922) (w 0xbc432882b70cc6 0x1ba4154866705f2 0x226278855109de 0x21ea03bc04d00ed)) (q (w 0x131a15bc0d5026e 0x228432842f981a2 0xc361e081f48607 0x19bc23583c10cd9) (w 0xf7602f811486ef 0x1b82221c4050e91 0x34c3af44558fd6 0x155c24086aa88af)))) (q (q (q (w 0x1b5a281c4910eb6 0x11ee281847d08f6 0x11f6335873b0879 0x23c2281c8730cd5) (w 0xbc433545578aaa 0x13c447c866a8bc3 0x21a43cf46d78b42 0x4c436e4749818e)) (q (w 0x1eea36ec0c70f3e 0x87427385150f06 0x1b761d586630dba 0x16ba3adc5a10cd5) (w 0x4a4091858f05f2 0x1ac032856f0dc2 0x1d6a3c1c11b00be 0x21a635f885f85e2))) (q (q (w 0x222605480d1021d 0x1536228854d0611 0x12d40bc89210cd5 0x6dc23e48f987ea) (w 0x13dc2a786c70efe 0x1afc47c85370ab6 0xef41e086690556 0x16bc02f88890a9a)) (q (w 0x4bc093858f0ade 0x8dc434811b025a 0x19941b583ab0ca2 0x240c33188f5074a) (w 0x8dc42f447d885e 0x5e448f486986d6 0x12cc19d821b0cd6 0x23e40fc85370ab6))))))) (q (q (q (q (q (q (w 0xef41e086690556 0x16bc02f88890a9a 0x4bc093825d0ade 0x8242c788690236) (w 0x1944332847d0416 0x240c1d583a50cc6 0x8dc2f7842f11ea 0x199212ec6090c3a)) (q (w 0x17c46d433b85e6 0x7d223ec6510cca 0x1d6a12ec5ef04ba 0x19423adc36b0efe) (w 0xbd42b746dd8dba 0xd5248fc66b11f3 0x9b21aac5510a22 0xc440f84147828e))) (q (q (w 0x3ac24882cb0536 0x7c61bc83b10926 0x19920a3c1c5028d 0x714136429b85f6) (w 0xc4617a86508597 0xa6c249c3a511e9 0x73433581cb0ade 0xbcc328492184ba)) (q (w 0x19aa4a4c4a10756 0x15bc4a484270536 0xa6e0a1813f0cca 0x97612e892104da) (w 0xf4a1f2c3e50879 0x21a436e49218892 0x1afc21789030cc6 0x1b7630e823703b6)))) (q (q (q (w 0x194433483ab0a01 0x240c33188690eb6 0x13c42a886bf085e 0x1b742c782090f3a) (w 0x140630e82370bde 0x97428084930cc9 0x22240f544938c12 0x16bc2c7856f00be)) (q (w 0x974093812d025e 0x1406249811b0c3a 0x1e0c08a809903d5 0x46c2808665074a) (w 0x124e30e825d0926 0xcee328833b0add 0x1ddc087872b08f9 0x11f60f580950132))) (q (q (w 0x153c075809f03e1 0x139c27084bb0a3e 0x11f414d8492813f 0x24c20f8c49304ba) (w 0x10c4454425d87c6 0x11f61b688388537 0x124e22d87a30fb9 0x1b8a105c7210415)) (q (w 0x140608981150152 0x1b7644488ad1299 0x140403280d10dc1 0x140609888ad0dba) (w 0x1262080c31d0201 0x9740fa46dd88b6 0x7c433885ef0d7e 0x194433282f10cd6))))) (q (q (q (q (w 0x7c647a83ab074a 0x86a371c3ab0ca1 0x1cae0d0872183fa 0x1d6e335873b102d) (w 0x1cd41ae84050a5d 0x1fac068894a8a5f 0x16bc2c7856f0bba 0xeac093812d025e)) (q (w 0x6dc0df875a8f47 0x19ac39d840c902f 0x110c247440d8c6a 0x1ab427085510e56) (w 0x110e11b84ef09e2 0xeac03085d30d69 0x15bc20688a90852 0x2054096812f0b1e))) (q (q (w 0x7d418686350886 0xd74229845d102e 0x175433881f5061a 0x138439544438bde) (w 0x7ec41b45d38d5a 0x174c27786c703f2 0x19a40bd8817046e 0x182433286bf0886)) (q (w 0x19c40f885d50bde 0x8ec1dd44438c3a 0x15bc21081410fce 0x6dc0df81bd0cd6) (w 0x1b1a11dc3a50c6a 0x7740ef46b5911e 0x58427084cd0436 0x1b1c35a84ef02c6)))) (q (q (q (w 0x77a395c17b046e 0x87c015816302c2 0x133c35a821b03ba 0x17bc2e186670c66) (w 0x1b1c27784e1046e 0x7761e0852e8057 0x1544015817903ea 0x8dc2f786c709e2)) (q (w 0x824239858e8057 0x17bc11d802b03bf 0x20c21f402b8ce2 0xcfc1a482d505ae) (w 0x15bc0a083bb0772 0x6dc0df81bd0cd6 0x1caa11dc3a50c6a 0xac334823b03be))) (q (q (w 0x18cc30e84430d7e 0x17542f785c30cce 0xae304867103e2 0x23320efc17b0cd1) (w 0x9a216bc66b0e76 0x11ce3cf8443849e 0x240c3d4842d08c9 0x4d42b7879f0752)) (q (w 0x10b44554465827e 0x240c297c7a9099f 0x182423284730752 0x27a232c6650056) (w 0x10a44a4409f86f2 0x8f404f87550cd2 0x4ec2b785af0b1e 0x18cc08d813f026a)))))) (q (q (q (q (q (w 0xdac248409f8882 0xea422983ae88e7 0x17bc18687d706ba 0x1dfc2298502875f) (w 0x6dc0d145038922 0x16bc3df826d009a 0x140c1b583790cc6 0x134c2a783af0cd2)) (q (w 0x175410f84e509c2 0x198c37487ba875f 0x100c1d4854f0552 0xc343eb842903ba) (w 0xebc0bc817b0cd2 0x27c3fe85ef0baa 0x7c42ea860908ca 0x11e4332802b0ce2))) (q (q (w 0x27e2f781f50d7e 0xdf40eec33f0775 0xe3c0ee43af8da2 0x6840db826c8807) (w 0x1f5c334817b0286 0x182404f83a50056 0x140a232c1f10baa 0x13842a782bb8576)) (q (w 0x13442a882ba8a07 0x140c10d81fd08ca 0x19a40bd81430ce2 0xac2f786bf0fae) (w 0x1754304809f074a 0x100c1dc42bb83e2 0xaec11e85af0807 0x182433886350d7e)))) (q (q (q (w 0x27c1d2802b0286 0x27e20589148057 0x6dc0df88e30cd5 0x5ec1f881a1080a) (w 0xaee1de83c10cd2 0xfc62e984ef04bd 0x1d3418984170525 0x19ac21187db11c6)) (q (w 0x5ec1f881b7037e 0x1ccc227830d0cd2 0x116c31a81db03f2 0x17bc186822283f3) (w 0x1f6c16b84148627 0x6fc335873b0846 0xe140d082bb036e 0x5ec10d84e509a6))) (q (q (w 0x18d40fc83130cd2 0x163a15dc45b0bde 0x1e743ed88e3104a 0x6dc0df84ef0cd6) (w 0x5ec10d83f109c2 0x7e418981fb0cd2 0x182431a845b0576 0xac0f885d50bde)) (q (w 0x7e62f781f50cca 0x1afa111c3c10445 0x14d20fcc61d03f2 0x163c26d812d0d56) (w 0xf0419688110cd2 0xf9c29c8485077a 0xe4c2868395070e 0x235c36e840506ce))))) (q (q (q (q (w 0xaee332863508b6 0x8d42d7823103ea 0x182430e81f90d7e 0xac0f885d50bde) (w 0x69c03b83b083f3 0x121426b851f065a 0x66c1f385370a6a 0x101414984db032e)) (q (w 0x235c1b382d5062a 0x113c1de82510932 0x5ec22d86350e66 0x101446b40778cd2) (w 0x66e1de825109b6 0x69e225809d03d5 0x86c27283850336 0x19a40bd845b03b6))) (q (q (w 0x1754304802b0446 0x12cc39042d783e2 0x1ccc03b819b0a6e 0x88c334817b05ae) (w 0xac33281f90bde 0x1afc30481f10baa 0x15ba16bc5ef03ea 0x6840db81c110e2)) (q (w 0x1cca18ac92f0cd6 0x117c24c41a7834e 0x19a40cd81a6872b 0x1754304822308b6) (w 0x1afc0fc802b03e2 0x76c0fe80768337 0x5ec18a407783ea 0x14dc26b83130cd2)))) (q (q (q (w 0xac2f781f50336 0x7c42ea81f90d7e 0x32425441a78c12 0x130427582430196) (w 0x1ffc2d740c982ba 0x58c0b080c90472 0x65c03b8221034e 0x19a429b817b0966)) (q (w 0x7d418988d70336 0x170c33386330d7e 0x7c42ea85ef0c12 0x964332802b091a) (w 0x1de16b823103f2 0x8d436e83910b5d 0x82c2c740c98462 0x32e30e85ef0412))) (q (q (w 0x13bc18981df0ba5 0x32406585ef04be 0x1dc11d802b0c12 0x7c42ea861d0d7e) (w 0x16bc09b84028197 0x5861d28635046a 0x32e2f780cb03e9 0xcfc1c682510db9)) (q (w 0x1dc01586350e3e 0x20ba015c0cb0d7e 0xac0fa407782a2 0x10c4455402b8bde) (w 0x1e0c41a40cb884e 0x213423d858f0236 0x10bc481866306d6 0x19bc30482370cca))))))))) (q (q (q (q (q (q (q (q (w 0x2bc44241518056 0xdac426858f02c7 0x19940a883a90cc6 0xac3378609046e) (w 0x66e155882a82a3 0x56c0df87a90cd5 0x170c31987d70cd2 0x1104304823703ee)) (q (w 0x69e0a885d50056 0x43c3e0805b0dc1 0x139c154878883bf 0x77c063821d0f92) (w 0xddc10181db03ce 0x7c601580af0c12 0x31c0ef81e70405 0x19a40bd82ab1056))) (q (q (w 0x46c097856f03e2 0x21342c780af08f6 0xea4328866306d6 0x17540d3849f0756) (w 0x8dc332802b02a2 0x54633786090ce2 0x5440d3c46b0cd9 0xf0445f41518cde)) (q (w 0x7e629784a083e3 0x16bc06b81310db5 0x7f61b583790cc6 0x16c105c0330dc1) (w 0x4bc36d81170ade 0x7dc0fe847b0236 0x2bc30482370cca 0x5b437041fd8056)))) (q (q (q (w 0x15bc111c1df01a6 0x46c093812f0b5e 0xea4331836b08f6 0x1564057820503fa) (w 0x19c411b86650056 0x544109858f0c12 0x11ac33741518cde 0x5440d341fd8cda)) (q (w 0xdac40f41518cde 0x13341ba83f28473 0x13bc2ad817b080e 0x90e11b81bf04c6) (w 0xfa2045c08b03c1 0x78621d843d0836 0x198a16bc8790409 0x19c433289030472))) (q (q (w 0x55a11cc1510c12 0x55e10f821b010e 0x78211cc4230471 0x31406081d5063a) (w 0x1b843f58023093e 0x2bc2ac81df01a6 0x4bc2d7858f0ade 0x8e408d8127025a)) (q (w 0xac0a886650c6a 0x19441d584a08473 0x8e4335866505e2 0x59e06981668627) (w 0x8e4335829b0cc9 0x10ac454429b8626 0x175418ac2430cd2 0x199c31983130536))))) (q (q (q (q (w 0x19ac30486710cca 0x88c10242398472 0x163c2b780af0ab2 0x49c096812f0b5e) (w 0xac33282390236 0x8e60e3853c8447 0x1754111816903dd 0x1d4443f429b8056)) (q (w 0x5a4442820111de 0xdd60db875a8627 0x15bc1d5806105cd 0xbdc17d86510112) (w 0x19ac0df826305e2 0x240c331836b103e 0x19c414d8665046e 0x24f2044c60902a2))) (q (q (w 0x1ab439d81a102be 0x19ac11b826309de 0xf0c0a8867106ea 0x224334817b0446) (w 0x19a4121829b0c12 0x199c319829b0112 0x187433886650c12 0x32e06586648113)) (q (w 0xc5414dc4230cd5 0x18cc04480cb0baa 0x19c433286090cce 0x59c08740898c3a) (w 0x32e057805f1112 0xf0c39d84150915 0x206a0b3c635081a 0x13840d2821d009a)))) (q (q (q (w 0x240422a42e78d5a 0xbc40b3849f0fda 0x15bc3d180af0ca2 0x46c096812f0b1e) (w 0xac0a882230112 0x19aa044c6650c3a 0x22a20a8c08910fa 0x8e418941678756)) (q (w 0x544332802b0c6a 0xa8c28641518baa 0x88e38f89310dba 0xd5a11cc19308c5) (w 0x1384374821f0fbe 0x16bc11a826309de 0xe0c28686630f3e 0x27a17bc3670c6a))) (q (q (w 0x27c11c840b120e 0x1adc19c409f8112 0xd9c28f84ef0762 0x68424d84d50d5a) (w 0x1cd40af8179031a 0x18cc1e0841307d6 0x19bc30485c30cce 0x27c0d3866b037e)) (q (w 0x544044861d0cca 0x13840ab409f8cde 0x98c0ad84ef0422 0x250c2d7423982f6) (w 0x8e411882350936 0x199c31984410832 0xac0fb86350b86 0x19bc0d386090cde)))))) (q (q (q (q (q (w 0xc540db8910862b 0x11ac11c43158cd2 0x21ac24d4239837e 0x136c13284050902) (w 0x1ab4298851f09de 0x5640aa84d109aa 0x12b425f85270996 0xb8a0aac44102f6)) (q (w 0x14341fa82950552 0x10141f5849b077a 0x6ec328804d02be 0x1d3c17886c10342) (w 0x13bc27986ad0ab6 0x18d40aa821104ca 0x8cc11881bf02f6 0x19ac11c82350b5e))) (q (q (w 0x182401581f70cde 0x69c31986670b86 0x19bc04f8669062a 0x54404486650c3a) (w 0xf0c2208476813f 0x4c04383d50956 0x68410f821b02be 0x13bc35684e1099a)) (q (w 0x5560bd82630eca 0x10d41b384050fb9 0x24c419683db0e52 0x98c279874f0e3e) (w 0x240c3cf41598462 0x11f416641a78c12 0x16bc0d3821d088e 0x56433682550ea6)))) (q (q (q (w 0x98c27784e10dd2 0x6fc33286090462 0x187404f84370cd6 0x1ca20acc08902a2) (w 0x69e1f381bf0f9e 0x5e410c891d07fd 0x57c26b86e90342 0xec41eb85230a36)) (q (w 0x198c245832d053e 0x69c11a85af070e 0x126c1b382f707ce 0x199430481590826) (w 0x27c21b866b037e 0x5660a8861d0112 0xbc42d780cd0559 0x10d412a83f50812))) (q (q (w 0x55426183db088a 0x21c25480030a0a 0x68410f821b0026 0x13842ad84cd0e9e) (w 0x1d9427784f30d5a 0x170c319823104c6 0x6fc015847903ee 0x556304866902f6)) (q (w 0x13bc35684e11059 0x69e0bd81bf04c6 0xbec00184b700a9 0x86c009808705e2) (w 0x138426681a1043e 0x98c3b284ef0d5a 0x1b82001c17b037e 0xb6c0a282b110de))))) (q (q (q (q (w 0xbec286804b0ade 0xa7c20a834d0526 0x5b4243848b08c2 0x199431a83d507a6) (w 0x4e21b866b0056 0x18d400983e70d61 0x14ec0bb82648027 0x7ba025c6ad09de)) (q (w 0x101402581a102be 0x16bc15d83c30026 0x55400182350466 0x6fc0ac866902f6) (w 0x27c23c84370cd6 0x170c333863302a2 0x1874332802b0c12 0x18d406540038112))) (q (q (w 0x126c367850c8027 0x9542f086350816 0x1e44110404b8ca2 0x1340af810f018e) (w 0x1560bd86c10342 0x1b6c08b87eb0415 0x21e05781f711f6 0x15204fc5530d61)) (q (w 0x178202ac4d70966 0x14dc1f98405013e 0x3ec14940cb8c6a 0xf9406384170a1a) (w 0x96c335821f013e 0x12cc02a81b7037e 0x19a40bd82ab0196 0x2bc30486350096)))) (q (q (q (w 0x194400985d504aa 0x21c1d486630f46 0x4b42c7812f0ade 0xac08d81270b5e) (w 0xd2c24540138cca 0x4c001404b87ce 0x21a001c0890c3a 0x13c2c7856f028a)) (q (w 0x182413286c10426 0x108c26740138056 0x1c5c001c6650006 0x21e1d287d680ab) (w 0x24e440140cb8006 0x1ebc24d8461080a 0xcfc39c40fb86fe 0x1dca0a8c635082e))) (q (q (w 0x8e433441558556 0x18cc21784290baa 0xac0fb85c30cce 0x108c3358609046e) (w 0x566337861d00aa 0x13c08a81410add 0x21643b280c7009a 0x5643384177846e)) (q (w 0x5ec11d817682b3 0x10842ea86510cd2 0x6ee24f8427084a 0x19440bb817b0f35) (w 0x10bc2ea81bf085a 0x127c00181bb0cd6 0x1874304867100aa 0x5041d7415982b2))))))) (q (q (q (q (q (q (w 0x10bc2ea41778ade 0x135c00941bb837e 0x10140aa853709ee 0x8d42d783910936) (w 0x10b432882390462 0x10bc2ea84290cd2 0x18cc33784230cd6 0xac0fb85c30cce)) (q (w 0x15424f80030c3a 0x4e304866302b2 0x1342708749043d 0x584131876509de) (w 0x1754214866902f6 0x18743048013085e 0x4e02a849f0006 0xa6a0b0c42f00a9))) (q (q (w 0x584105c5d5037e 0x4e00980550c3a 0xfca105c42f0415 0x1ab42ad86c105be) (w 0x101423f826509de 0x8e411882330936 0x19a40bd842d0ca2 0x1754211866b0852)) (q (w 0x170c3338633085e 0x15401581f70c12 0x564001801306fe 0xee2108c61d0cde) (w 0x82c108414d829a 0x5da105c0550c3a 0x3ea0bbc635009e 0x134411880c90a62)))) (q (q (q (w 0x19440bb86c10eca 0x32c334817b085a 0x187430481610baa 0x56402a849f0006) (w 0xed2064c20b0026 0x54421f84950906 0x6ec33540cb893e 0x82c06481b70196)) (q (w 0xc30e801306fe 0x163a009c15900aa 0x16bc149811f0daa 0x3261c0837b06fa) (w 0x32e00187cd0025 0x32207dc77d0775 0xe9406540c98c6a 0xe9436a40cb8006))) (q (q (w 0x3a440280e682a3 0x2bc36d87ed01f6 0x32408d802b03ee 0xc0098055093e) (w 0xddc33440fb8c3a 0x175433581bf058e 0x11a41de842f0846 0x19bc109846b0cda)) (q (w 0xe2c33883090806 0x47c2d7839111f6 0x32c06480fb0b1e 0x18d42e186670c66) (w 0x46c001802b0c12 0x4c30e8055093e 0x11b4238869a8007 0x15610181e50027))))) (q (q (q (q (w 0x19e2064c1050d7a 0x13f2065c69f06d6 0x36449140fb88e2 0x566236862a81b3) (w 0x8b20b0c46d0af5 0x6ee0cc81778322 0x13f2105c885012d 0x1a52108c4710162)) (q (w 0x11c42fd421385e2 0x114c1d9421988ea 0xeac09c88508443 0x64c471423388ea) (w 0x11c42dc42398332 0x96e2d086948477 0x96a14dc2410475 0x46c238865d05e2))) (q (q (w 0x96c1bc823a84b7 0x40c2a283ab0536 0x1514238869c84b7 0x4c4119825b0206) (w 0xeac45d40c98192 0x32609c80c90ace 0x324119c4750be5 0xa6e0f2872e84b7)) (q (w 0x96c08185450e5d 0xf8c2fc40c98192 0xa7e238869484b7 0xab6413818b0f31) (w 0x158a064c13b0191 0xc7c23342bb88ea 0x117418e8488858f 0x3fc04780a503da)))) (q (q (q (w 0x1dba047c22d031e 0x92404741ed86d6 0xec2047c0c90206 0x1d5c38341ed83da) (w 0x25c0f6852309ee 0x7b417988e883db 0xa8c1a641ed8576 0xa8e24484870632)) (q (w 0x157215dc4751075 0xaec2b385630412 0x8b40be870f03da 0xeac08d808f01ea) (w 0x4cc06481030752 0x5f40e381b0811f 0x7b623a858281eb 0x25a047c08f0d79))) (q (q (w 0x16842fc81bf01ea 0x168c19982410e06 0x11d438385830bfe 0x19ec08381530236) (w 0x1af404780c90752 0x122c18d8466811f 0x1a54083c3e310e6 0xeac32e81e505e2)) (q (w 0x4c04781e508e2 0x14e2047c08f03ca 0x223446b42bb88b6 0x60411642cd8dba) (w 0xa4c20b849a85b7 0x12bc21a42df8a1a 0xbde063854685c7 0x233a0bbc24b02ed)))))) (q (q (q (q (q (w 0x92c116818b0876 0x1d92184c177093e 0xc2218ac1bd009e 0x4e408180c90756) (w 0x11840f043098466 0x92c11688230316 0xbc434b431b893e 0xa2418d88ce863f)) (q (w 0x1b2424d84610732 0x159a0bbc22d02ee 0x5da144c61b009e 0x4e4101829b0496) (w 0x4c41d48103020a 0x32618480c90756 0x324184810500a9 0x29e19180a680ab))) (q (q (w 0x3262db82410d31 0x1541d581390675 0x5de24f891080ab 0x1682184c4750bc9) (w 0x18542d2860f0482 0xc8e23a85a28637 0xc119847510a1 0xce609c80550756)) (q (w 0x1542b283ab1189 0x8fc0b882148677 0x13d41318265034a 0xbc418d417189aa) (w 0x8562d2861506f2 0x15e211fc1390675 0x14e218dc47104ba 0x116c111834304fe)))) (q (q (q (w 0x114c46142238e3e 0xcb427884890aa2 0x19ec3a1872904c6 0xcee1d4811b0262) (w 0x4c41d4867b103d 0xcec3bd81bd0afa 0xcee09c811b093e 0x23da1a6c255122d)) (q (w 0x3342d64375846a 0x3342b843778ca6 0x8741bb804f0abe 0x13bc35684e1034a) (w 0xc6a1bac37504c6 0x76c1ba877b037a 0x414102820302be 0xcec08d81310752))) (q (q (w 0xc19c823f0756 0x8fe09c8055012e 0x6dc0df87b70d01 0x694271821c8637) (w 0x76c0de804f0677 0x15cc11a80cd02be 0x16cc33982050406 0xea408281390caa)) (q (w 0x8fc30583ab0262 0x8fe19c8055012e 0x16ea19cc3310bc5 0x6f42f1437588da) (w 0x4e42d686530ada 0x181c19881310752 0x4e445843318cbe 0xce42b843838662))))) (q (q (q (q (w 0xea4179857b0abe 0xeac1c183310262 0x15404b8003047e 0x4e40b043318272) (w 0xc04b8331037a 0x8fc388823f00aa 0xeac09c88bc80ab 0xf1202ac0550c42)) (q (w 0x79400e854d0e4a 0x5860b0856e847f 0xcc613f827907a5 0x1ea19cc4a511ad) (w 0x6040c580110046 0x924024822d10da 0x1c7c1a182cc80f7 0xd2c2378830859b))) (q (q (w 0xf8c24f88730916 0xe0e1e2854c8697 0xb6a1c5c1e5003a 0x4c0fe42db8496) (w 0x7f602480fc8027 0x1c221bac3750b5d 0x24006800f08ea 0x7f612a81fc8013)) (q (w 0x1224230804b0525 0x1d9c34843999022 0xece0ea87b6875f 0x21821f2c4150f95) (w 0x35403d43e98752 0x1b5c131407b8c6a 0x1ec2d781270482 0xfae1b5866903ea)))) (q (q (q (w 0x20040ef80ad0dc1 0x8841ae43f181aa 0x98c0fa830d09e2 0xfc42d781270482) (w 0x1944027856f07d6 0x23541d5836b08ea 0x11d43384221809a 0x60426442218442)) (q (w 0xc3606a822d021e 0xc94131850f06a5 0x168c09387030482 0xeac2f682ab061a) (w 0x43a1aec5ff06d6 0xfae06a88010992 0x1c0c19687cb1095 0xd742fb83eb0b46))) (q (q (w 0x8842f785ed0bfe 0xa110c04d0756 0x25c11083098612 0x88635f83e900aa) (w 0xeac328807b11b5 0x49c120885e80f7 0x7d4328807b0b5e 0x1ee1d5836b08ea)) (q (w 0x15bc1eb82fb0e75 0x1b0c0ef80190036 0x11d40fa863510da 0x434115822d006a) (w 0x6e24f807b0216 0x1c0c0b883270a15 0x2e418685a3024e 0x17b42df85f508f2)))))))) (q (q (q (q (q (q (q (w 0x9043b2407b8756 0x214c2d18179024e 0xaa415585f707d6 0x17b424f821900f6) (w 0x213c384407b8756 0x8b401a821910da 0x17bc2f6807b0216 0x25c35f83ab0036)) (q (w 0x229c11083e900aa 0x127c168401b8612 0x2e61d485f080f7 0x436093812f0abd) (w 0x1544118339119d 0x6ea0b8c45b0756 0x42e46b81710216 0x84c32e417183ea))) (q (q (w 0x5c60b886be8377 0x5c42f7810b0431 0xbc4307410b8d7e 0x6c085830882e3) (w 0x2ac45a82108037 0x2c445a80108217 0xea411f810b0c6a 0x5b41e2410b8156)) (q (w 0x8ac39280db0a9a 0x77e1d481e5073a 0x8462d281270429 0xb54016856103b1) (w 0x43c3e080a3072e 0x11c06980f701fa 0x2bc1d485590dee 0x11c4308402d8162)))) (q (q (q (w 0xc02a8211005a 0x6c08583ab0c0e 0xb600d810b0e32 0x11c430882230599) (w 0xc01680a38e32 0x6e00d810b0752 0x17e4016c4750cd5 0x25c0db87b7037e)) (q (w 0xa7a108c6bf0036 0x6fc307866b03be 0x41c1014213815e 0x2bc0ef8013015e) (w 0x77c3db871883bf 0x6c1088213036e 0x28c001401b812e 0x84400d83a90216))) (q (q (w 0x28e23a88548037 0x8e435f410b9156 0x77e1d5801b0216 0x8463bd87c109fd) (w 0x842109c23b0b5d 0x84c0938701037e 0x13400c81070492 0x57c0f28225021e)) (q (w 0x8c405582050406 0x37c0084019815e 0xe742a3816d01b6 0x6400981e50516) (w 0x1541258097015e 0x1f0200cc1df0036 0x8e40b840ab81a6 0x641d587190c0e))))) (q (q (q (q (w 0x6341fe40198036 0x2194225401b893e 0x24c438f85591032 0x1a54083c0af08b6) (w 0x16ea0b8c3a90bf2 0x1e941e941df819a 0xf0c0b783e30f96 0x24820b7c3ab093e)) (q (w 0x2c4439848b0f4a 0x96c498421187c6 0x84e21984750432 0x84c404825d02dd) (w 0xeac23a88408427 0xeac178865c842b 0x21941e7844a8433 0x116c2ac89310e3e))) (q (q (w 0x2bc10282190752 0x11d41098171042a 0xecc2b1417188e2 0x11d424f881f025e) (w 0x2e42f6836b1096 0x5ba109c475114e 0x127c10883ab0696 0x5be05782030756)) (q (w 0x14e20ddc3ab0375 0x12242438343079e 0x29c05584de8423 0x120c06280c3004e) (w 0x1564108844907a6 0x12c05882970376 0x2bc102820302de 0x11c424f81710426)))) (q (q (q (w 0x202013c3a90756 0x234c02b804303aa 0x197c05885590a32 0x197c009831f0756) (w 0x9c35f846d0756 0x15400c82170006 0xf8c24f83e48033 0x17cc0838682804f)) (q (w 0xea4388847508e2 0x220a053c0190cca 0x9c33d86810156 0x114c224854f0922) (w 0x440af821105ce 0x1564058820503b6 0x1a0c057831b0406 0x1c4423a84710be6))) (q (q (w 0x1540538687046e 0x19541d486650c7a 0x15600c85d90756 0x10141148449092d) (w 0xf0c1fa83ef02f2 0x6445140a7877a 0x2bc14d82028157 0x15405586650c16)) (q (w 0x9c44f40198032 0x15600c8706804f 0x14c17682ef0601 0x2ae170835300a2) (w 0x159a058c52b113d 0x127c179843b03aa 0x9c31040c38832 0xf0c00c861b0c32)))))) (q (q (q (q (q (w 0x8442248026818b 0x18640578203040a 0x15406286210c36 0x2c2013c3a90032) (w 0x186c30c83990822 0x1541a5844c80ab 0xeac00c80270c42 0x18ac236861c804f)) (q (w 0x189a00cc019004e 0x10e2013c2f10186 0x21d433c40558332 0x184c348869f0b76) (w 0x74c47382668163 0x1a32062c49f0187 0x9a2083c60f02f6 0x4ec37d416f848a))) (q (q (w 0xbd42be40198032 0x6ee1e0801282e3 0x189a108c1d104d9 0x1672109c599025a) (w 0x1a5a10ac58f08da 0x744133421988da 0x5de0e981768443 0xbc42c6833d0cbd)) (q (w 0x11b432842238d52 0x5dc46742258cbe 0x127c178877882ef 0x9e013861a8453) (w 0x94411083ab02ed 0x4140db82d682ef 0x87211dc26904ce 0x77a11fc6090f3e)))) (q (q (q (w 0x148c259821d08da 0x9461d588ce83bf 0x96e2c7812b0add 0x24dc2bf812b0abd) (w 0x5dc1d5802684bb 0x167c1998670804f 0xa2e4a3867882ef 0xa5e47683330bc1)) (q (w 0x88e1d682230761 0x1c8a14dc1350885 0x13c2b842cd83ca 0xabc2da42d18ca6) (w 0xb5e459817b0d26 0x24b448383cf06c5 0x65c0d082d105ae 0x80c0af81a903b6))) (q (q (w 0x41409f81b7040a 0x127c13482670476 0x6920cbc3ab0752 0x19dc2b882d10382) (w 0x22cc16b821a8353 0x76c0d487350383 0x4fc102820302be 0x6640c6826d020a)) (q (w 0x8c41d583a90326 0x6a40ed81c085a3 0x6c082813f0406 0x6640af83cf04da) (w 0xb440f783630326 0x135c25981970462 0xa6c33d83b10a46 0xea41d580c5075a))))) (q (q (q (q (w 0x65c14b88e8832f 0x3141d6819f0032 0x40c15641978756 0x40e0cb824504d2) (w 0x80c2af81db055d 0x8ec082813f009e 0x77c11f419784d2 0x2c20d4c5230966)) (q (w 0xd541e0879f08da 0x8c40d481db0a9a 0x135c28e8559032e 0x1c1438c85230966) (w 0xea414583ab044a 0x19ec08182230026 0x3141d583a90536 0xb341d6819f0032))) (q (q (w 0x1bea058c1030026 0x4842d640c58236 0x31405841038b1a 0x65e10c866a8163) (w 0x18920d4c2451051 0x70615482ab0fa2 0x7041a983290155 0x1cb428d85070dd2)) (q (w 0xdac31185c10762 0x75404182288157 0x159c02482f10c4e 0x46c090812b0b4e) (w 0x22430d83330156 0x127c1d483ab0c3e 0x9c05885870c5a 0x20e1d6819f0032)))) (q (q (q (w 0x3dc07e83210149 0x63c0f1808f0113 0x354124822d0456 0x2aa047c49f075a) (w 0x187c1d5861b093e 0x161c199862d0752 0xeb40cf80190c3a 0x169c09080270162)) (q (w 0x161c041861d011e 0x67c00c80270162 0x52437d4027875a 0x96401387a88107) (w 0x9c3f788ce811f 0x19aa047c08f04b2 0x19a2055c5990666 0xccc30440b191d6))) (q (q (w 0x4fc10840f78b0a 0x222a047c08f0293 0x5b444c418f80ae 0x2d42eb41c18022) (w 0x3ee07d86e083bf 0x1560e9805504d5 0x1cf206ec0dd101d 0x67c2a141d3849e)) (q (w 0x8461d2852883df 0x115a10cc1311111 0xea40c742238266 0x8a6214846e831f) (w 0xc4a04ac0951225 0xe24353423b885e 0x5160a28556847f 0x112a053c3ed014d))))))) (q (q (q (q (q (q (w 0x50c3ca426b8782 0xa6e1d286c4852f 0x78211fc45f047d 0x108c40f41e183aa) (w 0xa7e14f866a859b 0x19aa110c2450441 0x1e3a168c56f0622 0x4fc3d486810fde)) (q (w 0xb1c1da413f811e 0xb9e13e844a85af 0x70209fc143027d 0x23c39842fb9202) (w 0x4fe09f86fa8603 0x892184c3e306c5 0x420b0c16105ea 0x1d2c11d430d83c6))) (q (q (w 0x25c188c169085e 0x5a421781ae8627 0xc6e2178096835f 0xec209fc13f0942) (w 0x93c386432186d6 0x196417a85748653 0xcf6238866a8673 0x14921a1c12b0acd)) (q (w 0x16121a5c8b9025e 0x203a1aec601025a 0x4e438e43898266 0xe6602f87bc8273) (w 0xece1b5852d08e5 0x8aa175c2eb0021 0x223c131422b861a 0xd0e1a18586861b)))) (q (q (q (w 0x2412183c1e7060d 0x20fc11543b58262 0xf3e04e87d28457 0xf4e04c809b08a1) (w 0xf5e097812d0ab9 0x4342d381250acd 0x139c2c0821c821b 0xec15e835e87cb)) (q (w 0xd7e091855c8077 0xfa608f81290abd 0x1daa1afc35f0afd 0x9043bf43eb815a) (w 0xfce1f1841487e3 0x19a433583f10ce1 0x4f41db43fd8b5e 0xa5c05b86cc876f))) (q (q (w 0x9f40078880816f 0x37c15c429784fe 0x10263a0809687ff 0x16921afc3e906bd) (w 0x17e21f4c585023e 0x17fc2fb85a309d2 0xafe16782be881b 0x186c31684070fed)) (q (w 0x189c2d3861f0c4a 0x1056153807c8823 0x1a6220bc12f0ae9 0x47c2d8441985e2) (w 0x8f4415441b8b22 0x187a11ec2ab019a 0x4b42cb4421910e 0xbc410944258c4a))))) (q (q (q (q (w 0xa3414783968427 0xe5e20b867e851b 0xf5c2c981290ae5 0x1dfc37788e487af) (w 0x12141e6844a882f 0x109e2038154879b 0xc52215c2ab0969 0x109433f4433846a)) (q (w 0x33411a882a884b 0x97e0df825e886b 0xd0e1eb83430c41 0x189a21bc17b0a65) (w 0x8ec04b44398d72 0x10f637389408477 0x1e4a02ec16b00b9 0x10f43bf443f8446))) (q (q (w 0x11160a083ba887b 0x29e28d855b014d 0x20aa173c27f05cd 0x12c441c4447819a) (w 0x25040db823a8893 0x158448c423b84c6 0x11561d28444889f 0xcc17d4457889e)) (q (w 0xe940a187770d9a 0x1dd40af870088bf 0x1a7408f84fd0482 0x16e40268057037e) (w 0x155408b85df105e 0x113c0a0829b03be 0xcfc2cd845f0c52 0x17ec32384570692)))) (q (q (q (w 0xe942b0869503ea 0x5ec3eb868e8537 0x250427784e1043e 0x18443a287410bbe) (w 0x31c06f8039023e 0x88c15c80570b72 0x13f41d285610d2a 0x2bc2cd80b50166)) (q (w 0xa6c22781f50bf6 0xd260a186fa8537 0x4c39b829b0c52 0x113e21187b48537) (w 0x44a22bc5610025 0x1fba22fc0d50266 0x152418644618756 0xbc4230865c88c7))) (q (q (w 0x115c34a829b0d06 0x3ce079807c8537 0x3e21e3c3c70771 0x44a07cc04101a6) (w 0x24c117413b8276 0x5a41ec446583c6 0x9e013862087b3 0x119e24f816d0fa9)) (q (w 0xcc2167c2cf0581 0xb6a198c3e30846 0x24a41c542db81be 0x5a404b438b83ca) (w 0x115e22b866a88d3 0x1b820a2c3a50289 0x643f582230272 0x1b8209cc635028a)))))) (q (q (q (q (q (w 0xe943d687eb07fe 0x47c093858f0cca 0x516062861d0006 0x1114449833f0d7d) (w 0xe9415c845f0aaa 0x16bc06280030c6a 0x31400180d5028a 0x231a1ffc1450b5e)) (q (w 0x354280805f093e 0x1994096858f0272 0x18740a285af07fe 0x2532062c0c50006) (w 0x51c00c811b0432 0x4bc30e81250b5e 0x314332825b0ade 0xac123822c8273))) (q (q (w 0x1b840198035076a 0x51c00c82f90272 0x4bc30e81250b5e 0x314332825b0ade) (w 0x3c43dc40358236 0x35400a802b0e16 0xd4056813b022e 0x18742d781470032)) (q (w 0x1994097812504b6 0x56062856f0236 0xe9409f81a90055 0xe941e34035802a) (w 0x4a4091858f0b5e 0x15bc00a80350c3a 0x5631a811b018a 0xd602c88330dc1)))) (q (q (q (w 0x31633484750bed 0x135c13281fb0341 0x137423940f189ee 0x8c412688a70642) (w 0x4e635f80150056 0x233a0a2c1670cc9 0x253c2508133085a 0xac31a866b028a)) (q (w 0x12404441478cca 0x68c027856f0266 0x82413284ef0d5a 0x641d5858f0ca2) (w 0x21b40cf81470f52 0xac0fa822d02f2 0xada044c0150bde 0xac31a8089074a))) (q (q (w 0x1ea40a0891e8113 0x1cdc1d2865110f6 0x23ca0a3c02b0c6a 0x5140d4c3b10e76) (w 0x641d4886106da 0x16bc0a3866503f2 0x5e407885230112 0x17bc35f8015045a)) (q (w 0x6a2044c19f0056 0x4e42d7836d05e2 0xea41d588610ca2 0x1afc33281f90032) (w 0x147c2788551033e 0x54118826309ea 0x20bc1b383fc81e3 0x15bc0a084030772))))) (q (q (w 0x19ac1d2863505ea 0xe9432887a90fae 0x13c42a880f10e6e 0x1afc00a823104c6) (w 0x116c1c688dc81e3 0x10f209cc6350dba 0x229c0a2c24106e6 0x1f5c33580c50272)) (w 0x1afc00a83a50f52 0x3542d785ef03ea 0x3c404480e310c2 0x1398056)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,12886425686),(3,981886983818403975),(4,13087719511),(9,2031858),(10,704545),(11,999887088542408839),(12,123160269013145),(13,1062978719844131005),(14,133603213631623),(15,1071980967269425287),(16,1071984269831094446),(19,8265145753304180457519),(21,12483739734),(22,16107044919),(26,56826413392380797564010582),(27,1071985919098216587),(29,67103500542408132340056203),(30,71939794188743398680805580),(37,16711753881),(42,1085498367650832544),(46,1071953480082661511),(59,76473745582605977626615953),(60,53500871165184144330334351),(61,71032730835103358228185226),(65,12953297041),(67,1925345),(68,56826228830332027465498671),(69,36272091640008665855344691),(71,106115153797167),(74,103366643605651),(75,1425454),(79,9335137998562622144669),(81,1080977172481187927),(83,106697038655912803757285450),(85,1080947480969617497),(88,1053965468308422745),(91,8301904127963140571270),(92,122607761047606),(97,16175186113),(98,15704965226),(100,9298239962829606625341),(101,9298276025712023183453),(108,102815746990219),(110,999919526081724563),(120,6973688962277754404911),(121,66799055198962212339302536),(122,1071959527396614286),(123,837753100084912186),(124,8117288054694178070667),(125,133050705985670),(128,66498926925102680015872140),(129,7600761203479598972961),(131,8855491099955487432747),(133,131955221250145),(134,864776900026572833),(156,8301854535584842121263),(157,999905230484349078),(159,14899749047),(162,309519165923762277076183547933),(164,1581201),(166,1013431976714248337),(168,15101141145),(170,109411771653779054783848495),(171,6368958896100940945220406138454056),(172,136352327458880),(173,155186539079191546771280519075977541050402),(174,1819509228529057826),(176,136353267449969),(177,12282355865),(178,990912328639307915),(179,122603130593366),(183,12953542816),(184,1134986279256989775),(185,106115422748829),(187,1134990677303369817),(193,1094503914685292727),(199,120407261847691),(203,16644964464),(205,264946977058585754074440089626),(211,453120210480749292626196684832),(215,100617126535338),(218,130853629116558),(220,122105197422654854925770786),(221,16644923619),(224,106664910012554),(233,132504104468637),(238,9187491980682997547168),(239,999899733328797831),(240,9187564047073665368209),(246,100065759387672),(247,1080969473349263407),(248,8966189605740598313094),(250,1982519),(252,14898962518),(254,9335043381186522202257),(259,133602945056915),(261,12282150958),(264,15101296785),(265,8855301930078433828897),(266,16644243480),(268,86321931640974),(272,12953542801),(273,122056327962763),(274,16644685902),(276,1094503917638238408),(277,58639839069354977142194310),(281,123157516910679),(284,16712081597),(285,96721223730091791860858912),(286,309517351981630540618521722909),(287,139104530211029),(289,20771479611373918284407259527203119136),(296,131956361789537),(302,702645114417979425),(303,11806425149670160793647),(309,134156727967954),(323,123709756276893),(324,7600923328665922953231),(325,16644784218),(326,1135030266232520905),(331,133603750527158),(333,1982578),(335,16242311280),(336,130857051955366),(337,1121530462668038296),(339,128103306305670),(342,12953542810),(343,11585118278274758623261),(348,123705394077835),(349,9335174031210079535316),(351,1053963823470985419),(352,981897982156300426),(353,282280554205729115779860144146),(355,9298262516566905512115),(357,12953444512),(358,75264524164654729448087584),(359,995415378242396298),(360,131955220938838),(363,623995834808317805632490496179),(365,16980074635),(367,76473450376141908490027165),(369,1445717610041507888),(370,9335151509361906958493),(371,16376553667),(372,130855776862350),(373,932341339932147846),(379,12550815771),(380,999887088743817363),(381,999905782186377354),(384,1089994268079480879),(385,123159127662678),(387,1094498968963309715),(388,138555177189617),(389,133055135768722),(390,19647258394225192691089440),(392,12282364079),(393,12282363950),(394,23878683284360327426474001),(395,138554908754131),(397,1957934),(399,1117024657037074511),(400,12987070831177367224352),(401,100066027823132),(404,106114617442461),(408,16712081603),(411,136354475475033),(412,1053955572166959210),(413,148570638214975554762364370958),(414,16107069552),(415,1121520016837673154),(416,1013429226861772953),(417,1008911879848984609),(420,1843393),(421,7084337934513203847201),(422,139104395952285),(426,1032515441575152628765896966170),(430,7084387477404552478753),(431,702645114417717281),(433,138555177189608),(434,1013430877135913114),(442,16644276252),(443,8043708243427744768027),(449,8966099502407942750342),(450,3481963),(452,8191178613780848468113),(453,8966099507358228242570),(458,1139544311153205436),(459,8634085111984552419361),(460,999895334812565649),(461,1135030266232520860),(462,1094477526070509718),(463,76170628670473784838586524),(465,11806208973589243494429),(471,9150639005139001606187),(473,37783211944481459865616416),(474,999899733127544985),(475,1013431976714764441),(479,123709555335328),(481,16242262243),(482,124804368777350),(486,9187577560621595115719),(487,14161469587),(489,133605830647955),(491,1008889889078911009),(492,1071980969417171119),(494,999895335282360465),(495,16241770542),(496,1013397886820507784),(498,15791237168294584082458),(500,6862891440529069260833),(501,113810192146567),(504,114852565058373786924490781),(505,75264524673635164821766338),(507,15052993570294320398402),(512,927843787484307514),(513,9187491980682326179997),(516,100616723611694),(518,41875550224940676663520618621694238746),(519,693638465322098830),(520,5111761502069282085085689812615227),(522,70425832635282603967086726),(523,309519165923766794971609792538),(524,1135039055814991951),(525,8043483061248158343201),(528,8043645190835213647905),(530,8634085138375918829601),(531,896306371543924372040243961903),(533,109412398870107956041179215),(537,195614173428586314130256011281),(538,27808651491859996669722653),(539,264948790484262719457119920175),(540,8855301932278463569979),(542,309519165923766780676683456544),(543,67101175950878481436426264),(545,12953321629),(547,27808651491857247890653213),(548,11621863147636018077725),(550,1080977173152276544),(551,16712081584),(554,15101264017),(555,16241262678),(556,136904298463385),(560,207),(561,453131391495031701158448414752),(562,842273747041968275),(563,1017936123614609543),(564,12282290222),(585,139104933011676),(590,15101264032),(593,14351864145614343323654),(594,130302866497678),(595,6936696433977169379421),(598,1842027226665910306),(601,3547451),(602,13356005721448725102666),(605,3514653),(606,3547421),(610,123708011397262),(611,999887088542490771),(612,84122774093878),(619,3547439),(620,15101296800),(621,13355929156955920621615),(624,3383611),(630,80273610948675),(635,3547457),(636,14942313105852063088706),(637,1974473),(639,1080944184179867760),(643,3383631),(646,1139532215182966941),(647,2842945),(648,3416411),(650,3514715),(652,1116972981198831736),(655,3514721),(656,1053922586415644778),(658,96217066496016),(668,1099011914909565140),(671,873794546454290578),(672,8302034751597210828960),(675,12550815898),(677,133605831188693),(678,1094498968896159890),(680,3416445),(684,16308953235),(685,3383659),(688,2040049),(741,12282151047),(744,71938244450550581296488618),(749,16980541660),(750,113809990828177),(752,131947905597519),(829,1135030266030686301),(848,8264925050529462878257),(849,864786795631353905),(850,1117024664017289336),(854,3383599),(855,2892091),(857,34156139382775536758947882),(861,1794255),(862,16644489303),(863,2031798),(864,11142315338119512449038),(865,8965991420966902775942),(868,16980541611),(869,19647258443765338347929626),(873,1139547611231568050),(876,1121520017172856985),(878,1139547611231649980),(879,999912928475087002),(880,80273610948694),(881,14965981262),(882,2892097),(884,3383643),(885,29319845736440270149992480),(886,3416379),(888,1134987379708313724),(889,864771402066083904),(890,1008886590141939808),(892,837755852756664378),(893,1581216),(894,1139534415615557826),(895,1071957328440713386),(898,16913465468),(899,12886392896),(900,819735405792378934),(904,16644833376),(905,999912927468404875),(906,14315123807345938333762),(907,1949921),(908,16644522042),(909,123709622239385),(911,139104933011672),(913,12953542834),(915,999901933560135819),(916,29319845722916825407553568),(918,16241918016),(921,1139547611231699122),(922,133606502391978),(923,1843407),(925,136904834941014),(927,995412079506161858),(928,100617059385486),(929,1134992872366907451),(931,8781492448434473517195),(935,3481969),(940,2974017),(941,136901009735766),(942,3121515),(943,999887088542425227),(944,9335137998014409965762),(945,11142315338119445266446),(948,999920078253867195),(950,1071985919098314891),(952,130854568714382),(954,999899733731573907),(959,14020088508102268911676),(960,1080969468987310097),(962,1013431426891710658),(963,7084252354570109820987),(965,864770300876283968),(966,123709958095005),(967,1008919575893254240),(969,684627416971264024),(971,1094477526070542490),(976,1085473625686147217),(979,133603213631638),(980,1974494),(981,8966135555399117086874),(984,1094498968359362743),(985,1013431976714576017),(987,136905372721328),(991,120407261945998),(993,16980123805),(994,1013431976445812881),(995,1094478076094898330),(996,130857656139978),(997,16712081624),(1003,1925342),(1004,136905573966035),(1006,1139547611231781084),(1008,1058469622188753101),(1009,16309379274),(1010,1080987069697081390),(1012,106115422896285),(1013,122056059527303),(1016,5050909318778234461660267284643979),(1017,14056981996249688064074),(1018,103366643826845),(1019,37782916841612276182507549),(1020,1121529914053034197),(1021,124806851911818),(1027,133603213631654),(1029,1974491),(1030,16712106073),(1031,999899733328871571),(1032,1121515617918664857),(1033,11806479192865622130720),(1034,11806479192865622065184),(1038,133606435135689),(1040,6493974576207536177288),(1043,12953542832),(1047,9335174021314206253216),(1050,999899733328863374),(1052,12765561280206010277917),(1053,927841585306451985),(1054,1080963975791517750),(1057,819741454247182390),(1058,819734304602578998),(1059,927841588461051958),(1060,1080987069697146934),(1061,1080963972637253686),(1062,4464548965583463874585),(1066,1080977172481187894),(1067,999890937235751047),(1069,1013431425616593053),(1070,11806208973589042167833),(1072,14631223386),(1073,133606435135701),(1074,119861331779730),(1075,8191345260711358758966),(1080,12953452689),(1081,16712106225),(1083,1080963975791370294),(1088,8966135548799832473746),(1096,130857051480199),(1098,122059683872910),(1099,130872971751863002314694698),(1100,106664910176394),(1101,1121528814340161702),(1102,999887088743727243),(1104,123152886317135),(1106,12987070831177165439005),(1107,16912924796),(1111,120407261913235),(1115,927847086019190848),(1119,1071980969953902726),(1120,1094505567106941094),(1123,1071959527396688014),(1124,1008891537675518010),(1125,1080983771161567322),(1128,927825093706129432),(1131,1139547611231781052),(1132,131956429406352),(1135,130307094601894),(1136,1013431976446140561),(1140,927825092632322126),(1141,8634085116382599127127),(1144,8302034744449780940953),(1145,127558382452825),(1146,1818799),(1148,79172421206095),(1149,999899733328896147),(1150,7084252339176946802713),(1151,8781442908838169813134),(1152,122058072916115),(1153,1949915),(1154,999899733328871577),(1156,106664910053514),(1157,12282380463),(1158,15033327712),(1159,13355924648408021327914),(1165,9150566931049000927325),(1170,129758144315562),(1171,1094478076094898346),(1173,1657454962584387632),(1177,8265123242997524987979),(1178,8633913996085943459883),(1181,13825368142),(1183,106115489988753),(1184,11806425149670160719904),(1186,1094478076094898315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d428f88f30761 0x82417882650e76 0x641d5858f0ca2 0x4e4332836d03f2) (w 0x35407185af10c2 0xac0cf80f10112 0x2262f786bf002a 0x19442f081c90f6d)) (q (w 0x25c47a86bf0756 0x23d41d286650112 0x1742044c089012e 0x10bc0be8245038a) (w 0x8842b740f18c6a 0xeac332865105e6 0x23e209cc02b074a 0x19ac21686510442))) (q (q (w 0xac09c87a90942 0x1942044c0890c3a 0x21840318373082e 0x229c06380e5018a) (w 0x1b0c2d785470e6a 0x9240cc824b0dc2 0x3d401a80590462 0x70c2b7805d02fa)) (q (w 0x10bc04481b70c6a 0x17bc0fa80f10c3a 0x23d43db866b0056 0xd604481b70d7e) (w 0x6fc30e81b7104d 0xac01a80970112 0x2240db86bf0eb6 0xeac1d283028057)))) (q (q (q (w 0x166408871e806b 0x1f1202ec3a50031 0x18e0a686fd068e 0xba2044c36d06ad) (w 0x33404440e580c2 0x3c642181128113 0x160a09cc4c90225 0x201a0a3c5a30242)) (q (w 0xdcc2da417d82d2 0x6fc0d041a98d26 0x9dc1f7863e8343 0x9343fa41c384e6) (w 0x3b607680f283eb 0x1b82079c2d70911 0x79407d41f988e2 0xb1c15140fb83c6))) (q (q (w 0x826238829a83f7 0xc2a07dc0b501f5 0x25a116c3170fb2 0x108c44d42478602) (w 0x92e0ff81e50786 0x249415a87610f95 0x3412581890816 0x6260f2830901f6)) (q (w 0x1d1a125c3a90ed1 0x1a02126c0670862 0x1fc407940ab8156 0xb6c03383ab001a) (w 0x10f2079c0fb085a 0x187433885af0482 0x82412dc73b0cd2 0x764111867b07be))))) (q (q (q (q (w 0x107c0ce824703b3 0x45408d80310562 0x60406f80670756 0x10c41381528063) (w 0x1fa0cac195008e 0x45408d815303b2 0x1fe06f8005054e 0xfc16d82490061)) (q (w 0x37c1d58115032a 0xc20a9c18100ce 0xfc0a9807f048a 0xb6c0c080f3032a) (w 0x454126842d07aa 0x6240ff83ab00ce 0xf0c07d80df015e 0x37c156403183ca))) (q (q (w 0x5412d406781f6 0x3643f2867b0412 0x19c16d83630302 0x79407d81890062) (w 0x6b40c9822a80cf 0x7fc033818700ca 0x3ec06f800d000a 0xb440f2820880cf)) (q (w 0x62401880670572 0x1992018c0fb01be 0x10a438b84a104a2 0x59c3eb40678412) (w 0x4b4468407f8cca 0xae4104807e81b3 0xc414f80df00ce 0xc607d818903ca)))) (q (q (q (w 0xf9c125878503f5 0x78c16d8363045a 0xc40f280af001a 0x6fc316403181f6) (w 0xc410240678d32 0x82401a84568063 0x14e201ac72303ca 0x1fe2a5844b06b6)) (q (w 0x23a2079c18d0dfd 0x99a07dc0ab05e2 0x3ce0e2849f01e6 0x814066815f0675) (w 0x4d4082804f0b66 0x52437d85730d42 0xea433983ab0caa 0x3cc04b86810c16))) (q (q (w 0xeac3c74035806a 0x8c4133868103a2 0x80c08286fa826b 0x30c09a803503b6) (w 0x3cc04b808f093e 0x1ec41e7854c806b 0x1584307408f83ca 0x22fc44881b48187)) (q (w 0x9b2079c169085e 0x24c08b41058396 0x24e03883ab0dbe 0xd609f83a50069) (w 0x252018c0310401 0x1ec209ac465031a 0x25400883c504fa 0x4d609a87a6812b)))))) (q (q (q (q (q (w 0x37c07180b50705 0x1e9c09a81e50a8e 0x1b60368118826b 0x148209fc4db0d19) (w 0xea406e4153831e 0x59e22d844a81bb 0x3e20c0c0d10711 0x4c417c40f98266)) (q (w 0x2564a280948313 0xea036c3ab00d9 0xdcc11e403b82ca 0x65606f88c682cb) (w 0x18603083ab1129 0x6520d6c33107e5 0x71c47f419580ca 0x76606685b2838b))) (q (q (w 0x129a00fc01f0409 0x78e1ac8353018e 0xf320fdc35d0c15 0xb4c1fd420188ba) (w 0x1982104c49f05b2 0x90430a422b86d6 0x6d2116c7430b4a 0x8ac329416b82d6)) (q (w 0x8f609981de8457 0xe7c0308541077d 0xd401540618756 0x84c1d840038006) (w 0x188409185728427 0x1b4a086c10d0b66 0xeda04cc09b0132 0x235c0ac409b874a)))) (q (q (q (w 0xd435f41598c52 0x91e23880028483 0x9262d682350c35 0x192a125c17b0cb1) (w 0x7442b1424d88da 0x96e126863484a3 0x16742bd80630d09 0x192c08f8123024e)) (q (w 0x2140f982c284cf 0x13dc075826104c6 0x4cc2bd4085897a 0xf4a14fc5bb03e7) (w 0x5b400f42a78782 0x10a43b685190d7e 0x7e00982a70782 0x161a156c3930729))) (q (q (w 0xac62bf8593024e 0x1e3215ac11f0b65 0x11ac31542b790b6 0xb1e21488c08587) (w 0x16438f833f0545 0x207414942d388b6 0x2b408842d790c6 0x2c05242d980b6)) (q (w 0xea400b87be814b 0x6d404b401781ae 0x18e1d2806285b7 0x184c34883af0335) (w 0xba623a802a8337 0x34428c42f983ee 0x1b94409430181a6 0x4fe2ad813e8607))))) (q (q (q (q (w 0x6d2184c42f07b1 0x452035c3c500d6 0x1baa185c137074a 0x4f448243178666) (w 0xa9c3b680e68663 0x19444c40e78782 0xbe42fe87410356 0x6bc2fe41ab8c96)) (q (w 0xebc0bc81ab05f2 0x6be1c884d88357 0x23c219dc7850771 0xd4396433f829e) (w 0x1bcc0f3890a868f 0xd42e6806f00d2 0x7241884069868e 0x1e0401a85cd00df))) (q (q (w 0xd42b380690c36 0x6cc0c5874080d3 0x1734217816900d2 0x71c2e64069806a) (w 0x17341888069006a 0x10a40f84069806a 0x72606685a68317 0x7c614481ef0d81)) (q (w 0xa6a018c1690061 0x3440084289858e 0x11d42c742c781a6 0x11b42b0859c868f) (w 0xeac2c780d90b32 0x29407c40d98b26 0x3e418e80a486b7 0x77c47d843e814b)))) (q (q (q (w 0x3e41a3858281f3 0x96415880d90236 0x11d449a40d987ae 0x114414d40f98056) (w 0x1de1d280768563 0x94218ec6d30535 0x11d42fc85ed05ea 0x94601a802b006a)) (q (w 0x1c1c013c02700d1 0x7940f6801480d3 0x521a3c3ad0032 0x46c0b981e50646) (w 0x161a0b9c3470242 0x4b4034432381b2 0x640b983478646 0x3d42b34173875a))) (q (q (w 0xc8c1a5812d0256 0x46c16583ad093e 0x6c40e3810c81eb 0x2b4087822701aa) (w 0x1b0a056c11b075a 0x127c0f28009032a 0x5424f834b015a 0x5cc0f480f50596)) (q (w 0x36c2a340098236 0xd2c0b583c4815b 0x240c0ca80ad0a9a 0x46c0b78009093e) (w 0xeb400c8346815b 0x1fa4110825c81eb 0x2b407a83ad0032 0x74c46c40098012))))))) (q (q (q (q (q (q (w 0xeb41d5811b0106 0x168c0b285e48107 0x31443088a701f2 0x240c041810308ea) (w 0x5424f80350756 0xeb400c8009012e 0x261d68019068e 0xca2041c3ad068d)) (q (w 0x11d40a340ad8236 0x540418035015a 0x72c41e40838012 0x46c01a826d039a) (w 0x113a07ac01508ea 0x17b417885f9039e 0x5423a85630756 0x2407a8069025e))) (q (q (w 0x20c0048163075a 0x20e20886008013 0xaa07ac49f0dfd 0xa6a07cc003011e) (w 0x112c14d41038e6a 0x5be1e0829a828f 0xa6a0b9c4410785 0xc1414d419588b6)) (q (w 0x73e0f2829a839b 0xa6a0e9c45d0535 0x1ec414d41e583ce 0x7a63d5829a83cf) (w 0xa6a110c7dd0535 0x8fc14d4227873a 0x9763fc829a847f 0xa6a165c5590535)))) (q (q (q (w 0x14e414d43058a96 0xd1e3f1829a8653 0xa6a1a5c7330535 0x7414d42298452) (w 0xd76493829a803b 0xa6a1b1c8070535 0x220414d438391ae 0x60e0c1829a8713)) (q (w 0xa6a1c9c6dd0535 0x153414d43958e3e 0xd561aa829a873b 0xa6a009c4410025) (w 0xc1c14d426b84d6 0xede1e9829a860f 0xa6a1dcc9450535 0x1e5c14d4297852e))) (q (q (w 0xaee15d829a8783 0xa6a0b3c1670535 0x16414d42e785ce 0xe2e1c5829a80b3) (w 0xa6a0bec17d0535 0x4d414d43c38f8e 0x1fe03f829a826b 0xa6a1e2c7a70535)) (q (w 0x80414d4095812a 0xf1e249829a8403 0xa6a04cc0990535 0xb4c14d42ad855a) (w 0xa9e153829a85a7 0xa6a16bc2d70535 0x23c14d40e781ce 0x81e103829a811f))))) (q (q (q (q (w 0xa6a0c5c18b0535 0x3e414d40098012 0xa6e21c860e81f3 0xf360b4890d040d) (w 0x169a1e7c449055d 0x596312861b02ca 0x362172c41d05c9 0x132407840d9825a)) (q (w 0x22bc0c7870881e3 0x160c2b187eb07a7 0x18c2b140b98172 0xf5e238802a87ab) (w 0x24fa143c137050d 0x93e09685e7049e 0x1bf42d181210be5 0x3921ecc5eb0a1a))) (q (q (w 0xbc42f68295085a 0x168c12987a10bf2 0x4ac09085e70ac6 0x3961ec811b025a) (w 0x179c2b180770d7d 0xe442d1811f023a 0x17ac2c180e50be6 0xe941c6833e80ef)) (q (w 0x5242b181250be6 0x17ca072c0770bd6 0x17ac093812307aa 0x48c07285e68247) (w 0x1f0c2f340e580ee 0x168c1c885f3025e 0x16c076425381ca 0x104264429585b2)))) (q (q (q (w 0x446088807d05b3 0x210c08880570271 0x17ac2868025052a 0x1f416c810e8273) (w 0x4e400c805f01da 0x17ac28680250722 0x3942d182530ac6 0x302012c11b00ee)) (q (w 0x10407780778992 0x3c2060c07d0222 0x306060805700b6 0x396011884303f9) (w 0x6402f81c71041 0x9408d80e50182 0x179a031c5eb00c6 0x18c2d181230292))) (q (q (w 0x30626c85f280c7 0x9408d85a30242 0x17ca072c0630b06 0x179c09680ed8422) (w 0x18c2c180250f86 0x4bc060406381ca 0x9408d87c30bce 0x302072c0630ac6)) (q (w 0x158c07285a3024a 0x9608d802500c6 0x62031c11b09b1 0x1e443840c1820a) (w 0x1c2409d8117011a 0x46c06087eb0992 0x4942b181210b06 0x20203cc5a30be6)))))) (q (q (q (q (q (w 0x1e402b804503a2 0x18c2f981250ac6 0x1032022c11b0b46 0x9142f280cd0fae) (w 0x75c0e585c904d2 0xf4c2f885a3004a 0xde4438811b0fd6 0x942ff814d0be6)) (q (w 0xe9406040638b46 0x3b2031c11b00c6 0x168c03185830242 0x17cc1a0809a80c7) (w 0x158c08e81250b06 0x1142d185eb00c6 0x4941a880b8808b 0x46c2f9839b0242))) (q (q (w 0x18e2d18045004a 0xdf403081d704a1 0x18c08d8025008a 0x1afa012c11b04da) (w 0x46c2f5802503ba 0xeea012c063074a 0x1162c183a50e36 0x18c0128563023a)) (q (w 0x112012c11b0b46 0x49c2f9811b023e 0x962d180250bce 0x442022c11b00ed) (w 0x1f4020804501de 0x1c22020c0250236 0x112030c05700b6 0x182022c04100ae)))) (q (q (q (w 0x9402080450142 0x18442184c68083 0x10401180250236 0x46c4218114808b) (w 0x1140208023004a 0x9408d84428047 0x179c09788668083 0x8c2b1811b0082)) (q (w 0x17cc0a8885a808b 0x942f585e7025e 0x18602280230ac6 0x1c22031c38f067d) (w 0x46c1f588430e26 0x17cc41d80250312 0x94022806100c6 0x8e01185630bd6))) (q (q (w 0x6c2022c0ad0049 0x17ac0e381b30a7e 0x158c02f8219093e 0x1142f385f3025e) (w 0xe9401280230032 0xe9415b40238046 0x216c1a286be808b 0x18601285eb0422)) (q (w 0x158c09480410bcd 0x106011858300c2 0x106020811b0939 0x4ac2b181d1049d) (w 0x1042f9812d0bce 0x8e01280230b06 0x1afa012c2fd028d 0x17ac1d281370806))))) (q (q (q (q (w 0x18ac13385ba8083 0x1694093860a80c3 0x47c2c540638c02 0x187a03bc6190b56) (w 0x76433940798392 0x16ec06686788103 0x26e2388014811b 0x1882050c12d0569)) (q (w 0x28619180a111fa 0x6fc35187eb0de5 0x24415840ad833e 0x25040df82e28123) (w 0x30621181ac8173 0x163a072c03507ad 0x17c20740ed88e2 0xcb43e580fa81df))) (q (q (w 0x19442b085e081e3 0xeac1d280130cca 0xbd42b540fb88e2 0x8b43c3862c820b) (w 0x45e0ff839c8223 0x446088822d0c01 0x16242ca82430b0d 0xccc05880f702ee)) (q (w 0x18f416941218156 0x48e1c9838305aa 0x18ea092c4750c65 0xc2c2d4412985e2) (w 0x1922095c0c7019a 0xa8414981d308da 0x1f8401d84ed02da 0x18cc1d0826f04d6)))) (q (q (q (w 0x17a40b783070852 0xacc3e4403b824a 0x13b40b682a10526 0x5bc183842904de) (w 0xd92097c1250bd2 0x73409782bd0eda 0xee0b784290076 0xdec09782bd0f91)) (q (w 0xee214816f0076 0x16a432187f307e1 0xdfc1c0864d09f6 0x9bc13983670f0a) (w 0x17a401a861704ee 0x17a2097c63f024a 0x193209ac125026a 0x1acc20284070442))) (q (q (w 0x14dc26b81a10002 0x4d4301817b07ea 0xa0c13b8273037e 0xd430b82850502) (w 0x18fc2e781250bd2 0x158432141398c92 0x4bc23686490272 0xe8447a86330076)) (q (w 0x4be35d862e8077 0x190c097803b0251 0x11b4319403b9016 0x190a097c5610c92) (w 0x18ba09cc12f0252 0xe0c326413b88c2 0x18fc0e184b5080a 0x4bc321827704e6)))))))) (q (q (q (q (q (q (q (w 0x190c094813a8293 0x4ac31b4129825e 0x4a409a86030076 0x100c12b81488257) (w 0x15a40a087d7105e 0xe1423682f50c92 0x18cc09583590a26 0x9bc1398129074a)) (q (w 0x4942f4803504ea 0x4ec01d8637026a 0x15a2094c12f0c86 0x2d427682b905ea) (w 0xe9409b811311f6 0xd6406685a9018e 0xb84284851104ea 0x190c09d8129009a))) (q (q (w 0x18dc1398271025e 0x17a409a86030076 0xee09d8139024a 0xee01d84710c65) (w 0x7941db809101fd 0xfe400882090036 0x1ec13d82c1059e 0x88c379407b8f92)) (q (w 0xa048c181047a 0x85c110862b08da 0xfb40bd81650c5a 0x8c40ac40ff85ba) (w 0x3fc1b384470c3a 0x59431685a70556 0x3fe16e83ed02f6 0xe9410887a903e1)))) (q (q (q (w 0x2241ab862106ce 0x14dc29a84d70a2a 0xaac07f840502aa 0xb741a880790b4e) (w 0x3ac05d83b080f3 0x8d41f284bb0a3e 0x16ec01a862b011a 0x10841d286728177)) (q (w 0x3fe23a802281d7 0x128a08fc11f0745 0x14601d805300a2 0xef40b7813f0a35) (w 0xd9c20282bb0426 0x65c1c98383055a 0x8dc21c869908e2 0x8c41a882590cd6))) (q (q (w 0xe0c06a80c880a7 0x17e41e1835d0322 0x19ac2388475032e 0x2ac029860f0462) (w 0x2152029c3ad0d02 0xac23a80c98ac2 0xe9411986bf0756 0xb1414941258056)) (q (w 0xfc15f80fc8253 0x19409880d30ee2 0x640bf8047093e 0x55c3578320807f) (w 0x250408381210d12 0x6dc0ba8311012e 0xd40fb8813102a 0x11e11b8217075a))))) (q (q (q (q (w 0xec407ec3ab01e1 0xb3402384f50a3e 0xeb4034800906d6 0x3c41d84009806a) (w 0x6ac0ab4047875a 0x12cc0fb848d0012 0x12441e4800308da 0xdac28e855102ea)) (q (w 0x148c27b826104c6 0xeb401a802701b2 0x1c64439860e8013 0x114c173823b0012) (w 0x9c06c836b0922 0x148c27b83ad006a 0x30a004c51d0aa2 0x1c641d5860705e2))) (q (q (w 0xd40138009046e 0xe2c1e14009875a 0x30e1a882310772 0x73c06182f706a9) (w 0x261b5851d0012 0xec4061c0fd066d 0xd401380d90012 0xd52004c36b075a)) (q (w 0x60c2a38231018e 0x5d40ab40d9839e 0x13dc259826304c2 0x1a04055821281fb) (w 0x4ae0b482068243 0x17e433584710595 0x53c36c402d805a 0x4c601d84f8825f)))) (q (q (q (w 0xfda09ac03b0e29 0xec0ad41398076 0xee01d82428277 0x9a09fc3a50661) (w 0xd40f54027806a 0x24601a80908293 0x2da073c42901cd 0x10f430640b7806a)) (q (w 0x536300860f0c2a 0x13e0de804f0345 0x73c00e80950405 0x80c0848546829f) (w 0x1ea40334151839e 0x5e40c38097061a 0x1bc411880df045e 0xd8c00e814f02be))) (q (q (w 0x18b40e781510596 0x1c9c3784067806a 0x73c165801d02a2 0x67200ec0670236) (w 0x5fc0e38043094a 0x9622980248087 0xe22033c85705d5 0x64c07a414f82de)) (q (w 0x5a446f86c9092e 0x6dc0dc831281eb 0x1dfc3ae842682a3 0x10a40b7802082af) (w 0x159c08e85a68043 0x1e4312411d86be 0xa6014807c80f3 0x54a03ec4ad0271)))))) (q (q (q (q (q (w 0x3bc02e4017802e 0xfc11140ef8226 0x3bc05480170a42 0x34429040178bba) (w 0x17200bc01701a6 0x1fac02d849f02d6 0xe5c09385b5002e 0x46c1d68625084a)) (q (w 0x5c01a80c4802f 0x5dc0768194802f 0x2aa01fc3370b26 0xfc406405d85e2) (w 0xb3402e403f866e 0xdac19b80350b0e 0x163401f85930b22 0x1e4a01fc1250756))) (q (q (w 0x42406f822702da 0x3b40e7854701b6 0x4942c9803f01ee 0xc8c01a81ec807f) (w 0x164a01fc58f007e 0xcdc01f83a701e2 0x3d421b8096807f 0x1994192816f11d6)) (q (w 0x1fc1de83670186 0x3ec19b83c7032a 0x1954305867300bb 0x145a03fc0c30756) (w 0x19ec41c83cf010a 0x19cc33e85b30102 0x4c2042c687046e 0x5741f381d30252)))) (q (q (q (w 0x83c106848b0912 0x24cc1a380b08153 0x4cc0e240b18552 0x158402888d9012e) (w 0xb24067804d026a 0x2c41a9835905c2 0x204c27785070dd2 0xc9c19280850152)) (q (w 0x18f433e85c5093e 0x182c339832f066a 0xcb41d5865503ee 0x3ec33280350c42) (w 0x1fc3438337007e 0x30c33282330186 0x4240b6822680a3 0x73c2a382171192))) (q (q (w 0x30c07d805100ff 0xea406186650466 0x3cc021806a80a3 0xf3429281690ee2) (w 0x10e03a83ab093e 0x1ba40f181990035 0x1584340825f09de 0x78200dc09702de)) (q (w 0x4ec0df80ab04ba 0x10c04b801b11d6 0x17434380b1046e 0x18f42e2849f064a) (w 0xfc05e811b0cca 0x12431081f70c16 0xcb433980a10686 0xeac32a833701f6))))) (q (q (q (q (w 0x3fc0618051006a 0x6e06180510cca 0x28401fc0d50a8d 0x6c07f8035039e) (w 0x144061866501f6 0x29a00dc3a50752 0xdb442683b10462 0x19c415581f50b5e)) (q (w 0x6c0dd80090cd2 0x73c01a861d0cde 0x3e433186e30006 0x61408140518026) (w 0xda403e405d8826 0x146c1d882ed05de 0x22fa03ac20d041e 0x15c087839d03fe))) (q (q (w 0x243c2bd829f077a 0x1d4356855b009e 0xeac24f8097075e 0xc0434885c70d16) (w 0xb2c0e080050b76 0x1bc18f404f8c96 0x1d4374808880df 0x1a44155806f009e)) (q (w 0x43a027c5c70d16 0x7fc05d82f303e6 0x62c02e839d0196 0x13c0dd801f006e) (w 0x127c16581c1000a 0x1c641d582250516 0x80a002c46d0c96 0x24242e5851903ca)))) (q (q (q (w 0x4c200fc64b00ba 0xec41768151061e 0x146c42e8265017e 0x27a01bc4ef0972) (w 0xdc2ad8155080a 0x192c15682df0532 0x1a5c12a85c70d16 0x6c037809705e2)) (q (w 0x143c08f40378d22 0xd9c1a6404f8112 0xcac17883170d2e 0xaac02785bb006e) (w 0xa2c236801f0d22 0x1438c83ab044a 0x4c028803500d2 0xc0c190401f8036))) (q (q (w 0x1a4002801f0d3e 0x6c236828b0e32 0x1602880350026 0xfbc20281d50875) (w 0x146c2bd855b0d4a 0x16ec1b683b105e6 0x24155801d03ea 0xa2c11281bb0d22)) (q (w 0xeac00d849f08da 0x1404783bd039e 0x161d4801300a2 0x1c4200ec3870b65) (w 0xa3c1944005800a 0xea41d5816f0452 0x9c0968710803f 0x8541d286bf000a))))))) (q (q (q (q (q (q (w 0xf8c060848a800b 0x65415183c6806f 0x264432404f800a 0x12028c395063a) (w 0x17cc425805d8ac2 0x3cc04b406f8bda 0x19c203ac427077a 0x5bc2a3800900a2)) (q (w 0x198c07c8665039e 0x146002802b0006 0xbc422980530765 0xdac37582fd028e) (w 0x158415480970832 0x6c0b7834701e6 0x106200dc0fb000a 0x13c00d800900ba))) (q (q (w 0x6e1d2806901f6 0x961a980250921 0xa441ed892b0079 0x5bc24f8329003e) (w 0x1ec0ed8466803f 0x40c0bc81850436 0x7c229848f080a 0x15443a780250cf6)) (q (w 0x13c427984e10dd2 0x8dc0df823b09de 0xaa430580970d02 0xd1c04780f30ac2) (w 0x1a1c31e849f02de 0x1d4215401f874a 0x8dc11d84ef0ab6 0x1a0403f863d0c16)))) (q (q (q (w 0x1a1c00f867f00ba 0x1407d801b009e 0x9200dc3a500d2 0x15441548607046e) (w 0x5bc1a380d90dd2 0x11c004851b0a3a 0x1954027822b0cc2 0x1a400280fb0036)) (q (w 0x14423a806f074a 0x232a004c0fb074a 0xe94004867300ba 0x26c004c3ab0752) (w 0x97418c81008037 0x7e02481e10472 0x9614683050e7d 0x12240e081d306b5))) (q (q (w 0x70201ec0050596 0xf6165803d014a 0x13c0b78347004a 0xe941a180a10c7a) (w 0x8dc0ab8096804b 0xd0c08d81fb0086 0x1a1c1d58655004e 0x73c01f4043874a)) (q (w 0x10c1b3803c807f 0x1a04012867f007e 0x4b431e804f003e 0x3ac08d849f004e) (w 0xe940508343000a 0x5400d80ff0012 0x17ca004c3a90012 0xd401584750192))))) (q (q (q (q (w 0xe9400480050756 0x16641d588d0800b 0xe94002859300ba 0x2635e8002800b) (w 0x6400481630009 0xa004c561000a 0x1400c81630146 0x58c11983ab0012)) (q (w 0x2600180050032 0x2435f80fb02f9 0x49200dc0050032 0x2400c801b0062) (w 0x1ea4002c3a5000a 0x6600287d68013 0x23d200dc14b035d 0x14250401f800a))) (q (q (w 0x734153814e804b 0x9e002816f03d2 0x25a018c309012d 0x24226403d803e) (w 0xdb421a403f8c42 0x761bf801c8087 0xa8414981cd0401 0xb5c008816d0512)) (q (w 0xc1c3e482b3057a 0x1ca2023c42902de 0xf1c1b383870492 0x7c1968097037e) (w 0x11d4424401f872a 0x1447040498012 0x146002812e809f 0x1e12029c0050675)))) (q (q (q (w 0x1402787b3068a 0x5e00b867e809f 0x1c404980670369 0x52202ec0050862) (w 0x19e1a58167013a 0x1a62d180cd0819 0x121a02ac3e300a9 0x128403381950796)) (q (w 0x108c02a4067800a 0x1ea401a884880ab 0x1be23082f9000a 0x46203ac00506c1) (w 0x1408a407b800a 0x1fe002880e80fb 0x1dd2042c005073d 0x144804089800a))) (q (q (w 0x26600284028127 0x88a04ec00505f5 0x140ef409f800a 0x296002875e8147) (w 0x602053c0051209 0x1444e40a9800a 0x2ee00283b48163 0xe6205ec00507b9)) (q (w 0x1411e40bf800a 0x30e00288348183 0x2b2030c00500c1 0x1404840ad800a) (w 0xefc1a28052800b 0x16d4157867480a7 0x1c05b40918d26 0x4143184007898a)))))) (q (q (q (q (q (w 0x1ce0cf8072816f 0x25a032c065012d 0x1c404b405f80be 0x3160bf809680e3) (w 0x25a05ec0bd012d 0x67c0cd40bf817e 0x1ae03580968193 0x82065c12b012d)) (q (w 0x17404b4021833e 0x174058800680bb 0x1e037814300e2 0x13e2f5804f1089) (w 0x1c2f8837300d1 0x14402085a300a6 0x39403385ff0bd6 0x6412080550bca))) (q (q (w 0xd417c806f0286 0x13e01a804e800f 0x17b402787f70be1 0x19c2ff8407000e) (w 0x17e400c85f701ca 0x168c0a1824100aa 0x1bc17c85e50082 0x52c04c4007806a)) (q (w 0x14609b8098809f 0x82029c0070899 0x1f24159829307ce 0xa5c0b78429004e) (w 0x1bd404f85b28043 0x3f429140278686 0x18c37c80ba80ab 0xbe4011800703f6)))) (q (q (q (w 0x16402582e480bb 0xa74000404b832a 0x2e41b8836f061a 0x16d4203877f02f6) (w 0x60df85bd0b62 0x20e424882ff0115 0x16633a80910352 0x42a029c46100a5)) (q (w 0x2bc05f406388c2 0x1184125860680cf 0x1bc12486ca80df 0x1184003860706ee) (w 0x1184178822480df 0x194062840880e3 0x82c05a88bf00d6 0x18c18d84690196))) (q (q (w 0x1982031c24708c2 0x195c32c803b078e 0x1ea035c4610c0e 0x12c151408b80ae) (w 0x65400f806f00d6 0x6432c803b0cc2 0x1c30386570c62 0x14c0df824708c2)) (q (w 0x7e178807100c6 0x118446c403b832e 0x704070808a8097 0x7c2fc802d0c8a) (w 0x13fa029c04b05f2 0x10c2db80c1013e 0x6434681070556 0x189c02580530cee))))) (q (q (q (q (w 0x196c016860f000e 0xbe400f85f908c2 0x45c0c54043807a 0x482025c16f008e) (w 0x6542ed836700aa 0x183c00386270d12 0x12c08380af0cb6 0xf423086450076)) (q (w 0x17e402180b5048e 0x14e00f802d05f2 0x14c34c80551149 0x189c34484390b6e) (w 0x2bc055860f000e 0x10c05a804b020e 0x17e4322802d0076 0x7c230824705f2))) (q (q (w 0x13fc46c809f007a 0x17e40168043016a 0x7e23082f9003e 0x741c9403b8e22) (w 0x8c411b82350d0e 0x11c33f817b08c6 0x20200ec5f30c7a 0x48c11886cb04aa)) (q (w 0x19fc0bd80070c42 0x1d6421340438c16 0x1a1a023c1bf102a 0x6433f80470086) (w 0x182c123801d0ce6 0x6fc17c84610caa 0x7c3108681007a 0x1a1a00ec03b000e)))) (q (q (q (w 0x69c11882370246 0x2d4059804b0cfe 0x1a0401e803b003a 0x17cc305863d0c42) (w 0xbe40038247003e 0x1c45b401d88c2 0x1184200401f88c2 0x63c05180108077)) (q (w 0x1e2021c14101ba 0x14021861f010e 0x272029c78b0097 0x4f409f80c30066) (w 0x186c161805280ab 0x1afc23080070c02 0xdd2029c01d007a 0x69c38282350036))) (q (q (w 0xa2c2368691008e 0x11840218003044a 0xf402987190d7e 0x11840b08019003a) (w 0xe4c088401b832e 0x44437e80070462 0xbe44234047800e 0x1e14108405388c2)) (q (w 0x72031c455068a 0x1a42f8406b88aa 0x69c02c869280d3 0x1ba42a8800100d2) (w 0x250427784f109c2 0xd9c37e814d0106 0xd140018211008e 0xf4031808700d6))))))))) (q (q (q (q (q (q (w 0x118417c8007009e 0x91c00e801b08f2 0xce2029c05300d3 0x21c00f803b034e) (w 0xe54088805300d7 0x6c01e828708c2 0x1a40038247003a 0x8449a831480a7)) (q (w 0x1c2f385ed0ac6 0xf4034846105f2 0xa1c0298345008e 0x1ac00e801b048e) (w 0xf40298345008e 0x7400d8461050e 0x10ca010c069048e 0x17b42b185a3126a))) (q (q (w 0x1c2f385e50082 0x6a023c46105f2 0xa029c01d00a2 0x5c40d3800100b2) (w 0x138437485510076 0x1bc4a084ef09e2 0xe5400f80530222 0x1c0f7847905f2)) (q (w 0x21c00d803d008e 0x7403482470042 0x1ae37e83c680a7 0x19643308237034d) (w 0x2037c4610c0e 0xec0b881a700b2 0x13c427086e90aa2 0x114088894109de)))) (q (q (q (w 0xc00f806b00de 0xf40238053068a 0x91c0348021010e 0x11e400e82f9000e) (w 0xd9c26c40018036 0x10240bd82ab088e 0xae404380390d1a 0x16dc33b84ff00ae)) (q (w 0x13c03180a30536 0x183c00d80070282 0x118432d801d005a 0x7e17c80010bf2) (w 0x2d427f806505b5 0xb418d84690416 0x8617c80010bf2 0x41c18a80510535))) (q (q (w 0x7c2bb8021010e 0x6c00086270cb6 0x600e8461000e 0x8dc327401b84b6) (w 0x11c40d3801d82ce 0x6c00180190c82 0x186430286450062 0x9fc13e82790bd6)) (q (w 0x617c80070002 0x19c05e82c70141 0x42001c11b0146 0x200dc0a9013e) (w 0x184088401f8136 0x1344376821f08da 0x39c00b817b0ec6 0x22406e815f003e))))) (q (q (q (q (w 0x31c02680330022 0xc05080a70186 0x6c00a800700ba 0x4011811b0146) (w 0x17c16d400385f2 0xa00bc31b08d2 0x1540014021810e 0xb617c80010046)) (q (w 0x1c300804b0c35 0x27201cc01708c2 0x8fc1a782a507c2 0x246c064403b88aa) (w 0x11b41128705011a 0xfa420d803b0222 0x8400f802d0072 0x6c0018043002e))) (q (q (w 0x46c23080070146 0xbe40008023002a 0xc23081608007 0xcc0084003832e) (w 0x5e05380c30126 0x2a4002812d004d 0x5c19180a101d2 0x272002c11b0146)) (q (w 0x4341a180bb01a6 0x8c08d8007000a 0x1054243400585f2 0x65404280288037) (w 0x15c052802f0036 0x26403180930022 0x46c04d80a3002e 0xc00282f90046)))) (q (q (q (w 0x26400240118002 0x5e000811b0006 0x5c1af811d0b0d 0xc002801108b2) (w 0xe000811b000e 0x4001824d0029 0x874238801c800b 0x76c0d284d10dda)) (q (w 0x80c063804d02be 0x29c06180ad040a 0x9f413f80af00ce 0x3630c800f001a) (w 0x3e06b838100e9 0x5ec21388970a6d 0x21c3278641046e 0xc40df847102ce))) (q (q (w 0x9f413f800f0c72 0x18f4318827b04f2 0x14006858b025a 0x18143228461016e) (w 0x46c00a82f90046 0xc00080070c32 0x2dc002800d00ee 0x8c00186050c8a)) (q (w 0x1c000811b002a 0x6004846105f2 0x37c000400381c6 0x1e06d8000800b) (w 0x2006c1cf0001 0xd8c000400f83ce 0x562a380008023 0x200bc3c10001)))))) (q (q (q (q (w 0x254000401b878a 0x60478000803b 0xcf449d84711141 0x1f200fc00908c2) (w 0x1cc03d402180b6 0x11c416840278282 0xb60b98029806e 0x640fc82b90026)) (q (w 0x2cc013402f803e 0xf5c017800b00fe 0x7a005c01f007a 0x2e00580278e6e) (w 0xb2010c1410041 0x2d403680210032 0x7c00583d70026 0xf5c05181f88017))) (q (q (w 0x1c002801f0282 0x640b980290016 0xaa003c0270026 0xc00a400b8092) (w 0xf440084003801a 0x1c38b80030002 0x21da006c707007e 0xba400485ed00c6)) (q (w 0x2112008c6bf0016 0xe541a286fd0422 0x17fa009c5f9000e 0x17e42f88013028a) (w 0x17b42fb80410b46 0x6400682e90046 0x240058011007a 0x1c001800b8d7e)))) (q (q (w 0x2c003801a8007 0x140c68016801b 0x3405a801d0ff6 0xc003800b0002) (w 0x10b442a400188c2 0xd42f980250012 0x2001c2f90002 0x9fc000c0030692)) (q (w 0x1613e80008007 0xbe42f58007001d 0x280030002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h40 h59 h79 h86 h90 h92 h95 h107 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2751 u125 125),Z4050⟩,⟨(R Z403 u104 104),(R u34 Z1714 34),(R u59 Z3081 59),Z4137⟩,⟨Z723,Z2077,Z3641,Z723⟩,⟨(R u86 Z1057 86),Z2359,Z3922,(R u86 Z1057 86)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1473 u31 31) u61 61),(R u127 Z2834 127),Z4070⟩,⟨Z486,(R u98 Z1828 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z486⟩,⟨Z790,(R u98 Z2161 98),Z3763,Z790⟩,⟨(R (R Z1151 u31 31) u55 55),(R u127 Z2411 127),Z3943,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1516,Z2912,Z4094⟩,⟨(R Z612 u92 92),Z1900,Z3489,(R Z612 u92 92)⟩,⟨(R u79 Z812 79),Z2262,Z3848,(R u79 Z812 79)⟩,⟨Z1192,(R u115 Z2525 115),Z3987,Z1192⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1629 u31 31) u64 64),Z3003,Z4113⟩,⟨(R u79 Z659 79),(R (R Z1984 u47 47) u55 55),Z3589,(R u79 Z659 79)⟩,⟨Z922,Z2324,Z3900,Z922⟩,⟨Z1259,(R Z2671 u51 51),Z4032,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1400,Z2756,(R Z4054 u107 107)⟩,⟨(R u1 Z424 1),(R u98 Z1731 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4145⟩,⟨(R u79 Z763 79),(R Z2112 u107 107),Z3682,(R u79 Z763 79)⟩,⟨Z1069,Z2367,Z3926,Z1069⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1495 u95 95) u125 125),(R u127 (R u115 Z2843 115) 127),Z4076⟩,⟨(R u79 Z539 79),Z1852,Z3325,(R u79 Z539 79)⟩,⟨Z794,(R u59 Z2184 59),Z3793,Z794⟩,⟨Z1156,(R u127 (R u79 Z2424 79) 127),Z3947,Z1156⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1534 86),Z2947,Z4099⟩,⟨Z624,(R u40 (R u34 Z1916 34) 40),Z3498,Z624⟩,⟨Z817,Z2268,Z3857,Z817⟩,⟨(R u86 Z1212 86),(R u34 (R u18 Z2561 18) 34),Z4017,(R u86 Z1212 86)⟩⟩,⟨⟨Z342,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3017 u90 90) u114 114),(R Z4119 u107 107)⟩,⟨Z671,(R Z2009 u104 104),Z3596,Z671⟩,⟨(R u115 Z961 115),Z2330,Z3904,(R u115 Z961 115)⟩,⟨Z1280,Z2690,Z4036,Z1280⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1412,Z2787,Z4062⟩,⟨(R u65 Z441 65),(R u98 Z1739 98),(R (R Z3200 u61 61) u64 64),Z4160⟩,⟨(R u79 Z772 79),(R u34 Z2137 34),Z3735,(R u79 Z772 79)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2371,Z3930,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u65 Z227 65),Z1500,(R u127 Z2852 127),Z4080⟩,⟨Z546,Z1882,Z3337,Z546⟩,⟨(R u79 Z804 79),Z2229,Z3803,(R u79 Z804 79)⟩,⟨(R Z1179 u95 95),(R (R Z2458 u47 47) u64 64),Z3951,(R Z1179 u95 95)⟩⟩,⟨⟨Z316,(R u86 Z1541 86),(R (R Z2964 u123 123) u125 125),(R Z4103 u107 107)⟩,⟨(R u79 Z645 79),(R u98 Z1937 98),Z3538,(R u79 Z645 79)⟩,⟨Z823,Z2276,Z3874,Z823⟩,⟨(R u86 Z1222 86),(R u115 Z2633 115),Z4021,(R u86 Z1222 86)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R u1 Z1663 1) 34),(R u63 (R u59 Z3030 59) 63),(R Z4123 u107 107)⟩,⟨Z703,(R u40 Z2019 40),Z3615,Z703⟩,⟨(R u18 Z972 18),Z2337,Z3908,(R u18 Z972 18)⟩,⟨(R u18 Z1290 18),(R (R Z2722 u55 55) u61 61),Z4040,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1455,(R u86 Z2794 86),Z4066⟩,⟨(R u65 Z449 65),Z1799,(R (R Z3226 u125 125) u128 128),Z4164⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z2154 98),Z3756,(R (R u79 Z776 79) u95 95)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2377,Z3936,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1506,(R Z2907 u128 128),Z4084⟩,⟨Z565,Z1893,Z3432,Z565⟩,⟨(R u79 Z808 79),Z2235,Z3823,(R u79 Z808 79)⟩,⟨Z1187,(R (R Z2485 u104 104) u128 128),Z3958,Z1187⟩⟩,⟨⟨Z329,Z1606,Z2989,Z4109⟩,⟨Z652,(R u98 Z1950 98),Z3553,Z652⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2302 u47 47) u61 61),Z3879,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1233 u84 84),(R (R u115 Z2646 115) u123 123),Z4025,(R Z1233 u84 84)⟩⟩,⟨⟨Z385,(R u98 (R u65 Z1689 65) 98),Z3071,Z4131⟩,⟨Z719,(R u40 Z2028 40),Z3620,Z719⟩,⟨Z1023,Z2345,Z3915,Z1023⟩,⟨(R u59 Z1345 59),Z2736,Z4046,(R u59 Z1345 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2752 u125 125),Z4051⟩,⟨(R Z405 u104 104),(R u34 Z1715 34),Z3111,Z4138⟩,⟨(R u79 Z754 79),Z2088,Z3661,(R u79 Z754 79)⟩,⟨(R u86 Z1058 86),Z2361,Z3923,(R u86 Z1058 86)⟩⟩,⟨⟨Z172,Z1478,(R u127 (R u115 Z2837 115) 127),Z4071⟩,⟨Z498,(R u98 Z1839 98),Z3317,Z498⟩,⟨Z791,(R u98 Z2163 98),Z3764,Z791⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 Z2416 127),Z3944,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u86 Z276 86),(R Z1526 u22 22),(R u59 Z2915 59),Z4095⟩,⟨(R Z614 u92 92),Z1901,Z3493,(R Z614 u92 92)⟩,⟨(R u79 Z813 79),Z2265,Z3849,(R u79 Z813 79)⟩,⟨Z1202,(R (R Z2539 u81 81) u114 114),(R Z3995 u107 107),Z1202⟩⟩,⟨⟨Z336,(R (R Z1630 u31 31) u64 64),(R (R Z3013 u90 90) u114 114),(R Z4114 u107 107)⟩,⟨(R u79 Z660 79),(R Z2006 u104 104),Z3591,(R u79 Z660 79)⟩,⟨Z934,(R Z2325 u125 125),Z3901,Z934⟩,⟨Z1273,(R u115 Z2678 115),Z4033,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1401,Z2781,Z4056⟩,⟨(R u1 Z426 1),(R u98 Z1732 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4149⟩,⟨(R u79 Z765 79),(R Z2114 u107 107),Z3686,(R u79 Z765 79)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2368,Z3927,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1496 u95 95) u125 125),(R u127 Z2846 127),Z4077⟩,⟨Z541,Z1866,Z3327,Z541⟩,⟨Z795,(R u59 Z2186 59),Z3794,Z795⟩,⟨Z1161,(R u127 (R u79 Z2428 79) 127),Z3948,Z1161⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1535 86),(R (R Z2959 u123 123) u125 125),Z4100⟩,⟨Z626,(R u40 (R u34 Z1917 34) 40),Z3500,Z626⟩,⟨Z818,Z2269,Z3866,Z818⟩,⟨Z1216,(R u115 Z2621 115),Z4018,Z1216⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1656 u95 95) u128 128),(R u63 (R u59 Z3019 59) 63),(R Z4120 u107 107)⟩,⟨Z694,Z2010,Z3602,Z694⟩,⟨(R u115 Z962 115),Z2332,Z3905,(R u115 Z962 115)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2699 u84 84) u114 114),Z4037,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1413,(R u86 Z2788 86),Z4063⟩,⟨(R u65 Z443 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3201 u61 61) u64 64),Z4161⟩,⟨(R (R u79 Z773 79) u95 95),(R u98 Z2145 98),Z3738,(R (R u79 Z773 79) u95 95)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2374,Z3931,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1501,Z2859,(R Z4081 u107 107)⟩,⟨(R u79 Z550 79),Z1886,Z3339,(R u79 Z550 79)⟩,⟨(R u79 Z805 79),Z2230,Z3806,(R u79 Z805 79)⟩,⟨(R Z1180 u95 95),Z2474,Z3952,(R Z1180 u95 95)⟩⟩,⟨⟨Z319,Z1542,Z2965,Z4104⟩,⟨(R u79 Z646 79),(R u98 Z1938 98),Z3540,(R u79 Z646 79)⟩,⟨Z829,(R (R Z2297 u47 47) u61 61),Z3875,Z829⟩,⟨(R u86 Z1223 86),(R (R u115 Z2641 115) u123 123),Z4022,(R u86 Z1223 86)⟩⟩,⟨⟨Z349,(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3031 59) 63),Z4124⟩,⟨Z706,(R u40 Z2020 40),Z3617,Z706⟩,⟨(R u18 Z974 18),Z2339,Z3909,(R u18 Z974 18)⟩,⟨(R u18 Z1296 18),(R (R Z2724 u55 55) u61 61),Z4041,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1469 u31 31) u61 61),(R u86 Z2795 86),Z4067⟩,⟨(R u65 Z450 65),(R u40 (R u34 Z1810 34) 40),(R (R Z3227 u125 125) u128 128),Z4165⟩,⟨Z777,(R u98 Z2157 98),Z3758,Z777⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2378,Z3937,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1507,(R (R Z2909 u104 104) u128 128),Z4085⟩,⟨Z581,Z1894,Z3456,Z581⟩,⟨(R u79 Z809 79),Z2240,Z3826,(R u79 Z809 79)⟩,⟨Z1189,(R (R Z2486 u104 104) u128 128),Z3959,Z1189⟩⟩,⟨⟨(R u79 Z331 79),Z1620,Z2992,Z4110⟩,⟨(R u79 Z656 79),(R Z1955 u104 104),Z3560,(R u79 Z656 79)⟩,⟨(R u18 Z891 18),Z2303,Z3881,(R u18 Z891 18)⟩,⟨Z1235,Z2647,Z4029,Z1235⟩⟩,⟨⟨Z400,(R u98 (R u65 Z1692 65) 98),(R u59 Z3074 59),Z4132⟩,⟨Z720,(R u40 Z2031 40),Z3632,Z720⟩,⟨Z1038,Z2356,Z3916,Z1038⟩,⟨(R u59 Z1350 59),(R Z2747 u125 125),Z4047,(R u59 Z1350 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2753,Z4052⟩,⟨(R u1 Z414 1),(R u34 Z1716 34),(R (R Z3118 u123 123) u128 128),Z4139⟩,⟨(R u79 Z757 79),Z2096,Z3665,(R u79 Z757 79)⟩,⟨(R u86 Z1059 86),Z2363,Z3924,(R u86 Z1059 86)⟩⟩,⟨⟨Z185,Z1479,(R u127 Z2840 127),Z4074⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1840 98),Z3318,(R (R Z509 u66 66) u90 90)⟩,⟨Z792,(R u59 Z2173 59),Z3765,Z792⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u79 Z2418 79) 127),Z3945,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z277,(R u86 Z1528 86),(R u59 Z2927 59),Z4096⟩,⟨(R Z616 u92 92),Z1905,Z3495,(R Z616 u92 92)⟩,⟨Z814,Z2266,Z3854,Z814⟩,⟨(R u86 Z1210 86),(R u34 (R u18 Z2551 18) 34),Z3999,(R u86 Z1210 86)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1631 u31 31) u64 64),(R (R Z3015 u90 90) u114 114),(R Z4115 u107 107)⟩,⟨Z663,(R Z2007 u104 104),Z3594,Z663⟩,⟨(R Z941 u51 51),(R Z2326 u125 125),Z3902,(R Z941 u51 51)⟩,⟨Z1274,(R u115 Z2679 115),Z4034,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1406,Z2782,Z4060⟩,⟨(R u65 Z437 65),(R u98 Z1735 98),Z3177,Z4158⟩,⟨(R u79 Z768 79),(R u34 Z2125 34),Z3697,(R u79 Z768 79)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2369,Z3928,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1497 u95 95) u125 125),(R u127 (R u115 Z2849 115) 127),Z4078⟩,⟨(R u79 Z543 79),Z1874,Z3328,(R u79 Z543 79)⟩,⟨Z796,Z2223,Z3800,Z796⟩,⟨(R Z1176 u95 95),Z2435,Z3949,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,Z1536,(R (R Z2960 u123 123) u125 125),Z4101⟩,⟨Z628,(R u34 Z1922 34),Z3505,Z628⟩,⟨Z821,(R Z2271 u107 107),Z3868,Z821⟩,⟨Z1217,(R u115 Z2623 115),Z4019,Z1217⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u63 (R u59 Z3024 59) 63),(R Z4121 u107 107)⟩,⟨Z701,(R u40 Z2013 40),Z3613,Z701⟩,⟨(R u115 Z963 115),Z2333,Z3906,(R u115 Z963 115)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2700,Z4038,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1418,(R u86 Z2789 86),Z4064⟩,⟨(R u65 Z446 65),(R u115 Z1778 115),(R (R Z3224 u125 125) u128 128),Z4162⟩,⟨(R (R u79 Z774 79) u95 95),(R u98 Z2148 98),Z3739,(R (R u79 Z774 79) u95 95)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2375,Z3932,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1503,(R (R Z2881 u55 55) u64 64),(R Z4082 u107 107)⟩,⟨(R u79 Z555 79),Z1888,Z3341,(R u79 Z555 79)⟩,⟨(R u79 Z806 79),Z2232,Z3808,(R u79 Z806 79)⟩,⟨(R Z1181 u95 95),(R (R Z2482 u104 104) u128 128),Z3956,(R Z1181 u95 95)⟩⟩,⟨⟨(R Z322 u15 15),(R u86 Z1546 86),Z2977,Z4105⟩,⟨(R u79 Z647 79),(R u98 Z1948 98),Z3542,(R u79 Z647 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2299 u47 47) u61 61),Z3877,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u86 Z1224 86),(R (R u115 Z2642 115) u123 123),(R Z4023 u107 107),(R u86 Z1224 86)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3037 59) 63),Z4128⟩,⟨Z713,(R u40 Z2021 40),Z3618,Z713⟩,⟨(R u18 Z981 18),Z2341,Z3913,(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),(R (R Z2726 u55 55) u61 61),Z4042,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1470 u31 31) u61 61),(R u86 Z2799 86),(R Z4068 u107 107)⟩,⟨(R u65 Z452 65),(R u40 (R u34 Z1811 34) 40),(R Z3229 u128 128),Z4166⟩,⟨Z788,(R u98 Z2158 98),Z3759,Z788⟩,⟨(R u86 Z1126 86),Z2379,Z3938,(R u86 Z1126 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1510,(R (R Z2910 u104 104) u128 128),Z4086⟩,⟨Z584,Z1898,Z3458,Z584⟩,⟨(R u79 Z810 79),Z2242,Z3829,(R u79 Z810 79)⟩,⟨Z1190,Z2488,Z3960,Z1190⟩⟩,⟨⟨Z332,Z1623,Z2994,Z4111⟩,⟨(R u79 Z657 79),Z1958,Z3561,(R u79 Z657 79)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2313,Z3895,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1236,Z2664,Z4030,Z1236⟩⟩,⟨⟨(R Z401 u104 104),(R u98 (R u65 Z1694 65) 98),(R u59 Z3075 59),Z4133⟩,⟨Z721,Z2064,Z3633,Z721⟩,⟨(R u86 Z1051 86),Z2357,Z3917,(R u86 Z1051 86)⟩,⟨(R u59 Z1356 59),(R Z2748 u125 125),Z4048,(R u59 Z1356 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1393 u95 95) u123 123),Z2755,Z4053⟩,⟨(R u1 Z423 1),(R u34 (R Z1729 u2 2) 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4140⟩,⟨(R u79 Z759 79),Z2109,Z3680,(R u79 Z759 79)⟩,⟨Z1063,Z2365,Z3925,Z1063⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1490,(R u127 Z2841 127),Z4075⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1841 98),Z3321,(R (R Z510 u66 66) u90 90)⟩,⟨Z793,(R u59 Z2178 59),Z3774,Z793⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 Z2422 127),Z3946,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u86 Z281 86),Z1529,(R u59 Z2928 59),Z4098⟩,⟨Z618,(R u34 Z1910 34),Z3496,Z618⟩,⟨Z815,Z2267,Z3856,Z815⟩,⟨(R u86 Z1211 86),(R u34 (R u18 Z2557 18) 34),Z4013,(R u86 Z1211 86)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3016 u90 90) u114 114),(R Z4116 u107 107)⟩,⟨Z669,(R Z2008 u104 104),Z3595,Z669⟩,⟨Z960,Z2329,Z3903,Z960⟩,⟨Z1277,(R u115 Z2681 115),Z4035,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1411,(R u86 Z2783 86),Z4061⟩,⟨(R u65 Z440 65),(R u98 Z1736 98),(R (R Z3199 u61 61) u64 64),Z4159⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 Z2135 34),Z3733,(R (R u79 Z771 79) u95 95)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2370,(R Z3929 u107 107),(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1499 u95 95) u125 125),(R u127 (R u115 Z2850 115) 127),Z4079⟩,⟨(R u79 Z544 79),Z1881,Z3335,(R u79 Z544 79)⟩,⟨Z797,Z2227,Z3801,Z797⟩,⟨(R Z1177 u95 95),(R u40 Z2450 40),(R Z3950 u107 107),(R Z1177 u95 95)⟩⟩,⟨⟨Z310,(R u86 Z1540 86),(R (R Z2961 u123 123) u125 125),Z4102⟩,⟨Z637,(R u98 Z1936 98),Z3536,Z637⟩,⟨Z822,(R Z2273 u107 107),Z3873,Z822⟩,⟨Z1218,(R u115 Z2624 115),Z4020,Z1218⟩⟩,⟨⟨Z345,Z1659,(R u63 (R u59 Z3025 59) 63),(R Z4122 u107 107)⟩,⟨Z702,(R u40 Z2016 40),Z3614,Z702⟩,⟨(R (R Z964 u81 81) u84 84),Z2335,(R Z3907 u107 107),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2721 u55 55) u61 61),(R Z4039 u107 107),(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1447,Z2793,Z4065⟩,⟨(R u65 Z447 65),(R Z1794 u107 107),(R (R Z3225 u125 125) u128 128),Z4163⟩,⟨(R (R u79 Z775 79) u95 95),(R u98 Z2151 98),Z3741,(R (R u79 Z775 79) u95 95)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2376,Z3935,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u65 Z233 65),Z1504,(R (R Z2906 u104 104) u128 128),Z4083⟩,⟨(R Z562 u107 107),Z1892,Z3385,(R Z562 u107 107)⟩,⟨(R u79 Z807 79),Z2233,Z3809,(R u79 Z807 79)⟩,⟨Z1182,(R Z2484 u128 128),Z3957,Z1182⟩⟩,⟨⟨(R u79 Z328 79),(R Z1549 u90 90),Z2978,Z4106⟩,⟨(R u79 Z648 79),(R u98 Z1949 98),Z3543,(R u79 Z648 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2300 u47 47) u61 61),Z3878,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1228,(R (R u115 Z2645 115) u123 123),Z4024,Z1228⟩⟩,⟨⟨(R u40 Z362 40),(R u34 (R u1 Z1669 1) 34),(R u59 (R Z3042 u51 51) 59),Z4129⟩,⟨Z718,(R u40 Z2025 40),Z3619,Z718⟩,⟨(R u18 Z985 18),Z2343,Z3914,(R u18 Z985 18)⟩,⟨Z1341,Z2732,Z4045,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1471 u31 31) u61 61),(R Z2800 u114 114),Z4069⟩,⟨Z471,(R u98 Z1827 98),(R u127 Z3260 127),Z4167⟩,⟨Z789,(R u98 Z2160 98),Z3762,Z789⟩,⟨Z1129,Z2380,Z3939,Z1129⟩⟩,⟨⟨Z244,Z1512,(R (R Z2911 u104 104) u128 128),Z4093⟩,⟨Z588,Z1899,Z3488,Z588⟩,⟨(R u79 Z811 79),Z2261,Z3830,(R u79 Z811 79)⟩,⟨Z1191,(R Z2512 u51 51),Z3983,Z1191⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1628 u31 31) u64 64),Z2997,Z4112⟩,⟨(R u79 Z658 79),(R u40 Z1962 40),Z3582,(R u79 Z658 79)⟩,⟨Z917,(R Z2323 u125 125),Z3896,Z917⟩,⟨Z1247,Z2665,Z4031,Z1247⟩⟩,⟨⟨(R Z402 u104 104),(R u98 (R u65 Z1695 65) 98),(R u59 Z3080 59),Z4136⟩,⟨Z722,Z2065,Z3639,Z722⟩,⟨(R u86 Z1052 86),Z2358,Z3918,(R u86 Z1052 86)⟩,⟨Z1381,(R Z2750 u125 125),Z4049,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

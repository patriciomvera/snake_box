import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416524455) (lf 14832836821) (lf 3506535)) (node (lf 43432789794823) (lf 1466419) (lf 1941733) (lf 15369207836)) (node (lf 118207768879251) (lf 1581237) (lf 16443662549) (lf 105565599039546)) (node (lf 2214846489) (lf 13758980235) (lf 3490079) (lf 2214846489))) (node (node (lf 2617434119) (lf 837764100167843978) (lf 5973401685) (lf 3424633)) (node (lf 113811198697607) (lf 1515701) (lf 108807456308923179341512744) (lf 10604068894)) (node (lf 84628054252200188107210760) (lf 811075) (lf 1117025763931635894) (lf 126456722931776)) (node (lf 106113677910161) (lf 1504246261309063238) (lf 3309875) (lf 106113677910161))) (node (node (lf 110511187370119) (lf 97318524510351) (lf 1117012018962530456) (lf 105562780467216)) (node (lf 3422740499) (lf 35737953558581) (lf 62129722712109) (lf 868387)) (node (lf 10537361555) (lf 127007486189767) (lf 2007261) (lf 133054732320846)) (node (lf 1384611) (lf 7583965261) (lf 3260741) (lf 1384611))) (node (node (lf 11476885643) (lf 62126769446953) (lf 1810637) (lf 105563317338136)) (node (lf 46731190542357) (lf 1531963) (lf 1085497268139327664) (lf 11677810734)) (node (lf 8117288054694580748428) (lf 5973286921) (lf 3211529) (lf 131956831289446)) (node (lf 100617059377319) (lf 16309199059) (lf 3424599) (lf 100617059377319)))) (node (node (node (lf 1204359) (lf 15637815465) (lf 14832803989) (lf 3342701)) (node (lf 113809185431691) (lf 102816619585683) (lf 1612345848116297766) (lf 136349911810076)) (node (lf 100615582834823) (lf 1482909) (lf 16443416757) (lf 12483076154)) (node (lf 35736342732825) (lf 6241755211) (lf 3309861) (lf 35736342732825))) (node (node (lf 10134610055) (lf 11879686315) (lf 66526426882073) (lf 3187075)) (node (lf 82209907429036952849072140) (lf 16443154581) (lf 136905372803241) (lf 11677319203)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 1693419988130267192) (lf 136352327729216)) (node (lf 864779649745649816) (lf 114912858300559) (lf 3506487) (lf 864779649745649816))) (node (node (lf 110512261243017) (lf 96768768688270) (lf 14832722075) (lf 15369109520)) (node (lf 5570453523) (lf 66524279136297) (lf 1080994217999302828) (lf 16241279011)) (node (lf 10671579283) (lf 127008023109831) (lf 3187075) (lf 126458199326806)) (node (lf 1482921) (lf 7583965201) (lf 3211591) (lf 1482921))) (node (node (lf 9887797121271134789642) (lf 132503030849709) (lf 193520221159456) (lf 126454038577176)) (node (lf 1237015) (lf 12550824091) (lf 7852679219) (lf 102266795671606)) (node (lf 1288047087694561294) (lf 13490512009) (lf 3326221) (lf 16241279082)) (node (lf 100617059360903) (lf 16309182611) (lf 3244381) (lf 100617059360903)))) (node (node (node (lf 1335443) (lf 1400875) (lf 1540279456911474758) (lf 3482023)) (node (lf 96217938927759) (lf 8929043885775664726162) (lf 15503777959) (lf 100066161770526)) (node (lf 100615985488007) (lf 175926222979104) (lf 2040023) (lf 131953878499386)) (node (lf 2214797329) (lf 14832738507) (lf 3326247) (lf 2214797329))) (node (node (lf 13355901063) (lf 1941677) (lf 136903762043093) (lf 3383707)) (node (lf 7674638247921714299016) (lf 1396146674501730326) (lf 7315742819) (lf 12482723875)) (node (lf 17044376608787) (lf 125358554317000) (lf 16712114393) (lf 868419)) (node (lf 352291) (lf 114363102445710) (lf 3408193) (lf 352291))) (node (node (lf 5033287691) (lf 35737416622125) (lf 14765605018) (lf 133050571571216)) (node (lf 14161191059) (lf 66524816023577) (lf 1657386792527724592) (lf 102266258800686)) (node (lf 12550627475) (lf 1035945575462789254) (lf 3285391) (lf 136353804124246)) (node (lf 1876149) (lf 114912858284177) (lf 3440975) (lf 1876149))) (node (node (lf 1171471) (lf 132503030849681) (lf 1089997568963535010) (lf 136349643374616)) (node (lf 47832447000599) (lf 12953542829) (lf 134706483585203) (lf 117659958689846)) (node (lf 87971601793166) (lf 15638143177) (lf 3326229) (lf 136355683172466)) (node (lf 8486322024707362447522) (lf 7852433491) (lf 3473761) (lf 8486322024707362447522)))) (node (node (node (lf 4764803079) (lf 102816082665643) (lf 118211661586583) (lf 3309941)) (node (lf 113810124955787) (lf 7852171285) (lf 62129454243913) (lf 113260301500446)) (node (lf 7896026205551422750854) (lf 106115221553312) (lf 1990839) (lf 113262583201856)) (node (lf 88521357631633) (lf 15906513101) (lf 3457327) (lf 88521357631633))) (node (node (lf 9740205152083657170950) (lf 1360113478899417126) (lf 136903762043033) (lf 10939924496)) (node (lf 1204243) (lf 12282388647) (lf 7181459499) (lf 13825761358)) (node (lf 87421711769739) (lf 98530627489893313900199942) (lf 942139) (lf 117661569302606)) (node (lf 1400995) (lf 5436465225) (lf 3522881) (lf 1400995))) (node (node (lf 13624254603) (lf 62125695688721) (lf 6241820701) (lf 10939990040)) (node (lf 12013756563) (lf 136901614280857) (lf 132506990739664) (lf 117659421818926)) (node (lf 51129237069837) (lf 4899528713) (lf 3449251) (lf 16241279077)) (node (lf 56628540203047) (lf 1728595) (lf 3162451) (lf 56628540203047))) (node (node (lf 43433863553039) (lf 132504104607913) (lf 893029) (lf 100066027552796)) (node (lf 47830836371463) (lf 12550774941) (lf 66528306159701) (lf 12214681654)) (node (lf 35736342749213) (lf 58829174317131) (lf 3391773) (lf 35736342749213)) (node (lf 3825606697) (lf 14564368595) (lf 3342691) (lf 3825606697))))) (node (node (node (node (lf 548871) (lf 15637749927) (lf 16443449557) (lf 3539303)) (node (lf 43433863667727) (lf 92487031319405306755432466) (lf 2007269) (lf 10469851164)) (node (lf 87421443301511) (lf 12953428125) (lf 16443662517) (lf 12482797626)) (node (lf 35736342749201) (lf 13893197963) (lf 3522847) (lf 35736342749201))) (node (node (lf 4764917767) (lf 3020251149) (lf 5973401673) (lf 3449251)) (node (lf 113811198828687) (lf 12416622741) (lf 132506789404873) (lf 131951999451166)) (node (lf 6789122479188201341064) (lf 598083) (lf 2039929) (lf 12885770304)) (node (lf 88521223381137) (lf 1504246261309063182) (lf 3326259) (lf 88521223381137))) (node (node (lf 92919001391241) (lf 97318524477583) (lf 1117012018962432152) (lf 9664225296)) (node (lf 5570224147) (lf 66524279136309) (lf 13429720636300764741676) (lf 1335402)) (node (lf 102814874558603) (lf 113812943986823) (lf 1941725) (lf 136353267253326)) (node (lf 1417379) (lf 5436448785) (lf 3293509) (lf 1417379))) (node (node (lf 13624369291) (lf 62126769446929) (lf 1810589) (lf 10201096216)) (node (lf 10182981059645284720658) (lf 3959840795) (lf 1990771) (lf 131953073193006)) (node (lf 1302559) (lf 7047028745) (lf 3227913) (lf 133056342933606)) (node (lf 96218610196615) (lf 14295916691) (lf 3473751) (lf 96218610196615)))) (node (node (node (lf 1335431) (lf 15637881001) (lf 16443416725) (lf 3285391)) (node (lf 87420906365063) (lf 133603213631667) (lf 1612345848116068390) (lf 10603487262)) (node (lf 118207768879239) (lf 1417373) (lf 9150688575524852891828) (lf 15369453626)) (node (lf 2214830105) (lf 6241787981) (lf 3326245) (lf 2214830105))) (node (node (lf 11208351879) (lf 1417387) (lf 8120901717) (lf 3219847)) (node (lf 82209907429036952849072136) (lf 1499191) (lf 132506789159081) (lf 11678277678)) (node (lf 7969822190145161576584) (lf 1679561) (lf 1693419988130136120) (lf 13825065027)) (node (lf 864779649745649808) (lf 114363102478534) (lf 3522871) (lf 864779649745649808))) (node (node (lf 1138699) (lf 96768768655502) (lf 14161633435) (lf 126453501706256)) (node (lf 10134659219) (lf 66524279136281) (lf 1974385) (lf 16241680498)) (node (lf 102815008776331) (lf 118211393151111) (lf 3195139) (lf 14362165334)) (node (lf 1876137) (lf 132505178595533) (lf 3342663) (lf 1876137))) (node (node (lf 86321394720907) (lf 106114751783081) (lf 193519952724000) (lf 10201415704)) (node (lf 17044108140563) (lf 12550758555) (lf 7718199347) (lf 105565330604086)) (node (lf 720663361889681550) (lf 14564335817) (lf 3457297) (lf 16643981418)) (node (lf 127005338427527) (lf 1089988771796639890) (lf 3318163) (lf 127005338427527)))) (node (node (node (lf 89070240874630) (lf 58827026571307) (lf 1540279456911474710) (lf 3506545)) (node (lf 113810124972175) (lf 3825639475) (lf 1044962122311188646) (lf 102265185058846)) (node (lf 118208171532423) (lf 175926222913568) (lf 2039991) (lf 133053390143546)) (node (lf 4362346521) (lf 15906480331) (lf 3244331) (lf 4362346521))) (node (node (lf 13356032135) (lf 15906218125) (lf 119311441764505) (lf 83572547584016)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 7315742795) (lf 12483584058)) (node (lf 17044376608779) (lf 1630279) (lf 16712114361) (lf 16107044931)) (node (lf 417827) (lf 113813011087502) (lf 3440961) (lf 417827))) (node (node (lf 2885902347) (lf 35737416622121) (lf 120960373571738) (lf 136349106503696)) (node (lf 10403111059) (lf 106115288719513) (lf 1657386792259289136) (lf 105564793733166)) (node (lf 12550627467) (lf 1646665) (lf 3293443) (lf 868453)) (node (lf 1026919682631073954) (lf 132505178595473) (lf 3457359) (lf 1026919682631073954))) (node (node (lf 17043571204103) (lf 106114751766673) (lf 133056209641634) (lf 86871887822876)) (node (lf 30238650327059) (lf 12953542813) (lf 16309182643) (lf 12214640694)) (node (lf 87971601760398) (lf 14564270217) (lf 3424537) (lf 87971601760398)) (node (lf 8486322021408760414342) (lf 6241853525) (lf 3490145) (lf 8486322021408760414342)))) (node (node (node (lf 1543626759) (lf 102816082649227) (lf 14430134423) (lf 3342709)) (node (lf 113811198697611) (lf 1482931) (lf 66527500755017) (lf 117658348077086)) (node (lf 1253401) (lf 581699) (lf 1892567) (lf 117660629778496)) (node (lf 106113677910173) (lf 15906611405) (lf 3506479) (lf 106113677910173))) (node (node (lf 84122371432583) (lf 1360113478899417102) (lf 136903762026649) (lf 95667175669776)) (node (lf 1812111379) (lf 12282388631) (lf 7181262891) (lf 14362001443)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 876603) (lf 126457662455886)) (node (lf 1466531) (lf 7583965263) (lf 3547567) (lf 1466531))) (node (node (lf 10403045515) (lf 35737416605713) (lf 6241755165) (lf 95667712540696)) (node (lf 14161240211) (lf 106115288604825) (lf 132506990739632) (lf 11677769774)) (node (lf 10477894764999764770828) (lf 7047094345) (lf 3482023) (lf 16242221170)) (node (lf 56628003266567) (lf 47834460741651) (lf 3277139) (lf 56628003266567))) (node (node (lf 25840603750411) (lf 132503030800529) (lf 958565) (lf 102265050841116)) (node (lf 47832447049751) (lf 1532077) (lf 66528306159669) (lf 131953610063926)) (node (lf 2214846493) (lf 58829174300683) (lf 3359007) (lf 2214846493)) (node (lf 7046897705) (lf 14832804051) (lf 3359079) (lf 7046897705))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416589993) (lf 14564368533) (lf 3309929)) (node (lf 87420906365067) (lf 102816485367955) (lf 57731273252903) (lf 131951865233436)) (node (lf 100615985504407) (lf 1581229) (lf 16712114389) (lf 113262180548666)) (node (lf 2214846481) (lf 113263389532298) (lf 3178789) (lf 2214846481))) (node (node (lf 9597689991) (lf 7315267629) (lf 8120901719) (lf 3506553)) (node (lf 1187857) (lf 1482901) (lf 132506789404841) (lf 133051511095326)) (node (lf 7969714099905612644488) (lf 630851) (lf 66527500640313) (lf 131954281152576)) (node (lf 106113677893785) (lf 1504246261309030414) (lf 3359031) (lf 106113677893785))) (node (node (lf 110511187435657) (lf 792729753094504590) (lf 14832787659) (lf 113259361976336)) (node (lf 3422773267) (lf 35737953558553) (lf 16175177933) (lf 16107044899)) (node (lf 12550643867) (lf 118210990497927) (lf 16376496348) (lf 14362124374)) (node (lf 1482915) (lf 7583965257) (lf 3342661) (lf 1482915))) (node (node (lf 13624500363) (lf 106114751783085) (lf 193520221225040) (lf 113259898847256)) (node (lf 86321931657363) (lf 3959775259) (lf 7852679267) (lf 133052584837166)) (node (lf 1288047087694594070) (lf 14027399367) (lf 3326217) (lf 136354877866086)) (node (lf 127005338443943) (lf 16309215443) (lf 3490135) (lf 127005338443943)))) (node (node (node (lf 1204363) (lf 15637749897) (lf 9003002018649834406036) (lf 3375473)) (node (lf 96216999387271) (lf 133603213598867) (lf 1612345298024710182) (lf 10940039198)) (node (lf 100615985488019) (lf 1581121) (lf 2040051) (lf 126456320278586)) (node (lf 2214830097) (lf 7315628109) (lf 3211559) (lf 2214830097))) (node (node (lf 13355835527) (lf 1450157) (lf 8120901705) (lf 3342715)) (node (lf 114908697059469) (lf 1396146674501828646) (lf 136904835670185) (lf 12214255651)) (node (lf 7969822190145161560200) (lf 1745097) (lf 1693419987324829752) (lf 14362001475)) (node (lf 864779649611399312) (lf 936862535504150670) (lf 3350935) (lf 864779649611399312))) (node (node (lf 1812045835) (lf 96218677297294) (lf 14765670602) (lf 9664544784)) (node (lf 10403094675) (lf 66524816023605) (lf 1657386792527921232) (lf 16644333688)) (node (lf 10671579275) (lf 127007486173319) (lf 3227907) (lf 131955757547606)) (node (lf 1482925) (lf 114912858316945) (lf 3342667) (lf 1482925))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 106994141370980030466244642) (lf 131951596797976)) (node (lf 30238650343447) (lf 102816283967642) (lf 16443662547) (lf 12214362166)) (node (lf 720663361889681550) (lf 15638077641) (lf 3490065) (lf 133057014022256)) (node (lf 127005875298439) (lf 1744981) (lf 3375457) (lf 127005875298439)))) (node (node (node (lf 1105927) (lf 58827026554891) (lf 1540279456911376406) (lf 3539313)) (node (lf 113811198713999) (lf 7852171315) (lf 1908841) (lf 105563719991326)) (node (lf 118209782210711) (lf 1441187618644951072) (lf 1990887) (lf 136351925076026)) (node (lf 4362346513) (lf 13758980237) (lf 3359023) (lf 4362346513))) (node (node (lf 7305658333200028598407) (lf 1433647) (lf 136903762043081) (lf 85771570872336)) (node (lf 7674638256168252850312) (lf 12416639155) (lf 7315742763) (lf 12885426211)) (node (lf 32437673631771) (lf 56630687899719) (lf 1121530463204868280) (lf 16241279043)) (node (lf 811043) (lf 1712209) (lf 3473729) (lf 811043))) (node (node (lf 5033385995) (lf 35737416622097) (lf 14094516378) (lf 85772107743256)) (node (lf 12013723795) (lf 101717107875993) (lf 132507057856721) (lf 11677491246)) (node (lf 6862900449933387776138) (lf 5436416071) (lf 3326211) (lf 1876074)) (node (lf 1368103) (lf 132505178579089) (lf 3490127) (lf 1368103))) (node (node (lf 25840603766799) (lf 132503030833297) (lf 827491) (lf 10940022812)) (node (lf 47830836371475) (lf 1581243) (lf 1099011914909499570) (lf 15369420854)) (node (lf 87421510402190) (lf 8560262142083443769480) (lf 3490073) (lf 87421510402190)) (node (lf 1384489) (lf 7852499029) (lf 3514795) (lf 1384489)))) (node (node (node (lf 2617368583) (lf 837765199746654370) (lf 972895731106496662) (lf 3252619)) (node (lf 96217938911367) (lf 12148170901) (lf 66527500754985) (lf 10604027934)) (node (lf 48929945346057) (lf 614467) (lf 1892535) (lf 12885729344)) (node (lf 88521357598865) (lf 15906480269) (lf 3522863) (lf 88521357598865))) (node (node (lf 92918464454791) (lf 1360113478899384334) (lf 136903761928345) (lf 100065222246416)) (node (lf 3422724115) (lf 828762948696850582) (lf 1941613) (lf 14362632278)) (node (lf 10671595675) (lf 98531217821732469624815622) (lf 207815348928570) (lf 13825294414)) (node (lf 1859747) (lf 5436465169) (lf 3178821) (lf 1859747))) (node (node (lf 11476787339) (lf 62126769446957) (lf 1567303803253391388) (lf 100065759117336)) (node (lf 14161436819) (lf 136901614182553) (lf 132506990543024) (lf 15369355310)) (node (lf 10537361549) (lf 5436416009) (lf 3514795) (lf 16644874360)) (node (lf 88858040197222780681601030) (lf 12470512450370236071954) (lf 3342675) (lf 88858040197222780681601030))) (node (node (lf 43432789794827) (lf 132504104607889) (lf 1876195) (lf 105563585773596)) (node (lf 87421443301523) (lf 1532061) (lf 13724904574675183108148) (lf 133053121708086)) (node (lf 18144022437905) (lf 12175328511995280900106) (lf 3440927) (lf 18144022437905)) (node (lf 7046766601) (lf 16443416787) (lf 3424615) (lf 7046766601))))) (node (node (node (node (lf 1138823) (lf 11879653513) (lf 16443482325) (lf 3244397)) (node (lf 96216999387275) (lf 133603213615283) (lf 1612345848116297798) (lf 133051376877596)) (node (lf 118208171548823) (lf 1581213) (lf 16712114357) (lf 117660227125306)) (node (lf 4362346527) (lf 1679437) (lf 3260709) (lf 4362346527))) (node (node (lf 13355786375) (lf 7315234829) (lf 5973401625) (lf 3539321)) (node (lf 82208726765350394861289480) (lf 2007221) (lf 136905372803273) (lf 136350046027806)) (node (lf 7969822190145161576596) (lf 696397) (lf 1693419988130267224) (lf 133053792796736)) (node (lf 106113677861009) (lf 1504245711217672206) (lf 3424567) (lf 106113677861009))) (node (node (lf 110512261177481) (lf 96768768688294) (lf 14832787611) (lf 117657408552976)) (node (lf 5570256915) (lf 66524816023607) (lf 16175177901) (lf 16107462768)) (node (lf 102815008776339) (lf 127007083520135) (lf 3162371) (lf 15369683030)) (node (lf 1417385) (lf 5436416017) (lf 3162439) (lf 1417385))) (node (node (lf 24740957888523) (lf 97318524526737) (lf 193520221224992) (lf 117657945423896)) (node (lf 954862087519248530) (lf 12550824107) (lf 7852679251) (lf 136351119769646)) (node (lf 1288047087694594062) (lf 14564270279) (lf 3244301) (lf 16107044970)) (node (lf 100616656707719) (lf 14430134419) (lf 3539287) (lf 100616656707719)))) (node (node (node (lf 1335435) (lf 8560118009301034123400) (lf 1761367) (lf 3457393)) (node (lf 113809185431687) (lf 6863008549520194945170) (lf 128108608413863) (lf 95668115193886)) (node (lf 118208171532435) (lf 175926222979120) (lf 2040039) (lf 12483117114)) (node (lf 4362346525) (lf 14027432139) (lf 3309863) (lf 4362346525))) (node (node (lf 11208417415) (lf 15906250925) (lf 8120901657) (lf 3416479)) (node (lf 7674566190327676371080) (lf 1396146674501828630) (lf 9150634525732254580904) (lf 12215148598)) (node (lf 1269787) (lf 1745101) (lf 16712114409) (lf 15435874371)) (node (lf 319523) (lf 114363102478478) (lf 3375425) (lf 319523))) (node (node (lf 1812062219) (lf 1450033) (lf 14765670554) (lf 131951059927056)) (node (lf 12013707411) (lf 66524816023593) (lf 1657386792527921200) (lf 100067235512366)) (node (lf 12550660251) (lf 963883583378350214) (lf 3260675) (lf 133055269191766)) (node (lf 1876141) (lf 132505178595529) (lf 3359055) (lf 1876141))) (node (node (lf 918828892453707914) (lf 132503030849705) (lf 126459139874978) (lf 133051108442136)) (node (lf 47830836387863) (lf 12953542837) (lf 16443662515) (lf 113261912113206)) (node (lf 87971601793174) (lf 14027399305) (lf 3522833) (lf 136355548954736)) (node (lf 6715398561535624495238) (lf 6241820755) (lf 3440993) (lf 6715398561535624495238)))) (node (node (node (lf 2617319431) (lf 90068884532266470469812234) (lf 1540278906820018198) (lf 3277173)) (node (lf 96217938911371) (lf 7852204085) (lf 66528037642343) (lf 10603749406)) (node (lf 7896026202252887867526) (lf 12953460897) (lf 1990871) (lf 12885450816)) (node (lf 88521357631641) (lf 14832771277) (lf 3440943) (lf 88521357631641))) (node (node (lf 1122313) (lf 26941189316623) (lf 119311441666201) (lf 86871082516496)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 7181459531) (lf 12886237248)) (node (lf 87421711769747) (lf 56630687948871) (lf 942187) (lf 16643981379)) (node (lf 1368227) (lf 5436465229) (lf 3506497) (lf 1368227))) (node (node (lf 11476770955) (lf 62126769446959) (lf 1810525) (lf 86871619387416)) (node (lf 14161207443) (lf 106115288703129) (lf 132507057660081) (lf 113261375242286)) (node (lf 51129237069845) (lf 7047028807) (lf 3350935) (lf 16107044965)) (node (lf 56628003282983) (lf 132505178546321) (lf 3539279) (lf 56628003282983))) (node (node (lf 43432789811215) (lf 106114751733905) (lf 860261) (lf 95667980976156)) (node (lf 30238650327047) (lf 1532085) (lf 2007157) (lf 126456051843126)) (node (lf 1318945) (lf 1663051) (lf 3522841) (lf 1318945)) (node (lf 2751782921) (lf 7852433429) (lf 3539297) (lf 2751782921)))) (node (node (node (lf 4764852231) (lf 783720904639398026) (lf 1777753) (lf 3375481)) (node (lf 113810124955783) (lf 16443154611) (lf 66528037642313) (lf 126454441230366)) (node (lf 84628054252200188107210772) (lf 680003) (lf 1761463) (lf 15369502784)) (node (lf 106113677910169) (lf 1695823) (lf 3277107) (lf 106113677910169))) (node (node (lf 92919001325703) (lf 1360112928808026126) (lf 1117012018962530504) (lf 102264245534736)) (node (lf 1812127763) (lf 1515577) (lf 62129722712141) (lf 15436374118)) (node (lf 102814874558611) (lf 118211393167559) (lf 2007277) (lf 131955220676686)) (node (lf 10773348927599370633250) (lf 62127843434513) (lf 3227973) (lf 10773348927599370633250))) (node (node (lf 13624270987) (lf 35737416572945) (lf 1810645) (lf 102264782405656)) (node (lf 29139004497941) (lf 9150449853405433594024) (lf 132506722107568) (lf 126455514972206)) (node (lf 14832345237) (lf 7047159881) (lf 3547567) (lf 15435907174)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 3359063) (lf 88859811084653856798556166))) (node (node (lf 25840603750407) (lf 8855301943827497320616) (lf 1908965) (lf 117658213859356)) (node (lf 100615582834835) (lf 12953493661) (lf 16712114419) (lf 136351656640566)) (node (lf 35736342749209) (lf 13893214411) (lf 3473695) (lf 35736342749209)) (node (lf 11879653543) (lf 14295916693) (lf 3457383) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4a3b9c4790985 0x19023bac25904c6 0x1dd63ba863b04ae 0x121a3bbc3bb0741) (w 0x12223bcc31b0642 0xcc23bdc1af036a 0xd941d7477d86d6 0x1d411d477f8766)) (q (w 0x17ee31885fa8f03 0x16bc2bdc6310af5 0x16ba3c2c1650f07 0x157c2dc47878c62) (w 0x16da3c4c3150b73 0x1e2e2c083150aba 0x16cc3c6c6230c41 0xc543c8c5290f1f))) (q (q (w 0x10de21b83308f27 0x17ba3cac6310b29 0x11ac310c6210c46 0x11aa3ccc52b0f2f) (w 0x125c293479b830e 0x1e7e2bd85ec8f3b 0x18c430f47a182d2 0x1e962fd861e8f47)) (q (w 0x6fc2e185eb0b11 0x188c2d947a78652 0x17fe2ad85fe8f53 0x16922cac7870b29) (w 0xf9422647a38f46 0xec41c7877c8f57 0x1ebe318860c8f5b 0xf361e683d10661)))) (q (q (q (w 0x181a2c1c55f0b05 0xca426185bf0c3a 0x15b62fa856c8987 0x76411c46078c26) (w 0x1ece12b83148f63 0x1ed62cc86110afd 0xeca3dbc10302e5 0x16c22847ad8f5a)) (q (w 0x11ac29284d28f73 0x16bc2f6860d062a 0x6ec14680128a4b 0x45608a81748f77) (w 0x59a3dec2c70559 0x16bc18847bf8f6a 0x60407681688f83 0xc4c3c181688f87))) (q (q (w 0x1f1e05181708f8b 0x4b23e4c6bd0025 0x17d42f947cb857e 0x11a43e7c5b70f9b) (w 0x174e30885d28fa3 0x166c2eac5f50ba9 0x15662ac85a68fa7 0xc4a3eac79f08d1)) (q (w 0x1adc00947d78fa2 0x1ace35980128d6f 0x11423ecc1370272 0x10da3edc46106fe) (w 0x1f3c18944338866 0x16662ad8598886f 0x16923eec5b5047a 0x1e3c29545a58c62))))) (q (q (q (q (w 0x1f862d285ae8fbf 0x15742d447e38562 0x1f9e2c082b10fcb 0x1fa624084830a89) (w 0x15f42f0c6230bc1 0x177a3f6c4150fd7 0x1fc630f87ef8c62 0x18523f9c5590af9)) (q (w 0xaca3fac4d30abe 0x4a3f2c5810fca 0x157c2ce47f78d5e 0x1fe62f085d08abf) (w 0x1c6c37882c70ea1 0x1ff623083308ff7 0x1bc43ffc4250dfd 0x200e3f785ec9003))) (q (q (w 0x177a2aec55d0b01 0x2640b845818f0e 0x1e1e0a580128bbf 0x161c14185510b3d) (w 0x1d1c35e81d28aa3 0x167e2de83288b0f 0x155e0df85570b15 0x5c22c5c38308a1)) (q (w 0x3f40b74805812e 0x1e1a404c147100f 0x1e542f646bd8d7a 0x20240094787847a) (w 0x5d2357c6e90d5e 0x26435b480b829e 0x28c0ba480d8e32 0x20463ee8312901f)))) (q (q (q (w 0x17b4318c6310b9d 0x20562e9857e9027 0x39a40bc5ff0bc5 0x57e152840902be) (w 0x1132204c7ed02d1 0x1e2c0b448198706 0x1aae35580129037 0x39a35cc6b90025)) (q (w 0x86c124429d853a 0x8f43da8168903b 0x136c1b684ae903f 0xdc426f482189ba) (w 0x156c307437186d6 0x1b6421286e69047 0x209e1a683b0904b 0xe12414c2550629))) (q (q (w 0x20ae22784550722 0xd2c01a482d8146 0x20c61ef8330905f 0x1d8a419c3b50761) (w 0x1d3a41ac51b0a2e 0x20de41a87490a2a 0x161441cc6290a8d 0x85441dc1bf000a)) (q (w 0x1254294483d8426 0x2106217852a907f 0xc4a202c40501cd 0x14443a748438b5e) (w 0x145c3a848458a1a 0x21264228771108f 0x212e37885190e9d 0x212c28f85170df9)))))) (q (q (q (q (q (w 0x8ec2ca83129097 0x15242a38004909b 0x15261b283508a8f 0x213e09e819b02e1) (w 0x14b2428c0310761 0xeba3d1c2b10f46 0x8822a4c3b30a92 0x214e126824b0452)) (q (w 0x214c0db81b90499 0xb14163867090a7 0x7c60db81f090ab 0x215e36782c70da5) (w 0xcc242cc14f089d 0xb2c295485b879e 0x2106165884090bb 0x1ef242fc1d90919))) (q (q (w 0x218e18a88618fc2 0x173a432c4970a59 0x156c2da45cf8f5e 0x1ebe27b85448ab7) (w 0x20be0ff8207105d 0x1a522adc55b0c1d 0x1474238460f858e 0x117c3fe44718a32)) (q (w 0x5ba433c44d0ffb 0x1f84157486981ae 0x1072436c31110d7 0x1eba437c4330202) (w 0x8ac10f47af897a 0x21ce0a8844e90e3 0x92243ac2a70a89 0x922115c22b045a)))) (q (q (q (w 0x184126487783fe 0x1514153850a90f3 0x5d420d845490f7 0x21f61fe83ea8837) (w 0x6b243fc3cf0761 0x135c264488187a2 0x2216136824a9107 0xc42443c4a309b1)) (q (w 0xbb22d3c5a70f52 0x18a42ec47a9829e 0x121a444c5bd0bb3 0x28c355488b892a) (w 0x27c3db488d813e 0x1b8c12a864e8f6f 0x1ca2447c23504ae 0xf9422a48918596))) (q (q (w 0x17f631185fc87cb 0xcc21a4c3490765 0xcfc1d548938802 0x1c6404f880c912b) (w 0x225e0a48174901b 0x136426e8209095d 0x2266214852a895f 0x167244dc28105d9)) (q (w 0x1964009459d8fea 0x1441c85bc8cb3 0xa6c14745bd8652 0x7060e080128feb) (w 0xbb241cc08502e1 0x11f4237489d8516 0x72c023833088df 0x228621b8466913f))))) (q (q (q (q (w 0x184a451c3c908d5 0x1f8418a48a58bea 0x15440df48a7855e 0x104a2a8c29509d2) (w 0x119a454c1650fd6 0xe4422748ab8f3e 0x3bc0b2439188aa 0x11340318384915b)) (q (w 0x1fcc0b448af889e 0x1f7c18848b1855e 0x22d613c84da9167 0x200e20a880308d5) (w 0x5923cfc79f08d5 0x1e5c29648b7826a 0x9323cbc497085e 0x16c1d7487790ee))) (q (q (w 0x6740b948b980c6 0x17ce45285f29177 0x126624c83c50999 0x5aa452c13d02e1) (w 0xe820b5c085033a 0xaba45ec46b1026 0x1fac0b447f38fe6 0x1e7c0b248bf8826)) (q (w 0x23061dd84cc8f3f 0x1fb607d87ed02c9 0x19da461c3b908d5 0x171419448c582f6) (w 0x51446281648b8b 0x64c40148c5825e 0x17d42f248c781e2 0x232617a86d08bcb)))) (q (q (q (w 0xeaa2d5c5bb0b55 0x1192465c3af005a 0xc62466c4cd0be6 0x82e13c84df0416) (w 0x233e1d588cb06a1 0x1862468c0fb02c9 0xca427e85c30bd6 0x235624b848691a7)) (q (w 0x235e2f785e10825 0x15122dfc5bf0651 0x170c19448d989fe 0x130e11284c28b87) (w 0x11a246dc8570621 0xca246ec3a31026 0x1152444c3dd1112 0x3ec15748df82a6))) (q (q (w 0x236e46d86d291c3 0xc42471c45f0a89 0x215a472c52d0f1e 0x3540b748c99192) (w 0x1dde19b877691cf 0xc52474c3330749 0x33c14e48eb858a 0x11be0de846e853b)) (q (w 0x142a0f7c1b703dd 0x6f4239450b8906 0xa460dd829088e7 0x88210ec1b90439) (w 0x6e410f42218372 0x7ce0db81f2843f 0x1322147c1bb051d 0x26444644c98902))))))) (q (q (q (q (q (q (w 0x6f60de8470911b 0x13f2238c4770941 0xc6c19e44a188f6 0xdf618e837c867b) (w 0xa0a10bc1b1042d 0x6bc0ee42838366 0xf7618f83dc83bb 0xcea0efc1af03bd)) (q (w 0xc6c19c433b8636 0x6d60da846c8673 0x1fd2236c4811105 0x11ec2a844fd8376) (w 0x1fd60d8883c8aa3 0x231a41ec1b910e1 0x154c0024871884e 0x15562aa80048aa7))) (q (q (w 0x122a5c54b0009 0x153c002454d8a9a 0x153e2c281be800b 0xca20dfc589037d) (w 0x18b429e43298b82 0x15e631785788a7b 0x15aa2b9c6230ae5 0x17d42ba456b8c22)) (q (w 0x15be2dd856e8aeb 0x171a2bbc5bb0aed 0x18ac2a545858c52 0x158e30e85628a97) (w 0x16fa2a6c61d0a99 0x182c00245898c3a 0xca63058328800b 0x170a2a9c5eb0aa5)))) (q (q (q (w 0x16b42b245bb8bd6 0x15a62d685688acb 0x16422b8c5ad0ae1 0x16b42d145918b5a) (w 0x15562d685548b47 0x4a0dbc1b70025 0x6e400941c5838a 0x6ee0dd80128373)) (q (w 0x4a0e1c1c30025 0x1afc00945ad8d1a 0x170636580128b7f 0x4a2e1c6c70025) (w 0x1b3400945c78cea 0x17d636180128bd7 0x74a009c6390025 0x3c0e9400b8016))) (q (q (w 0x4600881d2801f 0x6d623a83210369 0x11b20e9c47d08e5 0x6cc2a8446d8732) (w 0x3c00581ba88e7 0x126c24e87a688eb 0x127601481168937 0x36c2a8c83d05d9)) (q (w 0x16e4189460b801a 0x16862a985a08c23 0x187629587f10825 0x12ba311c37f119d) (w 0x20540b34629898a 0x1322316c3a70c57 0x17410f462f8462 0x19d612783128c73))))) (q (q (q (q (w 0x1a3618a878f0a59 0x3c008800b0d55 0x18ae31583a28d7f 0x113a361c077077e) (w 0x3bc45446c787b2 0x1876078861c8d97 0x6da366c0f10825 0xb2c30e478f8056)) (q (w 0x1e9e2dc83108c3b 0x22c0b947f18bce 0x231e0a784509107 0x112c45c88cb0d55) (w 0x23be074817291db 0x1414317c62f0a89 0x23ce097844e91e3 0x23d61bb812f08a1))) (q (q (w 0x113247bc5050a89 0x134a47cc3d906ee 0x142a2adc3150ab6 0x23f62a288fb854e) (w 0x23fe0c383070da5 0x22d435fc6dd0d7d 0xc6416d86be916b 0x16e42eb49018602)) (q (w 0xc1c33b49038622 0x64c0c589058da6 0x5ec47f8676920f 0xb6c16b86be91ff) (w 0x13741b684da9213 0x14b414b84a09217 0xe241d0490d8a4e 0x6c2aa43898716)))) (q (q (q (w 0x6e1d283a100a2 0x104420a80c307b9 0x18ec13e8900921f 0x5dc0c7818d0da6) (w 0x1772480c9070cb6 0x105406183dd0036 0xe4c1c240c38822 0x22c06b86aa8bbb)) (q (w 0x113c228816f00be 0x9dc35f490782e2 0x244618283190602 0x63c0c686d30c76) (w 0x17a422e491382ee 0x1441be445d8b12 0x196a028c3a50742 0x62c48986d31212))) (q (q (w 0xe34261437d831e 0x130e24b84cd09a6 0x228436983011169 0x119a2c4c24f045a) (w 0x23f22f4c3110f9e 0x6c2e647cf888e 0xa7c285405180a2 0x1b9429b86e0853f)) (q (w 0x151427885508b9b 0x22d61c2844b0726 0x1a3c0bd88ab11a1 0x119a484c12f029e) (w 0x14542e648d791ae 0x245629d86e09227 0x1fb436749178da2 0x19dc347817b0a32)))))) (q (q (q (q (q (w 0x113c0978145029e 0x244c48b86df066e 0x245e36c88250b9a 0x30c20883f10f39) (w 0x17bc31887ef0f1a 0xcdc1dd84650bda 0x246e18086be9233 0x2404255858909b5)) (q (w 0xa1c2a182fb0d7e 0x11541c2806505da 0x19dc48a86d11212 0x1b3c3fe846108c6) (w 0x1b8c1cf86dd0a32 0x1b7c48b84571232 0x20942e684e31226 0x1b5435486e70db2))) (q (q (w 0x215c48083108b13 0xbf417a86770da6 0x22d4032889d05f6 0x11441bb87770dc6) (w 0x174c2f385b9073e 0x1f42de46bf8bc6 0x59c1c484590772 0x5ec07a846708d6)) (q (w 0x19dc3478015118a 0x54c0a2814f0d56 0x14ec36886bf025e 0x1aa436a86db0dc2) (w 0x174c2f3858307d2 0x10442f085ef0bc6 0xe2636f833707b2 0x12be25784ab09b1)))) (q (q (q (w 0x16242e683890dcd 0xe2636c8913104a 0x245448082fb0da1 0x119c37184630cee) (w 0x17bc1c484571232 0x16241ec84110bc2 0x138c48986df066e 0x1b9c35486d50b9a)) (q (w 0xa421c4c8250db2 0x16f617685898536 0xe2435fc5170b99 0x1dcc193890c8713) (w 0xa5c2ab86090c36 0x1e74296822503f2 0x17bc411878d09a6 0x125c23288cd0be2))) (q (q (w 0x8963ea816483f3 0x243214bc281055d 0x1e4418846098f1a 0x114406d83ea8ee7) (w 0x22d619b84108fab 0x182a462c3d90821 0x23361f5860b81ba 0x36c480c38508a1)) (q (w 0x242645783eb001a 0x4ac09680cb01cd 0x4b615f83108197 0x241e09e8199120d) (w 0x1b4a48ac4c50a89 0xdf61be818f060a 0x10c621a84310661 0x10d621e843b0661))))) (q (q (q (q (w 0x1df221ec8f311a1 0x11323bec401072e 0x4740b447d58faa 0x50422748f38156) (w 0xe5e1cb83308283 0xe261c4850d0b99 0x245e049819902e1 0x18ec09e809302e1)) (q (w 0x62c0c8868f0cee 0x1f5248cc1770302 0x224355491d86fe 0x109c36646ab811e) (w 0x23c647883308d9b 0xcc248ec32f1239 0x4a247bc7fd11ee 0x9e1a88031004e))) (q (q (w 0x241a48fc2eb08a1 0x3f4446492188c6 0x1044011833a911b 0x36c47640238826) (w 0x1886310846691db 0x82c48dc3051235 0x24460d389109247 0x246e48882db1235)) (q (w 0x249612e82610aad 0x215a493c0fb02d1 0x502488c2bf1222 0x1a3c0bd867708c6) (w 0x1aae355809307d2 0x1a3a494c0d9089d 0x5dc074817311fe 0xfa40a8845491ff)))) (q (q (q (w 0x24b61c984d89257 0x225242dc3cb10b5 0xcbc21f4895879e 0xa34176492f8656) (w 0xb2c488865a9263 0xccc20a49118d9e 0x119c35583b111fe 0x187c31287ef0f9a)) (q (w 0xf2431d89110a5a 0x14641c486d7076a 0x125c28b88250db2 0x1b9c28a86df0dc6) (w 0x232429646ab8a1a 0x11942f7878d0a76 0x1b8c24b86ab03f2 0x146427186a90db6))) (q (q (w 0x145c41285150dbe 0x113a0fcc50d0dce 0xf8427a86a985d2 0xf2c31146ab8a02) (w 0x1b6e3fe86ab0662 0x16e436882f511b5 0x146423385f70a76 0x14343738517104a)) (q (w 0x63448246df8dc2 0x248433b46e3832a 0x1b4c0c3818f0d1e 0x1b8c31d83d31246) (w 0x17340fc86df02ee 0x18620fcc3890dae 0x17cc23546df8b76 0x11aa266c4cd0dc7)))))))) (q (q (q (q (q (q (q (w 0xccc41948c9884a 0x105423580711067 0x160c3f787cd02d2 0x236e313861f0c4a) (w 0x50247fc3e3089d 0x131447e414187d2 0x7fc0f74905865e 0x1f6c476844c83df)) (q (w 0x13f2488c39906fe 0x113c27a80d905d2 0x248e29d86d09243 0x11441c1821f05da) (w 0x146449084f311da 0x8c41c486d70dc2 0x1b6c49148ed8a8a 0x244426488ed079e))) (q (q (w 0x115c36e85450462 0x11bc1c486d703f2 0x244c35f85cd0dc2 0x1b7607d88da8db7) (w 0x1b7429582f510ad 0x14ec368814f0d1e 0x146427686cf089e 0xe2436b81f908ae)) (q (w 0x13dc35f86d90dc2 0x173436d84ff0dce 0x228c2f984d28d9f 0x143441245f38792) (w 0x17362e686bf0d9e 0x4f4427888d02dd 0x6540c286d30d1e 0x1afe48c865b02ee)))) (q (q (q (w 0x1a3c0c3891b0da5 0x1b5c48c865b120e 0x17341be86770712 0x18ea0fcc1f908ae) (w 0xdf433b81f90d7e 0x7e62e683890dae 0x5ca086c10d02dd 0x35c0db437d8126)) (q (w 0x12c40da4389805e 0x4dc3fb41b589ca 0x173616886fe89cb 0x19e2272c13909c9) (w 0xb442f4463b831a 0x94c0df465b885e 0x53c22a41bf84a2 0x19de14d82ec84a7))) (q (q (w 0x1bd4008800f0fed 0xac12181ee8d1f 0x90e005868e83df 0xeca347c1ab0245) (w 0x7cc12646bf8136 0xcc12646cf90ee 0x114406d844c8da3 0x102607784088daf)) (q (w 0x1b6e20083f9089d 0x119a36ec0a30761 0x13d429046e188ae 0x204c1d146e788de) (w 0x11041968442904b 0x110e36f890c8883 0xc62121c6f50485 0x213e13b86df85b6))))) (q (q (q (q (w 0x1a3242bc0950495 0x7ca346c257092e 0x1e94245488d8922 0x80c0f947a58a5a) (w 0x23c04487f691b7 0x6860d0831891db 0x90a483c1e5048d 0xcc2486c2d705b6)) (q (w 0x142a1a0c7db0682 0x1282488c4ed07fa 0x19ca489c2950c32 0x1ff42274919831a) (w 0x24861e783aa9237 0x248e0e382691041 0x225a2cec59d0479 0x1f8c18a4897821e))) (q (q (w 0x24ce06a81ba8fc7 0x115422883fb072d 0x184429439786ca 0x86c2de4853849a) (w 0x6e40db824c926b 0x1f8e16287e2926f 0xeba087c10f02dd 0x5c21cbc3b3072e)) (q (w 0x75c41d4939829a 0x95c47541db83b6 0x16562ca82389077 0x23ae2d785a50559) (w 0x24ee0a480d702e9 0x24f609e846308a1 0x237c1f583fb08a1 0x1c0068116927f)))) (q (q (q (w 0x21fe1a1887e9283 0x250e19883e11235 0x13621a8c36706a1 0x20c31b4367894e) (w 0x1d4322494580f2 0xe924a2c9450d32 0xeec2664947866e 0xeec412846a899b)) (q (w 0x252607d8412904b 0x252e34a81850c81 0x22c24a6c0ed1035 0x240c3bb494f81f6) (w 0x1a8c34f86990d2a 0xeec1d149038d36 0x1d8419b83a692a3 0x2c2e049538e7e))) (q (q (w 0x11d24aac75b001e 0x1aca132c26b04ca 0x255e385800f0016 0x2566081809d02e5) (w 0x91a4adc149100d 0x3c00581b9036e 0x91c02d878e92bb 0x444ab478f8492)) (q (w 0x2576008895c92af 0x4435b495f85f6 0x86410d800b12c3 0x3c4b049638e3e) (w 0x1ada4b0c71f0016 0x51c0ba4965813a 0x25c4b2496781fa 0x25a6310852a92cb)))))) (q (q (q (q (q (w 0x25ae0a3814b0d6d 0x1c6a1a6c34d0069 0x145c4b6c721066e 0x804123496f8a2a) (w 0x6744414971840a 0x204e409846a92e7 0x248a4bac2310a89 0xf2439f4923898e)) (q (w 0xf243cb4977877a 0x18c41d149798322 0x43e09b810e92f7 0x27404880970025) (w 0x1934133847492fb 0x2740ba497f8eaa 0x225a4c1c1131303 0x260c0dc83e7105a))) (q (q (w 0xbb2416c21b029e 0xcdc37748978522 0x4ac20281229307 0x92a202c103007e) (w 0x145437349858402 0x34434882a8dcf 0x78c046824490d3 0xbc125498784da)) (q (w 0x5c01c49898052 0xeec234401786c2 0x92c02e82209317 0x81410081c712e2) (w 0x133e24b84ce931b 0x1fe41d0498f84ae 0x10dc23547f98822 0xd8400c80389323)))) (q (q (q (w 0xef4055846b074a 0x55603181548033 0x1a8428685370d49 0x1a9429b86a09327) (w 0x265e29c86a4932b 0xcc24ccc4d50a89 0x93c3c4499b87ae 0x267e0a2844e933b)) (q (w 0x18723e9c7d30479 0x147c333461d8852 0x10a432e49a18cba 0x109c33849a38dfe) (w 0x10bc33349a5884a 0x19aa4d3c9a50ea2 0x109c33749a9884e 0x92c02e82469357))) (q (q (w 0x824101824a935b 0x26be04b881c8407 0x26c60c381950c6d 0x26ce37d83bb0ddd) (w 0x90a4dac05900dd 0x1bba139c27304ee 0x118c33c49b78106 0x3f408187f69373)) (q (w 0x6f623e81bc9377 0x2432117c22f08d9 0x26c44a542d385a6 0x11f60d3884e88db) (w 0x5a427c0331119 0x4144dd401783ee 0x223628088e283ef 0x244a23ac01108e9))))) (q (q (q (q (w 0xf3c1b348e389d2 0x244e0818972921b 0x1012491c1cf1245 0x52443444058392) (w 0x188e195862290d3 0x76a355c45f0d55 0x11dc24d41db835e 0x24d600689348937)) (q (w 0x196a202c0090809 0x1e41d2465b8326 0xa7a4a5c337077a 0x1c2c4ab429f89de) (w 0x255e01781728e17 0x151a4b9c457089d 0x123c46d49b186f6 0x120426d448f8066))) (q (q (w 0x4dc08648db88fe 0x26f603285489377 0x5ba4dfc18b0cf9 0x27c43f49c1820a) (w 0x271605088509387 0x271e3b184970ee1 0x27263af84970ed5 0x17aa4e5c011126d)) (q (w 0x1d74005800f0022 0x24b61c7892c939b 0x2c21cec39d00dd 0x181c05549cf812a) (w 0x274600881b68c0f 0x15524d1c9a30de1 0x11424e9c1330262 0x79c15e49d5828a)))) (q (q (q (w 0x25ce1ec897293af 0x1a624ecc1510f1d 0xcdc06149db866e 0x10a407887a28187) (w 0x1f7418747a38596 0x3c00585f493bb 0x6e24efc7550022 0x1bba4f0c0110016)) (q (w 0x1cf239dc73b03b2 0x277a4f1c7050a76 0x1c4a4f2c70b0a76 0x14e43b447138a6e) (w 0x1c4c38749e78a76 0x143417a871393ce 0x27a603c874093cf 0x27ae29c85370e1d))) (q (q (w 0x27b607d80ed0ccd 0x27be0c6818b0c65 0x27b432e80ef0de1 0x2556008895493db) (w 0x27c637f81d90ec9 0xe9a4f9c3d309bd 0x3ec15849f58106 0x27e6014816e93ef)) (q (w 0xc424fdc2570625 0x6e24fec2c502fe 0x207a080c1010216 0x168c30d49ff8106) (w 0x223c3ba87248b47 0xb14435883a8c37 0x20ee0f1824a8eeb 0x21ae133826d0b0d))))))) (q (q (q (q (q (q (w 0x201a447c42d1185 0x3a40b24807826e 0x28061f488729187 0x5c2501c08f104d) (w 0x21c40e4a058122 0x281e04d8248903b 0x20e2504c85b1195 0x2841cb4a0b8272)) (q (w 0x9bc1348586941b 0x284628687fa941f 0x1ff2509c0f70a8d 0x12a429a490b9216) (w 0x67c36f4a1585ba 0x285e286874e8dbf 0x13741b8839b0661 0xe6e3c6883e86e3))) (q (q (w 0x216a41fc0f31425 0x185c2504a138a0a 0x1c1c29d874a8c2f 0x1fc03d85529433) (w 0x28764f6869a9437 0x8ea1b8c40106e1 0xf544cd4a1f8f6a 0x1c1c29c884a87ab)) (q (w 0x28861eb84de9337 0xc42511c87d0a89 0xb1c33c4a25858e 0x16862d08282944f) (w 0x8fa3d0c7a108d5 0x2c23dac1690f6a 0x1d440f4a29876a 0x2a41ae80389457)))) (q (q (q (w 0xc7c20b40a7814e 0x3142d0435d8636 0x231422940c58366 0x22f42f683770fde) (w 0x1fcc46841b388d6 0x26c43b445381f6 0x1fce03a87c48b43 0x2c2516c2c1037d)) (q (w 0xcdc42f4a2f808a 0x28c63f7894890bf 0x1fca519c0a10499 0xc5c12447f384aa) (w 0x19141dd864e862f 0x3c4436497792ee 0x9ec26f4a35858a 0x92251bc3d30952))) (q (q (w 0x1a42133c21904ce 0x173432e49b7936e 0x224433045cd90aa 0x3c432b485590aa) (w 0x5a2448c40f13da 0x28ee0778a398106 0x274a4f0c00f13c1 0xb740944a3d80fe)) (q (w 0x9ec23a4a3f8086 0xa540624a4184ea 0x1cf429b87409487 0x291e29b85c0948b) (w 0x14dc4aac75b12a9 0x2642525c9df1493 0x18f24c8c2570776 0x954526c653058e))))) (q (q (q (q (w 0x1d9a527c3130622 0x14dc3934a518a6e 0x170429b85f494a7 0x1d5629b875494ab) (w 0x295e3b185370ebd 0x102c0734a59866e 0x11642e240cd819a 0x115c2344a5b88b6)) (q (w 0x297e29b874a94bb 0x1f4e0ec87d3128d 0x298621282c70bd1 0x11de23d84770a4d) (w 0x27da23dc5630acd 0x7b41a645638fc2 0xd3601d8109011e 0xc422b3c2f7001d))) (q (q (w 0x1f3437047e1945a 0x63c0ca86348dc3 0x298e07f85ac945b 0x299631887ef0185) (w 0x299e16384250a59 0x1d0a513ca270d11 0x17a2534c6ef058e 0x63c2f44a6b884a)) (q (w 0x5ae09c816a8bd3 0x19f2536c2810565 0x294c3914a6f82f6 0x29c60a186b694a7) (w 0x19ea539c22913c1 0x297c3a74a7582f6 0xc1418089e494ef 0x1c5429d876a94f3)))) (q (q (q (w 0x1a8429d869294f7 0x5ec0c2863494fb 0x1ba429d86f894ff 0x29fc48c86369503) (w 0x29fe0bd88b69233 0x2a0e52d85650031 0x2a160c381810cc1 0x2a1e0c381930cad)) (q (w 0x1c42544c53b0cbd 0x125c2f94a8b8a76 0x160c2b788f2951b 0x1c0429d872291e7) (w 0x19540c88634951f 0x41ee463593de 0x27be1e986508003 0x1022548ca8b0ecd))) (q (q (w 0x14643894a93866e 0x2a4e0418a92952b 0x1d7a54bc2f51529 0x114254cc70d0a76) (w 0xeec3d04a9b8726 0xef44bd47a18106 0x2c4e8497b8bda 0x147c4cd49d1801e)) (q (w 0x14644cb499b8556 0x14ec34149978d26 0x204e2128812953b 0x8ea2f9c2590be5) (w 0xffc09447bf8f7e 0x26a64d4874a953f 0x220a49cc0851271 0x5240864aa18222)))))) (q (q (q (q (q (w 0x27a64f486509547 0x332119c2330739 0x8d430d40cd8552 0xe7615588908553) (w 0x282a30dc2f514f1 0x236c41048918332 0x1fce0c187f29043 0x110a0bec17d11e5)) (q (w 0x236c1b8444388ee 0x23ce1de83a286e3 0x2402505c05f127d 0x20ac1f583fb065e) (w 0x8a6114863894f3 0x251a552c2591519 0x1a7a2e7c4d30b9e 0x2a2433549db93b6))) (q (q (w 0x2a9e19b87429513 0x2aa617882ef1399 0x19aa1aec35d0e59 0x1c1a555c74b0852) (w 0x10a43344707884a 0x11c0584aad8e92 0x14e428c8954808f 0xeec401470b8e16)) (q (w 0x2ac63828aaf866e 0x2ac429d8aaf0e79 0x1c1e3838714955f 0x228a558c26b0631) (w 0x7844d64ab3830a 0x2ade168868c956b 0x2a165428a870d29 0x43255cc1910c81)))) (q (q (q (w 0x6544be4abb828e 0x64c32c497d92ca 0x5c40a5896b157b 0x2aec542817712fa) (w 0x197a55dc177150a 0x5ca32fc7010326 0x25f60bb810512fa 0x25f255fc19d1011)) (q (w 0x22ea404c1771012 0xbec2b34ac18122 0xbb417b89628acf 0x2b164048aba9587) (w 0x2b1e10d815305d9 0x1542564c51914a5 0x2b2e006828902a2 0x5ec33e813f14e1))) (q (q (w 0x2b224b5c96b0d2a 0x14dc3354a71952e 0x1a341688ac98cde 0x29c40fc851914ae) (w 0xcfc3ed8330959b 0x109421789a0959f 0x19524d0c2ab159a 0x26840c7819305fa)) (q (w 0x84442649a194e2 0xcdc45e4acd85da 0xe0c53b8a450776 0x2b46006893f06ee) (w 0x1ebe3ce87af131d 0x2b4628c851f15a1 0x295a569c51f127d 0x16fa568c51915a2))))) (q (q (q (q (w 0x208c22787af0c16 0x16cc2da84570f1a 0x95c56883131142 0x54c3d7c1f914e2) (w 0x2b5628c8a5495a3 0x1ebe3d78ad102a2 0x29da3aac7550eb5 0x109428c8ad18a3e)) (q (w 0xbf433947af8f5e 0x63c0bb89a11382 0x268653887af030e 0x2b5e0a581430ce5) (w 0x171a531c10514c5 0x16b256cc1470276 0x2b5c56c8673027e 0x1ebc0c781871342))) (q (q (w 0x29443b647af94e2 0x1ebe3d789a18a32 0x235a2cac5950625 0x115422883d908ae) (w 0x1b8e37184d291af 0x1982528c4251335 0x270441c8a719572 0x14643934ab982ee)) (q (w 0x1c2a56bc7010a72 0x1c2e0e081c3038a 0x5ba3d7c7af1529 0x298e32c85ad14c6) (w 0x19f4082818b0cc1 0x16c0bb813902e6 0x29be537869495b7 0x2b7609c81050ca9)))) (q (q (q (w 0x2941368a4912fd 0xbec15b81ad048a 0x146417682fd05ee 0x2a62052c00d0436) (w 0x286446b8383155e 0x3a408289a7014a 0x25c0ba811502e2 0x294a052c7af152e)) (q (w 0x45610d82ed0516 0xade189824f1359 0xe041ef84c910f5 0x115c53b8451089e) (w 0x1f34235898b084a 0x29141dd82b70b6e 0x1d542b381e10b42 0xbb417d828b022a))) (q (q (w 0x2aba08aca970436 0x133a15bc8d70706 0x77412e8489036a 0xb342a7858d0bf2) (w 0x151c2a58555059e 0x1dec23b879d0a5a 0x17ec411878d0ef2 0x125c2f685f10bde)) (q (w 0x11441c189e2836b 0x11ac23383bb08ae 0x3e407a81b483bb 0x266c0ee804b056e) (w 0x1d8a025c2350556 0x1c3429c81b58a32 0x294456b89970096 0x1ebc54b80a5022a))))))))) (q (q (q (q (q (q (q (q (w 0x12c0a98a948097 0x6ec0dc82ec8097 0x2b2208ac70b014b 0x35c43984570cb6) (w 0xafc47241dd81fe 0x109414481dd057a 0x1d544f081e114a6 0xbdc17d851914ee)) (q (w 0x2a540eec28905da 0x14dc0da42b7892e 0x45428f82b70ebe 0x45602587af152e) (w 0x45456a81511529 0x61c339404b8096 0xbf408aca6f031e 0xade55d8809036b))) (q (q (w 0x298a23bc463089d 0x64c32a45398326 0x25f456d8139031e 0x61c2d6458d801a) (w 0x4544b5813f0b5b 0x16b62d686b6827f 0x17e608688050e15 0x52435b897d1579)) (q (w 0x5dc56285f90b1a 0x2b5c0c389968b1b 0x2a5c025858d056e 0x1daa025c9a10f5e) (w 0x12c28c87710a6e 0xade0a985ea8097 0xaf22c6c0430161 0x18a419840ff81fe)))) (q (q (q (w 0x18a61378ab48bf3 0x19ce13781e1048d 0x19ba385c1bb0aa1 0x242a2c6c6510b1a) (w 0x12ac26f47798a86 0x1de23bdc33110b6 0x228412787af91b6 0x25b438c480588ae)) (q (w 0x194429b864c9013 0x93c12a84e107ae 0x159c25585431142 0x2921ebc75508ae) (w 0x2b4243dc5510512 0x21ec1eb890b884a 0x7e43aa8a530662 0x2a5c227839108be))) (q (q (w 0x1cc424d43d78096 0x163429b848b0d82 0xe9c1278251046e 0x17fc16682d10626) (w 0x178c3f885b90ba6 0xed41de83b70bce 0xcdc1f681b30822 0x147c1ec8a7707d6)) (q (w 0x2914529845106ee 0xe0c2b38a571216 0x21ec305805f00b2 0x11441eb81f9152e) (w 0x182c56941b38fd2 0xf5c0d9844510f6 0x18a42b341b38e26 0x125413784de846f))))) (q (q (q (q (w 0x7741f1801110b6 0x241411b80a5070a 0xbdc402844f08a2 0x1d545298a77084a) (w 0x147c4918a970e26 0xdd2052c04b0366 0xeaa0d9c4ab113e 0x146405241dd90b6)) (q (w 0x5440a98a54814b 0x16c2a440a5814a 0x294389406380c6 0x17d429d86b2814b) (w 0x29628c80a4846f 0xf5e0ca81930c65 0x5dc55c81051072 0x41429c86b6820b))) (q (q (w 0x5dc0b1810d02de 0x52c0c78ad8820b 0x64c56e410d92d6 0x16c56d8173031e) (w 0x50c09f448b82ee 0x63c2e3413f822a 0x41424586b7027a 0x29f2082c1771546)) (q (w 0x50e0da8a8f030e 0x29654b80a5020a 0x28b433e818d0c81 0x6d60518936820b) (w 0x122e0068153127d 0x23fa24dc3810899 0x5342c545398292 0xcbc1c987d48acf)))) (q (q (q (w 0x11fc24084d88b17 0xaee15d82ec88ff 0xe061c0815308a1 0x171e1c188b908a1) (w 0x22ba319c3e710e5 0xe0c245449b8936 0xe761ce8a1c8d67 0x220a402c4f71165)) (q (w 0x20b417648398226 0x220e4a0817490f7 0x51e0a3814b0b85 0x5d20a5c21b0d9d) (w 0x44e089889f813e 0x49409582a301cd 0x23fe42a86ea8547 0x1912485c1870e45))) (q (q (w 0x1932322c719032a 0x242c3504923832a 0x1c8c0c9866a9217 0x27f40768784927f) (w 0x1e44bd84688f0b 0xb6c558496b877a 0x25ee3f3816492db 0x25f634c83bb0d45)) (q (w 0x29c22a7c2cd0a9d 0x764408497f87ae 0x192c0ec863c932f 0x26863dd85509337) (w 0x196250ec5cd13b9 0x86c0dc4a2d9122 0x1d840ec86fa9493 0x1f9e3f38a3894a3)))))) (q (q (q (q (q (w 0x16ca258c4b1099d 0x63c34144cf8ae6 0xefc03c859c94c7 0x167639286410552) (w 0x22ea3f3c0ed0fcd 0x61c34848bb820e 0x29c6046803494df 0x27ea3f3c1d90fcd)) (q (w 0x9240fc47838f06 0x27b41ce8690952b 0x10260418408873b 0x105a4f6c7eb082d) (w 0x941ba4aa3866e 0x253c37b4aaf805a 0x7ca4a7c7490d3e 0x1dc0b44ab18056))) (q (q (w 0x2ae603a8168956b 0x2aee03b82630f89 0x5bc06d805b0b81 0xe0c2e040db82e6) (w 0x194255ec3af104e 0xb4440d4ac584c6 0x287e50f816895a3 0x47a569c3330761)) (q (w 0x1552267c7b3099e 0x8ec05f802100a6 0x1e5451c8167047a 0x20a2029c0830af6) (w 0x11ac32885f70b72 0x47c05d816495ab 0x4dc2e040bb81d6 0x3ae0b5891302de)))) (q (q (q (w 0x4de04580850b81 0x1a1c0ca80eb0ca1 0x1a940c9866f031e 0x1702075c177030e) (w 0x3ac07e81031122 0x1a9433786870ca2 0x61c0c9818f032a 0x40c07e85c081d7)) (q (w 0x3ac183872682d7 0x2b6649c816a95af 0x62c0c6866f0ca2 0x2b5e0bb8ad70d0e) (w 0x2b6e0bd83070d0d 0x1c9c56b8add8d4a 0x5bc56e4ad781d6 0x2b5c075872702ee))) (q (q (w 0x3ac56d872695bb 0x19440a4813681d7 0x5cc09e8687031a 0x5dc56e80eb0d4a) (w 0x280c4e340eb95ae 0xf141e087410886 0x11ac32883b50776 0x15ec3c685ed1146)) (q (w 0x1dc407587350afa 0x280e17e8712826f 0x210a56bc57b0f81 0x1702421c1670af6) (w 0xed441388b90292 0x1d8c2db87cd08d6 0x19bc1688ab70f66 0x3ac0ba8173033a))))) (q (q (q (q (w 0xf0446948278126 0x119c24f83f50532 0x1f34296852b08d6 0x133c2d985b70f1a) (w 0x2b6214cc2d10f66 0x3a414c866f033a 0x3ac39a8759104e 0x147437e42998dca)) (q (w 0x17dc2dc87b3058e 0xeec371846b138e 0x1dc407582990e82 0x107214cc6e504ae) (w 0x5cc06d807111d2 0x18c4083819d1226 0x95c07583bb0a4a 0x36c1be874081b7))) (q (q (w 0x1d3c3378107033a 0xa6420f8425085e 0x1da206dc6e50ee2 0xb9429e42998966) (w 0x14c11d81670976 0x1854306855f0b06 0x1b2439a829909a2 0x2642029c3a301d6)) (q (w 0x168c141423b81d6 0x146c3b142838942 0x107c3b88441156e 0x18242d942998236) (w 0xd3430c89fb138e 0x1d437e8a1b0ca2 0x59c3a780fb01ea 0x1a94219813702ca)))) (q (q (q (w 0x2164097866f0b82 0x246c3b8829910e6 0x1d6c40c88f10e26 0xcbc19686c90e6a) (w 0x1d0426583f907da 0x3ac20f84010476 0x1a943c2884a826f 0x1c4c48d8859025e)) (q (w 0x46c0c98441081e 0x10041fc832d0eb6 0xd6c52d423b8a46 0x14b423584670aaa) (w 0x1e343e680f500f6 0x16cc2db816502ce 0x275a14cc31115ae 0xafc16386fd0212))) (q (q (w 0xba42e080150532 0x1a1c4aa8819025e 0xbdc43988af1236 0x1cd43ac87131406) (w 0xfe4196841f0d92 0x100c20085450462 0x19bc219874f01d6 0x8ee3ad832f0476)) (q (w 0x8ec35288590e25 0x1fca11dc40107f2 0x28dc352865101de 0xbdc4aa88af10b2) (w 0x151411883f90e26 0x100c20081370eda 0xcbc3ad84310e9e 0x8ec3b8843b0cde))))))) (q (q (q (q (q (q (w 0x8c612c8780826f 0x2aa11dc2f712a9 0x6ea14cc5d70ade 0x20aa172ca330136) (w 0x28ca1a6c15101ae 0xae614481bb0572 0x3a15ac2b505d9 0xdf610d822b10ee)) (q (w 0x231c484839309b5 0x20aa200c7790952 0x24ec1f54431901e 0x3c00589ca8877) (w 0x6de10d81b6893f 0xebc05880590465 0x1c04d89bc875f 0x26f2267c21d0442))) (q (q (w 0x149610f8639000e 0x14d4254820509bd 0x2abc43f453d8952 0x182612681f88b47) (w 0x1b9610f80650915 0x6f627a81bd0dcd 0x1b9e33080f10dd5 0x22ba3a0c5cd11fd)) (q (w 0x19444b475b898a 0x26144ae4763801a 0x876372821c8f03 0x174c20b88f9074d) (w 0x3ec2be857f0bc2 0x4bc31646e5924e 0x209e226891b06ee 0x225e28382a10a69)))) (q (q (q (w 0x14d245cc4d513be 0x1ff429c48e99332 0x243447b45398662 0x243617b871291ff) (w 0x141429e847f0016 0xf8c206493b898e 0x24ec52582a5038a 0x1ff41c185050a7a)) (q (w 0x131c28688cf0662 0x11fc288862311fe 0x14fc29e8a4a838b 0x129c44b850d098e) (w 0x144431188ff038a 0x291a0e2c47f0a1e 0x2c00780110a1a 0x3e24084c71172))) (q (q (w 0xc4c12788db11ed 0x11b41e583cf12c2 0x73c47b401187a6 0x11a42fb85b90022) (w 0x3c1e583cf076a 0x3e0e283d308da 0xafc52987d10621 0x216c28685050a6a)) (q (w 0xed400781cb0952 0x3e0e283d308da 0xa8429a84d511ed 0x141c0e883cb079e) (w 0x284a007c1c5001e 0xb7452540118906 0x1f343cd84271592 0x294c53b83110b6e))))) (q (q (q (q (w 0x143428882a5857e 0x11b41da89751326 0x4447482a107a6 0x3e0e2800f08ae) (w 0x115c0ca824f0fad 0x1c7c3f4864911b6 0x10341e787fc881b 0x1c4a23fc3b507a6)) (q (w 0xf2c29c85890f52 0x149428683b5081a 0x151426382350a22 0xf4c1e785130022) (w 0x135c3c043cb88fe 0xa842998545098e 0x46051801111d2 0x11fc00883cb03f1))) (q (q (w 0x3c1da83d3081a 0x1512007c50f038a 0x143452240118eb6 0x150c48f400f801e) (w 0x1ec41f8164838b 0x5fc3c242a182f2 0xf2e131831282ff 0x104a206ca690e31)) (q (w 0x134223fc42901de 0xf4c26e448184c6 0x135e28c8a1089ab 0x199a299c3b508d1) (w 0x14e633f82db0316 0x244c4488abf0f91 0x19260c7871a8a7b 0x14e23adc2ef1431)))) (q (q (q (w 0x161c13b831905e6 0x5dc50c82f10eb6 0x1a6a29cc64905e3 0x64c0c386670a7a) (w 0x286438d85390cfe 0xbcc50c42f185e2 0x65438d818d0cfe 0x1842178c2f10c8e)) (q (w 0x1e2c0b342f384aa 0x14f625284de8a73 0xdd2072c0e502c1 0x1f843e241618062) (w 0x19260b4857b0b5e 0x1d6e10f86391105 0x8c2016c02d069d 0x1e06268834f896a))) (q (q (w 0x9642bf88230b32 0x1e2e0f2824a8f0b 0x91a3d4c83b126d 0x202a3e8c2491562) (w 0xbc433387e301d2 0x5c23ebc25700e2 0x259c0ce89130d7a 0x16e43fd87b28d7b)) (q (w 0x115c23485f70a1a 0x40c3e486b30ace 0x1e439c814f02ea 0x259c35e86470792) (w 0x764178830d0fae 0x286403886d90de2 0x159c17a871a8acf 0x126419c45679432)))))) (q (q (q (q (q (w 0x1d2c25c84b5091a 0xac4079854b0b92 0x16942fd88230472 0x1ecc2d785b50f2a) (w 0x764178872d0d76 0x95c041807f00f6 0x1fec52f8a1680f7 0x1a6c378871b00f6)) (q (w 0x286417a86d90ace 0x1c6c12b881080f7 0x1b6437881d905e2 0x1ee03d8a1905ea) (w 0x29da19cc2f51431 0x1ee03d87490a2a 0x126617884571315 0x1dca2b3c3c908d1))) (q (q (w 0x976130825d08e6 0x17ec41184b10911 0x97418a85af0b6a 0x3042868751092e) (w 0x1d243a5874f05e2 0x169c17082ad0562 0xeec23540c185e2 0x145426b80c084bb)) (q (w 0x1c6c50c86f10e9e 0x7ac51940c194be 0x30619c80c084c3 0xc42239c4bd1181) (w 0x122619c871b05e2 0x11ce24c84730a89 0x151431783990c45 0x215c17b886a8933)))) (q (q (q (w 0x126422b85670c8e 0x14a427b84730e72 0x16cc2da878d1046 0x75426582f10912) (w 0x14543a484970182 0x1ee50c807b14ee 0x1ec060c7a70bed 0x1ee19c871b05e2)) (q (w 0x236431782e91535 0x1ec424447389fe 0xce453b8a110a6e 0xd94016407b8e96) (w 0x79429e824b0926 0x12543c9402d894a 0xd9626e84d9049e 0x23a21cdc39b0b65))) (q (q (w 0xec2096c505025a 0x274a0f7c49303de 0x12260b3816901ee 0xe1446344a580ee) (w 0x296c252869b135e 0xf5423487390c8e 0x12ac26f83b510b6 0x11bc355833106a6)) (q (w 0x1aec3a289150a2a 0x19fc3a386f10e5a 0x15ec17b8a0f05fa 0xc442db87cd0b5e) (w 0x1d3453b850d0ff6 0x1c6c1788a1900f6 0x14cc26e44a58672 0x1f3425284570a86))))) (q (q (q (q (w 0x14343fd83110b6e 0xce438d8a7705e2 0x1d3450c82f7141e 0xe6c18844a580f6) (w 0x14fc3a887fb09b6 0x283c25284f709fe 0xbc450c82f70b0e 0x1c6c53b807b0e9a)) (q (w 0x2104541439b8672 0x1e4447825508d2 0x15ac3e687390c8e 0x216c1ea86310f1a) (w 0x16cc2da85b7076a 0xc4433f83650b5e 0x1cb43a282fd0a7e 0x1fec27b874705e2))) (q (q (w 0x1bc427f85010ea2 0x286453b807b0e9a 0xe6c36c83390e36 0xed4257436583ea) (w 0x115c2a184690a2a 0x1296291874705e2 0x12426f82050251 0x11a4333841f076a)) (q (w 0x12ac178865b08ce 0x1e412a8018895f 0x216c1ea87390c8e 0x124094820509be) (w 0x14ac420841f134e 0x296c2dd856511c6 0x1d14257845b08b2 0x18c40fa87470e5a)))) (q (q (q (w 0x16d42b585b30f1a 0x16bc29185b70f9a 0x12ac1a982f10622 0xac419880e701d2) (w 0x11bc0ec86ab0f7a 0x1bc428a8a010e92 0x29dc03d874d0e8e 0x16bc2d2867f1432)) (q (w 0xce438d82f10622 0xbf436c84a5122a 0x29dc18885b70f9a 0xbc450c807b0e9a) (w 0x138c42483390e36 0x161c1b28a1114ee 0xbdc1cd833914ee 0xf5427040199432))) (q (q (w 0x286417d801880f7 0xce617b895e8033 0xd9621084230b89 0xe6e37f88650ded) (w 0x5ba252c26f1075 0x62c32e44af89ca 0xf6c02844b18cf2 0x1fbc5328411064e)) (q (w 0x11ac2f6853b0c62 0x97c2a74051866e 0x96e189831104b6 0x97e1e183c70b3d) (w 0x5562268155089d 0xc9e126805b1415 0xf1e38a82c70e01 0x9fe0e181c104fd)))))))) (q (q (q (q (q (q (q (w 0xf6e39481790d11 0x1bf435280eb124d 0x1dc416387b2897b 0x113a26bc6fd0e4e) (w 0x13fe27684e18a82 0x14a60e384c71041 0x124a11cc2570471 0x9bc4834493868e)) (q (w 0x59c40a80528a67 0x153e07580830776 0x2cc05880450351 0x11623187fd00de) (w 0x17122b2c78302cd 0x1e6c1f9838d06be 0xeec23484d109a6 0x1f404080f30aaa))) (q (q (w 0x208c3e6816702ca 0x16bc2da85b70af6 0x1d6439a86c90626 0x2b3c1d8407d81d6) (w 0x544305882a8103 0x344094438d801a 0xb7428883eb01ae 0xcb41958049086a)) (q (w 0x95c21b898a8b93 0x191e162894c8c47 0x20c30885d700a5 0xb1c431405381d6) (w 0x19fe4e384d28ccf 0x8ea06dc0db0d49 0x224a0e4c1cd0392 0xdce091812706e6)))) (q (q (q (w 0x95c566812f0ac9 0x1a6e16282b08acb 0x20a235dc1831571 0x1af612a80750fba) (w 0x1b6607d89ed124d 0x2aea1b8c77d06e1 0x9a423a46f18306 0xcdc0c084088e73)) (q (w 0xe561ca89b48813 0x1d1651c881513e9 0x10523a3c57b1185 0x1d36213874981e2) (w 0x28c3e380d302e5 0x18e003806281a7 0x5ce1d9838f0761 0x62435089c10cd5))) (q (q (w 0x1c9a3a7c17702f2 0x118448e472785ea 0xed43c281668ee7 0x9432883b100ea) (w 0x3ac01381290076 0x1e463c887b28f07 0xb4433781090f05 0x1e0e0758791057e)) (q (w 0x2840f482eb0499 0x17044ca878303f2 0x246c4398859025e 0x13dc20583fd0806) (w 0x1d543b6862f138e 0x294c3b986b30ed2 0x103c2898771152e 0x100e389851d065a))))) (q (q (q (q (w 0x241445782a71221 0x129424f42a78a82 0x20642e080a10456 0x23ec28483fd10e6) (w 0xff420388fa87fb 0xa9e3898755054e 0x24221fec26f12a9 0xe7c2a087d5125a)) (q (w 0x14c42978505001e 0xa9e153851113ce 0x25c44d685dd0389 0x24241fc88e90402) (w 0x24542a285110022 0x716254826f09be 0x1b6c100c2eb13b1 0x7141cf885b001e))) (q (q (w 0x255413784a909be 0x101e4f382f712ea 0xd9c26383fd09bd 0xafc3d34367894e) (w 0x1df423485350bee 0x129c22b8367076a 0x1a1c0c787550ffa 0xd9e4f38a5308c6)) (q (w 0xb6419b88711591 0x14d44228a5705b3 0xed43be850f001e 0x1bf428389e714a6) (w 0x1d543fe84a70a26 0x21141de82d88817 0x143c007853514ae 0x1bf428389e714a6)))) (q (q (q (w 0x1d543fe84a70a26 0x17dc162878885b3 0x107c21a84671592 0x93c138865105b2) (w 0x144c37e840b09be 0x1ff4253846108ae 0x118c343818f0eaa 0xd9a16cc9e714a6)) (q (w 0x101a16cc2d90a82 0xa9c38982d90eaa 0x92c1d48450854f 0x14cc01681e505d6) (w 0x29e2016c26f0a7a 0xbac12580090142 0x18a433981e1014a 0x9bc0e9802d0a42))) (q (q (w 0x53c43d41e58e26 0xe1405084a485b3 0xd9e49a84510b82 0xd9c319802d0a41) (w 0xb6137820103a6 0x1dc4016851f03c9 0xbec4aa82a7120a 0x2b5c468402d8e26)) (q (w 0xb2153c2c703cb 0x1de2016c71305ee 0xb417b82fb07fa 0x83a016c7130eaa) (w 0xb5401f85fd1116 0x59c33784b70afa 0x26540418a930c5a 0x29e419b812f029e)))))) (q (q (q (q (q (w 0x1c3b48713148a 0xba448d43678012 0xcc409b812907fe 0x42415e820f0956) (w 0xeba1d4c2d5007e 0x19441e984d5011e 0x14b431385b91052 0x2b521fec495041a)) (q (w 0xff426f89f3076a 0x1dcc1d48ac905a2 0x294c17e823b06ce 0x147c4258a570a52) (w 0x7e43aa851d152e 0x148c38982ab005a 0x14a40f3823a86cf 0x1c4c291851d06ce))) (q (q (w 0xd9c212884a86cf 0xd9e28987710556 0x3ac1b3851d0149 0x15421b3c5130ee2) (w 0x16f41d4c0650b12 0x21640a788c70c16 0x114430583a887fb 0x27bc52243a9889e)) (q (w 0x1c404180750b1a 0x54c0bf816700de 0xb40fc8713025e 0x27cc10683ae880f) (w 0x1d432883d309aa 0x18cc2de420d80e2 0x87c10684bd0032 0x83622883fd0706)))) (q (q (q (w 0x1f0c47983b50b19 0xe1404183a300be 0xddc4da820d148a 0x15ec318840708a2) (w 0x255416383110b5e 0xbdc17d82fd14a6 0x24141fe899505ea 0x1bf401681f90e26)) (q (w 0x8363b880eb06ce 0x3dc2e581d90679 0x12f424483a5047e 0x160c31884bb1472) (w 0x17dc2f6896b0abe 0xed41ea84690ca2 0x3ac37e87350d92 0x83219ec08302c6))) (q (q (w 0xff2106c7550ef2 0xcf426f43a58ef2 0xd4c2538687001e 0x1ff422f846306e2) (w 0x242219ec9e708ae 0xdc619683cf0a22 0x2114564857b1475 0x4b40078a150b5e)) (q (w 0x14fc1b88331026e 0x12a426f84db0732 0xcf417b82fb12aa 0x279c52983a5132a) (w 0x1c4c3aa80eb041a 0xd9c01681f90ed2 0x1bf43238726825b 0x4b412780eb0e26))))) (q (q (q (q (w 0x294c0778ad0841b 0x144c54b884b0ee2 0x93c075820d0556 0x9ec11d420d825a) (w 0x83403a865104ea 0xb409681f90e26 0x9ec4868954841b 0x7e403a865104ea)) (q (w 0x1dca13ac02d025a 0x291400784350872 0x211219ec9e70eaa 0x295c0ec89ff01f6) (w 0x3ac0fc833d0a1e 0x19bc016812d049e 0x20da1b3c6fd041a 0x3ec3ca823d03b2))) (q (q (w 0xb1c18a881b0b5e 0x4b412780eb03f2 0x1dc437e8275005a 0x1094455427586ce) (w 0x1c9a1b3c0eb097a 0x119a13ac71304ea 0xe9622b8371884a 0x4ac091813701cd)) (q (w 0x81400481090356 0x724052827b040e 0x1dc4529822d0476 0x14742898a9705fa) (w 0x58c106866f04ea 0xb409681f90e26 0x5bc09481ac8247 0xad415d827b040e)))) (q (q (q (w 0xbf452981370476 0x2a5c46683ff043a 0xff442c822d0a3e 0x48c352814f03f2) (w 0x726016812d0e26 0x233400389c31055 0x53c28e851f014a 0x1942de42078e26)) (q (w 0x7ba106c38d070a 0x115410683cf0682 0x74c29088cd0946 0x21bc50e8a5283df) (w 0xec42e0807105ea 0xf3c19f8383088a 0x20d40ec89c3112a 0x7e40a7846103de))) (q (q (w 0x117c3b882070dfa 0x1c4c3aa81c90ffa 0x4b412781230d4a 0x8a420d423b805a) (w 0x8ec1c6820d0b7a 0x53c3b8820703de 0x4b438981230d4a 0x1d543fe8461005a)) (q (w 0x23fa096c1c908be 0x233422a820d0a86 0x117c09685130a22 0x1a940a781c908c2) (w 0xb438987550246 0x48e0a985c0805b 0x1ff44828831115d 0x207c12b8726825b))))))) (q (q (q (q (q (q (w 0x16f426487ce8393 0x1074422883d05f6 0x19bc00c83450866 0x1c07480ed01f6) (w 0xaac196832b0012 0x81e17a84d683df 0xb43b687130a1e 0x7642d78a5701d6)) (q (w 0x1db40b481c90af6 0x8d40f782ab01d6 0x7263aa8713005a 0x19441a183cd0761) (w 0x1c40418075148a 0x72619687550392 0xeec04683b11489 0x25e43cb8651076a))) (q (q (w 0x236075802d0eda 0xcac317853f11f9 0xbec26441ef865a 0x236165808c841b) (w 0x4940f18a710355 0xbdc17d815f12aa 0x104219810b05ea 0x7bc231808d0cde)) (q (w 0x243aa88451092 0xcac0e481f902c6 0x641a28713005a 0x892046c8370556) (w 0xe7c1dd8a79025e 0x14d2085c009000e 0x8ac17a8541054a 0xec43d683b506da)))) (q (q (q (w 0x42c52280a10686 0x3ec075876d08ae 0x1d54046840f065a 0xb40e481f905ee) (w 0x21dc4aa415f8e26 0x113c05082fb05d6 0x7e417b815f1212 0xfac389832b0392)) (q (w 0xcb4004808d081e 0x42c55e8a4482bf 0x124c1b3836d00e2 0x7bc290845703d6) (w 0x103c07d815f0ee2 0xaac0e481f9011a 0x3ac016876d03a6 0x2352046c1630012))) (q (q (w 0xd1c45e8a57096e 0x1c402080350666 0x7e40b3866f03d2 0x188c09780e901de) (w 0x291453c83bb0216 0x24003802d0eda 0x109422b8a9714a6 0x17b42fd85f70b06)) (q (w 0x144c3b88a77074a 0x1da4075808d0dfa 0x93c1da867e8217 0x28412583b10a3a) (w 0x27ec0fc415f83d2 0x208c085834302be 0xe942fb85f10b72 0x29dc075802d0eda))))) (q (q (q (q (w 0x144c54b8a530ee2 0x263a085c08d0dfa 0x7b411c8a57096a 0xb43b6876903aa) (w 0x18ba0e4c5991046 0x19bc08482bd053e 0xcb419582bf05a2 0x10401a41d38ee2)) (q (w 0x59c33780e900e2 0x16bc2bd88ad02ca 0xb43b681d30f66 0x7242da89fa83d7) (w 0x1dc4016876d03d6 0x92c4ce86148393 0x7a4050815f03a6 0xd0c09781c903f2))) (q (q (w 0x294c0858909089e 0x29dc1f58513152e 0x24075802d0eda 0x23437e832d0656) (w 0x23604686fd0a3e 0x5d404f851f14f1 0x53c00480070222 0x87c0e682908217)) (q (w 0x57e00480070aa2 0x271423b82f51101 0x5c421d8a7902d6 0x57c04e882d02ea) (w 0x1a940a7810b0b7a 0x1c389832d011a 0x288c48d408d8012 0x1d5404687fd0012)))) (q (q (q (w 0x53c0f289948217 0x294c163810b025e 0x23c4106877105ea 0x2343fe80eb005a) (w 0x1c4c53b86fd0eaa 0xbac4c389548217 0x194417b816b85f6 0xddc09789950d86)) (q (w 0x1f545228a7910b2 0x42c197891d07d6 0x3ac016876d0e26 0x2343fe8009000e) (w 0x95c2a7410b8eaa 0x21640978a53132a 0xfac5228a7905ea 0x1db4389832f123a))) (q (q (w 0x1ff40048007005a 0x16f20e4c755011a 0x240a7815f82be 0x57e004815e839b) (w 0x23442bd85af040d 0x7344ca815f025e 0x42c0fc81c911e2 0xb43b6871314ee)) (q (w 0x1d5404687fd01d6 0x1d1c20e410b8dfa 0x135c1a581370b5e 0xf7c17a88af14a6) (w 0xb43b6833111e2 0x1d5404687fd01d6 0x7344ca81f90216 0xdfc1d641378e26)))))) (q (q (q (q (q (w 0x291432883cd0696 0x1d54038808300ea 0x16242b2415f865e 0x57c38982f514a6) (w 0x3ac016876d026e 0x26540fc810b0012 0x4de0978713039a 0x294c12b83bb00a5)) (q (w 0xcc43ed8a4505ea 0x265409b891b07be 0x1db438981f9039a 0x42c3aa808d005a) (w 0xbdc288850a80a7 0x11441c98545065e 0x42c3aa808d0ffa 0x2b1403e41378e26))) (q (q (w 0xb43b6812f02d6 0x53c4ca80530dfa 0x24345228a530e26 0xd2c0b9407d826e) (w 0xbd403e41378142 0x14c0858713026e 0x93c41d833880fb 0xec44e383b50ab6)) (q (w 0x2841a5851b058e 0x1dc417a88af14a6 0x1f419888f107be 0x1c4c37e810b00a6) (w 0x1ff4075802d0eda 0x29da029c755011a 0xcc403ec51f0806 0x42e3aa87fd005a)))) (q (q (q (w 0x1ff408581371239 0x42e0298755011a 0x5aa09bc51f00a5 0x2654361865110ea) (w 0x1f54097814f06ee 0xcbc09b8a790b16 0x1c075802d0eda 0x1d5404687fd0012)) (q (w 0x4de0858a450e26 0x22bc1ef887d0c5d 0x1ff4004802d0662 0x4dc0858755011a) (w 0x4de54b80528217 0x265417480830ac9 0x291428f8a79029e 0x1c075802d0eda))) (q (q (w 0x7e438980530012 0x42e09b8a530216 0x1ff4085851f1239 0x4de0298755011a) (w 0x4dc198807d0215 0x1d5404687fd00a6 0x14740254053805a 0x1f6289802d00a6)) (q (w 0x2552046c1510245 0x14d2085c4ad05f6 0x23ac3d941238a82 0x48c21a866e826f) (w 0x42c09b82bf058a 0x21cc48d8a5703b2 0x143c14082850fb6 0x1d542a8838d0c16))))) (q (q (q (q (w 0x8d4075802d0eda 0x1c4c046807d0dfa 0x122a085c0530b82 0x23417b85110ec6) (w 0x1c4c085807d00a6 0x263c25a87b08217 0x146c359412384ae 0x20c06d89e8826f)) (q (w 0x8d4029808d159a 0x291412b800d0b12 0x208c0918a57026e 0x135c2d787950b6a) (w 0x1bf43b8830d01d6 0x42c3b4876d00fa 0x21ca06dc713005a 0x1c4c41b860b074a))) (q (q (w 0x48c06d85c101d6 0x16dc3ca88230f9a 0x1dc426b85af0b6a 0xc3403e86fd0216) (w 0x3ac016876d0ed2 0x1c4c393823500a6 0x1474289804a80fb 0x14c046802d126a)) (q (w 0x12e389807d03f2 0x28fc2dc83cb0ca1 0x1fe41d089ab0bae 0x14c452b83bb066e) (w 0xb43b68a450a1e 0x34406b83d901d6 0x18cc53b845106ee 0xf8c28582fb12aa)))) (q (q (w 0x12c2e0844f05ee 0x36e3898053011a 0x2b24366858113f9 0x203c19889950b92) (w 0x144c37e80db0fb6 0xf8c1ec87550a16 0x25543198a7701ae 0x170422782fb05ee)) (w 0x23403e81f90096 0x6dc71300a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(2,14794586003383372562438),(5,1026919682631073927),(7,1121528812863488078),(8,1099010814995218638),(9,657604719695413264),(11,1188999232510689289),(12,14362787926),(13,8296332496021207130562548075782162),(17,846849518089030855946956030024),(19,569517707961641409315949715604),(22,16242319474),(34,310374242774525772110095863103153169875082),(35,62871559003804801206173836),(37,16241483890),(40,155185874911461141000776386106220859359255),(41,16241451122),(49,1035945575932190859),(61,72846488539944670788452497),(62,16241279023),(64,68916704772863042170077326),(70,1089973924563828850),(82,1117019163707097209),(83,45199106531676837930013731261190864902),(93,708186330525489717430808944659),(96,194068164837408),(97,465561775529117575319551556915063255744546),(98,282270278373146871828672757766),(101,534854176828936409132123234440),(102,134700644655253),(105,932341340871843987),(109,1103514964377616449),(114,66496823744058005826723980),(117,16241279009),(127,6789226075724599992467),(128,968367938397724810),(130,105563586428961),(134,7084391984856363483169),(135,968361891486474387),(137,968387730009702535),(138,105563720744993),(150,74962330125731553206714568),(159,7084391984306607669281),(160,133605428011155),(161,12886196257),(163,8855279415932480438384),(165,69520134529876093897367686),(170,8117513250619136376978),(176,70125667467947568205463687),(190,1072082975572320985181528924174),(191,292764214429433881),(208,869295894964723857),(217,4888595568657767060404891605606545),(218,7637740263871517638790),(219,6899870507521614692486),(220,94018043199622),(221,98416089710726),(222,9150684072474041794738),(223,122105197422654854925770786),(224,92918531571846),(225,95117554827398),(226,5050924179197341609370789686403241),(230,8929066404872977637511),(237,2089335797133173826439968242941962),(238,8892357580805170086086),(239,10847144907794660253702),(248,1035927981531660455),(249,1035927981128999046),(251,716156463526002742),(252,1425454),(256,102816149790875),(257,128104850071694),(261,1085481872358973600),(267,10994736881380184383498),(270,1089988769246183595),(272,102266125508746),(274,3394561215127013769238),(277,11745468558),(279,15906513073),(280,11142342353119804121105),(281,130302598029450),(283,102264380407942),(284,11142342363015744405542),(289,819754099772031030),(297,115462278439071),(301,960738189015586725192555298833),(302,1585329197147611168),(303,14315123807346273828881),(304,1040445325121503367),(306,68915892971992665942253714),(307,842269349196734606),(313,7121262966551994310710),(319,72542633523834856305410182),(321,35365286459710967164330002),(327,837769598330101906),(328,1089971177462849682),(331,1396214294534086678),(332,101250489087967362350694408),(334,116560246309013),(336,529526884168629542562048714466003387629583),(337,534854175943384603354314457224),(339,36573216069575572493426714),(340,1080969473349263407),(346,842274847426166938),(347,9150427318912206028920),(348,62568811071597777008279690),(349,842273747041992855),(361,869296444452053046),(364,968376736168665247),(370,62568515887658852229988495),(376,14362001441),(377,1950094375933706257),(395,869290946759762062),(403,599227663445343942683814674571),(404,14794739153262386675778),(413,12027736546106405347334),(414,1121529364296704078),(416,8523422699330979029146),(420,1040449725315760270),(422,927844337710162058),(423,91278068836016347458822161),(424,1035947225669755014),(430,188030850195478),(434,15052993573043837698114),(440,1585333595462623264),(441,564567458592767445992035500180),(446,8412557569709665534091),(448,120960037904523),(452,116009685147786),(454,113262248444051),(456,14094540954),(458,111611974221965),(459,1026934528051200142),(461,931005871429744064899861381174),(462,963870386419859479),(466,1585388572990169120),(468,73148129496350694827188378),(483,9150449853946866901047),(486,1026937277300465809),(490,1085492868750647441),(491,83572547919905),(493,9150449837458353037343),(494,1522279351851835410),(498,133605092835482),(510,8929215026409996927135),(512,338961451488752483137996851456509264339103),(514,55616823422433217888854151),(516,31133086873890275574669337),(518,9150512907648506642489),(536,7748420728314311917706),(539,194068164771872),(542,86446313615642172389064735),(544,136354006220952),(545,7626485626920758319577906935300162),(553,26296202859679909463449626),(558,30226576963107594317611036),(566,105563720646689),(567,1884387),(568,13282160193960348811304),(569,9187573055372968550579),(570,1026919683100868776),(571,14094147738),(573,2203913),(574,106114214731921),(575,12618117929806504124441),(576,13577312604387119996945),(580,8296213649545309759541139105619982),(583,128106460790951),(588,9003092098339433005263),(589,120960373604491),(590,7896026202252887867535),(591,8412526041763293757582),(592,1675403390463148084),(599,55012028466727876987764790),(600,819740904289386529),(609,500915750973232424705161973518060919259202),(612,131957301805228),(614,4169450606598625550368),(615,8486466158038588162219),(624,16443392154),(626,6715331001493094449206),(638,102266796662930),(639,16443662490),(645,1117027414004367540),(658,8486466158037782855851),(660,1117025214175510701),(668,19647110820264355939172366),(675,14351864145614343323654),(676,8486466158039661658246),(677,14499438098204019736582),(678,14647012050793696149510),(680,842270998531358858),(681,14942159955973048975366),(682,15089733908562725388294),(683,15089887040847405711394),(684,3449143),(685,34155991687204313848217632),(686,3514655),(687,3547439),(689,11843201539279130247199),(691,1585329197415661585),(692,3350797),(693,3481873),(694,3514641),(695,3547409),(696,3350805),(697,3449113),(698,3514649),(699,3547417),(700,3416349),(701,3383583),(705,3547423),(706,3187015),(707,963869287847886934),(709,1090001416717254861),(712,3350823),(714,2398292928205697630240),(718,594269252609454745176567570470),(719,14315123807345938333762),(720,932341341543014539),(721,72846340893923491622494343),(722,3383607),(723,170978420654112),(725,3547447),(726,7084261373319203307553),(732,3547457),(733,14942313105852063088706),(734,8929066404872709161106),(735,1035908187906162790),(736,1089951383434608754),(737,1080944184179867760),(738,15052993570294320398402),(739,120960239394955),(740,75264561522079068555911321),(742,1116992773347090489),(743,279805884750227058823260405774),(745,3481935),(746,3514703),(748,3187027),(751,932333094467485835),(752,3449175),(754,3514711),(756,414379548592242717),(757,1116972981198831736),(761,4169432583401271197713),(762,80273610948714),(764,74962293182703809685225672),(766,3449191),(767,3481959),(771,111526358554691710335696904),(772,93469629595694),(773,116011027513491),(775,7084261359569871495198),(776,238048629882912),(779,1801504180029521972),(781,1581224),(782,4464634531228745654297),(784,207264116572192),(789,24181431311140196295327758),(790,23879015370781403396653070),(791,134156526518476),(792,3383631),(793,120960708993171),(794,85772108693537),(796,95669055742095),(797,819740897712545809),(802,927847086018904097),(804,67128042189047446319950871067619409934),(812,684627416971264024),(813,66526628028441),(815,864793393237540897),(819,36572404367797585294180384),(826,175933739245600),(827,102816485294234),(838,299615645461891771489036132384),(839,3894678253593903689401101198688392),(845,11437274089914821189654),(852,120960373448883),(853,133605831123131),(855,450658537199416747288189943862),(857,1089988771460898955),(859,864771402066083904),(860,927821796849270862),(861,10551830369978246414353),(862,19647110815764054913835025),(863,932356186829086859),(865,34155069322960886986653713),(867,14765211731),(869,26599578134303431016529945),(870,1540278906819895321),(871,8486322025257252274310),(872,896312544523829383),(875,14765605011),(876,26297162157928485549760526),(878,936862535235526815),(879,869291496448450713),(880,235860075937824),(881,4169432583403485921312),(882,544719914337044784998907109390),(883,7084369463005371957271),(888,4169319980765129392145),(899,1117010367815032890),(901,6899865994574729134214),(905,1982650),(924,72846193157825370428661928),(925,8486430115490425069607),(928,1116998272919207993),(930,23879015370789649801011222),(932,12617969311017995788313),(934,1540278906014588953),(935,6752201943598789566493),(938,1982693),(941,529893349359176874090021732504),(945,73147502307052189104947339),(953,133055269953741),(954,279794095952431733781381193750),(955,12322934004626561294410),(956,132506453778608),(957,72846193301955953479254185),(959,113813011112078),(960,7464674484083645453358037196857361),(962,86744597003439445391958033),(963,1589797059895279630),(965,1040428282691264654),(966,3449209),(967,792729753094414482),(970,3383599),(972,4464634531778367258656),(973,1585315452715278367),(974,13872496542763753201752),(975,3246987262537337356310),(976,34155401386880458299793430),(977,4464580488031405129753),(978,36573843430029008950460454),(979,238048629948448),(980,6494042136799083610250),(981,133605428486346),(983,16175046832),(985,11806425149669892284448),(986,14206428078128464511811598),(987,932333094467477639),(988,120959836217483),(989,1094477525801844870),(990,11437526296992653131814),(991,14508844018487257410519054),(992,226503757856800),(993,1288059732078305294),(994,2398292919958622093326),(995,932341340871843994),(997,7969714099905478328377),(998,3514721),(1000,8486322025807343861928),(1001,255041945181199821217651351566),(1002,1089992070465749194),(1004,6862904954082770862138),(1005,13893214362),(1007,1445722008624758840),(1010,1292563332980850710),(1011,255039526444008785631066185753),(1012,1876188),(1013,2810143),(1014,26599578080272879938953242),(1015,3383639),(1016,188570606698528),(1017,292759816382890001),(1018,2170465435547780508135207559380998),(1019,819735405792378934),(1022,15302631624),(1023,1116992769119412278),(1024,1117010367546597430),(1025,3247018814125625311254),(1026,9039449580055466278944),(1027,720663362091032723),(1028,8486466157489234174016),(1029,102815008735374),(1030,7084265876919165763648),(1031,932341340804694166),(1033,1508772401461723168),(1035,2941271),(1036,120960373612683),(1037,19647110820264355939139598),(1038,842269899086766219),(1039,14508844000472858901004302),(1041,3481969),(1042,4169360520861242884110),(1043,4624934146725851007201300017569806),(1045,115462546604170),(1047,64987400553562886739443847),(1049,113808983597127),(1052,968361891486376071),(1053,792729753027199111),(1056,1693419988129865753),(1057,2398292919958622126094),(1058,16711041110),(1059,136355750281302),(1060,8053997654),(1061,7651115062),(1062,2398292928205697581070),(1063,109413622153383),(1064,936862532081139847),(1065,837765749099683982),(1066,1116998270905163831),(1067,932341891634348177),(1068,120960373448863),(1069,1085492868750647503),(1070,13872496542762075086873),(1071,108202661326189092844003375),(1072,11843354666614263267366),(1075,125358420082888),(1076,113260436381843),(1078,2398328961401299927062),(1079,68916704763853643288092819),(1081,120960373448851),(1082,15839494325),(1083,96218677321870),(1084,788221204657979531),(1087,1085481323139809415),(1090,788222854663643278),(1091,1085497268072218825),(1092,282280555201983913344918634514),(1094,16309387477),(1096,87421711687819),(1100,13872496542762007986201),(1101,102815746965555),(1102,1094477526070542490),(1103,932332544376094855),(1104,414379548592177184),(1105,1585329197147226129),(1106,87971601817742),(1107,19647110851799450076315670),(1108,26599578134303431016529942),(1111,120960373604556),(1112,16926990841650492131688462),(1113,4464634531777360625696),(1114,12618036865563303231567),(1115,10551803340134145040406),(1117,968361341327909006),(1118,3246987288378746650656),(1119,26599578134303431016497166),(1122,1540347076943732806),(1123,120959836577951),(1124,1585333595127021600),(1125,114363102478471),(1128,10551929453568162258970),(1129,289712427268365160154757873716),(1130,13208413754460270772294),(1131,7453178208505624264726),(1134,3394561240968422752270),(1135,115462278439051),(1136,11437373169657520209951),(1137,222109201236019),(1138,4464580488581832179744),(1139,806232304901111955),(1142,7637771781922016583734),(1143,87971601694743),(1144,9187559537977016811720),(1145,1504245711217238030),(1146,14764564507),(1147,1121526064889823432),(1148,14764630091),(1152,990905181410640010),(1153,39881505357656919649425964466809602078),(1156,8929215041255417430220),(1157,105563720335393),(1159,103375628089503363965288518),(1161,87421443252359),(1162,134156593627341),(1163,932332544577454225),(1164,86871888756769),(1165,125358420066458),(1166,1089992070465708237),(1168,1085481323207401670),(1169,79171951271969),(1170,123616834470152191827386402),(1171,10551929453568162258958),(1172,120960373383315),(1173,133604220297363),(1175,136354006221005),(1176,1094477525197996179),(1177,98416425255046),(1178,8929066404873044705419),(1180,87971601719435),(1182,13557293213),(1183,105563317682209),(1184,963870386017198219),(1185,1094500067468443802),(1186,927828394320977935),(1187,12322888959833724805134),(1188,12617969311018801094687),(1189,12322888959833657434129),(1191,4665484102188652763256395961466894),(1192,1504264403250921486),(1193,827016490278240978391219650574),(1194,1089970077414260850),(1195,752189109372567687),(1196,788217906391621767),(1197,87971601784979),(1200,864790096045736000),(1201,58035339234529919429312576),(1202,7084337941660231131200),(1203,842260551761551502),(1204,4464634533977927385120),(1206,869290946692645017),(1207,1094480267869478976),(1209,10335526995),(1211,131955220938833),(1213,16926990787607296603275286),(1214,1080977170870444062),(1215,105563317993505),(1216,788217356300238983),(1217,7600878270131204579382),(1219,788223404620783751),(1220,96768768532615),(1221,1585329197416046624),(1222,102266997956777),(1224,4169360520860639027232),(1225,16711401502),(1226,16241639454),(1227,31132238179530654429216782),(1229,8486322008206566809616),(1231,120960373448861),(1232,8965959888621007880326),(1233,9150548930945954291766),(1234,136349643120727),(1235,136353804386393),(1236,117657945587801),(1237,1089954680358510679),(1239,842269899086880907),(1240,963149692244623915106269544454),(1241,1080977172481056822),(1243,7600878300365559554063),(1244,121508249124892),(1245,824246703410618515),(1247,864776894657339417),(1251,9150675058121249792105),(1252,1117019159009247337),(1254,1116991675178483832),(1255,62871780364736984255660168),(1256,1026919682631073959),(1257,123615100178952994481725446),(1258,120959836577949),(1261,8486430102296889712670),(1262,2398328957552807952398),(1263,98967590600810),(1264,1026919682631098536),(1265,13825949774),(1266,102266662387880),(1267,2040001),(1269,1523827),(1270,1292580927314640918),(1272,9150620988537844391975),(1274,12322780866295170981919),(1275,11437373169657520111647),(1276,720663361889624199),(1277,1441214007527989280),(1280,133605428256915),(1282,788217906391629969),(1283,932341891634380939),(1284,8892357580805170086023),(1286,8412647653796840947847),(1290,9187577559522083152025),(1292,14362820694),(1293,122406174417886809864421391),(1295,14508844018487257410486286),(1296,1085495067035435153),(1298,1441218405574565920),(1299,9150404801458388541468),(1300,6493907013966452818001),(1301,14508844000472858901004305),(1302,48060594291948071934803992),(1303,62871559003796005113151628),(1304,15237406969485557424159),(1305,932341341542989959),(1306,3210026233041166532633),(1308,10551893420373096783894),(1310,1012654901145611788609271324687),(1311,75263602025642968384438417),(1312,8892357563211104788625),(1313,289712426013869455805281026054),(1314,16242032718),(1316,842269349062525062),(1318,9150404794861318774800),(1319,96723215973965195295186976),(1320,8855473083357954695207),(1321,16241918016),(1322,133050705985670),(1323,16242229350),(1324,1089997559499972679),(1325,15052993575241854238749),(1326,193528878202912),(1328,4464526444836547911712),(1329,85769021038625),(1331,13872496536164938293303),(1332,9150512902143969075257),(1333,4464526444836547919904),(1334,1396214294466838550),(1335,819741997962543137),(1337,1026919682966642856),(1338,837755296490463263),(1339,16242098262),(1340,8929188015255713890442),(1341,16644522104),(1342,12483543070),(1343,1288061931101593622),(1344,12483739702),(1346,105563720712225),(1347,86871619674145),(1348,12483493912),(1349,131953878499435),(1350,36574175471422334245797905),(1351,12886425664),(1352,16107651184),(1354,96768432914478),(1355,1581239),(1356,15436562534),(1358,10469466140),(1359,65289853522526062416937096),(1360,824246703410520199),(1361,12618036865013211848726),(1362,36574175471422334178689041),(1363,9150512868060786516039),(1364,1116998823010697336),(1365,963853891262038105),(1366,8486466127797655748697),(1369,1585329197147217937),(1370,10551893412126692392977),(1375,842260551761551505),(1376,788217356233130129),(1377,58035339225522719973130304),(1379,102816284008587),(1380,16241590296),(1381,102816619544723),(1383,8412683688093565903002),(1385,114363101986887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c317858b0a89 0x17043898633005a 0xd9206dc0530096 0x104420b83790036) (w 0x17b431887ef0742 0x6e1dd898b066e 0x194413184370acd 0x6c5228549012a)) (q (w 0x1cd436483d9088a 0xb43b687690eb2 0x2e403e81f901d6 0x115c029804b0b82) (w 0x6e52b80db14ee 0x194404a83d1008d 0xc4c037824f04c6 0x11e17b82fb12aa))) (q (q (w 0x11417b826d14e5 0x2afc04a82670d9e 0x26ac1da86510a26 0x119c23485670ee2) (w 0xb43b68755074a 0x170403e81f901d6 0x36c53b846108ae 0x12c529801b1056)) (q (w 0x1163898053011a 0x1142fb85b9008d 0xb43b6801b1056 0x14c025808d01d6) (w 0x118c3aa87fd08c2 0x1f40fc8a5301b6 0xb1c060401b8e26 0x1bf43b88045874a)))) (q (q (q (w 0x29dc00d851d0a1e 0x6e52980db01d6 0x271c21786210a59 0x21244258ac910aa) (w 0x20ac19f886f108a 0x6c20783e70a36 0x36c22b84610ffa 0xb43b6875514a6)) (q (w 0x1704389808d01d6 0x1c4c17a80530096 0xb613884de8037 0x174c4a3850f14ad) (w 0x1932023c9270afe 0x95c12a876700f6 0x22cc27386ca8097 0x2aac097899505a2))) (q (q (w 0x42415d81111592 0x1dac38982f514a6 0x29dc00d85370a26 0x88c05340538a3e) (w 0x15342b08593042e 0x15ac0b381330a96 0x3bc2d785b50af6 0x1fcc189884d01ea)) (q (w 0x1c4047864d04aa 0x294c39886c105c2 0x7d417e868305ea 0x6c29b82fb13be) (w 0x1ee00a871305ee 0xcc448d83f9153d 0x1f6c01f80350686 0x2aac27388b2807f))))) (q (q (q (q (w 0xc442d787ef08fe 0x1ec01f8ac905a2 0xba453c889f132a 0x294c3aa8053057a) (w 0x7e4289876b05ea 0x79c28f821d14ee 0xbec4ef8acb0382 0x1c4c17b801b0a6e)) (q (w 0x5e40a78994807f 0x1a0c17a8a530e9e 0x1c4c00d853705fa 0xfc00380a480a7) (w 0x144c3b5851d00a6 0xad201fc01b0a6e 0x246a03dc51f043a 0x196a03ec32d07be))) (q (q (w 0x1ec01f408d88ae 0x1ee389815305f6 0x3a40a7889f14f1 0x139c23f8413132a) (w 0x1c4c53b8aab1132 0x147c564801b0a6e 0x1fbc3c6807b0382 0x62418885af0b66)) (q (w 0xfc15f82d51592 0x277c17a8a531596 0xbf434182f705f6 0x14dc289876b0e26) (w 0xa2407f403f8036 0xb9c15c8a7880f7 0x70408482bd05d2 0x2960f082d500f6)))) (q (q (q (w 0x1ec052821b064d 0x277c01f81e105aa 0xbdc00d853705f6 0x291203dc51f0e26) (w 0x53c407851d14b2 0x104c23f80e9132a 0x139c2d787ef0822 0x2aac16888b30622)) (q (w 0x147c53b807b1592 0x1c4c17a8a5300a6 0x6c29b85130ed6 0x26a4209403f807e) (w 0x29dc51a80f109d6 0xc442d787ef0236 0x62401f86f9058a 0x6c29b82fd0d06))) (q (q (w 0x14e38982f514a6 0x13a4420407b8a22 0xb644ca80ed10da 0x1dac04686330522) (w 0x1e3417b805300f6 0x1be416283110b66 0xbf43418189007e 0xbd4529801b0a6e)) (q (w 0x14444d440538e26 0x14dc08d842f0ed6 0x55c08f407b8036 0xff44ca817f01da) (w 0x14c2d9857308ae 0xfc37c82c50622 0x1a0c17a8a530312 0x6c29b871305fa)))))) (q (q (q (q (q (w 0x16dc3e6846700f6 0xfc37c82c50622 0x1a0c17a8a530312 0x6c29b871305fa) (w 0x1d8c385405380f6 0x73442c88c70c16 0x146c52b407b829e 0x3ec3de801903b2)) (q (w 0x13a42d7886d0b4a 0x1a0c0bc88b30622 0xfc37c82c705fa 0xbd4529801b0a6e) (w 0x115c2f4408d8e26 0xbf434182f514a6 0x29600d85370e26 0x7e4046807b1329))) (q (q (w 0x1be416380a505ee 0x294c00d8537007e 0x2912046c71305ea 0x203c038864d11e6) (w 0x18c407481751582 0xc4427485af10da 0x234029866b1166 0x2944638377029e)) (q (w 0x14dc01f86f9058e 0x1c4c17a8a530036 0x38c033815a811b 0x15c42ab89d30aaa) (w 0x1e6c233835b14b6 0x1f3407b80f30a5a 0x265443685790f1a 0x13e42d885b30b6e)))) (q (q (q (w 0xc4404684e909f6 0x1dac163818f1166 0x294c39886c10ea6 0x7d417e868305ea) (w 0x1c4c17b82fb13be 0x14dc029803f0df2 0xcdc46240678036 0x273a046ca451056)) (q (w 0x132403788f707a2 0x24d4021808d0ee6 0x93c13182010c9a 0x17b42dc87ef0626) (w 0xbd452982fd0bee 0xfc17b82fb13be 0x19ac033851114ee 0x1d9c3aa871300a6))) (q (q (w 0x273a046c01b0a6e 0x9b402186b300de 0xed4326873d123a 0x11ac451825d08ae) (w 0x277c3b3808d08ce 0x1a0c0c782f705f6 0x144417a8a5305fa 0x6c29b80530cd6)) (q (w 0x19c2878a570e26 0xe7c29f81c4811b 0x9bc19e877909b6 0x277c3aa808d0952) (w 0x19ac38982f705f6 0x19c00d853700a6 0x53c3f68994811b 0x295c2de8337025e))))) (q (q (q (q (w 0x29dc10e850f071a 0x1be419e8511073e 0x63c17d8067007e 0xbd452982fd0d06) (w 0x14c335808d0e26 0xa82033c01b0a6e 0x296c2cf8489147a 0x1ec2358995078a)) (q (w 0x116422d857b0f9a 0x22842d785b708ae 0x19c3b3825713f6 0x1d4c0c7808d03f2) (w 0x294c17b87310d82 0x1c4c17e868305ea 0x6c29b803f0df2 0x95403a899680cf))) (q (q (w 0x29619b86e4811b 0x296c2e283c308d1 0x16dc2bd87cd0912 0x10b421583110b5e) (w 0xef402340a7858e 0x1f141318767067a 0x1dac2888a7701f6 0x1b043a9864d014e)) (q (w 0x1a0c17a8a530e62 0xfc37c871305fa 0x6c29b80530cd6 0x12a426f40b980ce) (w 0x24941e083648183 0x1d4c1da80c10ece 0x1d9a060c7310d82 0x11c52d800f124a)))) (q (q (q (w 0xc4416080c108d2 0x1f142bd85af0bda 0x29dc21180fb124e 0x1cc436087530a22) (w 0xbec4ef82f514a6 0x1c4c17e868305ee 0x19c20f803f0df2 0x6ca023c01b0a6e)) (q (w 0xed439e8767067e 0xe1c1db83c10662 0x296c2e2807d08d2 0x1f340b38489025e) (w 0x642d785b70af6 0x1094216842b0622 0x1d54023876b058e 0x294c39886c10ea6))) (q (q (w 0x1be417e868305ea 0x9b4033841f007e 0x6c29b82fb13be 0x11e05c871305ee) (w 0x146c3b5842514ed 0x19c00d85370a1e 0x18bc222841c8173 0x2042858acf10b6)) (q (w 0x1f6c290810100fa 0x23dc2e4844e8103 0x3c29a84c90a82 0xe5c05c808105ba) (w 0x80c175821b0fb6 0xbd43aa873d10ee 0xfc17b82fb13be 0x6c29b80530cd6))))))) (q (q (q (q (q (q (w 0x3e3898067083e 0xfac1c480d1147d 0x1414100844f126a 0x9b410785350a82) (w 0x144410182dd0086 0xfc17b82fb13be 0x19c20f80530cd6 0x3c03b864d0e26)) (q (w 0x6c29b804700e2 0xeec261898a8103 0x1d9c510812c8173 0x208c3e682030172) (w 0xc4400c85b50b6e 0xb1c212842d0856 0x1d5452b80810ed6 0xbd452987310ea6))) (q (q (w 0xe7c033803f0df2 0x3c03b864d04da 0xbec4ef804700e2 0x1c4c17b801b0a6e) (w 0x1dc326826d0f16 0x14dc17d89df001e 0x1c438982f70036 0x40c0e0400f808e)) (q (w 0xa62023c17512ce 0x295c3b3894704c6 0x294c3aa850f0802 0xbdc17d89df05ea) (w 0x291400d85370e26 0xb74094803714ee 0xef412084250ed6 0xf9c1f182ed14ee)))) (q (q (q (w 0x19341a680d101ba 0x2442fa8a451056 0x11c038809d0146 0x3c4ca814f126a) (w 0xfc17b82fb13be 0x6c29b80530cd6 0x3e3898067083e 0x295a01bc075014d)) (q (w 0x1d9c4ee888703b2 0x11a42b38071076a 0x115c3fe854302ea 0x26540a783fd020e) (w 0x1b043a98255006e 0x3c0fc86830e62 0x16dc3e684250032 0xfc37c82c70622))) (q (q (w 0x14c335806714c6 0x1d5400d853705fa 0xde38982f514a6 0x53c083819d02dd) (w 0xa740068550808f 0x2b3c437408181ce 0x1f41c6860b0fb6 0x4a420c83748123)) (q (w 0xed405882050412 0x115c3fe88df08d2 0x18e41d480570ec6 0x24414885bd0aa2) (w 0x64007807d0102 0xc442db87cd084a 0x298c01f86f9058e 0x1d5417e8067083e))))) (q (q (q (q (w 0x193402182f514a6 0xbdc17d89df006e 0x14dc029866b0e26 0x28a423440578036) (w 0xe1c22d882f00de 0x20c074859f0e7a 0x59415085f500e2 0x4bc0a8815302ce)) (q (w 0x1a0c39886c10ea6 0x3c0fc803f0df2 0xbf417a8a5314c6 0xbdc17d89df0086) (w 0x14dc029866b0e26 0x11c4ca80570036 0x15ec3e680370c9a 0xc4400c85af0b6e))) (q (q (w 0xb1c212842d0856 0x19c531803f0df2 0xbd452980530cd6 0x6c29b871305fa) (w 0xdc288876a806f 0xbb2023c01b0a6e 0x15e073829d02a2 0x117c2828a1511e1)) (q (w 0xff2037c32d065e 0x4a40d580490ffa 0x1f616e8a3f024e 0x16ec52280830c91) (w 0x1ec1c38773132a 0x1b043a987fd0662 0x108c0fc86f90e62 0x1f40748a770842)))) (q (q (q (w 0x11c10e806f00ae 0x298c00780370ed6 0x19ac033841f14a6 0xbec4ef803f00a6) (w 0x14dc17a82fd05ee 0x2063aa87130036 0xe0c1e6816114a9 0x1f5448488730356)) (q (w 0x14d4065854100f6 0xcac25685c90092 0x1bc02b807d0102 0x1dac16e8047043a) (w 0x298c007803f006e 0x14c3358067083e 0x294c17b82fb13be 0x14dc38982fd05ea))) (q (q (w 0x6a2007c7550036 0x6e05980b10076 0x1ed201bc08f10fd 0x3a01fc1790106) (w 0x109450c40478a32 0x14e28b800e8093 0x12e12b8a8b0095 0x193202bc187151d)) (q (w 0xe9a033c63f0a76 0x160c2e9816711ea 0x1be20885e70bc6 0x186c03dc4050381) (w 0x1f615f82c7151e 0x6f2040c50d001d 0x3c28083e10a2e 0x29f436f861a8123)))))) (q (q (q (q (q (w 0x6440c28a8f1512 0x18bc1ea8067032a 0x29e11783990fd2 0x29a059c3d91461) (w 0xb6c06540a78a7e 0x186c1838a890173 0x3060bb80570302 0x18741e683d9115d)) (q (w 0xc1c05c8a890c6a 0xdbc1b581770c36 0x12c0fc40b98662 0x104c0748ac107aa) (w 0x22bc18783d9049e 0x187c1e685b90fde 0x14ac54480670c4e 0x2a3c1638193032a))) (q (q (w 0x10940608a7d0172 0xdbc1b685170032 0x2a04007833106d6 0x151427b88750fd2) (w 0x10c30d82de8097 0x104c0748125024e 0x1f4295861f0fde 0x2a2449e814d01ce)) (q (w 0x1f653d8a810c3a 0x15c06080430c35 0x10940bb807d14fa 0x29ec540861d1512) (w 0xb6c0a6807a80fb 0x2a3c53e861b060e 0x1f40338195030a 0x10fc1ec861d1512)))) (q (q (q (w 0x113436b84510032 0x12c195838f0f56 0x29c43a854509ee 0x29ec5408177001e) (w 0x1ee49c82368097 0x244025407d9226 0x19ea025c0470102 0x256c03e4091953a)) (q (w 0x19c0c58a8900fb 0x5dc0bd8a7d031a 0x244231804a814f 0x245c1c2404b814e) (w 0x9fa036c06d00d6 0x9b413d808b010a 0x10c03680b7015e 0x24f4185830913ca))) (q (q (w 0xc1c02b8a7d027a 0x118c007814102ee 0x2a3a02bc0a70122 0x19c0ca806d860e) (w 0x15e053809100ae 0x15c544819300d9 0x12e02580a70122 0x18e40dc87c710d1)) (q (w 0x5bc0b8805d0052 0xbec08a814f05da 0x12c17e817705ea 0x15e49c85f48097) (w 0x126a02ec197100d 0x60c35e406d9032 0x2360c1808c814f 0xdf205bc187054d))))) (q (q (q (q (w 0x9544214097812e 0x1e8419d40b980ea 0xacc24281df08e2 0x176c2c283dd0192) (w 0xca42cf85910c0a 0x116c1f78a5b0b76 0x290a060c35708ce 0x27dc470852b003a)) (q (w 0x20c0fc401d809e 0x32e27f84f48193 0x34619b80770db1 0x260206dc0a11075) (w 0x9b40d640dd8206 0x179c2dc831112c6 0x12c12589a70826 0x1d0417682f7081e))) (q (q (w 0x6f41ec82f5008e 0xbf4207800f09fe 0x5d401780e902e2 0x103c08b800f0a1a) (w 0x6f2017c175008e 0xbc06b80e389c2 0x3c286840f02ea 0x20ac1f481b8805f)) (q (w 0x3c01780a3013a 0xa0a017c2ed0436 0xabc14a83f7017a 0x3c4165885d023e) (w 0x179c2d585770852 0xba075c7ef0c3e 0xbec3ad402f829e 0x11c017814f05da)))) (q (q (q (w 0x14544f8402f881e 0xac420980ed884a 0xc442d785a50fde 0x1ca421288d681df) (w 0x954076859481e7 0x3b60778a4d11ae 0x1fbc07688010825 0x14340798a4f0b5e)) (q (w 0x94c074819d07b2 0x18e4032817502e2 0x11c00781f90aa2 0xbec017840f0096) (w 0x53c176821105ea 0x3f41f4843080cb 0x19410d80dd0372 0xbc007814f05da))) (q (q (w 0x1964978384805f 0x238a076c5151531 0x1fc420940ef8b76 0x1d4c29d870881ef) (w 0x109416380f681fb 0x40629d870281ff 0xfd446941078e62 0x119c23583550716)) (q (w 0x1e343e684110a56 0x16bc2d985b70fde 0x3c2718311084a 0x3b2084c10701fa) (w 0xab4208852d090a 0xa542d287ef0f1a 0xc4445985af0b66 0xb1c00783d90212)))))))) (q (q (q (q (q (q (q (w 0x20140de40ed884a 0x3c21280ed0213 0x29ec163840f0096 0x1434023802f1502) (w 0xd6c07740ed801e 0x187429682af07ea 0xe2c0408a7b0596 0x17b430f846708d6)) (q (w 0x1b342f387ef0b56 0x3c408380fd0096 0x109c023802f1502 0xd6405e888881df) (w 0x48408f82af0e9a 0x187c2bb85ab0fde 0x14ac1c583ef0c4e 0xb2c27b879912d2))) (q (q (w 0x3c2718a7b037a 0x41c07e840f0096 0x109c0238a8101e2 0x3bc28680bd87b2) (w 0x2792077c02f001e 0x2a42085c2db05ae 0x25b413c81f9154a 0x42a088c3190c36)) (q (w 0x145454c8111060a 0x19c0408a7b084a 0x3bc544819f00fa 0x3b4547804b001e) (w 0xf64071402f805e 0x17b43f7894900fb 0x10943cf846b025e 0x3c1da808114f6)))) (q (q (q (w 0x29f407d840f0096 0x3b60238a81005e 0x9e40338a8d1521 0xc6430d824f04ee) (w 0x76424b87a281df 0x7e45448a910217 0x2a644c682db0416 0x3c2868a7b0a2a)) (q (w 0x29ec21280ef0c36 0x3c28a850d1532 0xb8c2d588e081df 0x252436585e701d6) (w 0x12c00784e3017a 0xbc53e80471502 0x3ba088c2cb0a46 0x12c0238a8101da))) (q (q (w 0x10944b440ed85ea 0x121403a81de81df 0x163c159852700ce 0x154c06284f7034e) (w 0xb0c16481bd1512 0x1ac41ec80bd003e 0x10540998131003a 0x234449388b71292)) (q (w 0x160c2d587ef0f1a 0x119c2fb85ed0bde 0x2440408a7b084a 0x3c271845708c6) (w 0x41c076840f0096 0x2a040178a7d01f6 0x30205ec04705ea 0x176429581fb0002))))) (q (q (q (q (w 0x119c235845904be 0x17b42938949082a 0x15ec3c685590bc2 0x19c048843d0afa) (w 0x3c27181a7034a 0x109407d810701fa 0x11c0888a808003 0xbd40408a7b084a)) (q (w 0x11642a3825e8223 0x249c233846b00e6 0x1fbc35885830bda 0x4d409981310bce) (w 0x1ce07d88a90826 0xf640de84f70001 0x694033809100e6 0x10940888a89034e))) (q (q (w 0x3b4207804b001e 0x41c07e80471502 0x20453d802f14fa 0x3fa000c2f5017a) (w 0x29f407d804b07b2 0x2a3c0238a81005e 0x103c02440738002 0x1cc0de84f71166)) (q (w 0x12c0078523058e 0x2a040008a8f081e 0x143453d4073808e 0x1d0a039c00f00e6) (w 0x7e429281d9007e 0x221201fc2110eca 0x34436c865300e2 0x28343a140bd866e)))) (q (q (q (w 0x86c0dc81e3017a 0xbb417d89cd007e 0x12c223844505ee 0x1ca43ae83d9081e) (w 0xbc35380fb0002 0x1d941f480470dfe 0x3c17e86890a2a 0x9bc3bd40d180e6)) (q (w 0x922076c499122a 0x1c40f181ff036e 0x3b43a180a5017a 0xfa43ae83d9081e) (w 0x27343b2800f07c2 0x2a9a052c2fb05ee 0xa401884170766 0xafc01e81290bc2))) (q (q (w 0x25ec2f586710afa 0x54c225817f11a2 0x2341768653025e 0x2940fc803f03b2) (w 0xbec17b89cd01ce 0xbf43b2868901a2 0x1cc207804b0a2a 0x3ec000872907b2)) (q (w 0x11c37f802f0d4e 0x107c04083e107d2 0x1e1435d4031801e 0x216c1e6876f0ca6) (w 0xc201ec75d076a 0x17aa018c00f09da 0xec419883830686 0x1d0c01e87db072e)))))) (q (q (q (q (q (w 0x20ea01ec75d1472 0xbdc2f589cd0cea 0xf40fc8ac70456 0x16e42c1892700e2) (w 0xf8445485e7025e 0x1dac07d894907d2 0x3c35386ff0e52 0x4017804b008e)) (q (w 0xc601883d900e6 0xc201ec7f11291 0x892018c00f0a1a 0x11241a183ab076a) (w 0x4bc3ae84570ffa 0x269c3e58314807f 0x6ac329879f04c6 0xf341b5836f0ede))) (q (q (w 0x1a9c3ae83b510b6 0x95440f408d8e52 0x23c0fc865313e2 0x2341d880710142) (w 0x11341bf83310686 0x1ca4353875d007e 0x1504457403f825e 0x261c4e6408d8656)) (q (w 0x194c17d82eb014b 0x209c041807703f2 0x1d0c19b808d0ffa 0x17ac2bd85af007e) (w 0x54c0a880cd11a2 0x13fc17e8765025e 0x3ec28185010a2a 0x1d7435386ff037a)))) (q (q (q (w 0x11c00780310a1a 0x4017840f0096 0x27ec4b7403180e6 0xe7c041874512a6) (w 0xc4c4b0403f8a2a 0x7e4100824f04da 0xe3c17d85f9007e 0x174c28a886706ee)) (q (w 0x5942bd85af0afe 0x1b0c32040bd825e 0x80412783130e4a 0x16bc05e803f03f2) (w 0x5942bf857b0ba6 0xe3c2fc8377025e 0x32201fc51510ce 0xcdc31e8827130e))) (q (q (w 0x1bdc12187f70d86 0x17e401f80fb0df6 0xddc1c782fb05d6 0x148c198846110ce) (w 0x5440a9812f0a2a 0x40258047011a 0x14042818483073e 0x148c20781bd09fe)) (q (w 0xfe039800f0062 0x240a046c45701dd 0xcac1bb838f0bf2 0xb1c04688af089a) (w 0x145401f86910d2a 0x4017804b008e 0x140424184f7073e 0xc4291840f037a))))) (q (q (q (q (w 0x183c348403f801e 0x1bac07d80f2811b 0x3265358694817b 0xdc2066c0fb1545) (w 0x2f2068c5b70f9a 0x148c06480d10622 0xbc025804708ae 0x111422380310002)) (q (w 0x145437b40bd807e 0x1fbc064c411066e 0x235c2f680fb01a3 0x2f4046842506e2) (w 0xbc0258047001e 0x115c1ec80310002 0x2f601f8445088e 0x12c00787f10191))) (q (q (w 0x11c375803f07b2 0x103c02388010002 0xc2064c0310a46 0xf438b40ed884a) (w 0x16ac30f8927003a 0x22a42f387ef0b06 0x32407d80ed1292 0x4025800f09c6)) (q (w 0xf64018807305c2 0x14544ed401d807e 0xe7c3e087ef0822 0x74212869507b2) (w 0xc4000802f0096 0x1ffa00ec00f007e 0x26c201ec523058e 0x96c1d180f901ea)))) (q (q (q (w 0x16e42c18631156a 0xef43cd85f70bda 0x148c526803d00ee 0xb1c37986ad0dda) (w 0x1374119801a807b 0x7e456382710fee 0xcdc03780710106 0xf641ea85150dee)) (q (w 0x6e37a83e107d2 0x1bec12e80d10bd9 0x1be401e82fd0036 0xf6405e802f011a) (w 0x4007804b00e6 0xc400e82c7007e 0x103c1638801008e 0x11c018801d0a46))) (q (q (w 0x2b0c13887a88037 0x1c40fc8725158e 0x17b44938a3904ba 0x179c3f7812f0b06) (w 0x3ec21289491152 0x17842128948807b 0xf43208ab50afa 0x23400d86eb01f6)) (q (w 0xfc1ec83e9003a 0xbc0258047001e 0x6e01880730002 0x14ac29382c90181) (w 0x15ec3c685590bda 0x23443f680150afa 0x13dc33e812f0d6e 0x6f44cf844f00da))))))) (q (q (q (q (q (q (w 0x103c02584e307b2 0x3ec38e87170a46 0xc421280470dd6 0x3c00080731402) (w 0x21fc3ed8942803b 0xe0c03887250d6e 0x17b422889271566 0x179c3f7812f0b06)) (q (w 0x280400e89491152 0x1c7c039804b001e 0x1c6402386eb01f6 0x421286410036) (w 0x4bc03e403d8062 0x160c3f788d11292 0x115c1b885f70bda 0x12c0078425007a))) (q (q (w 0x1bac0188523081e 0x2b4a01ec001008e 0x1fbc493841500e2 0x10942fb85ed0b06) (w 0x115c22f8371079a 0x3ec38f80310096 0x6c38c80470dd6 0x7401fc03d0002)) (q (w 0x1adc1a183b0803b 0x249c1c183d100e2 0x160c3ed84511286 0x252445485e7025e) (w 0x1bac07d871f0096 0xfc500803d008e 0x400d871900e6 0xc4212801d001e)))) (q (q (q (w 0x3dc1ec8108803b 0x148c207804b001e 0x29a401ec0fb0062 0xc429180470dde) (w 0xfe076801d0036 0x110c49286110c4d 0xe2c22c83c50b8a 0x1262036c37108d6)) (q (w 0x17bc3c6879d09ee 0x138c37b849700da 0xb34207804b001e 0x148c03982fd144e) (w 0x1bec37986ad0dda 0x145401882c7008e 0x74007803f01da 0x14041f081bc80db))) (q (q (w 0xc4291840f001e 0x15141cc88ca80df 0x12c03688b280fb 0x1fdc03e84f701da) (w 0x743ed812f016e 0x1cc50083810062 0xfc1bf8047001e 0x4bc05b87f71412)) (q (w 0x11c1bf83810fb6 0x280400e806f0062 0x1fa40078073007e 0x296c4e980b880fb) (w 0x95430885f706e2 0x21fc31e80a103f2 0x171c3fb8015006e 0x1bb41a987e910b6))))) (q (q (q (q (w 0x18ba05bc6f30d5a 0x19e405b806d100a 0x74018804b008e 0xbf40078a0101da) (w 0x1bc03e833100e6 0xf201fc03f0fd2 0xc401f803d858e 0x38a01fc0ed003a)) (q (w 0xfc00784450892 0x1b6018840f0a46 0x3d4099854704b5 0x5a40b3863d01f2) (w 0x1dfc495807111da 0x1b437986ad0dda 0xdc42fb85b90b06 0x1bd437786790ffa))) (q (q (w 0x1cc0258047001e 0x115c00e801b0062 0x7401e803f08c6 0x7601884250062) (w 0xa5424288610621 0xf6448784a10046 0x6f42c285d90c32 0xd6c27b859f0b76)) (q (w 0x14b4295838b07ea 0x17dc313837108d6 0x12c00784e30bce 0x1a4400d8523081e) (w 0x23434e86970d2a 0x11c0178001003a 0x1a543d38031084a 0x4018801d011a)))) (q (q (q (w 0x60258047005e 0x11c00085170031 0xa6c23a401b801e 0x8e3f28a38803b) (w 0x1ba2017c08d0d4d 0xb1c3b74031878e 0x136201ec6fb0e4a 0x1ce201fc4dd0412)) (q (w 0xb1c436404b84de 0x1be172824c80db 0x1ce3de82c70b4d 0x1f60a681490d6d) (w 0x1a7a046c4770359 0x19a205bc6f701f6 0x22d420986f701e2 0x1c941dd87188173))) (q (q (w 0x3061dd8710817b 0x32639f87d30ec1 0x10444a48983016d 0x2de20889db0826) (w 0xe6a068c4970b9d 0xa0400d40e39346 0x3c143801a81db 0xd8430384d281e7)) (q (w 0x63c33040f786be 0x12e442f40ff8caa 0x17442af85fd047e 0x4264a581d90bae) (w 0x1ca2088c515001d 0x17b41b881178a1a 0x6a08dc9270af6 0x45a091ca8f0d52)))))) (q (q (q (q (q (w 0x15f42f08949084a 0x23c34a846d124e 0x2752047c071013e 0x45415f812b00ca) (w 0x249c157866102ee 0x179c2c185ab0f86 0x3ec39484250826 0x2402032c71b0d2a)) (q (w 0x27e23982e9122a 0x5dc41289150e49 0x231c0b78377070a 0x1ca40328425029e) (w 0x1c40478719013e 0x1c6c14586eb0502 0x1adc01280290a2e 0x13c41ec8a8f051a))) (q (q (w 0x17c3dc40258036 0x46a012c123004a 0x1c82032c695022a 0x1c4047c1090222) (w 0x2140fc8641101a 0x115c231806512ca 0xf94375871b004a 0x1c8c00d8a8f0516)) (q (w 0x16c02f800d00e2 0x4f44fc88a4804b 0x763f4801c80b7 0x2142032c4250821) (w 0x73c4f2409f8052 0x216c01f41098396 0x7e201fc1cb111a 0x95c371411590ee)))) (q (q (q (w 0x1c04d814a822f 0x4e4042816c8237 0x1e1c2b341238332 0x152c2b0412584b2) (w 0x4a60a685de824f 0x4ae19b84250829 0x113c1bb845711b9 0x2974226412d88aa)) (q (w 0x18ac2bd83770bda 0x4b6096812f02ce 0x1d22098c2cb0561 0x123c1d841338852) (w 0x11aa09bc4df0496 0x17842f684151066 0x29b209cc57d0af6 0x226c159414b8ab2))) (q (q (w 0x20e40878658829b 0x2504091410f9122 0x2a844dd8a2c8247 0x196406b847682a7) (w 0xf5c0a9812300b6 0x2a1c09e817702de 0x3fc087830d01fe 0x5dc18683d7150e)) (q (w 0x194c03b874281af 0x19b407886fa81ff 0x48e09c8164821f 0x160c21285f71145) (w 0x29ec0338075124e 0x322033ca910102 0xe7c37d864f00f2 0x1c41d8894480eb))))) (q (q (q (q (w 0x4f613e81a08193 0x1a2203ac0750e7d 0x98415b415382f6 0x56e023811a82af) (w 0x23442be814b0035 0x514353815301f6 0x11c37f812f029e 0x28cc029875103aa)) (q (w 0x5160ab815b0bd6 0x1c405181690d4d 0x8ac17b89cc8297 0x91c0ea814c82af) (w 0x5443e28559049e 0x52c2f586a70afa 0x1c404d80a30142 0x2aa439486ff02ae))) (q (q (w 0x24c4007414b808e 0x2842f58151029b 0x1d420abc8770b42 0x54c28d814b01f6) (w 0x8b417c86a70fa2 0x24cc4e686ff101e 0x54417686770512 0x52e0ab8009001a)) (q (w 0x8ac50380a10385 0x55c33b89cd045a 0x52c0a241518296 0xbec4e6414582a2) (w 0x3ec1f287508297 0x1ca43b786f102a3 0x17c132804b0ca6 0x1d0c1268247010e)))) (q (q (q (w 0x1a9c1768931028a 0x1bfc3ae8677012e 0x1f9455a4087913a 0xa043a1818302a2) (w 0x19dc04b86a705da 0x17c0ea86ff0eba 0x7fc40e86530492 0x21c44e800703e6)) (q (w 0xbd43944087828a 0x93c1234087810e 0x52e0f1814a82a3 0x1c43e280fb108d) (w 0x19dc0a5824502a2 0x211a0a5c89d0dfe 0x261c2bd80ff124e 0x8b418989cd0b5e))) (q (q (w 0x1a9c0a2814b049e 0x3fe44e86770dfe 0x60c17c80a50ca5 0x19dc39480ff07b6) (w 0x8aa052c2f50d4e 0x21dc4e640ff813a 0x1eec052809d01fe 0x3c1768677010e)) (q (w 0x2763dd800e810f 0x29600680090036 0x1d9a06bc0d70cc1 0xa1c00740ff9392) (w 0x52e1f0800e828b 0x3a0a8c3e9001d 0x13bc007415389e6 0x56e146800e82af))))))))) (q (q (q (q (q (q (q (q (w 0x3a0afc3e5001d 0x1aac0074161911a 0x5060a0800e82d7 0x3a0b9c9a1001d) (w 0x138c0074179837a 0x32e065800e82ff 0x3a01fc03f001d 0x2934320400f804a)) (q (w 0x60e1dd88bc804b 0x626341817b0d41 0x26e20c8c1f7095d 0x9ca0c5c65d0316) (w 0xc1416981a10602 0x65c0c6863c832f 0x1bac0bd86910316 0x7da0c5c9b9031e))) (q (q (w 0x1ae0b680af00d6 0x5b653783070dd5 0x22c27280e50fed 0x2b60b880ad010a) (w 0x2b6056891309c9 0x2b4057815d00d5 0x214045819080d7 0xc24121406b80d6)) (q (w 0x5b403580430616 0x1a42021c18b02ee 0x63c0bd86eb032e 0x12c4021c0430cf2) (w 0xc1c0c986ea80d7 0x10e03580430cba 0x18f418381950dd5 0x10c31e863b0086)))) (q (q (q (w 0x8b408885288087 0x63c33d406b8102 0x8643e840ad8e02 0x64c4df40af838e) (w 0x23c00c40d781ae 0x1b4c03880530e46 0x2034045864112ca 0x34438d408f8dd6)) (q (w 0x1474394851f0e42 0xaa41df808f0a26 0x1c4265808b0c82 0x22e4b286d3101a) (w 0x22e045800f0d6d 0x27ea047c3ef1169 0x65435b40e58b72 0x74408440138026))) (q (q (w 0x161c53086f48213 0x20402980470eba 0x1a040c787e908ae 0x42417a896105fa) (w 0x4260e781d10396 0x16b20aec3c90901 0x6a0b6c46d0112 0x964515417b82a6)) (q (w 0x1be4326875f03b2 0x216c04f418b8ece 0x13f400d409f8212 0x6460848330831b) (w 0x2a0c9c1090ff9 0x4241cb400b8212 0x6860848474832f 0x246a0d2c10910cd))))) (q (q (q (q (w 0x4241a041a78212 0x6ce084885a8353 0x17e20dbc10913c1 0x4240ee41b98212) (w 0x70e0848a40837b 0x127a0e2c10907a9 0x42404b41c98212 0x72e0848372812f)) (q (w 0x12a0e6c10913a1 0x3c4098404b8212 0x59c0ac80688213 0x1a62b6855d0152) (w 0x15a4034859b069d 0x11e426084bf0b8a 0x96407b83f309a2 0x2fc093801681ef))) (q (q (w 0x59c05581af0042 0x15bc0be823d02d2 0x3dc30a855f0b06 0x8612c88a308d2) (w 0x1e0205fc4b509a1 0x17dc2f8855f1046 0x2a2010c2590042 0x8c4026859b0ada)) (q (w 0x13612c82150f7e 0x474034847b0071 0x1344269822703fa 0x2ac0b488a308d2) (w 0x15743e6860d0152 0x9642cd87950ada 0x5c23d80688073 0x5a44518469023a)))) (q (q (q (w 0x2fa00bc55d0f9a 0x5c05540698c26 0x8c410980690ada 0xc1918039047a) (w 0x13412c8021064a 0xb4321400380e2 0x121c03b83b5092a 0x174c2ff83a70742)) (q (w 0xc6c07d835d0bc6 0x1cbc3968321063a 0x23bc1ae40178222 0x1c5a010c8bb033a) (w 0x8433182c5027a 0x1c403c86970c86 0xafc18e83a713ea 0x123430085e50baa))) (q (q (w 0xc6c19086d503b2 0x20aa010c1110e5e 0x1a5c4d7814f02a6 0x3cc0258053002e) (w 0x5e1cf81070036 0x1ac050883b0015 0x6c079809d0096 0x5c39582ab0236)) (q (w 0x1c5a005c1070222 0x20413c8737058e 0x6cc0c884ab09be 0x1cac01f816b098a) (w 0x1ac15681a10042 0x16ac00d80f30502 0x4040ec848d0c06 0x1cc4237800b0daa)))))) (q (q (q (q (q (w 0xc8418d81110e5e 0xc7c18d80648017 0x1cdc46a88170e5a 0x1ccc190831b0102) (w 0x444029872f0016 0x2c02386ec8017 0x5e03888a48017 0x11ba010c0d90035)) (q (w 0x2a4404e80cb0222 0x544010800d0012 0xb60cc8a048043 0x1fd201cc1d90211) (w 0x2c002403f8016 0x1360058552800b 0xca2032c00b08b9 0x2c2cf40698016))) (q (q (w 0x2a600585c480ef 0x274a055c00b03b5 0x2c06140bf8016 0x3ce0058a1a8187) (w 0x142062c00b0189 0xac1d6400b8016 0x2a5c27e402b8066 0x146086813e8067)) (q (w 0x1b3a07bc4270811 0xe0c1a4804700c2 0xe0c0cb809b000e 0x21e40cb40618136) (w 0x1842a486bf0922 0x1861c180070136 0x26e07d89ed11a1 0x2462080c383032d)))) (q (q (q (w 0x34003816d060e 0x41e08080990112 0xa084c38302bd 0x18f437d86f90792) (w 0x1b6419989208007 0x2a0453e819300ce 0x224038806103f2 0x6408381010132)) (q (w 0xf6422880470212 0x235a033c38308aa 0x204151839d134a 0x41c0d4835106d2) (w 0x11c00381190032 0x42400681010132 0x118c0c9845507f6 0x492003c38308a2))) (q (q (w 0x1a8c31b869f03b2 0x208c0ae410d8d22 0x12d4007899b14a2 0x62c50f881f0afe) (w 0xaa403880fb124e 0x6f4088810d0006 0x118c17a81ab000e 0x224038806103f2)) (q (w 0x6408381010132 0xfec22b8109008e 0x19c1c1845508a2 0xc02980628007) (w 0x25cc23340038222 0x16dc3f787cd0826 0x255c0da40078b5e 0x1c040c38692801f))))) (q (q (q (q (w 0x18e3ef831480c3 0x192a033ca750d25 0x7e2044c721032a 0x524473409984e2) (w 0x5dc17a81018066 0x11f44ef41078036 0x1934335830305fe 0x1a840c481850302)) (q (w 0x5040c64107820e 0x256c02d807a8213 0x56c02d805680f7 0x248c0c7868300f6) (w 0x41c391890b127e 0xca02bc1770036 0xb840cf801b12b6 0xcc17a870e8067))) (q (q (w 0x1094040876a8067 0xbd454b810880b7 0x24a40c6407b88ae 0x115c20983d90036) (w 0x1a0c53f857d0bc2 0x3ec17a870f00f6 0x2a5c37c80530e96 0x1d2c02d80330d42)) (q (w 0x1e743b3407b80a6 0x2041d8876b0366 0x41e19983370e7a 0x1e3408381110ebd) (w 0xfc41f680710bde 0x13c00285db07ba 0x1054493801f0d82 0x160c46880c702fe)))) (q (q (q (w 0x17b43f784130bee 0x3ec03d805708ce 0xcc3508a970df2 0x1d2a002c0530e96) (w 0x16002805300b6 0x13dc2d5829702f1 0x7e23380ef0bee 0x1d2a019c3070d05)) (q (w 0x2a5c37c80f100a6 0x185a02dc0050cd6 0x37c1b1838b00d2 0x119c42e852d01c2) (w 0x187c08f812108d6 0x16a42d285750f9a 0x6c0bf8281055e 0x16c034c42f0596))) (q (q (w 0x19ac040876b0066 0x1d4c54b86f9000a 0x8640fc400580ae 0x16e11581f88067) (w 0x2a22005c00b1005 0x176403b407b85ea 0x9a40574077921e 0x13602681be815f)) (q (w 0x7e00f80b30bd9 0x2ce4c583710e85 0x31e07d80531431 0x1c5206fc1330cc1) (w 0x55422b80e186e2 0x22fc2bd83d90bda 0x1b12077c16302d2 0xdc2083c1af0472))))))) (q (q (q (q (q (q (w 0x7e07d8425003e 0x2892086c1b30761 0x1c5407d8425000e 0x14c02386e91432) (w 0x31c4364119825e 0x422063ca270cf2 0x11c063810988c6 0x31e08c813505c6)) (q (w 0x4661e482630ab5 0x46e26684b30305 0x1094095825d0ec1 0xb1c2298a18823b) (w 0x6c54080530502 0x2a3c063804714f6 0x1c12063ca8f030e 0x24a400d40c18182))) (q (q (w 0x38407783d908ae 0x17842f680711292 0x3ec2be857b0272 0x1629d800481df) (w 0x47e1d986d10d9d 0x2561e98095026d 0xacc15882930189 0x13e02781d900fe)) (q (w 0x72c0388221062d 0x1ec15f8169060a 0x115c034801f01de 0x11dc227882b0122) (w 0x33c06c80fb0722 0x1c1c006815101aa 0xc04029828f1432 0x2a5c37487090036)))) (q (q (q (w 0x3600280810e2a 0x16ac0b2804f02d1 0x17dc070401f8b06 0x3ec227801f08ae) (w 0xa3c50c815101b2 0x5fc00d830100a6 0x444386800d03f2 0x20454b80050dd2)) (q (w 0x118c0a0828e801b 0x34033801b0602 0x160028163152e 0x28c069800f10a5) (w 0x1453e400d8f8e 0x3e080801a800b 0x16ac01c404f800a 0x3c450c40398bce))) (q (q (w 0x244544806900a6 0x67c4f380fd14f6 0x13e02780050336 0x7c2033c3d90171) (w 0x2840fc407b846a 0x2460f181f880ff 0x7e2050c24703f1 0x9ac0fc40b98436)) (q (w 0x28e05181f8818b 0x7e2067c26d03f1 0x25640fc40d38d9e 0x3663c781f881ab) (w 0x7e2070c80f03f1 0x1b740fc40ef9312 0x48611a870a8203 0x7e2092c23502e5))))) (q (q (q (q (w 0x25c0fc41278392 0x4c63e381f8812f 0x7e209ac85703f1 0x36c0fc40dd81ba) (w 0x1be03781f881b7 0x7e2025c04b03f1 0x29240fc4087810e 0x2be05781f8826f)) (q (w 0x7e2016c02d03f1 0x340fc4095812a 0x47e08f81f8801b 0x3209cc05305e1) (w 0x5dc007400d8006 0x5c2002c005009e 0x14c0bb816f093a 0x1454b86f8801f))) (q (q (w 0x2a5c00286e90a76 0x4e404780c2800b 0x1fbc3e6825d08ca 0x14b430f86250c62) (w 0x14c383404f892e 0xaac01887010d1a 0x1da047c715000a 0x22cc2d783f50fde)) (q (w 0x1de1638a2514c2 0xb2061c80901bd 0x65406a863f0fb2 0x14380865f015a) (w 0x26404a402d82ee 0x2660ce8940812b 0xb6002802d00c1 0x93c0ea81350181)))) (q (q (q (w 0x1f3418a87bd1192 0x189c31285b90b56 0x46400c863f14ce 0x1c0454c849700a6) (w 0x6c1408a7b0e22 0x1404082ab0062 0x44438640318222 0x2043888031011e)) (q (w 0x504184828e8063 0xaac084406188c6 0x1401880ad011f 0x14c02488e48063) (w 0x14ec16380ff00ae 0x140188a8f14f6 0x2a3a018c0810222 0x31c53e40c1800a))) (q (q (w 0x112406e40c7800a 0x6b4069811f003a 0x3404a84cf022a 0x1ac15580050146) (w 0x114008400d8062 0x55c0a98061001a 0x44406087150036 0xc406380530032)) (q (w 0x8bc0b0400d8556 0x18244278101021a 0x28c2678a95022a 0x14c088806b0556) (w 0xee403b401d8062 0x1b0419b800b076e 0x3f454c804913c6 0x29ec15580190a76)))))) (q (q (q (q (q (w 0x14c08880c1001a 0x2e4f580c7003a 0x2c016853b00ad 0x360ec80728017) (w 0xa0400580c11532 0x2e53d81110036 0x14047853b0159 0x2a04040800b00ae)) (q (w 0x2e1708005808e 0x1200ec2f50009 0x514002402d85fa 0x11617780048063) (w 0x12024c2f70009 0x53c0024057813a 0x1de09d800480c3 0x12047c2ed0009))) (q (q (w 0x2e400240338066 0x2760ad8004812b 0x12056c2e70009 0x2c35740b985f6) (w 0x31e0b580048183 0x12069c14d0009 0x48400240d5933e 0x3f655f800481bf)) (q (w 0x1207fc1470009 0x21640024101824a 0x25e04b80048213 0x12086c8c70009) (w 0x2c075411984a6 0x296052800481d7 0x12043c0870009 0x144002411f8cee)))) (q (q (q (w 0x48609b800480a3 0x12057c0af0009 0x2c00f40059016 0x7e08a81268017) (w 0x48402b81510195 0x1140db80c501b6 0x6a019c0950066 0x2e400f4045815a)) (q (w 0x12400d805700fe 0x26a00fc003008a 0x1d9419b877711f2 0x17b4059811d08ae) (w 0xf420685e10ba6 0x114c2be857f0af6 0x46a01ec0fb11a2 0x1be44008497066e))) (q (q (w 0x1bec37f86f70dde 0x1094027407f8032 0x1a7c353897d005e 0xbe351868b0d32) (w 0x1c6405e88091179 0x109446b806d06ee 0xf407d812f010e 0x6c140807f005e)) (q (w 0x14c00e80810032 0x7e00f804502fe 0x11c00f801d0285 0x1d940668742803f) (w 0x2dc40084250d4e 0x1ebc228402f8032 0x2a5404881c100be 0x12c0d080a101b2))))) (q (q (q (q (w 0x11400d8031013a 0x7e023801f015e 0x1bc05c80910399 0x34c08f808f0376) (w 0x374067808c807b 0xc402b812701de 0x16c019817b0196 0xc01e813101c2)) (q (w 0x7c030846f0146 0x54c04b882a8063 0xc4030801b0092 0x3ac099401f803e) (w 0xce07186fa8063 0x7a01ec0c30e51 0x158c188401f8222 0x12e2f0802e808b))) (q (q (w 0x1ad2027c5af13f5 0xc4202dc1b1020e 0x1fac095406d859a 0x21406f406f9472) (w 0x5c2043c01f02e2 0x21604281750132 0x1992045c08b0e49 0x4a046c73b0d36)) (q (w 0x24c082897f00ba 0x4a40b781710052 0x3dc32e401382ee 0x1a9a014c8b1129e) (w 0x195c34889db0062 0x1c643f387208063 0x17633086950dd6 0x23e33282c50ddd)))) (q (q (q (w 0xf2048c0810b99 0xe633087210072 0x44402e80810e81 0x1dd201eca85003e) (w 0xa04014405d81da 0x7c04180910002 0x232014c39d0032 0xa4377808f0b4e)) (q (w 0x7c0888053073a 0xc2014c03d150a 0x14c00c89930222 0x11c0bf8a850052) (w 0xc601680d68053 0x21400780090201 0x7c06b897f00ee 0x1ca408880388013))) (q (q (w 0x7c02980190102 0x1f40b8400f8dd6 0x115c08640398116 0x3e023800e807b) (w 0x199437780f100b9 0x1a4342405d9322 0x43c3b78757005a 0x269c02e86fb0cda)) (q (w 0x20402980190012 0x1760078029003e 0x1de00082811469 0x1dc338800d0cd1) (w 0x640008281003e 0x20402980090222 0x4203bc029001e 0x13dc22b87ef00ce)))))))) (q (q (q (q (q (w 0xc44459865b0b5e 0x1bbc32e86ff0222 0x1d0402e800f00ee 0x2404089a70032) (w 0x26023802900a6 0x1c94390810b0e51 0x238a007c6610dd6 0xfc440d80bb01e6)) (q (w 0x18c34f86690826 0xac44f881d9155a 0x15cc02d8033055e 0x1e542d287ef0f1a) (w 0x1ecc2d785b30af6 0x1d04007839d04ae 0x294402240118032 0x3c00886a30df6))) (q (q (w 0x7c08880810e82 0x3e02380530032 0x68402b84ab0b45 0xc03580010092) (w 0x6406381b30372 0x11c088846f001e 0x20402984410012 0x227c06f4001950a)) (q (w 0x3e00f80610006 0x184001811300ad 0x1a433e40118036 0x14c00c86e7005a) (w 0x11c37586610e3a 0x1b82014c0810e52 0xabc08485a9134e 0xa0400780e902f6)))) (q (q (q (w 0x4008801b014a 0x2402380810e82 0x31c04f81008067 0x2940308003001e) (w 0x268c346400f803e 0x400f86fb0022 0x44437b80290e82 0x11c04080330dfe)) (q (w 0x4237800f0012 0x7401880090222 0x1ca403787208003 0x26cc06840098e32) (w 0x1bbc37b89b704ae 0x3e37586ff0df6 0x4639284970b39 0x207c014c2c713e1))) (q (q (w 0xa445840319036 0x2342011c0830046 0x194054855d017e 0xfbc19a838b0b52) (w 0xdc446482b3002a 0xa0435b8949082a 0x29400185e70bee 0x10940ec800b0036)) (q (w 0x1c7439487210012 0x3ec0bf801f0d6a 0x1cec03987428013 0x7c00d82810046) (w 0x1694027400b81f6 0x7c3b789f10566 0x5600d828101f6 0x1f344a483a50d8d))))) (q (q (q (w 0x114c2d4812f0bca 0x54163842511c2 0xc200ac01b0502 0xdc26f80c9049e) (w 0x6cc0dc84ab0686 0x5403580c70342 0x11bc00d804900ae 0x2c00180fb003e)) (q (w 0x44402980190012 0x1fc401740098102 0x16bc03680aa8017 0x18b42bd825106f6) (w 0x1bcc09781670a72 0x17c02c8a2e802b 0x8e41581a708aa 0xef431e80150386))) (q (w 0x2c1ec812d076a 0x26dc37c86eb0002 0x1bc07a800f066e 0x1bdc04086ff0dde) (w 0x14c00c801f0222 0x2e00d80490012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,152),(1,1695883),(2,10671538318),(3,11843503298048497549334),(4,7084369466301759094815),(5,510089331340244617819169488927),(6,36573806365385932407169056),(7,41210936217151953296274312369000595503),(8,4868253717377280569879586197069862),(9,932350686653530145),(11,87971601817615),(12,14362787926),(13,178),(14,193),(15,46),(16,16107331696),(17,63476280303140985443131537),(18,9150449851753615007760),(19,569517707961641409315949715604),(21,936862535503896711),(22,157),(23,846825948758482372528396550226),(27,1085481323139833991),(28,72542633447265416302870592),(30,13557293149),(31,264949393471234821048244518918),(33,12214255649),(35,183),(36,181),(37,1042420474965572455962458177618),(38,2028401908288117789427740214116358),(40,105563519238177),(41,215),(43,12013617286),(48,1302683),(55,299612622557006382263531986966),(58,39881505337842623694847602782835703855),(61,1035927981128998959),(63,614090803521191651589010931744),(64,249),(66,7896026206101379883147),(67,5903674260600002846854),(68,1035933477075992609),(79,1085484072321605767),(82,147),(83,2398328957002448101393),(85,255045873156951779398740230154),(92,173),(96,55012028466725677159202870),(99,1851605),(106,14765670557),(114,1950120765420855328),(126,87421443268753),(127,1080951332146298992),(128,84671657459759),(130,105563586428961),(132,14765670559),(136,231),(139,34155991723241357808361504),(140,14094516383),(145,512550096377762540878668447766),(150,7747992842361058353166),(156,704545),(161,12886196257),(165,1745107),(169,1728691),(200,14228750536),(210,14094516424),(217,132505379938511),(220,9150670554528199868616),(225,1085466478256726161),(226,132505379938449),(289,819754099772031030),(334,116560246309013),(340,1080969473349263407),(377,1950094375933706257),(440,1585333595462623264),(458,111611974221965),(567,1884387),(722,3383607),(735,1035908187906162790),(737,1080944184179867760),(746,3514703),(761,4169432583401271197713),(766,3449191),(776,238048629882912),(790,23879015370781403396653070),(802,927847086018904097),(819,36572404367797585294180384),(838,299615645461891771489036132384),(839,3894678253593903689401101198688392),(860,927821796849270862),(925,8486430115490425069607),(978,36573843430029008950460454),(983,16175046832),(987,932333094467477639),(991,14508844018487257410519054),(1001,255041945181199821217651351566),(1024,1117010367546597430),(1033,1508772401461723168),(1045,115462546604170),(1103,932332544376094855),(1104,414379548592177184),(1107,19647110851799450076315670),(1142,7637771781922016583734),(1161,87421443252359),(1189,12322888959833657434129),(1192,1504264403250921486),(1197,87971601784979),(1211,131955220938833),(1243,7600878300365559554063),(1272,9150620988537844391975),(1277,1441214007527989280),(1319,96723215973965195295186976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xe9c12880550155 0x15f42e8861102ce 0xcdc017804b0bce 0xdec02640158032) (w 0x8a014c62d0f7e 0x18f40e18029025e 0xf6409683b5077a 0x2c166803f002a)) (q (w 0x1bcc356800103ae 0x3c4db86f90dd6 0x1bc07a80f9066e 0x1bdc04086ff0dde) (w 0x14c00c801f0222 0x2e00d80490012 0x12540e181c509bd 0x1bac05387a50c7a))) (q (q (w 0x1bbc19b88010dfe 0x20400780c70dee 0x7c00480530032 0x6c024811108de) (w 0x12dc1d3400f8016 0x166c2fe85d5091a 0xb3401f823f0b2e 0x1bcc005800f059e)) (q (w 0xcdc4db86f90dd6 0x1bbc03780f501f2 0x44437b80810dfe 0x240298019003e) (w 0x7c00389fa8017 0x1c0978122800f 0x2d40d18394800f 0xac0ff81c70162)))) (q (q (q (w 0x401d801f00f6 0x9c01680e6801f 0x56000814b087e 0x6941bf80c70321) (w 0x3a401a8343002a 0x23b401d800f000e 0x17cc15f83b50c7a 0x7c24b868d022e)) (q (w 0x1bdc37f846f0002 0x12402988010032 0xc00d8057014a 0x35414e868e800f) (w 0x12ac26f820502a6 0xdc422b80b90486 0x10431e82f30bee 0x6cc04f81b9006e))) (q (q (w 0x15c00386fb018e 0x11bc000801b0092 0x1bfc375801f0222 0x2402980190102) (w 0x1a7a003c00b0006 0x6c1408111001a 0x1a9c34a8691003e 0x50c0238081000e)) (q (w 0x11a41bb803c800f 0x3942eb85f712a2 0x2e081889e8013 0x18f401280e9114d) (w 0x240388079000a 0x1612b801b0502 0xe001800b0201 0x244c07f80850b85))))) (q (q (q (q (w 0x18400140098042 0x142001c001003e 0x2e0bb80130f6e 0x30403883bb0fa5) (w 0x2140b885bf0d72 0x3f4489819d003e 0x42006c0190002 0x1c84394871903b2)) (q (w 0x184043400f8dd6 0x40ce891301fa 0x1cec3334011800e 0x1d403f80050e86) (w 0x6c02982810032 0x4440038977001e 0x7c04080110552 0x22002c0070006))) (q (q (w 0x32004c00100a6 0x2401c825700a2 0x14c088801f1226 0x140bb895b0016) (w 0x1f4a004c0070002 0x4143228977002e 0x2c00480890552 0x140bb81390086)) (q (w 0x4440038001003e 0xef4409894a8003 0x1c8432087190e52 0x16944f882b2800b) (w 0x22842d78801084a 0x3a41278019149e 0x17c22b81750f5e 0x54c41581190212)))) (q (q (w 0x14000800700c2 0x4404080530032 0x6c140801f0222 0x400180068003) (w 0x401681048003 0xe80470022 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z998 82),(R u98 Z2154 98),Z3791⟩,⟨Z318,Z1235,(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨Z542,(R u126 (R u94 Z1539 94) 126),(R u126 Z2997 126),Z4050⟩,⟨(R u48 Z784 48),(R u109 Z1887 109),Z3465,(R u48 Z784 48)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1074 u117 117),(R u48 Z2224 48),Z3860⟩,⟨Z345,(R u94 (R u82 Z1325 82) 94),Z2670,(R Z3976 u117 117)⟩,⟨Z590,(R u34 (R u1 Z1669 1) 34),(R u123 Z3068 123),Z4073⟩,⟨Z811,(R (R Z1979 u47 47) u55 55),Z3560,Z811⟩⟩,⟨⟨Z176,Z1158,(R Z2272 u112 112),Z3903⟩,⟨(R u1 Z420 1),Z1395,Z2757,(R Z4007 u117 117)⟩,⟨(R u109 Z651 109),Z1778,(R u126 (R u94 Z3222 94) 126),Z4111⟩,⟨(R u82 Z901 82),(R u48 Z2025 48),Z3637,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1200,(R u126 (R u109 Z2363 109) 126),Z3925⟩,⟨Z472,Z1447,(R Z2911 u128 128),(R Z4029 u117 117)⟩,⟨Z719,(R u34 Z1814 34),Z3352,Z4154⟩,⟨Z948,(R u109 Z2096 109),Z3719,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1009 82),(R u98 Z2161 98),Z3817⟩,⟨Z330,Z1273,(R (R Z2616 u55 55) u59 59),Z3959⟩,⟨Z546,(R u126 (R u94 Z1545 94) 126),(R u126 Z3010 126),Z4057⟩,⟨Z789,(R u34 Z1910 34),Z3495,Z789⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1103 82),Z2233,Z3866⟩,⟨Z377,(R u82 Z1334 82),Z2691,Z3981⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R (R Z3093 u59 59) u64 64),Z4077⟩,⟨(R Z826 u112 112),Z1988,Z3578,(R Z826 u112 112)⟩⟩,⟨⟨Z187,(R (R Z1179 u95 95) u119 119),(R u109 Z2311 109),Z3911⟩,⟨(R u1 Z426 1),Z1403,(R Z2802 u117 117),Z4011⟩,⟨(R u109 Z657 109),Z1789,Z3318,Z4118⟩,⟨(R u82 Z907 82),(R u48 Z2031 48),Z3644,(R u82 Z907 82)⟩⟩,⟨⟨(R Z272 u2 2),Z1212,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3934⟩,⟨Z512,(R u94 Z1479 94),(R u61 Z2919 61),Z4034⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1829 98),Z3380,(R Z4159 u117 117)⟩,⟨Z960,(R u109 Z2109 109),Z3745,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1023,(R (R Z2191 u47 47) u59 59),Z3830⟩,⟨Z334,Z1285,(R u123 Z2640 123),Z3964⟩,⟨Z555,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u127 (R u123 Z3050 123) 127),Z4061⟩,⟨(R u48 Z795 48),(R u98 Z1936 98),Z3506,(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z129 65),(R u94 (R u82 Z1120 82) 94),Z2252,Z3881⟩,⟨Z402,(R (R Z1366 u31 31) u59 59),(R u61 Z2705 61),Z3985⟩,⟨Z619,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z3100 123),(R Z4093 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2009 u111 111) u119 119),Z3615,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1184,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3915⟩,⟨(R u65 Z441 65),Z1413,(R (R Z2883 u55 55) u64 64),Z4018⟩,⟨(R u109 Z663 109),(R Z1796 u97 97),Z3324,Z4122⟩,⟨(R u82 Z914 82),Z2044,Z3683,(R u82 Z914 82)⟩⟩,⟨⟨Z300,Z1218,(R Z2538 u97 97),Z3938⟩,⟨Z522,(R u94 Z1528 94),Z2948,Z4039⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1839 98),Z3420,Z4165⟩,⟨Z965,(R u34 Z2125 34),Z3761,Z965⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1051,Z2211,Z3848⟩,⟨Z341,(R u18 Z1308 18),Z2653,Z3969⟩,⟨Z564,(R (R Z1657 u95 95) u128 128),(R u127 (R u123 Z3057 123) 127),Z4067⟩,⟨Z805,(R u98 Z1943 98),Z3540,Z805⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1151 u31 31) u55 55),Z2259,Z3899⟩,⟨Z406,(R u123 Z1382 123),(R u61 Z2718 61),Z3994⟩,⟨Z646,Z1768,(R u63 (R u61 Z3137 61) 63),Z4103⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2016 48),Z3619,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1192,(R u48 Z2342 48),Z3921⟩,⟨(R u65 Z449 65),Z1436,(R (R Z2906 u119 119) u128 128),Z4023⟩,⟨Z680,(R u34 Z1803 34),Z3333,Z4147⟩,⟨Z935,Z2064,Z3697,Z935⟩⟩,⟨⟨Z310,Z1226,(R u34 (R u18 Z2560 18) 34),Z3944⟩,⟨Z530,(R u94 Z1534 94),Z2968,(R Z4045 u117 117)⟩,⟨Z780,Z1855,Z3452,Z780⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3774,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1000 82),(R u98 Z2157 98),Z3792⟩,⟨Z320,Z1260,(R u98 (R u82 Z2587 82) 98),(R Z3956 u117 117)⟩,⟨Z543,(R u94 Z1540 94),(R u126 Z2998 126),Z4051⟩,⟨Z785,(R u109 Z1893 109),Z3467,Z785⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1082 18),(R u48 Z2228 48),Z3861⟩,⟨Z346,(R u82 Z1328 82),Z2679,Z3977⟩,⟨Z612,(R u34 Z1714 34),Z3071,(R Z4074 u117 117)⟩,⟨Z814,(R (R Z1982 u47 47) u55 55),Z3561,Z814⟩⟩,⟨⟨Z184,Z1161,(R Z2274 u112 112),Z3904⟩,⟨(R u1 Z421 1),Z1398,(R Z2778 u62 62),(R Z4008 u117 117)⟩,⟨Z652,Z1779,(R u126 (R u94 Z3223 94) 126),Z4112⟩,⟨(R u82 Z902 82),(R u48 Z2026 48),Z3639,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1202,(R u126 (R u109 Z2365 109) 126),Z3926⟩,⟨(R Z483 u2 2),(R u61 Z1466 61),Z2912,Z4030⟩,⟨Z724,(R u34 Z1815 34),Z3353,Z4155⟩,⟨Z949,(R u109 Z2097 109),Z3721,Z949⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1011 82),(R u98 Z2163 98),Z3823⟩,⟨Z331,Z1274,(R (R Z2619 u55 55) u59 59),Z3961⟩,⟨Z547,(R u126 (R u94 Z1546 94) 126),Z3015,Z4058⟩,⟨(R u48 Z790 48),(R u34 Z1916 34),Z3496,(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z126 65),(R u94 (R u82 Z1107 82) 94),(R u48 Z2235 48),Z3868⟩,⟨Z378,Z1341,Z2692,Z3982⟩,⟨Z616,(R u98 Z1735 98),(R (R Z3094 u59 59) u64 64),Z4079⟩,⟨(R Z827 u112 112),(R (R Z2005 u111 111) u119 119),Z3579,(R Z827 u112 112)⟩⟩,⟨⟨Z194,(R (R Z1180 u95 95) u119 119),(R u109 Z2320 109),Z3912⟩,⟨(R u65 Z434 65),Z1404,Z2859,Z4012⟩,⟨Z658,Z1790,Z3319,(R Z4119 u117 117)⟩,⟨(R u82 Z909 82),Z2040,Z3651,(R u82 Z909 82)⟩⟩,⟨⟨Z275,Z1213,(R (R u48 (R Z2460 u47 47) 48) u64 64),(R Z3935 u117 117)⟩,⟨Z513,(R u94 Z1481 94),(R u61 Z2931 61),Z4035⟩,⟨(R Z771 u95 95),(R u98 Z1836 98),Z3395,(R Z4160 u117 117)⟩,⟨Z962,(R Z2114 u97 97),Z3756,Z962⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1027,(R (R Z2193 u47 47) u59 59),Z3831⟩,⟨Z335,(R u18 Z1290 18),(R Z2643 u119 119),Z3965⟩,⟨Z556,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u127 (R u123 Z3051 123) 127),Z4062⟩,⟨(R u48 Z796 48),(R u98 Z1937 98),Z3521,(R u48 Z796 48)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),Z2253,Z3895⟩,⟨Z403,(R (R Z1367 u31 31) u59 59),(R u61 Z2708 61),Z3986⟩,⟨Z620,Z1746,(R u123 Z3101 123),Z4095⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),Z3616,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1187,(R (R u109 Z2327 109) u125 125),Z3916⟩,⟨(R u65 Z443 65),Z1426,(R (R Z2884 u55 55) u64 64),Z4019⟩,⟨(R u109 Z664 109),Z1799,Z3325,(R Z4143 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2047,Z3684,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z305,Z1222,(R (R Z2539 u97 97) u117 117),Z3940⟩,⟨Z524,(R u94 Z1529 94),(R u123 Z2954 123),Z4042⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1840 98),Z3434,(R (R Z775 u95 95) u111 111)⟩,⟨Z967,(R u34 Z2128 34),Z3762,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1063,(R u123 Z2212 123),Z3849⟩,⟨Z342,(R u94 (R u82 Z1319 82) 94),Z2655,Z3970⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3061 123) 127),Z4068⟩,⟨Z806,(R u98 Z1948 98),Z3542,Z806⟩⟩,⟨⟨Z172,(R (R Z1153 u31 31) u55 55),Z2265,Z3900⟩,⟨(R u1 Z411 1),(R u123 Z1383 123),(R u61 Z2720 61),Z3995⟩,⟨Z647,Z1769,(R u63 (R u61 Z3139 61) 63),Z4108⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2019 48),Z3620,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1196,(R u48 Z2344 48),Z3922⟩,⟨(R u65 Z450 65),Z1437,(R (R Z2907 u119 119) u128 128),Z4026⟩,⟨(R Z692 u30 30),(R u34 Z1811 34),Z3335,Z4148⟩,⟨Z936,Z2068,Z3703,Z936⟩⟩,⟨⟨Z314,Z1227,(R u34 (R u18 Z2561 18) 34),Z3945⟩,⟨Z531,(R u126 (R u94 Z1535 94) 126),Z2969,Z4046⟩,⟨(R u48 Z781 48),Z1868,Z3460,(R u48 Z781 48)⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3784,(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1007 82),(R u98 Z2158 98),Z3799⟩,⟨Z328,Z1267,Z2604,Z3957⟩,⟨Z544,(R u126 (R u94 Z1541 94) 126),(R u126 Z3003 126),Z4053⟩,⟨(R u48 Z786 48),(R (R Z1901 u97 97) u117 117),Z3488,(R u48 Z786 48)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1089 18),(R u48 Z2229 48),Z3863⟩,⟨Z353,(R u94 (R u82 Z1331 82) 94),Z2680,Z3978⟩,⟨Z613,(R u34 Z1715 34),Z3091,Z4075⟩,⟨Z815,(R (R Z1983 u47 47) u55 55),Z3572,Z815⟩⟩,⟨⟨Z185,(R Z1176 u95 95),(R u109 Z2307 109),Z3906⟩,⟨(R u1 Z423 1),Z1400,(R u126 Z2793 126),Z4009⟩,⟨(R u109 Z654 109),Z1781,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4116⟩,⟨(R u82 Z903 82),(R u48 Z2028 48),Z3641,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1210,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3928⟩,⟨Z486,(R u61 Z1467 61),(R u61 Z2917 61),Z4031⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1826 98),Z3359,Z4156⟩,⟨Z950,(R u109 Z2102 109),Z3722,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1012 82),Z2166,Z3826⟩,⟨Z332,Z1280,(R (R Z2620 u55 55) u59 59),Z3962⟩,⟨Z550,Z1606,(R u127 (R u123 Z3045 123) 127),Z4059⟩,⟨(R u48 Z792 48),(R u34 Z1922 34),Z3500,(R u48 Z792 48)⟩⟩,⟨⟨(R u65 Z127 65),(R u94 (R u82 Z1113 82) 94),(R u48 Z2240 48),Z3872⟩,⟨Z383,(R (R Z1363 u31 31) u59 59),Z2693,Z3983⟩,⟨Z617,(R u98 Z1736 98),(R (R Z3096 u59 59) u64 64),Z4081⟩,⟨(R Z829 u112 112),(R Z2006 u111 111),Z3613,(R Z829 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1181 u95 95) u119 119),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3913 u117 117)⟩,⟨(R u65 Z437 65),Z1407,(R (R Z2880 u55 55) u64 64),Z4014⟩,⟨(R u109 Z659 109),Z1791,Z3321,Z4120⟩,⟨(R u82 Z910 82),Z2041,Z3670,(R u82 Z910 82)⟩⟩,⟨⟨Z288,Z1214,Z2513,Z3936⟩,⟨Z518,(R (R Z1499 u95 95) u125 125),(R u123 Z2941 123),Z4036⟩,⟨(R Z772 u111 111),(R u98 Z1837 98),Z3397,Z4162⟩,⟨Z963,Z2117,Z3758,Z963⟩⟩⟩,⟨⟨⟨Z88,Z1039,(R (R Z2195 u47 47) u59 59),Z3832⟩,⟨Z336,(R u18 Z1297 18),Z2647,Z3966⟩,⟨Z557,(R (R Z1631 u31 31) u64 64),(R u127 (R u123 Z3055 123) 127),Z4063⟩,⟨(R u48 Z797 48),(R u98 Z1938 98),Z3536,(R u48 Z797 48)⟩⟩,⟨⟨Z139,Z1129,Z2257,Z3896⟩,⟨Z404,(R u123 Z1371 123),(R u61 Z2709 61),Z3987⟩,⟨Z621,Z1754,(R Z3123 u128 128),Z4097⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3617,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1190,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3918⟩,⟨(R u65 Z446 65),Z1428,Z2897,Z4020⟩,⟨Z665,(R u34 Z1800 34),Z3327,(R Z4144 u117 117)⟩,⟨Z917,Z2053,Z3686,Z917⟩⟩,⟨⟨Z308,Z1224,(R u34 (R u18 Z2551 18) 34),Z3942⟩,⟨Z525,(R u126 (R u94 Z1530 94) 126),(R Z2963 u125 125),Z4043⟩,⟨(R (R Z776 u95 95) u111 111),Z1850,Z3437,(R (R Z776 u95 95) u111 111)⟩,⟨Z970,(R u34 Z2134 34),Z3763,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1071 u117 117),(R Z2218 u111 111),Z3854⟩,⟨Z343,(R u82 Z1322 82),Z2656,Z3973⟩,⟨Z574,(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3062 123) 127),Z4071⟩,⟨Z808,(R u98 Z1950 98),Z3543,Z808⟩⟩,⟨⟨Z173,(R (R Z1154 u31 31) u55 55),Z2269,Z3901⟩,⟨(R u1 Z414 1),(R Z1388 u95 95),Z2753,Z3996⟩,⟨(R u109 Z648 109),Z1770,(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4109 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2020 48),Z3632,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1197,(R (R Z2354 u45 45) u62 62),Z3923⟩,⟨(R u65 Z452 65),Z1440,(R (R Z2909 u119 119) u128 128),Z4027⟩,⟨(R u94 Z705 94),(R u34 Z1812 34),Z3337,Z4150⟩,⟨Z938,(R Z2089 u45 45),Z3706,Z938⟩⟩,⟨⟨Z315,Z1228,(R u98 (R u82 Z2577 82) 98),Z3946⟩,⟨Z539,(R u126 (R u94 Z1536 94) 126),(R Z2990 u62 62),Z4047⟩,⟨Z782,(R Z1877 u45 45),Z3463,Z782⟩,⟨(R u18 Z986 18),(R u98 Z2151 98),Z3787,(R u18 Z986 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1008 82),(R u98 Z2160 98),Z3813⟩,⟨Z329,Z1268,(R (R Z2615 u55 55) u59 59),Z3958⟩,⟨Z545,(R u126 (R u94 Z1542 94) 126),(R u126 Z3004 126),Z4054⟩,⟨(R u48 Z787 48),Z1905,Z3493,(R u48 Z787 48)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1095 18),(R u48 Z2230 48),Z3864⟩,⟨Z374,(R u94 (R u82 Z1332 82) 94),Z2690,Z3979⟩,⟨Z614,(R u34 Z1723 34),(R (R Z3092 u59 59) u64 64),Z4076⟩,⟨Z820,(R (R Z1984 u47 47) u55 55),Z3575,Z820⟩⟩,⟨⟨Z186,(R (R Z1177 u95 95) u119 119),(R u109 Z2309 109),Z3907⟩,⟨(R u1 Z424 1),Z1401,(R u126 Z2794 126),Z4010⟩,⟨Z656,Z1782,Z3317,Z4117⟩,⟨(R u82 Z906 82),(R u48 Z2029 48),Z3642,(R u82 Z906 82)⟩⟩,⟨⟨Z255,Z1211,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3929⟩,⟨(R Z510 u66 66),(R u94 Z1478 94),(R u61 Z2918 61),Z4032⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1827 98),Z3375,(R Z4158 u117 117)⟩,⟨Z951,(R u109 Z2103 109),Z3724,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1021,Z2170,Z3829⟩,⟨Z333,Z1282,Z2630,Z3963⟩,⟨Z551,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u127 (R u123 Z3049 123) 127),(R Z4060 u117 117)⟩,⟨(R u48 Z793 48),(R u98 Z1932 98),Z3505,(R u48 Z793 48)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),(R u48 Z2242 48),Z3875⟩,⟨Z401,(R (R Z1364 u31 31) u59 59),Z2697,Z3984⟩,⟨Z618,(R u98 Z1739 98),(R u123 Z3099 123),Z4091⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2008 u111 111) u119 119),Z3614,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1182,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3914⟩,⟨(R u65 Z440 65),Z1412,(R (R Z2881 u55 55) u64 64),Z4017⟩,⟨(R u109 Z660 109),(R Z1794 u97 97),Z3323,Z4121⟩,⟨(R u82 Z912 82),Z2043,Z3680,(R u82 Z912 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1215,(R (R Z2537 u97 97) u117 117),Z3937⟩,⟨Z519,(R u94 Z1527 94),(R u123 Z2942 123),Z4038⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1838 98),Z3399,Z4163⟩,⟨Z964,(R u34 Z2122 34),Z3760,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1048,(R (R Z2196 u47 47) u59 59),Z3847⟩,⟨Z340,(R u18 Z1303 18),Z2652,Z3967⟩,⟨Z562,(R u94 Z1646 94),(R u127 (R u123 Z3056 123) 127),Z4065⟩,⟨Z804,(R u98 Z1942 98),Z3539,Z804⟩⟩,⟨⟨Z141,Z1135,Z2258,Z3897⟩,⟨Z405,Z1381,(R u61 Z2717 61),Z3988⟩,⟨Z645,Z1763,(R u63 (R u61 Z3135 61) 63),Z4099⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2013 48),Z3618,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1191,Z2329,Z3919⟩,⟨(R u65 Z447 65),Z1432,Z2901,Z4022⟩,⟨Z678,(R u34 Z1802 34),Z3328,Z4145⟩,⟨Z924,Z2056,Z3688,Z924⟩⟩,⟨⟨Z309,Z1225,(R u34 (R u18 Z2557 18) 34),Z3943⟩,⟨Z529,(R u126 (R u94 Z1533 94) 126),Z2965,Z4044⟩,⟨Z777,Z1852,Z3439,Z777⟩,⟨(R u18 Z973 18),(R u34 Z2137 34),Z3764,(R u18 Z973 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1072 u117 117),Z2223,Z3858⟩,⟨Z344,(R u82 Z1323 82),Z2664,Z3975⟩,⟨Z588,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3063 123) 127),Z4072⟩,⟨Z809,Z1958,Z3559,Z809⟩⟩,⟨⟨Z175,(R (R Z1155 u31 31) u55 55),(R Z2270 u112 112),Z3902⟩,⟨(R u1 Z417 1),Z1394,Z2756,Z4006⟩,⟨Z650,Z1777,(R u126 (R u94 Z3221 94) 126),Z4110⟩,⟨(R u18 (R Z900 u2 2) 18),Z2021,Z3635,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1199,(R u126 (R u109 Z2361 109) 126),Z3924⟩,⟨Z471,Z1442,(R (R Z2910 u119 119) u128 128),Z4028⟩,⟨(R u94 Z716 94),(R u34 Z1813 34),Z3339,(R Z4153 u117 117)⟩,⟨Z940,(R u109 Z2091 109),Z3716,Z940⟩⟩,⟨⟨Z317,Z1230,(R u98 (R u82 Z2583 82) 98),Z3950⟩,⟨Z541,(R u94 Z1538 94),(R u126 Z2992 126),Z4048⟩,⟨Z783,(R u109 Z1880 109),Z3464,Z783⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3789,(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

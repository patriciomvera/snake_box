import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2395568 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342586) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 14832771277) (lf 2039929)) (node (node (lf 3154370575) (lf 133057014022256) (lf 3154370575) (lf 3154370575)) (lf 1360113478899417102) (lf 122609976631495) (lf 3522863)) (node (lf 100615985504407) (lf 1396146674501828630) (lf 14967038111) (lf 3539313)) (node (lf 1288047087694594070) (lf 12953460897) (lf 9150666052579048063144) (lf 133051376877596))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 7583965201) (lf 876635)) (node (lf 88520417992841) (lf 62126769446953) (lf 66526426882073) (lf 3178821)) (node (lf 31337759301641) (lf 66524816023607) (lf 123709890961569) (lf 9663963152)) (node (lf 35736342749213) (lf 1679561) (lf 13429720636300764741676) (lf 136350046027806))) (node (node (node (lf 900812294652502150) (lf 128657222615126) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 1728595) (lf 3326211)) (node (lf 14161191059) (lf 132503030800529) (lf 136903762026649) (lf 3359063)) (node (lf 32437673631771) (lf 136901614297241) (lf 1908965) (lf 136349106503696)) (node (lf 53330676293657) (lf 1035937878814244998) (lf 1080995317913796782) (lf 16107462768))) (node (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 783720904639398026) (lf 14832836821) (lf 3359007)) (node (lf 1237015) (lf 1089970077883973778) (lf 1810525) (lf 3309923)) (node (lf 85772310036618) (lf 1414162721943142426) (lf 8781695141208057757862) (lf 86871887822876)) (node (lf 106113677861009) (lf 1663051) (lf 134706483716275) (lf 12214550582)))) (node (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (lf 1482925) (lf 15906480269) (lf 1693419988130267192)) (node (lf 96216999387271) (lf 792729753094504590) (lf 8191327264458147414166) (lf 3473719)) (node (lf 118209782161559) (lf 101717107957911) (lf 1585320401323098192) (lf 3424633)) (node (lf 122606352326807) (lf 614467) (lf 1925227) (lf 10603675678))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (lf 127005338427527) (lf 132506252353741) (lf 2007277)) (node (lf 7674566190327676371080) (lf 132503030849709) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 119307817394327) (lf 66524279119897) (lf 1013431976446263456) (lf 9664151568)) (node (lf 53328528793625) (lf 1876173) (lf 15906726093) (lf 475171))) (node (node (node (lf 11476770955) (lf 15033172058) (lf 11476770955) (lf 11476770955)) (lf 12416524425) (lf 50033618214931) (lf 3514795)) (node (lf 12013756563) (lf 8855301943827497320592) (lf 136903761928345) (lf 3539287)) (node (lf 32437539397643) (lf 106115288604825) (lf 1612345848116297798) (lf 100065759117336)) (node (lf 123705863954589) (lf 5973286921) (lf 1657386792527724592) (lf 100067235512366))) (node (node (node (lf 918828892453707914) (lf 16108003440) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 14832803989) (lf 3490079)) (node (lf 47830836387863) (lf 1482931) (lf 53332555702301) (lf 3457383)) (node (lf 121506840682651) (lf 1581229) (lf 66528037642343) (lf 10469457948)) (node (lf 8264866511433774596240) (lf 99740291233316286277107722) (lf 134156727894194) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 183623811121166) (lf 136904835801273)) (node (lf 711647915559436422) (lf 1071952929991475342) (lf 999917328870719638) (lf 3350935)) (node (lf 100615985488007) (lf 101167352135846) (lf 1585320401054597152) (lf 3539321)) (node (lf 8191075032088930599054) (lf 1663171) (lf 130307900334251) (lf 117658348077086))) (node (node (node (lf 84122371432583) (lf 16241942642) (lf 84122371432583) (lf 84122371432583)) (lf 8486322021408760414342) (lf 123709085524113) (lf 1958111)) (node (lf 7674638256168252833928) (lf 106114751783057) (lf 123709622509769) (lf 3244363)) (node (lf 7969714099905612644488) (lf 106115288719541) (lf 133606435250403) (lf 117657408552976)) (node (lf 18143888220177) (lf 5839069255) (lf 15906480301) (lf 1597603))) (node (node (node (lf 13624369291) (lf 15704342618) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 963886882651390098) (lf 3244301)) (node (lf 15944596496403) (lf 32439284441139) (lf 9150593986187708924056) (lf 3318163)) (node (lf 50029859659795) (lf 7084382990303170461848) (lf 131407277777123) (lf 117657945423896)) (node (lf 106113677910161) (lf 13490512009) (lf 132507057856689) (lf 11677679662))) (node (node (node (lf 2080514063) (lf 16644874360) (lf 2080514063) (lf 2080514063)) (lf 1450157) (lf 1540279456911474758) (lf 3260709)) (node (lf 30238650327047) (lf 12416622741) (lf 15101305037) (lf 3244397)) (node (lf 14832378013) (lf 105565197271196) (lf 132506789404873) (lf 117658213859356)) (node (lf 811043) (lf 6241755211) (lf 13724904574675183108148) (lf 548922)))) (node (node (node (node (lf 1543626759) (lf 128655746220096) (lf 1543626759) (lf 1543626759)) (lf 88859811120682653817520134) (lf 7583965261) (lf 136904768684216)) (node (lf 783713206178758790) (lf 35737416622097) (lf 53332287348809) (lf 3473729)) (node (lf 7895918115861830975622) (lf 100617260679318) (lf 123710025179345) (lf 3383707)) (node (lf 999886538786652302) (lf 11953940565911115726914) (lf 1071986469458493610) (lf 15369224222))) (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 1008921229187940496) (lf 3195139)) (node (lf 3422773267) (lf 132504104607917) (lf 119311441666201) (lf 3457359)) (node (lf 7969822190145161560200) (lf 106115288719513) (lf 860261) (lf 126453501706256)) (node (lf 53328528777233) (lf 6912794631) (lf 16175194287) (lf 1335386))) (node (node (node (lf 9887797121270329483274) (lf 15033213024) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96218878664843) (lf 6241853525) (lf 3522833)) (node (lf 99516339658901) (lf 100617462112403) (lf 6241869851) (lf 3490145)) (node (lf 87421711769747) (lf 9150449853405299277976) (lf 131407143526599) (lf 126454038577176)) (node (lf 106113677893785) (lf 15638143177) (lf 1085498367650955440) (lf 12214288438))) (node (node (node (lf 3154239499) (lf 136354877866086) (lf 3154239499) (lf 3154239499)) (lf 1941677) (lf 122610110882003) (lf 3359023)) (node (lf 87421443301523) (lf 16443154581) (lf 14832738461) (lf 3441009)) (node (lf 8117288054694580748428) (lf 175926222913568) (lf 136905372803273) (lf 15369207836)) (node (lf 1859747) (lf 14027432139) (lf 16443662549) (lf 15033172026))))) (node (node (node (node (node (lf 1138823) (lf 16107044922) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 14027432077) (lf 66528306077753)) (node (node (lf 87420906365067) (lf 136355548954736) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899384334) (lf 122609976631447) (lf 3277107)) (node (lf 118208171548823) (lf 1396146674501730326) (lf 123160269340830) (lf 3309941)) (node (lf 1288047087694594062) (lf 106115288670369) (lf 8855486620552901755048) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 62128917192781) (lf 876603)) (node (lf 97316511015049) (lf 62126769446929) (lf 66526963769429) (lf 3195205)) (node (lf 48929945346057) (lf 66524279136297) (lf 1013431976714764496) (lf 10939924496)) (node (lf 53328528793629) (lf 1745097) (lf 16175177963) (lf 11678277678))) (node (node (node (lf 5033287691) (lf 131955757547606) (lf 5033287691) (lf 5033287691)) (lf 12416589993) (lf 50033618231379) (lf 3350935)) (node (lf 10403111059) (lf 132504104607889) (lf 136904298930377) (lf 3424599)) (node (lf 50029859676187) (lf 106115288703129) (lf 1941733) (lf 85772107743256)) (node (lf 53330676293649) (lf 1035945575395639430) (lf 1974385) (lf 16241680498))) (node (node (node (lf 112710479126669) (lf 133055940280416) (lf 112710479126669) (lf 112710479126669)) (lf 1053936882281627786) (lf 16443449557) (lf 3408159)) (node (lf 17044108140563) (lf 3825639475) (lf 53332555817037) (lf 3342691)) (node (lf 1286173) (lf 12953493661) (lf 1071984270166769830) (lf 10469269532)) (node (lf 123705863905425) (lf 6107537483) (lf 134706483585203) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (lf 1876141) (lf 8707854109071898132620) (lf 1693419988130136120)) (node (lf 96217938927759) (lf 1071953480082866342) (lf 999917878962176150) (lf 3506487)) (node (lf 100615985488019) (lf 101717107859607) (lf 12986944727638820388896) (lf 3449251)) (node (lf 122606218076303) (lf 680003) (lf 59930564976683) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 1876163) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 123709085556881) (lf 2007261)) (node (lf 7674638247921714299016) (lf 106114751783081) (lf 123709622509781) (lf 3342661)) (node (lf 101715631349909) (lf 66524816023593) (lf 1013430876934635680) (lf 105562780467216)) (node (lf 35736342749201) (lf 1876181) (lf 15906726061) (lf 1335354))) (node (node (node (lf 10403045515) (lf 827482) (lf 10403045515) (lf 10403045515)) (lf 15637881001) (lf 102158438020455122562727954) (lf 3547567)) (node (lf 14161240211) (lf 8855301943827497287824) (lf 9150593986187843240136) (lf 3211609)) (node (lf 50029725442059) (lf 136902151184553) (lf 1612345848116297766) (lf 10201022488)) (node (lf 88521357598865) (lf 14027399367) (lf 1657386792259289136) (lf 11677417518))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 16443416725) (lf 3522847)) (node (lf 47832447000599) (lf 12148170901) (lf 12839352759550854397980) (lf 3506535)) (node (lf 10537361557) (lf 1581213) (lf 66527500755017) (lf 105563585773596)) (node (lf 8265006124671624773784) (lf 129206375243915) (lf 134156727763122) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 12885729344) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 183623408467982) (lf 136905574121688)) (node (lf 783705509597364358) (lf 1450033) (lf 1777753) (lf 3375425)) (node (lf 118208171532423) (lf 101167352135830) (lf 123710025212121) (lf 3187075)) (node (lf 999887088878043286) (lf 1728707) (lf 129207851638955) (lf 10603937822))) (node (node (node (lf 92919001325703) (lf 16643981379) (lf 92919001325703) (lf 92919001325703)) (lf 1384489) (lf 132505178546321) (lf 1949918)) (node (lf 1543675923) (lf 132504104607919) (lf 136904298930391) (lf 3342667)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 8634112179769926238370) (lf 9664413712)) (node (lf 35736342732825) (lf 6912811079) (lf 8855504637150434525356) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 16107044954) (lf 13624500363) (lf 13624500363)) (lf 32438747504683) (lf 1744981) (lf 3293453)) (node (lf 29139004497941) (lf 32439284424723) (lf 6241869907) (lf 3375457)) (node (lf 32437673615371) (lf 9150449853405433594024) (lf 128108608643239) (lf 10201284632)) (node (lf 123705863954577) (lf 14564335817) (lf 1085498367919587536) (lf 123156980039726))) (node (node (node (lf 3154255887) (lf 128658296356966) (lf 3154255887) (lf 3154255887)) (lf 11879686285) (lf 1540279456911474710) (lf 3309861)) (node (lf 47832447049751) (lf 16443187381) (lf 123709890863261) (lf 3342701)) (node (lf 121506572181645) (lf 1581121) (lf 132506789404841) (lf 10469720092)) (node (lf 1368227) (lf 7315497035) (lf 16712114419) (lf 1597498)))) (node (node (node (node (lf 2617434119) (lf 131954281152576) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 6510223433) (lf 942187)) (node (lf 1187857) (lf 62126769446959) (lf 66526963769431) (lf 3506497)) (node (lf 7896026205551422750854) (lf 1515577) (lf 123710025179297) (lf 83572547584016)) (node (lf 1318945) (lf 1646787) (lf 1062978719843958954) (lf 126454441230366))) (node (node (node (lf 110512261177481) (lf 14362124374) (lf 110512261177481) (lf 110512261177481)) (lf 11879653543) (lf 1080978823225868432) (lf 3227907)) (node (lf 10134659219) (lf 132503030833297) (lf 136903762043033) (lf 3490127)) (node (lf 1269787) (lf 136902151184567) (lf 893029) (lf 128652524994576)) (node (lf 53330676293661) (lf 127008023060679) (lf 16040943847) (lf 15033172003))) (node (node (node (lf 9887797121271134789642) (lf 15369764960) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129204361732267) (lf 14564368595) (lf 3211543)) (node (lf 117108525703317) (lf 133602945179827) (lf 6107586635) (lf 3514795)) (node (lf 87421711769739) (lf 3959840811) (lf 131407143297191) (lf 128653061865496)) (node (lf 123705863938201) (lf 14564270217) (lf 1085497268139327664) (lf 105565330604086))) (node (node (node (lf 25840603750407) (lf 131957099724906) (lf 25840603750407) (lf 25840603750407)) (lf 1433647) (lf 119311441748119) (lf 3440943)) (node (lf 100615582834835) (lf 1499191) (lf 1008927826794610844) (lf 3457393)) (node (lf 1302559) (lf 1441187618644951072) (lf 136905372803241) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 16443662517) (lf 827450))))) (node (node (node (node (node (lf 1204359) (lf 16241279034) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 15906611405) (lf 66527500640313)) (node (node (lf 96216999387275) (lf 136355683172466) (lf 96216999387275) (lf 96216999387275)) (lf 1360112928808026126) (lf 122609976533143) (lf 3359031)) (node (lf 100615582834823) (lf 1396146124410372118) (lf 1843297) (lf 3252619)) (node (lf 1288047087694561294) (lf 106115221553312) (lf 9150634525732254580904) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 737347) (lf 13355835527) (lf 13355835527)) (lf 100617059360903) (lf 62128917192777) (lf 745531)) (node (lf 97317584773257) (lf 106114751783085) (lf 66526963769417) (lf 3227973)) (node (lf 119307280507029) (lf 66524279136281) (lf 1013431976714764448) (lf 95667175669776)) (node (lf 18144022437905) (lf 1876169) (lf 132507057873101) (lf 12214255651))) (node (node (node (lf 5033517067) (lf 133055269191766) (lf 5033517067) (lf 5033517067)) (lf 11879653513) (lf 47834460741651) (lf 3449251)) (node (lf 12013723795) (lf 8855301943827497320616) (lf 123709622395033) (lf 3473751)) (node (lf 32437539397651) (lf 136902151184565) (lf 2007269) (lf 86871619387416)) (node (lf 88521357631641) (lf 5973286983) (lf 1657386792527921232) (lf 16643981347))) (node (node (node (lf 112711552868493) (lf 136354475212896) (lf 112711552868493) (lf 112711552868493)) (lf 3288703019) (lf 14564368533) (lf 3440927)) (node (lf 17044108140551) (lf 7852204085) (lf 53332555816989) (lf 3359079)) (node (lf 10478164982626875818004) (lf 1581237) (lf 1071983720075411622) (lf 10940022812)) (node (lf 123708011454617) (lf 7181393995) (lf 133605898215603) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 117660629778496) (lf 1335435) (lf 1335435)) (lf 1876149) (lf 183623811153990) (lf 1693419987324829752)) (node (lf 96217938911371) (lf 1071953480082866318) (lf 972895731106496662) (lf 3522871)) (node (lf 118208171532435) (lf 100617327796375) (lf 1585320401323098144) (lf 3473785)) (node (lf 122606218043535) (lf 811075) (lf 7181262891) (lf 10603749406))) (node (node (node (lf 1122313) (lf 15705071722) (lf 1122313) (lf 1122313)) (lf 6715398561535624495238) (lf 132505178579089) (lf 1941725)) (node (lf 7674638256168252850316) (lf 97318524493969) (lf 136903762043093) (lf 3162443)) (node (lf 101715094446217) (lf 66524816023577) (lf 1859683) (lf 9664225296)) (node (lf 53328528793617) (lf 1026937276964864194) (lf 16175177933) (lf 12885426211))) (node (node (node (lf 11476787339) (lf 1876058) (lf 11476787339) (lf 11476787339)) (lf 15637749897) (lf 133605092925651) (lf 3383707)) (node (lf 14161436819) (lf 8855301943827363070096) (lf 8265118743802991411352) (lf 3277145)) (node (lf 50031738724379) (lf 136902151184537) (lf 1612345848116068390) (lf 105563317338136)) (node (lf 106113677910169) (lf 14564270279) (lf 132507192074449) (lf 105564793733166))) (node (node (node (lf 1140973575) (lf 16242221170) (lf 1140973575) (lf 1140973575)) (lf 1417387) (lf 9003002018649834406036) (lf 3178789)) (node (lf 30238650327059) (lf 16443154611) (lf 15101305045) (lf 3539303)) (node (lf 121506572230805) (lf 1482909) (lf 66528037642281) (lf 10469531676)) (node (lf 8265006124671624773776) (lf 112163810721930) (lf 133605831098546) (lf 136351656640566)))) (node (node (node (node (lf 873787397950750854) (lf 15369502784) (lf 873787397950750854) (lf 873787397950750854)) (lf 56628540203047) (lf 1712209) (lf 136905574121656)) (node (lf 783713206245908618) (lf 35737416622125) (lf 53332287348821) (lf 3408193)) (node (lf 118209782210711) (lf 828762948696850582) (lf 123710025212113) (lf 3219847)) (node (lf 999887088878043278) (lf 1859779) (lf 1071986469458690250) (lf 123155906297886))) (node (node (node (lf 110511187370119) (lf 16644595832) (lf 110511187370119) (lf 110511187370119)) (lf 2751782921) (lf 132506252353681) (lf 3162371)) (node (lf 1812127763) (lf 132503030849681) (lf 123709622509721) (lf 3359055)) (node (lf 7969822186296669536392) (lf 136901614297269) (lf 8929260084949279064226) (lf 123154966773776)) (node (lf 53328528777241) (lf 6912925767) (lf 16175194347) (lf 14362632278))) (node (node (node (lf 15944059559947) (lf 16241279066) (lf 15944059559947) (lf 15944059559947)) (lf 32438747488267) (lf 6241820755) (lf 3457297)) (node (lf 86321931657363) (lf 63225878470707) (lf 6241869899) (lf 3440993)) (node (lf 50029859659787) (lf 9150449853405433594008) (lf 131407277777063) (lf 123155503644696)) (node (lf 123708011454623) (lf 15638077641) (lf 1085498367919587504) (lf 15369355310))) (node (node (node (lf 25840603750411) (lf 131956831289446) (lf 25840603750411) (lf 25840603750411)) (lf 15906250925) (lf 1540279456911376406) (lf 3326245)) (node (lf 47832446984199) (lf 1482901) (lf 15101304989) (lf 3285391)) (node (lf 14832345237) (lf 175926222979120) (lf 136904835915977) (lf 123155772080156)) (node (lf 1400995) (lf 7315628109) (lf 136905641320661) (lf 14362001466)))) (node (node (node (node (lf 9597689991) (lf 133053792796736) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 7584096337) (lf 942171)) (node (lf 82209907429036952849072140) (lf 62125695688721) (lf 53332287348761) (lf 3522881)) (node (lf 1253401) (lf 35737953558581) (lf 123710025113761) (lf 85771570872336)) (node (lf 18144022470681) (lf 1679555) (lf 1071985919098699946) (lf 128653464518686))) (node (node (node (lf 110512261243017) (lf 15369683030) (lf 110512261243017) (lf 110512261243017)) (lf 12416524455) (lf 1080987069898653840) (lf 3285391)) (node (lf 10403094675) (lf 106114751733905) (lf 136904298930389) (lf 3539279)) (node (lf 17044376608787) (lf 101717107875993) (lf 958565) (lf 131951059927056)) (node (lf 35736342700049) (lf 118210990497927) (lf 16040943791) (lf 15033720928))) (node (node (node (lf 95117487743115) (lf 126458870415456) (lf 95117487743115) (lf 95117487743115)) (lf 129204227498123) (lf 14832804051) (lf 3391773)) (node (lf 954862087519248530) (lf 133602945163411) (lf 6107586587) (lf 3539297)) (node (lf 86871888846994) (lf 3959840795) (lf 1071984270166999238) (lf 131951596797976)) (node (lf 123705863938193) (lf 15638012041) (lf 1990771) (lf 13087719478))) (node (node (node (lf 2080497671) (lf 133056611369066) (lf 2080497671) (lf 2080497671)) (lf 26941189316623) (lf 122610110881991) (lf 3457327)) (node (lf 118207768879251) (lf 31339772698647) (lf 15101321431) (lf 3482023)) (node (lf 17044242358287) (lf 12953526449) (lf 132506789159081) (lf 128653330300956)) (node (lf 1384611) (lf 15906480331) (lf 16712114389) (lf 1876026))))) (node (node (node (node (node (lf 1335431) (lf 16643981370) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 14832738445) (lf 1693419988130267224)) (node (lf 87420906365063) (lf 97318524477583) (lf 999917878962176198) (lf 3424567)) (node (lf 118207768879239) (lf 101717107957927) (lf 53332555735073) (lf 3375481)) (node (lf 1288046537603203086) (lf 581699) (lf 9150666052578913616040) (lf 100066161770526))) (node (node (node (lf 11208417415) (lf 1597530) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 62128917192721) (lf 16443613405)) (node (lf 6493974569610265067656) (lf 97318524526737) (lf 66526963769369) (lf 3260741)) (node (lf 101715631349911) (lf 66524816023605) (lf 1013431976714698912) (lf 100065222246416)) (node (lf 35736342749209) (lf 1745101) (lf 132507057873069) (lf 12215148598))) (node (node (node (lf 9597722763) (lf 136353804124246) (lf 9597722763) (lf 9597722763)) (lf 15637815465) (lf 63228026216531) (lf 3482023)) (node (lf 14161207443) (lf 8855234388183685070992) (lf 136904298930329) (lf 3490135)) (node (lf 50029725442067) (lf 136901614280857) (lf 1892455) (lf 10939990040)) (node (lf 88521357631633) (lf 7047159881) (lf 1657386792527921200) (lf 16644333688))) (node (node (node (lf 774704907479523466) (lf 15705350250) (lf 774704907479523466) (lf 774704907479523466)) (lf 3020251149) (lf 16443482325) (lf 3473695)) (node (lf 30238650343447) (lf 12416622771) (lf 53332555767837) (lf 3424615)) (node (lf 10478164982626875817996) (lf 12953428125) (lf 1908841) (lf 100066027552796)) (node (lf 123708011454609) (lf 6107521035) (lf 134156727894226) (lf 126456051843126)))) (node (node (node (node (lf 1597579) (lf 12885639232) (lf 1597579) (lf 1597579)) (lf 1026919682631073954) (lf 183623811153934) (lf 136905641238713)) (node (lf 96217938911367) (lf 1071953480082833550) (lf 999917878962077846) (lf 3391803)) (node (lf 118209782145171) (lf 828762948696850582) (lf 1585320401323032608) (lf 3506553)) (node (lf 720663361889681550) (lf 1630403) (lf 131407546245347) (lf 13087522846))) (node (node (node (lf 9740205152083657170950) (lf 16107724912) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8486285992611741450374) (lf 132506252353737) (lf 16376496348)) (node (lf 7674638256168252850312) (lf 132503030849705) (lf 119311441764505) (lf 3195211)) (node (lf 6789122479188201341064) (lf 66524279021593) (lf 106994141370980030466244642) (lf 13087408144)) (node (lf 53330676293663) (lf 1630279) (lf 16175177901) (lf 12886237248))) (node (node (node (lf 13624270987) (lf 15435874394) (lf 13624270987) (lf 13624270987)) (lf 8560118009301034123400) (lf 133605092909203) (lf 3227913)) (node (lf 7748434236364146507923) (lf 1466419) (lf 9150562459341049888920) (lf 3244381)) (node (lf 32437673615379) (lf 136901614182553) (lf 1612345298024710182) (lf 13087473688)) (node (lf 123705863954585) (lf 15638012103) (lf 132507057856721) (lf 13087653934))) (node (node (node (lf 25840603766799) (lf 16643981413) (lf 25840603766799) (lf 25840603766799)) (lf 15906218155) (lf 1761367) (lf 3227941)) (node (lf 47832446984211) (lf 1515701) (lf 123709890928797) (lf 3178861)) (node (lf 10537361549) (lf 1417373) (lf 136905372803303) (lf 13087506460)) (node (lf 319523) (lf 1679437) (lf 2007157) (lf 12885426234)))) (node (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 6510223437) (lf 136905573990584)) (node (lf 783713206245908614) (lf 35737416622121) (lf 66526426882133) (lf 3440961)) (node (lf 118209782145159) (lf 101167352037526) (lf 123710025212065) (lf 3416479)) (node (lf 999887088878010510) (lf 696397) (lf 1071986469458690218) (lf 10604027934))) (node (node (node (lf 92919001391241) (lf 14362034262) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 1080987069898653896) (lf 3187075)) (node (lf 5570224147) (lf 106114751766673) (lf 136903762043081) (lf 3440975)) (node (lf 7969822190145161576584) (lf 106115288719529) (lf 827491) (lf 15369109520)) (node (lf 35736342732817) (lf 5839052807) (lf 16175194343) (lf 737315))) (node (node (node (lf 24740957921293) (lf 16643981402) (lf 24740957921293) (lf 24740957921293)) (lf 58827831894059) (lf 7852433491) (lf 3490065)) (node (lf 99516071190675) (lf 92487031319405306755432466) (lf 51133398212635) (lf 3473761)) (node (lf 50031738740763) (lf 9150449853405433495704) (lf 128108608413863) (lf 15369175064)) (node (lf 88521223381137) (lf 14027399305) (lf 1085498367919390896) (lf 131953073193006))) (node (node (node (lf 2080497675) (lf 133056342933606) (lf 2080497675) (lf 2080497675)) (lf 1417357) (lf 1540278906820018198) (lf 3211559)) (node (lf 84023517546404981246148614) (lf 2007221) (lf 14832803997) (lf 3375473)) (node (lf 14832345229) (lf 175926222979104) (lf 136904835915945) (lf 10469810204)) (node (lf 1466531) (lf 6241755149) (lf 136905641320629) (lf 737338)))) (node (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 6510223377) (lf 942139)) (node (lf 82209907429036952849072136) (lf 62126769446957) (lf 66526426882121) (lf 3547567)) (node (lf 48929945346069) (lf 35737953558553) (lf 123709890961617) (lf 86871082516496)) (node (lf 18144022470673) (lf 1745091) (lf 1941613) (lf 131951999451166))) (node (node (node (lf 756688309946753158) (lf 126458199326806) (lf 756688309946753158) (lf 756688309946753158)) (lf 11342766217) (lf 1080987069898621072) (lf 3293443)) (node (lf 12013707411) (lf 132504104607913) (lf 123709622493337) (lf 3342675)) (node (lf 17044376608779) (lf 136901614297257) (lf 1876195) (lf 133050571571216)) (node (lf 53328528744465) (lf 963880284776317062) (lf 16040911023) (lf 15704809578))) (node (node (node (lf 112710479093899) (lf 128657893703776) (lf 112710479093899) (lf 112710479093899)) (lf 129204361715851) (lf 16443416787) (lf 3522845)) (node (lf 954862087519273109) (lf 819754100241744018) (lf 6107521051) (lf 3162467)) (node (lf 86871888846986) (lf 3959775259) (lf 1071984270166999206) (lf 136349643374616)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 134706483716307) (lf 117659958689846))) (node (node (node (lf 3154239495) (lf 136355146301546) (lf 3154239495) (lf 3154239495)) (lf 1360113478899417126) (lf 122610110881943) (lf 3506479)) (node (lf 87421443301511) (lf 1396146674501828646) (lf 15101321375) (lf 3506545)) (node (lf 10551681742394114621454) (lf 12953526433) (lf 136904835670185) (lf 131951865233436)) (node (lf 1417379) (lf 13758980237) (lf 16712114357) (lf 15435874362))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4e39a829d0fa5 0x1f3229dc53b0b41 0x1caa443c29d0546 0x1c9644387250536) (w 0xeb2443c41d0819 0x1c942e5488987a6 0x223638c86e49117 0x1c64330488f8d26)) (q (w 0x604449c6931123 0x225e385867a912b 0x15a443248998dce 0x129c3ac489b90ba) (w 0x227e38c8692913b 0x220c43084a70eb9 0x1824323870c9143 0x192c34e470d8dd2))) (q (q (w 0x1b9c38586648d3b 0x21e444e885c9147 0xdec324869a913b 0x1c2c38448a58cd2) (w 0x1824454c697114f 0x1c2438586f89157 0x55c3fc48ad8b96 0x22c6298855c915f)) (q (w 0x19e2459c4b90759 0x224438348b58e32 0x1c2438586d4916f 0x182c45cc5110e13) (w 0x22f60d785109177 0x1b4a45fc5690c0d 0x230e0c288c19122 0x1b4a462c7190e0d)))) (q (q (q (w 0x223438348c78e32 0x21d421387389193 0x233632386e89197 0x1a1233cc89f0cf1) (w 0x1c342a5489f918a 0x231612085868e1b 0x1bda467c3f91111 0x192c33548d18e32)) (q (w 0x1bc2469c1830cd7 0x168433788d58e0a 0x168446a86a491af 0x1b6c32b45a18732) (w 0x235610a827e8caf 0xa8c21388ad117d 0x177c2ca48ad8ad2 0x236e45a86f691b3))) (q (q (w 0x1dfa46ec29b06f5 0x199a46fc85309ca 0x1652470c67d0dfa 0x123a471c391072a) (w 0x188c3fb48e5820e 0x55c0c148e78c42 0x222e2b4888a91d3 0x23ae0d781ab0e69)) (q (w 0x1d4427281c50ee1 0x143c24d84a7106e 0x172a476c19b0a22 0x1bdc1bd85110c0a) (w 0x662477c6930da6 0xc8417f48f1822a 0xf2c1e9848e91e7 0x23de46886e491eb))))) (q (q (q (q (w 0x166247cc3cb0781 0x123a47dc28d009e 0x60a2adc6330ab6 0x1a4c1bb48fd91c2) (w 0xb9c16f464d8c9a 0x7640ed881091ff 0x240e2d185d29203 0x17aa482c4bb0c31)) (q (w 0x168c2ca49078be6 0xde444981849213 0x243626285289217 0x65a487c36b0fdd) (w 0x1ed400a49118206 0x1b6c36c47b59046 0x143c489c69b1047 0x245e37e86b8922b))) (q (q (w 0x14a248cc2bf0709 0x1b6c35d491b885e 0x1a1a48ec67f0d77 0x2304287491f8c8a) (w 0x1a3e38b868e9243 0x1ee641387b90029 0x5248ac91506f1 0x523d7c80b0f5e)) (q (w 0x523dec7bd1052 0x56c3d5c7f30f56 0x190c355482982b2 0xeb2491c6750732) (w 0x22ca492c4f109da 0x191c33e48b3895e 0x249e34c82830cfb 0x24a6105820d06e1)))) (q (q (q (w 0x5760af800b02b9 0xc0a0afc7190d09 0x22a43054685913e 0x24b60af86929257) (w 0xc0c497c6490d15 0x151431749318cd2 0x1c2c36149338a86 0x11d449ac6650d87)) (q (w 0x24e638c86c0926f 0x247c332493b8e0e 0x172c3258700927b 0x19a44978304927f) (w 0x1f743d38014925f 0xce4080812e8f4f 0x192e32586808fbb 0x11d44a0c6c30d6d))) (q (q (w 0x89c18c49438822 0x1f7c24d87ec928b 0x24e436949478fc6 0x19a632486689293) (w 0x1f8c408832110c9 0x192436c850e9297 0x253649b817e8c93 0x19c416b863d0d05)) (q (w 0x18f6350839885af 0x190e0fd86430ce9 0x652338c6c108e9 0x17cc30b4675811a) (w 0x253e27e86328d07 0x1b4a4a8c1cd0fb9 0x254e2878283116a 0xc624aac91306f1)))))) (q (q (q (q (q (w 0x12424abc1f303ee 0x7ea4acc38f0726 0x17cc2f448d791ae 0x2576298859692b7) (w 0x1b4c4afc7190d69 0x258e29885ec92c3 0x184a4b2c6e70a99 0x245c33349678be6)) (q (w 0x25924b5c41112d3 0x16b42eb46458c8a 0x1a1e44b868692cb 0xbd4234817501b9) (w 0x25b64b58184912f 0x21424b7c9370309 0x25c647388010c4a 0x14944b9c0bb112d))) (q (q (w 0x1ada4bac139026e 0x250c3c849778e16 0x2f40b580dc9287 0x25d40c9846505ea) (w 0x79427f81010fba 0x16fc2b147dd8672 0x89c1484975844e 0xe3c1ca856492f3)) (q (w 0x25f62b4854c92f7 0x172a452c8a50309 0x25b44a148f791ee 0x1e8c3e780149287) (w 0x25644ab80148f47 0x11a40b680dc8f9f 0xbac06e416d817a 0x14fc2a285e692af)))) (q (q (q (w 0xa0c470818492db 0x8be0f9822e92ff 0x175c2ea83d50b09 0x15042a286149303) (w 0xf4c1ec85d89307 0x261e32386fa930b 0x262613682790b31 0xd561ab820506a9)) (q (w 0xd4a1abc29906f5 0x213a4c5c2030412 0xf7a4c6c7e1042a 0x1a1c142498f8496) (w 0x264638986348d0f 0x264e0fd80010cda 0xde24cac46501b9 0x19e41bc49978d26))) (q (q (w 0x18d400049998502 0x227c30646358c6e 0x9ac13146378606 0xc7c190875e913f) (w 0x2676192860a9337 0x14d24cfc2150a9d 0x1a2229ac1f90a7e 0x236c14149a18c8e)) (q (w 0x2696190837a9347 0x165a4d3c5690c19 0x234435a49a98b46 0x191e323869891a3) (w 0x1bea4d5c5ef0c5d 0x168c31746478c8e 0x26b6190878a8df7 0x24b61bb892d0601))))) (q (q (q (q (w 0x18ba4d5c59f1355 0x9c414649af85ee 0x8ec14649b184da 0x1ba64d086e89367) (w 0x15224d0c3db049d 0x1c4c35649b58ace 0x26de0ea81928d5b 0x26e61e883cf049d)) (q (w 0x1cf24ddc5d91035 0x9ec14d87d70532 0x26f6192881e8faf 0x1822385c70b0dcd) (w 0x11841d646858d0a 0x175c1238584937f 0x12c41d649c18ba6 0x9c41b844ab8956))) (q (q (w 0x271626183ac9387 0xeb24e3c20306b1 0x80c16449c988ba 0x1ba418142c98596) (w 0x92c2c142cb8a9a 0x1862374c6130c2e 0x24fc34049cb848e 0xc4c11e822e8d03)) (q (w 0x64c064893f8632 0x1d1c00a49cd8216 0xbbc1c247478e9e 0xaf402080a8939f) (w 0x1a824e8c083015a 0x1a861cc80011322 0x14ca4c8c2e905bd 0x14924e9c5bf0b7a)))) (q (q (q (w 0x524eac48b08ba 0x10bc1d641fd83fa 0x2766041819493af 0x14924edc52d0bd1) (w 0xe9c26785290802 0x233c29249dd8742 0x248c0fd48cf8a4e 0x277e13883849247)) (q (w 0x278629383d30a49 0x1dc24f1c4630c5d 0x6524f2c837029a 0x14ca4f3c08303a6) (w 0xec1d645338a7e 0xf341df403b840e 0x27ae4aa850c93d3 0x1f424f6c4270a21))) (q (q (w 0x1bfa3e5c7cb0c4a 0x22cc47246ff8db6 0x119e23385e691cb 0x27be2bf84b70c25) (w 0x27c6309824b0c2d 0x214a16bc2d703f5 0x101c05549f38c4a 0x16ec4ae40ab8802)) (q (w 0x60449a847292bb 0x27de460850c93eb 0xc4a4fcc0e90301 0x10ac29342d985b2) (w 0xf9c35049fb83ce 0x14c42f343e387c6 0xc0449e818487cf 0x24ae49583768d43))))))) (q (q (q (q (q (q (w 0x148c29281dd0875 0x181a4fec3a70746 0x17624ffc5670bde 0x1442500c6310ade) (w 0x602501c4751292 0x18c44674a0582ae 0x131425f83ac919f 0x12f625e89c4940f)) (q (w 0x14424e2c42913ad 0x28260c189d79182 0x602505c071083e 0x22e43064a0d8282) (w 0x1d0a45cc569094e 0x102507c71b033e 0x284605880ad003a 0x65a4d9c9b30521))) (q (q (w 0x1bfc36c4a138396 0x285620e85c88dff 0x63a50bc41d0a1d 0x103250cc0830396) (w 0x198250dc51112c2 0x24f4180464d8c9a 0x11cc49a8184927b 0x287e4eb8180943b)) (q (w 0x602510c41d0b89 0x288e0798937926e 0x1442512c17b0a05 0xaf41c24a278836) (w 0x19c638c86709453 0x884515c33d062d 0x1aae35583988443 0xc40974a2d882e)))) (q (q (q (w 0x28c6015855e945f 0x18ca519c52d0b39 0x1b6c3634a358b1e 0x28de0f185288d8f) (w 0xdda51cc3c1090d 0x28f636e8a3b8d3a 0x122a346c69f0d19 0x142251fc4870052)) (q (w 0xc12520c5c50dfe 0x28fc51c4a438d1a 0x28fe2d483ac9473 0xc441898027045d) (w 0x291e1da8470948b 0x18ca524c0f30301 0x15a42a44a4b8b6a 0x293e1218316949b))) (q (q (w 0xc42528c6c308e5 0x16ec3194a53866e 0x1a96352839894ab 0x23162ae88c50ac9) (w 0x179a52bc56f0c25 0x17cc3174a598be6 0x29760d1892094b7 0x17aa52fc2410b05)) (q (w 0x1422530c5f705b6 0x13424a4c4751292 0x298e24384910212 0x1682354c6a90731) (w 0x1c243034a6584d2 0x29a621685d694cf 0x1c420789610a1d 0x103a535c41f035a))))) (q (q (q (q (w 0x29be2878a6d89aa 0x1c6437e86d30d72 0xf8a330c6610cce 0x15ac00d84490886) (w 0x15242a7840d08e2 0x1c6437586b50d82 0x252436c86d30db6 0x60a1f1c3b50a12)) (q (w 0x110e35c86fd0cce 0xc02224c0710822 0x16d44e0456b81e6 0x1ae606d846c8d6b) (w 0xfb2360ca3d0a19 0x1b662cb859500a6 0x1b6e30688a906ed 0x18ba373c9770dcd))) (q (q (w 0x1b9238cc5f909da 0x118429446e5918e 0x138428448c78a4e 0x29c6492862e92ef) (w 0x174a539c3b5110d 0x12c0cb4a758ade 0x29e63188a778326 0xc4253dc0710305)) (q (w 0x185a53ec313004e 0xe5429a4a7f8676 0x255e05f89568a6b 0xb82299c1f90a65) (w 0x7cc11642e183ee 0x11461c98450845b 0xefa1e1c38f0785 0x7d413043bf871e)))) (q (q (q (w 0x98e0fa826284c3 0x8c21f6c39107d9 0xe3c1e0423183e6 0xb7e0fb82de8783) (w 0x16022d9c5430b65 0x15042c145818a82 0x161e2a085868b07 0x23fa2c2c5410b09)) (q (w 0x7d444f48ff83ee 0x274e0fc89d2913f 0x17c24f4c38f13d1 0xe241f445f18a7a) (w 0x112e1c5844a87d3 0x14ba0f7c1ef0431 0x13fc4f3421983e2 0x88608282208a5f))) (q (q (w 0x264247cc38f11f1 0xe44467499183ee 0x279e27789fc919f 0x21f1c49b07c5) (w 0x1904000463f8c7e 0x18e631c80008c83 0x7ea000c63b0001 0x19bc0fd463b8cda)) (q (w 0x7ee33981fa8cdb 0xe62337c6a30731 0x1c5c32e43998d4e 0x195637e86548cbb) (w 0x197a32cc69f0cb1 0x1c4c36f465f8d3e 0x1a7e38a86ae8ce7 0x19ba31cc7150c71)))))) (q (q (q (q (q (w 0x1c14327466f8e2a 0x638280008c9f 0x1a92336c7050cd9 0x1bd41cc46a38e0a) (w 0x194e36886528733 0x1aa231fc6d10c7d 0x1a4432046a58da2 0x7ce0f980148c83)) (q (w 0x52100c2010029 0x7d400a41f983f2 0x7de0fb801483eb 0x520ffc1ff0029) (w 0x1f0c00a46918f0a 0x1aa63e080148d4f 0x52357c7650029 0x1efc00a46d18f8e))) (q (q (w 0x5639180148dbf 0x83a003c007041d 0x44107400d801a 0x83e3d8820e8023) (w 0x86629b838d0431 0x274a1c6c3950a65 0xe540fc45338a7e 0x83e415820e83f3)) (q (w 0x1a9a29bc78f0d21 0x20bc35446919062 0x1aa63b786ae8d4f 0x1b7a357c8350da1) (w 0x1cbc00a46d1905a 0x1b7e0d68a0a802b 0xc62184c30911fd 0x1c0fb46f58046)))) (q (q (q (w 0x10142eb46fd801a 0x14063893e8e0b 0x1c5634e83788e27 0x1c5e1bc86470b91) (w 0x2702391c1431491 0x1174233472f8b5a 0x17a422f85ec88cf 0x1d96221841288bf)) (q (w 0x295a2d9c2790b65 0x261c2e447858bea 0x1efe06384508f63 0x149a3e0c0cd08a1) (w 0x1f0e279842b03ba 0x1f1e1bd88a90c19 0x175c2e982930ace 0x20c62db86329057))) (q (q (w 0x3400880070f45 0xb3c22085ea8f47 0x27f6335818493a7 0x1c42108443081d) (w 0x276e16789da8887 0x282e16e810b0625 0x294633284a114a1 0x27d252bc23b0621)) (q (w 0xee420849f581d2 0x24d40bf406d80da 0x24d60748a5082ff 0x2872528c59f0b89) (w 0x287625080e9034a 0x65a540ca3b0d91 0x1c44a64a83810e 0x6944fc494d876a))))) (q (q (q (q (w 0xe1414985ca950b 0xb1a301c31b0c06 0x1832543c38504e2 0x181c37b87070c06) (w 0xc6c1bb46038e0e 0x16ce2d9862e9513 0x2a2e1bd86470b95 0x1c4a546c3b50a91)) (q (w 0x9141634713819a 0x1f7419c838504e2 0x1f761fd8594858f 0x27aa3d1c7d50f45) (w 0x13e41d647d58376 0x113435c4a8f89ee 0x8dc46b46b98bf2 0x18342e5826905ca))) (q (q (w 0x8de45f85691482 0x278a45fc2231455 0x7041bb48d788c2 0x16dc2b8855c93c7) (w 0x29062988a2b8776 0x2a461e783cb0ba5 0x2a4e2eb83d50ba9 0x22c254ac103091d)) (q (w 0x14c42ca48b18b76 0x17c254cc5bb152f 0x179a172c60d05ca 0x181a2f8c5f9089a) (w 0x17ec2f442e585ca 0x2a7611183169537 0x103402180190c81 0x112c35f8a9f8822)))) (q (q (q (w 0x2de2388475016e 0x112e35186cf09d5 0xfa2275c2c30709 0x1afe208840d0086) (w 0x2992367c5b51205 0x15a42e285cb07ea 0x29961d7848e9207 0x2a7e35f8a9f0d65)) (q (w 0x157a550c3e1081d 0x17aa551c565079e 0x236437d4aa58c56 0x1b6246cc5b50b46) (w 0x2a5e2988a9707f6 0x602553ca91090d 0xf643674aa99242 0x168c5538aab87a6))) (q (q (w 0x22ac1bb4aa78b6a 0x2ab606483129157 0x11d2557c9c50a4d 0x25cc09c4ab1876a) (w 0x2aac48d4973826e 0x1b642b885349567 0x1b662d185b50d9e 0x4dc09c80bb01b9)) (q (w 0x4c44ab8aa48177 0xf0c002802908a2 0x2ad61d1803907be 0xb8255bc3bd091d) (w 0x2ae618c831705ce 0xeb255dc1110456 0xeb255ec4b7095a 0xe1255fc4c90982)))))))) (q (q (q (q (q (q (q (w 0x10044444ac1869a 0x16942e9488988c2 0x2b161a686189587 0x48e04f81230309) (w 0x2b1e2ff83350c29 0x185a359c6410d65 0xdc09b4ac9866a 0x2b362b386ce9597)) (q (w 0x1922567c9c50d9d 0x27145614649882a 0x2b262fb8ac89587 0x1442568c9130a21) (w 0x274c2394ad39046 0x1a4c0af89390602 0x1acc1f4430186ee 0x10c00c8397088a))) (q (q (w 0x221c20880b708e2 0x2524369895f1272 0x17a200cc41d0a12 0x14b4359c5e70f82) (w 0x160a3e0c3b50a92 0x9bc1304887848e 0xe8c2fe86e893a7 0x2b5e2fe83ac95ab)) (q (w 0x2b662d382bb0bad 0x132a56dc6ff0b91 0x132e2d18aab11ae 0xe1256ec93908e1) (w 0x1c242864adf83d2 0x2b861d184fa8e13 0x26fa571c0f30309 0x43c2454ae587f6)))) (q (q (q (w 0x113c2454ae7889e 0x2aac46b83ac95d3 0xfec4e44aeb8b46 0x1a9635287029393) (w 0x1c0e2e286ff0a21 0x2312576c49b0a21 0x1442577c55d07b2 0xd3c30c4a6794ce)) (q (w 0x1bfc2e54af18aee 0x2bce21389ed0dff 0x2a52223c44708e5 0x42c0c94a959166) (w 0x2bde2ff861695eb 0x14a429384c31249 0x2bee2d4862e95f3 0xc0a350c0e70d41))) (q (q (w 0x2b6c4f64afd8d1a 0x1bfc2884adb884e 0x2c06080819695ff 0x2a1a581c9871429) (w 0x4dc0cb82450146 0x2c164118a168147 0x1fa24a5c94b0c11 0x12d42474b078c42)) (q (w 0x2c2e19687ec9613 0x143a586c4a70e91 0x107c2874b0f8dba 0x129c19686c09623) (w 0x53c0a986409627 0xa5414b863a962b 0x13cc27783ac962f 0x2c6627287d489e7))))) (q (q (q (q (w 0x7ea4b2c42d12c9 0x1e9a0fdc295052e 0x1c3f28011001a 0x118c22d85e68f4f) (w 0x2c6e044828e88c7 0x227e147889f0521 0x1efa4b7c0e912dd 0xff41f647bf88b6)) (q (w 0x103a58ec59d0b2e 0x1a941724b1f92c2 0x1a963f287a685cb 0xaf43d3c3490709) (w 0xa6c2b487c69643 0x1834464854c8f8f 0x2842592c5691647 0x2846058824d07ba))) (q (q (w 0x123a593c2410461 0xa2a594c197004a 0x9c42eb4b2b843e 0xd0c1a486a4965b) (w 0x2cc60a18182965f 0x106420683f30b89 0x223437b86eb0d76 0x2cce0dc87608833)) (q (w 0x18da59ac59f0b91 0x15742b285670422 0x80c1548980966f 0x1a0634082829673) (w 0x7da59dc3f90871 0xbb416f4b3d818a 0xf0259fc5ed0bce 0x2d06248848b079a)))) (q (q (q (w 0xa425a1c227062d 0x1ee25a2c1f503e6 0x8b25a3c113021a 0x2d262ae85650482) (w 0x215a5a5c1c10ea5 0x6dc1bc4b4d8ad2 0x16744e98594969f 0x2d46086819293a7)) (q (w 0x81411e82e10625 0x1ca25a9cab9045e 0x260c4384b55853a 0x19e633c827e96af) (w 0x2d661ec83cf091d 0xbfe349815f05fd 0xd424e9c5b513a5 0x185c4f882ef06fe))) (q (q (w 0x2d4c0118ab896b7 0x29962498a6496bb 0x2d7e01180250ac9 0x2d86088810b0f69) (w 0x6625b1c0290ac9 0x44459e4b6596c2 0x21725b3c3170622 0x3fc3dc4b69842a)) (q (w 0x16644284b6b81f2 0x155e2ab822e90a3 0x15602a80571325 0x15e0a380d102c9) (w 0x26420a3c5790ba5 0x17cc2f485e7019a 0x165c1fe859c96db 0x2dbe210844887fb)))))) (q (q (q (q (q (w 0x1c7a5b8c7290f12 0x10425b9c0730102 0x10842e54b75876a 0x1c0e20e870296ef) (w 0x1cd25bccb690fc5 0x2c7c2884b7b8842 0xed44b74b7d883a 0x1e2c0d6872a96ff)) (q (w 0x5043bf4b819022 0x18525c1c8030f3e 0x9e42cb4b858486 0x2e2620e840e970f) (w 0x29cc322c6450d6d 0x2043c54b8b876a 0x340038690971b 0x1c3d54b8f90da))) (q (q (w 0x65a5c8c7fd001a 0x2e5607f8b93811e 0x1c0fa81f30515 0x2e425cbc20f001a) (w 0xeac3594b918022 0x445cb4b998a8a 0x2e6e1da879a972f 0x1e64003800d0a6d)) (q (w 0x1eba5cec7990022 0x2054003800d0022 0x2ce62dc8b38973f 0xa2a5d0c08f0f5d) (w 0x2345d04ba38b72 0xb9c18383529743 0x2a8c1df4ba5847a 0x2ea62988564974f)))) (q (q (q (w 0x2eae40b83b51019 0xa2a5d6c5310abd 0x2a0a5d7c243047a 0x22342a54bb18396) (w 0x25864b085109767 0x4c25dac45d08a1 0x9e43174035806a 0x2ee60648318976f)) (q (w 0x2b725ddc0930331 0x16bc59c4add876a 0x16f412d8b86977b 0x2efe20e8510970f) (w 0x1d0a5e0c3a70871 0x1d4a5e1c783094e 0x22e25e2c857094e 0x27142ec4bc78842))) (q (q (w 0x2f1e0df8bc69793 0x2f2e3fc84e50ed1 0x103a5e6c5a30ba9 0x5645a84bcf87ca) (w 0x2f462278b4096a3 0x23c045808d0029 0x2f56112831897a7 0x2f5e1a2834b000d)) (q (w 0x140404180870f9d 0x16ec2b14bd9822a 0x2eee59e8bba97b7 0x2f762da85b70719) (w 0x29c057840300d1 0x4dc4ca812e8807 0x4ba4cac0ff0066 0x12744a44bdf848a))))) (q (q (q (q (w 0x26861ec89a09293 0xa3a5f0c34b0709 0x2c6a5f1cb5f0452 0x10c41d64b1b843a) (w 0x9c1474be58856 0x2fa63188be78042 0x2fae18b8311167a 0x185430b83d914bd)) (q (w 0xf2400b802e94bf 0xbe1d18bc0802f 0xf2621e83a1087d 0x10f63cc878f1249) (w 0x10fe147804d04c5 0x90c11e8203175e 0xa6c2b485c69783 0x2fbe2f0853497db))) (q (q (w 0x250623889410819 0x2c224aac9550a21 0xbdc37d4b0989fa 0x15bc2db85d497e3) (w 0x2fce310879c8adf 0x1e245fac6250f25 0x176c2db858497ef 0x2fcc3c94bf98bae)) (q (w 0x2fee4e2852297e7 0x2ff65fd86311791 0x22c25ffc4330759 0xc5a600c3d9079a) (w 0x24741414c038496 0x300e601855e923b 0xc42602c2db1535 0x12843a54c078676)))) (q (q (q (w 0x12843a44c09900e 0xcec30c4c0b8fda 0x126c2508754981b 0x1d7c24e8864981f) (w 0x129c3a84c0f981e 0xcdc1c24c119072 0x2bd260ac2ab1827 0xb825dcc10b1772)) (q (w 0xbb617685e3019a 0x223460bc3b50a99 0x306e4c38b769833 0x30761d183a70875) (w 0x303e6078c11108d 0x25e2608c7cf0f69 0xf3c51c49798b7e 0x23342a54487890e))) (q (q (w 0x307e026828a919b 0xc5c18880c505c1 0x308e2de86329843 0x1232612c49b103d) (w 0x97c47d4c278782 0x307e60f828e91f7 0x30a61238241051d 0x2f5c00680110da1)) (q (w 0x2f5e1a5834510ce 0x14fc1c6821f172d 0x30b62df86329857 0x23ac38f81c30f29) (w 0x30be20e87ea91d7 0x14a2618c081030d 0x2040c24c338956 0x30de0dd8914986b))))))) (q (q (q (q (q (q (w 0x14ca61cc06306e1 0x11ec3df4533872a 0x1efe2db8a7488f7 0x23c253ac11516c1) (w 0xce459748f18a02 0x23ae4758b80965f 0x2b925b0c1e11641 0x8d400b4ae58722)) (q (w 0x8d61c989c8802f 0x2caa37ec0110df9 0x3fc5d849c98b7e 0x2cae1058bbc81ff) (w 0x2f525c0c5b51799 0x12bc35c4bb1822e 0x2d964788b648d73 0x239247dc5bd11f5))) (q (q (w 0xeac56a48e58012 0x2aee0028aba95ab 0x297a54ac5011529 0x8144ca4a5f9306) (w 0x274600189d0932b 0x1b62561c5b51585 0x19461c46d98736 0x254001809680cb)) (q (w 0x165c02983ec812b 0x83c37e40978b2a 0x1ae627b86b88dfb 0x265259cc20b1671) (w 0x7444e84995800a 0x2a5e2dd8a9693a3 0x2c4a36cc3a10db1 0x1cc2084b138382)))) (q (q (q (w 0x2e425dec3b5083e 0x168c3f54b918ffa 0x14c451883be979b 0x107c38e4a319162) (w 0xcdc1988b9697ab 0x30ee25e8a7e9873 0x30f600780130f5d 0xfb216cc10b05b1)) (q (w 0x150c04b4c3f87f2 0x14fc621c3a91883 0xb84002822e988b 0x15042a185d4988f) (w 0x89c10d89809893 0x8418b4c4b8b72 0x313e0ac8af4989b 0xc62628c22714bd))) (q (q (w 0x7fa629c10b05ba 0xb6c16e8b9f04b2 0x314418b41ff987a 0x183460c870684b3) (w 0x157c55185869833 0x26de27f89b68b0f 0x30f61da841d0821 0x2bd216cc2d90021)) (q (w 0x652556c10b155a 0x1cca628c08d02b6 0x119c3594c5589ca 0x3166080819298af) (w 0x165c2ca805304c1 0x14c135826098b7 0x7ca029c95d1532 0x185262ecb67044a))))) (q (q (q (q (w 0x445a24c5f85ee 0x3400886ae98c3 0x1592357c871000e 0x14044ac4871974e) (w 0x1ed600487b514ea 0x1832338c6710ded 0x102403447098e12 0x29d608483128813)) (q (w 0x2dda5d3c5910ba9 0x14cc61c4c638ad2 0x440fc4c398a7e 0x319629f8007001a) (w 0x1f7a633c01103e5 0x15a43044c0b9816 0x344069805498d3 0x190202ac16702ca))) (q (q (w 0x111a068c13f027a 0x118430b413d8942 0x208c5df4c6b8bfa 0x31360118c4c98db) (w 0x21c2637c2270621 0xed405b4c718446 0x14941228972816f 0xe124b9c1e5070a)) (q (w 0x18da639c34903ca 0x18de19284a101d6 0x319263ac34518c9 0xdd263bc335067e) (w 0x443a34927924e 0x1d5c0038757001a 0x265e448899698f3 0x4400680070da1)))) (q (q (q (w 0x86c18b486790ce 0x1c0fa4c7b867a 0x18a42ea4c7d8022 0x22641414c7f8c2a) (w 0xf9458f850a9903 0x22642a5450b80e6 0x2c7e0a087729133 0x219a641c18311d2)) (q (w 0x219a642cb910c46 0x187c5c84c878c36 0x1bf44ad8b8f1913 0x18045ab801118ca) (w 0x1852645c36506d2 0x13942854c8d8be6 0x1da43fc87f70e52 0x186c402450b9002))) (q (q (w 0x187c4004c8f8c46 0x2e04647cc8f10fa 0x322c2bd8c8d057e 0x324631288369917) (w 0x218e431861d1091 0x18ba58fc157163d 0x271228fc6130a3e 0x176c28f85450bfa)) (q (w 0x183c2bc8a708a3f 0xdf4107851f0a82 0x322c1a5834506d2 0x2ff41c1852a8a3f) (w 0x184c2fe8627138a 0x83c2a185ad097a 0xd141a5851f0b5e 0xdfc29543839916)))))) (q (q (q (q (q (w 0xe0c2bc85cf124a 0x16bc2d6820f097a 0xd2c1a2851f0a86 0x168c64343839916) (w 0x3400880070d22 0x31942a186fd12b6 0x322c1a2834b0b5e 0x17f62da89a88a3f)) (q (w 0x256c5c7861b17ae 0x319419d88ff04c2 0x9ec64583450696 0x2f5c1be8b809353) (w 0x23fc4ad8b8f0c36 0xcec4d4800d0a82 0x322c1a2834b18ca 0xdac27d862e91ff))) (q (q (w 0x15141c183ab0752 0xd2c28f88ff0022 0x2e5a1c1cc8b068a 0x1e8c15985b91892) (w 0x322c1a583450706 0x3cc07387508707 0xb2e10a82ca8a3f 0x1ef21c1c3690705)) (q (w 0x1e8e0068011000e 0x23fe0dc81b50e35 0x5360a681570ec1 0x1fd24d4c1430ed1) (w 0x2f5e3a5878901d2 0x147c3a480e90fbd 0x85407387588a3f 0x2f3e5e787e88fbf)))) (q (q (q (w 0x2ff60d281a90e69 0x321e14088e111d1 0x1e8a649c00d0029 0x445c747a390b6) (w 0x325e10a897e992b 0x21e264cc06f190d 0x142a64dc7ed042a 0x1ca40dc8505083e)) (q (w 0x204461450b8ed2 0x2042094c9d942e 0x3cc1814c9f876a 0x152c2f789da9943) (w 0x247c385860911e6 0x9c414549db914e 0x329614d83789947 0x329e18f81a706ed))) (q (q (w 0x7d2654c2d30609 0x25fa655c0fd020e 0x18944244cad8102 0x15142a08612995f) (w 0x1f5c392881a9963 0x32ce12182c48faf 0x243265ac625100d 0x8244e3490d839e)) (q (w 0x32de0378182938f 0x278a12bc2571931 0x22a41ba4c998d3a 0x129451348a98c1a) (w 0x157c6148586944f 0x2c0e58186989973 0x65265dcaa30759 0xfd42d041958116))))) (q (q (q (q (w 0x168612f828c87eb 0x2a8c2b28b5f077d 0x32fe0ad89d8997b 0x185a660c1530c69) (w 0x5043b84cc3898e 0x14942778be4998b 0x13be3e18a070a52 0x63a663c2a316ed)) (q (w 0x11420c7c0f902b2 0x18ca664c5ed08be 0x10fc4e44ccb8b72 0x17dc1a28616999b) (w 0x33460788634999f 0x10cc55f87850759 0x2e02219ca01085a 0x168c4b847858ae6))) (q (q (w 0x210631188409403 0x14aa669cc910fe9 0x128c3554cd58926 0x3366582869a99af) (w 0x60a593c023164d 0x1a4c6534cdb9122 0x337e30f884499bb 0x1fd2670c5a30add)) (q (w 0x2afc30c4cdf99be 0x338e1a785ad0af6 0x1bea672c5791791 0x139461b4ce78bde) (w 0x149c25f8be499d3 0x9b41b844bf8a4a 0x33b61f0844299d7 0x92c2dc8b811781)))) (q (q (q (w 0x1e9e0e687a69783 0x2942677c41d1171 0x17bc291862f082a 0x19ac53d45238926) (w 0xeb2528c50f0dba 0x33c62eb8985080a 0x612508ca110bb5 0x8e42a542fd85fa)) (q (w 0x18d4371863b0432 0xa1403a807b0c82 0x330211cc21504fe 0x3b46684cc1829e) (w 0x33ce33e828499a3 0x1b8467ac2190a95 0x33de03582828dc3 0xd6c11c829504fd))) (q (q (w 0x223447982d105a6 0x187c34988b502be 0x8540d783770c46 0xb4634983748473) (w 0xb7a67cc53116d9 0x16d42eb4cfb819a 0x32ea67fc5a319fb 0x32ee2dd85310bf2)) (q (w 0x33c2680c51f0f21 0x24942924cf188c2 0x34161a68cc29a07 0x12a2683c53110e1) (w 0x1662337c66f0d96 0x2ffa365c26b04ea 0x2f9c59e4bff885a 0x89c5a18311183e))))))))) (q (q (q (q (q (q (q (q (w 0x2f061578bc0967b 0xdc25f5cc1f17d5 0x139441b4d09840a 0x210642087f49a17) (w 0x1a0c64683d9110d 0x160c1ec8616910f 0x3012563cac70bfe 0x16a465d4c058a62)) (q (w 0x343618d8a3c9977 0x171c270859f14b5 0x3234249856713d6 0x138450b4d0f8d06) (w 0x15d426486189a23 0x124c3414d138682 0xba417783109a2b 0x346612585d49a2f))) (q (q (w 0x23a2550caa10b31 0x15f41d64d1b8102 0x347e10d8c209a3b 0x25a25fc1e3097d) (w 0xc841bb45538aa6 0x348e19087669a43 0x14424d2c2991349 0x72c28148c39186)) (q (w 0x349e50b88829a4b 0x614470c8e10509 0x34ae037897e9a53 0x11da696c8930305) (w 0x1f2a1c5c3870716 0x1ac108827d051e 0x24f45244d2f8526 0x124c4f5493d81e6)))) (q (q (q (w 0x34c6037890a9493 0x2db2699c3b5133d 0x2afc30b4d358bca 0x9e4138856e9a6f) (w 0x126420d8a029a73 0xa6469843b18762 0x34c624d850c8933 0x2c44286849b0e81)) (q (w 0x1e0c5ea8aec9623 0x107c20e873c9a77 0xf841288a329a7b 0xed464f82850a9e) (w 0x2ef44274a33842a 0xc7c075892c9a7f 0x11841ec84cc9a83 0x7da6a1c6170c2a))) (q (q (w 0x2c2c3a44d458112 0x26f43a647499336 0x3ac3a2499b9336 0x30d24dec46f0a3e) (w 0x86c1474b0b81d2 0x293c1474d47855a 0x3463e4a4f8436 0xd1c30b4c7d841e)) (q (w 0x13944fb4d498bfe 0x27c463247238e46 0x171a4fbc5f312b6 0x18e432d45c78c8e) (w 0xc6c1ab40f781ee 0x191e14c87148c73 0x196e44185a310fd 0x2afa6a5c62110bd))))) (q (q (q (q (w 0x10744aa4d4d872a 0xa6c581837892ab 0x353e1da8a229607 0x18c42bd82c10ba9) (w 0x32564368c949aa3 0x18c46328c7d0b2d 0x255614d89549aa7 0x355640e861d101d)) (q (w 0x203c6abc6211031 0xa6403989989ab3 0x357620a8cfe9ab7 0x34ea671cce31aa1) (w 0x2692588cb1109ca 0x2b4624d841f15a2 0x34ee42b87e10e66 0x357e3a083210e4d))) (q (q (w 0xa6c20e87b10ccd 0x285614d8a148f63 0x3586348861b0da1 0x346b1c1f30621) (w 0x107440d4d65800e 0xeac27d89329acf 0x1bfc50b4d698752 0x352c42446ff883a)) (q (w 0x35ae14d86fe9a97 0x214a6b6c46b12ad 0x23726b7c77f0286 0x35ce50b8d719226) (w 0x19ac1ab82fd0505 0xbf614c869d0c96 0xbf4536c6bd14d9 0x107c17e8b0e9aeb)))) (q (q (q (w 0x21ac30e884a961f 0xf1425486cd0732 0x14441c483f108b2 0x1af436e840f0822) (w 0x112a1ccc41f05fa 0x28545e643c59096 0x167c35e8701179e 0x19ac26c81828953)) (q (w 0x188443d46cd94da 0x105c66b486b90a6 0x289c287850d01a2 0x1a6c44888230306) (w 0x139c35540d18d26 0x18843be46ab89d2 0x22dc5984bcd8ee6 0x14f429c884b0c12))) (q (q (w 0x167c2c588508a7b 0x285450b83e109ae 0x261c41181831712 0x1a6c128889112be) (w 0xde44cc86930d32 0x135e04086310536 0x143420b84a30c79 0x55426c8cd10a1e)) (q (w 0x1db43bb87630ee6 0x1aac068458b944e 0x4fc3db88250c82 0x3c42c5853d1662) (w 0x60c0c28a27016a 0x1a4c34d88911046 0x140a05ac32106ee 0x8444a940d1838a)))))) (q (q (q (q (q (w 0x1cca09fc31709ca 0x29b4287453d8c42 0x107c323858b8dba 0x2b8c14c89968c13) (w 0x5ec5b987d90e52 0x2ef467c87fe8ec7 0x25c430e895f100a 0x1fdc272850f0da6)) (q (w 0x1ca420f81c50ed2 0x1db60cd87f90f12 0x213c296888d1a65 0x2d3c67c8b6d0d26) (w 0x187c4b8877310aa 0x1cca3bbc2990c4a 0x1f2c3bb88518c4a 0x107c14c8ce88eef))) (q (q (w 0x1ddc3f087270ece 0x1db43e58503038a 0x32bc3e58cd3144a 0x1f2c5128cd30eda) (w 0x1dde640854c8edb 0x22de10a891d16e9 0x143428784951459 0xa5c18e86430d56)) (q (w 0x1b4c4858377052a 0x2b8c1d888910d26 0x1fec3b4808101e6 0x1f643c487a90fe2) (w 0x28cc67c877a8763 0x204318877d0f02 0x288c68a887c892b 0x1c2c31883b51466)))) (q (q (q (w 0x199c48b867d0cca 0x21ca48ec08115c6 0x20b443d887d0866 0x1a0c2168d4c8867) (w 0x21d443b8cff16da 0x33e4670888090fb 0x2474219887d90fa 0xc6c4c184950282)) (q (w 0x242c1bb82930536 0x1c2c33e89170d26 0x187c33286671122 0x3cc0408ae30c46) (w 0x10545ba443397ee 0x187c3f4887d19fe 0xc6c3f587e50c46 0xde41bb82930536))) (q (q (w 0x199c44889170d26 0x1d9c04081410306 0x66c1d884330f0e 0xec60e581d70f96) (w 0xec43f184330ff1 0x72c0eb87cb0336 0x1d021d8ccd30eda 0x224434984991a42)) (q (w 0x5ec5b980f315c6 0x1b7c1af8d5a8867 0x10cc3f18727128e 0x10ce669819b0ec6) (w 0x1e8438f8ad10f29 0x201c4d28728892b 0x2c4436e869d0c4a 0x32bc3fc44999a76))))) (q (q (q (q (w 0x12540e284990ec7 0x2c643f044958336 0x251c0e282990ece 0x12543f187870e4e) (w 0xec466987cb0866 0x189440743b19a4a 0xec61d884338fde 0x6243b4813f0fed)) (q (w 0x1e2209fc19b038a 0x107c039813f144a 0xd043e587290532 0x1a6c1bc44958762) (w 0x125669284948933 0x1a0c24c849315a5 0x1ccc42a8299083e 0xd040cd86250c3e))) (q (q (w 0x12563e583b1092a 0x289424a81cb17ed 0x88c61044958ec6 0x1db624d8b188ecf) (w 0x2664349835f19b5 0x18e23f2c08106f2 0x1cc36e813f0d3a 0x1ca45888299083e)) (q (w 0x1e240e281cb0fee 0x1db4399413f8336 0x1e0a31cc7410e3a 0x1dca3b6c85719d2) (w 0x1b74312869d169e 0x18e420f876d11da 0x289409f80d103da 0x1f2c66983b1092a)))) (q (q (q (w 0xb9420a8acc81a3 0x255451385110f3e 0x13a427388a71046 0x1e7430f86970d36) (w 0x188c24d837913d6 0x1d843d0878d0f2e 0x66c06881d70396 0xec424a8a25027e)) (q (w 0x2142068c7cb19a6 0x4fc06882991a4a 0x12541d88cd30f96 0x1752068c763144a) (w 0x344219413f8476 0x33fc5498b3a81a3 0xb9631885a30b32 0x35244f8836f1721))) (q (q (w 0x35d458743b18be6 0x18243944495883e 0x14045b9819b0fee 0x182637e89f689d3) (w 0xe642f9836f13e2 0xe666588601161e 0x94448b84a91541 0x321c333866b0fd2)) (q (w 0xe643f08d1b04ae 0x18c414c841f1a92 0x2dcc2378851023a 0x155a12bc4bb0a02) (w 0xbb4120848d0056 0x29d44828617062e 0x12ec12b81090682 0x128c1e242578f96))))))) (q (q (q (q (q (q (w 0x289c45e83f10733 0xbf435e86dd081e 0x215c3f08825161e 0x193c32842fd883e) (w 0x143c1fb805b002e 0x1b4c04f809d0506 0x95412986550cfa 0x321c36f86671122)) (q (w 0x107c17e81571a36 0x14045b988510532 0x16e18d8316802f 0xa0c1ab82fd8422) (w 0x199c448867d0d26 0x22f41fb839886af 0x208c04e8a270a1e 0x1264412841f0cae))) (q (q (w 0x346a1ccc29910ae 0xd5e14c839906ae 0xbf614182fd06f5 0x5c084835710a1) (w 0x66c08e84e904ae 0x7b40b187cb16e6 0x5e3b180d10a02 0x95e1bc829319fd)) (q (w 0x200a1abc29306f1 0x285c400841504ae 0x1a4c36986210a1e 0x2045e58b311122) (w 0x215212bc7f70ed2 0xddc18d861f0d06 0x320c44884bb0d26 0xe663e586250102)))) (q (q (q (w 0x59c12a841700b1 0x194c35583610a1e 0x29d40fd8643059e 0xa5414b831b064e) (w 0x2d41bc83770fc2 0x20943b98a270282 0x197442b884b0f6e 0x1b4c34986630d1e)) (q (w 0x1660408c831122 0x66c12b83990c4a 0x75c04d80d10f96 0xbf200bc763002e) (w 0x199c448867d0d26 0x140400b8bf68137 0x1f8200bc43301a2 0x255a068c83701e6))) (q (q (w 0x59e09b812f08ca 0x7ee00380111925 0x29f418b801f02cd 0x2cec2eb4105820a) (w 0x15e430c41679526 0xeb214acabf075a 0x1bf4522429781b6 0xd044c18d130afe)) (q (w 0xe6606c812e86c3 0x186430b836115ad 0xd044c18abf1a92 0x1a0c1208c2086c3) (w 0x1c0f943c58c32 0x1a0c1e28c21001a 0x1bf46b243f79306 0xb841208c8c88cb))))) (q (q (q (q (w 0x5e40928313062e 0x119411081fd00be 0x13e41a0898307ee 0xc5c11f812e80bf) (w 0x17c06a80fb0022 0x4960fb8d6280bf 0x17e1a0898300bd 0x29b20bcc62510ad)) (q (w 0x19cc67a43f791a6 0xc744828b170ace 0x1c2c34983770636 0xc7610a86651122) (w 0x123424cc0030781 0x1ae41d644a987da 0x6e00d80f689d3 0x25a07bc33d1595))) (q (q (w 0x54400d4639872a 0x22d40c1828302aa 0xde448586931122 0xc741b78c828037) (w 0xd3c6328215124e 0x35245b6884f0636 0x187c42a8cf90d06 0x6bc3f088e712e2)) (q (w 0x2043db884b0fee 0x12320a8c4bb0f96 0xbb4120801f0aae 0x29d430b8317026e) (w 0x5440848341120a 0xec200fc8570976 0x95c40388050976 0x5460d786250c3a)))) (q (q (q (w 0x55619982db14e9 0x1f2c00b8151003d 0xdbc62d401f944a 0x214c42785a30a62) (w 0x215426b8239016a 0x1f8430f80810642 0x1fdc42587b7104a 0x1f2c4b881af0c62)) (q (w 0xb046ae858a816b 0xddc5c888030d3a 0x1ca41b7836d09ae 0x1f6404084950642) (w 0x25c405a862504ae 0x1d9205ac1af0f96 0x25920a8c3870712 0x18e41d642398c62))) (q (q (w 0x33fc3948a93085a 0x200c14982990b46 0x201435c84d70036 0x1fdc12b80810c3a) (w 0x18c43fe87a90fe2 0xbec23781af023a 0xd7c0c1401b92e2 0x13a204dc09b1332)) (q (w 0x2a4c3998059085a 0x26c149829919fe 0x20426b88530b46 0x187c426882710aa) (w 0x4244b8801b0c4a 0x289400f8601016a 0x6e3e58631035e 0xc1200fc63115b1)))))) (q (q (q (q (q (w 0x14c463840598d0e 0x8f42af409b8c62 0x1fe205ac6310496 0x6c42486250036) (w 0x95e3188cbc8037 0x103a176c6311639 0x70c38e431d8b1a 0x2ef443c43878376)) (q (w 0x168c50a88028713 0x132457243b18b3e 0x18c42d28a68892b 0x257c49c80b689af) (w 0x155e10a8c16816f 0x213a2c6cb070fc1 0x11ac09946398aae 0xd0455f82950c2e))) (q (q (w 0x11ae63282ec852b 0x1cc1bc869d0b15 0x33641bc46438386 0x6ec20a89148c9f) (w 0x3423546518bae 0x348c3c1446b98fa 0x1f8419088568ca7 0xdd448985088caf)) (q (w 0x1e0c329841d0936 0x208c69346738efe 0xde44f5869b0936 0x2852339c6730376) (w 0x229c4c3860b1356 0x126c1ba86970d32 0x237c27287830ca6 0x3582329c67309c2)))) (q (q (q (w 0x34003801112b6 0x19ce2358c650dfa 0x18c42bd834f18fd 0x1c00886a88d0f) (w 0x11c204468f801a 0x10262eb80b1015e 0x1a6440289871a1d 0x34ca354c3790c3a)) (q (w 0x14b43ff856711ee 0x20145b68cf9191a 0x1fdc3ec89710c3a 0x1ae620e834f0d57) (w 0x201429883b118b5 0x261c30e87ff12e2 0xdd445486990ad2 0x1ae440383210936))) (q (q (w 0x18c41b7836d1722 0x35ca1d8c7f70fb2 0x194c0dd86ab0636 0x10741d887691796) (w 0x19421d8c7f71006 0x9c413c87691796 0x190a328c63106de 0x2f2c3ea4643883e)) (q (w 0xdb424986538ed2 0x1ff467186731a92 0x19ce3fb86510fe6 0x18bc355c41512ed) (w 0x182c2d186cf0bde 0x159c453882312e2 0xdd445486970d36 0x19cc40383210936))))) (q (q (q (q (w 0x1f641d886430e52 0x1b942ab43b18fee 0x6ec20a85670a1e 0x2f2c2eb85d50ffe) (w 0xdbc13c8d390ed2 0x1a1c55f8d491722 0x182e3f987fd0c62 0x1da45e581bb0d81)) (q (w 0x10541f187fe8ce7 0x316c67f87850a5a 0x1ea431889710b46 0x1a1e3fb87fb0fe2) (w 0x24ac2f786fb12e1 0x1b061da87fe8d73 0x134c26a87851282 0x138435c850712e2))) (q (q (w 0xdbc1b68b910d0e 0x201c190849b0ce6 0x200c39482390c16 0xec4149829b0532) (w 0x1f2c66987d90fee 0x134e28087888763 0x1aa21d8c01b0762 0x19443b488030376)) (q (w 0x29a283c34106de 0xdc032805f0316 0xdc437e83610476 0x1ff432187290a0e) (w 0x5c3e587f70fe6 0xd0418982e9062e 0xec400d87890202 0x19611c829480bf)))) (q (q (q (w 0xa6c14c88030e52 0x1fcc3fe805f0526 0x1f2c1d887890202 0x2e4202fc0170036) (w 0x7f20c5c36f06da 0x4bc05f816b1432 0xcf411080370626 0x190c39486530316)) (q (w 0x5ae3fb81010fe6 0x8bc2d185531701 0xc6c18b810512e2 0x1fdc318818b0ce6) (w 0x4bc4c28296820b 0xcf401b80f706e2 0x8e408282050406 0xa6c14c88030e52))) (q (q (w 0x201c24d816b0526 0x1e243f9810100be 0x1f2c3188cd30ffa 0x134c1d880170036) (w 0x6c5fa405f8036 0x4435340f780be 0x248a082c00d000e 0x5ae42587b7104a)) (q (w 0x24e405b845508e1 0x15a400c85cb0dee 0x661da849b083a 0x2d5c41380650e65) (w 0x34da032c3410c02 0xa564c186290b52 0x1a0c2cc849514b5 0x9fc18d8251052a)))))))) (q (q (q (q (q (q (q (w 0x1bb434e864b06ea 0x14b442782151a66 0x213442a8b6d19f2 0x187c4b887e1104e) (w 0x9fe3e586310c4a 0x132457289890df9 0x32343418a5b0482 0xba44138855052a)) (q (w 0x260c312861f12e2 0x4041a083170626 0x1f8213fc63104fe 0x9b462d42978c72) (w 0x28ea1b0c6310b2e 0xc6c3b986ed0376 0x2afc30b84f7052e 0x17cc52d8567075a))) (q (q (w 0x2e04549856f09ae 0x214c39988550b46 0x187c4b88827109a 0xa6c14986310c4a) (w 0x19442942978532 0xa6414b81010c4a 0x334c13f82930536 0x33ec2f440658f96)) (q (w 0x13dc1b8427f8bce 0x260437d82050406 0x2a4c1d685310bf2 0x21542d184d706c2) (w 0x209c42688530e66 0xa64312861f12e2 0x1f2c31882930536 0x5c02f80f700ca)))) (q (q (q (w 0xdd44478d32852f 0x115632b87e10763 0x4cc2f088970df5 0x12560808a0b0626) (w 0xccc4c0827108d5 0x213c22a8495067a 0x132c1b0852d0a62 0x115642686310b46)) (q (w 0x1bf413f82210135 0x18a43b985e906da 0x25541b081bb04f2 0x214c00c884f0a62) (w 0x215c42a849b08aa 0x25c43db8825109a 0xa5c31186250c3e 0x1f2c66980f700ca))) (q (q (w 0xd8200bc05f002e 0x1a0c14a8af10a6a 0x14045fa40658976 0x5e02f801b002e) (w 0xe54007839113a5 0x1fe400b8cae8037 0x1daa00bc433002e 0x1884407405f921e)) (q (w 0x175c15d872a81ef 0xa563188415083e 0x1daa14bc5e10c29 0x13943b544558346) (w 0x206c2d78294892b 0x9ac63e4295883a 0x1da2269c24704d7 0x2dd43cd44d78346))))) (q (q (q (q (w 0x154e0a081828a0f 0x50c221456f8346 0x1bf40088cc88c17 0x18e61b48c848c2b) (w 0x1e743be80810add 0x68c641456f9002 0x1fdc3c987730102 0x1ffc5de87288c87)) (q (w 0x200c63488068ca3 0xd9463246538ffe 0xe8c05d465786d2 0x8ec2b183bf13d2) (w 0x195c4ca8245048e 0x1404318838506ca 0x24845984673839a 0x8ec2af468789ca))) (q (q (w 0x18c41a48385048e 0x201c311887e8d53 0x68c0d6871c8d73 0xda41b286ae8dcb) (w 0x21cc310884e8edb 0x257c18e82808efb 0xc7636e86d30c96 0x1e4229ec53d0e75)) (q (w 0x19ac4af81830a0e 0x3322283c6dd0da6 0x140430a473b8dfa 0x1e361748a9a8f0b) (w 0x1e5e24184790265 0x1e123cecb310c85 0x40418b478598ca 0x83c00884648fd3)))) (q (q (q (w 0x13ae0f084ea88cb 0x21ce3728b330e3d 0xc5a43ec0810f11 0x4041c28a870476) (w 0x200a43fc339039a 0x35a4235488f96aa 0xe14138836b06ca 0x22a62a18360912f)) (q (w 0x25c245ec46b18ca 0x5c1c282bf112e 0x2146428872891a7 0x19ce1b586730d51) (w 0x1aa63f088b7109d 0x18943ec88b70ffd 0x19cc42880730d52 0x225c6698b211a7a))) (q (q (w 0x1aa61c282930a02 0x3413f861f0d21 0x150c31480070022 0x2c8432b8b9106c2) (w 0x5c1b2838504e2 0x320c33087728d23 0x19865b988730ec2 0x126c5ed8ac51935)) (q (w 0x104428883af0926 0x19f448b86d30506 0x2fda44bc6671122 0x2dcc66988970aa6) (w 0x99e13383f4912f 0x172404e82810a1e 0x19f436984a50946 0x224436f89870caa)))))) (q (q (q (q (q (w 0x212c39988570cce 0x1a1c641815110a6 0x225c4828bf50282 0x34f414985890cc2) (w 0x1aa45b9836b10e6 0x5461c2823b048e 0x1e241fac6870fed 0x21cc69e81510ed2)) (q (w 0x2a1c3548b7306d6 0x1f2c46989710d22 0x22dc42e4151802e 0xa4c280867319a6) (w 0x2c8439a80730fc6 0xe1413883650f46 0x2f6c5b482828cc3 0x112433383af0cfa))) (q (q (w 0x1e540a0819f0306 0x2dec39a80730cc2 0x1dd459082470476 0x1f8c3fc87a310c2) (w 0x25c41b5836502a2 0x234c1c2829304e2 0x1a1a0a8c0170f96 0x8546794661883a)) (q (w 0x1f84321884f0cce 0x1da434387888ce7 0x15cc3398b730c4a 0x33fc12884150cae) (w 0xe045b982e51702 0x1f2c0cd85a306c2 0x169c0b389888ce7 0x73433941678c62)))) (q (q (q (w 0x25c40a881d903c2 0x9fc5c74673802e 0xd842a186290022 0x1a461b283690cae) (w 0x5c0a881cd0a05 0x1e763ce87688d53 0x128c13348979906 0x172436f850f144e)) (q (w 0x1b4c42b809d0502 0x5044c386550cfa 0x199c4488065053a 0x209c39987730d22) (w 0x320c429884b104a 0x1f2c2c486250c3e 0xfd43b440659a7a 0x25c43548bf700ca))) (q (q (w 0x7345b981d90336 0x7843398d3d0f96 0x33b2032c01702a2 0x1943b1409d8282) (w 0x5462a18c5a80cb 0xd244b883691179 0x19600b80650686 0x1674353809d0029)) (q (w 0x1c008800d0d1e 0x319462d854318fa 0x2763188b91173a 0x310a133c6250c85) (w 0x31f21fac46b18ca 0x319431882ed1886 0x1a4617488bc8ce7 0x4041c2831304e2))))) (q (q (q (q (w 0x1192353c339039a 0x59e3188c4902ce 0x9c463288a90df9 0x1dd20b3c2e902ce) (w 0x29d428146a9833e 0x1a9c19c84eb02ce 0x59e00b897100ca 0x25c403286a70a05)) (q (w 0x1a4453a44eb802e 0xce44b8827109d6 0x1c72348c01700ca 0xa7436fc7290282) (w 0xda404e48a99706 0x7842758a7505d2 0x1a441c2819b03b2 0x194353833902ce))) (q (q (w 0x1fd204ec01712e2 0xafc43f4167998a 0x1cca275cb610f4e 0x214a348c71d0d0e) (w 0x143a353c77f0d0e 0x208c3218c831796 0xa74141867f0cd2 0x34f45fb86910d4e)) (q (w 0x2e043b1867f96e6 0x9041c2819b03b2 0x42418b82110476 0x2d8419c89710a06) (w 0x1943e5809d09d6 0x2ef443a4017802e 0x2760d1872280cb 0x13ae1b4836508c9)))) (q (q (q (w 0x206a348c129062d 0x2012353c75d0382 0x1d32391c61d0c4a 0x2152402c1af0352) (w 0x1c8e39187f70c3e 0x21fe0d781c10e89 0x1d4c3a58d1b0e89 0x1d4c312874a917b)) (q (w 0x1f8431287d891a7 0x44632873a91db 0x3400387b88e77 0x323461048f78022) (w 0x13aa482c2230aee 0x68c3a14913953a 0x6d43b049158352 0x41248ac9150e8a))) (q (q (w 0x10744eb410590d2 0x1d2a490cb0b123b 0xed443a49238c46 0x204490896f1257) (w 0x107428385109283 0x141428149538102 0x190c1f2856e92ab 0x2df428886dd0cd6)) (q (w 0x237a4b2c86b083a 0x1b4c2868511083a 0x18843dc49779122 0x3400386730da2) (w 0xcc419b83690022 0x1982339c5051ad2 0x120c2f346618102 0x15cc18b8c21071a))))))) (q (q (q (q (q (q (w 0x176467f86290482 0x107446f82bf0bae 0x1b4c2868511082a 0x18c404088971122) (w 0x35a433984eb06ca 0x1d6a44bc50512aa 0x175c67f865b094e 0x105420e88a1057e)) (q (w 0x2f1404086210d0e 0x19cc27588971786 0x35a413d80170c62 0x2044b246738a0a) (w 0x297c3148bef06c2 0x124c23f8313062e 0xd9427583c5120a 0x35a4339833b1916))) (q (q (w 0x11fe282827b12aa 0x2fda13ec27d0a99 0x9ec00b891508fe 0x213447b447f8a0a) (w 0x2e44339c6250a9b 0x237e2538806912f 0x22f65e288bd1a36 0x107c3a084a70e35)) (q (w 0x2bca47bc50d0a1e 0xdac23f49558ad2 0x19ac32c812288ff 0x25961b78b9e8247) (w 0x1b7433588e90fdd 0x105420e89ba930b 0x261440749958c62 0x207c25389950a22)))) (q (q (q (w 0x1d3419f82430496 0x141413d8017100a 0x26141778964930b 0x259623f878b171a) (w 0x19ac40788e9121d 0x114c310844a91d3 0x8e42be8819075a 0x1cac160899519fe)) (q (w 0x107420f841b1036 0x14442868415082e 0x202c4098809102a 0x141400b878b100a) (w 0x207c3418d548473 0x1b7411c8493094e 0xdbc1b68b9f11d2 0x2e343a6816312ca))) (q (q (w 0x5c23f878b100a 0x203a0b1c50504f6 0x201414a82398d0e 0xa56282827b002e) (w 0x356220dcb31101d 0x1074270881b17e2 0x224436985110a1a 0x20140b1876b0836)) (q (w 0x141413d8017171a 0x2bda20dc47f0f16 0x124c253881f066a 0x5c23f874d0836) (w 0x102220dc50504f6 0x1cac1608995049a 0x105420e841f1036 0x106c5cf82390c62))))) (q (q (q (q (w 0x58c3b581eb052a 0x11fc3c58b8d100a 0x58e282827b002e 0x2e3a11cc6cb12e1) (w 0x1e1400888670c36 0x35a41b4829588d6 0x10261b2850506d6 0x189420dcd3f0e65)) (q (w 0x257c4898cd30ca2 0x142c04d86508897 0xebc5ed44538a02 0x2ef423a8971109e) (w 0x334c22986250e66 0xe1411d82471842 0x112c07081890222 0xcdc1b58207040a))) (q (q (w 0x24e44af85010812 0x74451441898da6 0x102419b81890897 0x107c62a8bd48313) (w 0xdac0c488f70a22 0x5c20483370896 0x1520c4c50504f6 0x1cc441f84e500da)) (q (w 0x208441d87f513ca 0x1b63a887710f66 0x5c03686250ca1 0x1b64af850504f6) (w 0x257c036841b106d 0x144436e86d30cbe 0x62464589051a7a 0x112c1b58233040a)))) (q (q (q (w 0x1b62808409066e 0x1b424983c5181d 0x14042048205066e 0x1b6282827b002e) (w 0x1c720c4c73703f5 0x7ee47f8743037e 0xda463c81b50d1d 0x5c198836b1ad2)) (q (w 0x1026036850504f6 0x10241b58d6909d5 0x112c0fd44098a0a 0x1b4204833706d6) (w 0x10cc282827b002e 0x15a440b406d82c6 0x1e2443e879c82c7 0x106e46f874a8813))) (q (q (w 0xade15b82c30209 0x112e3988cb70f21 0x2282229c35f0509 0x1414286850f083a) (w 0x6b40df874488d7 0x1c7c0d4871a88ff 0xcdc48c447f88fe 0x13ae039873289cb)) (q (w 0x1ccc275829d0505 0xe24423450b90a6 0x2d5c37e43898e82 0x2dcc69e88c28afb) (w 0x1cde37e895a8c37 0x1a0c231857f0999 0x195c231457f991a 0x323434183d9099a)))))) (q (q (q (q (q (w 0x20c4490886a88c7 0x1b424e81a914aa 0x6a44a0475186e6 0x292c4b84785893a) (w 0x16d42d18c5a8f3b 0x20c41b485350f67 0x204e0408b7e9013 0x20c610287670a69)) (q (w 0x2044b783b50ef9 0x1e12435ca4b0b6e 0x1d442e047858b76 0x6a413d886b0f0a) (w 0xdcc0368633093a 0x12440158b408ea3 0x45c0fc4785862e 0x2045be486b821e))) (q (q (w 0x2ae41158c1091bf 0x1d9e102876691d3 0x204461c41d1185 0x23fe2a0855c91ef) (w 0x24161b9806d0f39 0x34107800718cd 0x244e52586b8921f 0xc5c23dc47b0bcd)) (q (w 0x323434185550aa2 0x25dc61a45558be6 0x237a48cc0e106d6 0xda437e43e587ca) (w 0x15642f884d09243 0x15662458491079a 0x11ee2f9847b0d05 0x220c42b86610f05)))) (q (q (q (w 0x25064f988028cc3 0x1b7433582670811 0xdac4a0841d0a22 0x1342133c9050352) (w 0x10262458491079a 0x2f124b2c5f314bd 0x10740c2866b0b16 0x141434188a10102)) (q (w 0x1db22c5c0e10926 0x162e2c5833b066e 0x10741d7896b1179 0x2284607848f0102) (w 0x124c28286830edb 0x228419d876c9143 0x129c2c584930a0a 0x4741b9806d04ce))) (q (q (w 0x323a133c9050352 0xdcc03686330b76 0x219a3b6c2670b17 0x4162a6810507ca) (w 0x1c4c1f2c36505c1 0x1b448c83130f0a 0x3252389c27b06e6 0x22861b488679912)) (q (w 0x337c3898331066e 0x291400282e0917b 0x17fc6108241045e 0x221248ccc0d0c2e) (w 0x24624b5c41b0c3e 0x124c253896b0676 0x6a408e827b117a 0x1db413389050ea2))))) (q (q (q (q (w 0x1d465e587f684cf 0x1db652282db1739 0x22f619d85550c65 0x1e7a133c26717ed) (w 0x59c225496b883a 0x25de0a187f68897 0xa742e549858ed2 0x2d4a4cac569084e)) (q (w 0x122c18b802b019a 0x3360848a75091e 0xa024ccc02b045d 0x54437e49a596e6) (w 0x54652282db18ca 0x26ae5228c471841 0x2b02133c26711a5 0x1a0c44389650d22))) (q (q (w 0x12ec35946918672 0x17cc34885510982 0x130619c8c8d0d06 0x19822a8c3831225) (w 0x154426087830346 0x1b4319826706d6 0x126c4b0455186e6 0x200431087f68cc3)) (q (w 0x124c1b481048d23 0x55418b82230ab6 0x2472082c3390212 0x210443d856f0936) (w 0x784394455b8c46 0xc74149829d070a 0x1fd420e849b0a22 0x156c401880110fa)))) (q (q (q (w 0xce41b58a55020a 0x15441b9806d04ce 0x107415b4105920a 0xe142888365057a) (w 0x186c44881e10da6 0x192c22942b7986a 0xc7628886dd0a0e 0xe144ef82bd0df9)) (q (w 0x34f420e81e110d2 0xc5c16d8211063a 0x20415b80e10626 0x41448282670672) (w 0x199c4c38902856f 0x2042838183142e 0x208441d883f083a 0x129424d81671086))) (q (q (w 0x15441b582b70946 0x59e2c48105120a 0x4bc15e8031045d 0x255c33f81e1070a) (w 0xc5c3c28211089a 0x141413d810914ea 0x19845ba42b78672 0x21f43ff87f5083a)) (q (w 0x1b415b81671006 0x1544133836b06e6 0x2bca0b3c105120a 0x59c2e042b7853a) (w 0x1b4319827b020a 0x1a3a082c90506e6 0x277c3bc8365057a 0x66c0d186e5070a)))))))))) (q (q (q (q (q (w 0xce41b5810502cf 0x2024647410584ce 0xdcc036827b063b 0x2834502877288a7) (w 0x1546082858a8a0f 0x277c1b2823b0af9 0x20461e455b870a 0x30f22b7c88110ee)) (q (w 0x187c40187ff10fa 0x22a4141456f8ade 0x156c0f08b730306 0x38418983170422) (w 0xce4325866b186a 0x1af42b78cde8ab7 0x41422985510ab6 0x1c4a2adc36b04ce))) (q (q (w 0x156c066c0cd0926 0xce41b9806d04f6 0x1544133810508a6 0x99c19c80cc88a7) (w 0x9ec08288090aa2 0x254a066c37300da 0x1e0442281410936 0x15ba2adc61f1102)) (q (w 0x1fd420e849b12c2 0xdac066855b1006 0x41422988090aa2 0x323c13d837300da) (w 0xce41b58167020a 0x130431940cd84ce 0x2fda082c3391916 0x23f414040cd819a)))) (q (q (q (w 0x99e3bc868e82cf 0xc626816116c9 0x11bc08a8317045e 0x19443fa44539416) (w 0x1d2c24e87f48983 0x4941158b668aa3 0x15be0888a828ab7 0x15f65ec8115032d)) (q (w 0x24a2c5c6250ee5 0x8bc5dc461b8096 0xf5c0204651800a 0x65a020c0a7015a) (w 0x29e08a865116ba 0x1f5a056c0730e81 0xbec4de466184f6 0x1a3e00787b48cff))) (q (q (w 0x63a372c4ff1219 0x18c4527418f838a 0x1e060e38cbe8e27 0x28c23c2c3a91585) (w 0xd244b947b58b76 0x20ee2df8b3c8faf 0x15f2420c63117d5 0x31244c0457d8a02)) (q (w 0x14ce2998c2a908b 0x32ea454c3a319c9 0x75c27748fd8a8a 0xf1619f83c489df) (w 0x29a091c1a50245 0x6c402a40a78a02 0x2416280891080ab 0x4c347490d839a))))) (q (q (q (w 0x1e161ce87848d1f 0xf12454c39b1151 0x312467843c5840a 0x1a1e0d186869223) (w 0x244e088810b03e9 0x31f22adc00d0ab5 0xa744aa426f84de 0x200c3ff88070e52)) (q (w 0x22144ca8876923b 0x187c4c3873f1102 0x247469e85110dae 0x1b413d880914aa) (w 0x66c647880986e6 0x3340e68c0f03a2 0x40405148858a0a 0x28e1c28493181e))) (q (q (w 0x64c18780bd07c9 0x9140fd89510202 0xe141b582bd0476 0x219c15e8808861f) (w 0x28c1c28c8f06d2 0x14141b9806d019a 0xf96442836504f6 0xd941f2830f10cd)) (w 0x2214066837300da 0xcc4433430f86d2 0xc741b4830f066e 0xc3e1b9806d04f6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,123160269013145),(12,164715609380848911001848376570703369338914),(13,132506923327662),(15,8892389112049942503569),(23,123159598211216),(26,65289410570967669760229511),(29,7822338328240803946633),(32,435805674616520401644369838214),(41,8966180598543021383854),(42,386577386038278509654456906192164514570246),(43,85837127803393394184757267),(44,16624574905800796888285198),(45,100616455241785),(47,105557411708956),(50,827016490277817631779909394449),(54,1004403328727646255),(74,95668115996815),(75,1071986469458690252),(77,601709892007997355495731306630),(78,29319808829440772280672285),(81,2765619112912928477281683291737482341538586713),(83,599232500181676100324424941727),(85,8154384215269987958920),(86,1116971880478531599),(90,1040455773703315625),(91,68623707732133950399835851584589807650),(93,534854176828936409132123234440),(102,869295344000442415),(104,963870381855465495),(123,12885778496),(127,999886538719502471),(130,9187573045475551928473),(145,1072082975572320985181528924174),(146,7158165463545855164550),(158,103367622207080622914215958),(159,8892402629997260775591),(163,9187564047075276095689),(166,711654509138894875),(168,4929214864178933987426352881828008),(170,1094492919233421465),(174,10604478619),(175,3383607),(177,8486367031562886520896),(179,14508844018487257410519054),(181,27203930336646697224339496),(182,121508115734677),(188,16643981371),(191,12654610566797003505678),(196,810742502202146832),(197,11275575354),(199,716158662683549838),(202,8191142586633432547473),(247,10847144912192706764806),(249,873790146729820294),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(253,702645114417979425),(254,873791246241448070),(255,4929100957977402469016370397888576),(256,873797843311214726),(263,107214464712872),(268,194621209395299),(272,100616656593031),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(282,1026942225236975816),(283,34349391979108191297809778255867320902750264983586),(284,130855441146029),(299,8523413698179507732623),(300,75264635363083714307678358),(304,95669055742090),(305,128654404575370),(307,810742502202245148),(309,1026919682966642856),(311,1067478468093370536),(318,108202698242185890537791503),(319,1099011914909270196),(330,8412719699296049758367),(331,9187573050975391776947),(347,34155991763778151293124625),(355,4868335436231502411322187054260368),(356,1080969475564880016),(357,31435871654542306642878486),(360,226503757856816),(363,2312442300355490579888528234397714),(364,68915560944106289157628051),(367,100067639189650),(368,133052988022930),(370,72846451610424975155347600),(374,1058470172212674698),(382,6491118844266153468700924303376398),(383,1445686270402904102),(384,4949509608749678336012163389587478),(388,101716839293074),(391,74962330004115119665848367),(426,1116998273120780440),(427,175933739245600),(432,1062978719844130990),(449,16712081601),(451,702640713217089569),(452,827018908129916254040988852271),(453,188022327369750),(454,15705358563),(460,55617266144289887205113992),(472,255045269985395128635257913391),(479,117661167575174),(480,126457260597382),(481,126458200121478),(482,136903694672041),(484,131956429430928),(497,164713781428663573040849659881202540625954),(499,1099011915513651410),(500,12175328519691929477130),(502,13691871370),(506,8781708647605806137512),(507,28110882973767107906584590),(510,1071985919098724522),(513,435806883542358030672054009992),(516,614085967522769794793001386134),(524,1616854395612930118),(525,1116976276981882938),(537,1572928),(542,1013431425616298014),(543,71939720136026685193937062),(545,4169297444625050714129),(547,12618090910408166268950),(548,2951794321361710825489),(549,5801299032739517791501048969691167),(552,117661972979858),(553,40379965875886023518389849222873866396),(554,7084252339176946802719),(559,133605831123122),(561,616567590072766187079485161624),(562,8412544060560386654376),(563,133605831188693),(565,106394622792095407274688544),(573,1121529913046139031),(575,711652313672720417),(579,70428415494743934782554306),(586,7084252339178893434944),(588,126457260597387),(596,569517707998579936209697046678),(597,8412728726839155589314),(606,9187505493132019597506),(607,68917073752787108832157841),(608,100953792403944934086230063),(613,9150670557277784318166),(617,1049464069583937707),(619,702614872076328991),(626,1085473625350676640),(628,601707775797431643447206584473),(629,79170877382671),(631,68917073752772812697968785),(633,8412728729037172129949),(643,10552240204141474078742),(645,11142914363602015477798),(655,963870386016215063),(657,911191879182738430190909456473),(663,1013397337668722827),(665,70730536080009972552138919),(666,16242229475),(667,711649014735487006),(669,1639370194860736556),(670,15704653840),(678,98967590600794),(680,963853889651286074),(681,10551803340134145040398),(682,9187573054823950909623),(683,13208337187767973240879),(684,41210997086671241925566816638123311254),(685,38386083248055430993702981921683005586),(693,11437373169657520209951),(695,8191178615430451437703),(702,7932924198398517723281),(703,616567590146598210915469172888),(704,1117024664621465768),(705,1080992019110232232),(706,1117020816129196200),(707,74962256325246109491724454),(709,10469466140),(710,15704965174),(720,8781708621766947094667),(729,1099010266179010764),(739,1445717610041507888),(760,133605831139541),(766,132506923581610),(769,1020120928945452853645913292880),(772,75264598415569963344822440),(773,34155512044818656015917073),(778,73450656274817509529845928),(781,783711556978466950),(794,14351864145614343323654),(795,4464580488031405129753),(796,128655813935272),(797,14315123789751604543522),(798,14315123807345938333762),(799,14942159955973048975366),(800,15089733908562725388294),(801,10552249264671405326383),(802,1508763056686546982),(803,1950094375933706257),(804,1932159145617358880),(805,3547439),(806,157784281120800),(807,4169401060404110950432),(808,569519520206555588055367147667),(809,113648177709826064551198776),(810,3481873),(811,15235293352),(812,3547409),(813,1117023007769755754),(814,3416349),(815,3547421),(816,1080969473349263407),(820,3514655),(821,3547423),(822,14647165183078376472610),(823,2434136767347830231678982132613144),(824,1661876646850379798),(825,98967590600763),(826,8191142586633432547467),(828,1445681871819456550),(830,3481903),(831,711652309847171095),(832,34155991687194967395319822),(833,136905506881720),(834,36574286156372784414244886),(835,3579078221848289452046),(838,3547447),(839,107214665932886),(840,1916986),(846,3547457),(847,3219787),(848,16926990841650492131713038),(849,14647165200672710262850),(850,819754099772031030),(851,8855301930079440609313),(852,8264843959342521901073),(853,1585388578895831128),(854,3187019),(855,1116991675178483832),(857,1099011914909532372),(858,614091105974102072920221810888),(860,16644915320),(861,3514703),(863,100957481266341228285886534),(864,126449676247098),(865,3449175),(867,3514711),(869,1071985917487882413),(870,3431504269258680164366),(871,132506923630800),(872,1053922586415644778),(876,1090003616747094217),(877,4464580488581832179744),(879,702640708787593232),(880,122114716163302961300955174),(882,1013424278857834649),(883,2941263),(884,75264635363109006095352008),(890,824256598411174023),(893,134156593750236),(894,1026919683100868776),(895,4169432588352093552672),(897,4169450606599229603872),(898,8892402621749313249456),(900,36573843403009611417452576),(901,3449191),(902,36574286156398625823326246),(905,8228072111824878878862),(906,238048629882912),(907,4169450593402942259232),(908,133606502310101),(913,242),(914,864786795631353905),(919,614091106047866530116069335240),(923,75264598415575460902961320),(925,8966144558197707735208),(931,684627416971264024),(932,1116992773347090489),(936,123155772055610),(945,1835104),(946,2730433392477196206094),(947,1089998115766198441),(950,4929195041722767182270459830059038),(955,31435871654537908059422734),(958,15705358438),(960,999886538987937931),(962,8892389116998885998797),(966,16309305525),(971,67405547493827958780666004),(974,1974494),(977,1008905284121591904),(979,869291496448450713),(981,80273610948666),(983,864771402066083904),(984,10588940064447313485871),(985,1085496717980582060),(986,8966176093294126874824),(988,80273610948698),(990,1008886590141939808),(991,1121528814205984976),(992,886438821569410275905742102615),(993,1013431975707648145),(995,299615645461891771489036132384),(997,1425454),(999,67103315912804819283296390),(1001,8264925050529462878257),(1002,3579082729848245190685),(1003,8302034751046783672473),(1006,8781713157805590683853),(1007,69518842685763405895426071),(1010,2398342468351690014751),(1012,828762947891486873),(1026,864774697848676383),(1033,31133086873872682381991961),(1041,3514721),(1044,716158662817660986),(1045,4888650045273050160963861810184224),(1048,1089995916742942889),(1053,8523269561548874842287),(1056,67404772608979124358602918),(1058,74962293218737005958398120),(1064,1179664),(1073,16242180192),(1075,133052987965608),(1077,1022435325195247754),(1080,8781690634858845749382),(1081,711654512695975969),(1086,86865311293455),(1087,711652310518341665),(1091,9187573055373639614641),(1092,1026942225639678146),(1093,911181903773496907051444265040),(1094,3383655),(1095,1080943079298834479),(1096,3383583),(1097,2629919),(1098,1445673074652561430),(1099,12081004712),(1100,1364647868610920486),(1101,9150621011627119288416),(1102,9150621011629736509529),(1103,8781704117616959930506),(1104,133053860446376),(1105,2941215),(1106,19647110820264355939139598),(1107,3449209),(1108,75264524673636264870224048),(1109,4464634540573453647904),(1110,299616552525258935523852427281),(1111,1008859099196284955),(1112,1094503917638443206),(1113,8412692696941886718105),(1114,3383599),(1115,31133049948863736691679246),(1116,299615645461932312132019552281),(1117,36574286124865180886564896),(1118,9187573050425300492471),(1119,1040432130579177622),(1120,2892063),(1121,34155733468797935313666062),(1122,614090803816416130059610947782),(1123,1013431976244936864),(1124,3088743),(1125,8855473062466563088465),(1126,1914087023150120998),(1127,72241730450702581410390176),(1128,3023183),(1129,1245208),(1130,11142297321521979711530),(1131,15839469781),(1132,8966203116540420317386),(1133,3023151),(1134,11806425149669892284448),(1135,34155733468821026131673119),(1136,1292558934397468686),(1137,130857723322563),(1138,68916963040788673358667911),(1139,107),(1140,599232802671385407818036232278),(1141,1008911880251637793),(1142,1490998),(1143,1020099166546597742856454406176),(1144,968374535870169230),(1145,11437526296992653131814),(1146,999917328803635350),(1147,34155733468806181718056982),(1148,126457864577158),(1149,1062978716488294539),(1150,74055672636498179599646886),(1151,1071983720276967622),(1152,725165861937872960),(1153,500915750973232424705161973518060919259202),(1154,968361891486441614),(1155,136905506832562),(1156,1085498367852429514),(1157,2398292919958622093326),(1158,968380033428299918),(1159,1026919682631073959),(1160,72846562277375322143342768),(1161,7158160953350030549130),(1162,711654513232846881),(1163,3481935),(1164,616567288062681219505960968366),(1165,8892344075504450085024),(1166,5030631862443018974702822054289440),(1167,3449143),(1168,1026926829993615528),(1169,10201423896),(1170,1026944424931295426),(1171,2398328957552807952398),(1172,15369502876),(1173,1080990361923018823),(1174,2398328961401299927062),(1175,1292563332980850710),(1176,1292563883072208918),(1177,1876188),(1178,10588976081698453446681),(1179,26599578080260235488083990),(1180,3383639),(1181,3088727),(1182,26296202859679909463449626),(1183,8486326530506415587462),(1184,1966192),(1185,529886092631004818937351421966),(1186,1040432131183337622),(1187,9150593984536427307062),(1188,29319845718421472788291606),(1189,7626800096939443895885715120914528),(1190,255042247670697459528776204305),(1191,15973753047),(1195,116560246309013),(1196,122060220686486),(1197,136905506963634),(1198,1094504467595583658),(1199,3383631),(1201,1094503917571162290),(1202,9187573055373639614631),(1203,136905507012824),(1204,2744607),(1205,1080950778497736734),(1206,16309330130),(1207,26599578080260235488075790),(1208,234),(1210,1044962120432017583),(1211,31887917817883),(1212,1040432130981970062),(1213,130857387450534),(1214,13208413754460270542886),(1215,14508844000472858901004302),(1217,16711983288),(1218,85765799534619),(1219,3481969),(1220,130857655943341),(1221,1116998273120780461),(1222,1035927975893524519),(1223,65289669010057027776749704),(1224,12215279762),(1225,2028404384168011861222355525255174),(1226,111225640025575111036100625),(1227,157784281055264),(1228,1035937327380496551),(1229,1116998270905163831),(1230,13872496542762075086873),(1231,13208332681418425950255),(1232,8006792252681929171110),(1233,1661854653933207566),(1234,11142545068429752524842),(1235,13872496541113814548536),(1236,702611573541429275),(1237,73148498417721920294600872),(1238,7084261359569871495198),(1239,15839494325),(1240,130853629173902),(1241,1071952929991499918),(1242,1612416766616289350),(1243,1013416029702013078),(1244,7416487435123968778406),(1247,8412710712439907877058),(1248,614091106047893552814687387848),(1249,105565197312156),(1250,8892357587952331268290),(1251,1116998273120706712),(1252,1040428282691272873),(1253,1121515066820534441),(1254,569519520206555583657253429382),(1255,106115020226720),(1256,515043509754858294182025461899),(1258,68010268680587349425651862),(1260,8191075032088930558091),(1261,8539496118570289373311757392994342),(1262,74961702850856956909060248),(1263,106115221528736),(1264,1013431976714641568),(1265,1441205211435040793),(1267,8855450587357031080093),(1269,3579082729848245190688),(1270,12987016787981636993041),(1271,1121530462063894697),(1272,136905573990569),(1273,16107044923),(1274,26599578134303431016529945),(1276,10551929440923711389721),(1277,8302034753246612430993),(1278,1950076232918024206),(1279,1693488165703065688),(1280,1974509),(1281,29319698144468883111936022),(1282,10551947470165694996502),(1283,8412728726838417309849),(1284,29319698112917294823981070),(1286,10551803340134145040406),(1287,5756068777307792465944),(1288,596758433233548811791408177292),(1289,8191070525190499868814),(1291,1585329197751697440),(1293,3579064711052293357600),(1294,36573216146123571549315086),(1295,29319698112917294823981078),(1296,1657386792527921249),(1297,26599578080272879938953242),(1301,1085494518957662409),(1303,55616491349509745386070151),(1306,130307900334302),(1307,8302034751047790174353),(1308,69521425955105635693035714),(1309,238048629948448),(1310,194068164837408),(1311,8744815162209313816770),(1312,8966203116541158547657),(1313,1950088878576943126),(1314,8486331036855090659496),(1315,1540287703315832914),(1316,8006323827735697686560),(1317,16175161566),(1318,13208413754460270772294),(1320,29319845686869884500394001),(1321,869295345343209638),(1322,15772475614),(1323,828762948696940713),(1324,136905506963666),(1325,136905507045596),(1326,10588867998056041406493),(1328,1121529911972389045),(1329,5030592245946530158944270576828599),(1330,999917324843294791),(1331,36574286156395326617550880),(1333,436899746356125713),(1335,106397794988027802357596174),(1336,9003074082841747325122),(1337,12322934004627232448586),(1338,968375087236792473),(1339,999887088878010507),(1340,1076448282543308939),(1341,1288047087694594065),(1343,1121530462130938039),(1344,188570606698528),(1345,8191075032088662122631),(1346,10551929440373620023313),(1347,72542670448848202592682128),(1348,175934276116512),(1349,34155991687204313848217632),(1350,1612345848116297815),(1351,1026942224498704541),(1352,1085498367919333575),(1353,1085498367919333552),(1354,68916704736828746720600217),(1355,8966180598543021744322),(1356,1094504467595583690),(1357,133605830860978),(1359,55497418982291613162780012704610574354),(1361,1071983720075436198),(1362,133605495554226),(1363,8892389111500656754889),(1364,29319845686869884500394006),(1365,132506923507913),(1366,8191183131674529751187),(1367,596756016009306079611418329248),(1368,1540287703315832854),(1369,8892389113150393884832),(1370,2709856361877761168784204324295125506414813329),(1371,8191327264457543041159),(1373,1089998115698892935),(1374,9187505488733838868674),(1375,9187505488733100589209),(1376,1121502421899804825),(1379,75264487744095128357609640),(1380,1121529912375042229),(1383,72846451646456524242059458),(1386,1121528264047395029),(1389,34156139337730741036646417),(1390,1860043276859138130),(1391,554655475059841308543908249744),(1392,1008927826257715356),(1393,10551929453568162258958),(1394,1026942225639629000),(1395,8966117537701804040339),(1396,8966117537701803770003),(1397,8892389114799325806786),(1398,12987052816778589241376),(1399,614090803816416130059611087046),(1402,8191178615430451511443),(1404,75264044999740253590274208),(1405,134156190974157),(1406,1950089428668301334),(1407,34155991763778153507848224),(1408,8191178615430451503246),(1409,4169450602748791087136),(1410,1932106369059225632),(1412,1013428126947156118),(1413,10551929449170115747865),(1414,6715299456500600873014),(1417,544988887400325145),(1418,123615100291544634567647238),(1420,3579078226248617820189),(1421,8781442908838773792903),(1423,85765866643483),(1425,36573843430029008950460454),(1426,36574175471422335722389542),(1427,1049465169229701263),(1428,67103352950413653208907911),(1429,1117025214175502509),(1430,1085498367919390893),(1431,869296444452053046),(1432,10551947455322220896270),(1434,1657454962584191024),(1435,4827785482278861670450123736801302),(1436,9150670557827942441133),(1439,1094498968359321746),(1441,1040432681274695830),(1442,71938244391981243870298246),(1443,968361341193633882),(1444,71939609680754869359984774),(1445,684600475714592801),(1446,1116954837042126938),(1447,1441187618107924497),(1448,8191322730618527391891),(1451,15369437304),(1452,1049460773398061206),(1453,9187577545775906037912),(1454,73148498413213370851410063),(1455,1071983720074961031),(1456,106114214731921),(1457,8781690634855624401031),(1461,716156463526002778),(1462,136905506963638),(1463,4169279430226541232145),(1464,47757883046016325444173850),(1465,86871082655759),(1466,1504258906229702670),(1467,1657386792259026961),(1468,8486511180284925698087),(1469,1008885488952279121),(1470,4169401058205691543566),(1472,132506923630768),(1474,1121530463204548777),(1475,129207784300717),(1476,1504264404458881038),(1477,34155991790804699544371238),(1478,864777994169081871),(1480,98967590600762),(1481,8191142586633432514695),(1482,8191142586633432539271),(1483,71939498793112749145948328),(1484,133606032556246),(1485,1035914781552861214),(1486,810742502202261534),(1487,864790096045736000),(1488,7084337941660231131200),(1489,1085464278964977830),(1490,1116998273120755879),(1491,72846562340433964538658987),(1492,8966189605742276296870),(1493,1035945574924869696),(1494,8966189605742343676070),(1495,1071958427885191337),(1496,968374537145409671),(1497,1860043827621675046),(1498,121510397894802),(1499,16376365229),(1501,4503175306851764172512269949812870),(1502,12322888965331752443921),(1503,1585329197751664672),(1504,132503567720617),(1506,1116976276981891161),(1507,36574175471427282584936465),(1508,596759038582136557562832109744),(1509,1008892084679827514),(1510,15704752156),(1512,73450730043779953600913542),(1513,788217355763310608),(1515,963857191876902935),(1518,16175194339),(1519,55617118610871343442477204),(1520,1121502421899878560),(1521,8781690634856295686279),(1522,8412728724089973784721),(1523,1071953480082710663),(1524,1004399485672153223),(1526,111225640025577860217970735),(1528,132506923532469),(1529,15704768542),(1531,1294366),(1532,74962293209714411527602344),(1533,596756016009306079611686912194),(1534,1008885483583037465),(1535,8892357580805304238225),(1536,1094503917571219657),(1537,71939609680746622150295702),(1538,1094503917570941109),(1539,1121502422369714342),(1540,1116976276444995642),(1541,9150548930945954291766),(1543,1117015867252736089),(1545,869295345208991904),(1546,869295345141883040),(1548,36573843430029010091311142),(1549,1914091971019145233),(1550,131955691233424),(1551,1071953480082833547),(1552,1089972277175812262),(1553,15772401839),(1554,9150449805020680085568),(1555,69521204589670402100478086),(1556,1071984816164249742),(1558,15503966383),(1559,1080963972637270070),(1560,1288055334031802390),(1561,564568668182809485254904529056),(1562,1288055334098952214),(1563,3579082725450198679581),(1564,68613661539609205741576364),(1565,616567892451844588970341572791),(1567,14027415690),(1568,1071985919300223180),(1570,15973834981),(1572,132507124932784),(1573,614091105974070521880817033383),(1574,101167351849095),(1575,8191178615430451536019),(1576,8191142586633432572043),(1577,1094475325906346131),(1579,1099011914909589718),(1580,8191178615430451511449),(1581,8781713157805590298796),(1582,58639691477383589835980938),(1583,136904768422069),(1584,39549157744366023161490262293113553030),(1585,13577348635934461394961),(1586,124806650757288),(1588,13872496542763753201720),(1589,136904030462136),(1590,1932106369059192864),(1591,1040432681274720431),(1593,1013416030842986649),(1594,9187500971938058436776),(1595,1121521114201645228),(1596,810742502202212376),(1597,824254950418882710),(1598,1026919682631098536),(1600,1616818657659502606),(1601,10552240204141474078734),(1606,136905507012792),(1607,1982698),(1608,14362001467),(1610,1089970077414260850),(1611,255032272593907155633241767950),(1612,1950111969327906841),(1613,9150620988537844391975),(1614,34155733486820580227538966),(1615,12322888959833321889823),(1616,11437373169657520111647),(1617,1071952930192834726),(1618,1441214007527989280),(1619,1441187618577702937),(1620,11437247068317056942099),(1621,7932973744041330139274),(1622,1771099121151472033814),(1623,15033172027),(1624,16711983320),(1625,8855301948225745174700),(1626,16643981403),(1628,614090803816416128956676489358),(1632,117570471193471488694116358),(1633,1121530462734844057),(1635,1657386792259166225),(1636,1094498968627724434),(1637,16175055023),(1638,589330189383476958465745035430),(1639,1121529912375124149),(1641,1753174),(1642,1013430876397371481),(1646,1855518784295788569),(1647,16242098262),(1651,132506923532405),(1652,3579078221850571309085),(1653,105565197263004),(1655,36574175471427282584993817),(1659,1360165705768886310),(1660,1121529913650503862),(1662,1085497268340654256),(1663,132506923434160),(1664,7896026205551489368087),(1665,68917073752784910211891360),(1666,1121530462734917785),(1667,73451025250240728497700998),(1668,105564660375708),(1669,963823652813062173),(1670,194076217974816),(1672,1585388572453380128),(1675,12282405030),(1676,8892402629994106716329),(1677,10551947470166701637663),(1678,72846377841457033391915177),(1679,8929052894624254124201),(1680,1441218405574565920),(1684,14206428078128464511811598),(1685,14508844000472858901004305),(1686,1445673074652561422),(1687,130845172359183),(1688,12987052816778924843040),(1689,13208332681419566800943),(1690,1121529912039489715),(1692,136905372786861),(1694,131951059804241),(1696,3210026233041166532633),(1697,75264635291046463315312792),(1698,58639506973898111863349386),(1699,8781474434036165386382),(1700,136903694655641),(1701,15705309280),(1703,31133086873877080428503066),(1704,9187564045974891733137),(1705,71335294353921087464898728),(1706,16241918016),(1707,128655746097216),(1708,15705047104),(1709,292759817121169425),(1710,132506923171921),(1711,9150404794861318774800),(1715,1080969470195408960),(1716,15369765020),(1717,34155991763780351524462624),(1718,134702188167317),(1719,1080949679992332315),(1720,13023910258534722691104),(1721,34155733486830477442932768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395568,get4 s2395568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6610782d90ab5 0x187c39f8bbd10ed 0x1b4c4af84c119be 0x246469e84930a22) (w 0x9ec0e88c8f14aa 0xcec066837300da 0x26aa18ec30f0706 0xda4610823b05b2)) (q (w 0xcec4c1838506ca 0xb640cd831c85b3 0xb66066827b061e 0xf7a187c27b0b81) (w 0x9f400c431d875e 0x1ce42b48b75076a 0x1cc439e872d0e42 0x265441f40199a7a))) (q (q (w 0x93c32b427d9086 0x844128802d0b36 0xa0c140809f07c2 0x159c2cf8073081e) (w 0x192c15b829d15b6 0x1b4c4af86dd0cb2 0x1941bf83810a22 0x261c1c4801904fa)) (q (w 0x1b5c312895f111a 0x247469e85110da6 0x25c42c48a551496 0x66c2ee8505181e) (w 0xdcc03681cd03a2 0xe32127c0cd05b2 0x350c2bf8a5b0b1e 0x15542f983e588c6)))) (q (q (q (w 0x14140e6824f0676 0x1b416c8633019a 0x1a7c33b424f86e6 0xedc0f7825507d2) (w 0x1044141828107e6 0x15b456d8073081e 0x303c19c80a283df 0x95615e8c128147)) (q (w 0x2a1c0fd823b0fd1 0xada140c36b070a 0x19414e899503de 0x18941c4801904fa) (w 0x192c4af888d130e 0x144436e86d30dae 0x7ea00ccd3d123a 0x64140833906d6))) (q (q (w 0x29542c485dd05f6 0xb644b88a4b0146 0xdcc03680cd049e 0x225a00cc27b0a0a) (w 0xd9400c836904aa 0x15544434019849e 0x6419d8383070a 0x1b416c8633049e)) (q (w 0x3245dd401986e6 0x18945e240658016 0x1b418786328147 0x88c31c41ef86e6) (w 0x7bc1bf8365062e 0x7be00c80cd022a 0x214a0fdc0a30835 0x213c3998857132a))))) (q (q (q (q (w 0x1b5c4c38625049f 0x7ec69e891d0a22 0xdcc03681ef14aa 0x3340e681d10336) (w 0x7be1b9806d0f3a 0x1a3c170800500c9 0x45419d831308de 0x2592032c1d106ca)) (q (w 0xc5c03286330aaa 0x9ec0f7833b0706 0x6408a837300da 0xcdc5564065819a) (w 0x4540cb80a716ba 0x10241d58010814f 0x32c1b482550672 0x2aec474861b155a))) (q (q (w 0x12c1b2846f014e 0x29e08a8193032e 0x12c5568c4d0f9d 0x7be08a8193032e) (w 0x12c0fdc36b02c1 0x9f608a8193032e 0x9f422785590ca1 0xcdc08a80a70c66)) (q (w 0x7bc19d81ef0672 0x1b4066801900ca 0x661b9827b0a0a 0x172c032c8d116e9) (w 0x226c066c073014f 0x217c52a8b7b10ba 0x1cd413d87d30c46 0x292c311885e84fb)))) (q (q (q (w 0x20e43fc827d10c2 0x9f600c81d503a2 0x2fda032c06516ed 0x295442e428184fa) (w 0x646a542d990be 0x303c4b7875485c3 0x504224430f9072 0x240439a8b7b0eea)) (q (w 0xed43fc830f03c2 0x292c16c88610102 0xdcc41c82e10b12 0xc3e140819b0032) (w 0xe2650e86df13e9 0x1b7a1d5c9230eb5 0x12844fa838900de 0x200c26d860a8713))) (q (q (w 0x2dda204c7690fee 0x214c427829d169a 0x102642884090c4a 0xe2423b83b510f1) (w 0x199c36189870812 0xe260748c350cca 0x1d740a083b516dd 0x1d0c38d87590e96)) (q (w 0xa7460d43898712 0x210c41f86670ad2 0xe2442387310896 0x7944b88a4b14aa) (w 0xa0418781df03ce 0x218a13ec27d0336 0x3a450642818032 0x17cc45e83e4861f)))))) (q (q (q (q (q (w 0xcec14081050c66 0xe4c2f3410584fa 0x16a42c784bd0503 0x17cc290862f12e2) (w 0x260c39186330d06 0x416082827d0676 0x10ec29488c7099d 0x69438e427d93ba)) (q (w 0xf960cf8b308713 0x1dfa204ca0f0e89 0xe22225c79f033a 0x2dd21c4c409033a) (w 0x108403244638842 0x1ca43ff856900e6 0x1963fa88071006 0x1cd21c5c38b1041))) (q (q (w 0xb6444d8b7b019a 0x2dda066c83910c2 0x12842b483b50ce2 0x20dc42b8853109e) (w 0x19442888d30c4a 0x67c0a0894c85b3 0x18945fb8773109e 0xb1c2498c9110a2)) (q (w 0x38406682d90fae 0xa4c11d8065062e 0xcdc12a838506d6 0x29542c481050032) (w 0x166a032c27b12e2 0x17a4314862b119e 0x2e6463e86fd08be 0x1941b486570f46)))) (q (q (q (w 0x1c8c319801912e2 0x1852032c10506ca 0xda42728bdd1732 0x414319836500ca) (w 0x50c0bf40658e46 0x89c2df8586819b 0x1fd424d87f8820b 0x16fc4bd883a82ff)) (q (w 0x1aa43ca42c7844e 0x165a16cc8730e6a 0x1c243fc445f8b7a 0x112c3ae44c1900e) (w 0x148622e8a388897 0x61404f81210c19 0x19ac32c8123114e 0x10845bb87010df2))) (q (q (w 0x48e0ce87748243 0x347a2aac25b0519 0x27f43804559840a 0x1ca40708b77034a) (w 0x15a411d82bd062e 0x1d2c5c8878910fa 0x2c222adc2930ffe 0x8ec11787a30056)) (q (w 0x582015c109062e 0x1d9a2b6c19314f2 0x12ac4ea459b866e 0x182e215895917ca) (w 0x185619b82ab1075 0x1c0a30dc3370ab1 0x295c52246398ad2 0x196600c87628ca3))))) (q (q (q (q (w 0x1ffc338c625109d 0x640ea87628cef 0x1ca42b481208d1f 0x1ffc3a58789111e) (w 0x4865b988071006 0x215c429829d18c5 0x199c4c3862510a2 0x2dcc5fb869f9906)) (q (w 0x48609086710242 0x1a3c3b181e503ce 0x1f2c00c819b06d6 0x201c2ad88028ce3) (w 0x48415e86728ab7 0x64015855b06d6 0xd940f7838513be 0x4863e580650ce2))) (q (q (w 0x10243b081b10e3d 0x67413343898712 0xe2415e876d18f2 0x277c1b5802b0242) (w 0xd9400c81ef070a 0x1c8c3e580650ce2 0xcdc1b488968057 0x25c2015c3650056)) (q (w 0xa2a015c02b1846 0x33409e4065887e 0x4860bf8806819b 0xaa09ec2ab0709) (w 0x29544b8402b8f3a 0x6b44f6402b8056 0x10262cf88fa83df 0x168221fc21b183d)))) (q (q (q (w 0xcb43e3455b810a 0x201443f878a8b43 0x8be11f822e8ce3 0x1832339c1bf0e55) (w 0x1a7445388dd02c6 0x58e28886dd0daa 0x1a3e5d081c317a5 0x1d2a354c1c10e8d)) (q (w 0x33ba36fc7ef0382 0x31b434d4709865a 0x40434781968e43 0x22c509472d8336) (w 0xadc196871a8e63 0x58a39fc5690f8e 0x1cfc3ac88cb065a 0x23bc448818482c7))) (q (q (w 0x1d1e14d841d0102 0x1f1c196875b8e8a 0x1d1c3cd476d81c2 0x257c477476d8eda) (w 0x107404087cf8822 0x16e02d88dc8fa7 0x280a33cc67906f1 0x334c070841d1756)) (q (w 0xcb446947d7822a 0x2c643bd47e98f8e 0x1e0414d87e9109e 0x45460787d702c6) (w 0x58e3e585050056 0x1e2c2538b8d1185 0x1d6a3ebc0e10e9a 0x1f5c3b680e1094e))))))) (q (q (q (q (q (q (w 0x3843e5802b02c6 0x10cc3a38bf682c7 0xac07081630202 0x129c46941638f96) (w 0xcb46b8473f8e7e 0x1cfc44e87590a22 0x1a7402d473f8a0a 0x16e3e5888b0e02)) (q (w 0x16c4278ce90ef5 0xa0c108873f038a 0x1f2c21988ef116a 0x20c69e872500d6) (w 0x16e01581930332 0x15a414d841d15fd 0xebc3e98bf68333 0x124c24d8cd3091e))) (q (q (w 0x19dc39fc29b0332 0x16c3e5802b0866 0x276438d405b82c6 0x6bc0e08bf718b2) (w 0x58e0cd84330386 0x16a339c6730e99 0x10ca02dc02b02c6 0x18943dc41638056)) (q (w 0x1d444f547478f56 0x75c097475b8a0a 0x94c0b5476d81aa 0x1dcc3ea867909ce) (w 0x8bc3b6875b0c4a 0xb7407d83150422 0x1c8c42888d30e8e 0x6643e5416b8f96)))) (q (q (q (w 0x1c8c5738746845f 0x8bc249849b19a6 0x8be0b1805b0cee 0x6bc5fb8af50e8d) (w 0x16c0b1822f0336 0x4040da874c80b7 0x66c0ad81970ed6 0x11543c541638096)) (q (w 0x34f403987ce845f 0x65c1d781cb10a2 0x234c084873f091e 0x124c24d84a719a6) (w 0x12c14d86770332 0xac02d84330f96 0x126c2458cd28333 0xc9c0b542538926))) (q (q (w 0x109418d832d0656 0xadc57f87c70846 0x30c065856904a6 0x1f2c14d87470cee) (w 0xac02d84330332 0x56c080874282d7 0x6665fb804b032e 0x6645fb89cd0e8d)) (q (w 0x66c0dd81af0382 0xac02d843302d6 0x5ae56e86d280b7 0x234a02dc05b1281) (w 0x2a2418b41998e12 0x2062129c97d0422 0xc563f786231846 0x172c2e282930811))))) (q (q (q (q (w 0x144436b89870657 0x25c433b8569083a 0x108e6118bf28813 0x94a212cc230ef9) (w 0x1c0437b869d111a 0x123c1d7832b04a7 0x107446985690212 0x129c66989710cee)) (q (w 0xc5420484930936 0x17aa195c05b0056 0x308c3684409889a 0x66222ac7ab0c46) (w 0xc6c60c419981f6 0x66418c83130422 0x15a439182dd0866 0x1c8a0ccccd30936))) (q (q (w 0x1092273c10f17a2 0xac22a84e70332 0x203a0ccc32b00b6 0x14b4386432b892a) (w 0x17b42f782110636 0x10962f583190626 0x12560dd81af0ec1 0x6bc3cd422f845e)) (q (w 0x7043a144e7902e 0x1cb40b1815b0376 0x19d422a41638016 0x1cb4354445595ea) (w 0x15a421246758f5e 0x30c06587230cee 0x11540b186750192 0x6bc21140c38336)))) (q (q (q (w 0x6bc2194163862a 0x6640618162862b 0x21ea061c05b0056 0x16c40186231846) (w 0x16f42ad405b8186 0x58e65a88568187 0x71462c405b80b6 0x109639783ac8847)) (q (w 0xfb221fc2af087d 0x86c145445587f6 0x2ce22adc5b9055e 0x13a41b845a78b4e) (w 0x21441028203085a 0xa642eb88451526 0x2c4c4f588d30526 0x25c42d185b50866))) (q (q (w 0x17f413687b28533 0xf341e88134885b 0xf461fd8096879b 0x32606480cb0bd9) (w 0x32e4b88a4b00b5 0x1c6a274c4611471 0x2fda2fec1c30382 0x2d643674315862a)) (q (w 0x1caa33ac5b5084a 0xe1e1c3876b0372 0x19e63cc81af1029 0x331a354c9570261) (w 0x16a453846d18ad2 0x17e420447098742 0x1c3622785ec8813 0xfc1ef472d85ba)))))) (q (q (q (q (q (w 0xc640808358807f 0x7f40f981f7024a 0x150c2e943598402 0x23fc577472f8a82) (w 0xe6c1c788c48e7f 0xe6e1518a8a871f 0x1a0a3adc67f1a01 0x6dc38d4127824e)) (q (w 0x1ece0898a828f57 0x5160a281490c69 0x5260d981bd0e39 0x1d0a3dcc10d15d1) (w 0xef424447ab8f56 0x1f1e13980688913 0x200a3e7c23d0709 0x14923e9c729198e))) (q (q (w 0x20bc1d647d7839e 0x4c59f480990d2 0x372410c3950726 0x20fe098813705e2) (w 0x1eaa42fc5a3012d 0x6cc3b441498292 0x266c3ed47ab8e96 0x205c64b87da90d3)) (q (w 0x123a439c78b171a 0x1c7243bc0250042 0xf0243dc1ab0342 0x454478848f10ee) (w 0x1d545fe879490ff 0x6bc407447f88fe 0x1ccc0e1880e910b 0x221644287929117)))) (q (q (q (w 0x22763a981b30ee5 0x22f63c981a10ee5 0x1dac3a6819d0f15 0x231e0d387429187) (w 0x202a465cb4b101d 0x39c44a48cf834e 0x14fc62048e9994e 0x1d540de873491df)) (q (w 0xb740fa45fd8bfa 0x107c52848ff8112 0xb0415d854c9203 0x1c1620087049233) (w 0x247620084050d69 0x248e00280c5184d 0x25461e081691651 0xb7a4a9c4310a51))) (q (q (w 0x84c1814955889e 0x14845f242138646 0x1f2c10a850b0862 0x75431985290b7a) (w 0xc8e27e884f109a 0xc22290cc230f95 0x25442474309818a 0x2546280811510fe)) (q (w 0x2552374ccb10dd1 0x185c2f385e9068a 0x272c5f0434594fe 0x68446349558696) (w 0x256601582de918f 0x65a4b0c2610b31 0x5a608a88f102d2 0x4f24b9c41d10a5))))) (q (q (q (q (w 0xd9c632813d8692 0x2a524bdc1d906c6 0x28da4c0c6e50796 0xef447249838862) (w 0x58424c848e91cb 0x1e5224cc87f022a 0x8bc40887750342 0x2cfc06285ec845f)) (q (w 0x31941368ca290ff 0x42463d8227020a 0x13f4318801702aa 0x26564988180820b) (w 0x15044b684810ab9 0x2a4a2a0c6310a7e 0x4c24ddc631056a 0x2a4a4dec0d501fa))) (q (q (w 0x13ea4e5c5a30b6a 0x2a5c29884050be2 0x14a40e9885093a7 0xcb454584150842) (w 0x1f2c3a985690536 0x308c4c0884f10a6 0x21344928a551496 0x21424eac4f109fa)) (q (w 0x1a4c4c1889114f6 0xc84474837711a6 0x384040890a93af 0x272c5ac87cb0526) (w 0x276627e8acf1996 0x214408f898311a5 0x29ec28381650c1a 0x1a5c448865d114e)))) (q (q (q (w 0x2c7c1bb86930d2a 0x10841d78448823f 0x260c0848851091e 0x15a408f832d11a6) (w 0x275c3f089d910a6 0x1e4c58f8a55109e 0x13b427a877313aa 0x203c424892509fa)) (q (w 0x1384312884d10ae 0x16d4212411f92e2 0x27561d08ae08d2b 0x208c33a8a1710a5) (w 0xddc3a9869b0206 0x203c3f083211626 0x1ee424c862510ae 0x13ec20083a909c2))) (q (q (w 0x274c4ea8a3908ba 0x126608f850512e2 0xf0403580310155 0x384335848f1906) (w 0x1bfc55486dd0526 0x214c20e8a170ad2 0x2c4c42887530d2a 0x213c3c98b1f1202)) (q (w 0x12643128857101e 0x117427d83a90802 0x13844e989d51472 0x2ae08f850512e2) (w 0x14fc2a282df0bd1 0x12664a88a8f041a 0x5cc4c58cb30161 0x21dc02d4951826e)))))))) (q (q (q (q (q (q (q (w 0x4540b488f50cea 0xa620b4c3a509ee 0x2a443e58a95178a 0xe942d185b51996) (w 0x35cc290429990ae 0xc8414c867590a6 0x10cc31288ed10ae 0x1ee452a849902d2)) (q (w 0x13e408f897109c2 0x189442642998156 0x275e03888509317 0xdb407089191216) (w 0x272c5488293091e 0x18ea48cc5a30b6a 0x2aa46608377064e 0xebc1dc848f01c2))) (q (q (w 0x16f404b852d149a 0xa7c2e287cb0b3e 0x22344c3829b0542 0x1b4c36b86ff0d3a) (w 0x107450b85690dba 0x213c3c9891910a6 0x212c3db8857101e 0x262c5478625104a)) (q (w 0xa6452a84f909c2 0x2ae4b8811f0156 0x211214cc117156d 0x168c2d382b51a12) (w 0x2cc4c945a78c62 0x594193807d00ee 0x19ac32f83771906 0x1b74150829f0d3a)))) (q (q (q (w 0x107450b8c371552 0x214400b85a710a6 0x2c7c58989010ea6 0x215c40787730f26) (w 0x1894412884b0f6e 0x14144e9850109c2 0x189451088528167 0x4d423586d7130e)) (q (w 0xf7424186fd05d6 0x17a41208ba50ace 0x189c55188b107ce 0x29041dd859f0b56) (w 0xeb42708a970a62 0x13e431888ef09ee 0x25c408f80ab0166 0x2f1415780168543))) (q (q (w 0xdb41b789eb0a9a 0xbae28289cb0526 0xfcc58a86f30a75 0xee46978b890306) (w 0x25c29685490a96 0x261c14f8a210b3e 0x1bfc335895f111a 0x15a436e86d30dae)) (q (w 0x1e4c1758853142e 0x1edc42b880f109e 0xeb41508625104a 0x2cc27c84f711de) (w 0x47c05586310a02 0x2ae4b8858909c2 0x1dcc5f281b70e65 0x212427684f50a52))))) (q (q (q (q (w 0x66c312884d101e 0x6ec3b9411f8156 0x2ac312829f901e 0x17f433942a1823e) (w 0x90c12282c10272 0xdb40ba836f18ca 0x25c47783ad1396 0x14140cd85a30b6a)) (q (w 0x12620bac4f709f2 0x150c33c8a970f72 0x254409842eb951e 0xe4611816911ea) (w 0x232c44588850206 0x5d41758a550c4a 0x66c4b8811f0542 0x168c4dd411f8156))) (q (q (w 0x47c27e8cae82d3 0x2ac08f8501062a 0x45417783508157 0x1e4c3268a0c823f) (w 0x47c312880f0ee6 0x2be407081270336 0x32c449283d516b2 0xc6c2f989f10c26)) (q (w 0x26241b842a18d06 0x1ba411a82ef0b6a 0x32c42f982a113aa 0x2042150c68314aa) (w 0x47a175c5fd0ce6 0x19d4407411f952a 0xc9e18d8caf0c4a 0xd045b6836f18c9)))) (q (q (q (w 0xc9c6578671068e 0x15e41e78b59023e 0xa8427a84f9151e 0x13844b88a55090e) (w 0x184c4f88cb10d06 0x241a08fc0ab0be6 0x12a2150c4830612 0x354c4c483fb046a)) (q (w 0x274c37485a305de 0x27c4658868313aa 0x8d627e86310be6 0x214c193ca3d142d) (w 0xc6c6578625101e 0x19c465743cf8d06 0xdbc3048d49079e 0x25c411a8a8f0af2))) (q (q (w 0x47c27e85010542 0x1a0c658861313e2 0x2ae27080ab0be6 0x25b42f4844f12b1) (w 0x47e492820d0a7e 0x13c408f85450759 0x85444c411f89da 0x1f8442783230ad2)) (q (w 0x1894055885710a6 0x264431585e90a5a 0x1ee452a8c230f96 0x2d22150c9711496) (w 0xeec551848f004e 0x1a7a013c5bb0a62 0x2043b98733033e 0xf3e0f389528647)))))) (q (q (q (q (q (w 0x18943c98323109d 0x47c1508027079e 0x25c45258c230f96 0x236c285411f8156) (w 0x27445a3424f849e 0x18cc0e8856d0206 0x1e4c52e86428543 0x107410a824f0542)) (q (w 0x1dcc42987e1109e 0x100420386251092 0x28e4227845d09f6 0x292c08f89d513a6) (w 0x25c461187cb09c2 0xac055836b0156 0x248c16f411f8156 0x13ec22e840906ca))) (q (q (w 0x25c44e9891d049f 0x13f44ea8d690156 0xda46a942a1823e 0x2d842cf83650647) (w 0x39c4c387531442 0x285c55487330dae 0x68c20e8b1f1202 0x1e4c3f0884f0ad2)) (q (w 0x215c424877310a6 0x25c44e98d690c4a 0xa8427e84e10a02 0x2ac1b5811f0156) (w 0xe3430a86568543 0xacc38284fb08ce 0x1f2a1f9c4fd0c62 0xb8627e83f305c2)))) (q (q (q (w 0x1f2c31280191091 0x2e0419b82411082 0x25c01782c30cae 0x24742d186b509f6) (w 0x35a431882e113a6 0xc4a017c4fd13aa 0xce40aa8c7b1242 0xcbc4c941558212)) (q (w 0x22e403b82690652 0x320c2e280e301ca 0x554335898711a6 0x2aa436e86d70dfe) (w 0x285c58f85690f96 0x213c00c81a3083a 0x21243b988530f26 0x209442587b710ae))) (q (q (w 0xbc4b889d30c4a 0x13f405584e11ad2 0xdac150811f0a02 0x195c1a2402f8156) (w 0x2ac01785f313e2 0x2ae2588924805f 0x38e4ea89d31239 0x24a405584fb12e2)) (q (w 0x2baa072c02f08c2 0x25c408fc5b511de 0x39601780e509f2 0x662150c9290155) (w 0x4245a18317044a 0xddc18d83210fc2 0xa6c36e87cb0d3a 0x214c0dd87d50a1a))))) (q (q (q (q (w 0x215c40788490ee6 0xa844ea84d10c4a 0xbc230849309c2 0x30044b8419981ca) (w 0xcb4161c8b9109e 0x22cc20e88cb0ea6 0x203c4248853151e 0x13e4312884d10ae)) (q (w 0xbc072819909ea 0x2124059897081cb 0x144c280822f0c4a 0xb0a059c02f01ca) (w 0xa4c4888853083a 0xcb436e869d06f6 0x212444287530a1a 0x22cc3128857101e))) (q (q (w 0x222405984f9151e 0x11e4289850112da 0x124c27080e50c62 0x13e407140b3805e) (w 0xfbc11b40e595d6 0x212c4e984fb109e 0x1b5c4c385890f6e 0x107428486d5114e)) (q (w 0x214c1b5884909c2 0x215c055897101ca 0x124c0598625109a 0x1a9a059c02f08c2) (w 0x6662868509083a 0x16e43e584530c85 0x1efc488857b0c62 0xa4c27d84050802)))) (q (q (q (w 0xc6c646866b13d6 0x1a744f1831f0fc2 0x1dcc0da850d0dba 0x118442484e10926) (w 0x2cc25d87530966 0x27aa11bc80f005e 0xdc2161c29b0382 0x26244b287e11a2e)) (q (w 0x278c2de831b063e 0x1b7414d869d0f96 0x8dc0cc89eb10a6 0x1dcc0da8493101e) (w 0x189442484bb0ea6 0x274c23084fb07f6 0x2cc25984e112e2 0x5140b24199805e))) (q (q (w 0x19b435f80d30772 0x14ec37786f10d5a 0x159c51086ff04d2 0x323432f895f130e) (w 0xd2c36e86d30dae 0x153420e8a170466 0xe0c1b4836510a6 0x1dcc42781b50332)) (q (w 0x212c3db88490ea6 0x13ec1f78625104a 0x12cc23084e113a6 0x162401780b30976) (w 0xb0c40a414592e2 0x20242de836b0f96 0x47c42d88ef0eae 0x25c40a284f9151e))))))) (q (q (q (q (q (q (w 0x2cc25984bb096e 0x1384017849308c2 0x3c0098746805f 0xbe01780b38012) (w 0x231c3a281b30ec1 0x1084545411f9186 0x6663a48926828b 0x1e7c3ae80e71869)) (q (w 0x16f44a741b38fd6 0xb0e19089da846f 0x292a170c45d09d1 0x260c3d5432989fa) (w 0x1a5c37c837b0fa6 0x200c2b4829b0586 0x9c3ff82150652 0x201c19082370f96))) (q (q (w 0x8de3f784fd0fb2 0xf5457c812716b5 0x8dc2f9861316b2 0x1ff4055892509fa) (w 0x49e017897109ea 0x223c2b489a316ed 0x1cc4038a4b1006 0x308c3e5802f0e52)) (q (w 0x27bc1b48c74846f 0x8dc2f98b6d0d06 0x1f2c01387ff042a 0x25c40938c23079e) (w 0x1ff427e89250156 0x3262013c02f0fb2 0x14343a586dd063e 0x6ec27084930976)))) (q (q (q (w 0x200a093c7f90ed2 0x13840718237864e 0x1fe43b481bb0ffa 0x248c4c84329805e) (w 0x13ec22e840908c2 0x9c4ea89d30652 0x1f643f7832112e2 0x27aa194c02f100e)) (q (w 0x5d41498a950836 0x168c2da89cb1522 0x2a3c27c87ef09c2 0x1be20bac02f0ffa) (w 0x15a414d85cb0586 0x8540ba8803083a 0x1fbc4038c230f96 0x5d60178a550ffe))) (q (q (w 0x1e240d78a4b046d 0x201c3ec87ef0642 0x200c36f87e8865f 0x1f2c24980e51166) (w 0x13841978c2302ea 0x1ff43f788070fb2 0xca452a87ff09f2 0xbc01387f912e2)) (q (w 0x1ca40b4801682eb 0x143c286841f0836 0xa4c1bd869b1046 0x8dc0b4c7f91396) (w 0x5d42808789035e 0x1fbc1908329151e 0x1f644b887fd09c2 0xbc01387f9100e))))) (q (q (q (q (w 0xe1412480b082eb 0xda40e883651722 0x243211bc293111e 0x1c043a5864b19ee) (w 0x8dc37f85cb036a 0x1a1a11bc803083a 0x8dc3c4832990fa 0x854401841d0ad2)) (q (w 0x1f2c200840701c6 0x13841708c2309f6 0x1fe440387f70ffa 0x274c3ff876913aa) (w 0x3941274237805e 0x274c4ea87fd01c6 0xbc013897102ea 0x223431f86e0849f))) (q (q (w 0x1dc03e8d2f01da 0x1a1c55486ff0da6 0x200c20e8569142e 0x1e240a181a3049e) (w 0x1ffc11b86310a02 0x1774270876913a6 0x16243f887f70f52 0x1fe440387d912e2)) (q (w 0x1de0ba802f004e 0x29ac0d684df1201 0x5d41b5807680fb 0x1a6c3248cfe80ef) (w 0xdc41bb827101db 0x1a0c374831b05de 0x27543b481270376 0x1fbc2f987f909c2)))) (q (q (q (w 0x31941778682824f 0x2a3c1b78abd13de 0x1f643fe812709f2 0x49e67c8b6d0be6) (w 0x19b40a580d302c9 0x85c37786f10c6a 0x1c0c2a582690a76 0xd2c64685670dfe)) (q (w 0x197c44680570466 0x1b743698657036a 0x2af4284874b07de 0x1da437484930976) (w 0x1ea43fe84e113aa 0x17cc3f887fb0fee 0x200c20e87ff0a5a 0x49c1b587f90706))) (q (q (w 0x162403b8b6d19f2 0xbc3ec802712e2 0x15e4988c34804f 0x1de21881d30a51) (w 0xc9a069c2a30289 0x15a416141278642 0x1cc34041458d2e 0x59607380568297)) (q (w 0x5d63b081b70e3d 0x35aa10bc2150585 0x6bc3d042378ad2 0xc9402b424f90ca) (w 0x2dbc393405781ce 0x1652134c7870fd6 0x17c427d83fb080a 0xcbe1218886864f)))))) (q (q (q (q (q (w 0x241a19ccc650e6d 0xebc129434588f2 0x260424787d30f56 0x15a43fe811500ee) (w 0xcb43a542539006 0x1a4c3e9837b1306 0x60c3338891130e 0x1e2443e81a10286)) (q (w 0x200c14d856904a6 0x249452a87ff1496 0x1fdc3fe84f10542 0x1f2c3b488070fde) (w 0xbc01389711846 0x38c11b880284a7 0x6ec3ff82e109f6 0x94c3fc89d513a6))) (q (q (w 0x25c42708c230f96 0x1da43f788070ffa 0x15a426040e3805e 0x1d2c36f8803065a) (w 0xa64472849301ca 0x1fe452a80cb0ffe 0x38c27c84f5151e 0x1ff44b8802709c2)) (q (w 0x38e01788070fde 0x169c20a83290f95 0x1e243fe85a30d6a 0x34bc5d942378ed2) (w 0x15a434386d30dfe 0x8dc401841d142e 0x14b43ff89010e52 0xc9c4ea89d30286)))) (q (q (q (w 0x1fdc4b884e10ed2 0x1e240d78631100e 0x38c27e87f90a02 0x1c0a11bc02f0fde) (w 0x167c401841b0ace 0x2a5c52081051162 0x13f43fc80270776 0x17942464105805e)) (q (w 0xcb43a5810914ea 0x39454880970636 0x9c27085a302d2 0x6bc31888070ffa) (w 0x13f43fc85010f12 0xb746a240e5805e 0x152c1088319051e 0x23ec04b886b0a5a))) (q (q (w 0xa6c51087cb0b3e 0x1ca444689870526 0x1f436986d70dfe 0x3944018a170ad2) (w 0x13e454781050ffe 0x1fe43c481af046e 0x38c31884fd0a02 0x1ff43fb88070fde)) (q (w 0x25c4013802f09c2 0x3964498ca481c7 0x2102082c32d0c99 0xacc5958c4b1872) (w 0x84442041698b46 0x172c2a5831b0526 0x200c20e85691172 0x274c29687ff02d2))))) (q (q (q (q (w 0x1b4c4468631064e 0x106c28686d7130e 0x1f2c0aa874b0352 0x1ff41b9880700da) (w 0x13f43fc85010f12 0x1fdc31088010056 0x1384017802701c6 0x2292071c0e306d6)) (q (w 0x45414d878910fa 0x2d643d5880301c2 0x184c18d83410af2 0x17cc15089250d06) (w 0x29220aac7ef0ffa 0x292c40186e90536 0x1fe44ea89d30376 0x17cc270876902aa))) (q (q (w 0x308c3e5802f0fde 0x556071802712e2 0x2af44f78ac91721 0x17cc27c836f151e) (w 0x21ac11a41698ffa 0xad467f88fb1112 0x18c419380e3004e 0x54211ac5a309fa)) (q (w 0x1a1c20a801f18ee 0x354411a87cb10fa 0x1da43fb87fd0b46 0x274c3fc8631064e) (w 0x9c071816909fa 0x7e01785010f12 0x11e44c48a6106e1 0x1ca400f86e915ca)))) (q (q (q (w 0x1e2424a81431202 0x14043fc89d513a6 0x1da40aa863109fa 0x1fdc3f7897102d2) (w 0x9c01784e10ffa 0xe3200fc0e30be6 0xaac23d886b11f6 0x1f2c5c882590c2a)) (q (w 0x101400c836506d2 0x29fc0558abd0ff2 0x1ff400f833b0706 0xbc01380e30be6) (w 0xe4c31585e6803f 0x5d200fc01f072a 0x43c0fa402790f6 0xc4a017c3191762))) (q (q (w 0xe5414040e385de 0x54652186ec821f 0x1e1a0aac4ff0c65 0x27120b4c51f0eb6) (w 0x1620bac3950a7e 0x90c39d4059842a 0x9d430986190bee 0x32c445481470af2)) (q (w 0x7d62fa89f0828f 0xfa11ac3b508ed 0x12f40a3403f8786 0x14fc5ee8175124a) (w 0x43c27684f10d66 0x15e449241478be6 0x51c2598cb10c26 0x1b220a3c5f3021e))))))))) (q (q (q (q (q (q (q (q (w 0x8c118423795fa 0x10a42e780968047 0x96628d861684a7 0xa065d18b270519) (w 0xa660c08a051351 0x25fa150c0710309 0xa8c48542b38422 0x20ec3e542dd80e2)) (q (w 0x2d3a170c293053a 0x1042193c1411a5a 0x138c28743298102 0x25a45c443b9882e) (w 0xc00581188787 0xfce2d78b2c87df 0xbf634e864b05f9 0x5b6292816d0261))) (q (q (w 0x60a202c72111b9 0x105e14d8081132e 0x78e0f18a070a55 0x24fa218c1cd0325) (w 0x24e423944538dea 0x111c407446b8882 0x1b60368810888f 0x21ca243c3330625)) (q (w 0x158c42e449581ce 0x126631883af076a 0x18c42bd8b850bb1 0x5060a0893c8953) (w 0x15cc34a42d585aa 0xe841d384290f0a 0x138e68e8ace8983 0x17e0ab814300bd)))) (q (q (q (w 0x13a62ff82ef0c2d 0x13de13882770161 0x174c2eb82470d5d 0x1c63044f987e6) (w 0x9b463e4509801a 0x146e30b82ef13e2 0x147e1a7834718f9 0x854075823708e5)) (q (w 0x14ee3a48868846f 0x340a2b1c1a71615 0x340a03bc1d300ee 0x16d447145799236) (w 0x25a453d457b905a 0x4c00a440f881e 0xddc40845a7801e 0x141c14c87f68b8b))) (q (q (w 0x17141bb832a8a0f 0x16541fc80968657 0x1de27f80768b8b 0x21022e7c1a711d1) (w 0x2a2a2f2c33f0436 0x79c1c245e98536 0x13b431386b28beb 0x17de29884fd152e)) (q (w 0x161c12b8c290abd 0xaf42fa45ff8c62 0x18260d389f88beb 0x185c2898afb0979) (w 0x1856310882c8c27 0xbdc30cc2e90bd5 0x1d0c07482a08c77 0x66c0f381e50e3a))))) (q (q (q (q (w 0x190e38a86bc8c7f 0x19262b985b70bb1 0x317a32fc46901b9 0x824162466d85de) (w 0x941df42c5840a 0x19ce00b84cc877f 0x8e14680230515 0x1a0a0a2c14506ed)) (q (w 0x13fc00b4675957e 0x249426289828cf3 0x15c45e444bf897e 0xefa262c92509da) (w 0x192414785610796 0xefe2dc8573043e 0xf2e4f888890951 0x2fda254cd0b0a1d))) (q (q (w 0x1586345866915c6 0x103a2b8c377101d 0x269c3f3440f80e2 0x127428846498fda) (w 0xa444d982308d03 0xe5c2228a9e8d0f 0x257c49c80b708e2 0x144436986250c46)) (q (w 0x14c41764397876a 0x111644a837885db 0x1fba238c8bd101d 0x1da2311c8070642) (w 0x15c2345c7730c4a 0x55c401457188e2 0x2014408469590a6 0x80c2d788448d3f)))) (q (q (q (w 0x1ab610a8ca08d4f 0x1a236ac2af1391 0x1b5e05780b1008e 0x265436ec35d1259) (w 0x1f9218fc0e7063e 0x279c21b46e18536 0x33fc12386ce886f 0x1bc620d8bbe8ddf)) (q (w 0x193a379c1c913c1 0x265c598464f8536 0x168625085a08deb 0x214a37fc5691515) (w 0xf6c4df47039702 0x4ca382c12f0266 0x30fa050c1350142 0x3940c14715809e))) (q (q (w 0x1c862b482ca81cb 0x8540408c811a65 0x123c58480168e6f 0x159c2b487028eaf) (w 0x1d6e44489108e07 0x46216ec1ab05b9 0x8d208cc4b31986 0x19844d242358d8e)) (q (w 0x1e540d3869e8967 0x203234fc6710eaa 0x185a223c81d088e 0x2dec43041198232) (w 0x17402046179a7a 0x238c131405d8006 0xcdc60f828b1082 0x1e1631882ab0436)))))) (q (q (q (q (q (w 0x18c45cb837d08c9 0xd943c28d690f73 0x21023dfc36906d6 0x86c19b8559021e) (w 0x18a41b287b90556 0x15663df854306d2 0x121a3dcc5ab12e1 0x3a40c2448785b6)) (q (w 0x1f4e45c874a8f7f 0x180419d8b5708c9 0x8ec1978c208fcb 0x156432c87ca8fd3) (w 0x196621084108ab3 0x12743f6c0eb08e9 0x1e245eb8d2a9003 0x1bc3df48058e52))) (q (q (w 0x1d8438e87430ee2 0x1c76447880480df 0x6145eb855300dd 0xefe15783be80df) (w 0x250a17fc2ff11b9 0x1f2a3a1c3b500e2 0x150c1374761844a 0x1b24335818684df)) (q (w 0x1e2c0cf872a8f7f 0x10fa402c0270ed6 0x16ec5d6443f8b72 0x20b600f8c569013) (w 0x1bca187c19d061d 0x14fc5cc46f389fe 0x1c261d487089077 0x1723adcc490eb5)))) (q (q (q (w 0x80c3c2405d8406 0x216e39789c08f0b 0x15b2434c0051399 0xe8448e456d8c62) (w 0xa062dc828090e7 0x1302271c20709c5 0x83c28444c18752 0x142627e8c32841f)) (q (w 0xc9a262c5b70989 0x13f430543278342 0x33607480cc8b6f 0x10da129c5cd04a5) (w 0x6bc32744378746 0x182e00f8ab48b9b 0x1c22327c6010195 0xea44394709873a))) (q (q (w 0x217e2da885e8753 0x130228dccb10a35 0xcd456344c1873a 0x3360ce80cc866b) (w 0x1a21bc3a7086d 0x11ca1a1c3490686 0x15a431b44739502 0x133e1d084ce90e7)) (q (w 0x1e1a1e1c3c30309 0x15a4455487b935a 0x222e2ac802a910b 0x225644581d517ed) (w 0x13f40ef863f0ee1 0x213c07487428c7f 0x1d0e41b87530e66 0x18fe0cd8b310c7d))))) (q (q (q (q (w 0x1ac04085550f95 0xd9437783228aab 0x210c2d18a4b0a3a 0x7c3174323907a) (w 0x15162a2854310da 0xc4c18880e10565 0xcc419b86ae8567 0x196c1b284f88663)) (q (w 0x13e62c486311106 0x26bc54c87671aa5 0xcc417085c90b3e 0x118c1f088791312) (w 0x245c27c84210886 0x50c5988667130e 0x1e0c3a08857108e 0x79c0ef819b106a))) (q (q (w 0x147427e8631112a 0xac44585171266 0x142c312871c85c3 0x199c529867d0422) (w 0x316c03788310bc2 0xdfc23287850f96 0x7940cd862f06d2 0x22540f381df03aa)) (q (w 0x145c49984fd0c62 0x1be2e1802b1116 0x214433b84630fe9 0x245c27e81e70c4a) (w 0x2254015863f0cce 0x2d8c18b43319116 0xcc4111809b0a62 0x13f4318873b066e)))) (q (q (q (w 0xac44585171266 0xcc6391806f0b56 0x1d0c1f3822311f9 0x287421087230882) (w 0x1d4c399854d0942 0x16ac1988827106e 0x7540f2819b00de 0xac27e889503ce)) (q (w 0x1be1b282e11116 0x1dfc42180cd1101 0x33fa066c8530eba 0x77c0f280cd0702) (w 0xac28e84fd112a 0x33603782e11116 0x33fc37782b90e75 0xf9c4ff88b08573))) (q (q (w 0x110445383af10ea 0x2874332896f129a 0x1cf431f84a101d2 0x66c4298d6f0eba) (w 0x77e0f381df03ca 0xc8c0ef83650571 0x2254170806f019a 0x145c499851d09fa)) (q (w 0x275c4b8802b1116 0x1be44581e7112a 0xd940c480711739 0x13fc5b987cb182a) (w 0x26c4037888b0056 0x18c40358b730f96 0x336445802b09fe 0x77e5cb8c4512e1))))))) (q (q (q (q (q (q (w 0x1ac15889b1139e 0x33412a802b0c62 0x2045fb40cd80de 0xac27f80cd0f96) (w 0x9e450840cd9116 0xd9444b42e184ee 0x1bc1b484e50647 0xcde31883f48663)) (q (w 0x1bc12a83690e75 0x95644584fd1076 0x9444c38b350b31 0x110c0b3866707c2) (w 0x59e14e84210306 0x25021bfcb1f12ed 0x3340cf837f02ce 0x1a2c31889710662))) (q (q (w 0x214444584ff17ee 0x3341b28254819b 0x305445040cd8e46 0xd9403780cd0f96) (w 0xda441d873a84ab 0x1f2c60a825506ca 0x222c27e806f019a 0x1fa2015c02b06d6)) (q (w 0x1be102802b0676 0xcec2bb8c8d0b35 0x1f9401540cd8056 0x1be066806e84ab) (w 0xcc61c2836504aa 0x17021fac36904a9 0x18cc38482630512 0x96461d8003189a)))) (q (q (q (w 0x3142f9810f0232 0x2d5c60383171842 0x3340ea833b0c02 0xac1b4836504aa) (w 0xac19d83308233 0xe3423d831684b3 0x954066861b0436 0xac19d83691846)) (q (w 0x296c00f8d4284c7 0x18cc2e0847b0b1e 0xcec18b8c210be6 0x1a0c09480cd0056) (w 0xcec18b8c2104aa 0x4a6015836904b2 0xe1408c89650e45 0xfd208cc02b0676))) (q (q (w 0x464015806f066a 0xda4066825480df 0x218a037c06f06ca 0x1f2c094801912ca) (w 0x954066806f0ab2 0xac19d836506d2 0x1bc1b2855904c6 0xed43228b748033)) (q (w 0xac1c1801880df 0x2f7400f86b28033 0x296c08788d70eb6 0x8244d585f30d06) (w 0x9e469c82710406 0x296c087875a8057 0x242066c5f30d06 0x16e4066411997fe))))) (q (q (q (q (w 0x33613882790056 0x33429a845f191e 0x34e413682790056 0xe7c1d18a708057) (w 0x1041b781ea819b 0x82c10180cd0872 0x183c67e83a70746 0x30fc00187150baa)) (q (w 0x9dc2da859919fa 0x9c400c802b0682 0x1d62066c26d04f2 0x4a61da885d0d02) (w 0x4a441c84a90ee1 0x1a6c4af8823081a 0x127450d41298d26 0x20443a68bab101a))) (q (q (w 0x66c0e3812906ee 0xc028804111e2 0xe8c00c8c3f0872 0x1c5420a83e1074e) (w 0x33418d82770406 0x16d42cc827119fa 0xac1a0826d04f2 0x16d406681551a72)) (q (w 0x10636f87f88057 0x14648a81230ea9 0x1bf2066c50117ed 0x2e1c19b412385d2) (w 0x174a0aac5310253 0x16942e285d709a6 0x9424641eb87fa 0x1d4c07387e084ab)))) (q (q (q (w 0x1d2c196880684b3 0xeec39f848c84c7 0x18c42d983ad0bc6 0xd8213bc541003e) (w 0x243c4b881550b56 0x12042ae85650482 0xa262a086310bda 0x25c412e85ab12b9)) (q (w 0xe4c1158307024a 0x15942a082230dfa 0xa24240844f05be 0xe3c13b41258c62) (w 0x16c42d58587061a 0x80c2a086310b5e 0x9b44ae8970860f 0x1592183c5f3060e))) (q (q (w 0x2d41118317090a 0x17c431883070dfa 0x4942f382890a82 0x200c20d8b7c8447) (w 0x1a841928856860f 0xc36469862511da 0x66c18683070ff1 0xffc03580910162)) (q (w 0x171454c8c2907c2 0x15cc126824718b6 0x4d44b888fd17ee 0x208416786fd049a) (w 0x25c2183c55f0be6 0xc1c101858703d6 0x208455183ad0be6 0x1bf41b48352860f)))))) (q (q (q (q (q (w 0x159423e83070496 0x13f428086310abe 0x2c00285410be2 0x88c59f80c5017e) (w 0x4942f385f30512 0x2d44908ba4860f 0xfcc08c89b0816b 0x4fa08cc6fd045a)) (q (w 0xeb42d681190ae6 0xbb44b841199456 0x4fe101821f04c2 0x1d241bb88931905) (w 0x2fcc6ac86910142 0x26c4117806b0122 0x231423e80b506d2 0x2e1c13b83a106de))) (q (q (w 0x46409f86fd045a 0x13f431885f3060e 0x20842f385410be2 0x2fc00580050a02) (w 0x4941118b3f018a 0x96c01140b58512 0x49631883370233 0x4fe6b6870d01b9)) (q (w 0x60a111c41d1281 0x242116cc83130a 0x31ea130c0050016 0x9de27e80170212) (w 0x1bf2144c4790789 0xc1e4ad8a5b04f2 0x252a186c48310fd 0xcc643088651136)))) (q (q (q (w 0x19ba127c24f103d 0xf1c41988570772 0x1e8219ac5390c0a 0x188c3ec433b90f6) (w 0x1ccc58f840e871f 0x16541f086250f26 0x2d840cd8d3d0c52 0x5c5c38337027a)) (q (w 0x2f1450f439f8c62 0x88c58f862504b2 0xe7c111c915019a 0x140427e897104fe) (w 0x106c0f08132873f 0x68c53387290926 0x1da42b4841d00fa 0x1fdc3ff88031796))) (q (q (w 0x17c409f839f0f12 0x2d413f85ef061a 0xe7c403850109fa 0x2c14387413f86d6) (w 0x2f2c3b486530346 0x7863c487f71006 0x4a600b83490251 0x13f4280822303c1)) (q (w 0xc6c094836b03c3 0x25c413f85ef027e 0x10ca094c4fd016a 0x1c4434e813f86ee) (w 0xc3663488568447 0x213a1cfc6770c4a 0xe7c329430d861a 0x23b21cfc9410446))))) (q (q (q (q (w 0xe3c0bc84330642 0xc5413f85ef073e 0x1d8c05a85010252 0x7ac42f412989fa) (w 0x214c5e2863883d7 0x15a4111860c873f 0x200c3f782630836 0x88e00c839f0c4a)) (q (w 0x19da1cfc32d1171 0x643b186710446 0xee63d88d1a8447 0xcdc13b822302c5) (w 0x7ac04b859f0b56 0x88e28084fd0c62 0x13442f182550e25 0x7f413b8bb1022e))) (q (q (w 0xd8413683eb066e 0xff42d4862f0b2a 0x1cb411183a1073a 0x17c400f84fd0252) (w 0x15144b881eb016a 0xc1a05ac6310bba 0x2d452c8b6d0512 0x2d62ee8545003e)) (q (w 0x207c3a68cef1035 0x2f1a094c811102e 0x14c40924223864a 0x140402880cc824b) (w 0xda4632425589fa 0x9e452d4289816a 0x25c41388124860f 0x2d463284fd002e)))) (q (q (q (w 0x17bc35381e0824b 0xdbc2d5862f04e2 0x7c1838631071a 0xd86298897083c3) (w 0x3194183853b03c2 0x7c1448125016a 0x2912092c4fd0ec6 0x9c44b8853111f6)) (q (w 0x1784189886b0f72 0x7c18389c7176e 0x4b409584f683c3 0x1c540f98091019e) (w 0xc6413889b111f6 0x177c0ae83131762 0x26241b785ab0bc2 0x4241b0838d176e))) (q (q (w 0xa2409281e1002e 0x13f4280863118ca 0x42605a8395003e 0x21ac18c88ff0515) (w 0xe54318821b1a8e 0x49608482ad016a 0x4ae15686311635 0x1342096c9b90781)) (q (w 0xd54096848d1342 0xc54504412d89fa 0x2fdc20584150ec6 0x124c459813b02de) (w 0x75c06a89bd019e 0x13f4280812d006e 0xab4147806b0256 0x3374469412d8c62)))))))) (q (q (q (q (q (q (w 0x61444888ed0866 0x38407e869f17ee 0xdc42f085f9025a 0x164c0358a5b0c5e) (w 0x18c4145828f0b22 0x80c29f801f09fa 0x113c09285310a02 0x2d41ca812b03fa)) (q (w 0x4b608482ad0186 0x234c18f88b9100d 0x1a7c3b1853b1282 0x4ee33b843311da) (w 0x4ea0b7c0fd0ed9 0x4ee3b18941083a 0x2fdc09d816f06e1 0x7f4280820309fa))) (q (q (w 0x8fc10883950256 0x90411e8c8d1702 0x49405a8531025a 0x49608482ad0186) (w 0x33f42ec85910501 0x12b40fa412d8c62 0xcec37f87a08277 0x27bc51f416f8f16)) (q (w 0x4ee2f98a5b0276 0x25ac3cf82a302de 0x1e543c5879b0e3e 0x42429f8395003e) (w 0x140447580b50a62 0x7c09d41d789fa 0x42405a853f072a 0x357c10881448277)))) (q (q (q (w 0xa2c39387410e72 0x51638b82930546 0x1cf403886cd00f9 0x5160a2886110a6) (w 0x17c03883f700f9 0x514408880f0e56 0x14c4317859f0b22 0x1cf46af888480bf)) (q (w 0x29ea03ec7410e72 0xcd20a2c30d09b2 0x11640a2853b023a 0xcc42e585110a1e) (w 0x224445389871046 0x1a4c34b86990d36 0x1f44a082a306f2 0x4ec02f85ef0866))) (q (q (w 0x14c400f863108de 0x13f428088eb016a 0xa5a02fc12503ae 0x31dc2f28311048e) (w 0x1f610d8203072a 0x213c3a9839f10ad 0x2d42988625023b 0x27cc27e850111d6)) (q (w 0x200a0a2c4fd0c2e 0x201c13187ff0fa6 0x1d8c03e8433028a 0x42430b805f04ee) (w 0x49447580b50a62 0x346202fc4fd0a02 0x86c2ad88410b22 0x51615783950c62))))) (q (q (q (q (w 0x12342498a6702c5 0x7c37d88d90bde 0x1d8c27e850111d6 0x17545f480250ace) (w 0xa3c2c885930122 0x14043188ba3183e 0x9045c041d789fa 0x42402f82af03ae)) (q (w 0x4ec20a8125016a 0x17c1578145025a 0x17e05a85310212 0x1f8c3aa8b7902c9) (w 0x1d0410b8738824b 0xddc6ad86970e4e 0x8540738684828b 0x1f6c40b874d103e))) (q (q (w 0x1e2a0b2c53b028a 0xb941288165028a 0x1bba0a2c53b0d3e 0x17bc2fc814517fe) (w 0x7c5c085670df6 0x14c4084853f072a 0x1f2c27e8017016a 0x1bea0a2c50100be)) (q (w 0x92c18881658bc2 0x2d400f8b810482 0x19420a2c1450212 0x596121853102ca) (w 0x326c3ef8b0d1175 0x1d320ebc199114a 0x4940eb87db092a 0x6620ebc53b0d3e)))) (q (q (q (w 0x1e1c3c5879b042a 0x59437d85ef03ae 0x51414982c116e6 0x2d42988109003e) (w 0x17c3e584fd002e 0x174a0a2c13b0a02 0x59631885d7048e 0x4240a284150ddd)) (q (w 0x1e7c14d816e828b 0x5be3ca879b12d6 0x4746b984d9082d 0x19340d94199883a) (w 0x4a40b781250332 0x2d4298813b0a76 0x17c00b869f0f96 0x4960a2850109fa))) (q (q (w 0x18bc131859f0771 0x66418d82b30bc2 0x250414d841d023a 0x140434f801f0102) (w 0x14c43b184fd00da 0x4940a28017016a 0x4ec02f87cb09fa 0x1d141cf87a0823b)) (q (w 0x1e543cd896b0f3e 0x2d4298813b023a 0x1b40a280170d3e 0x17c3e584fd024a) (w 0x2b7a02fc9710a02 0xdac2fc824b17fe 0x140437786fb1702 0x14fc1ca801f09fa)))))) (q (q (q (q (w 0x17c08482bf016a 0x1444432406d92e2 0x224445386d30c0e 0x124c5fb822d0cca) (w 0x2440358025091a 0x177c2b38c291956 0x2e0417288fb0bde 0xe0c00f85a30df6)) (q (w 0x2d8416c8631072a 0x4b420a850112f6 0x14c400c84fd002e 0xafc03680b512e2) (w 0x3332012c05f0212 0x80c318838d0a66 0x153c451822c80db 0x2fdc428867700e2))) (q (q (w 0xeb41d789b90422 0x177c2fc88b3091a 0x32ac033862f0816 0x7c12f85910b26) (w 0x80c29f852d072a 0x2d841e4897b05b2 0x1b429880250a02 0x13f400b82ab0692)) (q (w 0x19e02f80b50212 0x17ac1ef84830799 0x18a41d680dd1166 0xb7c47d84090b52) (w 0x8fc10e82610122 0x19c145828d0482 0xaac4bd83c900da 0x18c400b8b610692)))) (w 0x14fc1ca84fd0a02 0x17c00c8109016a 0x67804a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,123160269013145),(12,1581239),(13,132506923327662),(15,16309264599),(17,71939572589096243238879400),(18,1094507215569215668),(19,711654512695713825),(21,9187564045424464945325),(23,532372856547274895651708911754),(26,65289410570967669760229511),(29,7822338328240803946633),(31,38552277366826182375792424590647623814),(32,1008911879848280097),(40,8264852999535111446559),(41,8966180598543021383854),(42,386577386038278509654456906192164514570246),(43,36572035396880715940618265),(44,31131869222130632009891854),(45,74962256289212361784475745),(46,53199119357152700186869899),(47,1094497319427506356),(50,8781704118167319969958),(51,1094497319427408025),(55,3837386685927330725902),(59,8412728726287990120593),(62,75264598411070212209500329),(74,95668115996815),(75,1071986469458690252),(77,601709892007997355495731306630),(78,29319808829440772280672285),(80,65288783350142316842197135),(81,1116976276981882939),(83,34155991790799201516257294),(85,8412728729038313152706),(86,1116971880478531599),(89,195),(90,1094498969232007348),(91,68623707732133950399835851584589807650),(93,534854176828936409132123234440),(97,1058442681200550027),(100,133605830647955),(101,9150621010532305518689),(102,14967037982),(104,963870381855465495),(105,4169432570757491458065),(113,100617462104214),(114,34154552692529633180205070),(118,97025189413160195239673888),(123,12885778496),(127,999886538719502471),(130,1292599617871151129),(132,1094497319427408040),(135,16376553667),(140,589330491578065396123341004968),(143,864778000343957537),(144,1117015867252219962),(145,125356339462312),(147,36574175444402936645869600),(149,1004398935513636999),(157,9187573052624391037108),(158,869290946692645017),(159,175934745804832),(160,215419400557778545337688121373),(163,1121529914053107933),(164,702645114417717281),(165,34155991687194967395319825),(166,711654509138894875),(168,1616822506151526422),(170,73450914551757487402770600),(174,10604478619),(175,3383607),(177,2031736),(178,1085497267535347881),(179,4827795351641450231817083528814606),(180,963870386419859479),(181,1589827299216908370),(182,4564091871487704361947860422541448),(186,1085492319867273425),(188,16643981371),(191,1008923972396064826),(196,810742502202146832),(197,11275575354),(199,716158662683549838),(202,8191142586633432547473),(239,8781460923787441963176),(241,564568668108990981562980049041),(245,8892402629447236993204),(247,12987016787981636984849),(251,873796743799586950),(252,124804368777350),(253,106113275150474),(254,873791246241448070),(255,4929100957977402469016370397888576),(256,873797843311214726),(263,71939498793112199188775054),(265,11437526317883373985814),(267,1042418959786412277015595376687),(268,194621209395299),(272,100616656593031),(273,36574175471427282517827601),(278,1288115257482665998),(279,1008911880251736097),(280,1035927981128999046),(282,1932100870829916182),(283,255042247670922653255986438169),(284,130855441146029),(295,9150593972440189042721),(297,8892389117548709028049),(298,1004420924873834529),(299,8523413698179507732623),(300,819738701105192983),(304,86871284777103),(305,1116976274834145337),(307,810742502202245148),(308,594266230811594681704119533594),(309,1026919682966642856),(311,130304208887976),(318,5030631860934739919242770175426704),(319,1099011914909270196),(330,8412719699296049758367),(332,10552240221733660123158),(335,864776896872398881),(336,1288047087694561297),(347,34155991763778151293124625),(348,601711705544323248028984549556),(353,1042418959786412277015595376678),(354,1080969475833340078),(355,1040432681274704047),(356,1080969475564880016),(357,31435871654542306642878486),(360,226503757856816),(362,284752505349182113926925770781),(363,2312442300355490579888528234397714),(364,1008893188419747873),(366,508942494101323793),(367,100067639189650),(368,72845455270044723861192849),(373,1008911879848984609),(374,8966176092743833829514),(382,1072111387911702669827462397966),(383,279794095989347741577211330592),(384,4949509608749678336012163389587478),(387,136905506914477),(388,12416606359),(391,10551929455767118389273),(394,105563720261665),(398,8560262142083443261511),(401,12953419944),(403,19647221500728248306376718),(404,1504246260704862239),(405,96722330575292252459302944),(407,9187573055373639557289),(411,1058468520059568296),(412,9187573048773214306472),(417,8412584594056007590023),(418,9187573046026918617266),(427,175933739245600),(428,614076899472173896322188918918),(432,16309346531),(447,85763987578907),(449,16712081601),(451,864776900026572833),(452,711654513233231905),(453,188030850195478),(454,15705358563),(455,1116998272918437945),(459,155185875094005305429377068496044394020887),(460,55617266144289887205113992),(461,34155991687204313848086545),(463,299615645461932312132623532057),(468,9150670557278187004109),(469,15704719384),(472,255045269985395128635257913391),(479,8892371099301103132841),(481,34155733405747540530479118),(485,616567892931473456132844437673),(487,8302034751047320739985),(488,8781713157805590683851),(497,164713781428663573040849659881202540625954),(498,10551947454772330766350),(499,1099011915513651410),(500,12175328519691929477130),(502,13691871370),(503,963857191877664907),(505,132507124760749),(513,435806883542358030672054009992),(514,34155733468816078933450784),(524,1616854395612930118),(529,8191178614880561479833),(530,5030634340744122614713039218868418),(534,132506923581614),(536,8191223650876633850006),(537,1572928),(539,8855437073259412725917),(542,1013431425616298014),(543,1085468127255666827),(546,2398292919958622126102),(547,103372086765058349140017174),(548,2951794321361710825489),(549,8855148809893817745441),(552,117661972979858),(553,8486326530506415587471),(554,14832722058),(561,12322934004626560786446),(563,133605831188693),(565,1860102650487037974),(568,864778000343449633),(569,26599578134321574636158998),(575,1008893188151312417),(579,1094475326912929942),(580,67103352950441143818174599),(588,70125962683387496823971911),(597,8412728726839155589314),(601,91282754682837882812882986),(606,9187505493132019597506),(607,8412728729586524954769),(608,9150670557277851328681),(610,72846304054487886520139952),(613,9150670557277784318166),(615,9150562459341049929880),(619,702614872076328991),(625,72846451614922529348010153),(627,8486367051903113371681),(628,16711876789),(629,79170877382671),(631,68917073752772812697968785),(633,8412728729037172129949),(635,936843840987472008),(643,1288115257482666006),(644,68917073721255315042222240),(653,136905573990571),(655,9187505471138766872729),(656,15772401710),(657,911191879182738430190909456473),(663,1013397337668722827),(665,70730536080009972552138919),(667,711649014735487006),(669,1116998272919207993),(670,15704653840),(678,98967590600794),(680,963853889651286074),(681,10551803340134145040398),(682,8781708621766811967503),(683,13208337187767973240879),(688,11474586430420912701454),(689,10551929459066727030809),(693,11437373169657520209951),(694,8818264330595189571730),(695,8191178615430451437703),(696,11806780985174456483896),(700,72846193360510995777732768),(701,132506990436458),(702,7932924198398517723281),(703,616567590146598210915469172888),(704,1117024664621465768),(705,1080992019110232232),(706,1117020816129196200),(707,74962256325246109491724454),(709,10469466140),(710,15704965174),(720,299615645461887267888804659225),(723,107212048482320),(731,68917073721255861844885649),(738,1071986469458690257),(739,1445717610041507888),(742,4169401060404110942239),(743,292764214429433881),(756,34155991687204313848209440),(762,1013416031379857553),(763,73450914551758589800456386),(766,1008889889078911009),(767,614090803558139192279955792038),(769,1020120928945452853645913292880),(772,10551929459065653248025),(773,330793012924531392673631674453935149752465),(777,616567892710112528347975663800),(778,15705071707),(779,131956428898385),(780,134156727763125),(794,14351864145614343323654),(795,4464580488031405129753),(797,16309174453),(798,14315123807345938333762),(800,15089733908562725388294),(801,184172560121888),(803,1950094375933706257),(804,931005871429744064899861381174),(805,3547439),(807,8486502173637977514081),(810,3481873),(811,15235293352),(812,1504264402646474766),(814,3416349),(815,995394484165582994),(816,1080969473349263407),(820,3514655),(821,3547423),(822,16712007861),(825,67708074123674889355853998),(826,75264598415563367214678169),(827,1884262),(828,122607224742041),(830,3481903),(831,711652309847171095),(833,136905506881720),(835,71939572589095693147291782),(837,1277980),(838,3547447),(839,58034896418080613427060769),(840,1916986),(842,131948911779867),(846,3547457),(847,1008911880251703329),(849,14647165200672710262850),(850,819754099772031030),(851,9150670558927454077101),(852,534854176644378894203255701640),(853,1585388578895831128),(854,93695551441256902805544991),(857,1099011914909532372),(858,614091105974102072920221810888),(860,16644915320),(861,3514703),(863,100957481266341228285886534),(864,126449676247098),(865,3449175),(867,3514711),(869,1071985917487882413),(871,132506923630800),(872,13577348635934461534225),(874,1085494515534741673),(875,515044718053547161499015979144),(876,1090003616747094217),(877,4464580488581832179744),(878,19647221536770239666282518),(880,4169256927072885145631),(882,1013424278857834649),(883,2941263),(884,9187577558973267247304),(887,132506923434153),(888,106394622395757199589064736),(889,1013430875927601309),(890,27505460689152772346716174),(893,134156593750236),(897,8670762414705407221850),(898,4624936620792319960538468557439124),(901,3449191),(908,133606502310101),(912,299615645461810701747874029590),(913,242),(914,864786795631353905),(919,132507124932816),(920,8191142586083274047633),(923,31133455808758555693408287),(925,8966144558197707735208),(931,9799024774),(936,123155772055610),(939,7969961822625740300438),(941,8892402621749917139120),(944,100616522227758),(945,1835104),(946,2730433392477196206094),(955,31435871654537908059422734),(958,15705358438),(960,999886538987937931),(966,16309305525),(971,67405547493827958780666004),(974,1974494),(977,1008905284121591904),(979,869291496448450713),(981,702645109116059681),(983,864771402066083904),(985,8191322730618527293575),(986,8966176093294126874824),(990,1008886590141939808),(991,1544751716363321358),(992,886438821569410275905742102615),(993,1013431975707648145),(995,918831641232777354),(997,1425454),(999,869291496448516256),(1002,3579082729848245190685),(1003,8302034753247350349977),(1006,8781713157805590683853),(1014,12617969311017995788313),(1024,12618009843414642122777),(1026,864778000343892001),(1028,1094503917638443174),(1033,31133086873872682381991961),(1040,16309051574),(1041,3514721),(1044,716158662817660986),(1045,4888650045273050160963861810184224),(1046,134156727894237),(1053,16309330134),(1055,534854175943384603354314457224),(1058,74962293218737005958398120),(1064,1179664),(1069,74962293218737005958660296),(1071,132506923581644),(1075,133052987965608),(1076,69521425806464304645660819),(1080,8781690634858845749382),(1081,36574175471421784959795225),(1083,999917878961627271),(1086,86865311293455),(1091,9187573055373639614641),(1092,1026942225639678146),(1094,3383655),(1095,1080943079298834479),(1096,3383583),(1099,12081004712),(1100,1364647868610920486),(1101,9150621011627119288416),(1102,702645110793838625),(1103,8781704117616959930506),(1107,3449209),(1109,4464634540573453647904),(1110,299616552525258935523852427281),(1111,1008859099196284955),(1113,8412692696941886718105),(1114,3383599),(1115,31133049948863736691679246),(1119,1040432130579177622),(1120,2892063),(1124,3088743),(1126,1914087023150120998),(1127,878307482668359705),(1128,3023183),(1129,1245208),(1130,11142297321521979711530),(1131,15839469781),(1134,11806425149669892284448),(1135,34155733468821026131673119),(1136,1292558934397468686),(1137,130857723322563),(1139,107),(1141,1008911880251637793),(1142,1490998),(1145,11437526296992653131814),(1147,34155733468806181718056982),(1148,126457864577158),(1149,1062978716488294539),(1153,500915750973232424705161973518060919259202),(1154,968361891486441614),(1155,136905506832562),(1156,1085498367852429514),(1159,1026919682631073959),(1161,7158160953350030549130),(1162,711654513232846881),(1163,3481935),(1167,3449143),(1170,1026944424931295426),(1173,1080990361923018823),(1175,1292563332980850710),(1177,1876188),(1178,10588976081698453446681),(1179,26599578080260235488083990),(1180,3383639),(1181,3088727),(1184,1966192),(1186,1040432131183337622),(1187,9150593984536427307062),(1188,29319845718421472788291606),(1191,15973753047),(1194,1121515067424448672),(1195,116560246309013),(1198,1094504467595583658),(1199,3383631),(1200,71939794188730201588203658),(1201,1094503917571162290),(1203,136905507012824),(1208,234),(1209,131947905630289),(1210,1044962120432017583),(1212,1040432130981970062),(1214,13208413754460270542886),(1219,3481969),(1220,130857655943341),(1222,1035927975893524519),(1223,65289669010057027776749704),(1224,12215279762),(1228,1035937327380496551),(1229,1116998270905163831),(1230,13872496542762075086873),(1231,13208332681418425950255),(1239,15839494325),(1241,1071952929991499918),(1242,1612416766616289350),(1243,1013416029702013078),(1249,105565197312156),(1250,8892357587952331268290),(1253,132506923376816),(1255,106115020226720),(1258,123160135016604),(1259,9663930383),(1269,3579082729848245190688),(1272,136905573990569),(1274,26599578134303431016529945),(1277,8302034753246612430993),(1280,1974509),(1281,29319698144468883111936022),(1283,8412728726838417309849),(1284,29319698112917294823981070),(1291,1585329197751697440),(1293,3579064711052293357600),(1295,29319698112917294823981078),(1297,26599578080272879938953242),(1303,55616491349509745386070151),(1306,130307900334302),(1309,238048629948448),(1314,8486331036855090659496),(1315,1540287703315832914),(1317,16175161566),(1318,13208413754460270772294),(1322,15772475614),(1325,136905507045596),(1329,5030592245946530158944270576828599),(1330,999917324843294791),(1331,36574286156395326617550880),(1333,436899746356125713),(1335,106397794988027802357596174),(1337,12322934004627232448586),(1339,999887088878010507),(1340,1076448282543308939),(1341,1288047087694594065),(1346,10551929440373620023313),(1350,1612345848116297815),(1351,1026942224498704541),(1357,133605830860978),(1362,133605495554226),(1363,8892389111500656754889),(1365,132506923507913),(1367,596756016009306079611418329248),(1368,1540287703315832854),(1369,8892389113150393884832),(1374,9187505488733838868674),(1375,9187505488733100589209),(1376,1121502421899804825),(1383,72846451646456524242059458),(1386,1121528264047395029),(1394,1026942225639629000),(1398,12987052816778589241376),(1404,75264044999740253590274208),(1407,34155991763778153507848224),(1408,8191178615430451503246),(1409,4169450602748791087136),(1417,544988887400325145),(1423,85765866643483),(1425,36573843430029008950460454),(1426,36574175471422335722389542),(1429,1117025214175502509),(1431,869296444452053046),(1432,10551947455322220896270),(1435,4827785482278861670450123736801302),(1439,1094498968359321746),(1441,1040432681274695830),(1442,71938244391981243870298246),(1448,8191322730618527391891),(1455,1071983720074961031),(1456,106114214731921),(1461,716156463526002778),(1462,136905506963638),(1464,47757883046016325444173850),(1465,86871082655759),(1466,1504258906229702670),(1467,1657386792259026961),(1468,8486511180284925698087),(1472,132506923630768),(1475,129207784300717),(1477,34155991790804699544371238),(1478,864777994169081871),(1480,98967590600762),(1481,8191142586633432514695),(1482,8191142586633432539271),(1485,1035914781552861214),(1486,810742502202261534),(1487,864790096045736000),(1488,7084337941660231131200),(1491,72846562340433964538658987),(1492,8966189605742276296870),(1493,1035945574924869696),(1495,1071958427885191337),(1498,121510397894802),(1499,16376365229),(1503,1585329197751664672),(1504,132503567720617),(1506,1116976276981891161),(1510,15704752156),(1512,73450730043779953600913542),(1515,963857191876902935),(1518,16175194339),(1519,55617118610871343442477204),(1520,1121502421899878560),(1521,8781690634856295686279),(1522,8412728724089973784721),(1523,1071953480082710663),(1526,111225640025577860217970735),(1528,132506923532469),(1529,15704768542),(1531,1294366),(1532,74962293209714411527602344),(1533,596756016009306079611686912194),(1535,8892357580805304238225),(1537,71939609680746622150295702),(1538,1094503917570941109),(1540,1116976276444995642),(1541,9150548930945954291766),(1543,1117015867252736089),(1548,36573843430029010091311142),(1550,131955691233424),(1551,1071953480082833547),(1553,15772401839),(1554,9150449805020680085568),(1556,1071984816164249742),(1558,15503966383),(1559,1080963972637270070),(1560,1288055334031802390),(1574,101167351849095),(1575,8191178615430451536019),(1576,8191142586633432572043),(1577,1094475325906346131),(1580,8191178615430451511449),(1581,8781713157805590298796),(1582,58639691477383589835980938),(1586,124806650757288),(1588,13872496542763753201720),(1589,136904030462136),(1591,1040432681274720431),(1593,1013416030842986649),(1595,1121521114201645228),(1597,824254950418882710),(1598,1026919682631098536),(1606,136905507012792),(1610,1089970077414260850),(1614,34155733486820580227538966),(1615,12322888959833321889823),(1616,11437373169657520111647),(1618,1441214007527989280),(1620,11437247068317056942099),(1622,1771099121151472033814),(1623,15033172027),(1628,614090803816416128956676489358),(1635,1657386792259166225),(1636,1094498968627724434),(1637,16175055023),(1639,1121529912375124149),(1641,1753174),(1642,1013430876397371481),(1651,132506923532405),(1653,105565197263004),(1655,36574175471427282584993817),(1660,1121529913650503862),(1666,1121530462734917785),(1667,73451025250240728497700998),(1668,105564660375708),(1670,194076217974816),(1672,1585388572453380128),(1680,1441218405574565920),(1684,14206428078128464511811598),(1688,12987052816778924843040),(1689,13208332681419566800943),(1690,1121529912039489715),(1696,3210026233041166532633),(1697,75264635291046463315312792),(1699,8781474434036165386382),(1700,136903694655641),(1701,15705309280),(1703,31133086873877080428503066),(1706,16241918016),(1707,128655746097216),(1708,15705047104),(1710,132506923171921),(1715,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4c5df8a6f1789 0x8b43338891122e 0x28c378406d883a 0x28e44886d3177e) (w 0x141c06f80e1019d 0x18bc2f080a30bf2 0x1b4035828d0b22 0x30c09581fd089e)) (q (w 0x3340ae89410ec6 0xe141b5819b03d2 0x13f4033801f0c62 0xe54155813b004a) (w 0x1404084805f016a 0x250403687628147 0x1ac1b58255019a 0xaac051823d051e))) (q (q (w 0x13f403381090c62 0x28e02f813b004a 0x25043b1808100d9 0x13f40338255019a) (w 0x1f2c09d836b004a 0x964b880a300be 0x1d8a02fc32519dd 0xd14274406789fa)) (q (w 0x92036c02505d2 0xbd43cb40a386ca 0x9417485eb05de 0x94061c2f7016b) (w 0x11e42418134819f 0x42631d802481bf 0x9408482f501bd 0x33c052802505de)))) (q (q (q (w 0x2940f680b4814b 0xbdc051850109fa 0x7b406140a5804a 0x28c01284fd0a02) (w 0x80412f8970816b 0x37c0508031051a 0xbd423c8483089e 0x18c417485eb05de)) (q (w 0x29427e8017004a 0x9417b810f016a 0x173c58f88068143 0x23b446984331626) (w 0x6043128258814b 0xcac58f86931122 0x19c29d80a50ea2 0x13f40518501045e))) (q (q (w 0xdb403680a1019a 0x120c0714067804a 0x18ec033802505b6 0x7c3914025804a) (w 0x1b61b182d880cf 0x2862ca826f0b39 0x18c429583d10b29 0x1b9c4be40a38a52)) (q (w 0x3cc3cd40a58822 0x3ac4a440b58fce 0xf405d40c3883a 0x213431287fc807b) (w 0x6e40588850819b 0x1bac411850d0336 0x159c12684070a96 0x222464680cf875a))))) (q (q (q (q (w 0xcbc1a5849308c2 0x1ba433b852d042a 0x2db447687cb18ca 0x64611836519f2) (w 0x21244b8879d09c2 0x3345478773124a 0x37e39185f3021e 0x19b42c18c0519f1)) (q (w 0x37c1b840e3840a 0x17cc08780cd151e 0x1c8c3ce897101c6 0x4262de87ca81bf) (w 0x2b943ea89890536 0x257421986e90926 0x1dcc06f826d06d2 0x138431288531092))) (q (q (w 0x249454789710f3a 0x1c8c2f9810f019a 0x343428640df8c5a 0x160c0dd8493191a) (w 0xda44ae84330dd2 0x1c8c2f9820304da 0x854067411d92e2 0x124c44486770a5a)) (q (w 0x1f2c646888718d6 0x27c467c8b6d11da 0x2e4400c8c230696 0x1da43fc811d06e2) (w 0x138431680e301be 0x249454789710f3a 0x1c8c2f9810f019a 0x35241a78338819f)))) (q (q (q (w 0xc0206fc3a50992 0x10cc05880eb0bfa 0x5c40bb88d311da 0xcfc1a5824306e2) (w 0xc6c39185f30672 0xdbc27d411d85de 0xf6c6698125823a 0x13241e984c3096e)) (q (w 0xe941d183a10926 0x6dc39a4129819e 0x4ae1c387751022 0x1c8c00f87c119a5) (w 0x66c1bb8693111a 0x2754219867715f2 0xf5419c836f06d2 0x259c4f885670aea))) (q (q (w 0x43c18d82ef0252 0xe941d187230be6 0xf64341401f819e 0x33c00f8c8d0253) (w 0xd84416401f8e46 0x37a067c7230be6 0xe844ea867506de 0x124c04e88ec81bf)) (q (w 0x9466989f100fa 0x33c360407d8e46 0x1c8c00f802519a6 0x1fbc09589ea813b) (w 0x1d6c1c18293056a 0x323454787f90b06 0x118426484c70ce6 0x13846a483470926)))))) (q (q (q (q (q (w 0x1ff43f980250c62 0x17cc41689710a62 0x33e1028723003e 0x350a096c41d1005) (w 0x7c2f9802505de 0x152209ac0cf0e46 0x1fbc08f8a3b0dda 0x259c667831b0ace)) (q (w 0x13fc28984f50c26 0x1ff43f980cf026a 0x25c429887ff0a5a 0x1c8c00f85f3105a) (w 0x31dc06188ec826b 0x334c27088d31a86 0x1c8c00f882d004a 0x2fdc0e68ac08187))) (q (q (w 0x2a3c3b4807d06e2 0x1fe406184c9002e 0xf2c2898803065e 0x262409a833913e2) (w 0x18c44b887f70a62 0x17cc41687fd0fe6 0x1f604e8723003e 0x328443e81a10ac1)) (q (w 0x1f2c33c821517ee 0x270c47680230ed2 0xd341a0818b0fde 0x2afc33a89f10636) (w 0x946698631019e 0x164c1fd87fd0fe6 0x20b44b885310ffe 0x1c8c03e801f0be6)))) (q (q (q (w 0x67427b8b70813b 0xf741da837f0e76 0x259c4f884e90ed2 0x13d44928bf71006) (w 0x13fc0a385170a26 0x1fcc0128cd30a2a 0x25c429887ff0ffa 0x234c39185f3105a)) (q (w 0x2b52061c01f013a 0x195c27d83510056 0x14c44f8873b0316 0xae2f98d4305de) (w 0x2b9444483db0249 0x350c2a8802b08c2 0x25c404e80c30ff2 0x17cc416807d07f6))) (q (q (w 0x9466987f30ffa 0x350a015c723003e 0xdbc06f83db023a 0x124c0128cd3151e) (w 0x7c416853f1112 0x1f639185f3021e 0x1d6c21982930fa9 0x18c427080e306ca)) (q (w 0x1c8c2f9810f003e 0x7ba04ec49312e2 0xb645fb85531182 0x214c3d3806b10a2) (w 0xf2c1978c2916c2 0x323404e854d06e2 0x19cc2cc89890a3e 0x1dcc31683fb099a))))) (q (q (q (q (w 0x118403e84fb13aa 0x43c01286310926 0x20b44b885310a7e 0x2124391801f0be6) (w 0xdda03ec02b0c4a 0x13ec14f8ad501da 0x10cc1fd836f04e2 0xbbc32b85990a9a)) (q (w 0x18c4270862d0a36 0x212441689710a62 0x7c4f8802b0c4a 0x1f4341831b0be6) (w 0xd34469407d8e46 0x1a743358571061e 0xed42b385490dda 0x2fdc4b387730636))) (q (q (w 0x13fc28984f50c26 0x25c4298867700fa 0xac312802519a6 0x20b429f852d021e) (w 0x7e391801f0be6 0x38a015c6bb14e5 0x19b44b883d90b46 0x152a03eca5b09d2)) (q (w 0x23b4075821502a2 0x27616788d30cee 0x30e37586c71561 0x3842498677151a) (w 0xa2c3e5809d062e 0x241c12386310b22 0x133422d857f0a5a 0x2afc2b384bd07b2)))) (q (q (q (w 0x334c0878a5b0b52 0x15dc1208611004a 0xc1c03e833913e2 0x1c8c2f9801f1266) (w 0x30c24c854e813b 0x350407582150382 0x234c33b88ed0866 0x946698907059e)) (q (w 0x16a425e8abf0926 0xd2c2f9810f13e2 0xa2c3e5852d1012 0x296c19f8b6d0b22) (w 0x32341218631047a 0xc1c03e8339013a 0x30e391801f1266 0x234c33b823711d9))) (q (q (w 0xa2c3e580c30882 0xcfc4048b6d0b22 0x323418d8243047a 0x296c2d48abf013a) (w 0x946698631021e 0x1f419c89f10926 0x17cc00f8933060e 0x10203ec9710e46)) (q (w 0x10cc46981c1195e 0x1a4c23589068083 0x1046a08377059e 0x234c476843301d6) (w 0x124c18d834b067e 0x2af466984bd157e 0x296c4b885a913e2 0x24cc39185f3021e))))))) (q (q (q (q (q (q (w 0x28d42bf409d803e 0x2afc55e84bd013a 0x17cc087893313e2 0x296c4b885a900fa) (w 0x38a03ec01f0e46 0xce4177866d0252 0x24cc4b885a300fa 0x1c8c00f830714b6)) (q (w 0x1f60b58bbe803f 0x23b204ec01f02c5 0x2fb452286f9042e 0x2742b4854704f6) (w 0xa4c2e383748187 0x151c47680230642 0x1baa011c09d0ad2 0x384108854b046a))) (q (q (w 0x1f2c01183130622 0x2a6c29685910186 0x94669873b05d2 0x16ac2cf85430c66) (w 0x8e04e85690882 0x3400380110e8d 0xd9401184328187 0x30c0918a9b0b1e)) (q (w 0x1e32011c5430b56 0x30c01186770a62 0x250430c85430b56 0x16ac2a180c30bf6) (w 0x10d421b40238b46 0x1f0c28484ab17ca 0x29e2b480a68187 0xd24503803d1249)))) (q (q (q (w 0x13b427a8205040e 0x22dc39c40cf89e2 0x29c3c140df8e4e 0x1e82071c77f0ef6) (w 0x67c3cd879f014e 0x201400c80df01c6 0x67c3cf40df96e6 0x1922071c4210efe)) (q (w 0xc6c00c8b2f1816 0x1adc34688a70d5a 0x2042378b750d7a 0xa7445b40ed8636) (w 0x1af4208411d80e6 0x1f8416a87928247 0x4a627f87d6824b 0xc7201ec03d0e75))) (q (q (w 0x27c32c8567005a 0x261c32a8917198e 0x1fda016c2a30842 0x27e03882a3064e) (w 0x13fc3c984f50459 0x203c2388356826b 0x51635987228277 0x272c2eb838d0c4e)) (q (w 0x2244349813b098a 0x1c404f8853026a 0x145427684fd0c62 0x11c440787730f26) (w 0x213449284ff09ea 0xde4407409f904e 0x13dc034413588e2 0x2bc0588047808e))))) (q (q (q (q (w 0x224434981350526 0x145c28a84f1045a 0x13fc27a84710f26 0x249404f87330072) (w 0x23b209dc827109a 0x17ac16782db11e6 0x8440af87230bf6 0x1144148869310ae)) (q (w 0x2c02481351a92 0x1f1c14982ad0a9a 0x2a405787d104e6 0xe409d806b0102) (w 0x203c492809f0e66 0x18c43c9884d104e 0x13c427684f509fa 0x13fc28985170a2a))) (q (q (w 0x4dc17881308093 0x4d627a868a813f 0x14b43598627012d 0x51e2b3813b8a92) (w 0x17dc30588171756 0x13c427684f50c62 0x13f428985170a2a 0x1c8c4058815124a)) (q (w 0x54602486211032 0x420aec4f51799 0x27c41f82730486 0x38405480af026e) (w 0x684598818100d6 0xed409d41638286 0x17dc305877b0ace 0x58c3b7815d124a)))) (q (q (q (w 0x13f431887231076 0x145427884ed09ea 0x224402485130a2e 0x1dc209dc88d02a2) (w 0x54409d883d02c6 0x145427684f509fa 0x224402485130a2e 0x51c3cd413b911a)) (q (w 0x18c42fb860b1736 0x145427884ed09ea 0x1e443c785130a2e 0x2fcc27f843d09fa) (w 0x4ec391888d09fe 0x51e27f8bf68277 0x145427884f5008d 0xc2435440478a2e))) (q (q (w 0xc6c1ba876a82a3 0x17ac391415d8526 0x8408d80c702c7 0x27c19982e705e6) (w 0x13fc289851709fa 0x5c60d0837a82df 0x35620bbc04f08a9 0x5c45cf81770d96)) (q (w 0xa4c121815d02de 0x13d431880470162 0x4ec34985170a2a 0x46a0b7c31b028e) (w 0x2c006883f0666 0x90c13987c70006 0x13fc0b780a9015e 0x13c427684f509fa)))))) (q (q (q (q (q (w 0xe9428985170a2a 0x35c228816282df 0x4e405d82f912ae 0x13d427e816f0333) (w 0x5be289851709da 0x1a404c82870161 0x46c4928311001e 0x35c0108209041a)) (q (w 0x4e409b80bb12ae 0x13b427a84fd09fe 0x144c28b851509e2 0x5740b8880a81af) (w 0x4ec34984f5124a 0x5bc06b831b028e 0x5c440a415d8526 0x13d4149815d0ef2))) (q (q (w 0xc6c0a3813b0d26 0x2c206bc16f01ae 0x145c28a80d7008e 0x20ec30e886c808f) (w 0x2bc3e3800f124a 0x13f40b780470152 0x145c28a84f109ea 0x1cbc16640478092)) (q (w 0x1fca057c2070416 0x202c00a8071064e 0xa4c004800f0026 0xa4c4eb86f481af) (w 0x13fc02484f5100a 0x17dc5d5413b808e 0x355c30e8449103a 0x4ec395881b0842)))) (q (q (q (w 0x201406b814309fa 0x13fc024804709ea 0x205c5d585488277 0x1c2c2fb852d0ace) (w 0x199436c885f159e 0x1cac03883e51aae 0x145427884ed09fa 0x384222415d924a)) (q (w 0xabc154820f013e 0x57437a8b730f96 0x145c0a180d70276 0x13fc40280490a26) (w 0x11c057829309ea 0x2fdc09a86310a2a 0x13b40cc40af89fe 0x13f427a85130a2e))) (q (q (w 0x9442cc8d5681af 0x175c33084b306f6 0x13d440285150c62 0x189c0b1413589fe) (w 0x224433e8693026a 0x20145b9822d0cce 0xa3209ac4f509fe 0x115409a87cb19d6)) (q (w 0xbc406e80c10016 0x12427684f50c62 0x1a4c09f40c18636 0x4c407082991122) (w 0x35c18d81510182 0x124289851709da 0x13d427f8047100a 0x25c2057c147015e))))) (q (q (q (q (w 0x306199833d066e 0x2ec17c895702c5 0x2bc13084510272 0x13b428b8513008e) (w 0x35e27e84ff09ea 0xc2c06082390515 0x46c048804d01ae 0x9840bb883f0042)) (q (w 0x18c402380af012a 0x145c27684f509fa 0x200a010c4ff0a26 0x199c348802d159e) (w 0x1da2016ca7b00e2 0x2492023c143029a 0x2492026c80b102a 0x25627a87790ede))) (q (q (w 0x2492050c0a10c29 0x1ca2057c7fd0fe6 0x50c1ee8039005a 0x1da43c487ef015e) (w 0x13b427a87fd0fe6 0x12427f85130a2a 0xb602486250042 0x10f402681a10129)) (q (w 0x12627a88050072 0x82c41d861d1929 0xb2057c4fd041a 0x8601084ff0092) (w 0xda4016c73b10cd 0x33c010836509fa 0x1fda024c5170042 0x2132060cb1f008e)))) (q (q (q (w 0x145c0678049015e 0xd2405040498042 0x209c08d865f0266 0xe5400480130722) (w 0x13d427f86310092 0x641b285130a2e 0x141a010c4fd0042 0x334c2f58441126a)) (q (w 0x50442a82cf0093 0x18ac19287f7024a 0x1d4c4aa819d10ae 0x334c3b987e10a9a) (w 0x15aa050c01902d2 0x247c31287d9064a 0x141c0248665059e 0x1b5a024c01919a6))) (q (q (w 0x234a01dc2bd0076 0xe2400c81690092 0x1541db86588093 0x1e0c3af888300e2) (w 0x1d041c587c510de 0x197436189170092 0x141c33186650cce 0x594023803b0712)) (q (w 0x2554315862d021e 0x138441d873b0466 0x28400c816919a6 0xda428a8bf706ca) (w 0x13c428b85130042 0x13fc27e84f509da 0xb445d540478e46 0x8b43b286611122)))))))) (q (q (q (q (q (q (q (w 0x23ec02e85550f96 0xfcc1f08455009e 0x47c31889891386 0x51c0608021008e) (w 0x28c29884ff09ea 0x13f441d873b0b56 0x1c8c28b85130a2a 0x17401f404992e2)) (q (w 0x115402785810006 0x24944c489c307e6 0x16ac05188e30a62 0x145c28a84f50c62) (w 0x1a0c27e883b0e76 0x8439185130636 0xfe4b88049008e 0xdc2024c5f313e1))) (q (q (w 0x11c01f820309ea 0x19dc2508812807f 0x156669809d11a6 0x128449b83771755) (w 0x19a404e88d30d36 0x14ec5fb80c10a0e 0x176669811f02d2 0x27446984a113e9)) (q (w 0x17ac2208bf70182 0x17ec669811f05b6 0x25c42fb84e900ba 0x13f427f85fb021e) (w 0x11c010851309ea 0x1c8a010c723007e 0x1b9c526403f8bba 0x14b433b83b50826)))) (q (q (q (w 0x26242cb895d07c2 0x9b413882790aaa 0xbbc0114047813a 0x11c1b88205135e) (w 0x334c01086311282 0x8e4b8872309fa 0x8a023cbe503c5 0x94c4b8405d9402)) (q (w 0x270c2eb85d502ea 0x8c02e89af0e32 0x2fdc01086310e46 0x271415c402389fe) (w 0x13f42d18bf10e32 0x59202ec0211266 0x14c4b840a1938a 0x14e3e5838900aa))) (q (q (w 0x288a02ac0e301bd 0x1540b387eb1256 0x124c4b8880910a2 0x1f2c04080530176) (w 0x8ec12282470702 0xa4c1be82ab057a 0x14e060801919a6 0x214403884631281)) (q (w 0x87c2ff40558cee 0x28e318853118b6 0x79c5f28cd5126d 0x245c33b8055076a) (w 0x15606085070cce 0x2f9429584cf0075 0x25c201dc19b0712 0x5a401d80550146))))) (q (q (q (q (w 0x1cec050805318e6 0x17cc2fc83690c52 0x13f466989330c62 0x6441084ff028e) (w 0x14e010802306ca 0x28600c836104fd 0x8449984bd0091 0x24dc1da86768093)) (q (w 0x3042498a0702d2 0x11b402a40af99a6 0x11042f582df017e 0x1b0c33b83b508ee) (w 0x6441085070cca 0x2d841da826880ab 0x1540b480f3016a 0xe3402e85a9015e))) (q (q (w 0x51c0608cd30142 0x6413f882109fe 0x14c5db873b0c5e 0x8c1b2893309fa) (w 0xf421d40558042 0x1cec5b08349183a 0x1f2c0768676807b 0xe2422585f5175e)) (q (w 0x18c42958415007a 0x66c39d84ff19a6 0x2c034403d89fa 0x17ac12482df0162) (w 0xe2422d82bd0bea 0xf428c8a070076 0x1742d485310b22 0x18bc410814709fe)))) (q (q (q (w 0x2edc39d801904fe 0xd9449984fd00a6 0x1540cd80210046 0xaf41c4403b92e2) (w 0x66c01d8d0517c2 0x2edc39d84ff00aa 0xd9449984fd00a6 0x8e39180210046)) (q (w 0x351c1b7836d0a99 0x6143e5873300d6 0x203c0d385630542 0x18c40ab87e10032) (w 0xee01184fd19a6 0xdb45cf80190d49 0x1cac6a387ca807b 0x14e03587db171a))) (q (q (w 0xdac029836f0079 0xec3048187150a 0x13f4669863101d2 0x4140a3802309fe) (w 0x10cc04e88d3034e 0xee011836b028e 0x12201ec36f0045 0x1260108a5b0b52)) (q (w 0x14e2d1871909c5 0x10cc0d386dd0b9d 0x1244cd8bf711a6 0x1cec17d882112e2) (w 0x841b68933007a 0xec33f802306d6 0x1c8c27f84fd19a6 0x41426e86088077)))))) (q (q (q (q (q (w 0x3024403826308e6 0x334c3f781a7003e 0x2f5c3fb87890e96 0xdac27f84fd0076) (w 0xdac011403b8046 0x19dc39b88ec807b 0x264296822117ee 0xa4c15687cb18b6)) (q (w 0x102c05880a9009e 0x16a4031842b0146 0x334c01086310982 0x8c0ed84ff09fa) (w 0x19da024c03b006e 0x250202ac95f16ea 0x10cc04e867717da 0x10542cf80550dee))) (q (q (w 0x24cc02381e30e32 0xec27e8cd30042 0x1c8202ec081007a 0x1e843cf879b1736) (w 0x1f2c029805d0f0e 0x92c08d8be70f6a 0x31c18d833d0486 0x4c4236813901c2)) (q (w 0x281c1d185f901b6 0xdc4b88049008e 0x76c01089330c62 0x2cc011836f0076) (w 0x11e27f84fd19a6 0x10cc04e86d10ced 0x1c421080550dee 0x2fdc4a08cd310a2)))) (q (q (q (w 0x3cc45f87d88093 0x1563f782dd01c2 0xb7407088bf01a1 0x334c02a8625101e) (w 0x1245fb894110a2 0xf401d84ff09fa 0x5942d68a06807b 0x76c01089330a56)) (q (w 0x25c201dc0230076 0xf401d842900a6 0x24cc39d80b3008e 0x8c1b784fd0042) (w 0xdb401140218e46 0x8c00f80208047 0x1e7c0d0877e8043 0x21940e187408047))) (q (q (w 0x140128bd08077 0x11e0778ca8807b 0x122a024cc030b0d 0x156012844d095e) (w 0x2ea202ec0250c65 0x7c61240698b76 0x168c3ee885e8133 0x9439140a18b6a)) (q (w 0x1cf40d5879e8147 0xccc1cc40af9036 0x2ee4c48960816b 0x1d5a05fc29b15fd) (w 0x6843bc40cf9332 0x12fa06bc8150f32 0x8bc3b780df8042 0xdcc013811f01ae))))) (q (q (q (q (w 0x2d7c1148cb8804f 0x126115804881c7 0x3a62af824b0b0d 0x642076c9911549) (w 0x10c2082c15b0106 0x71c082410f8206 0x7e4047889e820b 0x72427f8c4e8237)) (q (w 0x4d60e78c58824b 0x2d4209cc2db1991 0x1f3c118413b8a02 0xac404581d1051e) (w 0x2dda09fc0050032 0xed4669414191a2 0x30e0ee80c28287 0x51e1da849b08e9))) (q (q (w 0x2e9a0a6c4a10fd9 0x18c41df86d50ae6 0x4045a14151855e 0x894113864e82bb) (w 0xe842d6885a82cb 0x332c24283ee82cf 0x2e7c2e8833312ea 0x642cc86cb059a)) (q (w 0x2ebc113828b128a 0x13c04285bf18de 0x25e45d087af12f2 0xa9c048404f8032) (w 0x55c3df400b8016 0x3552042c80f088e 0x2c5cf82f30bd6 0x2ebc027810b018e)))) (q (q (q (w 0x16fc11389790516 0x2e4a28c6f0032 0x207c52a8c7704ad 0x6440682270942) (w 0x13c4b18084809f 0x96c0708c6f0fde 0x1e2c0638227005e 0x3ec3a6880b1226)) (q (w 0x2514005825f0f5e 0x3552017c06b0032 0x90c63e82f307ce 0x1ebc063802f051e) (w 0x2054005825b04be 0x251400c85bf044e 0x1a46aa400b98de 0x644a2800b0052))) (q (q (w 0x92c0ff400b844e 0x64163828b17c6 0x2572014c5bf044e 0x91c1358b9f04ea) (w 0x202429882db0052 0x2c1138019102a 0x2e00c87cd1aaa 0x3da014c1410cb1)) (q (w 0x6400588190032 0xbe2dd8d068017 0x1492027c5bd12e1 0xdcc020406989ea) (w 0x24607388d2810b 0x1c8a063c4210239 0x202c06f403d807a 0x8bc402811f01ae))))))) (q (q (q (q (q (q (w 0x39c0d0802681cf 0x35c3c780de804f 0x9c1178805023e 0xe9c2e88096804f) (w 0x202469a845101c6 0x2f8c1148cc9167e 0x14c40128631000a 0xab4153820e804b)) (q (w 0x69c38d40978c62 0x6ac3a240d78e3e 0x1c8a06bc0d7037a 0xb6c39140e392ba) (w 0x3de298872281cf 0x1c8a085c5df0e45 0x296c391411d8bf2 0x55e38c87228283))) (q (q (w 0x1c8a0b4c4670e45 0x2cfc391416f8f6a 0x5de602872282e3 0x1c8a0c8ccc90e45) (w 0x1e34391419984fe 0x26e04d8722833f 0x1c8a064c0c90e45 0x208439141a18586)) (q (w 0x70617687228367 0x1c8a0e3c63b0e45 0x554391405380a6 0x17602e872282ab) (w 0x1c8a09cc1390e45 0x15439140ed81da 0x73e629872280ab 0x1c8a017c02f0e45)))) (q (q (q (w 0x9439141d7890e 0x23b4190809c804b 0x13c280863283b7 0x7760338524809f) (w 0xc046825f0d0d 0x14cc0c841e18b7a 0x126c42b419185be 0x24bc0c341e39092)) (q (w 0x7960f2809083cf 0x1c120f4c41d1435 0xd4a0f6c3a708d2 0x38c4b841ef85de) (w 0x9c413681f38d4e 0x207a0fac6310b5e 0x70c428403b8076 0x14a20ffc4330ec6))) (q (q (w 0x8065fc85db07b2 0x25400481b70b4d 0x10bc4e28435009a 0x80c0ab8aaf0402) (w 0x1360cd85af0416 0xb8427b803917f1 0x10201cc2710406 0x3b40b180c503da)) (q (w 0x2ffc08e862f08ba 0x6cc026812b0072 0xdbc1b4827106a6 0x80c10482fb03ea) (w 0xe60cd85af0416 0x13641386210af5 0x1fbc3b481bb0ff1 0xe600f8038812b))))) (q (q (q (q (w 0x159c062c3211155 0x2744b884331702 0xe613883690072 0x13ec0b48bdd03e5) (w 0x9b41018bf90802 0x18bc1b789d504e2 0x7c01c85ef0b5e 0x25c42da83f28073)) (q (w 0xe41058157138a 0xe62d7804d0b5e 0x2c2026c06d11d5 0x52036c2bb00c2) (w 0x1e5200ac7bd035a 0x6e413340ed922a 0x3fc3d741638312 0x5a613d829b0e4a))) (q (q (w 0x107405b8457148d 0x14043d940b79272 0x23c34787bc836f 0x7e443841b9811a) (w 0x18c4047808d050e 0xcc09741ed8a02 0x13e02787ca8067 0x7ce10a83b51649)) (q (w 0x14da0fac93b0c19 0x6a43a54015802a 0x33406141f98f12 0x80606683ac8187) (w 0x22ca103c0cd1249 0x3342554209819a 0x83606689c48417 0x32008c0cd0021)))) (q (q (q (w 0x334003400d819a 0x83e0668ace800f 0x2fea108c0cd151d 0x3342774217819a) (w 0x89606682948437 0x1092114c0cd0b6d 0x334055422b819a 0x8b606684f28157)) (q (w 0x2ffa118c0cd0d69 0x3340164233819a 0x1de0668076805b 0x37a11ac0cd0af1) (w 0x33413540df819a 0x8e6066890e846f 0x7aa11dc0cd0685 0x33404b41eb819a))) (q (q (w 0x3360518502812f 0x159c1088ce70189 0x3162d185d51396 0x1bea108c0a314a9) (w 0x1fc211ec6cf0d56 0x308a120c8250c4a 0x13f406142458146 0x462123c39d0187)) (q (w 0x6943c541198406 0x35e06b874d0e56 0x6963c788cf0e9d 0x8745a2825f0321) (w 0x18c414789b3031e 0x63e10182050146 0xdc04581cb0806 0x136c0f440378406)))))) (q (q (q (q (q (w 0x27ec105419180fa 0x17c15b87c88397 0x2fc20f4c569094e 0x126c04e40a18142) (w 0x1d8a101c50119a6 0x303a101c20309fe 0x2840f54205803e 0x73e11381ce8143)) (q (w 0x20f5c24107c5 0x90432040018482 0x9261208902843b 0x18f2125c2410d45) (w 0x90431a424d8482 0x94e120839684a3 0x77205bc241016d 0x5ec02841dd896a))) (q (q (w 0x3060bd80c080a3 0x3b209ac4ff0269 0x84559405180a2 0x8d6010823481db) (w 0x462120c0671769 0x28c04d41198b7a 0x95600c83588137 0x1d72126c2510499)) (q (w 0x6bc0d388610436 0x1e7c4178023015e 0x4f40c440239036 0x27a057c36306ce) (w 0x1e220c4c1070062 0x6d434541af89ae 0x6d63b188d306d6 0x28c03b80ab0395)))) (q (q (q (w 0x5860b080130157 0x6d40b0813b0e8d 0x1d1a09dc19b036e 0x4ec4db810d036e) (w 0x2aa086c19b036a 0x3e0da810d001e 0x3c34581b110a1 0xe4c0b8400f91a6)) (q (w 0x3a055c019072a 0x10f44fd400f86d6 0x1e3c05184b10416 0x14941e7843c821b) (w 0xf3a086c0a3021a 0x149209dc0a30962 0x81c0b0c0a30396 0x66c086819d0ede))) (q (q (w 0x234c1b580510276 0xdac1c4410d801e 0x772007c00f021a 0x66c007810d8146) (w 0x5c60838a2e8277 0x99c5ce81a30f45 0x4ec007836916c2 0x1a0cec36506d6)) (q (w 0xce083823b0066 0x4ec0ce836b05b1 0x12e408380348277 0x1c0068014806b) (w 0x566118d4a801b 0x4f400a836b02c5 0xdac06e40158336 0x24c019c0050066))))) (q (q (q (q (w 0x4341b48365002a 0x2414025810300aa 0x28c09d810f0336 0xd245ef4015801e) (w 0x1d1c05e80110f4e 0xd9400a81b706d2 0x66c482804b0206 0x3c051813b021e)) (q (w 0x28c25a816c801f 0x3c04381fe802b 0x64c00e80150097 0x560cd80a30226) (w 0x5404f84b50095 0x5600e81130336 0x205c39c81c310b9 0x12e1088970803b))) (q (q (w 0x66c0518015032d 0x66c0db40158226 0x21440de8432810f 0x3c00a88d30127) (w 0x91c06b4015810e 0x9c400340878416 0x263a05ec0b10486 0x1841008007077a)) (q (w 0x2a2030c00900c6 0x66c051803110ee 0x37429488ea81bb 0x54007819b0146) (w 0x43e294869e81bb 0x3c0cd80a301ba 0x28c08740dd802a 0x43e00a800f0336)))) (q (q (q (w 0x14ac11681730069 0x36c03040358012 0xc40c481370262 0x43c083803511d6) (w 0x54007819b01ba 0xd4294822e806b 0x54007819b0146 0x186273885c806b)) (q (w 0x36405a81ef02e1 0x41c03682c1000e 0x66c01880b10976 0x8bc004820900c6) (w 0x5401a84b511d6 0x2f46264007801e 0x2a404480b1058a 0x23ac11780630336))) (q (q (w 0xa0c0d0867a80db 0x1ac2b482150866 0x2d40258060816b 0x1c011806d11da) (w 0xa4c25d824f0146 0x2a404487cb0162 0x824031819b0062 0x3c475822f0012)) (q (w 0x1e00a8035096a 0x1a7c01a8009010d 0x540078007023e 0x12d41168524800f) (w 0x28c06b88eb100a 0x54004800f0336 0x47a003c00707ae 0x1c018869f0186))))))))) (q (q (q (q (q (q (q (q (w 0x1e00a8009001e 0x8e08f80c301ad 0xc600a8009001e 0xa3c1488243046d) (w 0x8b41208488806b 0x2400280a30a4a 0x66c01884b5020e 0x18432f852480c3)) (q (w 0x41c25a809f0262 0x140cd80a30062 0xc543b14007800e 0x3c00a80070063) (w 0x1a7c0d28022800f 0x3f401e4015801e 0x82c08a81b28047 0x149c292842b0452))) (q (q (w 0x234c04980670146 0x10400a800f0336 0x162c04a4015801e 0x7fc0118747020a) (w 0x12c21987630376 0x40c003800f0146 0x19c0944007802a 0x1e00a8007096a)) (q (w 0x66c0518069004d 0x5425a8007001e 0x1e00780070062 0x812007c249142d) (w 0x14b44da40158146 0x12e2508178807b 0x20aa00ac0210029 0x28c6694061882a)))) (q (q (q (w 0x16ac12e80e280c7 0x5dc017809b0472 0x10ca034c0030146 0x1b604e8019065a) (w 0x1243e581cf0e8d 0x7044a08913080a 0x18c407b80690142 0x135450d404992e2)) (q (w 0x20ac296841503d6 0x33bc4a085a30142 0x1fcc0248677076a 0x25c431287a90ff6) (w 0x6403684330c62 0x54066809d00c6 0x1b61298a0280d3 0x25042d1882b082a))) (q (q (w 0x12433b83b519de 0x203c3fb832d12e2 0x18c403487b7104e 0x33404e80630032) (w 0x552024c015007e 0x3dc05181cf0272 0x3dc2ff80a302a2 0x1d8a031c2270146)) (q (w 0x6402040498092 0x5bc1d181448083 0x122034c0a301ee 0x15a44a040418082) (w 0x19dc07b8b368093 0x18c44008147075e 0x282043c32501d6 0x12433b409381ee))))) (q (q (q (q (w 0x17bc2b38069047a 0x1b4c383899d0c1a 0x27419280871272 0x10466988ed002a) (w 0x843b189710146 0x46200ac01f11a6 0x2122020c019054a 0x440064049915e)) (q (w 0x10fc07d8746801b 0x4600a8c7b0442 0x1a64b886310125 0x21e4b880f7033d) (w 0x46c60f81ed0069 0x89c0ae81cf01d2 0x18e00a863100c6 0x554012821f005d))) (q (q (w 0x21c03189710146 0x33400a801700d2 0x5408081d6804b 0x13ec22e81c6805f) (w 0xdb40128bf10752 0x2cac1b8406392e2 0x18c0128015002e 0x8fc265806480d3)) (q (w 0x7f406a812f0266 0x63c047808d031a 0x441578bc10366 0x28c3188b2b005a) (w 0x5406681c5002e 0x46012806300d2 0xed430688c91499 0x19dc4a081db0ad2)))) (q (q (q (w 0x67a031c433013a 0x9466980630a5a 0xbc10180110146 0xac375402f819a) (w 0x14b42cc8a4d07c2 0x2e1c12d85ab076a 0x2744b886771282 0x334c00a80170c62)) (q (w 0xae00880250146 0x40463d82250ec6 0xbc0668015002e 0x22c04b803680cb) (w 0xb445681e110a2 0x2744b886771282 0x5400b802b0866 0x14b40cc85ef0366))) (q (q (w 0x94008820300c6 0x1940518cd3019a 0xd94008c763005e 0x941b48224804b) (w 0x5c00881cd027a 0x4600f80cd002a 0x5610c821d0dc5 0x308c008c0210021)) (q (w 0x860088a4a802f 0x961b7836d18c9 0x25c4015c01114a9 0xde00b87ca805f) (w 0x30b2031c0110c65 0x16d405040658022 0x31a4291860c80d3 0x1a5c34c88a7130e)))))) (q (q (q (q (q (w 0x21e008856906ee 0xc5a029c4c100a5 0x8ca046c01102ca 0x1bec42886ef023a) (w 0x2840338a6b004a 0x964b885b50fe6 0x334c090816b1a61 0x19dc04e8505004a)) (q (w 0x14c0c54025805e 0x1fcc4b880250ff2 0x2341b68034804b 0x1f2c04481650b7a) (w 0x45c53585cd10a2 0x4404e89710196 0x22409387d88113 0x137426f80250d2a))) (q (q (w 0x27406087f709b2 0x48403e4089805e 0x19dc282808919a6 0x137c0128695005e) (w 0x3043fb84d909ba 0x331c323870080fb 0x1ca44b882450f96 0x2742b487f30186)) (q (w 0x327a044c02f0cee 0x308c3e5829b0c86 0x1fe40448cd30022 0x137c012869500fa) (w 0x25c43fb84d909ba 0x9601786770182 0x148203ec0110f39 0x214c4b880898dc2)))) (q (q (q (w 0x94008862500fa 0x1bec085842c804b 0xfb415d8960811b 0x107c0b385d710a2) (w 0x193c5378003082a 0x444b885a30b6a 0x152403381428127 0x83c5558567042e)) (q (w 0x1fe40ab81750456 0x1c2c48b86d30126 0x60c33286671122 0x332c29687cb10fa) (w 0x5ec2da85a300d2 0x1fdc3ff88070fe6 0x392049c01112e2 0x200c61187cb10fa))) (q (q (w 0x444b8817b0126 0x261c411800e8127 0x1a6434d84a3094a 0x10742b48d210db6) (w 0x1f6447387fb001f 0x1ffc40388030126 0x21e0338086812b 0x24dc5b880df1811)) (q (w 0x21c66980f3076a 0x1fcc0bd80950ff2 0x24c3ec87ff100e 0x109c1cd40959006) (w 0x25c40108094812f 0xbc0128093071e 0x2ec00188f88127 0x8040ba83f914c6))))) (q (q (q (q (w 0x1bec553811d10b6 0x168c034801b011a 0x440338ccb0b6a 0x1b8412287ca812b) (w 0x2564b880951282 0xf6034803d0d9d 0x105401e80891281 0x199c385891716ea)) (q (w 0xed44b881830cca 0x148201ec0110cee 0x254669803d0102 0x348201ec01112e2) (w 0x2740c188910d26 0x21140628d088113 0x16f401c85a3056a 0x1894425800e8073))) (q (q (w 0x334c0258d4e801f 0x1d8c06f808711a6 0x214401c8941001e 0x25c404080710f96) (w 0x1894413809d11ce 0xf447681db0112 0x94049802f0cee 0x5ec018400f8866)) (q (w 0x37c3a54025801e 0xe63f987290063 0x86c01c8625104d 0x94008885111a6) (w 0x69c0d5817b004e 0x92a007c433001e 0x245c35884110766 0x6141e1866707d2)))) (q (q (q (w 0x9e00f800e804b 0xe638d81d9015d 0xac4152804d0019 0xf60cd83850556) (w 0x4f400682b103bd 0x360cd836706c6 0x79c0c3835b11c1 0x302026c0810097)) (q (w 0x25cc50f407186d6 0x17466980d103c6 0x212400f85bd0032 0x1764b8862500e2) (w 0xa1200ac1f10029 0x2744c685691132 0x5f400a86771282 0x54466408781e2))) (q (q (w 0x15a4182807b0d12 0x250404e898d00b2 0xd7c04380598cee 0x16240a9814f06ba) (w 0x2822043c6250c3e 0x25cc04080a514ca 0x1d8c04e898d0022 0x3cc66986771282)) (q (w 0x1f2c043862501c2 0x64017897100ba 0x1d416980148103 0x12c182854b00f6) (w 0x250404e898d0ad2 0x199448f870b0cee 0x6404380810302 0x1743e589710b12))))))) (q (q (q (q (q (q (w 0x23b4312861f005e 0xe416c40158032 0x77c1a480508073 0x66c01e89cf06d6) (w 0x10401c803d8562 0xbc4b8817b0b7a 0xe600a81a9035a 0xbc01c80590f95)) (q (w 0x334c07989710b12 0x187c00c88ed000e 0x53c0a980150c4a 0xe6024835f06ba) (w 0xf423f800d05b1 0xbc0bd85bd0082 0x126017884e807b 0x3cc02482150099))) (q (q (w 0x64476800719a6 0x189401e87cb0072 0x332a00ac971002a 0x263402640398022) (w 0x52024c62511da 0x5c4b8401580fa 0x282426f87f68097 0xebc247849311be)) (q (w 0x334c096887d014a 0x1fe40bd80e101e6 0x854401801f100e 0x643ec804b0f96) (w 0x4401780150ffe 0x11426a8024809b 0x34a41e1845907e2 0x4b443e8c9d11ee)))) (q (q (q (w 0x1fec0bd8589009a 0x1f2c10a88030ff2 0x1ffc00c87d90096 0x964b8802f002a) (w 0x245c194803d0f95 0x4b40a383b50d8a 0x7c403802f0ffe 0x1f640038cd301e6)) (q (w 0x543fc80250032 0x3574537402592e2 0x1b4c14182930fee 0x199c448867d122e) (w 0x1f2c10a887d0306 0x1ffc0bd80711996 0x1fe400c87d9005e 0xf60088015004a))) (q (q (w 0x99405c82e305ad 0x30c410983050606 0x19ac34682850506 0x21f40a386c90c96) (w 0x3cc01f87cb042a 0x334c0d781f9001a 0x5ec2da803d000e 0xbc3ff87a90ff6)) (q (w 0x201c3fc80190fb2 0x25c40128015003e 0x7940ee8cd2801b 0x1f6400680f30122) (w 0x223a00ac0110032 0x85465680570062 0x201c00a80170f96 0x1fcc3ff87d9003e))))) (q (q (q (q (w 0x56006802f0032 0x34412c81e50219 0x96006801911da 0x1f2c1b580c10091) (w 0x9401780191846 0x5600a80110c4a 0x195a012c3250c19 0x34018c06900a6)) (q (w 0x242201ec01f002a 0x16d401e83950722 0x31c3944015802a 0x234c06f80490ffe) (w 0x5c3e582150c6e 0x2741b585690182 0x3401786771282 0x23b40038cd301e6))) (q (q (w 0x171200bc019002a 0x3b40ab823102ea 0xbc00b85b50b46 0x7c00a819b001a) (w 0x29da006c9710166 0x345fb40158022 0x225c01981fc801b 0x40c1b4801500aa)) (q (w 0x2da00ac3650046 0x180c53381910f6e 0x54669849b076a 0x10742b4805f11a6) (w 0xfc00689410cee 0x4452a8763013a 0x23b200ac9710042 0x5600a80178032)))) (q (q (q (w 0x54009c0130155 0x201c11187fe802b 0x1b2011c74b0e52 0x7a44284033876a) (w 0x308c42b867711a6 0x73400c80230c4a 0x4400a800d03a2 0x1d8c015801f1282)) (q (w 0x94469401592e2 0x292c00a4023813a 0x4424840158022 0xf60088526804b) (w 0x64a022c011032d 0x445ca40498022 0x13600880fe8097 0x9f2028c011189d))) (q (q (w 0x443c040558022 0x166008856e80af 0x21a202dc01100b5 0x44211405d8022) (w 0x1a6008819480bf 0x3142038c0110e61 0x4458040758022 0x206008816880f7)) (q (w 0x25c2008c0111725 0xa740a54015802a 0x250404e88510ad2 0x1f2c20a8677042a) (w 0x16f40d9803d02c2 0x75400c894f00ce 0x4f444b403d801a 0x214406387cb06d2)))))) (q (q (q (q (q (w 0x334c0ea80df1282 0x21e0068365007a 0x5400c81b30cee 0x24e438380228113) (w 0xed4250814d0ad2 0x334c4a088d3013a 0xf404486770047 0x25c201ec971002a)) (q (w 0x2cc01e80150062 0x23c3e5403d803e 0x22e04587ca8113 0x1f2a047c27b0591) (w 0x12c3e54091968a 0x24e62e87ca8097 0x6a032c0650f95 0x9ec02e401b84f6))) (q (q (w 0x25613d842c80bb 0x1f2a01cc0390f95 0x9ec229406980d2 0x27e09e87ca8137) (w 0x1f2a038c0710f95 0x9ec06740a1827e 0x1d603a87ca8147 0x1f2a052c1e10f95)) (q (w 0xd43e540a98372 0x4600887ca806b 0x232020c0410f95 0x1c669408d84f6) (w 0x1a405081fa8157 0x234c04f832280d3 0x1a43b18851037e 0x6408480a50082)))) (q (q (q (w 0x3600680150336 0xda41b28b61112d 0x250443988d28083 0x2142034c215013a) (w 0x1a40208941018e 0x3433b80150156 0x122006c9710042 0xac006401581f2)) (q (w 0x3600c88ed12e2 0x3433b80870045 0x34018803d000e 0x25c4009801f0056) (w 0x3c5fb400d802e 0x68434b400f801a 0xbec1c787ef11ba 0x8544038569001a))) (q (q (w 0x5e00684328027 0x1c402680f90121 0x25c3a587290116 0x1ffc0968569073e) (w 0x2dac03888508033 0x33bc2b488d3012e 0xc8400c86250cee 0xbec05280b3002e)) (q (w 0x25043b1800f0212 0x8605480908033 0x8407c807103fd 0x66c00680850096) (w 0xbec0528019002e 0x27408480b3001e 0x8624d80328033 0x4c46a835b05fd))))) (q (q (q (q (w 0x1a4c45a829b042a 0x250400c867711ba 0x1ac2009c0170642 0x1aec35f80470002) (w 0x1bb437584190d1a 0x25f4312804300fe 0x15a410a8b8b00de 0x204440d8d671756)) (q (w 0x343f787ad102e 0x126c19081f28003 0x2ac00086771282 0x162400c8013000e) (w 0x125c24f824c8047 0x3bc07a80790832 0xb2c3bb85571646 0x2de444d829b076a))) (q (q (w 0x1eec42c885d10c2 0x2ac00083210046 0x162417d8013000e 0x2bb2000c09d0032) (w 0x2009c49b00c2 0x56400a40198072 0xebc0708024802b 0x8544cf808d0606)) (q (w 0x254296867700ce 0x2172011c0190002 0x8c66980131a66 0x1a6c0af888d1046) (w 0x16d469083210d26 0x6404a852d0b46 0x4e04e80170002 0xc8405582930761)))) (q (q (q (w 0x2e042b38c188047 0x126c33b82150046 0x25429680ab0642 0x4c00080190ec6) (w 0x4aa000c09d002e 0x12840fa4013802a 0x331c4284015829a 0x1a64249898700ee)) (q (w 0x25042b483770db6 0x400b83210166 0x34a00cc677001e 0x1ffc40187290ad2) (w 0x12844a78cd28047 0x8ac41586e511a6 0x10cc0ed8157041a 0x642da85a30166))) (q (q (w 0x3c00082fb001a 0x561da80148033 0x3b40ab8585041d 0x112012c5a300a6) (w 0xa8c07c802900d6 0x37c02588510e8e 0x15a41da801511a6 0x5c4a086770642)) (q (w 0x66c05980a50156 0xbec000800f0032 0x640cd80b3004a 0x124c03b40158002) (w 0xed40638b2310a2 0x5c19082150ad2 0x5405586771282 0x6cc000800f0032)))))))) (q (q (q (q (q (w 0x83442d402585f6 0x3b400d823511ae 0x5401285b50b46 0x27400c819b0002) (w 0xbaa000c02b003e 0x22c0cd80a90026 0x600089708027 0x167c4118d110281)) (q (w 0x566528b030d36 0x52402a84f50de5 0xbf200cc0070336 0x20a43d5401b8202) (w 0x340138bf6804b 0xc60808070804f 0x9a01cc2fd0245 0x264036403d809e))) (q (q (w 0x205c01e8cd31756 0x1eb43ed8d670016 0xfc000800d0fde 0x401b858c8017) (w 0x25c018853c807b 0x10741cf85690756 0xd4084877d0d72 0x24c18c831b01ce)) (q (w 0x243b081110112 0x9c02d8003000a 0x7c032803d0016 0x1600088ec8007) (w 0x124c18d80a3062d 0x234c05f85e90442 0x27420e839f0ad2 0x45402d80170cee)))) (q (q (q (w 0x7c0018027000a 0xcc00a89468013 0x1f643d28c2f0fce 0xfc000800d0fb6) (w 0x2e0048cd30006 0x359c40b8021103d 0x5600687ef0f5a 0x5fc3ff8569017d)) (q (w 0x1340564021900e 0x1f12018c49b181e 0xc401980bf0ad2 0xa6c08883b50072) (w 0x10740108677083a 0xc01f805b002a 0x9c005800919a6 0x1d8c4a0802f003e))) (q (q (w 0x1ffc36887288007 0xdc6ac4009900e 0x444008400b801a 0x49403a82550023) (w 0xdc4b840158392 0x98c039801a8043 0x2401187290e02 0x140138803100e)) (q (w 0x2600680210cc2 0x19dc04e85a111a5 0x20c03d894119a6 0x16402e82550afa) (w 0x14013801703a6 0x1c02001c0030042 0x1c0c2758cc705fa 0x19dc312809d10a2))))) (q (q (q (q (w 0x23c330811512e2 0x240108027001a 0x13ac0144005800a 0x27442883b50ad2) (w 0x1466986770c4a 0x3401086610012 0x7c00b80031282 0xe4b8802b0166)) (q (w 0x66c02c805b0ec5 0x400188ed001e 0x4c04080a6800b 0x17c03d815b00d6) (w 0xec00e861700a2 0x66c006812b05d6 0x400188ed0156 0x2272002c00f000a))) (q (q (w 0x15c03d80250c4a 0x17412a80830a5e 0xc476819b00b2 0x1401080170002) (w 0x32412a4009801e 0x40409a806314f2 0xe3400a800b0292 0x23b40cd8011006e)) (q (w 0x14001800f0002 0xdbc016400b8012 0x15b453c81f70442 0x40403d81d70136) (w 0x5c00380630032 0xc476819b00ba 0x1400580090002 0x7c4a0802f001e)))) (w 0x7d0166 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h39 h55 h59 h61 h93 h94 h95 h109 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2395568 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4060 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),(R u98 Z1942 98),Z3071⟩,⟨⟨(R u39 Z320 39),Z4162,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R Z1153 u31 31) u55 55),Z2207,Z3543⟩,⟨Z544,(R (R Z1364 u31 31) u59 59),(R u127 Z2427 127),Z3832⟩,⟨(R (R Z747 u31 31) u47 47),(R u94 Z1646 94),Z2695,Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,Z951,(R u39 Z2021 39),(R u63 (R u61 Z3138 61) 63)⟩,⟨Z384,Z1200,Z2233,Z3632⟩,⟨Z573,Z1401,Z2474,Z3898⟩,⟨Z780,(R u98 Z1735 98),(R Z2778 u62 62),Z3979⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4119,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),Z2064,Z3327⟩,⟨(R u65 Z441 65),Z1227,Z2265,Z3716⟩,⟨Z621,Z1430,(R u98 (R u82 Z2583 82) 98),Z3916⟩,⟨Z796,(R Z1795 u103 103),(R Z2855 u103 103),Z4010⟩⟩,⟨⟨⟨Z287,Z4137,Z287,Z287⟩,(R Z1070 u93 93),(R u98 Z2154 98),Z3460⟩,⟨Z512,(R Z1286 u93 93),Z2329,Z3773⟩,⟨(R (R Z669 u93 93) u109 109),(R (R Z1468 u30 30) u31 31),Z2643,Z3940⟩,⟨Z820,Z1852,Z2947,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z910 82),(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64)⟩,⟨Z332,(R Z1176 u95 95),Z2218,Z3577⟩,⟨Z548,Z1370,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z757,(R u34 (R u1 Z1666 1) 34),Z2700,(R Z3965 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4086,(R u65 Z129 65),(R u65 Z129 65)⟩,Z962,Z2051,(R u126 (R u94 Z3221 94) 126)⟩,⟨Z401,Z1212,Z2247,Z3639⟩,⟨Z598,Z1410,(R Z2486 u128 128),(R Z3902 u93 93)⟩,⟨Z784,(R u98 Z1740 98),(R u126 Z2787 126),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4124 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1010 82),Z2077,Z3337⟩,⟨(R u65 Z449 65),Z1232,Z2269,Z3724⟩,⟨Z626,Z1437,(R (R Z2615 u55 55) u59 59),Z3923⟩,⟨Z807,(R u34 Z1814 34),(R (R Z2883 u55 55) u64 64),Z4017⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4146,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R u98 Z2161 98),Z3465⟩,⟨Z519,(R u94 (R u82 Z1319 82) 94),Z2344,Z3789⟩,⟨Z701,(R u126 (R u94 Z1541 94) 126),Z2652,(R Z3945 u93 93)⟩,⟨Z825,Z1877,(R (R Z2960 u123 123) u125 125),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3117⟩,⟨(R Z348 u103 103),(R Z1181 u95 95),(R Z2222 u123 123),Z3613⟩,⟨Z555,(R (R Z1389 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨Z772,(R u98 (R u65 Z1692 65) 98),Z2733,Z3970⟩⟩,⟨⟨⟨Z172,Z4098,Z172,Z172⟩,Z967,Z2055,(R u127 Z3260 127)⟩,⟨Z405,Z1216,Z2254,Z3665⟩,⟨Z613,Z1421,Z2525,Z3907⟩,⟨Z788,(R u39 Z1751 39),(R u126 Z2799 126),Z3992⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4128 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,(R Z2112 u109 109),Z3375⟩,⟨Z460,Z1236,Z2275,Z3756⟩,⟨Z631,Z1441,Z2621,Z3929⟩,⟨Z811,(R u98 Z1829 98),Z2898,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4150,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2191 u47 47) u59 59),Z3493⟩,⟨Z529,(R u82 Z1328 82),(R u126 Z2369 126),Z3813⟩,⟨(R u94 Z713 94),(R u94 (R Z1547 u93 93) 94),Z2679,Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R Z2990 u62 62),(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,Z941,(R u39 Z2014 39),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z352 u103 103),Z1190,Z2228,Z3617⟩,⟨Z560,(R (R Z1393 u95 95) u123 123),Z2466,Z3881⟩,⟨(R Z776 u95 95),(R u34 (R Z1729 u2 2) 34),(R Z2750 u125 125),Z3974⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,(R u18 Z983 18),(R Z2059 u103 103),Z3319⟩,⟨(R u1 Z423 1),Z1223,Z2258,Z3684⟩,⟨Z617,Z1426,(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨Z792,(R u39 Z1765 39),(R u127 Z2841 127),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4133,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1052,(R u34 Z2128 34),Z3399⟩,⟨Z497,Z1264,(R u61 Z2286 61),Z3762⟩,⟨Z645,Z1446,Z2632,Z3934⟩,⟨Z815,(R u98 Z1839 98),(R Z2910 u128 128),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4156,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u94 (R u82 Z1120 82) 94),Z2197,Z3536⟩,⟨Z539,(R u82 Z1334 82),(R u126 Z2375 126),Z3828⟩,⟨Z719,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2690,Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),(R u126 Z2997 126),(R Z4056 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4061 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),(R u98 Z1944 98),Z3086⟩,⟨⟨Z328,Z4163,Z328,Z328⟩,(R (R Z1154 u31 31) u55 55),Z2209,Z3559⟩,⟨Z545,(R (R Z1366 u31 31) u59 59),(R (R Z2430 u103 103) u109 109),Z3848⟩,⟨(R (R Z748 u31 31) u47 47),Z1649,Z2696,Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z952,Z2025,(R u63 (R u61 Z3139 61) 63)⟩,⟨Z385,Z1202,Z2235,Z3633⟩,⟨Z574,Z1403,(R Z2482 u128 128),Z3899⟩,⟨Z781,(R u98 Z1736 98),(R u126 Z2781 126),Z3982⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1007 82),Z2065,Z3328⟩,⟨(R u65 Z443 65),Z1228,Z2266,Z3719⟩,⟨Z622,Z1432,(R u98 (R u82 Z2586 82) 98),Z3918⟩,⟨Z797,(R Z1798 u103 103),Z2859,Z4012⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,(R Z1074 u93 93),(R u98 Z2157 98),Z3462⟩,⟨Z513,(R u18 Z1290 18),Z2331,Z3774⟩,⟨Z671,(R u94 Z1538 94),(R Z2645 u123 123),Z3941⟩,⟨Z821,(R u39 Z1854 39),Z2948,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4066,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z912 82),Z1955,(R (R Z3094 u59 59) u64 64)⟩,⟨Z334,(R Z1177 u95 95),(R Z2219 u123 123),Z3578⟩,⟨Z550,Z1375,(R Z2457 u47 47),Z3861⟩,⟨Z765,(R u34 (R u1 Z1668 1) 34),Z2710,Z3966⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,Z963,Z2052,(R u126 (R u94 Z3222 94) 126)⟩,⟨Z402,Z1213,Z2250,Z3641⟩,⟨Z603,Z1412,(R Z2487 u128 128),Z3903⟩,⟨Z785,(R u98 Z1742 98),(R u126 Z2788 126),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4125 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1011 82),Z2089,Z3339⟩,⟨(R u65 Z450 65),Z1233,Z2270,Z3726⟩,⟨Z627,Z1438,(R (R Z2616 u55 55) u59 59),(R Z3924 u93 93)⟩,⟨Z808,(R u98 Z1826 98),(R (R Z2884 u55 55) u64 64),(R Z4018 u93 93)⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,(R u82 Z1103 82),(R u98 Z2163 98),Z3467⟩,⟨Z522,(R u82 Z1322 82),(R Z2354 u62 62),Z3791⟩,⟨(R u94 Z703 94),(R u126 (R u94 Z1542 94) 126),Z2655,Z3946⟩,⟨Z826,Z1888,(R (R Z2961 u123 123) u125 125),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z349 u103 103),Z1182,Z2223,Z3614⟩,⟨Z556,(R (R Z1390 u95 95) u123 123),Z2462,Z3866⟩,⟨(R Z773 u95 95),(R u98 (R u65 Z1694 65) 98),Z2745,(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z175,Z4099,Z175,Z175⟩,Z970,Z2056,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z408 1),Z1217,Z2255,Z3670⟩,⟨Z614,Z1423,Z2537,(R Z3908 u109 109)⟩,⟨Z789,(R u39 Z1752 39),Z2802,Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4129 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1025,Z2117,Z3378⟩,⟨Z471,Z1247,(R u61 Z2282 61),Z3758⟩,⟨Z632,Z1442,Z2624,(R Z3930 u109 109)⟩,⟨Z812,(R u98 Z1836 98),(R Z2906 u128 128),Z4025⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4153,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1114 82),(R (R Z2193 u47 47) u59 59),Z3495⟩,⟨Z531,(R u82 Z1329 82),Z2370,Z3817⟩,⟨Z715,Z1606,Z2680,(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R u126 Z2992 126),(R Z4052 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4075,(R u1 Z102 1),(R u1 Z102 1)⟩,Z948,(R u39 Z2016 39),(R u63 (R u61 Z3135 61) 63)⟩,⟨Z353,Z1191,Z2229,Z3618⟩,⟨Z564,Z1394,Z2468,Z3895⟩,⟨Z777,(R u98 Z1730 98),(R Z2751 u125 125),Z3975⟩⟩,⟨⟨⟨Z186,Z4116,Z186,Z186⟩,(R u82 Z997 82),(R Z2060 u103 103),Z3321⟩,⟨(R u65 Z434 65),Z1224,Z2259,Z3686⟩,⟨Z618,Z1427,(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨Z793,Z1780,(R u127 Z2843 127),Z3999⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4134,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1053,(R u98 Z2145 98),Z3424⟩,⟨Z498,Z1265,(R u61 Z2293 61),Z3763⟩,⟨Z646,(R u61 Z1465 61),Z2639,Z3935⟩,⟨Z816,(R u98 Z1840 98),(R Z2911 u128 128),Z4035⟩⟩,⟨⟨⟨Z317,Z4158,Z317,Z317⟩,Z1129,Z2200,Z3539⟩,⟨Z541,Z1341,(R Z2377 u109 109),Z3829⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),Z2691,Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R u126 Z2998 126),(R Z4057 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),(R u98 Z1948 98),Z3091⟩,⟨⟨Z329,Z4165,Z329,Z329⟩,(R (R Z1155 u31 31) u55 55),Z2214,Z3572⟩,⟨Z546,(R (R Z1367 u31 31) u59 59),Z2435,Z3854⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1657 u95 95) u128 128),Z2697,Z3962⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4083 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,Z960,Z2028,(R u63 (R u61 Z3140 61) 63)⟩,⟨Z396,Z1210,Z2240,Z3635⟩,⟨Z595,Z1404,(R Z2484 u128 128),Z3900⟩,⟨Z782,(R u98 Z1737 98),Z2782,Z3983⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4121,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1008 82),Z2068,Z3333⟩,⟨(R u65 Z446 65),Z1230,Z2267,Z3721⟩,⟨Z624,Z1433,(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨Z804,(R u34 Z1801 34),(R (R Z2880 u55 55) u64 64),Z4013⟩⟩,⟨⟨⟨Z289,Z4139,Z289,Z289⟩,(R u18 Z1077 18),(R u98 Z2158 98),Z3463⟩,⟨Z517,(R u18 Z1303 18),Z2333,Z3784⟩,⟨(R Z694 u30 30),(R u126 (R u94 Z1539 94) 126),(R Z2646 u123 123),Z3942⟩,⟨Z822,(R u39 Z1866 39),Z2958,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4068,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z914 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨Z340,(R Z1179 u95 95),(R Z2220 u123 123),Z3579⟩,⟨Z551,Z1381,(R (R Z2458 u47 47) u64 64),Z3862⟩,⟨Z768,(R u34 (R u1 Z1669 1) 34),(R u61 Z2720 61),Z3967⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,Z964,Z2053,(R u126 (R u94 Z3223 94) 126)⟩,⟨Z403,Z1214,Z2252,Z3661⟩,⟨Z605,Z1413,Z2488,Z3904⟩,⟨Z786,(R u98 (R Z1745 u66 66) 98),(R u126 Z2793 126),Z3987⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4126 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1012 82),Z2093,Z3341⟩,⟨(R u65 Z452 65),Z1234,Z2271,Z3729⟩,⟨Z628,Z1439,(R (R Z2619 u55 55) u59 59),Z3925⟩,⟨Z809,(R u98 Z1827 98),Z2891,Z4019⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4148,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u94 (R u82 Z1107 82) 94),Z2166,Z3488⟩,⟨Z524,(R u82 Z1323 82),(R u126 Z2367 126),Z3792⟩,⟨Z704,(R u126 (R u94 Z1545 94) 126),Z2665,Z3947⟩,⟨Z827,(R (R Z1900 u103 103) u109 109),(R (R Z2964 u123 123) u125 125),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4072,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z935,Z2011,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z350 u103 103),Z1184,Z2224,Z3615⟩,⟨Z557,(R Z1391 u123 123),Z2463,Z3868⟩,⟨(R Z774 u95 95),(R u98 (R u65 Z1695 65) 98),(R Z2747 u125 125),Z3972⟩⟩,⟨⟨⟨Z176,Z4100,Z176,Z176⟩,(R u18 Z973 18),Z2057,Z3317⟩,⟨(R u1 Z417 1),Z1218,Z2256,Z3680⟩,⟨Z615,Z1424,Z2538,Z3909⟩,⟨Z790,(R u39 Z1763 39),(R u127 Z2834 127),Z3996⟩⟩,⟨⟨⟨Z249,(R Z4130 u109 109),Z249,Z249⟩,Z1037,(R u34 Z2122 34),Z3395⟩,⟨Z486,Z1248,(R u61 Z2284 61),Z3760⟩,⟨Z633,Z1443,Z2627,Z3931⟩,⟨Z813,(R u98 Z1837 98),(R Z2907 u128 128),Z4027⟩⟩,⟨⟨⟨Z314,Z4154,Z314,Z314⟩,(R u82 Z1115 82),(R (R Z2195 u47 47) u59 59),Z3496⟩,⟨Z532,(R u94 (R u82 Z1331 82) 94),(R u126 Z2371 126),Z3823⟩,⟨(R u94 Z716 94),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2681,Z3952⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z2994,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,Z949,(R u39 Z2019 39),(R u63 (R u61 Z3136 61) 63)⟩,⟨Z377,Z1192,Z2230,Z3619⟩,⟨Z565,Z1395,Z2470,Z3896⟩,⟨Z778,(R u98 Z1731 98),(R Z2752 u125 125),Z3976⟩⟩,⟨⟨⟨Z187,Z4117,Z187,Z187⟩,(R u82 Z998 82),(R Z2061 u103 103),Z3324⟩,⟨(R u65 Z437 65),Z1225,Z2261,Z3688⟩,⟨Z619,Z1428,(R u34 (R u18 Z2561 18) 34),Z3914⟩,⟨Z794,Z1781,(R u127 Z2847 127),Z4000⟩⟩,⟨⟨⟨Z276,Z4135,Z276,Z276⟩,Z1059,(R u98 Z2148 98),Z3452⟩,⟨(R Z510 u66 66),Z1277,(R u61 Z2295 61),Z3764⟩,⟨(R (R Z667 u93 93) u109 109),(R u61 Z1466 61),(R Z2641 u123 123),Z3936⟩,⟨Z818,(R u98 Z1841 98),Z2912,Z4037⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4159,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1135,Z2201,Z3540⟩,⟨Z542,Z1349,(R u127 Z2414 127),Z3830⟩,⟨Z735,(R u94 Z1643 94),Z2692,Z3956⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),(R u126 Z3003 126),(R Z4058 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4063 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),(R u98 Z1949 98),(R (R Z3092 u59 59) u64 64)⟩,⟨Z331,Z1161,(R Z2217 u123 123),Z3575⟩,⟨Z547,Z1369,Z2450,Z3858⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2699,Z3964⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4084 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z961,Z2031,(R u126 Z3220 126)⟩,⟨Z400,Z1211,Z2242,Z3637⟩,⟨Z597,Z1407,(R Z2485 u128 128),Z3901⟩,⟨Z783,(R u98 Z1739 98),Z2783,Z3984⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4122,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1009 82),Z2076,Z3335⟩,⟨(R u65 Z447 65),Z1231,Z2268,Z3722⟩,⟨Z625,Z1436,Z2594,Z3921⟩,⟨Z805,(R u34 Z1813 34),(R (R Z2881 u55 55) u64 64),Z4014⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4144,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1082 18),(R u98 Z2160 98),Z3464⟩,⟨Z518,(R u82 Z1316 82),Z2342,Z3787⟩,⟨(R Z695 u30 30),(R u94 Z1540 94),Z2647,Z3944⟩,⟨Z823,(R u39 Z1867 39),(R (R Z2959 u123 123) u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4069 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R Z916 u66 66) 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3112⟩,⟨Z343,(R Z1180 u95 95),(R Z2221 u123 123),Z3591⟩,⟨Z554,(R Z1388 u95 95),(R (R Z2459 u47 47) u64 64),Z3863⟩,⟨(R Z771 u95 95),(R u98 (R u65 Z1689 65) 98),Z2727,Z3968⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4096,(R Z165 u2 2),(R Z165 u2 2)⟩,Z966,Z2054,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z404,Z1215,Z2253,Z3663⟩,⟨Z612,Z1414,Z2513,Z3905⟩,⟨Z787,Z1746,(R u126 Z2794 126),Z3988⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4127 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1021,Z2106,Z3353⟩,⟨Z455,Z1235,Z2273,Z3745⟩,⟨Z630,Z1440,(R (R Z2620 u55 55) u59 59),Z3927⟩,⟨Z810,(R u98 Z1828 98),Z2897,Z4021⟩⟩,⟨⟨⟨Z308,Z4149,Z308,Z308⟩,(R u82 Z1109 82),Z2170,Z3491⟩,⟨Z528,(R u94 (R u82 Z1325 82) 94),Z2368,Z3810⟩,⟨(R u94 Z705 94),(R u126 (R u94 Z1546 94) 126),Z2678,Z3948⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z2965,(R Z4050 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,Z937,(R u39 Z2013 39),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z351 u103 103),Z1187,Z2226,Z3616⟩,⟨Z558,(R (R Z1392 u95 95) u123 123),Z2465,Z3875⟩,⟨(R Z775 u95 95),(R u34 Z1723 34),(R Z2748 u125 125),Z3973⟩⟩,⟨⟨⟨Z184,(R Z4114 u109 109),Z184,Z184⟩,(R u18 Z981 18),(R Z2058 u103 103),Z3318⟩,⟨(R u1 Z421 1),Z1222,Z2257,Z3683⟩,⟨Z616,Z1425,(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨Z791,(R u39 Z1764 39),(R u127 Z2837 127),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z261,(R Z4131 u109 109),Z261,Z261⟩,Z1038,(R u34 Z2125 34),Z3397⟩,⟨Z488,Z1260,Z2285,Z3761⟩,⟨Z634,Z1445,Z2630,Z3933⟩,⟨Z814,(R u98 Z1838 98),(R Z2909 u128 128),Z4030⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4155,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u94 (R u82 Z1119 82) 94),(R (R Z2196 u47 47) u59 59),Z3500⟩,⟨Z536,(R u94 (R u82 Z1332 82) 94),(R u126 Z2374 126),Z3826⟩,⟨(R u94 Z717 94),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2682,Z3953⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1923 34),Z2995,(R (R Z4055 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,Z950,(R u39 Z2020 39),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z378,Z1197,Z2231,Z3620⟩,⟨Z569,Z1400,Z2472,Z3897⟩,⟨Z779,(R u98 Z1732 98),Z2753,Z3977⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4118,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z999 82),(R Z2062 u103 103),Z3325⟩,⟨(R u65 Z440 65),Z1226,Z2262,Z3706⟩,⟨Z620,Z1429,(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨Z795,(R Z1794 u103 103),(R u127 Z2850 127),Z4008⟩⟩,⟨⟨⟨Z282,Z4136,Z282,Z282⟩,Z1065,(R u98 Z2151 98),Z3458⟩,⟨(R Z511 u66 66),(R Z1282 u93 93),(R u61 Z2296 61),Z3765⟩,⟨(R (R Z668 u93 93) u109 109),(R u61 Z1467 61),(R Z2642 u123 123),Z3938⟩,⟨Z819,Z1850,Z2946,Z4039⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4160,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1151 u31 31) u55 55),Z2203,Z3542⟩,⟨Z543,(R (R Z1363 u31 31) u59 59),(R u127 Z2418 127),Z3831⟩,⟨(R Z746 u47 47),(R u94 Z1644 94),Z2693,Z3957⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),(R u126 Z3004 126),(R Z4059 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

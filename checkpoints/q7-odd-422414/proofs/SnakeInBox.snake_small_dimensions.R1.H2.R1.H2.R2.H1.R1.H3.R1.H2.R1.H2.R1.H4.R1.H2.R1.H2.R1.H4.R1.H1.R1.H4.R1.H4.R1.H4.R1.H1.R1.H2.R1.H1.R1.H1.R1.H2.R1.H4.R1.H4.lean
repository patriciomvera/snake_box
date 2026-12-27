import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 88521223381137) (lf 7181279307) (lf 129207784521898)) (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (lf 129205167038635) (lf 50033618231379) (lf 16980549813)) (node (node (lf 30238247673875) (lf 16108003440) (lf 30238247673875) (lf 30238247673875)) (lf 133603213598867) (lf 51133398278219) (lf 3162407)) (node (lf 102815008776339) (lf 139100906021045) (lf 12987084341976450695200) (lf 3514795))) (node (node (node (lf 9597689991) (lf 133051108442136) (lf 9597689991) (lf 9597689991)) (lf 1384611) (lf 7315497035) (lf 139104396091597)) (node (node (lf 86871016292486) (lf 138550679928886) (lf 86871016292486) (lf 86871016292486)) (lf 15906218155) (lf 120410953375891) (lf 139104127525053)) (node (lf 118207768879251) (lf 16443220149) (lf 1810525) (lf 3391803)) (node (lf 121506840682651) (lf 8657543217) (lf 893029) (lf 3457387))) (node (node (node (lf 900812294115631238) (lf 133051376877596) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628540137479) (lf 5436432455) (lf 132506789224625)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 2007253) (lf 3195139)) (node (lf 10805780631) (lf 434201) (lf 123709890977997) (lf 3375433)) (node (lf 10551960966121102983182) (lf 1630279) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 11476885643) (lf 138549069316126) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 7583965201) (lf 133605898215603)) (node (node (lf 14161207443) (lf 128657491050586) (lf 14161207443) (lf 14161207443)) (lf 32439284441139) (lf 14430150809) (lf 3293467)) (node (lf 50029859659787) (lf 12550758555) (lf 8265136760400524181660) (lf 3490135)) (node (lf 6509830175) (lf 5436416071) (lf 8855486620552901755048) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 725166411895472272) (lf 99740291233316286277107722) (lf 68726792478765)) (node (node (lf 139279) (lf 16912769148) (lf 139279) (lf 139279)) (lf 1053944578930204834) (lf 63228026216531) (lf 1999080)) (node (node (lf 47830836387863) (lf 16913309820) (lf 47830836387863) (lf 47830836387863)) (lf 8929061900174174208146) (lf 12765570287955625001034) (lf 3359023)) (node (lf 120409073901723) (lf 139100905971869) (lf 123709823778976) (lf 3342691))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 7315496973) (lf 8855504637150434525356)) (node (node (lf 44533509529617) (lf 123157785346106) (lf 44533509529617) (lf 44533509529617)) (lf 12684992653) (lf 981902380739747986) (lf 139104060407996)) (node (lf 100615582834823) (lf 3691405351) (lf 53332555816989) (lf 3350935)) (node (lf 121506572230797) (lf 614467) (lf 1941733) (lf 3244397))) (node (node (node (lf 1812062219) (lf 100066161770526) (lf 1812062219) (lf 1812062219)) (lf 127005875298439) (lf 1504253957957566534) (lf 132506722107568)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 925745) (lf 1761367) (lf 3326211)) (node (lf 720660063086346376) (lf 33539064422427) (lf 121510733455517) (lf 3408207)) (node (lf 10671579287) (lf 6912925767) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 15944059559947) (lf 12483584058) (lf 15944059559947) (lf 15944059559947)) (lf 15637749897) (lf 62128917192721) (lf 1099011914909499570)) (node (node (lf 7748434236364146507923) (lf 15033213024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32439284424723) (lf 1761481) (lf 3359007)) (node (lf 85231410240267290920763402) (lf 4094124077) (lf 6510338135) (lf 3440987)) (node (lf 53328528777233) (lf 14027399367) (lf 1630362445917470794) (lf 86871082516496)))) (node (node (node (node (lf 89070240874630) (lf 117657945423896) (lf 89070240874630) (lf 89070240874630)) (lf 352291) (lf 129207314768011) (lf 110016824868412175078228012)) (node (node (lf 2080497671) (lf 119858981978166) (lf 2080497671) (lf 2080497671)) (lf 3288703019) (lf 102157552558725185994768402) (lf 68727329235005)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 4094074931) (lf 121510733439179) (lf 3506479)) (node (lf 8043618171440365453450) (lf 1135011022027194524) (lf 106994141352965631956762658) (lf 3457383))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 1876149) (lf 13758980237) (lf 62129722695729)) (node (node (lf 114908697059469) (lf 128655343566906) (lf 114908697059469) (lf 114908697059469)) (lf 3288686631) (lf 6241820755) (lf 8658067569)) (node (lf 118209782145159) (lf 1396146124410372118) (lf 68725987057749) (lf 3506497)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 3375473))) (node (node (node (lf 5033385995) (lf 119857371365406) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 1712209) (lf 63228563054643)) (node (node (lf 3422773267) (lf 128657222615126) (lf 3422773267) (lf 3422773267)) (lf 7583703057) (lf 1540282755446259734) (lf 3514795)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 139103322218709) (lf 3539279)) (node (lf 18144022470673) (lf 127008023060679) (lf 16175145191) (lf 3375485))) (node (node (node (lf 95117487743115) (lf 14631067738) (lf 95117487743115) (lf 95117487743115)) (lf 7181017131) (lf 132506252353737) (lf 13724904574675183108148)) (node (node (lf 86321931657363) (lf 131956428636256) (lf 86321931657363) (lf 86321931657363)) (lf 92484965266054652776169490) (lf 15101239449) (lf 3490079)) (node (lf 87421711769739) (lf 68723570860077) (lf 778331) (lf 3244381)) (node (lf 6509830169) (lf 1712329) (lf 130307900334283) (lf 117657408552976)))) (node (node (node (node (lf 4764852231) (lf 15369175064) (lf 4764852231) (lf 4764852231)) (lf 1400995) (lf 128657491845258) (lf 132507057873069)) (node (node (lf 87420906365063) (lf 126456051843126) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 118211795902611) (lf 14020102025498287898684)) (node (node (lf 47832446984199) (lf 133057014022256) (lf 47832446984199) (lf 47832446984199)) (lf 12685058227) (lf 120960977617050) (lf 3326259)) (node (lf 85837127663781805736280084) (lf 12483739806) (lf 1089997568963535010) (lf 3342697))) (node (node (node (lf 92918464454791) (lf 15369207836) (lf 92918464454791) (lf 92918464454791)) (lf 6912548903) (lf 15906611405) (lf 13577380161131920359472)) (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (lf 166029477363750) (lf 14832804051) (lf 1056881)) (node (lf 1677910037) (lf 100617260679318) (lf 68725987057693) (lf 3227973)) (node (lf 1302559) (lf 1745101) (lf 128108608643271) (lf 3506545))) (node (node (node (lf 13624254603) (lf 126454441230366) (lf 13624254603) (lf 13624254603)) (lf 401449) (lf 7583965257) (lf 1666395090623021106)) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (lf 131953275011240) (lf 14430036119) (lf 3457297)) (node (lf 50031738724379) (lf 12685107355) (lf 139103322218653) (lf 3359063)) (node (lf 2214846489) (lf 126458200129735) (lf 15638257833) (lf 3383707))) (node (node (node (lf 112711552868493) (lf 15436374118) (lf 112711552868493) (lf 112711552868493)) (lf 7181000715) (lf 1080987069898653896) (lf 16443662517)) (node (node (lf 117108525703317) (lf 15436914790) (lf 117108525703317) (lf 117108525703317)) (lf 133603213615283) (lf 1843353) (lf 3227941)) (node (lf 120407060603027) (lf 8389107757) (lf 778271) (lf 3408225)) (node (lf 123705863954589) (lf 1646729) (lf 129758144512170) (lf 126453501706256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 85772107743256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863938201) (lf 7181393995) (lf 1941613)) (node (node (lf 1140973575) (lf 16241279011) (lf 1140973575) (lf 1140973575)) (lf 129204227498123) (lf 63227757764691) (lf 139104664330421)) (node (node (lf 47830433718291) (lf 16241279077) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 51133398278171) (lf 3211559)) (node (lf 120407194820755) (lf 103916399599773) (lf 106390194929471084095471648) (lf 3539297))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 6241787981) (lf 139104396091565)) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 133605092909203) (lf 139104597410012)) (node (lf 87421443301511) (lf 16443154581) (lf 53332555817045) (lf 3506491)) (node (lf 86322065875085) (lf 401441) (lf 958565) (lf 3506539))) (node (node (node (lf 900812294652502150) (lf 138548935098396) (lf 900812294652502150) (lf 900812294652502150)) (lf 88859811120682653817520134) (lf 5436432399) (lf 132506990739664)) (node (node (lf 7674638256168252850316) (lf 16241279043) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 401453) (lf 1745045) (lf 3227907)) (node (lf 10268893321) (lf 335897) (lf 139103322218715) (lf 3244363)) (node (lf 10551960966121102950414) (lf 5839069255) (lf 127558852591782) (lf 3277173))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 62128917192781) (lf 134156727894226)) (node (node (lf 12013756563) (lf 131956025983066) (lf 12013756563) (lf 12013756563)) (lf 63225610018867) (lf 15101255881) (lf 3375389)) (node (lf 50031738740763) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3539287)) (node (lf 2214830105) (lf 7047028807) (lf 1925227) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (lf 1008894837821505688) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 2080497675) (lf 102266795671606) (lf 2080497675) (lf 2080497675)) (lf 1053936882281627786) (lf 50033618214931) (lf 2072701)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (lf 8929061901273685835922) (lf 12765570287955625000986) (lf 3408175)) (node (lf 120409073868947) (lf 139100905906333) (lf 1859683) (lf 3359079))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 1876137) (lf 14027432139) (lf 9298226494919463764140)) (node (node (lf 82209907429036952849072136) (lf 12483076154) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 1089988771796639890) (lf 1139544861982818492)) (node (lf 118208171532435) (lf 3691405335) (lf 68725718605909) (lf 3375425)) (node (lf 103914654638221) (lf 680003) (lf 2007269) (lf 3309933))) (node (node (node (lf 2885804043) (lf 102265185058846) (lf 2885804043) (lf 2885804043)) (lf 819747502366670982) (lf 1504253957957566478) (lf 1085497268139327664)) (node (node (lf 1812127763) (lf 14362124374) (lf 1812127763) (lf 1812127763)) (lf 7583703057) (lf 47834326425623) (lf 3350935)) (node (lf 1269787) (lf 32439015923739) (lf 139103053766861) (lf 3440975)) (node (lf 720663361889681550) (lf 5839052807) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 1044931881915957384) (lf 132506252353741) (lf 133605831098546)) (node (node (lf 29139004497941) (lf 15369764960) (lf 29139004497941) (lf 29139004497941)) (lf 63225878470707) (lf 14430052505) (lf 3408159)) (node (lf 85232590831888008332066826) (lf 4094124061) (lf 794719) (lf 3473755)) (node (lf 6509830173) (lf 1646791) (lf 1630362445917470762) (lf 100065222246416)))) (node (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (lf 417827) (lf 128657491853515) (lf 110016824881924623227781164)) (node (node (lf 122887) (lf 123157516910646) (lf 122887) (lf 122887)) (lf 4094009387) (lf 102158438020455122562727954) (lf 14020102025498824900700)) (node (node (lf 30238650327047) (lf 131957099724906) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 120410684874907) (lf 3522863)) (node (lf 8043618172539877081226) (lf 1532087) (lf 106994141370980030466244642) (lf 3506535))) (node (node (node (lf 7305658333200028598407) (lf 119857237147676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631073954) (lf 14832771277) (lf 13577380161132188991568)) (node (node (lf 97316511015049) (lf 131953878499386) (lf 97316511015049) (lf 97316511015049)) (lf 3288686607) (lf 7852433491) (lf 8658067553)) (node (lf 7895918115861830975622) (lf 12282388647) (lf 53332555767837) (lf 3522881)) (node (lf 8117414157133615939724) (lf 1679561) (lf 1612345848116297766) (lf 3408241))) (node (node (node (lf 9597722763) (lf 123155906297886) (lf 9597722763) (lf 9597722763)) (lf 3288670247) (lf 6510223437) (lf 1666395641519816786)) (node (node (lf 5570256915) (lf 131955757547606) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3547567)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 123709890928797) (lf 3162451)) (node (lf 2214846493) (lf 118210990497927) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 112709673787531) (lf 15033172003) (lf 112709673787531) (lf 112709673787531)) (lf 58827831877675) (lf 123709085524113) (lf 13724936101521842143284)) (node (node (lf 99516339626131) (lf 133055940280416) (lf 99516339626131) (lf 99516339626131)) (lf 92487031301390908245950482) (lf 1745049) (lf 3522847)) (node (lf 102815008792731) (lf 68723570860061) (lf 6376087583) (lf 3342685)) (node (lf 6509830161) (lf 15638077641) (lf 130307900137643) (lf 119856431841296)))) (node (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 1679437) (lf 139104127639757)) (node (node (lf 79174434898054) (lf 128655075131446) (lf 79174434898054) (lf 79174434898054)) (lf 7315365933) (lf 133605361361107) (lf 139104664527069)) (node (node (lf 84023517546404981246148614) (lf 138554572243056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12148170901) (lf 120960977551514) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 499761) (lf 1089999767986790562) (lf 3359083))) (node (node (node (lf 92919001325703) (lf 126454307012636) (lf 92919001325703) (lf 92919001325703)) (lf 3691307015) (lf 14832738445) (lf 132507057856721)) (node (node (lf 114910844690577) (lf 15033172035) (lf 114910844690577) (lf 114910844690577)) (lf 166029477363726) (lf 16443416787) (lf 1056865)) (node (lf 1677893641) (lf 450613) (lf 105180088500219139439820828) (lf 3260741)) (node (lf 18144022454295) (lf 1876173) (lf 128108608643239) (lf 3539313))) (node (node (node (lf 10403045515) (lf 128653464518686) (lf 10403045515) (lf 10403045515)) (lf 7046832169) (lf 5436416017) (lf 134706483716307)) (node (node (lf 14161191059) (lf 14630559834) (lf 14161191059) (lf 14161191059)) (lf 131953275011216) (lf 118211594469526) (lf 3211543)) (node (lf 32437673615379) (lf 103916399648939) (lf 139103053717661) (lf 3408215)) (node (lf 53328528793625) (lf 117661167575174) (lf 16175145161) (lf 3408255))) (node (node (node (lf 112711552966797) (lf 15704342563) (lf 112711552966797) (lf 112711552966797)) (lf 58827831861259) (lf 1008921229187940496) (lf 139104664576213)) (node (node (lf 954862087250813074) (lf 15704342629) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602810945683) (lf 1646745) (lf 3260709)) (node (lf 102814874558603) (lf 8389107741) (lf 1843297) (lf 3440993)) (node (lf 88521357598865) (lf 15638012041) (lf 1062978719843958954) (lf 128652524994576))))) (node (node (node (node (node (lf 1138823) (lf 86871619387416) (lf 1138823) (lf 1138823)) (lf 123705863938193) (lf 6107521035) (lf 68727060930667)) (node (node (lf 2080514063) (lf 16241680498) (lf 2080514063) (lf 2080514063)) (lf 129205167022219) (lf 63228026200147) (lf 9298262528114529304756)) (node (node (lf 17044108140551) (lf 16242221170) (lf 17044108140551) (lf 17044108140551)) (lf 8929061901273753084066) (lf 51133398212635) (lf 3162411)) (node (lf 102815008776331) (lf 139100906021037) (lf 12987084341976450596896) (lf 3162467))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 1482915) (lf 7315529805) (lf 132507057627309)) (node (node (lf 44532435656719) (lf 117660227125306) (lf 44532435656719) (lf 44532435656719)) (lf 11879686285) (lf 133605361344659) (lf 139104597409980)) (node (lf 100615985504407) (lf 1098981675319574676) (lf 53332555817037) (lf 3522875)) (node (lf 103914386186389) (lf 1441222253529661472) (lf 1876195) (lf 3539307))) (node (node (node (lf 900812294652559497) (lf 10603487262) (lf 900812294652559497) (lf 900812294652559497)) (lf 100616656707719) (lf 5436399631) (lf 132506990739632)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 401449) (lf 16443482325) (lf 3260675)) (node (lf 10805780629) (lf 1531963) (lf 123709890977949) (lf 3342667)) (node (lf 10551960965571011592206) (lf 6912811079) (lf 127008761233574) (lf 3309941))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 11879653513) (lf 62128917192777) (lf 134156727894194)) (node (node (lf 14161240211) (lf 133055537627226) (lf 14161240211) (lf 14161240211)) (lf 63225878454323) (lf 1843415) (lf 3391773)) (node (lf 50031738707987) (lf 1548349) (lf 9298167940976408625308) (lf 3359067)) (node (lf 53328528777241) (lf 7047094345) (lf 59930564976683) (lf 83572547584016)))) (node (node (node (node (lf 1335435) (lf 102264782405656) (lf 1335435) (lf 1335435)) (lf 1008894837821472912) (lf 120410282221707) (lf 68727060930605)) (node (node (lf 2080497675) (lf 12214362166) (lf 2080497675) (lf 2080497675)) (lf 1053944578863022218) (lf 63227757748243) (lf 68727329366109)) (node (node (lf 30238650327059) (lf 131956831289446) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 12765570287955624935450) (lf 3440943)) (node (lf 120409073868939) (lf 851282596235411612) (lf 63229100089443) (lf 3408231))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 14832738507) (lf 9298240007367613317292)) (node (node (lf 79724190736521) (lf 15369453626) (lf 79724190736521) (lf 79724190736521)) (lf 15906218125) (lf 1089990970819895442) (lf 1139544861982818492)) (node (lf 118209782145171) (lf 3691307031) (lf 51133398294557) (lf 3408193)) (node (lf 6936696433977169445004) (lf 811075) (lf 1892455) (lf 3342701))) (node (node (node (lf 5033287691) (lf 10603749406) (lf 5033287691) (lf 5033287691)) (lf 1035927981128999074) (lf 1504253957957533710) (lf 1990771)) (node (node (lf 3422740499) (lf 15369683030) (lf 3422740499) (lf 3422740499)) (lf 7583703085) (lf 1540282755446358086) (lf 3449251)) (node (lf 17044376608787) (lf 1414163272303001642) (lf 121510733389981) (lf 3457359)) (node (lf 1318945) (lf 6912794631) (lf 13282128667113555558440) (lf 3187075))) (node (node (node (lf 9887797121270329483274) (lf 14362632278) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1400875) (lf 123709085556881) (lf 2007157)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 63225610002451) (lf 1761433) (lf 3440927)) (node (lf 85232590957988797898440714) (lf 8389107771) (lf 6510338079) (lf 3490139)) (node (lf 2214797329) (lf 15638012103) (lf 1630362445917274154) (lf 102264245534736)))) (node (node (node (node (lf 1543626759) (lf 123155503644696) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 119860459298954) (lf 139104396091627)) (node (node (lf 253967) (lf 12214640694) (lf 253967) (lf 253967)) (lf 7315234859) (lf 120410953392339) (lf 14020102025498824900668)) (node (node (lf 47830836371463) (lf 133056611369066) (lf 47830836371463) (lf 47830836371463)) (lf 499765) (lf 120960977617098) (lf 3162419)) (node (lf 1286173) (lf 1532063) (lf 133606435250403) (lf 3178857))) (node (node (node (lf 13745036271623) (lf 123155772080156) (lf 13745036271623) (lf 13745036271623)) (lf 1368103) (lf 15906513101) (lf 13577380161132188991536)) (node (node (lf 114908697059465) (lf 133053390143546) (lf 114908697059465) (lf 114908697059465)) (lf 3288653839) (lf 7852499029) (lf 1056893)) (node (lf 7896026202252887867526) (lf 12282388631) (lf 68725987057741) (lf 3547567)) (node (lf 8117414155484147122316) (lf 1745097) (lf 1612345848116068390) (lf 3457393))) (node (node (node (lf 10403029131) (lf 10604027934) (lf 10403029131) (lf 10403029131)) (lf 335911) (lf 7583965261) (lf 1666395641519816754)) (node (node (lf 5570453523) (lf 133055269191766) (lf 5570453523) (lf 5570453523)) (lf 132503030800529) (lf 14430134471) (lf 3383707)) (node (lf 32437539397651) (lf 12685107379) (lf 139103322218701) (lf 3277139)) (node (lf 53328528793629) (lf 127007083520135) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 15033720928) (lf 95118293082253) (lf 95118293082253)) (lf 3959775243) (lf 132505178546321) (lf 16980549875)) (node (node (lf 117108525670547) (lf 138553498501216) (lf 117108525670547) (lf 117108525670547)) (lf 100617462112403) (lf 1843401) (lf 3178789)) (node (lf 120407194837147) (lf 4094074909) (lf 778327) (lf 3318163)) (node (lf 88521357631641) (lf 14027399305) (lf 129207851638955) (lf 123154966773776)))) (node (node (node (node (lf 4764917767) (lf 128653061865496) (lf 4764917767) (lf 4764917767)) (lf 1859747) (lf 5436448843) (lf 139104127639725)) (node (node (lf 86871083442314) (lf 131953610063926) (lf 86871083442314) (lf 86871083442314)) (lf 11879686315) (lf 120410819158163) (lf 139104664527037)) (node (node (lf 87421443301523) (lf 138554706460786) (lf 87421443301523) (lf 87421443301523)) (lf 16443154611) (lf 990912328639266970) (lf 3522871)) (node (lf 85837127663781805736230924) (lf 499745) (lf 827491) (lf 3391851))) (node (node (node (lf 92919001391241) (lf 128653330300956) (lf 92919001391241) (lf 92919001391241)) (lf 6912663591) (lf 15906480269) (lf 132507057856689)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 166029477330958) (lf 14295916693) (lf 3162371)) (node (lf 84122774184073) (lf 450601) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 17044242358287) (lf 1876181) (lf 127558852821190) (lf 3391859))) (node (node (node (lf 11476787339) (lf 131951999451166) (lf 11476787339) (lf 11476787339)) (lf 860201) (lf 7584096337) (lf 134706483716275)) (node (node (lf 10403111059) (lf 15369715802) (lf 10403111059) (lf 10403111059)) (lf 131953274978448) (lf 15101255893) (lf 3162395)) (node (lf 50029859659795) (lf 12550824107) (lf 139103053652125) (lf 3424599)) (node (lf 2214846481) (lf 126457260597382) (lf 16175145129) (lf 3441023))) (node (node (node (lf 774704907479523466) (lf 15704809578) (lf 774704907479523466) (lf 774704907479523466)) (lf 90068884532266470469812234) (lf 1080978823225868432) (lf 139104664576181)) (node (node (lf 1237015) (lf 15705350250) (lf 1237015) (lf 1237015)) (lf 133603213631667) (lf 1008923978503880856) (lf 3309861)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 53332555735073) (lf 3473761)) (node (lf 123705863954585) (lf 1663051) (lf 129758144315562) (lf 131951059927056))))) (node (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 7181262859) (lf 62129722712109)) (node (node (lf 2080514063) (lf 16912449571) (lf 2080514063) (lf 2080514063)) (lf 837764100167843978) (lf 63227623530515) (lf 2007273)) (node (node (lf 30238650343447) (lf 16912449637) (lf 30238650343447) (lf 30238650343447)) (lf 8929043885775664726162) (lf 50033349713947) (lf 3309867)) (node (lf 120407194820747) (lf 139100906021021) (lf 15101305041) (lf 3309923))) (node (node (node (lf 10134610055) (lf 10469269532) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 7315628109) (lf 139104127393965)) (node (node (lf 44533509398543) (lf 119859250413626) (lf 44533509398543) (lf 44533509398543)) (lf 15906250925) (lf 1089990970954121427) (lf 139104597278908)) (node (lf 118208171548823) (lf 1499191) (lf 68725987057755) (lf 3277117)) (node (lf 121506572230805) (lf 581699) (lf 1908965) (lf 3178861))) (node (node (node (lf 1138699) (lf 10940039198) (lf 1138699) (lf 1138699)) (lf 127005875314855) (lf 5033746447) (lf 132506990543024)) (node (node (lf 7674638256168252833928) (lf 119861129461846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 401425) (lf 14832803989) (lf 3293443)) (node (lf 10268876937) (lf 33539064487979) (lf 139103053766869) (lf 3359055)) (node (lf 10805829787) (lf 56630687899719) (lf 1908841) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 12482723875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637815465) (lf 53331750363153) (lf 134156727763122)) (node (node (lf 14161436819) (lf 138553095848026) (lf 14161436819) (lf 14161436819)) (lf 63225475784723) (lf 15101255833) (lf 3490077)) (node (lf 50031738707979) (lf 4094124085) (lf 6510338139) (lf 3391835)) (node (lf 2214830097) (lf 12101532530700077023240) (lf 58830516477995) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (lf 319523) (lf 129206375243915) (lf 110016382146554406048989228)) (node (node (lf 122891) (lf 117659958689846) (lf 122891) (lf 122891)) (lf 1417261) (lf 63228026183699) (lf 68727329366077)) (node (node (lf 47830836371475) (lf 133056342933606) (lf 47830836371475) (lf 47830836371475)) (lf 434227) (lf 12765570287405265141786) (lf 3457327)) (node (lf 6862900449933387776138) (lf 1135011022429913260) (lf 106993846205060452603936802) (lf 3424615))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 1876141) (lf 15906480331) (lf 1974385)) (node (node (lf 97316511015053) (lf 126456320278586) (lf 97316511015053) (lf 97316511015053)) (lf 8707709976289488486540) (lf 1744981) (lf 25636634718)) (node (lf 118208171532423) (lf 30239992635415) (lf 68725718605853) (lf 3473729)) (node (lf 8117288054694580748428) (lf 827477) (lf 57731273252903) (lf 3285391))) (node (node (node (lf 2885902347) (lf 117658348077086) (lf 2885902347) (lf 2885902347)) (lf 1035920284480454790) (lf 1504253957554880526) (lf 64329148424243)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 7583703081) (lf 1540282755446358038) (lf 3482023)) (node (lf 17044376608779) (lf 1414163272303001626) (lf 139103053766813) (lf 3490127)) (node (lf 18144022470681) (lf 56630687883271) (lf 13282160193960214593576) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 14630469667) (lf 86321394720907) (lf 86321394720907)) (lf 3959791659) (lf 132505178579089) (lf 68727329415221)) (node (node (lf 46732801187861) (lf 128657893703776) (lf 46732801187861) (lf 46732801187861)) (lf 63225878437907) (lf 1843413) (lf 3473695)) (node (lf 87421711769747) (lf 68723570860085) (lf 6376087639) (lf 3539291)) (node (lf 53328528744465) (lf 13490512009) (lf 1630361895557480490) (lf 9664225296)))) (node (node (node (node (lf 2617368583) (lf 10201374744) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 128656552321162) (lf 132507057873101)) (node (node (lf 87420906365067) (lf 15369420854) (lf 87420906365067) (lf 87420906365067)) (lf 4094042157) (lf 133605092925651) (lf 14020102025498824769596)) (node (node (lf 47832447049751) (lf 138554169589866) (lf 47832447049751) (lf 47832447049751)) (lf 958517) (lf 990912328639266970) (lf 3277107)) (node (lf 85835946946058649289785356) (lf 1499295) (lf 1053968771944571042) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 10469810204) (lf 84122371432583) (lf 84122371432583)) (lf 3691323431) (lf 14027432077) (lf 13577380161132188794928)) (node (node (lf 97317584773261) (lf 138550948364346) (lf 97317584773261) (lf 97317584773261)) (lf 2886000655) (lf 1745107) (lf 8657969249)) (node (lf 7896026205551422750854) (lf 12282290327) (lf 53332555702301) (lf 3178821)) (node (lf 8117414157133615890572) (lf 1876169) (lf 1612345298024710182) (lf 3482023))) (node (node (node (lf 11476770955) (lf 15369224222) (lf 11476770955) (lf 11476770955)) (lf 7046766631) (lf 6510223433) (lf 1666395641519685682)) (node (node (lf 10403094675) (lf 138552827412566) (lf 10403094675) (lf 10403094675)) (lf 97318323159184) (lf 14430134423) (lf 3178765)) (node (lf 32437539397643) (lf 12685107371) (lf 123709890863261) (lf 3293523)) (node (lf 18144022437905) (lf 127008023044231) (lf 15638257865) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 7181131819) (lf 132506252353681) (lf 16443662549)) (node (node (lf 99516339658901) (lf 15435874405) (lf 99516339658901) (lf 99516339658901)) (lf 133602945179827) (lf 15101141145) (lf 3195173)) (node (lf 102814874558611) (lf 8389107765) (lf 6376054815) (lf 3375457)) (node (lf 88521357631633) (lf 1908937) (lf 129758144512202) (lf 15369109520)))) (node (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 10773348927599370633250) (lf 6241755211) (lf 130307900154029)) (node (node (lf 86871083442310) (lf 133053121708086) (lf 86871083442310) (lf 86871083442310)) (lf 12684992683) (lf 133605361377491) (lf 139104664395965)) (node (lf 100615582834835) (lf 12685058197) (lf 120410617757850) (lf 3359035)) (node (lf 88521223397517) (lf 4094042145) (lf 860261) (lf 3441003))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 6912532487) (lf 8707854109071898132620) (lf 132507057660081)) (node (node (lf 7674566190327676371080) (lf 15704342595) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 166029074677774) (lf 1810645) (lf 3187075)) (node (lf 10268893333) (lf 450585) (lf 123709890978005) (lf 3342661)) (node (lf 10551960966121102983190) (lf 125358554317000) (lf 127558852821158) (lf 3424627))) (node (node (node (lf 13624270987) (lf 133051511095326) (lf 13624270987) (lf 13624270987)) (lf 11879653543) (lf 6510223377) (lf 134706483585203)) (node (node (lf 12013723795) (lf 126458467762266) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 1761493) (lf 3244315)) (node (lf 32437673615371) (lf 12550824091) (lf 9298167940976811344076) (lf 3473751)) (node (lf 53328528793617) (lf 1646665) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 102815948431499) (lf 1728595) (lf 16980549845)) (node (node (lf 17044108140563) (lf 16107044965) (lf 17044108140563) (lf 17044108140563)) (lf 133602945163411) (lf 1794139) (lf 3326245)) (node (lf 120409073885339) (lf 103916399665309) (lf 12987084341976450695248) (lf 3490145)) (node (lf 123705863954577) (lf 6107537483) (lf 1062978719843958954) (lf 133050571571216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112248fc5a10c21 0x16c2490c45d0ad6 0x16ca491c3a7075a 0xefa492c20f042a) (w 0x1f643c5492787e2 0x1f64374478b8e56 0x1c32495c72b1253 0x1f64395492d8f96)) (q (w 0x24c60b181be925f 0x1bb2399c6d30e65 0x22a2499c78f0f96 0x16542de493582c6) (w 0x24e627583be926f 0x161249dc7d90e11 0x1dda49ec1e10ada 0x25060e1893f9252))) (q (q (w 0x250e36a87d70d5d 0x1abc3bb87d90fad 0x1c7a4a3c585128b 0x25263bb871f8fb2) (w 0x16dc3c8c6cf0f21 0x1c2649787089297 0x1bca4a6c42b124d 0x1f243d4494f8da6)) (q (w 0xae2308c6110df2 0x14a441f4951847a 0x1f84357495391c6 0x1abc36987e292ab) (w 0x1edc37746f38de6 0xdac41f49578e1e 0x256e0b181c092b3 0x9dc15d495d83c2)))) (q (q (q (w 0x1fd24b0c84b12bf 0x424b1c1e103ba 0x1c524b2c21b0602 0x87c17986f50f9a) (w 0x259e4ab81c08e2b 0x25a614f82a10d49 0x25324b5c6150c85 0x146c28c8589096e)) (q (w 0x1dc43e4873892db 0x199a29dc53b0762 0x1f543bc496f8cea 0x21b400849718fa6) (w 0x25d636a87d092e7 0x1cc44bbc7810efd 0x1d324bdc58312f3 0x1aec429474d8f6e))) (q (q (w 0x1d3e3c0874e92fb 0x1b3438d497f8e22 0x1ba64ba86e88d9b 0x1cb24bac93f0b05) (w 0x1d924c0c7d30faa 0x26163bb89838fb2 0x1c824c3c6d10e45 0x262e37589898faa)) (q (w 0x22a24c3c9870ed9 0x1ad447a498d8d76 0x1aec46c498f8d76 0x21c643880109323) (w 0x424c9c9830fa1 0x21d400849959112 0x21a6434801090eb 0x1bfc1d886cb0e7d))))) (q (q (q (q (w 0x1f763ee86ae932f 0x26662aa8551077d 0xe9249cc4e11271 0x15d4463497992f2) (w 0x1b3c387499b8ae2 0x267e39782bd133b 0x16a42d5838d0d49 0x23224d0c22f0462)) (q (w 0x213a4d1c56b0aea 0xd3a4d2c5790aea 0x16ac35149a785be 0x14544a689a98b52) (w 0x1d724d5c5430b12 0x1bb6376875d8f96 0x1f643ac49ad89a2 0x219643280108eb3))) (q (q (w 0x1abc38787b70fbd 0x1c4a4d7c2bd0e1f 0x26c615e87138da6 0x1d743a549b38ec6) (w 0x26de2a583be936b 0x1f4a3acc7590eed 0x1b4437849b98faa 0x233443682328da3)) (q (w 0x21b639b83b08de3 0x26ee2d485ab0d49 0x222648488890465 0x1b2e10f86cb0dfd) (w 0x87a37fc3951115 0x19d433246118c22 0x26fe2ca85f8937b 0x1d1a4cfc99f0749)))) (q (q (q (w 0x27063bb87478fb2 0x1d9a4e1c4711331 0x271e3ad89c58faa 0x272648885d11235) (w 0x233a4e5c74d0ddd 0x191a4e6c8d30ba2 0x1e443af49cf8c42 0x1c6e496871a93a3)) (q (w 0x1d2a496c9ad0385 0x122446f474b8f96 0xdb41b5884293a7 0xe9449787d693ab) (w 0x275e1bd892f8d5e 0x2766457836b1075 0x276e420836b1169 0x217c4eec58d10b5))) (q (q (w 0x27862c688ee93bf 0x198a4f1c54d035d 0x70a4f2c5a50b56 0x6d24f3c2bd12ae) (w 0x190a4f4c55d0716 0x85c12749eb8c4a 0x97c1318648849f 0x21640a8883a93db)) (q (w 0x1e043f049ef915e 0x27c637981c28fc3 0x27ce2d385ab0d11 0xfc44fac3f70c91) (w 0x27e636787b493ef 0x27ee03185fd0b35 0x20d447a852f11b1 0xa7c15585fc93fb)))))) (q (q (q (q (q (w 0x16a421a862c93ff 0x1e6e3ec879a9403 0x280e1b9827706a1 0x214a502c47f0a3d) (w 0x1f2c3df4a078af2 0x224411e88de9413 0x28362d4862a9417 0x1af238dc71b057d)) (q (w 0xc37a8a0f8f9a 0x9c413c8a11843e 0x1ef63ea87bc9427 0x191a503c56b140d) (w 0x9dc15f4a158582 0x28661fc8040942f 0x1c2615d87090749 0xa50dc2c706da))) (q (q (w 0x1eca35ec6bf0d7a 0x60c43a46bf9372 0x1c2e3ea870a8f67 0x85c12647218e42) (w 0x28760c48518849b 0x1a62369c6d30e49 0x8f42db47258c06 0x8742d28598943f)) (q (w 0x18403186008b33 0x17402f86009443 0x288e30a85f880bb 0x1b3e3da86cf0e5d) (w 0x1962512c6150d45 0x151c4db4a2785d6 0x28a63db87a0936f 0x28ae35483210d45)))) (q (q (q (w 0x17b2516c2eb069d 0x1f543ce4a2f84ee 0x28ce30186a89463 0x1f2c3cf4a3586ca) (w 0x1efe32985e90f7e 0x190a51bc6d30699 0x8d42e04a398ba6 0x1c2e385879c8b83)) (q (w 0x1a9a3a9c7cd0ea5 0xb1c3fe479d8cfe 0x181434c4a3b8592 0x28fe24f851e947b) (w 0x1e3a520c6050c6d 0x15041df47cb8f96 0xb401884da9487 0x291e25f83be948b))) (q (q (w 0xf72524c43307e2 0x10b428c4a4b87d6 0x293e26083be949b 0x294626e84e3077d) (w 0xefa529c1f90b11 0xfac1df4a5589ea 0x14fe29f8a4294af 0xb6e16e822705b5)) (q (w 0x17b216ec4110a3d 0x20240084a439452 0x1b543e886989013 0xc50787368dab) (w 0xba450847378762 0x8840084a0f85c2 0x296623883be8443 0x87a52dc5c70d11))))) (q (q (q (q (w 0xb043254997932e 0x297e1f8858894bb 0x20c2530c4c10d45 0x165a531c8c702b2) (w 0xfac1ed45978b4a 0x299e4bc858094cb 0x1ee2234c4690b09 0x102c28d47b98f02)) (q (w 0x13143314a698a96 0x29b624d851914d7 0x1a9a537c5450a31 0xfac26d4a718a86) (w 0x2936526851e94e7 0x29d62bb8109037d 0x23c253bc7d50dd5 0x160253cc6bb09ca))) (q (q (w 0x27143ed4a7b928a 0x29fe357850914fb 0x2a062b386b30a4e 0x2a0e1ff84050e6d) (w 0x2a161f983e90b85 0x105a543c5950cc5 0x2a2628c851500c6 0x1962315c4390c55)) (q (w 0x1d921a5c5ef0696 0x17a236ac5090daa 0xfbc02147658c0a 0x174432443ef804a) (w 0x13443ac85849517 0x2a361b688a08eb3 0x1cda3b3ca770ecd 0x1aba53bc48b0902)))) (q (q (q (w 0x2a3e3db87df8fbe 0x2a4627b84f1077d 0x296252ac4ef14a9 0x54c2864a5988d6) (w 0xa9c3154a938806 0x1daa54ac6490c86 0x17bc28487a10f6e 0x18941df476b8806)) (q (w 0x17ea3d0c9f70c8a 0xfc44a683bf086a 0x24fe49f8584952f 0x2a66043845f0382) (w 0x105254dc151037d 0x10a54ec3bf092a 0x8606380c30042 0x160254fc5270a19))) (q (q (w 0x17da4c2c50b130a 0x1ee43bf4aa18c36 0x1ee622e86368eff 0x70a551c45d0b05) (w 0x6fa552c4cf0dda 0x1174319493f927e 0x26b64d681be954f 0x97c1274aa9822e)) (q (w 0x1abc3f087609557 0x2ab637989308fc3 0x29ea557c7db0d5d 0x149c53d4ab18a72) (w 0x1f4c3ea87da9567 0x1cfc1d847db8d5e 0x2ad63e886948e7f 0x1d8255bc9810d31))))))) (q (q (q (q (q (q (w 0xa144b247618f02 0x2aee36987e29573 0x198a55ec6af06a6 0x1cd438e4abf8982) (w 0x1cd60f88a7a8e3b 0x15fa560c373069d 0x1f4c3ea877908ba 0x1f643bb857e8fa7)) (q (w 0x1ed23ebc6af0fae 0xf2426647b5951e 0x2a3e08b81be8fb3 0x133a561c61714a9) (w 0x16fa3bdc77b0eba 0x1992562c5d9048e 0x16f2563c67905ee 0x12dc2544ac989aa))) (q (q (w 0x1ce639c83b09597 0xf6a3ebc45d0fad 0x16f4566c5bf0062 0x2b4633a86a2959f) (w 0x2b4e13683fd0bf9 0x145256ac16306a5 0x178256bc40b0a82 0xbdc3334ad984c6)) (q (w 0x1cf41d84adb8cf2 0x2b7620585148e7b 0x173a56fc6cf0749 0x95e2d885b704ae) (w 0x21c22589c10b05 0x1db63c0876c95c3 0x16c255dcabb0d5d 0x2aec1a74ae38b8e)))) (q (q (q (w 0x17dc03284149577 0x1d2c3c74ae58bf2 0x1e3e2a886a28e97 0x29f63578a7d0a15) (w 0x1122573c9990d45 0xf244904ae98792 0xd6c14f828695d7 0x13943438ace95db)) (q (w 0x2bc62e8864295df 0x702579c08713e1 0x8742cb4af5810e 0xc2610d83088b2f) (w 0x1a12125c2170495 0x8742cd46858b56 0xc1e10d83068b37 0xa22143c219050d))) (q (q (w 0x86414542898432 0xc2e10d830a8517 0xc0a182c21b0609 0x86414643038436) (w 0x18a62d48628851b 0x18b22f0c5a70bc1 0x1ae453c462d8b52 0x2bb610d8aec94f3)) (q (w 0x102249ec6bb1279 0x84413e44098752 0x17362cf85cc84fb 0x19ca2e7c59f0b9d) (w 0x168c33846738b46 0xbce10982f28ce3 0x184a178c21305e1 0x168430746138b42))))) (q (q (q (q (w 0x124e1d584928c1f 0x90a248c3ab0921 0x8542c84243841e 0x163e10a858e8b23) (w 0x27a22c9c2150b25 0x15cc49849e980f6 0x2a7e2b38a9e9263 0x2572234c6b708d1)) (q (w 0x84c38a495d8ada 0x27ee10e89fa8e2b 0x1d62509c2111425 0xea454147598ad2) (w 0x299e35d8a669507 0x2aca54cc5791531 0xeac53b4ab38ace 0x15b62b6893e94ef))) (q (q (w 0x275a49fc5671309 0x1b1c00149858d6a 0x1b2636480028d8f 0xa360c6c10005) (w 0x1b1400146c38d86 0x1b1637a821e8007 0x87a37ac6f7043d 0x1bec10f46f78df2)) (q (w 0x87e37e821e8df3 0xf9a1d8c73b0761 0x1f8c35743e78e82 0x1b963ea86e48d5f) (w 0x1b9a36cc7b70db1 0x1f343c246e78f02 0x1b763e686dc8df7 0x1c1237ec7cd0e01)))) (q (q (q (w 0x1f3c36047018f9a 0x1bd63e786f48d83 0x1bda361c7c90d85 0x1f2439c46f78f92) (w 0xe3d780028e0b 0xec237cc7af0df1 0x1dd437043b18f5e 0x1ce63ba87568dc3)) (q (w 0x1cf2363c7750d8d 0x1ca438c473b8eea 0x1b2639486c88e33 0x4210bc2170021) (w 0x8740084225844a 0x86610c8010843b 0x4210dc21b0021 0x211c00842238446))) (q (q (w 0x1cf643c80108e53 0x423a0c8850021 0x20a400847579102 0x4643e80108eeb) (w 0x8ca004c0090465 0x3c119400d801a 0x8ce1d68590801f 0x164a2c7c3ad0b1d)) (q (w 0x16741194591875a 0x163e2ce858e8467 0x166a2c8c59d0b21 0x15dc54745938b4a) (w 0x1e0603089fa8b37 0x2aca3c2c1df1531 0x27442d847af8d66 0x1f2612483028f6f)))))) (q (q (q (q (q (w 0x2b023e6c40315d1 0x8c12747cf82b2 0x34004821a8fab 0x20a6201850e8fc7) (w 0x1992423c40314fd 0x191a43cc4a901ce 0x1884573487d8872 0x22161bd86969103)) (q (w 0x18da4e8c9430e55 0x1d9c0e047b58f6a 0x27ee1b6834e93af 0xdac53fc151069d) (w 0x29ae25c8a6a951f 0x12ee33284bb0cd5 0x2a6622789cb0381 0x2832559c9c70a1d))) (q (q (w 0x2b063218649054e 0x1a9c574c2ab0c51 0x1b223c7c78f15ef 0x2be60e18115021e) (w 0x143257dc3790d95 0x14bc0ac86991326 0xf0c39b499386e6 0xdb456f4afd8796)) (q (w 0x2bfe2978a9295bf 0x12a255bcab70749 0x162c3354b0181c2 0x2c1610285889607) (w 0x6fa583c55708da 0x11fc3334b098de6 0x170a586c2df1617 0x2c3e1e085c7046a)))) (q (q (q (w 0x2c0a588c4610c6d 0x102581c2df08fe 0x174454a404184c2 0x180c1608ab69627) (w 0x2ade2e886430c92 0x14623dac6050f69 0x136a58ac14b08fe 0x126c5444b1787ae)) (q (w 0x2c6e2478a829633 0x1b523edc7db0d2d 0x142a36ac6050806 0x193e34b87cf0c9e) (w 0x18b258ec6030bed 0x2c863008b1f8542 0xf2c541c3c31505 0x2c9639d87969647))) (q (q (w 0x13342f48a290ebd 0x122420183c90b1a 0x2ca60c4851a964f 0x2cae306860b132d) (w 0x1a8a596c6050c65 0x2cbe33f8af795ee 0x2cc61fe814b0a35 0x193e29781590c9d)) (q (w 0x1da2599c3210d51 0x35c07d47699412 0x136a59ac1b70366 0x171c3214b378056) (w 0x2cee21685f69673 0x184a59ec4510c85 0x299a59fc5e9052a 0x15741df4b4183d6))))) (q (q (q (q (w 0x2d163548b438ab6 0x29825a3c6cb0f59 0x1ea43074b49897e 0xf442e985bc8c1f) (w 0x2d361e885bc9697 0x2d3e1f683e90c85 0xfce32383f30c89 0x2d461eb82490b89)) (q (w 0xf2c2688015089d 0x2d562ca85f696a7 0x170a5abc4970cc5 0x19ec5ab4b59848e) (w 0x2d6e1e885c296af 0x2d76211841f0891 0x124a5afc3c10b79 0x124e26684d1019e))) (q (q (w 0x5f45b0c4110a35 0x2d960ba851896c7 0x14f25b3c32b05e1 0x198a3b8c7050ee2) (w 0x3542484b6988fe 0x163a5b5c6550ca6 0x102c2fb47878f0e 0x1342044b6d8c2e)) (q (w 0x2fa5b7c44d0892 0x4c458b4b718862 0x2dce3658798962f 0x16025bac69b0c85) (w 0x170a5bbc69712e2 0xf442e98a73066e 0x2dee14f828696f3 0x9aa5bec17d147d)))) (q (q (q (w 0xff42254b7f807a 0x17141f685be9703 0x2e161ac86a89707 0x16c23bdc77b0b01) (w 0xdac5a04b399672 0x2d542168ae49683 0xfdc4b54b878b2a 0x3942554b8987e2)) (q (w 0x102c56b8b8b8a36 0x16225c6c3b90a82 0x52c4d34b8f94b2 0x24ba5c8c5190cce) (w 0xfac49b4b9386da 0x105400584a8972b 0x2e66301864a972f 0x2e625cdc4dd171d))) (q (q (w 0x174c5604b998b8e 0xff428d4b9d8766 0x2e8620b851a973f 0x2a24255800b01ca) (w 0x2e9636587c69747 0x251a5d3c4f3077d 0x15241df4ba988ba 0x10e458f4bab8a9a)) (q (w 0x1a2258fc5f70c02 0x26e434b8bad8cda 0x2adc22885830ef2 0x25142c14ab78ba2) (w 0x2c9659285cc928b 0x92a346c68d0bd1 0x18843514baf8062 0x16fc5d785bc9763)))))))) (q (q (q (q (q (q (q (w 0x185c2378642975f 0x123408784d29767 0x2ede2ed83be976b 0x2ee627484df077d) (w 0x180430f8061050d 0x175c5a64bbb8bee 0x2ef6298857e969b 0x2efe2de83eb159d)) (q (w 0x190a5d3c4fb174d 0x2e2c28a4bc18c2e 0x18744ff86a89717 0x25e64bc85849787) (w 0xe925e2c1790a31 0x1a345b54bc786da 0x1a3612b83c90882 0x1a225b5c2df0671))) (q (q (w 0x102c5504bc98d02 0x2f2e1c086a69543 0x28243294bcd8d02 0x11fc5264bcf8fba) (w 0x2c761fe8b1c97a3 0x18745e9c38b0d51 0x2f5e14e82d697ab 0x17e256fcadf0c71)) (q (w 0xff42ff4bd98b16 0x2c6e2428b1a97b7 0x1f625eec36d14cd 0x29645e047d98912) (w 0x1f863f087d89783 0x2b425efc4a50cd5 0xb4c3254be1936e 0x2f961b68ab697c7)))) (q (q (q (w 0x1a9a5f3c3f11739 0x41c0df4be98556 0x10e4217851497d7 0x2fbe2a58ad097db) (w 0x2fc624f8bed1771 0x2cb25f9c433077d 0x1e442d84b2d88ba 0x2fde1fb868897eb)) (q (w 0x2fbe5dc8bf117dd 0x1a925f8c42b0c85 0x18845684bf98c46 0x126c4db8bfb877e) (w 0x21e643c866297fb 0x2ffe2c886fb0d89 0x1782327c3730c9d 0x185c1df4c0184ce))) (q (q (w 0x301615082869807 0x194c32c83130ce5 0x2cbe59783be980f 0x26dc604ca61077d) (w 0x30365d5851a9817 0x303e33782e30ca9 0x1b2a608c3b50ac1 0x70a166c2cd059e)) (q (w 0xc3c38a42cf822e 0x1cec3e286709827 0x30562168a468f8b 0x2afa5d2cba50ce1) (w 0x62c28f4c17892e 0x10bc3214c19894a 0x2e245a483be9837 0x45c4984c1d8c2a))))) (q (q (q (q (w 0x307e18c83029263 0xbc260dcc1b1581 0xb7c32c42f18e2e 0x308e3bf85849843) (w 0x9242e146338c66 0x2f162528bc4984b 0x195a256c4b70959 0x97c1254c278cda)) (q (w 0x30ae21a83be9853 0x1a9c351843515d1 0x30b62ec868895d3 0x72a617c489099d) (w 0x12242664c3182de 0x4242448aa49867 0x30d64c38350954b 0x295427285411715))) (q (q (w 0x30e652486a2986f 0x30ee2c484f51331 0x1a9261ec6870d45 0x11ac52a4c3f8cfa) (w 0x275e4eb8afe9883 0x190a57fc6d306a1 0x2a22621c3bf0872 0x190a622c3bf096e)) (q (w 0x18843518c478d0e 0x312e26086849893 0x31364fc845d0c71 0x85a627c1590a15) (w 0x9f2628c02d01c2 0x2f72629c6c50e02 0x5bc4324bdd8a4e 0x315e168889c98ab)))) (q (q (q (w 0x25ee293897b178d 0x143262cc3730d31 0x5c462a4c5b8806 0x56c0af86c898ab) (w 0xddc18b869698bb 0xb0c16286c498bf 0x5740b086c698c3 0x155c2a983be98c7)) (q (w 0x1096212861298cb 0x273a5a0c5291681 0xb1410f49cf88de 0x344324c678586) (w 0x30a2634c897001e 0x246344c298052 0x130425b866298d3 0x1452636c59518d7))) (q (q (w 0x24b2637c51b01ca 0x2f0452a492d8212 0xff42274c7189de 0x2c0625b8b0098e7) (w 0x1f6263ac4030bdd 0x1052559c4891566 0x31a263bc5f9085e 0x9941f74c69912e)) (q (w 0x6da1f7c0bf0186 0x8206bc1b301ae 0x31e6063826907f6 0x31ee15182a70d51) (w 0x2c865aa85951641 0x2efc63ec3f7077d 0x2f7a63fc59518da 0x19924b2c86512ca)))))) (q (q (q (q (q (w 0x191a640c2f90cf2 0x5645014c838546 0x54c2b981c0990b 0xcfc2768814990f) (w 0x2ce63c88b389913 0x16ca645c9b70a31 0x1c4c15d4c8d8f96 0x3246215847a991f)) (q (w 0xefc649c4bf0a31 0x325e0978874992b 0x2fca64cc0df0435 0x2fce28f851b0972) (w 0x19ac331831d0605 0x327652584da9937 0x19aa64fc49f0cd5 0x328624f8663063a))) (q (q (w 0x19aa651c2931421 0x328624f8ca10606 0x21c264aca4d1929 0x92a652c12f0256) (w 0x329e2de85c504c6 0xae2654c1f11025 0x79c1d24cab84ee 0x32244494cad86d6)) (q (w 0x1ece0c387b29913 0x268a657ca731929 0x268e50383971912 0x17da503c4390c59) (w 0x17b2602c601180a 0x15ac4d1470b8e16 0x204409588089347 0x8fc11c8a109963)))) (q (q (q (w 0x1a9421c85609967 0x180c2fe4cb58d4e 0x1c043624cb787fa 0x32ee3de86569973) (w 0x284265ec7130571 0x322265fc3ad0b3a 0xac5254cc1872e 0xac2e24a4b89b6)) (q (w 0x27dc1df402b8052 0x33161638bc69987 0x331e0ba854f0a35 0x332630184510c6d) (w 0x4d6002800b0269 0x23b2665c4b90955 0x17442df4ccd847a 0xb841b7834c999f))) (q (q (w 0x334e4fb8c0299a3 0x284266ac58d11c1 0x1952034c06900d6 0x176c321406b8b1a) (w 0x14445dc887899af 0x17e430086a70b52 0x198c332835d06aa 0x31f434445118cea)) (q (w 0x336e181823119b3 0x199433180e70a22 0xd6c18145118cea 0x1a9421683190bfe) (w 0x14421adc61b0d46 0x198c073835b18d6 0x33621adc6750cca 0x336c1ae85f90b52))))) (q (q (q (q (w 0x31ac332866301ce 0x17e421786008a23 0x329c26a83da8bff 0x8b41434cd9800a) (w 0x3364073835d0606 0x8a41d986170bc2 0x39c2ff835d0606 0x17dc207828699b3)) (q (w 0xc0c116868919b2 0x39c28885ff06ba 0x1fa2288c6650cc6 0x269266cc089012a) (w 0x18e266dc9a309ca 0x11743194cdd88c2 0x2544f846338d6e 0x3336666889299bf))) (q (q (w 0x146a670c4610fe9 0x20fa671c40b0a82 0x3396459885d02a2 0x17e2673c5390b01) (w 0x1ae448d4ce98c32 0x11742254ceb8d6a 0x24341e4844e99db 0x2a9e35b8aa699df)) (q (w 0xdb451bca370d5d 0x34004874099e3 0x244344cf3920a 0x227267ac8ad001a) (w 0x3c67a4cf78c8e 0x33e61e4885899eb 0x215c004800d0e51 0x283267dc857001e)))) (q (q (q (w 0x19143248a0d886a 0x33fe5c183da99fb 0x16fa680c5950b89 0xf042e24d038b2a) (w 0x147c52684169a0b 0x2fa65f486a2882f 0x210a683c61d0bf1 0x11ea684c5270a52)) (q (w 0x29643244d0b8772 0x343e30a86449a1b 0x6da688c4030895 0x344e2ab8589086e) (w 0x239a68ac4a31939 0x342668488330a72 0x226268bc6750d49 0xffc53b4d198b1a))) (q (q (w 0x10e43144d1b880a 0x2c2e3368b0a9a3b 0x158e1d983b50ac5 0x297a4fecd0913f9) (w 0x181442d45638ac6 0x1a9468e86a69a13 0x100c2fe885a9a3b 0x22415d844b04da)) (q (w 0x11b423983be9a3f 0x34861508cfa88e7 0x10cc4cc89b70ac1 0x17f2262c4c51686) (w 0xfdc56c4d238c32 0x146a56ccc4b0d12 0xe2c3524d2582fa 0x342e1da8d0a9a4f))))))) (q (q (q (q (q (q (w 0x33ea12bc3c904ad 0x2d9a694c2d305aa 0x33ea5b3c30f019a 0x190c324862304be) (w 0x18545998a249a57 0x1a9426286a89667 0x34b62e88644898b 0x347a641c6231905)) (q (w 0x1ddc38987471702 0x7cc35d85830f06 0x268c22882c119b2 0x11d43f4847110a6) (w 0x188c354852107e6 0x7a435d89449703 0x2e04428854f104a 0x114431186a90a42))) (q (q (w 0x1fa423888531346 0xa8c1f94b8188ea 0x29625c0c6231702 0x188c5c0899914c2) (w 0x1aec4a34a6190ae 0x114453089a310a6 0xe2c41287e903ce 0x215c3118b81098a)) (q (w 0x347e2948a7a94c3 0x63a697c6bb03d6 0x302c4284d3180c6 0x11bc4d188531a5e) (w 0xe2c4128a6108ee 0x188c42b8b81098a 0x1a041c086a494c3 0x34be50486589703)))) (q (q (q (w 0x15ec27f84bf0ac1 0x26644294d33832a 0x2d0c42888251a66 0x215c32485db136e) (w 0x34ce5c08bcd0872 0x1cd269ac8571491 0x15ec4d187358d76 0x34cc31e8bc89a6f)) (q (w 0x34ce5e68b811a6a 0x215c5248b750d11 0xcfc4024b758bba 0x212442b8621174e) (w 0x25dc59e85849a6b 0x2cf62bd89a30e62 0x2cf41d282c10c89 0xd941c3882503d6))) (q (q (w 0xe4c35d8d350d52 0x312259ecb750bba 0x2cf44298a5508d6 0x34cc67d8b7510ae) (w 0x215c4408a54967b 0xd0c1e389969103 0x1e442f585b104e6 0x1f7c53d84231462)) (q (w 0x78c35d8947155e 0x31ac1c489df104a 0x213c40284af0d4e 0x18845dc8ba7077e) (w 0x211442b86a30c06 0xc342e38855109a 0x176c44088531346 0x1a1c512885b0b2e))))) (q (q (q (q (w 0x2d021e3c5d110b2 0x20941df8621142a 0x2d0c52484bf10a2 0x268c42983c7136e) (w 0x176c3438cfb1102 0x2cf442588570bba 0x2f245ba8cfa878f 0x28c42f54881878e)) (q (w 0x1aec4cbc277155e 0x21644d1885313be 0x34ac2df8a550c06 0x19d42c98c490c86) (w 0x215c4b5885b0d12 0x1aec4bc49df9096 0x296466d885303e6 0x215c2628b4906ca))) (q (q (w 0x18fc3f483f108a2 0x25e64ef82c11a52 0x18841df867f0d11 0xfc442b89790c8a) (w 0x22041e38b3d13be 0x316a1e3c3c71792 0xefa440caaf138a 0x5fc28c497988ea)) (q (w 0x1d2e3a585b093bf 0x28562bd89a317b9 0x2b2a59ec3890d4d 0x19940738b759772) (w 0x1a8a5eec5f1085e 0x9dc2f54d2b8a96 0x34d629388509a67 0x20925cac3f71729)))) (q (q (q (w 0x264c15682ab036a 0x264e43086030c5a 0x34e61ed80070951 0x34ee1eb84a30e51) (w 0x34f61df840b1a71 0x2e5c25284110e51 0x34fe4bf82bc972f 0xae466c82c10181)) (q (w 0x192442e4d41857e 0x1fa466c844d08c2 0x17646904d438182 0x34f456785ff16aa) (w 0x215c69d83eb077e 0x348633c86770b2a 0x16fc0188ab9050d 0x35162ca8cfb0bb2))) (q (q (w 0x2ebc01882ff0e51 0x351411386870b7e 0x19dc42b83bf0bfe 0xfac2ca866b0cf2) (w 0xbdc28840319a42 0x31b469e4d218cca 0x34f62ca8663180a 0xf5469e82fd0a21)) (q (w 0x199469d80e70e52 0x165442b80310cc6 0x18744b489be8063 0x199417b8ac519f6) (w 0xf562ca867506b6 0x104442b8bdd0cc5 0xc414185f90c02 0x19dc52b4bdd8b2a)))))) (q (q (q (q (q (w 0x33ec14185ff17ba 0xc442b82f7158a 0x17fc52b4bdd8b2a 0x19dc33c83031572) (w 0x2c002859510ae 0x2f742888bdd0062 0x25fc6a04ab98b2a 0x280412f82611a86)) (q (w 0x9b4150805719f6 0xf445cb4057846a 0x215c30085ff077e 0x12ec3358031000a) (w 0x268a500c5951572 0x2c8402b83b315de 0x1945aa805d0782 0xa0c67d85d90b7e))) (q (q (w 0x19e41ea80311402 0x334c2ca8ab90cca 0x33ec2ec85bf04be 0x2804032828316aa) (w 0x2ae433284bb0cf2 0xc62ca88570062 0xa0c6538ac719f5 0x16542e28263000a)) (q (w 0xa1a02bc031126e 0x165402b822d1902 0x1f263e487289403 0x1a1c3324ab981ce) (w 0x33ec14080571572 0x16542e282631402 0x329a55cc031126e 0x17143e4800705fe)))) (q (q (q (w 0x2bbe29086a88f93 0xa043e48ab90cd5 0x98c02b8a0119f6 0xc449b85950b8a) (w 0xefc33b851080af 0x17fc01889370bae 0x98e42b859500ae 0x212c3e480631325)) (q (w 0x266c428826305fa 0x305c331849b097a 0xefc33b8a6b0976 0x18b4358822d0bae) (w 0xc449b885710ba 0x18041fe85ff0bf2 0xf54430859500ae 0xc601889370ba2))) (q (q (w 0x1ab202bc0630325 0x1f7a131cb430716 0x16d217ec58d1296 0xee423e43d58792) (w 0x100c48b447d876a 0x154431486ac8f93 0x1db462746298772 0xecc548494b88fe)) (q (w 0x266e23b8cd89327 0x286a500c03110bd 0x13046694a1b83e6 0x33f255cccfd0d12) (w 0x73c5f54b978bba 0xe9c1e18b2497bb 0xe5c4254b258b3e 0x7cc4294beb8726))))) (q (q (q (q (w 0x2cf24b1c9630fd2 0x186c3544c178cfa 0x34ee22e889c99a7 0x313635b8c4d0ddd) (w 0x17f269ec54512d9 0x70a6a0c42b086a 0x2540e04d43812a 0x1a0e34183be9a8b)) (q (w 0x13143538435149d 0x14fa6a3c3f11492 0x48c4324d4989c6 0xe343544d4b823a) (w 0x16226a6c43d00ee 0x135c5804d4f83fe 0x18ae2d4862a9603 0x2f1a092c1251a95))) (q (q (w 0x1ac45204bc78d6a 0x1f8e00787e29483 0x30ba51ec6b11479 0x16943c04c2f8ade) (w 0x2a4e2b88a928f03 0x2bd23e6c5710f99 0x15a45de4d4b8af2 0x256e2b9895a977b)) (q (w 0x2ed23ecc5710fb1 0x15dc1674bb58aee 0x18ce2b58632859f 0x2a8a65fc215197d) (w 0x168c3e24aa38d6e 0x2cb635b8b2c8f8b 0x98a3f0c5710fc1 0x89c5cb4263845e)))) (q (q (q (w 0x2c961e48b24972f 0x1daa6a8c231174d 0x8bc3d0476b8ae2 0x2d4e2ba8b528f43) (w 0x2b7a3ebc6b70fad 0x16845954adf8d62 0x2ace2b88ab29657 0x317a4bdc56712f5)) (q (w 0x15cc5524c5f8d6a 0x32ce1078cb2954b 0x2be2496c5771259 0x13bc61b4af98aee) (w 0x353603c8d4c986f 0x27604e8005013d 0x30ca04fc6b31779 0x15ac6764bbd8ade))) (q (q (w 0x2a8e2b58aa29867 0x33125a0c5671681 0x15ac3eb4cc58d6a 0x211e2b888468faf) (w 0x2e4a4bdc6bb12f5 0x1ad46784b938d6a 0x2c9e2ba8b2699db 0x2f92678c43b1a99)) (q (w 0x1aec55b4be58d76 0x35361b5892e956f 0xf2422f80890899 0x22b467a45698ad2) (w 0x2cde0138b3699eb 0x2b326a9c5210a31 0x16ca566c9370b2a 0x25dc2c04d558b1a))))))))) (q (q (q (q (q (q (q (q (w 0x356622f88009aaf 0x2b926adc42b0829 0x16a43224d5d8b52 0xf244884d5f8b4e) (w 0x358e1fe8c329ac3 0x17e42fb8065050d 0xd404180aa9acb 0x2ae5b985cc806b)) (q (w 0x18b22e6c3210d11 0x17126b3c5f90bfe 0x30bc4644cff99fe 0x2b026b4c8f311b2) (w 0x10a6b5c643087a 0x122432943fb87f6 0x34007821c9adb 0x85a6b7c5a50012))) (q (q (w 0x11843ff4d71801e 0x1c9e37c87269ae7 0x198a6bac3fd0a19 0x5343644d77893e) (w 0x5fc28d414d829e 0x31401e8cfa9af3 0x28f435f8a409af7 0x1b6036819c8d7f)) (q (w 0x67626d83eb148d 0x354a6bec2cb0fd1 0x2c2c34b4d5388fe 0x1db43e88b0b8a16) (w 0x16da6bfc9551286 0xc442d4d818792 0x312c344403190be 0x26c611e89b09b07)))) (q (q (q (w 0x3616264812f1961 0x2064006800f1011 0x426c3c8190012 0x23f4007800d0012) (w 0x3c00482189b13 0x36360a888329b17 0x257a6c7c1c112b6 0x2eba385c2770e16)) (q (w 0x19d43444d918ba2 0x365620188d89b27 0x20426c6c1631b19 0x226a6cbc117020e) (w 0x21d26ccc88b04ee 0x366e006800f0012 0x7a60f481e50fc9 0x6dc0d8805500fd))) (q (q (w 0x5640b188249b3b 0x20a62b888289b3f 0x203442581091149 0x202c084888e9b43) (w 0x344444d4da39b2e 0xaec4ab895a9a23 0x366e4758d9a9b4b 0x112a679c00f19e5)) (q (w 0x17b24bfc2bb12fe 0x2146d24da787fa 0x32f665e86ae9b53 0x127c6574dab847a) (w 0x2a8c04a89409b5b 0x2a662bc8a989283 0x113a6d7c6b10fbd 0x328a6d8c3c9012a))))) (q (q (q (q (w 0x36ce15e82b90096 0x341a5eec15117b9 0x2544294d078502 0x36de13682b89b6b) (w 0xcc26dcc2c90749 0x36f60658dbb85d2 0x6c26dfc43d0c59 0x157a6e0c1ad0876)) (q (w 0x370e0d881ad00ee 0x1f1a6e2c7611ad1 0xc4c17986710e32 0x20c42a786a685e7) (w 0x242a38cc8d7118e 0xaf44af889b047a 0x37263028d329b8f 0xb626e5c00b0605))) (q (q (w 0x373606180bf04ca 0x373e40d81d910b1 0x14326e8c3c90899 0x58c57a4dd3986a) (w 0x375613b8da895eb 0x1cea6ebc085109d 0xddc57d4dd98a62 0x376e16687c695f7)) (q (w 0x29026eec04b04f9 0x14c439f4ddf88ba 0x376c3384de18a6a 0x377415e4317862e) (w 0x14d46ec4ddb8572 0x16f41f48ace9bb3 0xaec00b824287d3 0x27e46ef4ddd8572)))) (q (q (q (w 0x2544274ddf8e5e 0x377e6ef83a49bc7 0x1ee20bbc17712e5 0x1bf46ee4de58c06) (w 0x28a42f546fd8d8a 0x379e12f8bae9bbb 0x1e6c1a88b310bdd 0x57c35e4b318e3e)) (q (w 0x37ae2e886889bd3 0x183a6f6c4f91191 0x13e4408460f8dee 0x37c64478def867e) (w 0x37ce69682a119f9 0x37d63028ddd1b5d 0x1aba6fbcdeb11a5 0x102c2fe4aff95fe))) (q (q (w 0x2e9c4084df98c2e 0x2c1c5484dfb867e 0x23243f888311bfb 0x23340f081dd03a6) (w 0x12a26ffc1d91022 0x2c2a25dc66b0976 0x1af2585c9b9138a 0xe2c3784e018226)) (q (w 0x17546874e038712 0x1aa41f98b429c0b 0x180c5774e078c46 0x27e44bb86370b06) (w 0x2e9a577c72f0e62 0x19d43534e098872 0x38366a587f09c17 0x231a707c3f3136d)))))) (q (q (q (q (q (w 0x38460a581630a36 0x1602709c62114a9 0x24ba70ac9290eee 0x268c4648e178d76) (w 0x386e2948c4e9c33 0x386270ec4f71331 0x12cc3394e198582 0x388619e86c49c3f)) (q (w 0x1a9a711c7890b1d 0x2d0a712c319063a 0x13bc5c74e2789f6 0x38ae26181b69c53) (w 0x38b62c484f108e5 0x2bc2717c5291289 0x13043d04e3188a2 0x27346968deb1572))) (q (q (w 0x38ce46788cd11a6 0x1af271ac2c91725 0x13bc6864e3784ea 0x38e646688d3139a) (w 0x318402480930d79 0x16dc1f185ce9c77 0xf346394e3d8b66 0x9d415986bd0c02)) (q (w 0x28b46768dbd04da 0x38f42c5859105d6 0x318436586fb0f32 0xb2416282c30676) (w 0x1d3c11e836d1726 0x1abc369871d12aa 0x178c35a87dd0f96 0xba46de8aba98e7)))) (q (q (q (w 0x28426dec6af0e3a 0xcec13a826f0126 0x1c4c15c82bd067a 0xdb411e8dbd0d5e) (w 0x22e463983a30d6a 0x31ce467886b1196 0x33441a88e3b057d 0x31cc46882770572)) (q (w 0x1abc38986d31b7a 0x232c45c88cf047a 0x31ce1b686b510d6 0x38ee16082c91c65) (w 0x2bc271fc8d71726 0x2e9c720c61708de 0x2dba721c8cd11a6 0x1d141f1857f0a4e))) (q (q (w 0x183430586cb0156 0x390c22e86390c6e 0x21ac465833d0676 0x25544bb874f0b5a) (w 0x178c35a89430f62 0x1fc40f888111c76 0x31cc2d68e3f03e6 0xca415c460d91ae)) (q (w 0x33b435a86af0e26 0x8cc3018d3296df 0x318446986fb1a5a 0xbac5b782c10592) (w 0x234413b8ced19a2 0x2abc3698a310c1a 0x1ad443588cb0d5e 0x232446b8c730b5a))))) (q (q (q (q (w 0x8ce44788a51346 0x18362ca8b6d18fd 0x191c4fb8439077d 0x223c6f7823296df) (w 0xafc0de83308467 0x8ec11b8cbe98e7 0x37a60ad8de89c77 0x8ec11b8e3f8d8a)) (q (w 0xd346688c7306e2 0x1b4c38e8713157a 0x43470043718d5e 0x8ec11b8a0e9c03) (w 0x28da721c26f04ea 0x16442db4a3784ee 0x16242ab8a549c8b 0x234416f8a369c8f))) (q (q (w 0x162c724c35b137a 0x19d434485c70b66 0x223c3ee87cb047a 0x171c68788d29c97) (w 0xaf42da82c10592 0x87c3638015003a 0xcc4468827504de 0x23541758a37069a)) (q (w 0x1f2c19e833b1c96 0x36f44c487130e3a 0x22e455786af0fba 0x1aec4d1886b1196) (w 0x2294447823d1192 0x34b44694dbd8466 0xae430182c10592 0x165446882770bd6)))) (q (q (q (w 0x28c43898e490b16 0x39264678aaf0d5e 0x2e9c468861b137d 0xd344088a3704da) (w 0x2abc4c4833f0652 0x233c724888f119a 0x8cc4d188c90d76 0x387c32c4e49914a)) (q (w 0x1f1c2c78e1f8caa 0x392e36286cb0df6 0x9bc726c33d0676 0x26243de8e4f869a) (w 0x23541758a37155e 0x229443588cb1c92 0x268c119868b111e 0xd6a724c8c90d76))) (q (q (w 0x36f47244e518b2a 0x382c2ae8dfa9b7b 0x12d449f4dfb919a 0x195c33686730e32) (w 0xd2400a86c7019e 0xae415e87c704ea 0xe741cd821f0d96 0x23541758331067a)) (q (w 0x1ef4389871d1bf6 0x22e411e8aaf0d5e 0x268c345886b1196 0xda41b288c90d76) (w 0x195e1b5883106ce 0x34cc0f88d570f45 0x16545d388d11022 0x15742a788790b16))))))) (q (q (q (q (q (q (w 0x382c30185210ab6 0x268c46686751a2e 0x19ce46788c90d76 0xda41cd8cab1c99) (w 0x153c519493f85d6 0x59c02888c70bda 0x34c61387189467 0x2af451986c702ca)) (q (w 0x1f1c70f858f04ee 0x87c36286cb0df6 0x1c4c49f823b046e 0x2abc3578a310f7a) (w 0x195c33988d505d6 0x1a2c43588cb1172 0xd9446486bb1346 0xdac418836706d2))) (q (q (w 0x8cc44788a51b7a 0xee45358b2e8467 0x26dc3534657876a 0x24404586c68e33) (w 0x28ce13782b8927f 0x1a9a613c0e70605 0x18543234cab8cf6 0x234c3f884771aaf)) (q (w 0x36f616082c9058e 0x234c3f88205171d 0x37ee46682c9058e 0x39260ff84770b11) (w 0x1aa25cacb95077d 0x368c4274e538ab2 0x2dbe25f8b6e9cab 0xdac70585591061)))) (q (q (q (w 0x37c41194e5786ca 0x1ab434080fa8467 0x344c21b843501ae 0x391c52a84f909de) (w 0xdac418855903f2 0xaea6f8c8cd06ca 0x58c5854e5992ae 0xe5c1194e5b8a4e)) (q (w 0x397e1cb884e9cbb 0x396e0b189a71cb5 0xefc378849b15b5 0x186430b85dd0bb6) (w 0x398646686470c92 0x398e14e82a70bf9 0x1aec1b682c91bbd 0x12cc06a82f29bbf))) (q (q (w 0x26e41a7850b0d2e 0x256c3758989138a 0x2e4a732c52702c6 0x232446b884f03c2) (w 0x2e42733c8a51346 0x126c25f85851292 0x11bc23a83bf0cee 0xb1c73087f108a2)) (q (w 0x231c4668e670582 0x213c0f080951cca 0x1aec46b836d0c9a 0x8cc19389a31192) (w 0x18945db4949914a 0x25e25c8c6470c92 0x2ede5c8897988de 0x165c56386f118d6))))) (q (q (q (q (w 0x2e5c71985ad1cc3 0xb043178233119a 0x1fc40f0836d0e12 0x252446882771436) (w 0x229446486bb11ae 0x38424a4c84f012a 0x358c5518a1b8a42 0x24a43a389770382)) (q (w 0xb241d2872b0e62 0x78404a894911a6 0x1aec46b836d109e 0x252645289a31192) (w 0x1bc2732c2770699 0x1fc4733c2d505a6 0x39a616087090112 0xd441a680d11825))) (q (q (w 0x8cc1cb89489827 0x39ae35d8a7a9293 0x10241e284570891 0x30a3a2c7450e7e) (w 0xdb470c4e6d80ea 0x113a70cc8a511ae 0x1d141fe8c5d079a 0x2540e0815f1c22)) (q (w 0x148429385350a62 0x25544a7874f1cd6 0x22e470c8e330d5e 0x1aec4d1886b1196) (w 0x213c45288d71192 0x2546b147458bc6 0x2a8c50d81c09ac7 0x1d1c4bb8d63012a)))) (q (q (q (w 0xe9439587311252 0x1aec4d187450592 0x229446b836d1192 0x268c5c94745909e) (w 0x14841fe8e109437 0x28c473583510bde 0x16343578aaf0da6 0x268c50d82c11c66)) (q (w 0x235c1b688c90d76 0x234413b894911aa 0x1d144688ddf114a 0x235c46488a5109e) (w 0x78472f47459cba 0x232411987451293 0x286e2c686588e8b 0x358e29083650d59))) (q (q (w 0xbfc4fb8bfd0951 0x19d4332866318d6 0x11745774ddf919a 0x364c1fb8c0095df) (w 0x382c1fb8b429803 0xd944974e119b26 0x3976044844a9c33 0x232435d89a31c31)) (q (w 0xd44569850c9cd7 0xe94395871f1306 0x231c531883106d6 0x148446689b71686) (w 0x1aa4290858094c7 0x1fc2737c9430eee 0x2d1c3094e718112 0x39ce2108612968f)))))) (q (q (q (q (q (w 0x39d65188d330bde 0x2a141ed803904d5 0x175412386490b86 0x174c23a864884d7) (w 0x39de164892e950b 0x2b441b2852114cd 0x381a73cc6151a2e 0xdac1438831053a)) (q (w 0x17dc497806506ca 0x233473c85991446 0x381e30a86bb114a 0x355c3f8846f1839) (w 0x233470382c1058e 0x39e64668e109c0f 0xae42108239168d 0x28c44ce8d330bde))) (q (q (w 0x23542c68aaf0fbe 0xdac1b388311cf2 0x232c497836506d2 0x9dc317868b10d6) (w 0x377c1194239914a 0x10843d686129bbf 0xb9469985ef0d96 0x16345578a371462)) (q (w 0x21ac4658ddf11aa 0x229413b862f0d16 0x8e416182c50582 0x163473a8aae9bbf) (w 0x1b2c73c87ad11aa 0xd941b583671062 0x8e416282c31bbe 0x381c468859704ee)))) (q (q (q (w 0x229443588cb119e 0x8e6317868b0d76 0x39a4136894d0bf9 0x1312703c8cd06ca) (w 0x19fc7038e6987e2 0x18544b58d0f1872 0x17445e486bb119a 0x9ac3784e078472)) (q (w 0xb1c69687f10c46 0x17445e4892f0582 0x2d3c567426b8466 0x2b142de86f10c46) (w 0xdac41886730b26 0x2f24703826b06ca 0x229411c85ad0ba2 0x8cc46486bb1346))) (q (q (w 0x381e2908aa28473 0x8e446982c91cd5 0x37946b24e6b8e8a 0x38442cc89430f62) (w 0x233470b836b1062 0x232435d89a3114a 0x379430e8e6e9bcb 0xb2446486bb1346)) (q (w 0x2bba6f2c23911a6 0x170a737c8c91346 0x175c1238e7587d6 0x1aa43408a630de2) (w 0x39e645282330d4a 0x2e9c1238e7509f9 0x2f2434486f10cfe 0x2d0c3ce4e7b919a))))) (q (q (q (q (w 0x39ec2eb879d877e 0xdac4188e790c36 0x22944668e6f074a 0x232435d89a30466) (w 0x1aec57783a49cdf 0x35d42fe4aef8592 0x260c15c826d0692 0x1e0c3bb82350e26)) (q (w 0x231c1f585810b86 0x2bbc1b588310a9e 0x1aa42908a630bae 0x39ac6f28e6f0c3a) (w 0x232435d89a3114a 0x1d1411c88d30592 0xb2435d8e1894c7 0xbbc3e38e1e95df))) (q (q (w 0x9540268cb30d96 0x26742f7895f0572 0x2abc3ef8a310f7a 0x232c45c88d50b1a) (w 0x21e26bac27710d6 0x19d432b8e0b0a9e 0xdac1b388311aea 0x233c2cb892f06d2)) (q (w 0x234c164868b119a 0xb2470b465791a2 0x1ab430186329bcb 0x1a042e385d71686) (w 0x164c56286f11792 0x37941b588310ce6 0x2bbc32b85ad119a 0x1aec119823911a6)))) (q (q (q (w 0x18ce45289a31192 0x23345df85d71689 0x385e35d870e968b 0xae411a8b830f39) (w 0x164c5a286271c2e 0x37941b588310ce6 0x2bbc32b85ad0c66 0xb2453188d104ee)) (q (w 0x2294466823911a6 0x1d1446486bb1346 0x2abc51885ee8473 0x252411c46338b1a) (w 0x38f211cc8c90466 0x19ce36586578f32 0x234a3a2cc030c8d 0x1ad44e8479d9c6a))) (q (q (w 0x26961cb89a49293 0x2544ad49d18466 0x2bbe0b18d4494c7 0x2d1646b8b931149) (w 0x1fc423b8ac30c8d 0x23345a282c1058e 0x229446b879d0472 0x2bba3cec233134a)) (q (w 0x58c1a887230da2 0x231c13b8e5f06da 0x234446b8233114a 0x2144af4ac38f3a) (w 0x81424d87f11bf6 0x20c42a2896d0a32 0x1c7c1a8814b02a2 0x2d1613b88cd1276)))))))) (q (q (q (q (q (q (q (w 0x234c2d68b971cc1 0xb0416487f11c72 0x2d143958bc7198a 0xdb411c8233119a) (w 0x1e7446888a511ae 0x163430189969807 0x234c23b8e330c8e 0x331416082c90fe2)) (q (w 0x8e446a8949178e 0x234445288d70d6a 0x300c72f479d8f3a 0x26941198ac30f3a) (w 0x37f4706479d8466 0x265e17f8bde9293 0x8cc1cb8aef109d 0x2b0e46388a51252))) (q (q (w 0x2334568861b14a9 0x2e3452a4bdf8a86 0x2d125efc8cd17be 0x369c5c54b459cae) (w 0x29c4354867f0c06 0x2b147014c038a86 0x5442c68831119e 0x300c1b283511662)) (q (w 0x9dc5a288d50b26 0xe5c4278bdf11a2 0x1c7c3cd8ac30a86 0x8cc3ce8239114a) (w 0x15646698a549587 0xe941b2836b1062 0x155461e4b31919a 0x234c30a8a5518e2)))) (q (q (q (w 0x23346de8b310d72 0x2cc63ce8239114a 0x234c6ef826b119d 0x9ae46883a50592) (w 0x37c442786f315dd 0x231c11c859304d6 0x1cac59888a50f3a 0x37dc2cb46f39586)) (q (w 0x395c1d2826b0592 0x8e445286f30cea 0x2b0c3958b310f3a 0x1c8c3688a628de7) (w 0x2bbe13b816306a2 0x397a5a2c8cd1c25 0x231c46888a515de 0x30ea577cb310466))) (q (q (w 0x36a44cd87f1040a 0x37c4418884f1b4a 0x234c577836b0742 0x231c13b86f30d72) (w 0x1e7411c88a5119a 0x2b0c3958b3111a2 0x165c2d68e388743 0xe9413582c10592)) (q (w 0x2b0c3958b310472 0xf94055426b8f3a 0xae431a863704aa 0x37ec38988d31aea) (w 0x19fc3d28603168a 0x29c460186a91062 0xda41b583671cae 0x21ac465826b06ca))))) (q (q (q (q (w 0x8e42a187b10d16 0x22943ce83a104ee 0x2b0c3958b3111a2 0x19fc52c8c4684d7) (w 0x1ae44698b450d46 0x23341d0854304d6 0x28ba11cc79d0472 0x274411c426b8806)) (q (w 0xe861038e2c8473 0x8cc11c8dff1cbd 0x154c52c8e468473 0x257c39083508de7) (w 0x2ae4322472184ee 0x229604482ba8f3b 0x5b24e8c3c10b85 0x22720b6c6c30dbe))) (q (q (w 0xdf2517cc690bba 0x149c34b437d8e4e 0x187e30f85fc8e4f 0x1b1255cc3c9143d) (w 0xa8c6964ac38676 0x115c3ac4aef8556 0xa0430f4b318786 0x117c22e87fc968b)) (q (w 0x12fc1fb84fc97bf 0x149c3ed4c038d12 0x30f604a88488fb7 0x20124e8c23513a1) (w 0x35162648da30216 0x350a6bac28119d1 0x346c54da58212 0x369e33a88789b17)))) (q (q (q (w 0x1f8a4d7c23d135d 0xbf26d4c2d305aa 0x33ca6dec23d0792 0x2243ff4cf3920a) (w 0xb1c04487089bbf 0x177e2ef86489bcb 0x2a8a3dcc2c90f71 0x2a7a3bfc7b90efe)) (q (w 0x34d44304aa38806 0x20fc1bd891a9a6b 0x20fc0a988e29be3 0x37ee35e87a69bef) (w 0x380e29b85330e7d 0x321a706c6bb1191 0x34c35e4e13929e 0x23c221850d0a12))) (q (q (w 0x34fc6e844438126 0xb7c55d4d3f847a 0x231c08b88909c2f 0x38b61698e6c9c33) (w 0x6ca0bbc17b02ed 0x2bec6f04e3380ea 0xc7618e87e29c73 0x6ba72bc7af1141)) (q (w 0xe2c7194e5f80ee 0x152407c81ae9c67 0x398607b81488a93 0x39ae07b83890361) (w 0xc8635183210719 0x345a08dc6db0235 0xcc236dc61d0716 0x1ae473b471b8e36)))))) (q (q (q (q (q (w 0x34162c58d049cdb 0x5a2737c2eb1575 0x34c0b4c6c30dbe 0x7ac0f987e68dbf) (w 0x143458d850a9cef 0xf5611e83d49637 0x1b1a73cc6fb18c1 0x29240d74e7b8096)) (q (w 0x39fe1bf86f09cfb 0x3a061c5838919e9 0x1d5a741c54f0d51 0x3a160068009001e) (w 0x3a1e17584890cb1 0x3a2635d81eb1a99 0x2382130c2610fa9 0x6ba3eac9170a4e))) (q (q (w 0x2f2745c38f0552 0x3a360a18ba700e6 0x1b1a747c2a70179 0x29da748c16502ce) (w 0x1cda53bc45308ae 0x9dc56a4e938906 0x3a563108af095ab 0x142a549c5291525)) (q (w 0x6ee2448c2f0376 0x3a5e133829d1b15 0x1dba74cc23d1aa9 0x1dbe54981d51c26) (w 0x2a4e3f1800f0975 0x25d62948975190d 0x244a643cd7d10b9 0x212a6bec8b304ee)))) (q (q (q (w 0x1f4451e4e13812a 0x3a7660186a69d37 0x201274fc1f1103d 0x3a12750c1e103e2) (w 0xf244864e859202 0x200c0f787e69d47 0x14e441f41e983d2 0x1f8c4de41ef9236)) (q (w 0x3a9e63588789d4b 0x2c7a754c6151ac9 0x3aae28d851f0cc2 0x3ab645b816311cd) (w 0x245a757c42f0c8d 0x35c2758c8b704ee 0x21726b8c00d0012 0x13645324eb388ba))) (q (q (w 0x54c45344d9805e 0x259c15d4eb5905a 0x102c58f8b8a92cf 0x28f44714eb78772) (w 0x30c1fa80429d73 0x9a41fd43f5817a 0xfee1568dbe84d3 0x35126c2c1271b09)) (q (w 0xe1c7404d45864e 0x37462ba8dd09b7f 0x2f0270dc5671c35 0x15d46d84bc18776) (w 0x1e3e2a8878e9b63 0x183a055c59f0155 0x84c721460f8b42 0x36962ba8da49c87))))) (q (q (q (q (w 0x2d1a2bbc5771551 0x15ac4a04aa98b42 0x25061098a0e8ad7 0x2eda507c22f1721) (w 0x1acc3ed4b47845e 0x15e62bc8cde8fb7 0x25d25c8c5751b79 0x27cc56c49758ace)) (q (w 0x2ede3598a7a95b3 0x1e720ddc56f0375 0x15c4221456f9abe 0x1e762b38e5a8887) (w 0x264a66fc5671a3d 0x1acc3934993876e 0x316e2b88c5a8e4f 0x2bd233dc67b0f1d))) (q (q (w 0x1ae43dc45738ae6 0x1ed635887b48f1f 0x2d1a3dccd5f16dd 0x159c3ed4af585a6) (w 0x1dfe35c877e8acf 0x3a323edc1d512e9 0x2db475b49758282 0x15c62b88b1a968f)) (q (w 0x112a3cec6b30f39 0xee45d04b1b88be 0x105e20b84ab0972 0x362a59bc4ad166d) (w 0xa741454b6f8542 0x347e0ac883c9743 0x24b26dec60511dd 0x5644214e5b812a)))) (q (q (q (w 0x154e2a98e2a9d03 0x3a3643081cf1085 0x73e42e81cf107d 0x3ade2c4894d1715) (w 0x3742278c4f1171d 0xaac6b34ebb88c2 0x20ec0ac88de9d7b 0x3b062a185889d7f)) (q (w 0x24b2178c00305e1 0x20044118d61010e 0x207a496c8d710c2 0x2c3462741cf839e) (w 0x2c3638f8983069e 0x29fa761c49f0a29 0x2543904a7f86e6 0x11b62368a509d8b))) (q (q (w 0x1c5438180010485 0x34ca37ac2130dea 0x94c37a859d0b42 0xd4415f82970622) (w 0x267413b895f15aa 0x1bac37789891462 0x258442d425382c6 0x367c6c68850852f)) (q (w 0x2541298a628623 0x1bd610c8d6684a7 0x30238ac45d1ba1 0xae20d5c0c50356) (w 0x7c440649618592 0x3b1e1cb886095ab 0x1dea355c6030d55 0x147c28d847f0a42))))))) (q (q (q (q (q (q (w 0x308e61186388ef7 0x3b2607882010291 0x38cc0d88389001d 0x3c401e803f1686) (w 0x3b3610081ac9d97 0x3b3e0f581e11049 0x2162768c54f0a31 0x28640a44ed383c2)) (q (w 0x3b560f087289433 0x39ee10f80151cf5 0x3b5e10982150cb1 0x105250dc4891435) (w 0xa7c7544ed9885a 0x1a847074edb9446 0x31f62d38c7c9c1f 0x2f1a127c9ed049d))) (q (q (w 0x8346ce4edd8582 0x38c072866a9b3b 0x7cc0f887e49dbf 0x3b8e62d885a9dc3) (w 0x157a772c1eb0ee9 0x78442b4ee794d6 0x3a4e2468e929dd3 0x26944d1c4e51345)) (q (w 0x3bae16f8e64934b 0x3bb62fe8e63050d 0x2b9a59bc007166d 0x19aa777c3b30c36) (w 0x1452778c2ff0946 0x10bc5c54ef3881a 0x16a43214ef58772 0x63428d4ef78b4e)))) (q (q (q (w 0x3bcc5444ef9881a 0x3bee16486349de7 0x39523e0cc8f0f81 0x15403e4c8f9a8a) (w 0x39560f387e480fb 0x8ca58cc3b91631 0x7b43f345758aea 0x39544014efd83c6)) (q (w 0x87411186f49cab 0x2d860c38b608deb 0x2c4266dc39519b5 0xdec51e42d185a2) (w 0x3bfe2e88bbe9623 0x17e4321826717ad 0x97c5cb4f018c8e 0x3c0e6c885d10b7e))) (q (q (w 0x6060c081850ead 0x8ca0c2c901077d 0x268c2ba4901872a 0x25022baccdb134a) (w 0x2b924d1c27504de 0x3bf472a49a58c2a 0x20340f1882c99b7 0x3a0674088e69cab)) (q (w 0x1f9a75cceb911c1 0x216a3f3c1dd03a6 0x142a77ec851108e 0x2032782c57502c6) (w 0x7844774f07867e 0x3c2e0f987fa9e13 0x216a786c1e110a1 0xb243854f0f9e12))))) (q (q (q (q (w 0x21440e988329e23 0x3c560e9883c9e27 0x374a78bc1d91005 0x100c2ba815906e6) (w 0x3c6e0f8881c9e33 0x23fc25986091749 0x1c9c34c825910fe 0x28541b68c5f147a)) (q (w 0x1ddc4c184030a12 0x15d42c087791372 0x1f4c1b68eb8942b 0x29ea3e9c57511c6) (w 0x385c6bf4ba58aea 0x3c626bfc1590aea 0x16946ae4e1784ee 0x269e4d38b0a9abb))) (q (q (w 0x157a585c5751725 0x14225c9c3b3076a 0x9dc73285ef1606 0x1e6c4c1871f0806) (w 0x3c2c4774b038aea 0x20540f687f49d73 0x39744004ee19dc2 0xafa72ec5751ab2)) (q (w 0x1c3e2ba823d0e1e 0x3b9a785cf0d11b1 0x3b9e5c385950872 0x1cac396871f134d) (w 0x177430c8cfa934f 0x21f278cc6490c8e 0x30d4782487d8866 0x22044774c3582c6)))) (q (q (q (w 0x398c43e48818aea 0x15d436a4f05885a 0x35fe1b98d7e8dab 0x1f424d3c575134d) (w 0x1e7278eca3d1606 0x21723cec6eb1312 0x74c78b4d099a12 0x36f66de88f09e2f)) (q (w 0x3c764788f1d11dd 0x28545818e9b1d3d 0x7c44bd4a158c9a 0x244c40e845d0592) (w 0x25ee1b68f1d142a 0x2c4c4bd87d311b1 0xeec2908ee709da 0x263c25f855f0866))) (q (q (w 0x1b4c77547d389ca 0x160433687830cca 0x25ee1b681f116ee 0xb7c28489871cc9) (w 0x19b4331866508fe 0x100c58187d10d2e 0x28562ba88ef06da 0x20743368b69108d)) (q (w 0xdb42ba87350ace 0x1f4c4c78597142a 0x159e29084e509da 0x204c46c897b11c1) (w 0x13944c785210ace 0x15d43e9859709da 0x25ee1cb88928acf 0xb041368dab1015)))))) (q (q (q (q (q (w 0x206c3dc85fd072e 0x1f5c74f4a158aea 0x14843d781f1142a 0x159c4c78cc109da) (w 0x10cc21c842d0fa6 0x159e25f84e50abe 0x1ee43e9c2c911c5 0x7c41b68a670582)) (q (w 0x14842b3881311b2 0x139425f855f0866 0x23c22b3c57509da 0x2f1c16087b90592) (w 0xdb40b181d9134e 0x148446c8853102a 0x263c25f855f0866 0x3a8453d49a789da))) (q (q (w 0x263c2768567134e 0x159e2ba84e50a42 0x238a4d3c60504d5 0x1cd44114a1588ba) (w 0x139447a852109da 0x250a2b3c5750ace 0x3c6c47747358aea 0x5641b58dd29287)) (q (w 0x23bc41a8d9504ee 0x74c4294b698aea 0xfca5bbcecf106a 0x2d5c2b04cc18c2a) (w 0x36ae5c385950872 0x20ca608c3b31821 0x138c4cc4e9b83d6 0x7ac41f49a19342)))) (q (q (q (w 0x29ee2ba8a7b0fae 0x20f448982c91681 0x56413b8dd29683 0x139447788351b2a) (w 0xa8c3dc4ecf8aea 0x165c4de8319071a 0x19d465a834515e2 0x158421c84330ace)) (q (w 0x1dda773c4e5097e 0x117474f4b039606 0x1aec2c0857f1dd7 0x2c0c5a04f1b8aea) (w 0x3b3c2768ee71e36 0x19d425f8cb506ca 0x2c0e290856709ca 0x15825a0c1591619))) (q (q (w 0x79453382c110fa 0xd9446c85211066 0x159c33a84bf196a 0x15d4276881309ca) (w 0x14843e9ca670fa6 0x19d425f8cb506ca 0x204c41981e50ace 0x139458188d909da)) (q (w 0x27cc5a14b038aea 0x13a42b38b031d9f 0x199c4a587229607 0x366c136831906a2) (w 0x25ac2ee85fd13fe 0x15d40ac83650cea 0xf142e483e68e47 0xb3409d873f08b2))))) (q (q (q (q (w 0x1c8c4788a79074a 0x1b8c0cc80eb01da 0x5640f18b0d0e56 0x21cc40a883511da) (w 0x19d427288e91176 0x3ae2ba836509da 0x1840e581cd14cd 0xf1c16b8287012e)) (q (w 0x199c23f8b01186a 0xb046b7826d0632 0x17742fb85fd13fe 0x19d41a2896b1aae) (w 0x2d02076c57506ca 0x7c4533413b8aea 0x4ec401883f0592 0x3ac0768f1b0eee))) (q (q (w 0x15d41b284ed0cea 0x7941b287d281d7 0x236427688131066 0x10cc21c842d01d6) (w 0x12fc65a85610836 0x159c5818dab0cea 0x3b62ba84e50a42 0x3b42ae8d5d1685)) (q (w 0x3b62b384e91606 0x209209dc575125d 0x66678b880503c6 0x239a1f3c33f1025) (w 0xcfc44e45678d6a 0x36e23e9c81f0e47 0x37dc4eb492f9302 0x252e2ba891310ba)))) (q (q (q (w 0x26063fc823d0fd5 0x15e24ebc45f15c1 0x20c36f4a79820e 0x112c2848c5b0092) (w 0x160c3bb87471306 0x20e2ba840308be 0x22da36fc57513ad 0x3bdc58949d78f5e)) (q (w 0xb4c16a8cf495c3 0x2c0e2ba8e149603 0x2c364548575176d 0x148458684ed15a9) (w 0x3b427288a9116e 0x3222589c395161b 0x1394290898f174a 0x32242768ea09683))) (q (q (w 0xe4c58984e51682 0x11744894b0d961a 0x15d4227844d0806 0x2d066de88f49627) (w 0x350a497c92f1479 0x227442e881f020e 0x77c36f4bb78aea 0x1b7e0ee885883bf)) (q (w 0x21f42fe82c11b6d 0x227261ac42d0872 0x32326aec90d047a 0x190c386858b0b8e) (w 0x10e42198c350bee 0x384c3b74c35885a 0x13b4783476f9096 0x2ee26dbc88b191b)))))))))) (q (q (q (q (q (q (w 0x3b46db4dbd8aba 0x1f762ba87dc9b6f 0x36da70ac2df0cd5 0x16a45ca4ee7872a) (w 0x36ac5c38b570aaa 0x1fa25abcb0d0b2a 0x23c26d5c82503ce 0x212278bc83f03d6)) (q (w 0x29f278dc89303c2 0x7a45334a7d8aea 0x3c762ee8d9283d3 0x361a78fc5d91b25) (w 0xe141c08c69067e 0x165c1aa89bc9e43 0x12fc65a8f211e3e 0x2c3427286751b6e))) (q (q (w 0x3a966b78ea49e3f 0x322278fc4ed1e3d 0x7a62ba8a3b03d2 0x7a2790c5dd0c85) (w 0x3c846008d9318f2 0x35bc2768ee70416 0xe041c284330876 0x32d42b083650d42)) (q (w 0x36dc29084e5097e 0x3c7c1ad8b570cea 0x26ec6de41e9961a 0x2c346db81e9070e) (w 0x22a41cb876e83d3 0x7a4586882d1342 0x36f407688b1114e 0x1dbe07688ad161a)))) (q (q (q (w 0xb04709826d0e11 0x10b443e83970bfa 0x22cc1648a6696af 0x15841b286a116ae) (w 0x26340f584bf196a 0x148441689a11152 0x7a43b780ed0cea 0x36f22b0c575161a)) (q (w 0x2c340768561115a 0x36aa0f4c1e90726 0x15d40df45618fce 0x70e2ba81c2837f) (w 0x1612266c5750999 0x15d42c045858aea 0x7062ba81c08b03 0x14320e2c5750389))) (q (q (w 0x15d4285450d8aea 0x14262ba85088a17 0x15fa2c1c5750b05 0x15d4268457f8aea) (w 0x134e2ba84d289a3 0x143a267c575099d 0x15d4225450f8aea 0x11362ba844c8897)) (q (w 0x113a224c5750891 0x15d44f8444f8aea 0x1f9e2ba89e68edf 0x299a456c5751309) (w 0x15d423449858aea 0x26862ba8a9a88d3 0x2aba357c5750d5d 0x15d44aa49e78aea))))) (q (q (q (q (w 0x1f7e2ba87de92ab 0x124a4f8c5751579 0x15d458444938aea 0x193e2ba864e94cf) (w 0x2f9254dc57516b9 0x15d455b4aaf8aea 0x2af62ba8cee956f 0x33b24a3c575128d)) (q (w 0x15d46274b098aea 0xbf62ba82fc96af 0x35325aec575179d 0x15d44a24bcf8aea) (w 0x2f962ba8d10928b 0x363a4bfc57512fd 0x15d455d4c018aea 0x313e2ba8dd29577))) (q (q (w 0x36ba5eec57517b9 0x15d46fa4cb58aea 0x28de2ba8a3699db 0x38d23dac5750f69) (w 0x15d41b84cef8aea 0x34462ba8e2e86e3 0x32f2319c5750c65 0x15d44d74cbd8aea)) (q (w 0x34fe2ba8d3e935f 0x2bca57fc57515fd 0x15d47444af38aea 0x363e2ba8e6c9a9b) (w 0x259a6d5c5751cdd 0x15d458d49678aea 0x339e2ba8ce69637 0x2ac26a1c5751a85)))) (q (q (q (w 0x15d46114ab18aea 0x2ea62ba8ba89847 0x2ab24d6c5751359 0x15d43bd4aad8aea) (w 0x37ac3118c4a8aeb 0x312452a477b9a5a 0x26b608489ac9b5f 0x241427a89991b5d)) (q (w 0x36bc35a891c9b5f 0x36de4828c409b5f 0x26a45fd4daf9b5e 0x374e6f5859697f7) (w 0xcfc4504df58c2e 0x24b2717c6b51046 0x15c0da81990d6a 0xe4c17f80fb072e))) (q (q (w 0xa8c1528e631c5e 0x13e42728d6f1b52 0x15e2cb84f517f6 0x38ba71ac76109a1) (w 0x2fec27c805705ee 0x165c2ee8ad709ea 0x37d43238af10c86 0x199c3318a5914aa)) (q (w 0x323c424405793ca 0x1ad446b49e59b46 0x24443db84cc95af 0x2b5c35a87b79ac2) (w 0x13942cb8c710b8e 0x2fec6f585a50b16 0x323e02b847f09ea 0x9326fac4e51dfd)))))) (q (q (q (q (w 0x7fc1cc4e2f8666 0x398e3f182d705f2 0x3ec0da83950411 0x8b415182d30606) (w 0x11401942099cc6 0xe5c19a8da9013a 0x86c717820905ee 0x144c20686470bba)) (q (w 0x13e421784311836 0x13941ec80e717f6 0x3bdc52a858909ea 0xa940cf807c808b) (w 0x1f6323843f016e 0x6fc04ec6b510c1 0x27942678763129e 0x17743f182f70466))) (q (q (w 0x71c03e86250d12 0x11428d814b06be 0x162452a81cd16da 0x13d45fd84f91dee) (w 0x15c3328df508fe 0x1162728c8f10f2 0x11602289f314b1 0x208a02bc6b51141)) (q (w 0x1ad4488407d8d6a 0x71e2d28a58833f 0x2282104c6b51211 0x134407e810b0672) (w 0xf042f5879f0eba 0x170c13b858b0cba 0x22dc444825f0b7e 0x1ad456b89171046)))) (q (q (q (w 0x33f433c84f909ca 0x190c30184f517f6 0x11434385ab14b2 0xe4c19f8056866b) (w 0x13e419a86b51046 0x29544f584f517f6 0x11434385ab14b2 0x8f44d984d0866b)) (q (w 0xe5c45044318216 0x2240f68431125a 0x22246b082d51002 0x1ad456b819f1046) (w 0x343432186250582 0x13e42728a5914aa 0x3a045e884cc8c4b 0x1c34390875d0296))) (q (q (w 0x3ac445b82bb13aa 0x396c4304909922e 0xcd431249b39ac2 0x19e42d584f517f6) (w 0x1a1c63880450d0e 0x2a4a022c0450b56 0x113a19ac8790cf2 0x112312c3c90e96)) (q (w 0x15a022cdaf09de 0x67c21889090726 0x2242fe86b50582 0x67c1e4880117ae) (w 0x4318d6a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(16,515043509127709532471063355532),(21,127008760782983),(24,1040418382992457758),(26,82209907429036953385967623),(32,900811744359817350),(34,1085491220019421298),(43,138550679969846),(46,129207784038539),(52,16616688715103144019930474951534026758),(53,13651113095330943262770),(54,386605299826214757733571640212996262854666),(62,138548666703896),(65,1427393349677757698621325772357443631056125969),(78,138549069357086),(79,12987070831177098764368),(85,31738066224962816010682402),(107,8117414157133615882380),(117,1551067343103759487563767204233376095373137559952531488827),(118,1094496220117393467),(141,118477903405421912725274630),(146,716156463526002742),(154,963870386017198219),(157,70372771102752),(166,123615100178952994481725446),(180,1338782645162543749576811622776838),(182,1825580289944514897476308764278790),(187,7896048723000072126550),(192,8855279415932480438384),(194,1080980472493310064),(204,86871888822305),(206,8412710711340798935190),(207,138553901195366),(213,62871116281940435107168392),(221,856757874586225719177164103711),(223,1288047087694594070),(224,1288047087694594062),(225,1288047087694561294),(226,1288046537603203086),(227,1085492319867273425),(231,8855148809893817745441),(239,4722803382616001339409),(244,133605495619799),(247,9298239962829606887517),(260,16913309825),(267,91819019944070),(268,94018043199622),(269,98416089710726),(270,124804368777350),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,99515601338502),(281,117660227911766),(284,14362820694),(289,10847144912192706764806),(293,100066833784966),(294,126456052383911),(295,1085493967993495686),(297,282282671486287045049480118303),(299,891425031278863905493223137352),(304,15436406921),(305,9335151509361906786461),(308,128103306305670),(309,1630362445917413435),(318,10994736881380184383498),(323,102266125508746),(324,128655344107691),(325,128654404575370),(326,128655344099466),(331,91282533294887394091450382),(358,15089945614031377539106),(359,10551929453568162258958),(360,1657395039200706577),(365,16107577488),(366,1058466323049431179),(376,1338782651207984607975840436797446),(377,4317051569788667977746),(382,4722884455657577693222),(385,837769598330101906),(386,1089973376620331187),(387,1089971177462849682),(388,1089973376486105234),(389,1089973376620322962),(392,981871590654828571),(395,35365286590338448249724962),(398,1103507265045233832),(400,76473265944723920562520220),(410,601707776203323071161389383848),(421,7505387856700126030729720984199195),(429,1139544312159944886),(440,21270183481367067735327128899945775135),(446,2515266397298923014271456770277404),(464,1026944424863801489),(472,14794739153262386675778),(483,1139543208419901470),(490,1612345848116207671),(499,119856968712247),(500,1044962122311319761),(503,62871485144761566481203340),(505,132506990485680),(506,435805674616520401644369838214),(509,138554573168781),(516,12175328519691929477130),(523,73148646149317537614151818),(530,13429788193594314203180),(536,2810215159788695154709366904024699190519717913),(545,963221926042033300958429331471),(548,183623811153990),(549,183623811153934),(550,183623811121166),(551,183623408467982),(564,1585329197751205905),(566,1026944424528715921),(569,1026944424327389329),(574,131955691233424),(584,12470404365078758055954),(585,103375628089504463476916294),(598,133055538421906),(605,8966135553199758000274),(610,9335115476167445512380),(614,188022327492678),(615,188022327492630),(616,188022327394326),(617,1540278906820018198),(620,1630359),(632,8892357587952867737753),(644,1558296054712647754),(645,1558296054712647706),(646,1558296054712582170),(647,1558295504352788506),(648,1099011915513610422),(669,2028478672963555933725056765018140),(671,1026944424931451080),(676,66196547657538609962229900),(681,8301994203254759858316),(688,86871888756769),(689,9298172442926029996188),(691,138553095888986),(692,1504258906900848657),(693,4169401060401896218646),(694,38689205256323997699883030),(695,1135039612819210412),(696,7017998479299053705291418459914246),(697,10551947470165694996497),(698,542278793643060787966137073686),(699,3210048751038095417370),(700,70370891915286),(703,1585337444088905808),(704,1585337444088905760),(705,12987084341976316379168),(706,1585337444088807456),(711,194620672491619),(712,194621209395299),(713,16242262243),(715,15705358563),(716,16242229475),(717,10551929453568162258970),(736,1044962122311188519),(742,15570804917),(743,1621357445551554600),(751,1085481872895901865),(752,1080992019110232232),(767,129207784546474),(774,73451135930705171694969046),(775,277331515939561726010775109666),(776,2515288693821595256373964144181282),(777,13429788193594314162220),(783,1058458625931321514),(786,3837386691975114735630),(788,626471413208890032881357258924),(789,1135037413930541228),(790,1135039063399170220),(793,4722884455657577725994),(807,7708172398800220013494626989596701),(811,123323641973908741550309414),(824,1675403390463148084),(825,59485224696296469153607600217912557602),(829,76473524289237686672859340),(833,9335156008563756302517),(834,1135041812513849524),(838,152227352245898735853438920788771769869130442695315312653034463304),(853,1139544860908814445),(855,3539072),(862,14351864145614343323654),(863,37783101309053563100954672),(864,14499438098204019736582),(865,14647012050793696149510),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3449143),(871,3023169),(872,3514655),(873,3547451),(874,316950433158366403938015133756),(876,3481873),(877,1139544312159510685),(878,3186971),(879,1035914782559182865),(880,3318043),(882,3416349),(883,3514653),(884,3121439),(886,2810143),(888,963869287847886934),(889,8892357587952934846621),(890,9298240006262598221958),(891,14647165183078376472610),(892,14794739135668052885538),(893,3187043),(894,50180425894264476946820392258879422498),(895,100066228912182),(896,3186987),(898,14647165200672710262850),(900,4722636725238385344526),(901,3984978645767281836046),(903,576517380843585550),(905,3547439),(906,12322934004627232448526),(908,9335151504965135564988),(909,2029367051181713702926),(910,3547447),(911,3383611),(912,3947873480190300733454),(913,131953610063897),(914,14020592919508079575100),(915,14020088509750865256508),(916,711649014735487006),(921,3547457),(922,3383424),(923,2028448957264014187361744988487686),(924,3318099),(925,14942313105852063088706),(926,1035908187906162790),(927,15052993570294320398402),(928,1089951383434608754),(930,72846451628433328498606256),(931,3383631),(934,3481935),(935,3514703),(937,3187027),(939,1080944184179867760),(940,38689205287875585987837974),(942,3449175),(944,3514711),(946,13356005721448725102666),(947,2842911),(948,3039579),(949,3948044635120968810538),(950,3514715),(951,576478346570022926),(952,2515266406971510306941989988876316),(954,702641815480746012),(957,8929309626191293317293),(959,508966138031079456),(960,1090000867430719627),(962,576514080697958417),(963,222108463186019),(965,2941249),(967,202317723697249),(968,3481959),(973,3383659),(974,710651029405472784137509625887),(976,1085495067773632685),(983,68725987041312),(985,8265127720761850642528),(986,563012083009585200),(987,76170812696499079376199762),(988,132505983910064),(990,3416435),(991,35063092006408789468790858),(992,203962628521998),(994,35365286459720864111280180),(996,1135035757280059467),(997,3449191),(998,12322906983029065572432),(999,11585118278274758623261),(1001,131953610391664),(1002,9298212975316300472413),(1003,7584096348),(1004,1540294301392265303),(1005,38689205305889981880049678),(1006,3440768),(1007,3473536),(1008,576523981134979159),(1009,1026919683100868776),(1011,1771058585456223633422),(1028,684627416971264024),(1044,1558304301049856026),(1059,576519582350270546),(1074,819735405792378934),(1076,837749804301860922),(1078,14315123807345938333762),(1080,981864992377716826),(1082,1008886590141939808),(1084,9003105606939157643476),(1086,132505983885488),(1088,70730425165314363635752986),(1090,14020102025498824769565),(1092,1135006073687965820),(1106,166029477363729),(1110,68722698223645),(1152,117659959287894),(1167,13429788191944845393964),(1168,1504264404458881094),(1169,196819561537603),(1170,196819561537571),(1171,125358554357964),(1172,3383583),(1173,2629919),(1174,623991300930377615588065247264),(1175,38690238422652148917960736),(1176,86441553801713007995387935),(1177,2941215),(1178,8264979067335235330075),(1179,1094503917638443206),(1180,125358755643545),(1181,3383599),(1182,193520556703775),(1183,14942159955973921456143),(1184,2028404386284037923462673126735878),(1185,1053965468308422689),(1186,576514084792041504),(1187,70375254392864),(1188,47524525795838076039905005912702836762),(1189,326709956584934163515319547520532980408334),(1190,125358554357963),(1191,3547423),(1192,1360143716006101034),(1193,8855419025868775497821),(1194,3506304),(1195,2482463),(1196,1080949679992578107),(1197,10551947470165694996494),(1198,10551974509357457203214),(1199,1360145915297792014),(1200,166033839439910),(1201,123155906691105),(1202,601707171482019217629267410998),(1203,1771076599854733148174),(1204,139104596893867),(1205,1139543212648366288),(1206,8412728728488691105946),(1207,139104530088114),(1208,3121505),(1209,963850593868234838),(1210,68915265661081574567952523),(1211,3514721),(1212,1085492868750647441),(1213,123155973406774),(1214,123155906568222),(1215,360328655341436942),(1216,1035927979517337616),(1217,3383643),(1218,436899745416740896),(1219,2842939),(1220,3416379),(1221,2580767),(1222,123157785616442),(1223,16913268865),(1224,123159933100122),(1225,15101141145),(1226,1134987379708313724),(1227,1094498968963309715),(1228,1139536065151606984),(1229,1085491219281461263),(1230,3481903),(1231,4722636725238116909070),(1232,10551803340134145040406),(1233,247607957310063223078872481798),(1234,9335137998015014060236),(1235,13356005721448725045307),(1236,16980418780),(1237,9335065931623943520416),(1238,3210048738393644548121),(1239,576517380843634702),(1240,1950115267191635982),(1241,76170812849632461084426265),(1242,2810191),(1243,1139536064883155144),(1244,3416445),(1245,16980418748),(1246,139104530219186),(1247,1094504467595583658),(1248,2892111),(1249,9335137994166656278737),(1250,3416411),(1251,2842967),(1252,1135035207524417638),(1253,2744607),(1254,1049456368438526038),(1255,1139543210634641553),(1256,127558851551271),(1257,8486484121853924925523),(1258,138548934582331),(1259,9297996736012726255648),(1260,1035930179346415677),(1261,1089973374874959933),(1262,8633787858466026315806),(1263,990912328639144093),(1264,8634085096041432768608),(1265,66196252509633430609363084),(1266,963870386419859479),(1267,3408000),(1268,9334975834338937225364),(1270,132505111175335),(1271,8486340030308973068315),(1272,576493191252230170),(1273,229),(1274,132505111437488),(1275,16174882992),(1276,3481969),(1277,1414199006430904346),(1278,1135030266030686301),(1279,129206173802669),(1280,1058472916629209118),(1281,11585118287070851473434),(1282,120410080493651),(1283,1135039063399309484),(1284,3449203),(1285,1035947773277192231),(1286,1135037413930442924),(1287,1085484072388919469),(1288,2028404384168011861222355525255174),(1289,264949393987766173110248816646),(1290,1080983763846643793),(1291,1360145915297710094),(1292,50780788071051228687237254),(1293,111829881547431942942285874),(1294,990912328639144095),(1295,1612345298024710199),(1296,129207784136843),(1297,1139543212648317098),(1298,1139544862318485724),(1299,13651108582383788974135),(1300,3481963),(1301,139104060407989),(1302,11585073225236054728730),(1303,8597002492448422625334),(1304,3416427),(1305,1360119526280503334),(1306,139102985756733),(1307,576519580202524722),(1308,1085497268072218825),(1309,16107307057),(1310,14020088508102268911676),(1311,1094495120404332698),(1312,13577366650333239574576),(1313,1914089222441615402),(1314,118211594215559),(1315,125359158296776),(1316,15302631633),(1317,1035946125889290383),(1318,120410617782426),(1319,134705476894920),(1320,125359426822348),(1321,1013430876397363357),(1322,15302664396),(1323,125358554316999),(1324,1085492869623087313),(1325,1998953),(1326,1085497268139327537),(1327,123709823721632),(1328,9335137983717805637662),(1329,1288079525166710815),(1330,14362927238),(1331,576478346570055702),(1332,1139539913039519898),(1333,133605831188693),(1334,1094498968963555482),(1335,1013430326775750810),(1336,1139544861244612796),(1337,118211594494102),(1338,10551929440923711389721),(1339,2028481148239060909712996319707142),(1340,576490991020924953),(1341,1080949681066614876),(1342,576511335945879578),(1343,11585118260681968443421),(1344,563003285842837578),(1345,2028466291749552949036331521163270),(1346,1085494517279621265),(1347,1099011915513651410),(1348,1053963273782313164),(1349,132506654998704),(1350,1135007165749616694),(1351,1414162721943052317),(1352,125359426732185),(1354,76171219020335037466517712),(1355,8670996659617572462762),(1356,2730433392477196206094),(1357,183624683593798),(1358,68916704768357243251392650),(1359,12765709902292852490266),(1360,1139539913509396685),(1361,12765709907790813421594),(1362,34759975013172765759053838),(1363,1657386792527921249),(1364,307042983687456028022492430370),(1365,126455716831366),(1366,4722776342873476685846),(1367,72846303590546747498651680),(1368,576529478289981469),(1369,4243215057748434173978),(1370,15200693646216236204092),(1371,72846303590546747498659872),(1372,1612345298024849463),(1373,576493741612089370),(1374,100954161410866409458188302),(1375,133605831123154),(1376,9298244509318241714380),(1377,14315123791400871985186),(1378,127008761110697),(1379,133605830877365),(1380,1044962122311327955),(1381,119861130453138),(1382,8966176093294126874824),(1383,1044962122311319752),(1384,139104530301148),(1385,129758143275051),(1386,837753100084658209),(1387,138552827453526),(1388,9298249016216269521063),(1389,133604757135541),(1390,1058466873409683661),(1391,37783101295536165739692064),(1392,9298244509318174712016),(1393,1612416766616289350),(1394,1062978719844090060),(1395,9335151509363786260680),(1396,9335151511563212128465),(1397,12322934004627232448586),(1398,103915862712458),(1399,132506654843053),(1400,132506990731472),(1401,576478346570022929),(1402,132505379643537),(1403,9335151511563212128460),(1404,8296213655892576140887563882840074),(1405,15089999657227509891106),(1406,2028456387322249135360833805762570),(1407,576493741612023834),(1408,8892168412026620747834),(1409,1292603468309823520),(1410,1013430876397346961),(1411,123708816728209),(1412,68723436568618),(1413,68723436552224),(1414,1135040711592984791),(1415,127000640020519),(1416,14020088508102268911645),(1417,100954161428872561898864654),(1418,120960976576539),(1419,1040449725516931207),(1420,1094503367077224661),(1421,1504255606821888014),(1422,129207783759947),(1423,9298240006267967611082),(1424,76171292834334579537576138),(1425,247615514129584100224161562642),(1426,3874208114831176294440),(1427,4243237584543737929815),(1428,990912328102273183),(1429,2535581007851665260734022372622370),(1430,13577366650333239771233),(1431,76473413581748347780825288),(1432,4722803379867155169302),(1433,1139543212648267957),(1434,544757697290793403921059741836),(1435,1089990971020664967),(1436,128457260727661745998151750),(1437,1062978719844114637),(1438,1139544860908757149),(1439,7383693401798483610300883088785451),(1440,9298240005718076661856),(1441,1139536064882999453),(1442,1058458625931436205),(1443,76171255918323485374070989),(1444,16980476117),(1445,1085494518957662409),(1446,127008761372873),(1447,132506990485703),(1448,1040455773166428295),(1449,1540414696841625607),(1450,1094504467595583690),(1451,12765561280206010277917),(1452,1044962120432017577),(1453,1044962121573015718),(1454,576524531696156754),(1455,127558852821063),(1456,1058466873409265803),(1457,1058466873409249419),(1458,990912328638914717),(1459,168229171781655),(1460,579423646274939418348540878907),(1461,100616455241779),(1462,1085496717980950733),(1463,1067478468093370536),(1464,62871706699349633019265160),(1465,13318999609771288756258),(1466,1026940575969542290),(1467,123155906789409),(1468,8892371093253520957623),(1469,103916332474506),(1470,8966104026352293486731),(1471,8560081976655523029137),(1472,139104060137653),(1473,127008761258150),(1474,1139540462862295195),(1475,8966180598543021744346),(1476,139104396075209),(1477,8929215044004330766538),(1478,8929282601297611768013),(1479,8892357587952868163744),(1480,4722884455657577832503),(1481,1135030266232520905),(1482,8966176092744169717964),(1483,1135039612953428137),(1484,1085481871217631337),(1485,8892357587952868188320),(1486,9298244509318174605513),(1487,120960977158219),(1488,128654740119690),(1489,73148646153823890047664332),(1490,70375254491168),(1491,15302492313),(1492,70376328273952),(1493,1026942225773822109),(1494,1900661),(1495,1044962122311057576),(1496,1139544862318362829),(1497,1085496718383489169),(1498,12618090908207934595091),(1499,86447051359343370377756704),(1500,15302582476),(1501,8670987640872774353051),(1502,1540294300586926150),(1503,127558852821206),(1504,8892389116998885998797),(1505,1139539913106604205),(1506,1094495670428213395),(1507,1441220604195110944),(1508,16980443317),(1509,1139544860908806325),(1510,139102986395829),(1511,576493191117930525),(1513,1139540462862180509),(1514,1139539913106366621),(1515,97318256050320),(1516,129758144053347),(1517,1062978719843696715),(1518,10551803352778528759833),(1519,131951059804241),(1520,9335147005764158841032),(1521,8892393620597372199057),(1522,100953939833753197487767566),(1523,1135039612953878729),(1524,139104597278893),(1525,12281397278),(1526,130306826453197),(1527,1139544311690125527),(1528,1085497268139303115),(1529,8412701700842472407194),(1530,1914087023150121030),(1531,1999049),(1532,1139544862318100653),(1533,9335147008512400982216),(1534,76473524293737987362676936),(1535,282282369181081190045405478946),(1536,86446239585456102966550542),(1537,1099001469213524120),(1538,1058470170803519626),(1539,112443752373284640605765714),(1540,9335115476168183742664),(1541,9335115476168116633800),(1542,8412701696994047139994),(1543,13651153627726985224245),(1544,1008927827197239452),(1545,6368958896100940945218756199923752),(1546,125359158288584),(1547,1139544311152943261),(1548,1094495119531794579),(1549,9298244509318241714379),(1550,1139543212648333516),(1551,851282596369686674),(1552,1666430276136091730),(1553,38689795660256484878843936),(1554,1044962120432017543),(1555,950361788171845811),(1556,100067437764751),(1557,1067478470241165512),(1558,16376455337),(1559,1540294300586926102),(1560,5903674262249538740366),(1561,1504264404458881038),(1562,8892389110950228975654),(1563,1089996469250515146),(1564,1139544861982884049),(1565,1139536065151500448),(1566,100066161770511),(1567,1139544312226742453),(1568,132506453811409),(1569,72846340947973834312122568),(1570,8634103168172088197320),(1571,134706349572304),(1572,1139543211641536717),(1573,138554908754100),(1574,1292595222442418224),(1575,27808651491857247890653210),(1576,116009685147786),(1577,2150183023526277184971203076702218),(1578,6715331001493094449206),(1579,1080963969751326737),(1580,114852675792881974466011165),(1581,1558304301117038618),(1582,123615100291544634567647238),(1583,208915598639157),(1584,1747451634491203618),(1585,122407096840658888262115334),(1586,1026944424931295389),(1587,1819509228529131554),(1588,819754099772031030),(1589,16309305557),(1590,133606435250389),(1591,120960977551507),(1592,1085496718383677665),(1593,767614100285683726121861111835),(1594,1630361895557619754),(1595,8670987648019666911370),(1596,70427603630808318149271692),(1597,139102986313901),(1598,15638102220),(1599,8966176092744169734348),(1600,133605830910133),(1601,1139543210836074669),(1602,11585118287072999202845),(1603,1080950781651591198),(1604,123159732207712),(1605,9335079442422691332250),(1606,118209982709815),(1608,1008921229120831632),(1609,120410819149978),(1610,1026941125658214554),(1611,67707778714526292569571424),(1612,98416425255046),(1613,8966135548799832473746),(1614,1035946125889290374),(1615,1094498968963571890),(1616,73450582456316567458594962),(1617,16616688737389691836617105506075492358),(1618,8043748777478558138458),(1619,1040455772025569414),(1620,981868288160776225),(1621,1139544311153205436),(1622,11806492700365230940177),(1623,8412701704141543784598),(1624,48060409819999336426815512),(1625,255045873673483131460744527882),(1626,28455182449),(1627,129204025663563),(1628,11031603344631304355874),(1629,1878064824006098994),(1630,70371965747238),(1631,29922832695026112912244742),(1632,1139543212648112304),(1633,1085492868750606512),(1634,1441220604194979857),(1635,1139531115805270173),(1636,13577871106269472759856),(1637,1089992620221554834),(1638,1035951071812124711),(1639,132506655146150),(1640,11585118260682304167978),(1641,1139539913106628796),(1642,8634058074443668545626),(1643,132506990543049),(1644,10604380175),(1645,85772108693537),(1646,13577380161131920097297),(1647,576514084724539421),(1648,1008885488952279121),(1649,1058469622188712090),(1650,8855274911783164182555),(1651,12987084357369814319133),(1652,1085496717980573866),(1653,16913399937),(1654,563012083009732650),(1655,68727060520992),(1656,9334975841487306236045),(1657,1089970077414260850),(1658,837768498281513018),(1659,8707800051580771631158),(1660,1035914781552861214),(1661,810742502202261534),(1662,9298244509318241452204),(1663,1040455773099180166),(1664,1094503917571063974),(1665,1094503917638443174),(1666,127004733890631),(1667,1139539913509134509),(1668,8855491084563197567006),(1669,123159598211216),(1670,8892375604000980631728),(1671,1139543212648366256),(1672,4722803382066648186909),(1673,8301958174457740894356),(1674,8966153565944704819334),(1675,139104530301116),(1676,8486321992267675230262),(1677,247615514129579596624601300998),(1678,9335151511563211866284),(1679,8633778846318163615771),(1680,1099011915513610421),(1681,1085496716369961130),(1682,990912328102027403),(1683,1139544861982433437),(1684,8892141388778314014750),(1685,1139544861982810317),(1686,132506990731440),(1687,1896078671618916402),(1688,7490215850328657715346),(1689,1630362445917470779),(1690,9298140884736309698590),(1691,6510313497),(1692,8043744303020015943879),(1693,1080963972637270070),(1694,8412728727934975844506),(1695,3800421136335905357838),(1696,129206643695786),(1697,157232310509590),(1698,711652309847171095),(1699,139103523446972),(1700,1026944424931451095),(1701,1288047087694594065),(1702,53330273763357),(1703,1013430876397363345),(1704,13691691161),(1705,120406858768467),(1706,13208386729564038815782),(1707,1139543212648169648),(1708,1134986279256858705),(1709,119860794843274),(1710,1080990366620844071),(1711,16175112368),(1712,1135033558256771143),(1713,1139544861981777981),(1714,1062978719843827884),(1715,9298240006267967209642),(1716,103372086810108647520862230),(1717,9298244509318241714317),(1718,13651113095330339184727),(1719,124806650757288),(1720,1026919682631073959),(1721,1089950282312196177),(1722,1085496717980688557),(1723,1099011914909573335),(1724,990912328102273181),(1725,34563579159943353538542336342077063198),(1726,1080992565912535083),(1727,73446966471072129072193565),(1728,1612345298024849446),(1729,138554707345588),(1730,968361341193633816),(1731,810742502202212376),(1732,1053941280395296874),(1733,1026919682631098536),(1734,981870484633411611),(1735,7583793184),(1736,1085494518957392040),(1737,16980533480),(1738,1008926170479853643),(1739,963853886832238615),(1740,1053944579600334891),(1741,1008905284121591904),(1742,37222846517226809697148522232261279888),(1743,711654509138894875),(1744,7896044219949998620695),(1745,963870386016215063),(1746,1288077324331507737),(1747,9335147000265929572564),(1748,8892357563211104788625),(1749,4722884429816101527578),(1750,8966144560948835467414),(1751,1090003616075358322),(1752,1504258906229653535),(1753,411077715929231053555777610326019267510278),(1754,123155906297871),(1755,1090003616076013682),(1756,1441222257086529568),(1757,11437247068317056942099),(1758,1139536064883122333),(1759,1139514620849135674),(1760,7564011834922329391252),(1761,41875225666782005104206695762565955729),(1762,129666223386726832070721558),(1763,91282533493058972573630478),(1764,13356005721448725102651),(1765,837769598330101899),(1766,72543223797119520225738892),(1767,1035914785915191329),(1768,1504258906229702670),(1769,134156593742051),(1770,32342123247851514003447825),(1771,963857187447382031),(1772,122408351372412926619615298),(1773,91284894117785883143143462),(1774,1914089222441812010),(1775,133050571571215),(1776,123315045737123898500644930),(1777,117658348077071),(1778,576493740471091217),(1779,8560329705972183736487),(1780,117570471193471488694116358),(1781,16376537319),(1782,117658012614742),(1783,123709420126263),(1784,1135039057962598461),(1785,76171219020335037667475627),(1787,8855419025868774957083),(1788,1085496717511073962),(1789,13466420430076284846086),(1790,1026944420635943057),(1791,117653515804703),(1792,117570471175457090184601610),(1793,123314123386407213708361757),(1794,9335137998015349260457),(1795,1585388572453380128),(1796,130307430523033),(1797,139104530170044),(1798,123159664664662),(1799,76473450448211049077776560),(1800,1139544311689871517),(1801,102265185058831),(1802,133605831098419),(1803,4612167954171158814749),(1804,8043744286519219970071),(1805,12765583798204147130397),(1806,1139536065151606937),(1807,112443752373284640605503538),(1808,14315123791401408888866),(1809,224307486441571),(1810,139102986346675),(1811,1139536064882647193),(1812,1085492869623152800),(1813,8117526762517664342156),(1814,72845455256526777952116878),(1816,132506990731345),(1817,76472675437228434505547921),(1818,235851083202582),(1819,117570471193476436697694214),(1820,2535548817784198423396314847182882),(1821,29922943411521552621125642),(1822,108816532138533191453835302),(1823,16616688732437931716369072554770653190),(1824,1085496718316380305),(1825,30225580726326077035995175),(1826,108211921663782136048042022),(1827,1026944424058552477),(1828,1085491220019667089),(1829,503638508409663170661393010583121042931746),(1830,61479310108601461262377078136464834594),(1831,4126065276986384654138953477574499029129510946),(1832,1139544312159985846),(1833,1139540463197847709),(1834,837755302798901281),(1835,9297978721614216740896),(1836,157783140155406),(1838,12323560027517237338186),(1839,66498483964537087903039633),(1840,6678442016945168629896),(1842,1414189110893436978),(1843,8892294512816187121750),(1844,1139540463399346364),(1845,76472675473257231524511897),(1848,117657408552975),(1849,13429788193594314154028),(1850,127558852616358),(1851,85771571437601),(1852,1598832846787977250),(1853,16616688715104353277841031299877453839),(1854,68916483177718935928864908),(1855,64684505060910222651138134),(1857,1139540462795194525),(1858,1080962878159519856),(1859,111829881506892948957519927),(1861,5111711970866114490478215791067284),(1862,9297870667660967288857),(1863,71635238106271946609098888),(1864,122407096840672632358789126),(1865,19109680895795185690677187267669344262),(1866,1139543212379734221),(1867,1049464069583937707),(1868,13208386729564038815799),(1869,981870487184031777),(1870,9335151502765776666776),(1871,1080947480969617441),(1872,86871619936289),(1873,1080990361923018823),(1874,9335147001362890719400),(1875,1099011914909565142),(1876,9335137998015013798060),(1877,623995230898868868974619549850),(1878,9298140900131283918875),(1879,1085481873164558512),(1880,1135035761441079339),(1881,1080950778497736734),(1882,8043618171433854951451),(1883,599231896087867832412340388000),(1884,1053965467771551777),(1885,12322934004626560786446),(1886,76171182140359338062487722),(1887,8486484144393913065499),(1888,1139534415481405600),(1889,1094495670428688586),(1890,3947873480190300774426),(1891,138550747037726),(1892,5792966772361025167496),(1893,5132014178744612506526785484234889),(1894,56825306493165181198278796),(1895,139103053611165),(1896,1139531116342124698),(1897,1035914782559707169),(1898,5829828728713110102049),(1899,203417369329699),(1900,121510666264714),(1901,9335137998015013822650),(1902,1441249195926708256),(1903,133605830647955),(1904,123155504037921),(1905,104580717184511244448808986),(1906,5756041752418271895585),(1908,125904685375521),(1909,1080947479962853409),(1910,8707921659766498533514),(1911,9335151508814030446797),(1912,1094498968694874259),(1913,1053963273782313099),(1914,8929291605748087439565),(1915,16175112400),(1916,990912328303599755),(1917,1657395039200706664),(1918,70730203939511060128219166),(1919,132506655146198),(1920,8892393622247847886992),(1921,9298244509318174752950),(1922,1085496717645291693),(1923,102264782405687),(1924,1053965465220816927),(1925,1008926173902356513),(1926,981871586695659553),(1927,1053965468711075873),(1928,4169450608246953304078),(1929,981871590655082529),(1930,1053928081825472543),(1931,1080987066341130273),(1932,72846451538343741617324062),(1933,1008906382692761633),(1934,139104530342057),(1936,132506990543017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c02b823d1869 0x10c457a8335072e 0x1ad442181e31366 0x67c3dc86430bba) (w 0x319403e843915e2 0x13d427c8c1514aa 0x1146d78ad709de 0x1146d78b0d0412)) (q (w 0x14fa02bc0450b0e 0x82402b807d89ea 0x169452a4057808a 0x15442aa854310f2) (w 0x22ba0cfc4e50cea 0x15a19ac83b06e6 0x1166d78045033e 0x2b92218c87d077d))) (q (q (w 0x1fc22a8c46b0c76 0x21c0e1463b9bae 0x242603781ae8e97 0x25fa4d9c3c10899) (w 0x11324f5c40304ee 0x1132549c2bd161e 0x3bfa4e8c2bd13a2 0x3a52586cc710b26)) (q (w 0xe5c44f4b0f88d6 0x24ae49581c097a3 0x18da61ac151195a 0x1ddc3d88583084e) (w 0x254226442788c6 0x114c292858288c7 0x375e0a881c0991f 0x112c6f080510d91)))) (q (q (q (w 0x39640e14df58b06 0x396622e85849c5f 0x50421e8439036d 0x16120a0c4fd077e) (w 0x350c22e89290eee 0x12c40698736887b 0x396e12a82b88e6f 0x13c00d82551945)) (q (w 0x70415e82bb0196 0xc544a787130386 0x6c02786c89947 0x70415e82bb0196) (w 0x254494893b1a86 0x91c2ea8b7e9cc7 0x39b64e0858296ff 0x39be57882a71515))) (q (q (w 0x247a740c6191a59 0x2aa744c277178e 0x396c37e4ee784ba 0x1ccc65183a48dfb) (w 0x1b1c19d821e9947 0x8dc11d826f04ea 0x396e38982bd0576 0x6bc78fc0ad1d91)) (q (w 0x21f45234f2381e2 0xb2448c89f71e46 0x2043578e5b0582 0x2414064816f0396) (w 0x1aec44188c31206 0xe5445a8397113e 0x7ac42081f30ffe 0x217c0e681f11042))))) (q (q (q (q (w 0x25c3a04f2383c2 0x292405f4f258132 0x1dda794c1a91e4f 0x25e405f4f2b8e6a) (w 0x52407c81a31e5b 0x33243544f2f920a 0x5240d181a5017e 0xcf44d14cc99e52)) (q (w 0x24741b68aff1576 0xb2439a87b11992 0x4c01b8f2f1232 0x72c0a581710e82) (w 0xe5445a8f231e4a 0x1aec4618903120a 0x7cc3ff8397113e 0x7c441081eb1082))) (q (q (w 0x268e0e681e110be 0x27c59583e309a1 0x2caa664c6390c6e 0x1a6434b84cf0966) (w 0xcf4664857d08ca 0x1d84164836d0676 0x1f443d8895512ee 0x6ba664c6bb0e6a)) (q (w 0x241409f8ba70aba 0x220c4618cc9123a 0x49c46a80fd039a 0x5c40f987ff00de) (w 0x208408e81230e82 0x21040f0885f03e2 0x3cb2664c91903d6 0x2fa09ec13d01f2)))) (q (q (q (w 0x12fc48289790286 0x22d4664813d035e 0x1d040378171072a 0x268c08e81231e4a) (w 0x21043ff8397113e 0x7ac0f9885f1042 0x73448281e103e2 0x268e04a81c48e83)) (q (w 0x714664c6d112a9 0x3c9652480c69e47 0x6da794c1a9017d 0x170c48740b98172) (w 0x337422682350b5e 0x1ffc1658ddf057a 0x1d0427c88f29e5b 0x3cc64dc89e69e5f))) (q (q (w 0x1dc0d78147018d 0x3cce39986ae828f 0x23cc583890514a9 0x21040f687ff0e82) (w 0x3cbe797882103c6 0x6ba79ac3650d55 0x10a79bc06f02e2 0x9dc4f84f3987f2)) (q (w 0x208419f8bd09e77 0x3cd43c74bd189da 0x1df439989f9074a 0xb2435c85850f06) (w 0x13043a08f3588ba 0x13bc4794741897e 0xac42f647418e82 0x133424985b50a02)))))) (q (q (q (q (q (w 0x1d4c39d83e107ca 0xd044878c6118ce 0x114421182c11516 0x4ec3c88a290ec2) (w 0x1f7c4aa8947174a 0x13cc46a882103e2 0x13bc47986bb1772 0x1a8c353860306ca)) (q (w 0x1d0448c8a25122a 0x220c4618903120a 0x12fc26084af0772 0x3cf61bd8db88e83) (w 0x3cb64ce874d1e59 0x1da632c87690a1d 0x26d66e889b50fb1 0x302a79fc48914f9))) (q (q (w 0x143a7a0c47508de 0x1d9c2874f438912 0x2c362e88b0c8ecf 0x7e427c84e5125a) (w 0x19347238b07039a 0x82452a846b00ae 0x245a496c98f19d6 0x171c3db858d0bee)) (q (w 0x190c24489110b32 0x14fc21c856715e2 0x2b5c27a80570c9a 0x82452a846b09ca) (w 0xb5a7a2c98f19d6 0x10fc2ee82a5016e 0x11ac2c486430c8e 0x263c675820914aa)))) (q (q (q (w 0x2c9c61b8566816f 0x2dc3018617122e 0x2b5c02b864d1222 0x82452a8f4509ca) (w 0x824586898f19d6 0x139467580570c9a 0x37ec30940b7931e 0x17bc14a804b161b)) (q (w 0x1d845188b530bd2 0x12343c9878d0e9e 0x171c3db85b10c4a 0x15c48b858d0c86) (w 0x2314443841b0c5e 0x2bc46b0891107fa 0x295423580b7085e 0x139456b8ceb0412))) (q (q (w 0x39247804625931e 0x159c5598153013a 0x24442cc8625171a 0xff42178c1515e2) (w 0x19344968843016e 0x139456b84f500ae 0x33ac1048a5508d6 0x70202bc6b5131e)) (q (w 0x366a04ec751129e 0x375442940b78d76 0x258c35d87f511de 0x1aec35c88f08413) (w 0x8ac11780b68acf 0xe1405b422b8462 0x189602b8b810d4a 0x1aec47647b78bba))))) (q (q (q (q (w 0x263e35c8918925b 0x224a559c6bb11dd 0xbac4594ad78d76 0x358635d88f299d7) (w 0x133a6eac4f50acd 0x1ae40c24dfb8dda 0x347e7328d1e9e03 0x23827a2c6b91165)) (q (w 0x1ae441f4d1f9a3e 0x3d2635c88e29e8f 0x207a7a5c6b910b9 0x1ae44694f4d8d72) (w 0x180c59c875e9e9f 0x16341e48b270fb2 0x28c413b8c748ebf 0x2ce62c685b10f1a))) (q (q (w 0x1af4748848f0a1d 0x9cc30987a70f56 0x28c463a821104f6 0x100c3c9878d0eda) (w 0x123c17787688f1b 0x1da63d38612891f 0x1eae13d82731619 0x2c361a88d6318b5)) (q (w 0x1e943d186d30eda 0x1a2c24787ab18ea 0x12d43294d638806 0x12143cf876b1412) (w 0x1af43d5886d18ea 0x24946b1816702ca 0xe9c1e283cd0f1a 0x15c34585a11672)))) (q (q (q (w 0x1dae2c685670c5e 0x140c60384b50f7d 0x1e362f4879f1412 0x2c323d5c6bb11d1) (w 0x123a3dfc16704f6 0x1e34284448f82ca 0x1f1c39f84850a1e 0xf143df848f0d92)) (q (w 0x24942d985b1003e 0x1b4c3e5876d1246 0x17a43d2879f0f46 0x190c2e386870ed6) (w 0x38345dc841b0c42 0x15c345858d0ebe 0x100c3d5822b0ace 0x2ee40768bb0803f))) (q (q (w 0x358433a8c6b10f2 0x159c02b8991003e 0x2fdc5fe401f8456 0x3112076c6750cc6) (w 0x1a22242c9b71892 0x335c2748ba30d36 0x12141d983b507ee 0x2acc2cb801f01da)) (q (w 0x24b4115856700ae 0x2c0758aca803f 0xc6414385990cce 0xe342fe85f71322) (w 0x10b44db8f050d4a 0x312434385210aba 0x307430a896b0836 0x15c1a2801f1712))))))) (q (q (q (q (q (q (w 0x189200fc22b0ace 0x18544b58f210d0e 0x1eda075c56700ae 0x3b62b386430d0e) (w 0x2c9c6b086751d4d 0x123e70680571322 0x1a2433a869b1745 0x123c24283b507ee)) (q (w 0x3b430186211772 0x26340758ab30b2e 0x159c02b892d003e 0x364c2c9401f8456) (w 0x18845dc8bbf01d7 0x7c2e88af112d6 0x7e115856700ae 0x3b604486bb0fe9))) (q (q (w 0x1312242c3931319 0x17f4104435586aa 0x15c262839715da 0x322c4c88c910456) (w 0xc1400580e301ce 0xb041aa898d0612 0x292431f8a2b15a2 0xfc42b380570456)) (q (w 0x17f45594209803e 0x3f4717826d04ee 0x258c05b825f0672 0x13141cb82a312fa) (w 0x292431f8a2b0582 0x32442b380570456 0x1214104801f07e2 0x24b44d887508413)))) (q (q (q (w 0x164c20185bf0896 0xd5c4c885fd1566 0x2dc5c2825f0a36 0xb0422884c50546) (w 0x292431f8a2b15a2 0x159c32080570456 0x2b5c00f83f11922 0x1f0432a43558412)) (q (w 0x3aa42fe858b04da 0x331c4c889eb1566 0xa8c336838d0732 0x263417584c50d46) (w 0x32441048ad706aa 0x28ac16083f108a2 0x159c31f8ad11ac2 0x8ac00f8a4900ae))) (q (q (w 0xb5416980b68413 0x15c31f8a2b0412 0x8ac00f8a490ace 0x35844da8990816f) (w 0x34b45688f41125a 0x1144115856700ae 0xd5677f892c8413 0x28c42f4858b091e)) (q (w 0x2644201844b0e92 0x11bc60e8ab308a2 0x3834104860300ae 0x292405b897909be) (w 0x2a2400f85670456 0x25e423784b7183a 0x7c524856700ae 0x1a1c32242098456))))) (q (q (q (q (w 0x82423d84350d46 0x29242b38057016e 0x2de00f83f10456 0x38343018b2706a9) (w 0x2a244c88ab309be 0x3584524846f183a 0x25e425b84c10cc6 0x15c1158567003e)) (q (w 0x8ac00f89791692 0x30746e9856700ae 0x3b44bc846f0982 0x7c2b38057016e) (w 0x2de52a801f8456 0x161c02b89a914a9 0x7a076c01f08d6 0x1934022420989de))) (q (q (w 0xd562a18ba28457 0x23e428489c70fb1 0x2bc429084030912 0x26a446688fd11ba) (w 0x15c1aa80b70b52 0x13946d7820901da 0x155462440b7803e 0x7c0768057016e)) (q (w 0x1a1c4cc8a24816f 0x15c05b896b0b4e 0x8ac00f84f501da 0x1ae448640b7803e) (w 0x7fc239858881db 0x8ae1cb889c8413 0x4240858f4b0d72 0x13947a784f91e9a)))) (q (q (q (w 0x2eda1aac0b7003e 0xe541c98f4b03b2 0x1d8c4a784f91e9a 0x7c2728f4f099e) (w 0x9dc7a286b9016e 0x13947a7848906aa 0x3692242c0b7003e 0x22943fe448f83b2)) (q (w 0x123c7a582091476 0x1c4c4a784850d72 0x12241aa84cf0ec6 0x13e47a684e51e9e) (w 0x13bc78085550776 0x15c00f80b71baa 0x22741c98f4486ab 0x1ff4044833f12be))) (q (q (w 0x28ec00f84f91e9a 0x3d2c10486b9016e 0x1e94389894f1b4a 0x162c61d85e9039a) (w 0x2b446d38603086a 0x13947a78355131e 0x15541dd84f91e9a 0x2dc6ea84ef1e02)) (q (w 0x100c27f8057003e 0x52c1b2872086ab 0x2ca428d8e0b1e8a 0x82451d84e51716) (w 0x3c041dd80570aaa 0x2dc00f84ef1baa 0x1e9c5a986bc890b 0x1c44212875d0e9e)))))) (q (q (q (q (q (w 0xa3c0aa81570e1a 0x1c84385895f12fe 0x1a2c7a28d7d071a 0x7c2728f4f00ae) (w 0x3d1c460887f0bc6 0x1aa41ca8365016e 0x10ac2178a531456 0x28ec044848507fa)) (q (w 0x8243fe83551e92 0x3c041dd80570aaa 0x2dc00f84ef1baa 0x1bb40df41558d72) (w 0x146c23f814b099e 0x3b20abc42f17da 0x194c2c680ed8b7a 0x1c3ad8a650f7a))) (q (q (w 0x263c23f84ab099e 0x19b42f18ad10b26 0x7640ab86a30d0e 0x3d2c27c8f4d0212) (w 0x3d242728f4f02aa 0x13bc780855506aa 0x2dc02b801f1baa 0xf041e480ec890b)) (q (w 0x1214526814b135a 0x2b4435185930d0e 0x3d2c08481d902ae 0x3d342728f4f02aa) (w 0x13bc780855509f2 0x3d242f1801f1baa 0x3b602b80b706aa 0x5560ec80951549)))) (q (q (q (w 0x1ae40abc33f0455 0x2e347a481551e96 0x244c30d8ad1131e 0x3d342728f4f0d72) (w 0x13bc780855509f2 0x3b402b801f1baa 0xbac198401f816e 0x2de1ca823880af)) (q (w 0x1312076c59710f1 0x352a0aac643169e 0x112a1aac44b1396 0x188c66b409d813a) (w 0x159e2e88ace890b 0x322c1fe814b1531 0x188c5e945878a2a 0x58c3b3895a8b4f))) (q (q (w 0x22bc4d7888a8c4b 0x122426946419b8e 0x1c2e30a84c48ddb 0x1c362fb842b15c9) (w 0x288c782829f0d51 0x14842c147118c46 0x1d264fc87de8e43 0x29d23adc52f1afd)) (q (w 0x1d84269475f83b2 0x1dae65d89e68ecf 0x4ea3c6c395109d 0x7c0f3837b058e) (w 0x3194418899911ae 0x1e7e23b87f1119a 0x7023d1c3fd0a19 0x8e23d5c84f0c76))))) (q (q (q (q (w 0x1ede6ff878d8f1a 0x397a3dfca430fbd 0x319427845578aae 0x149c2c044f19326) (w 0x23e600f89548f83 0x248e0df88fd8da2 0x2dc42787b701fa 0x1f046f6492d8296)) (q (w 0x25f63bb801f0f6e 0x8e40bf88c71252 0x1edc466894892ff 0x1a624a4c0b7109e) (w 0x87c1bc83a50532 0x1ccc4dc86c718be 0x2a7c3c18779009a 0x252446487c10a4e))) (q (q (w 0x6fc086897d1306 0x232c00f897f0382 0x213c3db88b910d6 0x223c009814b016e) (w 0x5fc463817704a2 0x1edc3d547798472 0x234c73380c69293 0x24f43c7845112ff)) (q (w 0x213c4668dfd1192 0x11a4469498d816e 0x13e45d388c90c42 0x1fc44c7c7b7119a) (w 0x24a44fc8777131a 0x1edc04081c10dde 0x68c114814b109e 0x5240d386a90c06)))) (q (q (q (w 0x235c0bb803b125a 0x8e405b83590ef2 0x263e3bb898e931b 0x1fc44c789291291) (w 0x5240d386a90296 0xd640bb803b125a 0x8e43bc88d7016e 0x2fc1f88c2a9293)) (q (w 0x69c354898d1292 0x235c0a480f90346 0x233401d892d0ef2 0xee11c835902ee) (w 0x3dc0d18e8f0de1 0x189c49380c68ef3 0x3dc0d186f1054e 0x13ec0a042a7919a))) (q (q (w 0x233426082a70292 0x50471386a68283 0x5060bb8037119a 0x20407e87790291) (w 0x25f449481c1037e 0x213c3db814111ae 0xd640bf88c70296 0x5dc01b803b016e)) (q (w 0x5064668dfd0472 0x1aa2153c2c911a5 0x25f405f88d70352 0x6fc2b6892908a2) (w 0x213c3db80fd004e 0xd640bf88c70296 0x8e40bb8037016e 0x7c4668dfd1192)))))))) (q (q (q (q (q (q (q (w 0x380471041a98282 0x7040df8a9f009a 0x2614494898306ee 0xa3c46b852712fa) (w 0x3dc0d386f10d52 0x21ac46581a90292 0x52c42787b71172 0x2dc1ac817f118e)) (q (w 0x5dc01b803b111e 0x23346fe88c90472 0x25e4153403b8282 0x233407c81a3018e) (w 0x5061608177006e 0x5dc01b81a90291 0xee11c803b0282 0x149c0a0c40303bd))) (q (q (w 0x69e1c18e7e82ef 0xea0d4c8cd1bf9 0x2c473e41df8402 0x399c0a38ba6854f) (w 0x114422e852111a6 0x328c3c185850b02 0x233445c886b1196 0x6a446482010f6e)) (q (w 0xd660ef801f0452 0x31a2b6c5d50c91 0x2e9c3bcc07708de 0xf41008927919a) (w 0x252603b8ba6925b 0x1ccc6dc497d919a 0x24f40d9878306ca 0x25f406384511492)))) (q (q (q (w 0x1edc466892d11a6 0xf40d488c90402 0x24b642781df003e 0xd624bec0f1035d) (w 0x213c040892d0582 0x23243db8e5886b3 0x328a496c01f0352 0x232c4968783012a)) (q (w 0x7c3db88b910d6 0x2f2496c2c1109e 0x804466892d1292 0x249a1acc359007a) (w 0x8041ac88d31cce 0xd6605b803d0452 0x10b41df803f1e4d 0x3c44b9827f00ce))) (q (q (w 0x1d40d681b301f2 0x8cc1ac81a7119a 0x354213fc2010076 0x3dc0d681b10876) (w 0x69c100803b0de2 0x9fe13f823306b2 0x10ec03a8d510de1 0xd640d381b1035a)) (q (w 0x249e100803b0466 0x4f4290856b11a5 0x3dc37880750366 0x1edc46680fd124e) (w 0x69c05b884f1192 0x6a401d823306b2 0x3c9c0d940b78402 0x233407b86f100ea))))) (q (q (q (q (w 0xdc05b81490402 0x8cc1ac81a704fe 0x160201dc2010076 0x4f629080b7803e) (w 0x148413fc01f1749 0x8043db81b10ad7 0xd640d381a91192 0x11744bf49278466)) (q (w 0x1edc4a2492d88a2 0x2cc01f84309293 0x252422e892d11a6 0x1d40d98521003e) (w 0x249c07c80f70de2 0xd640d3803b03be 0x233410081a91192 0xb6201dc8110466))) (q (q (w 0x7020d4c229045a 0x28a43ef41df812a 0x1ac439a8ab486b3 0x11743da44318c0a) (w 0x24b61ca8de2924f 0xee418833f0075 0x252644787b7115a 0x21ac4658ca30d5d)) (q (w 0x240442787b71172 0x213c04a82c9003e 0x38741d049019202 0x260e301878e92ff) (w 0x34724c6c5290a19 0x13c24c7c22d0d02 0xca471e44f18406 0x26b63a789549323)))) (q (q (q (w 0x164c466842b1839 0x18542cc85fd15e2 0x26c648088d30b26 0x185435286810de1) (w 0x170a4dac90111a6 0x1754702825f02aa 0x18544668357136a 0x8cc140890111a6)) (q (w 0x25ac30a8e6882ab 0x271e2c985990baa 0x8cc37883811369 0x164c0aa89b0936b) (w 0x52c3d541558b32 0x14760bf851c8f57 0x251a4d8cc4b1bd5 0x26c446949cb88a2))) (q (q (w 0x26c60aa85991202 0x240446985d10add 0x8a416b81550b32 0xea4d8c9b1045a) (w 0x223c3db83a506f6 0x5544a488d68077 0x251c46441559362 0x114453ac4771487)) (q (w 0x17440aa82c10c92 0x1edc2cc801f1362 0x234a0aac90111a6 0x11443db890114ea) (w 0x146c59487aa9363 0x170446747ab8f6e 0x1544136870f057e 0x231c20188d10c02)))))) (q (q (q (q (q (w 0x224238879f0f56 0xf0452183fd0fe2 0x1fc4044844b089a 0x1c4c4a7874f1362) (w 0x1edc11986af12aa 0x55448088d3111e 0x99c4da455188a2 0x288c6ab896b0502)) (q (w 0x55448088d30466 0x1e7e73882ba8b83 0x3f440880370065 0xbb44b98331067e) (w 0xb0c3f88cbf0192 0x23c0498089058a 0xc3415c85b30102 0x8f438783d9049a))) (q (q (w 0x27342e885db0de2 0x234c44785c70bba 0x1c7438988d51202 0xce3ef87910d5e) (w 0xb04126c9490f3d 0xa1414080330c92 0x2404469823304da 0x1abc38985c111ae)) (q (w 0x2e9c13442b98aa2 0x1402e80590182 0xb1c32487f10066 0x235c466824d0582) (w 0x154435787130b82 0x180448088d319d2 0xce0aa82b90bfe 0x1cec211839b0d31)))) (q (q (q (w 0x1f441598c670896 0x1664aa874f0e6a 0x1644a48e71135d 0xc342da84af078a) (w 0x176c378823d077e 0x232c2e385dd139a 0x233444788b910d6 0x1f7c3c8890111a6)) (q (w 0x328c3c6405991ae 0xb044a487f10112 0xcc02c80c18c92 0x1edc45c886b1196) (w 0x154435785c111ae 0x17fc48088d319d2 0x17e4301860107fa 0x2e02019c1550572))) (q (q (w 0x16fa02ccbcd1c12 0x26bc11a88cf139a 0x399c3f88089057a 0xb0419f881100b2) (w 0x1abc38988d3119a 0x171c74c89cc80b3 0x8cc02c8649049b 0x235448088d3111e)) (q (w 0x1e44468855102aa 0x223a02cc0330fbe 0x1e4446a8901049a 0x16446b80c10fbe) (w 0x232c01988d10d5e 0x234c3db88b910d6 0xce00f85511202 0x234a02cc4030f7d))))) (q (q (q (q (w 0x30601989011e3a 0x234c1c286231a2d 0x55611980331202 0x93632f835f0a31) (w 0xca15cc6750065 0x12e41df85d31b26 0x233433286670b2e 0x185401986a70872)) (q (w 0x240446982b90d4a 0x30606086f08573 0xcc11982b905f2 0xe0406042b982aa) (w 0x30615c81550466 0x55648085dd11a5 0x204427c8ab11191 0x5540d38831067e))) (q (q (w 0x235c00f888f0f6e 0x23220aac2330182 0xcfc40884f919ce 0x235c00f888f0f6e) (w 0x102c6bc41a78182 0x2e9c418887d0573 0x234c11988cd034e 0x1e4c46389771202)) (q (w 0x162c46485b30f5e 0x8f43db851109f2 0x171c4e6833f1022 0x240401980c111ae) (w 0x10dc15743d9911e 0xefc1408619141e 0x233433c86770de2 0x15461ca89e48973)))) (q (q (q (w 0x8cc01984b907b1 0x234c2ed85dd02aa 0x5140d943d99202 0x5fc5d5807b036a) (w 0xcfc41883bf1022 0xc040d384b71596 0x233444786650cc6 0x320437885db02aa)) (q (w 0x234c2ee80330466 0x2bd43f8407b9202 0xe5431d4155858e 0x55401d81a7935e) (w 0x7c2ee86f1111e 0x8cc46980c111ae 0x1ec33b8901139a 0x1cd4640872b0eee))) (q (q (w 0x7c01983d90b2e 0x240446985d10466 0x16cc3c887de80f7 0x69a0aacc810b16) (w 0x273411e81551cce 0x8cc00f8033111e 0x234c03d82c10b8e 0x119c6ec407b9202)) (q (w 0x232410f8ba50b0a 0x37bc19e833b06f2 0x232c01d813b0fe2 0x223c3db88b910d6) (w 0x1cd43bb872b0582 0xee06088d7003e 0x8cc00f892d135d 0x1edc4a34155911e))))))) (q (q (q (q (q (q (w 0x11dc4648451003e 0x240446982c70fe2 0x240446981550c92 0x112a0aac03b00f6) (w 0xb1c65141a787fa 0x232c1ca884f0c76 0x28c3db88b910d6 0xf66119801f0d5e)) (q (w 0x20c41fe849b0a39 0x149c29c85e9118e 0x1f7c4a28a290a42 0x2324566858b11a2) (w 0x11dc542897907d2 0x180c22883d90fe2 0x55446786450c92 0x7c01988cd0f6e))) (q (q (w 0x240446980c111ae 0xce01d807b0466 0x1a6201dc4891051 0x9cc508407b9e62) (w 0x7041a8804b002a 0x26244aa86d114ce 0x21c1aa40c193ce 0x8ce4d687cc82ab)) (q (w 0xd5635985391289 0x4ea1ecc1591319 0x12e61b58467803e 0xf2428ece3512a9) (w 0x1ee1b6807a8b83 0x17762c8823f0b6d 0x186628a8d310a31 0x18ee09681310ead)))) (q (q (q (w 0x17ba32fc01f13cd 0x58c459435986b2 0x148403d46f191c6 0xaac350862a8f1b) (w 0x1a8617589f08c57 0x1d123cfc98b14fd 0xcfc410474592f2 0x241461d81fd0f57)) (q (w 0x1efe6db8397113e 0x1ffc301878d1a9d 0x2c2c16082c70c8e 0x3cbc6db87bf123a) (w 0x1e3600f8395116a 0x1ec34a84b50ce1 0x19c639a87d106da 0x180c32384f312f1))) (q (q (w 0x208437c87c30ce2 0xb1c3ff833f0676 0x2c2c16082c3058a 0x3cbc48288831206) (w 0x7c45a8397113e 0x2efa338c395123a 0x1efe2e8859317a2 0x17443df89cb12d5)) (q (w 0x1e34479801f1e5e 0x1c4475447bf8ce2 0x330a3e6c395183a 0x114429082c11892) (w 0x9dc4a38ba5197a 0x243c11e87cd122a 0x24143a087bf0b32 0x22d41cb889f1e5e))))) (q (q (q (q (w 0x1e34479801f072a 0x2ea447946718ce2 0x7c482897f0e83 0x19c448c8cef123a) (w 0x1eac1ca88b51e5e 0x1e3a3c6c397113e 0x2e9c3d546cf8d9e 0x227c482861b0f57)) (q (w 0x2464677891d072e 0xe5445a8f2f0ce2 0x1eae48287aa8f7f 0x227c3d585550e81) (w 0x33bc48e801f072e 0x22d479786711232 0x26cc7964741872a 0x1cac397874713f2))) (q (q (w 0x1e346dc8d731bbe 0x1a8c354868706ca 0x247400f87bf0e82 0x3cbc338891919de) (w 0x17e23a0c395116a 0x1aa23c6c6a9053e 0x52c0d98cf3055a 0xd4c0fa85d91686)) (q (w 0x263c41085bf1706 0x1b4c19f82350652 0x1abc65e884106ca 0x245413b8bcf1b1e) (w 0x227c48287410b26 0x2474164801f072e 0x3cbc338891919de 0x32f2156c395116a)))) (q (q (q (w 0x1d0645a891504ee 0xcfc6698ba71041 0x24744828d8f06ca 0x1d0445a8f2f19de) (w 0x227c156890f047a 0x19c448c82c9072e 0x23923d5c395003e 0xd242a786010f46)) (q (w 0x32f44ed876d04da 0x1eac2908d8f12aa 0x1664487823d0e82 0x33bc164891d055a) (w 0x22d400f86711232 0x3cbc1cb8395113e 0x23cc7978ba4855b 0x276c1b6891d0ab2))) (q (q (w 0x4ec290801f116a 0x23ca338c01f1e5e 0x114422e8d73160a 0x276c35486030c6e) (w 0x4ec48e87b106ca 0x22d47978b0b0e6a 0x2b0a338c671003e 0xb2433847419bd2)) (q (w 0x31841b38c128ce3 0xb0c162801b1bd2 0x257c3b782bf0382 0x1b4c4a7871304ee) (w 0x6e193801f0d5e 0x38041a783670d89 0x1d0453347a3837a 0x1abc36989410f46)))))) (q (q (q (q (q (w 0x12dc28c4741803e 0x21044fb87451756 0x23940a581510ffe 0x298c0e082c1058e) (w 0x254357894f1946 0x241444189031186 0x7c156885f1e5e 0x6c1cc47459232)) (q (w 0x10ac757401b812a 0x6c48a47a38a36 0x240c46186710e8a 0xab442f8f2f1106) (w 0x24ac1d2401b916a 0x253c07e81be8ce3 0x1eae2158b708e8b 0x36e23dfc2ad10bd))) (q (q (w 0x99c4b546cf8d9e 0xb2431c47cd9aae 0x20c61d989388fe3 0x291a435c1f914bd) (w 0x2362447c14907f2 0x22d67898f0d0ab2 0x2e20d0c1a11e51 0x19fc52b40b98176)) (q (w 0x25422740bb8d12 0x232652487b8918f 0x233642e8cdd0fd1 0x214a467c94b11c5) (w 0x2346750881503b2 0x214a46bc9e111d9 0x354c26749018af2 0x243e3ee875d174a)))) (q (q (q (w 0x295248ac2c91481 0xf243764919960e 0x2ee45d381328ddb 0x1ae035883c8267) (w 0x7c4788b411df5 0xe92495cb2d123b 0xb2448d492d9be2 0x252e20785fc9293)) (q (w 0x24224b9cd3510a5 0x7345bb896302f6 0x263604a885882f7 0x23c2475cee911d5) (w 0x258a4d8cbdf19c2 0x20524d9c1cd017a 0x1c41fa49b58212 0x33244ad49cb800a))) (q (q (w 0x23d470b8834939b 0x27f445488d911de 0x217404a88ce93b7 0x37aa467c91b107e) (w 0x39ba4f0caf50cee 0x1132507c22f1882 0xf947734a1188c2 0x290e04387ea9483)) (q (w 0x13f2523c6791bd5 0x2a2c26089f714b2 0x1f7252bcd5f1bd6 0x1e7c4d04a598eba) (w 0xed433f87188f3f 0xed424a8c8a9343 0x13042728eb6876b 0x16a62d48b6e94eb))))) (q (q (q (q (w 0xafc15e82c91af9 0x2a967688b76953f 0x198a559c3b91781 0xee433d4ab58cea) (w 0x2b0e35c8db88cf7 0x294a56bc2d516fd 0x7dc79b4aed8ab2 0x1f0635987c0960b)) (q (w 0x26822abc2050aad 0x1adc72c49a1877a 0xeee1dd8eee961b 0x3cf2593c4391de9) (w 0x1adc21346b98d72 0x23266af88c8884f 0xed24e5c2271395 0x3bdc54a43b5877a))) (q (q (w 0x13164dd84c4877b 0x308a54acaa1168d 0x1ac436a4b298d6e 0x24be358892e8dab) (w 0x1b3a596c1d31869 0x1acc55846cf8d76 0x10f635b843c9563 0x51a39bc3ab0e6d)) (q (w 0xeac74941478402 0x16962d289c69673 0x2362496c01f1259 0xa5474449c796d2) (w 0x29ee00f8a7a968f 0xe92359c6b31be9 0x24a43958b49803e 0xedc41841c38386)))) (q (q (q (w 0x1dee116877a876f 0x2ea203dc6b500f5 0x50404146b58d6e 0x21416386708107) (w 0x2a2c4f08a0c8283 0x17642cb46719a5a 0xe141c08d6e8d6f 0x1a9c21c8d169063)) (q (w 0x283641886a693c3 0x2a225a7c59f0b65 0x2e3c23584b7183a 0x1ff25b4cec11352) (w 0x26b475d4b6f8112 0x36540b1815496e3 0x10ac209415591b2 0x5560aa87f496ff))) (q (q (w 0x1f8a56acad51151 0x1e744ae4b859c4a 0x18b4572479d86da 0x191c74b864292bb) (w 0x1c362ff86170e1a 0x2e3e40981071121 0x20a25d4ce8b0361 0x372c143482982c6)) (q (w 0x300475a81c0976f 0x128c180866a9783 0x245c2018624979f 0x189643088e7116e) (w 0x214c47781551151 0x1f263e488e682ab 0x382c56882ab0fc5 0x6cc5bb4bd1937a))))))))) (q (q (q (q (q (q (q (q (w 0x1c344d24bd3839a 0x255436881de97bf 0x336451d896683bf 0x382c1558ad097ef) (w 0x301e0908ec89803 0x3caa611c09510b9 0x4840744c2b803e 0x20b41bd88b6986b)) (q (w 0xf2426649d593aa 0x146c665851e9883 0x17dc2d48600988b 0x226408b88589917) (w 0x2dee5bd85fc9923 0x310e25f8a491885 0x32ee2c08eeb0afd 0x133c44c810b1035))) (q (q (w 0x11fc2674cc99882 0x20d40f387f49997 0x10445be4cdd9cee 0x338622e88b296fb) (w 0x3482673c6171e41 0x33ce6458ce98cf2 0x133c26683c91921 0x348651d813a9a3b)) (q (w 0x16042c284571bc1 0x317c14c86c49a63 0xe961d282590d32 0x29426a5c17f1a79) (w 0x297c5274d53960e 0x26e432f4a4f8ab2 0x148442e8b111ac3 0x3194412899910c2)))) (q (q (q (w 0x17446214b1190ae 0x6647998ac29ac7 0x20941bd801f09f2 0x358c42e886118ca) (w 0x28b26b9c8571332 0x13940194987930e 0x35fe79886969af3 0x271434c8b1d0a11)) (q (w 0x1cd44f38efd0fa2 0x1484272884f0912 0x166442f853f10a2 0x20941bd801f1ae6) (w 0x215c4cc886118ca 0x162c5fa87de963b 0x2acc2fb85c719f2 0xee421c842d01da))) (q (q (w 0x193402288590a7e 0x215c272884f163a 0x3b642b8a551ae6 0x3b4336837b1afd) (w 0x319441288610a42 0x193442b8999008a 0x1d6c4254045963a 0x1484336888481db)) (q (w 0x1cd43e88c65104a 0x2664430885d0d62 0x7a2442c04510ae 0x2ace58e88570a7e) (w 0x8f42db858b0a21 0xd145f54bf5864e 0x21445fa884901da 0x216463288250a7e))))) (q (q (q (q (w 0x1ac43ef87911ae6 0x215c4cc886110ba 0x33e458e8885008a 0x3b66b98ab3109e) (w 0x1140768b1110b5 0x1fac69f87f8808b 0x2241658d3e81db 0x1ac6201844a8597)) (q (w 0x22160a98d9f1059 0x2ace2ac88391331 0x22166c68885114d 0x2bfa51cc6231471) (w 0x3a8c2bb4b1184ee 0x1ff40ee8ca28aef 0x23fc460801f1476 0x74c41f4b1d90fe))) (q (q (w 0xb2431b4beb90ba 0xa9405f82da97eb 0x11fc70a8aba85b7 0x1db40ac8b5706d6) (w 0x28fc0f44b5792aa 0x5641b58afe947f 0x34560038d149ae7 0xcf46308a330d89)) (q (w 0x23c3874a338676 0x4446dd4d7f84ea 0x97412a85b29b1b 0x1e3630e878c9b5f) (w 0x36de69684351515 0x20d44298b2d1151 0x36e62ca8ede965b 0x7a2655c55b1955)))) (q (q (q (w 0x36ee31086a90a96 0x127c5228b790495 0x35bc33e86a703d2 0x2d2c51c85c313da) (w 0x36ec1df83d10ba6 0x1c322e9c9bb1a8e 0xca465e470d96da 0xdb413b8a371377)) (q (w 0x26ee4dd8b089473 0x291640181eb1029 0x29140f881e31069 0x22c42c688ae9697) (w 0x346668c889a96f3 0x294a6ddc27712a1 0x1e642e74a5398ca 0x371e3a7844e98cb))) (q (q (w 0x2ae26e5c01f1359 0x1c3c3ee85e70f96 0x179e1e489ad089e 0x2962383c70704f9) (w 0x13dc29f49ad803e 0x185459d89a494b3 0x34b412f8d909677 0x390c57f4dd3999e)) (q (w 0x29546014dd59576 0x2172601c675174e 0x13c26efc7fd03ba 0x7640ee87e50fee) (w 0x2e566368b948fef 0x72a6f1c70b12d5 0x6ca6f6c0990246 0x2c03780fb063e)))))) (q (q (q (q (q (w 0xc7e3a4863881f7 0x21616380851945 0x232a3a4c9a91709 0x167446d89031ada) (w 0x251c6e248cb8b46 0x78447849a992aa 0x27826b6c85d170b 0x21435749e18cea)) (q (w 0x23c467788f49b8b 0x207a6fac8a91bdf 0x1d7e42e86f10ebe 0x20e2594c2c91651) (w 0x66242bc85703a6 0x38165bb8dff89f2 0x72a704cebd0bf1 0x26c2706c171012e))) (q (q (w 0x13bc0e34e1589ca 0x357c6db8bb8838f 0x35c46b78cce9abf 0x16fe6f385be9c2f) (w 0x2ad433284a3183d 0x7dc7064c1f8cea 0x307e60f8e0a9bcf 0x199c2dc80df09b5)) (q (w 0x38763438e0d8cc6 0x293c2a980750c51 0x15642c48b0708e6 0x14ac24088468aa7) (w 0x18a61a08e3e8a57 0x227a03ec07d1c51 0xab41c9885f14f2 0x20840f8801f0036)))) (q (q (q (w 0x148c22b873e8037 0x25dc6478ba5128e 0x1ee42c4489f92aa 0x1af41a08c608f73) (w 0x23546a98841029e 0x328c0e080ff020a 0x241404a8579091e 0x217c04287ff129e)) (q (w 0x220c4618903055a 0x23cc797801f0d5e 0x13e400dc8210036 0x299c067850e855b) (w 0x5764aa876d02ba 0xb044828147174d 0x220c35788c31946 0x2540e0814b1206))) (q (q (w 0x251c228801b0da2 0x25dc47985810a42 0xab4797801f12aa 0x3bc1ba806c8037) (w 0x1cfc7018c670dae 0x114c0a686c70d7a 0x231c22583e1003a 0x53c06582c3012a)) (q (w 0x146c2908ba480db 0x54c472806d07fa 0x7040a5801b1082 0x1d3c04a85791946) (w 0x255435786e70da2 0x7c48188c31106 0x28c1568f2f11e6 0x1484736844a8037))))) (q (q (q (q (w 0x1b628f851907fa 0xff43bb87210a29 0x52c0e0809d1252 0x220c6e2406d80da) (w 0x3cbc00f89031186 0x6e3df801b0ffe 0xd5204ec98b1bad 0x330438540a388ba)) (q (w 0x536280844881df 0x355a0a7c5d11be5 0x97c2e140ef81de 0x75c3a5415384ce) (w 0x7160b181c484cf 0xd2a156caef071d 0x153c23f851b07fa 0x121c32c434b9da2))) (q (q (w 0x1ea435e870505ce 0x18c43098aa90f4e 0x13400c829904b6 0x355415f8cbd07c6) (w 0x1f7c3c886af0e26 0xd6421089e70f7a 0xb1c3f2404d8b1a 0xd5600f873485cf)) (q (w 0x6a1bac9c50cbd 0x11743f844879a02 0x170c2e385d1103e 0x17043d8881b0a3f) (w 0x1aec28f45818e6a 0x2bfc1cf8cbc8a3f 0x148c292886c8c27 0x5360a6857e8a47)))) (q (q (q (w 0x113c20185dd1a35 0x15f443686fb0886 0x1e440a6845708a6 0x23e43ef876d12ee) (w 0x110e1e484810912 0x203c40388f90e9e 0x149640a86bb102e 0x15f464d85710035)) (q (w 0x16dc0a6858b08ae 0x52c26d823d0782 0xe5c1ca81cb1016 0x201c003812f0132) (w 0x15c623f81cd102e 0xcc451980d50d79 0x202c07e823d1afe 0xe541cb8c9d15aa))) (q (q (w 0x11fc40b880f100e 0x1abc38e87130b5a 0x15c440a86bb1d42 0x1db43a785251022) (w 0x1f7c3c888f912ee 0x205435d8ee11d42 0x17f4392882281ab 0x9b440e8cbb1aae)) (q (w 0x140422882c1073e 0xaf415f83fd0806 0x8fc1e6844f089a 0x1c4c3e880d50126) (w 0x1abc39a874f12ee 0x35640a86bb11f2 0x27c411b83691281 0x19c136861315fe))))))) (q (q (q (q (q (q (w 0x11341fe85070126 0x11c47c874f0892 0x149607d8b048a03 0xf041f784510a01) (w 0x2b5435d8817101e 0x7341cb880b072a 0x2054750809702e2 0x14065228ee100de)) (q (w 0x5c458284c301f5 0x30c0a98f3881f7 0x140407d8a49017e 0x2064002809700de) (w 0x3b8452280d51036 0x140640a8ea1039a 0x113c1cf85071575 0x23e4357874f1cb6))) (q (q (w 0x1654602450785d6 0x113c1fe8403103a 0x6c2b8c8f90e9e 0x5bc0e580810a0e) (w 0xf041eb88090192 0x202c2808d8509b6 0x201c1ca839715aa 0x291435d8817101e)) (q (w 0x11fc0e688151d42 0x379a280c0d51036 0x29dc0a64135826a 0x201c2b88093011e) (w 0x1ddc244801b102e 0x1aec4aa874f0e6a 0x28cc71b8cbc829b 0xf2c28f82350746)))) (q (q (q (w 0xe5456a814d0782 0x122c40b880f100e 0x1abc38980d51036 0x204440587350f62) (w 0x291428081350d76 0x35677088151d42 0x59c72d839f15fd 0x15fa0a6c08f04ea)) (q (w 0x1af429185090882 0x133c266801d0786 0x5343bb87610eda 0x1aec357873512aa) (w 0x211c2be86b0829b 0xb2440f80ef103a 0x201c3578e5b0582 0x1aec40c8817101e))) (q (q (w 0xf2e4f0801a873f 0x2044aa874f073d 0x3240a68cb10396 0x205c40788071012) (w 0xe7e75086bb039a 0xbc01685811021 0x2640e580fd1b0a 0xe5c40586bb073e)) (q (w 0x6ca016cea1039a 0xb403781351b7a 0x73475083971032 0x18543c7881e805b) (w 0x100c40e86a90c06 0x1ec43b685210a1e 0x1aec39a895514fa 0x1daa016c02d0296))))) (q (q (q (q (w 0x6c336802f85d6 0x1e3c3018ad10d46 0xe7e35d87350f62 0x2072280c3f31811) (w 0x1404301861504d6 0xe7c40f82d5139e 0x1f7c514880b1032 0x361c40c8dbd0d76)) (q (w 0x2aea1cfc38b0712 0x20440a682e902ca 0x205c4078807073e 0x3a841cb880b0d76) (w 0xe5456a802d06ca 0x3a84522839701aa 0x29f2016cee1102a 0x53635d814d02ca))) (q (q (w 0xb2416182c50c1d 0x17f413689bb19a2 0xff41ff881d0c06 0x2a04423807b0da6) (w 0x149c35d88070d5e 0xb4411839515aa 0x3a841cb880b01aa 0x1dc1f7402d902a)) (q (w 0xd6e1ad801a81ab 0xf041e4851f1035 0x3f423f8c5109a6 0x11d43018cd6873f) (w 0x208c2908bab00f6 0x1d841cf8ed10a32 0x206439a89550f62 0xe7e75081750d76)))) (q (q (q (w 0x324280c3a31cb5 0x72c04080991012 0x203c40386af073e 0x202c0ba86bb102e) (w 0xe7e0e68ea1072e 0x14c459583df09f9 0x201c6c988230cee 0x6a283c815101e)) (q (w 0x1464283847f005e 0x1a2465d866d0a42 0x171c3c7833d0676 0x1cd418f87770f62) (w 0xb2440588150d76 0xe7c40f845d103e 0x204c0ba839515aa 0xe5c4088135005a))) (q (q (w 0x3b8440a8ea1148a 0x128404c8808805f 0x20646c28caf0396 0x208c1758b08826b) (w 0x19c2a7801b04da 0xe7e5b18b7d0822 0x2f440f826919f9 0x28e416082c91396)) (q (w 0x9a640e80051046 0x9a42a783b50a49 0x4d404b806f073e 0x5d4017839515aa) (w 0xe5c405802d1026 0x3b8435d8ea1148a 0xdc2017c815039a 0x15345dc413584ee)))))) (q (q (q (q (q (w 0xdc664f801a84d3 0xbac3508b150ed5 0x207c085889c873f 0x20540858d68876b) (w 0x147e2a18b688a0f 0xc722b8c4e513c9 0x1adc55a431d8b56 0x150c28c45819b26)) (q (w 0x1776335801a8b57 0xfce32383f30989 0x3b8a284c4890a11 0xd32309c8511b3e) (w 0x19442ee46319282 0x392a328c47f0b16 0x162c55c466b9412 0x1aee5c3801a8d6f))) (q (q (w 0x71236bc96f0035 0x7a456841c5812a 0x1c162eb8e748dcf 0xca385c4e51b2d) (w 0x17ba390c4e5185e 0x170213dc27b080e 0x11841654407803e 0x170668a801a8597)) (q (w 0x22cc4ac8beb0275 0x1141d0413b803e 0x13dc2b088570e4b 0x1c964c987248e6b) (w 0x77a39ac7350331 0x249c45941df803e 0x1fe23dfc8b71162 0x7c18f47f183ba)))) (q (q (q (w 0xa941518b34863f 0x1fa40ec87e4854b 0x7b40ee88048fcb 0x83c38d47e58fca) (w 0x27ea38dc2110426 0x2c8c22547ff82c6 0x20464df801a901f 0x1f5a410c59519d1)) (q (w 0x20ac45088930a72 0x127c00d47d7913a 0xc263268308893f 0x6a17bc2f70035) (w 0xbec00d42f985f2 0x19e633c801a85f7 0x6a33ec67d0035 0x198c00d46658cca))) (q (q (w 0x199e333801a8cc7 0x6a334c6690035 0x193434245958b2a 0x164e32685928d0b) (w 0x6a32ec65d0035 0x196c00d46618cc2 0xc1e32683068cb7 0x6a2c2c01f0b09)) (q (w 0x125c00d46758cea 0x126e24d801a892f 0x12aa253c64d094d 0x129400d44ab8c9a) (w 0x128e251801a894b 0x1a4a31bc01f0c6d 0x7c34c4693803e 0x18d600f86348d33))))) (q (q (q (q (w 0x160a34ac01f0d29 0x7c2bf4583803e 0x1a5e00f86968aff 0xc12185c64d0615) (w 0x19dc00d43058c9a 0xc06180801a8cef 0x18e217fc2ff0035 0x7c3b74639803e)) (q (w 0x1e0632687808edf 0x1d622ccc64d0b31 0x29b400d4759803e 0x1e1600f87849083) (w 0x6a42bcad10035 0x19ec00d485f95b6 0x220e49b801a8cf7 0x1f72357c01f0d5d))) (q (q (w 0x7c3ef47dd803e 0x211e00f88468fbf 0x193a461ca6b0035 0x2d5400d464f803e) (w 0x23963268ba291ab 0x2e2a479cbef0035 0x2ff400d49038c9a 0x21e643c801a920b)) (q (w 0x2e3249bcc190035 0x7c3f049558c9a 0x25be635801a8fc3 0x6a4c5c64d186d) (w 0x2f1400d499398da 0x1c2600f87089377 0x6a4dfcca10035 0x7c4a345118a22)))) (q (q (q (w 0x2786590801a928f 0x32b24f3cc810035 0x259400d49f1803e 0x27ee63f801a92cb) (w 0x2b6217ec01f05f9 0x7c5ae4a458c9a 0x26f64de801a949f 0x6a533cacd0035)) (q (w 0x7c4a24a6b9aee 0x29b668b801a928b 0x6a53bcd930035 0x2f8400d4a799936) (w 0x2aee00f8aba959b 0x312a568cdad0035 0x7c51b4ad98c9a 0x2b6e705801a946f))) (q (q (w 0x6a58ace110035 0x12ec00d4ac7958e 0x2c86728801a8977 0x18ca591c01f1a21) (w 0x7c65e4633803e 0x26be00f89ae96ab 0x2bfa2bcc01f0af1 0x7c6f24aff803e)) (q (w 0x2cc600f8b3096bb 0x2e42579c01f15e5 0x7c4cf4b69803e 0x1f6e00f87da933f) (w 0x6a5bec01f1b55 0x3aac00d4a87950e 0x2e2e00f8c58970f 0x6a54ac64d1529)))))))) (q (q (q (q (q (q (q (w 0x265c00d4b8d9de2 0x2ab600f8aac932f 0x2c9a2bac01f0ae9 0x193459b4b278c9a) (w 0x2e4676f801a966f 0x1c3a0f4c1e90035 0x2c6400d470f803e 0x2e8e761801a9633)) (q (w 0x29f236dc6db0035 0x7c77e4a7d803e 0x6c00f875a974b 0x20e00f80828eb7) (w 0x323a3bdc64d0ef5 0x7c6514bc5803e 0x2fbe00f8f3e97c3 0x190220bc64d082d))) (q (q (w 0x369c00d4641803e 0x2ad655a801a97fb 0x6a0cfc19f0035 0x7c3504bfb97f6) (w 0x30600f80c08d43 0xd62604cd030035 0x93400d4359803e 0x16600f8058849b)) (q (w 0x169260cc01f19bd 0x7c11945a58c9a 0x243e00f890e8467 0x147261bc01f1e45) (w 0x7c480451d803e 0x291e523801a9203 0x360a338c6710035 0x7c4664c4b8c9a)))) (q (q (q (w 0x12b632684ac919b 0x1daa53ac64d14e9 0x7c5b8476b803e 0x50600f814096e3) (w 0x311255fcabf0035 0x300400d4c458c9a 0x5de00f81769803 0x6a628cea50035)) (q (w 0x305c00d4a3f947e 0x3166674801a982f 0x34825e8cbd10035 0x7c6b94c6b803e) (w 0xb4600f82d098db 0x273263fc01f1e75 0x7c69849cd803e 0x2cb600f8b2c9903))) (q (q (w 0x2c0a5e7cbcf0035 0x7c1d24b03803e 0x7c5ab801a874b 0x1e763ce801a96af) (w 0x35fa647ccf30035 0x174c00d4c9b803e 0x307e60f801a8ba7 0x371264fccab0035)) (q (w 0x300c00d4ca1803e 0x2c4600f8b109807 0x6a651c01f1ba9 0x383400d4cab9b72) (w 0x2e565ca801a995b 0x179a440c01f1101 0x193446545e7803e 0x227e00f889e9197))))) (q (q (q (q (w 0x2fd2042c01f0109 0x7c51c4bf5803e 0x14ae00f852a9473 0x26a600f864d1351) (w 0x1b2658ce1d0035 0x7c0ae406d803e 0x13600f804c82bb 0x110a306c60d0035)) (q (w 0x7c09a4443803e 0x7e00f839e826b 0x6a1cfc64d0a0d 0x30fc00d45078b02) (w 0x1936373801a8b03 0xaf200dc8210035 0x29641d046e78592 0x20864ac88b28743))) (q (q (w 0x31d24acc20113c5 0x188434149e38b1a 0x8c611886a90d4e 0x1a0e3ef858d1bb9) (w 0x22ba52cc0591135 0x34ca61fc8b105fa 0x32ee42c885b13ba 0x35e06b81930365)) (q (w 0x64e31b8a410c69 0x236441989190fe5 0x237465481e303da 0x3a6444546379026) (w 0x98a46ec8b1115e 0x7c401642638c4e 0x32f63e18e1e9483 0x224a668c6b51139)))) (q (q (q (w 0x22a266fc89d0d6a 0x31fa674c8b30d6a 0x5645f74cf385d6 0x224c0f2827e9a03) (w 0x340e27684e51016 0x340a688cab11141 0x3342681c82b0a42 0x139444986a90c42)) (q (w 0x227268ac8971772 0x345e310869d1e6a 0x119c2288a5d1139 0x1a8c34389471b1e) (w 0x224c68a83651a2e 0x340c44b8bb909ca 0x202c272889303ca 0x794688882b09da))) (q (q (w 0x13b440584e51126 0x2bbc19041e59056 0x2ee2190c6210d52 0x7ac5584a5d912e) (w 0x2a2425b88e49a07 0x226468c825691cb 0x1f7459387cb15e2 0x794019889511ca)) (q (w 0x312460e4257913a 0x1cec3cb825691cb 0x14dc446889508ae 0x114444e88e50a66) (w 0x20ac29488910b0a 0x95e58688970a42 0x14ce1dc840b1205 0x20ac0f58c2b04ad)))))) (q (q (q (q (q (w 0x102c2a5890284af 0x7ac13f45378772 0x1faa12bc2571056 0x79c405873b92fe) (w 0x224a472c89703c6 0x345612b8d1189f2 0x23e43b08c2f0aa2 0x15460f280331122)) (q (w 0xd0c09c8069032d 0x222c1b581590682 0x223443188950aa2 0x7447283550dc6) (w 0x20ac12b8893177a 0x30bc68a880b0206 0xcc44888f90ec2 0x392444e406983ca))) (q (q (w 0x34041b585211b1e 0x279403487eb0dfe 0x1d8461788e51a2a 0x224c448803311f2) (w 0x1a641581e504ae 0x4e628a84b71205 0x1fac5788c571691 0x1aa40ff8cc906ca)) (q (w 0x295427c8b2713ca 0x144c4a6896d039a 0x150c09c8897096e 0x1cac12b889300d2) (w 0xcc47c876106aa 0xc84635419783ca 0x28740ff8cc906ca 0x26ac4f286a9039a)))) (q (q (q (w 0x295427784f9164e 0x65c47c8761112e 0x1a42a180330996 0x65e0f282571126) (w 0xd943f580a71691 0x7340ff8449089e 0x2c9c4d589e50d52 0x11fc52a84ef09f2)) (q (w 0x1d3c3b08197099a 0x225c1aa88f90e56 0x150c09c83fd0066 0x79412b889300d2) (w 0x14745af8898814f 0x1a8c2c984070d0e 0x29c52a8b270a6e 0x95c44980690a86))) (q (q (w 0x1a60f28033112e 0x227425c83410599 0x1cfc50e8af11116 0x101c1e188491132) (w 0x2c9c215814b1246 0x218c44a81390a32 0x120c23f851d111a 0x202c0f1841b099e)) (q (w 0x225c52a854109f2 0x23e43b08c2f1122 0x29e41581e50066 0x29c0cbcd031125) (w 0x29e03488a11056 0x65e45081971055 0x78c3f582c71159 0x20ac44b85410412))))) (q (q (q (q (w 0x224432786fe84af 0x13e440589e504ae 0x29c0cb8a5509de 0xd543e8882b112e) (w 0x1abc36988f90eda 0x1a60f280691142 0x1b4448c82670fd5 0x13e46d1880b11f2)) (q (w 0x1a4053c89709ca 0x5d469e41979092 0x2c403f41e583f2 0x6c40e582a900a6) (w 0x2a0c7a14053835e 0x3f408180530296 0x1db426684cf003a 0xcc47c84890ec2))) (q (q (w 0xee425784dd0986 0x22444058863112a 0x162444b84f903ca 0x14e0cb806903f2) (w 0x2d741368d411b31 0x26b4617407f83da 0xefc03f880a8207 0x14c10487eb10d6)) (q (w 0x225c27c81730b12 0x95e0cb806903f2 0x2cd419186ad1519 0x222c12b83651a26) (w 0x10dc21a84f902e6 0x21ac44b8053077e 0x65c03481f90b12 0xe541b2807e82e7)))) (q (q (q (w 0x10dc3f581730366 0x162402983bf0412 0x65c0fc889710d6 0x14e27c880b00d2) (w 0x225c0298a491c8d 0x14e034819703f2 0x1484029827f1125 0x2124029889303c2)) (q (w 0x114435a8cf680ff 0x5ce0298893128e 0x15640cbc1e31055 0x95e40581f11126) (w 0x7ac0f3873b1125 0xaa612b8267912e 0x72c05f806f0249 0xc8644b8e26859b))) (q (q (w 0x95e12b82a91056 0xaa644b897f1e35 0x26462a897d10c9 0x72a058c0b1012e) (w 0x351a058c0b1027e 0x2c644b80b1034a 0x2c1409fc1250291 0x68c09f40b18162)) (q (w 0x2c405f82cd00de 0x49476488648163 0x2c605880970132 0x31547198e6b18d1) (w 0xaa40588037007a 0x20aa09fc257039a 0x202a09fc13f04ce 0x224a0cbc13f032e))))))) (q (q (q (w 0x202c44b81f11232 0x202a09fc197027e 0x7cc0f6889309f2 0x223a09fc13f0fd6) (w 0x1d6a0cbc3b9098e 0x22841ca888b00a6 0x78c40583a11122 0x1fac09f81d31092)) (q (w 0x20ac0f5889303ce 0x49478d4257912e 0xaa60e682678292 0xaa40d182cd1e35) (w 0x2fc03b806f1522 0xaa612b81cd112e 0x3c44328ded1e35 0x95c03781cd0346))) (q (q (w 0x95c03781cd04ce 0x68e44b84371522 0x292478d8b050249 0x95c0e688970292) (w 0xa8c1ca838e84cf 0x225c52481b2859b 0x3bb20d9c257039a 0x1afc1df889b086a)) (q (w 0x22446ad852707e2 0xdb40d9817102ea 0x3c6c16683951116 0x3e407b8979113a) (w 0xb046fe889304ce 0xaa422881a3017a 0x4fc45081cd112e 0xf984ae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(13,129208119894130),(15,66499000275189672045895722),(16,515043509127709532471063355532),(21,127008760782983),(22,1008889885521879064),(23,123155503128600),(24,1040418382992457758),(25,14362787926),(26,82209907429036953385967623),(29,12765664871794137030682),(32,900811744359817350),(34,1013431425616298014),(38,168799163856272483143475468785030770507810),(41,123707272880182),(43,11437499272096353927190),(44,59380809293866),(46,129207784038539),(52,100066028052534),(53,916146356987535491015058538524),(54,66196436693305051794628622),(61,68726725247035),(62,1085492869623144608),(63,995395583811149878),(65,17780392065163276738257190911681462289),(66,130869909619354619324129297),(78,11621714496409299034126),(79,12987070831177098764368),(81,563012082338103325),(83,1013409982253023263),(85,31738066224962816010682402),(88,42041297947469305047510936610424291382),(91,193520556802080),(92,66498631664601462463430801),(93,1139538264376049863),(96,1193225992035504769351963476334033625973735442),(106,515045021133498247701884706958),(107,4462669911486872350414054800588938),(117,139103926288611),(118,569507429509121542460664840206),(119,9335137998015148032176),(124,55011770149252202993467425),(125,66496823753066854281781387),(129,63228026216470),(141,118477903405421912725274630),(146,716156463526002742),(153,8412634118807092347014),(154,2535566149850446600698311792148511),(156,990912328907702387),(157,8855274911783164182576),(158,193528878342176),(159,139100435169313),(160,270233571908861969),(163,544756488992145071750031548561),(166,136129065524031292410574559762779549745185),(167,9298244509318174343339),(169,127006882013353),(170,4746638510285410799007433988112416),(171,131952066560025),(174,409868250168680467),(180,1338782645162543749576811622776838),(182,1825580289944514897476308764278790),(185,8707682954687830999072),(187,4612167956919937654801),(189,67707963308071667656384545),(192,8855279415932480438384),(194,1080980472493310064),(201,911158025053400111273719726114),(203,8412710710237931446422),(204,86871888822305),(206,8412710711340798935190),(207,139103322218610),(208,66800826086393288456257672),(211,183632065593358),(212,16107610289),(213,62871116281940435107168392),(221,856757874586225719177164103711),(223,1288047087694594070),(224,1288047087694594062),(225,2213825479221526577166),(226,1288079525166702614),(227,132506386702545),(231,8855148809893817745441),(239,2147737626),(242,1026944424796741789),(244,121510666362994),(247,9298239962829606887517),(260,8412728728488221335697),(267,91819019944070),(268,94018043199622),(269,98416089710726),(270,124804368777350),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,99515601338502),(277,131952066560054),(280,9335137989766931775669),(281,481941791085092944),(284,14362820694),(289,10847144912192706764806),(293,100066833784966),(294,9039895508444775866482),(295,1085493967993495686),(297,282282671486287045049480118303),(299,100066027552801),(304,15436406921),(305,9335151492319476555933),(308,1026942225773944989),(309,1630362445917413435),(317,1630361895557357579),(318,10994736881380184383498),(319,6510313504),(323,102266125508746),(324,128655344107691),(325,128654404575370),(326,128655344099466),(331,91282533294887394091450382),(338,544757696995631995089851752600),(339,564563830191873523129261367439),(342,9298244507666088411316),(348,8670960626971792859293),(357,508963388580618257),(359,10551929453568162258958),(360,202317723697169),(365,72543223819644666194804872),(366,1058466323049431179),(371,83572547788824),(376,1338782651207984607975840436797446),(377,4317051569788667977746),(379,100617462112370),(380,102816485367922),(381,99517816004722),(382,517972787932479526),(383,100617327632498),(384,102816350888050),(385,837769598330101906),(386,837769598330101875),(387,819754100241612915),(388,837768498751094899),(389,837769598262722675),(392,981871590654828571),(395,35365286590338448249724962),(398,134702188298408),(399,62129386946608),(400,9335047896880777470006),(410,8486340029207381065789),(421,503678055741790088286143465109240276279323),(426,413),(428,58830449360938),(429,1139539913509093490),(440,1017933926738837618),(442,347),(446,2515266397298923014271456770277404),(463,6937138747480824195424324179124279),(464,1026944424796692625),(466,7870515857365382719099762496520224),(472,14794739153262386675778),(474,8855256894083166822423),(475,14430052505),(477,1139544861915750605),(478,9298244509318241820880),(483,1139543208419901470),(485,139101979770994),(490,1612345848116207671),(492,12765583798203610259485),(499,119856968712247),(500,1044962122311319761),(503,62871485144761566481203340),(505,1139543212715114672),(506,435805674616520401644369838214),(509,138554573168781),(515,6912925718),(516,12175328519691929477130),(523,70730241085215083955568755),(530,13429788193594314203180),(531,15200626076826045120544),(536,563013732679901244),(542,508960086354550806),(545,55497358159826741481688601287779958817),(548,183623811153990),(549,183623811153934),(550,183623811121166),(551,183623408467982),(561,183623811121183),(563,4026925088),(564,1585329197751205905),(566,1026944424528715921),(569,1026944424327389329),(574,131955691233424),(578,1139543210836172973),(579,1058472919313989746),(583,157236001497113),(584,12470404365078758055954),(585,103375628089504463476916294),(587,118211795902578),(589,120410819158130),(591,120410953375858),(593,118211661160562),(594,120410684416114),(595,981902380739747955),(597,963886882650996851),(598,119860928594035),(605,8338910223695174844530),(610,1139540462124204220),(614,188022327492678),(615,188022327492630),(616,188022327394326),(617,1540278906820018198),(620,1630359),(632,1085492869622636697),(640,8782530966338483356782892159221774),(643,1139539362679431282),(644,12765664863547799822410),(645,1558296054712647706),(646,1558296054712582170),(647,1558295504352788506),(648,1099007516862759026),(654,5839044630),(655,1139543211977171104),(657,117269494288334069109948482),(658,4462655047742924050855373231497355),(661,563008783401017429),(665,8670960626972396986483),(667,9335110967620351402099),(669,2028478672963555933725056765018140),(671,1026944424931451080),(676,66196547657538609962229900),(681,5132043911673302775957305420914833),(683,8301958157414907936913),(688,86871888756769),(689,9298172442926029996188),(691,1085494518957654216),(692,1504258906900848657),(693,14831853600),(694,1085494517749383337),(695,1135039612819210412),(696,1013409982320934935),(697,10551947470165694996497),(698,66196141802114400741752854),(699,594280736224072889046363529242),(700,2147737622),(703,193520556802128),(704,1139540460714762354),(705,1585320401323032608),(706,193520556703776),(707,42041460300847410784164049526129418254),(711,194620672491619),(712,194621209395299),(713,15705333875),(714,129208120270962),(715,15705358563),(716,15436898419),(717,10551929453568162258970),(722,9335137993614417010803),(723,1139543211641249949),(724,130304208887976),(725,1139534415481421978),(735,1044962122311057585),(736,1035946121862733938),(742,15570804917),(743,1621357445551554600),(745,76473450461718548955234418),(750,124258908258418),(751,1085481872895901865),(752,1080992019110232232),(755,481941790816395278),(767,129207784546474),(774,72846451641952924212052082),(775,277331515939561726010775109666),(776,2515288693821595256373964144181282),(777,856725237389422676683484782622),(780,66499000698567076326113426),(783,1058458625931321514),(786,5111746641951926574232986437550094),(788,16616688732435513717128867459444711430),(789,130307833176253),(790,1135039063399170220),(792,427411269541433626037819477481425268195334),(793,517972787932512298),(794,1657386792527921200),(795,119856968712225),(796,1657386792259289136),(797,8855405529915917942896),(800,91282533493061179851276302),(806,1139540462728306802),(807,940939013525403965817992208413),(808,97863179329587),(811,123323641973908741550309414),(813,134705409843314),(814,134705409581170),(815,416),(816,124808731189362),(817,134155586912370),(818,134155586650226),(819,134154512908402),(820,1099002567986659442),(821,573056111261534617207921430499201758068770),(824,76171219020334484220420210),(825,59485224696296469153607600217912557602),(826,16980549746),(827,16443416690),(828,16443154546),(829,9335133493865563725938),(830,139104664068210),(833,517973337956999210),(834,1135041810500321395),(838,152227352245898735853438920788771769869130442695315312653034463304),(841,1711436585663037532),(842,1711436585663037500),(843,1711436585662906428),(844,1711436585126035516),(848,517946396431958042),(853,1139544860908814445),(855,432),(856,1504261105521393678),(857,263428181326936634102202938887421365459705803424514054),(858,7584096288),(859,1612413468081315895),(860,1441220607818858525),(861,8707921675711766282354),(862,14351864145614343323654),(864,14499438098204019736582),(865,14647012050793696149510),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3449143),(871,508966138030817312),(872,3514655),(873,3547451),(874,37783101309053563839332412),(875,139102315233394),(876,3481873),(877,1139539909952118898),(878,3186971),(879,1035914782559182865),(880,3318043),(882,3416349),(883,166033839407118),(884,3121439),(886,12618090917005437362198),(888,8855419042361449373723),(889,8892357587952934846621),(890,9298240006262598221958),(891,14647165183078376472610),(892,14794739135668052885538),(893,3187043),(894,6125540270295956658547411164413986),(895,100066228912182),(896,3186987),(898,15503794342),(899,14905446625006609326090),(900,270242368740130830),(901,1013393482733314071),(902,8892389114799929794740),(903,56628540162062),(904,9335137998015013953709),(905,3547439),(906,12322934004627232448526),(908,9335151504965135564988),(909,30238918754318),(910,3547447),(911,3383611),(912,12618586356396768059414),(913,131953610063897),(914,8412728694399401336862),(915,14020088509750865256508),(916,711649014735487006),(921,3547457),(922,1013396788046209054),(923,2028471242300489109506482273075206),(924,3318099),(926,1035908187906162790),(928,1115127104275570395223909618900013957127421958),(930,1950141653927059482),(931,3383631),(932,1139531664017686696),(933,1288047087694561297),(934,3481935),(935,3514703),(937,3187027),(939,1080944184179867760),(940,3579060207452397240342),(941,563012631691485213),(942,3449175),(943,708174246064032567532456902743),(944,3514711),(946,13356005721448725102666),(947,1932092074401251350),(948,14315231909132372639788),(949,63779392602162),(950,3514715),(951,17594266599438),(952,2515266406971510306941989988876316),(954,702641815480746012),(956,72845344589573134576918664),(957,1085494515601875059),(959,508966138031079456),(960,1062974317032202355),(962,53328394534929),(963,222108463186019),(965,2941249),(966,1139539913509404845),(967,202317723697249),(968,3481959),(973,3383659),(974,37783138157505163081015310),(975,37781108803955435071840278),(976,1085495067773632685),(977,8892321555856307388570),(981,7564079388915934544008),(983,68725987041312),(985,8265127720761850642528),(986,563012083009585200),(987,14362001441),(988,1085491219214500000),(990,3416435),(991,76171182126821592487378992),(992,1585335794821455904),(994,35365286459720864111280180),(996,1135035763588563019),(997,3449191),(998,1139543212648169641),(999,11585118278274758623261),(1001,131953610391664),(1002,9298212975316300472413),(1003,9298240000217700335670),(1004,1540294301392265303),(1005,3579078221848289452046),(1006,420),(1007,424),(1008,63228831555671),(1009,1026919683100868776),(1010,86871620321313),(1011,1771058585456223633422),(1016,1035907085977788447),(1019,8892344039765488967711),(1023,11585118278274758623263),(1028,684627416971264024),(1031,55497297290311987246705499096362401806),(1032,1062978720179241074),(1040,1080966175620202557),(1044,12765628834200420835359),(1048,1139535512979595432),(1056,1017933926604423282),(1059,58830046847058),(1067,139104060407922),(1071,115461003321458),(1074,819735405792378934),(1076,837749804301860922),(1078,14315123807345938333762),(1080,981864992377716826),(1082,1008886590141939808),(1084,9003029041347177382002),(1086,132505983885488),(1088,8634085085595334041626),(1089,1058473471284658290),(1090,8043618172539943247899),(1092,1135006073687965820),(1095,68916926097736737762754708),(1103,15052993577442152562720),(1106,166029477363729),(1114,9335047916672053362721),(1121,124259646742642),(1123,183623408467999),(1124,16175046832),(1125,1666451723256750181),(1126,111230030553349177599197214),(1127,623994323983066634386366398496),(1128,123155906756641),(1130,1062978720179503218),(1131,8634112177563386011744),(1134,886435798775119776134854410298),(1141,125909115060257),(1145,1139536064748904562),(1148,428),(1150,287),(1152,1008893184392298518),(1153,8117553798412569755763),(1154,76473450448209949029367922),(1156,66496823744058005491163275),(1159,8080367511959551344662),(1162,1657393389933256784),(1164,125359426347153),(1166,111230473644551602149589088),(1167,13429788191944845393964),(1168,1504264404458881094),(1169,17594266632214),(1170,196819561537571),(1171,563012083009724464),(1172,3383583),(1173,7464550728467797809650427776295016),(1174,96723363809133163582980128),(1175,4612194984015327363104),(1176,86441553801713007995387935),(1177,2941215),(1178,8264979067335235330075),(1179,986399381619105906),(1180,125358755643545),(1181,3383599),(1182,193520556703775),(1183,14942159955973921456143),(1184,2028404386284037923462673126735878),(1185,1053965468308422689),(1186,53332488618016),(1187,6510215200),(1188,138554572242993),(1189,1062978718434410635),(1190,125358554357963),(1191,3547423),(1192,1360143716006101034),(1193,8855419025868775497821),(1194,8670983144970533838963),(1195,2482463),(1196,542279700448223087761007190156),(1197,10551947470165694996494),(1198,76171182131347190468673708),(1199,1360145915297792014),(1200,166033839439910),(1201,123155906691105),(1202,559615093345517799776568885302),(1203,1771076599854733148174),(1204,139104596893867),(1205,1139543212648366288),(1207,15168348274),(1208,3121505),(1209,9298167939323516395550),(1210,68915265661081574567952523),(1211,3514721),(1212,1085492868750647441),(1213,123155973406774),(1214,66496823744058005826723980),(1215,1139536065151049873),(1216,1035927979517337616),(1217,202326045237345),(1218,436899745416740896),(1219,12802558334100885135386),(1220,3416379),(1221,1026944424797094003),(1222,126454441230351),(1223,1139542662825083061),(1224,891425031278863904390825533480),(1225,129208120156274),(1226,1134987379708313724),(1227,1017933924591100018),(1228,1139536065151606984),(1229,1085491219281461263),(1230,3481903),(1231,270242368471695374),(1232,139102919499964),(1233,157232243359766),(1234,9335137998015014060236),(1235,13356005721448725045307),(1236,67707889642668918692904982),(1239,56628540211214),(1240,131956428898385),(1241,67706339863979995392180257),(1242,8264825944947636297751),(1243,1139536064883155144),(1244,3416445),(1245,990912325082046578),(1246,139103388975218),(1247,68312389450507019835555954),(1248,2892111),(1249,9335137994166656278737),(1250,3416411),(1251,70730425570671315716374587),(1252,1135035207524417638),(1253,53199119357152700186869899),(1254,409860003831472142),(1255,1139543210634641553),(1256,100956448816204169169207310),(1257,8486484121853924925523),(1258,138550948626493),(1259,9297996736012726255648),(1260,1035930179346415677),(1261,76170960720874309858590816),(1262,8633787858466026315806),(1263,990912328639144093),(1264,76171182131349938308202610),(1265,13355960682153648021546),(1266,963870386419859479),(1267,124257364779122),(1268,9334975834338937225364),(1269,3948013103324359688206),(1270,132505111175335),(1271,8486340030308973068315),(1272,1441184319573041169),(1273,229),(1274,132505111437488),(1275,16174882992),(1276,3481969),(1277,8671010171516100378738),(1278,1135030266030686301),(1279,129206173802669),(1280,1058472916629209118),(1281,11585118287070851473434),(1282,120410080493651),(1283,1135039063399309484),(1284,3449203),(1285,1035947773277192231),(1286,9335151504415446753448),(1287,132506655137965),(1288,1504264402646474766),(1289,264949393987766173110248816646),(1290,1080983763846643793),(1291,1360145915297710094),(1292,50780788071051228687237254),(1293,111829881547431942942285874),(1295,1612345298024710199),(1296,129207784136843),(1297,1139543212648317098),(1298,1139544862318485724),(1299,13651108582383788974135),(1300,3481963),(1301,139104060407989),(1302,11585073225236054728730),(1303,8597002492448422625334),(1304,3416427),(1305,117276946786431952537042978),(1306,139102985756733),(1307,58827899101234),(1308,563008781253271600),(1309,16107307057),(1310,14020088508102268911676),(1311,995413728706117746),(1312,1008889885925007393),(1313,819734300642762767),(1314,9298240003516101091443),(1315,132506654777458),(1316,15302631633),(1317,1035946125889290383),(1318,120410617782426),(1319,63779392733266),(1320,125359426822348),(1321,8412728721890346262685),(1322,15302664396),(1323,1085494518152036504),(1324,8633895941007986835498),(1325,1998953),(1326,118211191685174),(1327,123709823721632),(1328,9335137983717805637662),(1329,1288079525166710815),(1330,14362927238),(1331,8671014676764995158130),(1332,1139539913039519898),(1333,1099002568590942322),(1334,139104060145778),(1335,1013430326775750810),(1336,1139544861244612796),(1337,118211594494102),(1338,74055119180124525641859187),(1339,16980443250),(1340,8338874179505261527154),(1341,131951865110620),(1342,50583642456090),(1343,11585118260681968443421),(1344,563003285842837578),(1346,1085494517279621265),(1347,1099007517198532722),(1348,1053963273782313164),(1349,132506654998704),(1351,1414162721943052317),(1352,125359426732185),(1353,100956448811631300309286926),(1354,8670987648570161209459),(1355,8670996659617572462762),(1356,2730433392477196206094),(1357,183624683593798),(1358,68916704768357243251392650),(1359,11142914413086481104910),(1360,1139539913509396685),(1361,12765709907790813421594),(1362,76472823218374094898806817),(1363,1657386792527921249),(1364,307042983687456028022492430370),(1365,126455716831366),(1366,409860003831472150),(1367,72846303590546747498651680),(1368,68725986557981),(1369,1139534415615557660),(1370,139103389237362),(1371,72846303590546747498659872),(1372,1612345298024849463),(1373,32989308665882),(1374,100954161410866409458188302),(1375,124259109847154),(1376,9298244509318241714380),(1377,175929444237344),(1378,127008761110697),(1379,124257096343666),(1380,1044962122311327955),(1381,119861130453138),(1382,9335115476168116600946),(1383,1044962122311319752),(1384,8412701704137785655410),(1385,129758143275051),(1386,1008908581313396769),(1387,8892371075658583056529),(1388,138554908246131),(1389,139102986403954),(1390,1058466873409683661),(1391,37783101295536165739692064),(1392,9298244509318174712016),(1393,1612416766616289350),(1394,1062978719844090060),(1395,9335151509363786260680),(1396,9335151511563212128465),(1397,12322934004627232448586),(1398,1139534414742806685),(1399,132506654843053),(1400,132506990731472),(1401,17594266599441),(1402,132505379643537),(1403,9335151511563212128460),(1404,8296213655892576140887563882840074),(1405,15089999657227509891106),(1406,2028456387322249135360833805762570),(1407,32989308600346),(1408,8892168412026620747834),(1409,157786428899360),(1411,123708816728209),(1412,68723436568618),(1413,68723436552224),(1414,193521630584864),(1415,1139543212379873485),(1416,58827899101210),(1417,100954161428872561898864654),(1418,1139536062668054642),(1419,1040449725516931207),(1420,1053963273782337650),(1421,1504255606821888014),(1422,15975961310915394265102),(1423,9298240006267967611082),(1424,1139539913844637810),(1425,436899197002973213),(1426,3874208114831176294440),(1427,1067473522573025395),(1428,508963939007725600),(1429,2535581007851665260734022372622370),(1430,554653358480336185025299095566),(1431,76473413581748347780825288),(1432,436896997509955606),(1433,1139543212648267957),(1434,544757697290793403921059741836),(1435,981902925864427635),(1436,2332724718724998253256490438705158),(1437,9335137998015014084826),(1438,1139544860908757149),(1439,7383693401798483610300883088785451),(1440,9298240005718076661856),(1441,1139536064882999453),(1442,1058458625931436205),(1443,901317066687058524539715936288),(1444,175925887369248),(1445,123155772538913),(1446,127008761372873),(1447,1612345298226266150),(1448,1040455773166428295),(1449,1540414696841625607),(1450,3221569574),(1451,8338441782257879834653),(1452,1044962120432017577),(1453,1044962121573015718),(1454,32988167667729),(1455,127558852821063),(1456,1058466873409265803),(1457,1058466873409249419),(1458,990912328638914717),(1459,168229171781655),(1460,517972787932618807),(1461,100616455241779),(1462,1085496717980950733),(1463,131951059927055),(1464,508963388580306958),(1465,13318999609771288756258),(1466,1026940575969542290),(1467,123155906789409),(1468,8634112156672665083962),(1469,8707921659766699933834),(1470,517946946456313882),(1471,128657491894475),(1472,139104060137653),(1473,127008761258150),(1474,1080987063387693087),(1475,623994324019964650324212531314),(1476,139104396075209),(1477,14020088505352482938909),(1478,1017931725567844466),(1479,8043600154838469697559),(1480,124255217016946),(1481,1135030266232520905),(1482,1058472921327566962),(1483,1135039612953428137),(1484,1085481871217631337),(1485,8892357587952868188320),(1486,9298244509318174605513),(1487,120960977158219),(1488,128654740119690),(1489,990912328974811250),(1490,8634058098082430205982),(1491,15302492313),(1492,623988277582909994478114914452),(1493,1026942225773822109),(1494,1900661),(1495,1044962122311057576),(1496,1139544862318362829),(1497,1085496718383489169),(1498,12618090908207934595091),(1499,6863008549520195027115),(1500,15302582476),(1501,8670987640872774353051),(1502,1540294300586926150),(1503,127558852821206),(1504,86446239720617418101612558),(1505,1139539913106604205),(1506,1585320401255899168),(1507,1441220604195110944),(1508,16980443317),(1509,1139544860908806325),(1510,139102986395829),(1511,1017931725836279922),(1512,76472970823857381001461874),(1513,67707963312575267686416417),(1514,1139539913106366621),(1515,97318256050320),(1516,129758144053347),(1517,1062978719843696715),(1518,10551803352778528759833),(1519,76473450479740095230066868),(1520,1072086299601816092997629239310),(1521,8892393620597372199057),(1522,100953939833753197487767566),(1523,1135039612953878729),(1524,139104597278893),(1525,1080950782457413665),(1526,130306826453197),(1527,517964540790104090),(1528,1085497268139303115),(1529,8412701700842472407194),(1530,202317723697232),(1531,72541378996546480933953562),(1532,1139544862318100653),(1533,9335137989767737180274),(1534,9335070434673949311090),(1535,282282369181081190045405478946),(1536,139102986281074),(1537,9335079443522471428210),(1538,1058470170803519626),(1539,7932807100959110078600),(1540,1058473471284396146),(1541,9335115476168116633800),(1542,8412701696994047139994),(1543,13651153627726985224245),(1544,1008927827197239452),(1545,6368958896100940945218756199923752),(1546,125359158288584),(1547,1139531664151781490),(1548,53332421115933),(1549,9298244509318241714379),(1550,1139543212648333516),(1551,76472897009856740022730866),(1552,1666430276136091730),(1553,131951999451151),(1554,1044962120432017543),(1555,950361788171845811),(1556,100067437764751),(1557,353),(1558,16376455337),(1559,1540294300586926102),(1560,5903674262249538740366),(1561,1504264404458881038),(1562,64987511238522682488291475),(1563,17044175241230),(1564,1139544861982884049),(1565,1139536065151500448),(1566,100066161770511),(1567,70730646787462470421659686),(1568,188023401275474),(1569,1085495068847743176),(1570,8080637785666051260531),(1571,134706349572304),(1572,1139543211641536717),(1573,138554035830899),(1574,1292595222442418224),(1575,27808651491857247890653210),(1576,9335079420979664191602),(1577,2150183023526277184971203076702218),(1578,6715331001493094449206),(1580,129207784349810),(1581,1558304301117038618),(1582,123615100291544634567647238),(1583,208915598639157),(1584,1747451634491203618),(1585,122407096840658888262115334),(1586,1837530227665338408),(1587,1819509228529131554),(1588,819754099772031030),(1589,131951059501088),(1590,50031738830877),(1591,120960977551507),(1592,1085496718383677665),(1593,767614100285683726121861111835),(1594,1630361895557619754),(1595,8670987648019666911370),(1596,70427603630808318149271692),(1597,139102986313901),(1598,15638102220),(1599,58827831918618),(1600,123323420671525002857168928),(1601,1139543210836074669),(1602,11585118287072999202845),(1603,1080950781651591198),(1604,123159732207712),(1605,1058470170803470504),(1606,118209982709815),(1607,1058470170803372146),(1608,8486322015906839584791),(1609,120410819149978),(1610,1026941125658214554),(1611,67707778714526292569571424),(1612,98416425255046),(1613,56628808704011),(1614,1035946125889290374),(1615,1139527816330846322),(1616,3689646071011162185745),(1617,30225580730831875955023898),(1618,8043748777478558138458),(1619,1040455772025569414),(1620,981868288160776225),(1621,1058472916428152946),(1622,73753072219680453824766066),(1623,8412701704141543784598),(1624,8597223188074167689330),(1625,255045873673483131460744527882),(1626,28455182449),(1627,129204025663563),(1628,11031603344631304355874),(1629,896339319089276680710371368990),(1630,120906233110587044828446770),(1631,29922832695026112912244742),(1632,1139543212648112304),(1633,1085492868750606512),(1634,1441220604194979857),(1635,1139531115805270173),(1636,12618608874397387907154),(1637,188030649032726),(1638,1035951071812124711),(1639,132506655146150),(1640,1080963972637048864),(1641,1139539913106628796),(1642,8634058074443668545626),(1643,132506990543049),(1644,10604380175),(1645,85772108693537),(1646,123155772473377),(1647,1080987068085485600),(1648,1080966171660525626),(1649,1058469622188712090),(1650,8855274911783164182555),(1651,1085496716772876457),(1652,1080987068353953824),(1653,8855274888140710928435),(1654,563012083009732650),(1655,68727060520992),(1656,9334975841487306236045),(1657,517972784979566618),(1658,837768498281513018),(1660,1035914781552861214),(1661,810742502202261534),(1662,9298244509318241452204),(1663,1040455773099180166),(1664,4243165518152532975645),(1666,127004733890631),(1667,1139539913509134509),(1668,8855491084563197567006),(1669,123159598211216),(1670,8892375604000980631728),(1671,1139543212648366256),(1672,100065826570294),(1676,8634112154473641828406),(1677,247615514129579596624601300998),(1678,12618608874397790560338),(1679,6369256037377223101650926905475099),(1681,1085496716369961130),(1682,990912328102027403),(1683,1139544861982433437),(1684,8892141388778314014750),(1685,1139544861982810317),(1686,132506990731440),(1687,1896078671618916402),(1689,1630362445917470779),(1690,9298140884736309698590),(1691,6510313497),(1692,8043744303020015943879),(1693,1080963972637270070),(1694,8412728727934975844506),(1695,3800421136335905357838),(1696,129206643695786),(1697,157232310509590),(1698,711652309847171095),(1700,1026944424931451095),(1701,8412728727936787808413),(1702,53330273763357),(1703,1013430876397363345),(1704,13691691161),(1705,1026944424528289937),(1706,13208386729564038815782),(1707,1139543212648169648),(1708,1134986279256858705),(1709,119860794843274),(1710,1080990366620844071),(1711,132506655056048),(1712,381),(1713,1085494519091929288),(1714,1062978719843827884),(1715,9298240006267967209642),(1717,9298244509318241714317),(1718,1080987066475348001),(1719,124806650757288),(1720,1026919682631073959),(1722,1085496717980688557),(1724,15100985430),(1725,34563579159943353538542336342077063198),(1726,1080992565912535083),(1728,1612345298024849446),(1730,968361341193633816),(1732,1053941280395296874),(1733,1026919682631098536),(1734,11437373171306787553299),(1735,7583793184),(1736,1085494518957392040),(1738,1008926170479853643),(1740,1053944579600334891),(1741,1008905284121591904),(1742,37222846517226809697148522232261279888),(1744,7896044219949998620695),(1746,1288077324331507737),(1748,8892357563211104788625),(1751,196819494387753),(1752,1504258906229653535),(1753,411077715929231053555777610326019267510278),(1754,123155906297871),(1755,132506654974128),(1757,11142315362309506523184),(1759,1139514620849135674),(1760,7564011834922329391252),(1761,41875225666782005104206695762565955729),(1763,235850210787342),(1764,13356005721448725102651),(1765,335),(1766,72543223797119520225738892),(1767,1035914785915191329),(1768,1504258906229702670),(1769,1085497268072366262),(1771,10551803340134145040398),(1772,122408351372412926619615298),(1773,91284894117785883143143462),(1775,1080950781652107297),(1776,123315045737123898500644930),(1777,76473450479742294387392700),(1779,716158662482206859),(1780,117570471193471488694116358),(1781,16376537319),(1782,5903674260600472608903),(1783,9298240000211928178720),(1784,1135039057962598461),(1786,9298240000217968279584),(1787,8855419025868774957083),(1788,1085496717511073962),(1789,157785757728790),(1790,1026944420635943057),(1791,123705662603297),(1792,117570471175457090184601610),(1794,10604478497),(1795,1585388572453380128),(1796,9298240006267967348906),(1799,76473450448211049077776560),(1801,102265185058831),(1802,131955824918609),(1803,8892371100398333034664),(1804,8043744286519219970071),(1805,12765583798204147130397),(1807,112443752373284640605503538),(1809,224307486441571),(1810,139102986346675),(1811,1139536064882647193),(1812,1085492869623152800),(1813,8117526762517664342156),(1814,72845455256526777952116878),(1815,1771076599854733115406),(1816,132506990731345),(1817,76472675437228434505547921),(1820,2535548817784198423396314847182882),(1821,29922943411521552621125642),(1822,108816532138533191453835302),(1824,1085496718316380305),(1826,108211921663782136048042022),(1827,1026944424058552477),(1828,1085491220019667089),(1829,503638508409663170661393010583121042931746),(1830,61479310108601461262377078136464834594),(1831,4126065276986384654138953477574499029129510946),(1833,1139540463197847709),(1834,837755302798901281),(1835,9297978721614216740896),(1837,8782530966338483356790588807725070),(1838,12323560027517237338186),(1839,66498483964537087903039633),(1840,6678442016945168629896),(1841,124836680609126722669117471),(1842,1414189110893436978),(1845,76472675473257231524511897),(1847,132506654998701),(1849,13429788193594314154028),(1852,1598832846787977250),(1853,16616688715104353277841031299877453839),(1856,1085496718316142765),(1857,1139540462795194525),(1858,1080962878159519856),(1859,111829881506892948957519927),(1862,9297870667660967288857),(1864,122407096840672632358789126),(1866,1139543212379734221),(1868,13208386729564038815799),(1869,981870487184031777),(1870,9335151502765776666776),(1871,1080947480969617441),(1873,1080990361923018823),(1876,9335137998015013798060),(1878,9298140900131283918875),(1880,1135035761441079339),(1881,1080950778497736734),(1884,1053965467771551777),(1887,8486484144393913065499),(1888,1139534415481405600),(1890,3947873480190300774426),(1891,138550747037726),(1892,5792966772361025167496),(1893,5132014178744612506526785484234889),(1894,56825306493165181198278796),(1895,139103053611165),(1896,1139531116342124698),(1897,1035914782559707169),(1898,5829828728713110102049),(1899,203417369329699),(1900,121510666264714),(1901,9335137998015013822650),(1902,1441249195926708256),(1904,123155504037921),(1905,104580717184511244448808986),(1906,5756041752418271895585),(1907,3874275662226906251298),(1913,1053963273782313099),(1916,990912328303599755),(1919,132506655146198),(1921,9298244509318174752950),(1923,102264782405687),(1924,1053965465220816927),(1925,1008926173902356513),(1927,1053965468711075873),(1928,4169450608246953304078),(1929,981871590655082529),(1930,1053928081825472543),(1931,1080987066341130273),(1932,72846451538343741617324062),(1933,1008906382692761633),(1935,47455983799181518172184717),(1936,132506990543017),(1938,68916925971635947659427976),(1946,9335151500559974670368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68e04b809910c9 0x37478d85571521 0x95c44b812510ca 0x3e40e68149004e) (w 0x6bc03f8a3e824b 0x1bc02f805b026e 0x9c092800b012e 0x3e412b81cd0292)) (q (w 0x225c6fe8f1a804f 0x9c07881a304ae 0x3c42013c25701f2 0x226c44e86050806) (w 0x1fe15589ff0c8e 0x178446a86d51135 0x10e4253847f113a 0x65c27680e91192))) (q (q (w 0x31a42e68319111e 0x2eac76c889100fe 0x3b340d7836d0a42 0x315408e80f10dfe) (w 0x225c78d81a3012e 0x95c09f88a1039a 0x20401e8037007e 0x9c05680b3016a)) (q (w 0x1fe12b88971bfa 0x2b644b8dfd04ad 0x72a059c0771521 0x73478d8c550286) (w 0x1fc013803704ae 0x7cc6884027815a 0x1aba013c0270fd6 0x225c48c407f8e26)))) (q (q (q (w 0x1faa07cc257015b 0x9c40580f903da 0x3e40f8889281f3 0x2f92013c0271016) (w 0x2245b8889911aa 0x227401988f90e9e 0x13bc4a6846b086a 0x2b43f584e514aa)) (q (w 0x22440fc8e4708a2 0x2b6029889703ca 0x29e05680a71091 0x383a056c5271289) (w 0x8bc6008a6d0546 0x8bc70740f98c46 0x335a092cbf90546 0x26ba09bc94508a2))) (q (q (w 0xfcc09fc2c10112 0x23b424289790fea 0x26dc34f8547026e 0x8bc2908543024a) (w 0x11d45f141258c46 0x4dc66e8124826f 0x188c11789b70bb6 0x2bc2092c54f0a86)) (q (w 0x188c11781251492 0x50e1948654824b 0x1914092868717d1 0x188c09286a90546) (w 0x30c01f84c4824b 0xb4c04b8071017a 0x7ac45440718c46 0x110c0a64197905a))))) (q (q (q (q (w 0x209c41b882f1076 0x2d5a0a6ce9b03d6 0x236441a88ed0d6e 0x19342908033029a) (w 0x1f743e583271802 0x347a0d1c7df0e9a 0xbac5be8edb146e 0x1b4c0cb81a30b32)) (q (w 0xd9409286230d5e 0x68e1c2838b15de 0x73471489c31875 0x68e11781a30367) (w 0x271c0a689390065 0x1e435483270a42 0xe540cb828d055e 0x1d345bb81cd00e2))) (q (q (w 0x3bc6968b4b0fbe 0x68c1178cdd05a6 0x4da038c623024a 0x2d0c2d340798bb6) (w 0x4de311822f00f2 0x4dc7708e270b4d 0x8bc0d9822f00e2 0xe2c3118e5280e3)) (q (w 0x68e1138d90829b 0x1f7413f875d073d 0x15745dc8ba70066 0x29b40a685a70a42) (w 0x494311822f064e 0x387a038c38b00e2 0x1b2c3e187991322 0x53619d833d0df2)))) (q (q (q (w 0x1a2c31788ab10ce 0x1f7450487cb051e 0x5341948b4e8367 0x1a9433686550426) (w 0x1a2c31781b3070a 0x28243e58623051e 0x1c444d241b38fba 0x2bd409f87fa84af)) (q (w 0x1a9433f862307e6 0x6cc2c68b79070a 0x4942cc82570c46 0x6ce2768032827f) (w 0x206c46f884713a6 0xe143548521067e 0x95c09f88af1216 0x16640928623064e))) (q (q (w 0x99e1b58b7c827f 0x532146cebf1076 0x9b446d8a2319aa 0x28b41a681590422) (w 0xa3c345862f06d6 0x1abc36982eb0b32 0xa343ee8a090f96 0xaa60928071027e)) (q (w 0x1aa155c58d1079 0x188c352866d04ae 0x288c155814c80d7 0x209c41b806b053e) (w 0x1f2c504828d0552 0x166409f82eb0fba 0x1c4147868b0c5e 0x11c4608406b824a)))))) (q (q (q (q (q (w 0x2bbc2c98de30d52 0x8bc0d185d115e2 0x1ac09280710c46 0x320c536406b864e) (w 0x8bc6008a490c46 0x1ddc2c1406b80d6 0x4960cf8c0080e3 0x3b243db80fd0205)) (q (w 0xe2401f8581180e 0x2e944238f08827f 0x122417d86668347 0x185434d81a308fe) (w 0x153c45a8521027e 0x23ac5a189390f6e 0x4fe2ae88d112c6 0x31e1698075018d))) (q (q (w 0x31c00782d50bbd 0x2d0c4bc803f027e 0x7344b188eb11a2 0x199a007cb770ab6) (w 0x58c33e88a905f2 0x1d843b688810376 0x27dc16a8d9b11f2 0x2e242758acb0f6e)) (q (w 0x25e401f80c703c2 0x258c46888b5077e 0x156c0078521039a 0x3e5bb855d0a9e) (w 0x234401f80c7078d 0x156c4bc855d077e 0x3c0e68b7712c6 0xe5c013400f91d6)))) (q (q (q (w 0x4fe1fc80be818f 0x31a0d1c12b192d 0x23440ddc02f067e 0x78c41c422f8ab2) (w 0x29545a542579032 0x8bc5a5855504ae 0x13dc0e98ab2845f 0x8bc27b8045045e)) (q (w 0xa3611d833084af 0xaa647681eb1075 0x2b42155c5ab1549 0x26fc1b88b9101be) (w 0x127c5268a5c855f 0xdc41268a6a859b 0x2fa126c897055e 0x136c0128a430416))) (q (q (w 0x6fc0e080fd0102 0x6244948849004e 0x10ec27680b70eee 0x6342b289650866) (w 0x9c166814b02fe 0x15ec44b82af093e 0x6720c6c8c30a42 0x2dc2a587830e8a)) (q (w 0x21242728893031a 0xabc24f80270312 0xb340a58521112e 0x102c5dc4189849a) (w 0x225c26d83d70b2e 0x6365d18189093e 0x9c09789231091 0x14640a5818d01fa))))) (q (q (q (q (w 0x215c3eb418d893e 0xf742dc864309ca 0x13044a683bf17da 0x38c26d866707d6) (w 0x63443280dd1376 0x225c5d1851900c6 0x9fa031c189093e 0x35244498521004e)) (q (w 0x2da031c89700c6 0x9c4a340dd8eee 0x2e24566418988ba 0x25ac5c9418d8c2a) (w 0x6765248c4318e2 0x164c44e868b1e05 0x9c2288946837f 0x38e2126c0531126))) (q (q (w 0x2a2c1608b490686 0x9c4468863112a 0x2792166c3550e56 0x3324203847f16ca) (w 0x115c44e82cd1132 0x1a43d7889108ba 0x251c13f8521049a 0x1d740298893004e)) (q (w 0x202c5dc80330fba 0x1dc2126c897174e 0x226466487d90906 0x164c77f888d112a) (w 0x117422b889d183a 0x14c4498069032a 0x2ee40198ba70846 0x9fc12688a1112e)))) (q (q (q (w 0x14c4498027128e 0x2282126c7dd0eba 0x9fc2908c49037e 0x1ad444e894708a2) (w 0x9340298893004e 0x97418a837c859b 0x1e3c5618b290536 0x27e43c1873308ba)) (q (w 0x346212ecb0d0efa 0x194c2c58aa1059a 0x22543b884b50962 0x1a420d8195111a) (w 0x9fc45084ff049a 0x282401380531126 0x9c4a384570fba 0x2f9214dc0531126))) (q (q (w 0x117c04485851382 0x339c44e42cd804e 0x25dc2c2846908a2 0xd941638b490e62) (w 0x2f5451586a918d2 0xb342ae80270c36 0xb540b942cd9142 0x1884354838918d2)) (q (w 0x9c22e889d0b4e 0x1a42ae80531126 0x224416687eb049a 0x93445080690536) (w 0x9c4a380531126 0x224a0b9c0531126 0x34620c4c0530312 0x9342c58b6d037e))))))) (q (q (q (q (q (q (w 0x14c44987af1122 0x62444e802702e6 0x6fc34688988537 0x1f7450487cb1136) (w 0x1e5c14d865f1462 0x115c1d887551bb2 0x22544a387af0312 0x224c013827f0a62)) (q (w 0x93420d817300a6 0x185c21f41bf911a 0x1fac03b81bf0816 0x11440c4889d08be) (w 0x9fc4a388910a42 0x224c03480270f5e 0x14e0b9824d00a6 0xc12034c1670d41))) (q (q (w 0x9c66f41678632 0x62650487dc82e7 0x19620dfc3691c95 0x261c70d424d9a0a) (w 0x22cc41f889d1042 0x205419f88928537 0xbe656a8ce8859b 0xdc60c1818710d1)) (q (w 0x2df45f786910ed5 0x28f21bec2eb0912 0x181434143859ac2 0xec614a827c873f) (w 0x1dfa1e1c54513bd 0x25fa1eec5270c0a 0x3b5443a43eb93e6 0x110e3b388f887e7)))) (q (q (q (w 0x2d22234c2011211 0x1db4287446b9476 0x1f741758d2e88e3 0x4439e88690b1a) (w 0xe543328ca708eb 0x354a241c21d10ca 0x27cc5dc448593e6 0x12c64f9870c895f)) (q (w 0x25321dfc9f3077d 0x27cc4cc44b993e6 0x131e4f98938898b 0x26da289c9f31491) (w 0x27cc528454793e6 0x155e4f98a9c8aa3 0x29522adc9f3152d 0x27cc006458193e6))) (q (q (w 0x264f98008801b 0x302a2efc9f315cd 0x27cc597464593e6 0x19f64f98c1c8c9b) (w 0x23ca346c9f31735 0x27cc482469193e6 0x1a7e4f98baa8d37 0x30ea356c9f31871)) (q (w 0x27cc5d346b793e6 0x1b564f98c708d7f 0x32ba371c9f31315 0x27cc5f946ff93e6) (w 0x1c464f987e28e1b 0x27ea39dc9f31929 0x27cc239473d93e6 0x1cfe4f98b7488e7))))) (q (q (q (q (w 0x34323a2c9f31829 0x27cc566475593e6 0x1dc64f98ad08ecf 0x391a3bec9f31629) (w 0x27cc6fe479793e6 0x1f0e4f98d8a8f33 0x11b23ebc9f312e9 0x27cc606446d93e6)) (q (w 0x1f8e4f98da88fb3 0x25e229fc9f30a7d 0x27cc38c481993e6 0x209e4f98f248e33) (w 0x8222c3c9f30b0d 0x27cc278420993e6 0x20be4f9888e89e3 0x35c2153c9f3054d))) (q (q (w 0x27cc05d483793e6 0x4ce4f981328177 0x29d241cc9f31a79 0x27cc628486b93e6) (w 0x223e4f98bd09103 0x310a44bc9f31a95 0x27cc48c48ad93e6 0x230e4f98bde916b)) (q (w 0x358a46ac9f31805 0x27cc5ca48e593e6 0x23ce4f98de291d7 0x294a482c9f31c2d) (w 0x27cc2a9490993e6 0x1f64f9807c8aa7 0xe8248cc9f31c51 0x27cc66143a193e6)))) (q (q (q (w 0x9a64f982689273 0x3ba392c9f30e49 0x27cc37940ef93e6 0x18364f9860c8de7) (w 0x7924a6c9f31d95 0x27cc05941e593e6 0xabe4f982ae8167 0x6324b2c9f31a91)) (q (w 0x27cc0ce418d93e6 0x25b621983bc833b 0xc5a4bac54b11a9 0x10c41c28467096a) (w 0x110408c84d0862f 0x115c53e850d1a36 0x23e43b687610afa 0x1136407844c8863))) (q (q (w 0xd62407cc871691 0x228c1d683a904ee 0x231c1ca884c92f3 0xe9c47c89790e9e) (w 0x5e40d8497f8752 0xeb451349878d3e 0x372c463498b8756 0x374a4c8c3a9074e)) (q (w 0x25fc45f8595064e 0x266430b88ea9333 0x262a4bfc97f117e 0x25fe4bf898b8312) (w 0x21344bf83951145 0x1e443ef497f9322 0xe9c1d685b71333 0x25fe4bf88bd047a)))))) (q (q (q (q (q (w 0xeb61d683a7143d 0xe544d2c9911099 0x26b61498c529357 0x1fbc45d81ff1d81) (w 0x353c3f741ff88a2 0x112404488bb08a2 0x1d34426844f1242 0xe9c0f487df1322)) (q (w 0x2240ff47ef8752 0x248422488c5109a 0x1d3c65a88c7089e 0x22f41d687930f22) (w 0xe9c3f782af0b2a 0x25fc46083270752 0x262c4d58979117e 0x13320ffc9ab1146))) (q (q (w 0xeac1d387dd0eba 0x2afa0ffc1ff1172 0xe5c44643a78936 0x2ec425741ff83fe) (w 0xeae0f483a98cea 0x14620ffc1ff1349 0x10441d6c40b0aae 0x155e27487d90d3e)) (q (w 0x16543c9c6870a21 0x17fc47547ef9106 0x1a1c332484d8b2a 0x220c24385950666) (w 0x186c47543338fde 0x223626a8d388fdf 0x1fbe3f786bb10ad 0x198c272868714cd)))) (q (q (q (w 0x22361998595111a 0x228e2ca8ae50766 0x165445183b915c9 0x22364c9888c9147) (w 0x12ec1c9800b050d 0x21e412f831d175e 0xfb41e889e10eaa 0xccc2ca83b31706)) (q (w 0x228c15085f30fde 0xa864468993109a 0x70218eca65194d 0x191a199c08d02c2) (w 0x180c02c43d19032 0x8415182d887db 0x17ce20583be8043 0x1bfa3aac4951925))) (q (q (w 0x12541df47ef8942 0x146c637818e909b 0x223624287e4831f 0x2362451c8d10332) (w 0x22e613f88a9155a 0x2ff239bc737099d 0x25c434948bb92de 0x2aa2349c5270f82)) (q (w 0x1f0614c82c9058a 0x75c47a84851001 0x22f64308e8d03b6 0x220c24382490f25) (w 0x2852243c59507ae 0x14a613f89470a52 0x323c9c9571781 0x362ca8ac5158e))))) (q (q (q (q (w 0x3465384d514f1 0x121c0058283050a 0x362ca88eb0bfe 0xbec1258227176d) (w 0x2e3465885dd1812 0x3410c84a3179e 0x165447585ff090e 0xcb444a8be0801b)) (q (w 0x15e404a82bd041e 0x7fc3ef899d0d5e 0x24c04786bc85f7 0x7dc618488383fe) (w 0x227c1a186ca917f 0xe4c44e489f83fe 0x23163be891a9183 0x180c34e8a5b154d))) (q (q (w 0x255e59d8b328d3b 0x83c10a8d8110ed 0x33943c287fc92df 0xccc700852292e3) (w 0x251c13f86d108ae 0x230a4bcc1ff11f2 0x7fc57e48c392ae 0x25fe1fb8b5a92af)) (q (w 0x1a624c5cdcb08c5 0x2fac6f881c10dd2 0x183a374c91b10ba 0x1ba40cd8c5f0852) (w 0x26e43728df110fe 0x20fc48d82590dd6 0x704494872b125a 0x24b4374829910ba)))) (q (q (q (w 0x21740e089290e56 0x246c29780950337 0x238c41f885d0bc6 0x1b441598dd68853) (w 0x217447c813b15fe 0x2fac410883f1166 0x60c0c5814b0567 0x39ec6eb418b82f2)) (q (w 0x1b44172829104b2 0x248c55d8aff0276 0x217447f887f11f2 0x2fac410883f1166) (w 0xe843fe413b83fe 0x73c0ea81d111e2 0x2aea0e7c83f10ba 0x1bfa0e8c9230656))) (q (q (w 0x96460941d58c76 0x1b9639986d31692 0x76c374c54511e1 0x1ba20edc85d039e) (w 0x248c1aa8ce501ba 0x48442e881f03b6 0x14843b880fd0256 0x486252818b0a32)) (q (w 0x234c0c583b5121d 0x293435f41218242 0x484252818b03b7 0x62c526858111e2) (w 0x358434b4121894a 0x29342c0490f8cda 0x3a7a496c4a50316 0x293449688f10d7e)))))))) (q (q (q (q (q (q (q (w 0x48609084a50316 0x21740e785451709 0x199c1b6890e925b 0x22cc48d84a505fe) (w 0x150c13f88f08ccf 0x62c28c85210cce 0x24b2333c4a50242 0x14640908667072e)) (q (w 0x207a090c4a50316 0x2934333c33f0d7e 0x12940908393113a 0x11144a341218316) (w 0x424222c76f0a3a 0x23c40f088d3103e 0x2ea42a6882e894b 0x2a3c41f8ed10402))) (q (q (w 0x197c3578989163a 0xb7c0c5885d1846 0x1c0058c9901b2 0xe5c17a88b301ce) (w 0x8043cf883e905f 0x73c3cf490f839a 0x52401f8987107e 0x326406c82df121e)) (q (w 0x1e7e42e80070016 0x73c48d894d0291 0x45c6a1879f039a 0x326406c818b10ba) (w 0x1cea3cfc0070016 0x1e7c0fd8149007e 0x2c64c80d90316 0x20fa39dc0e7000e)))) (q (q (q (w 0x21740fa8a3b13e2 0x2dbc50c81cd059e 0x1cac368873b0ffa 0xc14114835511f2) (w 0x364417889d02ce 0x22cc003800b1932 0x1bfa182c8d30242 0x39c003800b1932)) (q (w 0xf0c47840e78316 0xf0e42e81cf03c2 0x308c39dc1170edd 0x78442e479f90ba) (w 0x4ee672813a905f 0x244c03fc07f12bd 0x24b6672819a921f 0xe4c44e83c30f3d))) (q (q (w 0x6c24a6c8d3072a 0x7340e7882f0dd2 0x253406d879f072a 0xe541c9889d11a6) (w 0x3f42bc46e98316 0x1ba425086ff0786 0x1ba60c5839510ba 0x2302417c18b0dfd)) (q (w 0x3f441788d3022e 0x20be1ca885d0af2 0xf0e41783950785 0x1e7e0e7879f1181) (w 0xb3a417c8d3070e 0xe420e7c89d039e 0xf411382291d92 0x1abc58e80e1105e))))) (q (q (q (q (w 0x1ba4611848f103e 0xf0c25088d310ba 0x73a070c8f90da2 0x234c374839306fe) (w 0x23e436883c30942 0x1e7a0e7cc2310ba 0x3840e78e850706 0xf0c25088d30dd2)) (q (w 0x7642bc40e1872a 0xc140e7c81f0212 0x217407080e711a6 0xc162c6891281cf) (w 0x73e42e81cf11a5 0x151458e80b3035d 0x4ec35780f10406 0x62c06481cf1846))) (q (q (w 0x2ce42e812101c2 0x11120e7c4a510b9 0x45c05988f103c2 0xefa1bfc85d11a6) (w 0x1a7c28c8533093a 0x2c7401f8ec88723 0xf0e08f885d1846 0x308c58e807712b1)) (q (w 0x3a424e83c3077e 0x47c357813b01e2 0x2cc0e7837f113a 0x484070818b0192) (w 0x752059c0e710ba 0x2cc250818b0016 0x13a434f851883ab 0x217440f8bdd107e)))) (q (q (q (w 0xdfe44e88f90da2 0xdfc61a80f10275 0x22cc0c580c903aa 0x1284073812101c2) (w 0x20428040b38166 0x39e0ff81cd0396 0xac436381190661 0x319c1cd834d04ea)) (q (w 0x1abc0e580811cb6 0x1f74366865f1312 0x251a09dc1ff0676 0x7ec0fe88f11362) (w 0x75647f887f0276 0x39c0ea84ed11a5 0x23fc43f80c905d6 0x48407088b30d5e))) (q (q (w 0x8ac0c580b3023a 0xe5c05940e18166 0xa6a059c0e10fa6 0x20fc47880e182b2) (w 0x4861a281f503fa 0x3861a280e1107d 0x3a40b38dc10d7d 0x38427984a701e2)) (q (w 0xd1409084f911e2 0x238c4698489023a 0xe5445940e18166 0x7ac05b40e181c2) (w 0x26a090c83f12a6 0x62e005800707d6 0x72c0c5875b1235 0x20fc09088f103fa)))))) (q (q (q (q (q (w 0x22cc08e80b311c6 0x1e6404d4121872a 0xc720c5c00b000e 0x101c48641d58b2a) (w 0xf042c58ca68457 0x244c6be8b1318ea 0x1d3c514822b03aa 0x62c47888f90fbe)) (q (w 0x4840fa81cb0102 0x2cc4718007072a 0x38607088d3023a 0x382090c6b11225) (w 0xe5441040e19856 0x7340fd81f508d6 0x22cc195813a8317 0xd54395818b072a))) (q (q (w 0x47447f887f0192 0x386070889d11a6 0x51a09dc529107d 0x131c153827f0a42) (w 0xb04059813b01e2 0x396c27388f101ce 0x22cc040809b0d5e 0x1cac0c583950396)) (q (w 0x324005800706aa 0x227408e88ff10fe 0x26e1cb81ff01c2 0x2dbc47c874f0899) (w 0x1624273845111a6 0x246c47883eb03fa 0x148429789530a5a 0x238c47f887f0192)))) (q (q (q (w 0x26c0b7883f0166 0x162c336866881c3 0x246c55c83730d2e 0x904722413b87d6) (w 0x116c4368d1b0df6 0x4ec3fe8b6f1ba2 0x244c4ab8cab121a 0x143462d840507fe)) (q (w 0x1f443a7876d0f22 0xd5447c87df0902 0x139c4698d0114fa 0x238c47f887f0192) (w 0x22cc07280e30296 0x20fc05980070302 0xe5c44e809b02de 0x23c2072c1ff01c2))) (q (q (w 0x5bc07080e514f6 0xd0444f409b8136 0x26c0ab881e81c3 0x39624288d28137) (w 0x1dba09dc4e711a5 0x217408b80871bbe 0xcfc40f813b0ffa 0xcfc40f87990136)) (q (w 0x234c0848aac8277 0x21c4e64147890a 0xe4c45981470ffa 0x21740ec80b311c6) (w 0x207c09d889d0136 0x1e6427b8040810f 0xbfc00381490672 0x2274043811f01e2))))) (q (q (q (q (w 0xdb446240418276 0x22cc378814106ca 0x73404d885d0166 0xe4c02082050ffa) (w 0x104101881f0e46 0x1af470a80348083 0x2fdc36286d904ea 0xc541a186ef06d2)) (q (w 0x32451d85730282 0x22cc47188ff10fe 0x2cc04d885d0de2 0xe4c0ff87fd103e) (w 0x1d7c0848dfa806b 0x207c42e88e30912 0x234c2428034810f 0x10404d80b3010e))) (q (q (w 0x377a01ac4f90726 0xd40ec881f0f32 0x2bca01ac09b10ba 0x75c01a889d0e16) (w 0x217427c881f0ffa 0x1c2c08140878136 0xd444e809b10ba 0x2cc471804109f2)) (q (w 0x248a01ac08701ca 0x26c42e80351bee 0x26c01a8beb0166 0x234c273870a8083) (w 0x26c42e8041022e 0x37dc21488ce8083 0x26c5f580b310ba 0x20840a04087806a)))) (q (q (q (w 0x2cc01a8df717d6 0x42440f83eb0ffa 0xe4c043809b10ba 0x37dc4918041113a) (w 0xd45f580b310ba 0x139446940358136 0x45c4914035806a 0x100c59f8c748083)) (q (w 0x23c40f081de810f 0xd604d885d006a 0x3964de85bb14ed 0x207a020c04111a5) (w 0x51e19f813b89da 0x1b0a0a4c1ff1425 0x7fc001415783fe 0x6060ff86c68007))) (q (q (w 0x2be20c5c1ff0d91 0x7fc43641d583fe 0x7ee0ff86bc83af 0x1f12101c1ff0d81) (w 0x7fc29d422b83fe 0xa6e0ff8b2a8483 0x317217fc1ff18c5 0x7fc659431d83fe)) (q (w 0xdce0ff8db28657 0x24fa1bfc1ff1bc1 0x7fc70043c383fe 0x10a60ff894087ff) (w 0x5b2226c1ff1bd1 0x7fc748416d83fe 0x5a60ff816888b7 0x2f82041c1ff0105))))))) (q (q (q (q (q (q (w 0x7fc359446b83fe 0x12760ff8e5a8903 0x302252c1ff1cc5 0x7fc3a040c183fe) (w 0x13de0ff8c80894f 0x328a280c1ff1941 0x7fc042452983fe 0x14b60ff8628810b)) (q (w 0x132178c1ff05e1 0x7fc71c404d83fe 0x14ee0ff86308a5f 0x4d2291c1ff0a45) (w 0x51c44e413583fe 0x6e444241ff8726 0x15ce2bd8a408a8b 0xa922b8c1b90ae1))) (q (q (w 0x1bcc48c42a5845a 0x18c60dc8bf68c53 0x212c43082c71615 0xd2415d46698fd2) (w 0x1c4c0e083499692 0x23e435786d10e66 0x258c3fb85608d2f 0x1fd40a088528d67)) (q (w 0x218435c88248283 0x1c649480708d73 0x23d235ec2ed0661 0x1b0e43086c183c2) (w 0x1b0445e84e71045 0x1e0c49e46c190c2 0x20046ac80850d8f 0x1892042c887120e)))) (q (q (q (w 0x2a62312c47f093e 0x3092364c7c91d5a 0x24444e486d987ae 0x2fb45f885148dd3) (w 0x1b0404a86250d92 0xe4c4b6839710c2 0x198a379c3c1095e 0x1b0404a86250d0e)) (q (w 0xe4c379839710c2 0x18bc37485ad0b2e 0x239c4148ec68c4b 0x23e423f849f0eda) (w 0x4c448b862509b6 0x3ab2312c393116e 0xe4c26d81df093e 0x4c41cb86c110c2))) (q (q (w 0x2bd467388888cc7 0x217c47a808508de 0x1b0433184d509ca 0x137c257839710c2) (w 0xb1c45240858c4a 0x198e4cc8d548c4b 0x77a374c17d0fb1 0x123c40646f38296)) (q (w 0x3394159448f9096 0xd34027834e8567 0x23c43cc881e8e47 0x2fac6ef81e103b2) (w 0x13b411c474190ba 0x1b122cdc8fd0b36 0x165453c475f83f6 0x1f1608e88be8f3f))))) (q (q (q (q (w 0x21823e4c1e11095 0x35bc64547d383c2 0x1b4c1ce834c8fef 0x1b2410c2eb0d5e) (w 0x134341482988ba 0x149c038895a809b 0xf246e388f880e3 0x21b6675889c905f)) (q (w 0x2c32442c4ed1009 0x1dec2b7489f8eee 0x107c4a2477b8ba2 0x23e43a784530896) (w 0x15b616a856c883f 0x46a291c1fb0a45 0x41c2bc411b8406 0x22f62728814914b))) (q (q (w 0x19540fd85a30d89 0x844175826f04ea 0x9bc13a84289183 0x1abc369834f15fe) (w 0x23162ca8bae8853 0x22a2467c40d0fb1 0x23d203fc8ef00fe 0x136a469c80103e6)) (q (w 0x398418144ad895a 0x1fe40f988ec91fb 0x31421b80bc927f 0x5d42728b4a817b) (w 0x3b824a0c1cd0396 0x255e04c894d89ca 0xf5c25684ed1282 0x143a4a0c007025e)))) (q (q (q (w 0x7c446c8d9506ea 0x13941bac02f1286 0x3423f84ed0296 0x4bc1eb84db093e) (w 0x255c0e549419282 0x13b409781cd1282 0x15442a08b369283 0x9b46a085888a83)) (q (w 0x15043468a3b0576 0x2040e686af0e26 0x19022a0cee10aa2 0x28ec1ca8081072e) (w 0x1c4c271853f0d1a 0x3b840e685410d5e 0x2cdc4a084ed0132 0x2b54679894289c7))) (q (q (w 0x6444b285888a83 0x1c002848508da 0x13b427285408323 0x52c1ca8397004e) (w 0x73409784e30396 0x356c1e9890888db 0x1c0028175095a 0x13b47708cdb025e)) (q (w 0x142368c050396 0x138c1ca89410b32 0x1052242c1cd025e 0x5d42568d5b01aa) (w 0x301424281911696 0x138c0e5839508da 0x1c00281cd0b32 0x3564a084ed025e)))))) (q (q (q (q (q (w 0x136c23f850f0c6d 0x356c20a807707de 0x1db40a5800507fa 0x13b45a5817511f2) (w 0x2641ca81cb0322 0x1a221f7c1cd025e 0x2416c86790c7a 0x30c21f8039054a)) (q (w 0x1c39f8077017e 0x6445a5817503d2 0x7340e584ed072a 0x136c25b83ef0132) (w 0x2cd201cc12f01aa 0x17f4143829f045a 0x11e403b843506ea 0x12dc01c881907e2))) (q (q (w 0x52c00284db08fe 0x6445a5817503d2 0x7340e584ed072a 0xfbc06a812f0132) (w 0xd9458889428073 0x6a41438b350bfa 0x1dc21a80bd054a 0x2d2c0e684790772)) (q (w 0x1dc05f881915aa 0x941e984df077e 0x5d40f483ef0072 0x72c0c8814b1696) (w 0x140e68099072a 0xe606a84ed025e 0x253205ec33f004d 0x234201cc03909da)))) (q (q (q (w 0x1a7a06ac69f09d6 0x3b4c4764191876e 0xa963e488a88353 0xe41bac4ed1145) (w 0x12840bc85168073 0xedc69283f2876f 0x2ddc06a8b770072 0x5e415586c081ab)) (q (w 0x131a155cb770942 0xaac1f983b7881a 0xaae06a88d10072 0x2ea21dbc3b711a1) (w 0x30d40c881b10632 0xedc1f980f10942 0x2ddc4688039039a 0x5e41f941918d16))) (q (q (w 0x354155819102fa 0x139c06ac03916ee 0x15820bcc0d5111a 0x5e40c8c1990742) (w 0x60c3f740d581aa 0x82466d41798256 0x29bc26e818392ca 0xaba155c6ff024e)) (q (w 0x8743ba802704ce 0x61c0ba839706e2 0x5e401c82ab0296 0x1dd413380268557) (w 0x61c0ba839706e2 0x127c0bc80390296 0x139c0c142678556 0xaac24a82671072))))) (q (q (q (q (w 0x2db42414183839a 0x30cc1e08757098e 0x99e1cb821d089e 0x1f646028b8308e9) (w 0x1d3c336826707fa 0x11fc10b88f90ed6 0xbac0e586ff0102 0x9c185802f1b0a)) (q (w 0x21a41cb81f1055e 0x5e401c8875043a 0x85e06a8183039a 0x72c02f84eb0fb1) (w 0xba02fc1cd024e 0x17c0dd4267867e 0x17e06a8183042e 0x72c04b8ee510e9))) (q (q (w 0x17c5a58cdd024e 0x60c0e681790072 0x3b943d9405f81aa 0x60c02f818702ea) (w 0x17e01c80d502f2 0x2df206ac4ed1695 0x22fc43a4183873a 0xcfc01641bb8346)) (q (w 0xe5c0138de7024e 0x59c006402d91b2 0x12fc52581b101d2 0x6ec0b7849901ea) (w 0xe401681a310ea 0x35402f81cd072e 0xa2414e89ca805b 0x25c037812700ce)))) (q (q (q (w 0x28da0ddc1711bce 0x6c4074836505be 0x5bc24c80f5097e 0x104c0dd81a310ea) (w 0x734454802d11de 0xee406a805f0072 0x49c2b98ca4805b 0x6ee2b98ca88347)) (q (w 0xb6016805f09c2 0x2fc06182650085 0x85e0b885248087 0x157c5c984330085) (w 0x25c0378217045e 0xe40e681270346 0x85e02f81ba8347 0x2202132c16f12f9))) (q (q (w 0x52c1b2838f16fa 0x9c0e681af036e 0xaae01c8869072e 0x4421f827707d9) (w 0x86443485ff0832 0x7341328871043a 0x1dc6f3805f0072 0xdb451b80108617)) (q (w 0x21a44ca85fb05d6 0x1aba1b8c21d0432 0x21ec47d838f81ce 0x22c21dbc2eb146e) (w 0x2dec1db88a7108e 0xd940b38c3508fe 0x3240b780f11d9a 0x7a42ae843906e2))))))))) (q (q (q (q (q (q (q (q (w 0x85c18585211db2 0x379c1cb80270072 0x1dc02f802d0346 0x99456a421781aa) (w 0x1aa2185c1cd10d2 0x2044ca81cb034a 0x362416489eb1472 0x8843ab85fb0556)) (q (w 0x87410c82250446 0x17c01c81cd10e2 0x6966f38397004e 0xc2c0d282650375) (w 0x10cc2158819086a 0x73403b821708a2 0xb40d18de70072 0x34ba0d2c0d500be))) (q (q (w 0xedc60287dd0b16 0x36c17581b106ca 0xefc539847f0946 0x9c0e680c902de) (w 0x379c02f8415072e 0x85e53983be8377 0x6ec43884c70ae5 0x6ee6f3805f0072)) (q (w 0x68c0dd84c715a9 0x69406a805f005a 0x157c263822e8347 0xb402f81a50346) (w 0x3240b7838e805b 0x9c01c8de710ea 0x22a44748873072e 0x99a016c0d5005a)))) (q (q (q (w 0xe5c013802d024e 0xb42768ee0805b 0x7b43f6402d89ca 0x17e1648a388073) (w 0xdd206ac31116f9 0x2dfc05f402d805a 0xc1c1b141a3807a 0xb41ca8374834b)) (q (w 0xcfc2768808805b 0x2eca0ddc39710ca 0x17f42d984150b8e 0x3aa430a82870b16) (w 0x207a0f6c23d00d6 0xb42768c890d6a 0xf0425683aa843b 0x1f743e5823d0b6a))) (q (q (w 0x36ec276881c8447 0x88c2cf84290736 0x52c009821d03da 0x1abc389833d067e) (w 0xe541cb87dd0f96 0x7dc09781cb02ea 0x208a0f6c1bb0132 0x167c214836d09da)) (q (w 0xe6c6dd85908447 0x28cc21484ad0df6 0x16d4492859d0782 0x1f2c0f682230b66) (w 0xcf435787dd0e26 0x52c009823d067e 0x7dc09781cb02ea 0x19f20f6c1bb0132))))) (q (q (q (q (w 0x22746cc82c1139e 0x22846c78aff08ce 0x2c2111c02d0f5e 0x38440580370642) (w 0x1ebc450822306d2 0x22444498863112a 0xe541cb802d03da 0x4bc0e581750296)) (q (w 0x2c60dd809903ee 0x244c716856d0011 0x251c35a8c1708a2 0x143c20188ef0faa) (w 0x1db40a5802d0a16 0x72c0ba81e911f2 0x136c23f809903ee 0x239a0f6c12f07ae))) (q (q (w 0x28541b2836d0ba6 0x236447089471622 0x12b426d849703da 0x5d40a5802d07ae) (w 0x2640fb812f0396 0x24440f48a3483db 0x33cc13b80591622 0x23b446f890b0f5e)) (q (w 0x52c0ba802d03da 0x4bc04c81f70396 0x10a41b28ada80b3 0x305c5ea800904a2) (w 0x3012004c01303d2 0x1a842cc826d18ee 0x237c3d789110012 0x2601688ed11ee)))) (q (q (q (w 0x241eb84ad0019 0x52c0ba80b100b2 0x4bc04c81f70396 0x32004c3950376) (w 0x2444c81ed00a6 0x260dd80b1072e 0x11c2009c61b10ad 0x11fc45888f90806)) (q (w 0xf5c25684db090e 0x22ca02cc8a7025e 0x1ebc45b825d0752 0x22ac4338195005a) (w 0x72c0ba88a703d2 0x2c604c81f7025e 0x30fc60287ab0829 0x12b42cc83c1004a))) (q (q (w 0x164457823d0162 0x5d4004888b1152 0x26409781cb0296 0xe541cb81f70376) (w 0x105476c8e5e8013 0x1dc21c81ae804b 0xf4432483f7077e 0xb2404d40599032)) (q (w 0x301432082c100b2 0x36c3578713004a 0x170464e85990932 0x7dc0bc8007072e) (w 0x4ac45f808102de 0x370c4bf8ece804b 0xaf41b282350362 0x1abc38982c91b1e)))))) (q (q (q (q (q (w 0x7dc0bc802d0136 0x4ac45f808102de 0x6ba04cc0db0932 0x30a4057897f11ca) (w 0x126406d809900b2 0x22fc0b781f7072e 0xe5400480250256 0x2c618c81ac8133)) (q (w 0x85c02c80770fc6 0x2bd416a890480b3 0x3cc07a88191516 0x2bc656864881b7) (w 0x13040d881af02ce 0x3a41538059097e 0xe541cb81f701b6 0x166095816f117e))) (q (q (w 0x16404d86b51911 0xe5c01680250132 0x10a004c009072a 0x144c07d4025827e) (w 0x140fb802503ee 0x379c093806f012e 0x38c4f440098012 0x86c06c82f50e22)) (q (w 0x10e23586ae804b 0xb456540598592 0x15fc36b87d48133 0x226c47d887b0862) (w 0xe5c47c897711c2 0xb42bd8f0f0f6e 0x52c1cb839511fa 0x7346f681750132)))) (q (q (q (w 0x3ae401b81eb107a 0x15ec4a18f0f0246 0x226c6f6814b0306 0x3ae41ca88b1072e) (w 0x15ec78781cd1286 0x9bc194834c8133 0x127444186c51466 0xe8c19e833b073a)) (q (w 0x26240b280af8e26 0x2ba06cc6af0cbe 0x22c4357865f1312 0x3c3c1cb889b072a) (w 0x36e43d88fb0af6 0x36c6c6839d0a51 0x21ec357871d01b2 0x22c41cb889b11f6))) (q (q (w 0xb43db8f0f072a 0x146206cc8e10af6 0x5c46f380fd1996 0x4406c88f90ec2) (w 0x3ae40f5883d0132 0xb42bd8f0f0f6e 0xfc1f880be81b7 0x25c06c80db0d3e)) (q (w 0x20f404c801100de 0x7344a18eb903d6 0x24e2008c57b1e1e 0x3b340d8843b097e) (w 0x191a01fc16f01e2 0x994413862b016a 0xb24489803f1e3e 0x204357849d0582))))) (q (q (q (q (w 0x44064811d0f8a 0xe5c1ca889b1162 0x250c75c81eb107a 0x15ec47d887b1e1e) (w 0x1d0c2044011839a 0xf842c2403f82ae 0xf6204cc37f09a2 0xbf205acb230882)) (q (w 0xd6206cc0170032 0x318206dc04f00a2 0x162c57140e99106 0x3d620388de81e7) (w 0x2ae419882df0ca1 0xda437e40fb847a 0x4ae2a788348247 0x4be67c8eb30eb1))) (q (q (w 0x1cda09fc9991571 0xf8400c80490846 0x248c3b7827f0ec2 0x26a446c88f90a3a) (w 0x55e081886f11b6 0x236c46c818b0131 0x22e4756850310de 0x133c069804912ee)) (q (w 0x1d8426880191246 0x23b200cc76f11f2 0x23ca0b3c407088a 0x1f84428416f9712) (w 0x75a0b8c84f10b2 0x14c422b84930ea6 0x251c3ae874d1536 0x5e63ee87df04fe)))) (q (q (q (w 0x2bd457784bf1c55 0x14441741ad80ea 0x310459c808d0382 0x1d743a68a9b08ae) (w 0x9fc4a38115129e 0x101c35787dd0fbe 0x1224453408d8792 0x24d446c41af85d6)) (q (w 0x15e08b80568377 0x2320f6c0b30ead 0x25bc04641f791fe 0x1e5210bc7dd0f96) (w 0x24c445b421b83f6 0x1bb2111c8e71142 0x83c15f4225822e 0xdb418b425d8422))) (q (q (w 0xa9e1d983da84cf 0x13ec35f861b0ecd 0xc8644a81788557 0x1e221b8c2c30dc9) (w 0x35ba1bac5910316 0x22c21c7c5a71456 0x1c2a1d4c8a91546 0x139c11c43b787d6)) (q (w 0x13c440943d18e16 0x6e478981d907a7 0x35e14f80d687af 0xa7e0dc83d71e15) (w 0x2c2a1ecc5d516b1 0x77a1f6c6af06e2 0xffc36243ef82c6 0x15e40de805887ef))))))) (q (q (q (q (q (q (w 0x219c459840983be 0x24a453144139156 0x268a20ccac30e56 0xf42211c6af129e) (w 0x180c40843d1822e 0xd9c37e819304da 0x26743958ac306d2 0x16b4377892913f2)) (q (w 0x18d2215c2c9064e 0x2032218c59f0b42 0x11a221cc7ed0f32 0x10e4702446981ee) (w 0x160a21cc1d903ba 0x13da229c4530a6a 0x11c61a0846d8d96 0x1d471685491031))) (q (q (w 0x319c4cf40758402 0x1c0c1a183410486 0xdb408282030302 0x11e666c869688eb) (w 0xeb65b183ad0fb1 0x2582241c6b51165 0x343064485846a 0x126c655879e890f)) (q (w 0x2132249c5951082 0x125e0be8519119e 0x16224cc77708e1 0x1dc21f449b9b6a) (w 0x5441b581d0893b 0x254164846a8947 0x27450144ad8f06 0x6e441a81511b6a)))) (q (q (q (w 0x375c2908b02813b 0x1174059883f0c32 0x13060dc809500da 0x23a443981b90935) (w 0x133e3b882388937 0x1b9226ec58b0cc9 0x258443f44e184ee 0x1134630420f841e)) (q (w 0x11360e0834904ba 0x147c4358ae91d81 0xdb41b844e38a86 0x23fc48d8d7d1616) (w 0x148a273c6af1166 0x122404583e11dae 0x23e43b089cd177a 0x251c13f87dd1412))) (q (q (w 0x7e336801e87c3 0x52c0a8834b1069 0x110c0de882e8697 0x3b4428d847f07fa) (w 0x52c0a888350a9e 0xbbc19544eb8792 0x85e10b823885df 0x22dc285c7af114d)) (q (w 0x145e35a891a8a1f 0x147613986090bd5 0xd1c2f58e7306b1 0x1b2c3d687c71c3e) (w 0x1f74504836706d2 0x9cc14c85ea8a47 0x20ec278881a84e7 0x81610285528533))))) (q (q (q (q (w 0x2aec06682e50181 0x45c20340c19246 0x16ac76888348a4b 0x14c614c88ec8a53) (w 0x101a095c5430255 0x133a29ac82f037a 0x1ff2267c0fd022e 0xede44e88f1076e)) (q (w 0x5b4290837b0749 0x32c08a851b03f6 0x14d420383fd00a2 0xd543e8872b09fe) (w 0x14401f43a58296 0xfe6e8844f083a 0x10762d185a10d29 0x1a6229acb030381))) (q (q (w 0x22da286c50d196e 0x15063f6880d07d6 0x12ba2a4c8390321 0x154e57885518c2e) (w 0x23d44008ead0f09 0xd941f888f28abf 0x25ac68782c108ce 0x157c58588a88ac3)) (q (w 0xefc6db82c1128e 0x15ce22883f11a16 0x1afc56c83231b39 0xd944ea8deb033a) (w 0x2bc4160861708ce 0x15842b98e6f1516 0x20620cec5d10372 0x18544b586ad0cfe)))) (q (q (q (w 0x1afc585880c8af7 0x77c6a18ead0212 0x154c16086170472 0x17442bd8a8b15e2) (w 0x20622c2c8f90da2 0x251c4da458989be 0x162411c86bf0032 0x15ec2c2845108de)) (q (w 0xaf200cc5d1033a 0x83466c8b350f26 0x28ac41b8aef09da 0x10cc21b82c104be) (w 0xee46db8e950c42 0x333c11a81b9095e 0x2a2c4f682d6833b 0x3bfc0ce85731cde))) (q (q (w 0x67600c8593199e 0x39bc2b68bc91209 0x137c1f444338ba2 0x10ce2e884331032) (w 0x27f44ea898513b5 0x15ce04a86c8886f 0x229c470836d1d89 0x36d41b6899e8b0b)) (q (w 0x15cc2c286931152 0xc8c21b81b50296 0x180c2e68deb0cda 0x35ac2b689050582) (w 0x6e47378a8b15e2 0x16f41e08ccf046a 0x3bfc5a688e50ba2 0x642c9819d0866)))))) (q (q (q (q (q (w 0x164c0ce8eff0b12 0x12c447540198032 0x6d600d8595033b 0x1a222b9c5d114ed) (w 0x2cd421b45858cf2 0x2b841068585055a 0xee454582c11ad6 0x17442b981b51582)) (q (w 0x197419c8398841b 0x37ac26c8567055b 0x1614482815304be 0x2e74545820d09da) (w 0x6d42e881b91cde 0x5dc458420d8ae6 0xb045e387ed114e 0xefc3c18db70e66))) (q (q (w 0x5545f3855f127a 0x15cc10684511a16 0x55600c81b50372 0x39bc2b68a471209) (w 0x1a22106c1550032 0x55410688190cee 0xefa00cc5d10032 0x97423541558cfe)) (q (w 0x1bc40ef420d8e26 0x1ea45a3425f88ba 0xd0c1a081930dee 0x259c4fc872b04de) (w 0x115416486ef1252 0x6ec47888bd12b6 0x22a443988e911b2 0x16b40dc825f1b6a)))) (q (q (q (w 0x285212fc4ed0032 0x126c47843e187c2 0x232c20983e1086f 0x55c5048115021e) (w 0x6412f82390fba 0x97e5b5834e82af 0x640ab8947086d 0x23c41b6841882af)) (q (w 0xf8645488d911ea 0x22cc29384ad0b05 0x22ac43388a7116e 0x246c04a80708833) (w 0x24a444f407191c6 0xf8c1bf443794c6 0xb24252846315be 0x1cc43a389770b06))) (q (q (w 0x239c1b68ac30e56 0x1c421b886f11b6 0x2b445b40718832 0x4c489437f914e) (w 0x16b40f484af04a6 0x2a1c2834419864e 0x300460b8acb1102 0x106413f852112a6)) (q (w 0xd60b18675006a 0x106650a8ce108ba 0x298c129842b11dd 0x21cc47488d911e2) (w 0x94e19385ad1152 0x36fc2c1852115b5 0x1f6c106882d0f06 0x229c4598e130592))))) (q (q (q (q (w 0x238a215c1b91156 0xe244404035806a 0x10ac35a8034886f 0x19d461682530832) (w 0x11740a38040806b 0x34ec50a8ce102c6 0xcfc2cd88148083 0x251a0a3c1bb1126)) (q (w 0xd601a81470082 0x6e448d8c230f39 0x1c450a8ce108ba 0x640ab803507c2) (w 0x7ec1e688c68033 0x2f1419980870f4e 0x1ddc368874f1462 0x23e4201865f02ba))) (q (q (w 0x22bc5bc88b106aa 0x1a2c46183ef10ce 0x275a01ac5990c5e 0x22ea01ac03507de) (w 0x9fc2908a250b2e 0x1064eb86750756 0x217c17b84d70671 0x93c2578ce71112)) (q (w 0x11446ac8af5010a 0xfbc020407189be 0x2aa201ac019006a 0x399469982e5083e) (w 0x9cc35786d3012a 0x16346d7852308ce 0x18bc47388c311c2 0x166446d886f114e)))) (q (q (q (w 0x10646f87dd0f96 0x11c4042c4ed1025 0x236c43782c3010f 0x229c58582590eee) (w 0x237c46d821706aa 0x6432f8a310082 0x15745d84041806a 0x204c3688bc10d7e)) (q (w 0x3d408488f9012a 0x42633a83ab0472 0xcaa0a3c5510c8d 0x1fca0abc15f02b6) (w 0xb0416381471032 0x239c26f8b0b02bb 0xfa10bc8a70212 0x45447c81df0e9e))) (q (q (w 0x8e407a83c9021e 0x237c2f18095042e 0x4b42e0421790de 0x236c4378086825b) (w 0x93e18e84f6810f 0xb0c3728783010d 0x25413b8709058a 0x239c1b688db064e)) (q (w 0x85c47088a70212 0x21e01a80190082 0x21c11c83c902f1 0x236c020810911ce) (w 0x6600c803511be 0xd600c83ef0825 0x21bc46d840911c5 0x12ba00cc019006a)))))))) (q (q (q (q (q (q (w 0x6ec0ef40358026 0x185442b40198032 0x21e70c80f48083 0x6407ac1b90731) (w 0x4261d589d68033 0x8e41e4811709a1 0x222c47c87610212 0x221c4bc4109915e)) (q (w 0x2ab43d788a1120e 0x4242cb81e9183e 0x1b4445d82228213 0x42411c87af11f2) (w 0xcfc04241098b2e 0x2140438238810b 0x1fda042c1091122 0xf042908bc307b2))) (q (q (w 0x2c6c231858307fa 0x114423587510f06 0x25ac5e482c10fda 0x219c4558d0f0af6) (w 0x13a447240878ba2 0x6ee20584ae8213 0x1dea10bc1090a36 0x1abc10682238582)) (q (w 0x384c24380871156 0x13542c340878372 0x94e5a683c10a8e 0x1b428a84511835) (w 0x4242e884d504e7 0x17442c985bd04a6 0x164c7098eff05ef 0x2412199c0870372)))) (q (q (q (w 0x291c33a80f9185a 0x174428983bc81f3 0x22ac160804287b3 0x1e8467e404390ce) (w 0x3e41ec8b190086 0x174404383331c26 0x10e00c84130372 0x21e2c982530b79)) (q (w 0x253c36384510aa5 0x85c0a580950382 0x94c04a82f684a7 0x15842c98efe84a7) (w 0x88c34b42f78ba2 0x6412982f7012a 0x31ec16c42538086 0x1a1c30d8d2a8667))) (q (q (w 0x33c421f43e1895e 0x12bc2a3861b0816 0x2f2422889b109d2 0x29a4164818487df) (w 0x7040a5834909d2 0x12543998713129e 0x10c1f7806d0d8e 0x641f08019012a)) (q (w 0x1cc1058c78830b 0x2d441998757092e 0x26c422e80b30a8e 0x164c56284ed08a2) (w 0x6e42eb85470c9a 0x1541fa863080e7 0x146c672820b00b6 0x35f43ab840d092e))))) (q (q (q (q (w 0x2d441998b290372 0x12842a3864d158a 0x175c039806d0032 0x6404a84ed0b8e) (w 0x15612981850b26 0x153c039cce50a69 0x82199c1b90a42 0x189c354838b0416)) (q (w 0x1174742864d19e2 0x1b2010c4511362 0x13a42a380211592 0x164c56280551792) (w 0x6e42768095030a 0x24b2010c2530032 0x66a02ac5210d3e 0x97a0c2cce503de))) (q (q (w 0x52c0e086eb1312 0x61424b83ad0c76 0x175c2f181b900aa 0x2542d689c906da) (w 0x2c7c28d40558b76 0x1bd42088a210337 0x156059805516a2 0x18e4483820d0f75)) (q (w 0x82e04a82c915be 0x171c02a825f88ba 0x6141348b6280ab 0x6160598757012a) (w 0x1b642f181b908ba 0x178c0dc81848693 0x83436341858db2 0x254164820b0b3e)))) (q (q (q (w 0x10c02a8349030a 0x15600c802104a6 0x6e4290869f00e5 0x33940f7853480e7) (w 0x2d440f641858372 0x3fe07f847483df 0x1cc0c2849703dd 0x15404a85d70b26)) (q (w 0x97c00c82530042 0x1ce01080430b8e 0xb0c6a189290931 0x11c38480ff058a) (w 0x246c0f7881f06da 0xc9c43f88ff1afa 0x11e04a85930b5a 0x8343a88b5f08c5))) (q (q (w 0x1174164820b0b3e 0x164c2768095008e 0x64010805500e6 0x1afa010c2530086) (w 0x2cc0e78c450816 0x227c0ef814b0372 0x841aa82530032 0x153c206864c808f)) (q (w 0x3394622841709f6 0x1ad40a580b3039e 0x93a02ac1df0372 0x23fc48d8445022a) (w 0x15435a807390fe 0x8e40ef83550eee 0x10c00c8021008e 0x6ec637402184a6)))))) (q (q (q (q (q (w 0x2fb4718806c808f 0x15624f84af012a 0x2ce24f82690981 0x3bcc0f680951051) (w 0x127c58b80550166 0x102c475400d801a 0x16545628ac71916 0x2b3c32d8dea80ab)) (q (w 0x3e404a83d904e6 0x3e45f380550ba2 0x16c3eb40b380aa 0x146c0c789710672) (w 0x1d242178c1701ca 0x3cd427e888105b2 0x151c58c8c010c9a 0x30b402a81b90ece))) (q (q (w 0x175c53b40e58cea 0x233a072c0e501ff 0x834357418582fa 0x1174164820b0b3e) (w 0x154193809509ce 0x8400680b301ca 0x151a006c0190086 0xc4c554402193ea)) (q (w 0xff432986590bd2 0x8428c851b08fe 0x20646ab88b116f2 0x2824433862f0eaa) (w 0x8e2010c68b0fba 0xb0c0108043811a 0x52c3f682c1058a 0x77c280846b083e)))) (q (q (q (w 0x219c45581b91c26 0x12ba010c8af0d5e 0xbc2046c59916da 0x1964463866f079a) (w 0x146c23f83fd0ca6 0x22c45bc80db0a32 0x52c065813d011a 0x219c19381df0af2)) (q (w 0x1f7450488f90e9e 0x22bc1aa8777116e 0x197c51880210086 0x864558867115e) (w 0x288c754829d01dd 0x27bc29a40439db6 0x13a42a3408d8372 0x34dc1d7853c8167))) (q (q (w 0x62c08d87730a5a 0x146c1fe88c7003a 0x56c16282c304ba 0x1c4c0a5815102be) (w 0x15e434b841f0e9e 0x2cc47c86af03be 0x8419384ff0992 0x285a059c0950d16)) (q (w 0xff4417890b0486 0x80c381856b0a36 0x56c08a82c512de 0x1f2c389814b02be) (w 0x1abc0ef85790d2e 0x10c05982390fba 0x842cc8327012a 0xb0443e87a28167))))) (q (q (w 0x2540ef86970296 0x8427484df077e 0x2442072c019001a 0x20ba077c8f709ee) (w 0x3bc290811b973e 0x57c0ea813d84fe 0x25bc04a81df0296 0x1f743bb86d10f96)) (w 0x39411c835511f2 0x3400c80210166 0x43 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,1008924524702572689),(6,69823731061859999233081375),(7,9335137991967364071457),(8,128649974784033),(9,1139539913106628722),(12,1008926175780929567),(13,129208119894130),(15,74054824005140013426073642),(16,596754805644464729115351842847),(18,626459624078972236524669714566),(19,12214255649),(21,127008760782983),(22,1761313),(23,123155503128600),(24,1040418382992457758),(25,14362787926),(26,1139539913106710642),(28,837748699420696601),(29,12765664871794137030682),(31,454634856566628982002297147014175602622470),(32,1139543212648267890),(33,1139543212648317114),(34,1013431425616298014),(35,1058466873409724563),(38,2515303549404408924402198767779874),(41,12214755382),(42,1058472920723415154),(43,93695994163116321102151711),(44,4169414539314941124622),(46,129207784038539),(47,563012083009413175),(49,986406528108871734),(52,4243160996958571937803),(53,139104395567159),(54,66196436693305051794628622),(56,41875570509840669680722842670812897361),(57,58491143576001490987706282833105641499),(58,596753294007457792766359249038),(60,1085497266058666129),(61,68726725247035),(62,132506252435616),(63,8634085135073625374734),(65,2170458015767001518921044707213329),(66,40047740026386156553558828322172174367),(67,42041582025019220746603535754934345742),(70,4665414769686368896631448369618958),(76,67797768039999964398932169738355474454),(77,131952066846832),(78,554644290318983290060655558687),(79,12987070831177098764368),(81,563012082338103325),(83,123707273224246),(85,31738066224962816010682402),(86,563003285842821152),(87,1072150978387593623811632930834),(88,54710497992602620552970380),(90,104575662474882325978284061),(91,193520556802080),(92,66498631664601462463430801),(93,139103791841479),(94,12214083609),(96,19109822904841900322993826641530314778),(99,10670751777),(106,65892287042749350055206967),(107,36558191909944769534374045653771845770),(108,517972787932028935),(109,58830448975883),(110,226505905635360),(112,30226724568567786649157657),(115,71947690556316422744263195372386787346),(116,3689583028862850318351),(117,139103926288611),(118,569507429509121542460664840206),(119,123323421243553624124825632),(121,1612416774937829446),(122,12483739679),(124,1139543212379824242),(125,108210298300753607003660310),(127,139103724707954),(129,63228026216470),(132,132506655105239),(141,8117553765419905114126),(144,100954161428880808236154894),(145,50180425894266592825286160888082284578),(146,139103321825394),(149,1139532216457232412),(150,1035946124077326450),(151,594280737921218397416102019094),(153,918821195536810118),(154,309517352276634317415055114271),(155,1139543208487002257),(156,990912328907702387),(157,131955824656408),(158,67797767817202496020910401193005809678),(159,56631426211895),(160,67705675718117652928135194),(161,13651113095330338889767),(163,1085496717242663088),(164,32342455257716895141478406),(166,503677388511103851826673063300294013976610),(167,9298244509318174343339),(169,127006882013353),(170,139104664256712),(171,255045873415228714428810911771),(174,72846451583398981759877169),(179,8486511128053828280342),(180,143611321533501596293037899782),(182,222846737750257574251306500102),(183,1139543212648366268),(184,8486484176283508826142),(185,131956429209654),(187,4612167956919937654801),(188,309519467896989799045887737888),(189,67707963308071667656384545),(192,1823976541990764550),(193,517946396431884314),(194,986401031759044747),(196,371),(197,1841990940500246534),(198,1139543212648259698),(200,1013430323286081569),(201,911158025053400111273719726114),(203,1008908581581832225),(204,86871888822305),(205,76171182131347190535766170),(206,8892389116449197031538),(207,139103322218610),(208,66800826086393288456257672),(209,4746623650470840370602920014626956),(210,465521978768795551508016021619),(211,183632065593358),(212,1035951070201561121),(213,62871116281940435107168392),(214,8892371070160420970641),(215,65893319875754501448589363),(217,12215066710),(218,132506923622514),(223,4125806660891960694058131874778857705832775714),(224,1288047087694594062),(225,2213825479221526577166),(226,1288079525166702614),(227,132506386702545),(232,2213875031461878554650),(235,1747451636638908488),(237,120410617364633),(239,2147737626),(242,123709756268701),(244,121510666362994),(251,4868063064939159954596363059331103),(253,1751918947952836614),(255,131955825270896),(258,76473413581746696365514897),(260,1013430876665798801),(262,15975330754185635553294),(263,166042362265635),(267,8892389116448727556250),(268,94018043199622),(269,1625818158386462726),(270,1080987070301126680),(271,14905419600110310195234),(272,92918531571846),(273,1135039612751601713),(274,103367400792108542871396383),(277,4317051569790144544820),(279,139103053217825),(280,9335137989766931775669),(281,481941791085092944),(284,14362820694),(288,247617025508246573941046968348),(293,100066833784966),(294,111834161457776018038775858),(299,1139534415615213601),(302,20267163662),(304,15436406921),(305,9335151492319476555933),(306,66496823753066854348906636),(307,309519468376650186454288580640),(309,1630362445917413435),(317,1630361895557357579),(318,10994736881380184383498),(319,6510313504),(323,102266125508746),(324,128655344107691),(325,128654404575370),(326,1396146124410241031),(331,91282533294887394091450382),(332,8892366595144202551320),(333,309519165997517732022256468002),(335,1085487363003785247),(336,1058472921126355058),(338,1008908581716049953),(339,117661503119494),(340,1035951070067343393),(341,1139539913039093874),(342,74055082110966301847634034),(343,8338914727845095194738),(345,1080966175754780784),(348,8670960626971792859293),(357,508963388580618257),(358,123157517369440),(359,10551929453568162258958),(360,202317723697169),(365,72543223819644666194804872),(366,1058466323049431179),(371,83572547788824),(375,2332732150293357327472211335110666),(377,4317051569788667977746),(379,9335137995815184654368),(380,1080987068354723898),(381,100058779615263),(382,517972787932479526),(383,14942272545964605792262),(384,102816350888050),(385,837769598330101906),(386,8855491060922825105507),(387,819754100241612915),(388,837768498751094899),(389,37222846472652203017199228823227809825),(392,981871590654828571),(395,309519468376650186454355689504),(398,15089702383366206349318),(399,62129386946608),(400,3691708067332390294966155564466208),(405,31133529438102815655477258),(409,42041703692238533796939879981082992654),(410,8486340029207381065789),(421,4126130632636845968780883073984488857063907355),(426,413),(428,58830449360938),(429,1139539913509093490),(440,8782565638935489725668479438503968),(441,50180385232885341968700090921890496518),(442,34458297014635613919461382),(446,37783175023969513712836634),(447,76170370253860637745037344),(450,563012083009683516),(455,76473450484243144698560669),(456,581898015048859899945064489075),(463,4612203994514123972650),(464,123709756219537),(466,36390151940858402927818110337867309083),(467,124259512524914),(468,856725237610909689315068428314),(469,1139543211507376242),(472,10994750418568285085706),(474,8855256894083166822423),(475,626470202142698595616620208144),(477,1139544861915750605),(478,9298244509318241820880),(479,14228750536),(481,1823976542863245327),(483,1139543208419901470),(485,139101979770994),(488,1013412174430986263),(489,8892344073301466497048),(490,1612345848116207671),(491,8892344073296969736223),(494,4612194984015663161376),(496,1139539913979158743),(499,119856968712247),(500,1044962122311319761),(501,139103321661585),(502,309519467896823148815029977120),(505,8264852994036614610977),(507,2028377149487147582856308617043978),(509,138554573168781),(511,14351814606019314769930),(515,6912925718),(516,508961735756218399),(521,1080966169042878495),(526,208915598712892),(529,2080587798),(530,13429788193594314203180),(531,15200626076826045120544),(532,30225359365397191783038982),(536,202317723639856),(537,1139543212379881617),(539,9334903776195881705586),(540,8301872589565300318239),(542,508960086354550806),(545,47834259308566),(548,183623811153990),(549,183623811153934),(550,53175245827228865514298202925385760774),(551,183623408467982),(553,1585335794821341216),(557,14942272559708702466054),(563,4026925088),(564,66497598507309101627875467),(565,130869909538289826031460366),(566,7139717695721933727225558818111520),(568,7139717695721933691194562373222425),(569,123709286916241),(572,5829819678077374169119),(574,131955691233424),(576,32156760415885819592554069687225327770176944455686),(577,1080966171660337184),(578,166037463900202),(583,10552375366564174291002),(584,12470404365078758055954),(585,71032915284526946693070962),(589,1008868445380673567),(590,71334740861516989502562449),(591,120410953375858),(593,265742616732360733),(595,136122750940485778154724214206602305159174),(597,963886882650996851),(599,1761484),(600,1085496717980836020),(604,14228791499),(605,8338910223695174844530),(608,4868320586089076319486069893759007),(610,139103322218696),(611,14430077081),(614,188022327492678),(615,66195551506313385737445399),(616,188022327394326),(617,1540278906820018198),(622,134152364900451),(624,8782565641052585654026326000369696),(625,9335106467319594090611),(629,5132004293053961553195337808863259),(632,132506251927705),(635,15054128499942016950304),(640,450378656582459409),(644,12765664863547799822410),(645,8043618154394042187808),(646,7708172374925484602595248007774234),(647,9298140900129472200736),(648,1099007516862759026),(649,1810641),(651,1135039055814991904),(654,13356005718149585920045),(655,1139543211977171104),(657,492749472668207996622193929398520897667106),(658,56630687752223),(660,9335038905074483724316),(661,563008783401017429),(662,2028387050589462625693412484128774),(663,309515236545922659105659748386),(664,8892366527523834789912),(665,8670960626972396986483),(667,9335110967620351402099),(669,52174227224088951577941800193437548550),(671,123709890977992),(672,8301872570873602572304),(674,981886983817388059),(675,139103053766856),(676,8302021209459227050017),(681,1085496718316462288),(683,1058466323385000090),(685,1058470171474796714),(688,1139543212648366112),(689,9298172442926029996188),(692,1504258906900848657),(693,14831853600),(695,1135039612819210412),(696,1013409981917290519),(698,66196141802114400741752854),(699,594280736224072889046363529242),(700,2147737622),(701,1139543212648366225),(703,193520556802128),(704,1843404),(706,15570739314),(708,132505581265041),(711,194620672491619),(712,194621209395299),(713,15705333875),(714,129208120270962),(715,15705358563),(716,15436898419),(722,9335137993614417010803),(724,130304208887976),(735,1044962122311057585),(742,15570804917),(743,1621357445551554600),(750,124258908258418),(751,1139544861982859464),(752,1080992019110232232),(755,481941790816395278),(761,1058466323184050376),(767,129207784546474),(774,8892389116448727548018),(775,277331515939561726010775109666),(776,2515288693821595256373964144181282),(777,856725237389422676683484782622),(783,1058458625931321514),(786,20267221009),(788,132506251952285),(790,1135039063399170220),(793,517972787932512298),(794,1657386792527921200),(796,1657386792259289136),(797,8855405529915917942896),(800,91282533493061179851276302),(802,1139540462795325640),(807,940939013525403965817992208413),(811,123323641973908741550309414),(813,134705409843314),(815,416),(816,124808731189362),(817,517972787999858726),(819,131955086458935),(820,9297996769551387459614),(821,573056111261534617207921430499201758068770),(824,76171219020334484220420210),(825,59485224696296469153607600217912557602),(826,16980549746),(827,16443416690),(829,9335133493865563725938),(833,517973337956999210),(834,1135041810500321395),(840,139102919516274),(842,1711436585663037500),(843,265738768441663502),(844,1711436585126035516),(845,9335137989217914257522),(846,13577943179260767117409),(847,121510733349021),(848,517946396431958042),(853,1139544860908814445),(854,139104597410001),(855,432),(856,1504261105521393678),(857,1085454381278830623),(858,7584096288),(859,139103322112160),(860,96723363439837994205577246),(861,8707921675711766282354),(862,11437499269896189689875),(863,1671321),(865,1135030262003892257),(866,14315123789751604543522),(869,15089887040847405711394),(870,3449143),(871,508966138030817312),(872,3514655),(873,3547451),(874,132506923630817),(876,1044962121572868231),(877,1139539909952118898),(878,3186971),(879,1035914782559182865),(880,3318043),(881,123709756620915),(883,166033839407118),(884,986399382491603083),(886,12618090917005437362198),(888,8855419042361449373723),(889,10402136095),(892,14794739135668052885538),(893,3187043),(896,3186987),(898,15503794342),(899,14905446625006609326090),(900,270242368740130830),(902,986403230916870298),(903,56628540162062),(905,3547439),(906,12322934004627232448526),(908,1139544860841803964),(909,30238918754318),(910,3547447),(911,3383611),(912,12618586356396768059414),(913,1414163272303001611),(914,1013396787845799966),(915,14020088509750865256508),(916,711649014735487006),(921,3547457),(922,1013396788046209054),(924,3318099),(925,391843406298734606),(926,1058472920388042866),(928,131951999451169),(930,14832722120),(933,1288047087694561297),(934,3481935),(935,3514703),(941,563012631691485213),(942,3449175),(943,247603725516224686323537100806),(944,3514711),(946,13356005721448725102666),(948,14315231909132372639788),(949,63779392602162),(950,3514715),(951,17594266599438),(952,986406526230118514),(956,72845344589573134576918664),(958,139100838666354),(959,508966138031079456),(960,1062974317032202355),(963,222108463186019),(965,2941249),(966,1139539913509404845),(967,202317723697249),(968,3481959),(971,123709018079389),(972,123705595469969),(973,3383659),(975,71032915243979706371031154),(981,7564079388915934544008),(983,68725987041312),(986,563012083009585200),(987,14362001441),(988,1085491219214500000),(990,3416435),(991,76171182126821592487378992),(992,4575283464424284102690),(993,98967590625448),(994,5866771764703640297614),(997,3449191),(998,1139543212648169641),(999,11585118278274758623261),(1001,1134993975838253089),(1004,986399382491603098),(1006,420),(1007,424),(1008,63228831555671),(1010,86871620321313),(1011,1771058585456223633422),(1016,1035907085977788447),(1023,11585118278274758623263),(1031,96722920717973624549802014),(1036,132505379938449),(1040,517946396431958049),(1044,66196436765371991681392654),(1047,56630687907854),(1048,1139535512979595432),(1051,98967590600871),(1059,58830046847058),(1067,139104060407922),(1071,115461003321458),(1076,837749804301860922),(1078,8855274924974552252467),(1082,1008886590141939808),(1084,9003029041347177382002),(1089,213857293451279),(1090,118208103432216),(1095,9335070435771178877042),(1099,1013430325232271517),(1103,226506979418144),(1106,30238717501465),(1110,132506722214088),(1114,15100780689),(1120,61479127524810860449049739063277535238),(1121,1139543212648317146),(1122,8671014676762847412338),(1123,183623408467999),(1124,16175046832),(1125,1666451723256750181),(1126,111230030553349177599197214),(1128,123155906756641),(1129,1135030261064368161),(1130,1139532216122572914),(1131,8634112177563386011744),(1134,886435798775119776134854410298),(1138,132506655105224),(1148,428),(1152,1008893184392298518),(1153,8117553798412569755763),(1154,1085494515870302376),(1159,8855491059270000443406),(1162,1657393389933256784),(1164,132506252443808),(1166,111230473644551602149589088),(1167,13429788191944845393964),(1168,1504264404458881094),(1171,563012083009724464),(1172,3383583),(1173,7464550728467797809650427776295016),(1175,4612194984015327363104),(1177,2941215),(1179,986399381619105906),(1181,3383599),(1183,1035951069262037025),(1186,53332488618016),(1187,6510215200),(1188,138554572242993),(1189,1062978718434410635),(1191,3547423),(1192,1360143716006101034),(1194,8670983144970533838963),(1198,76171182131347190468673708),(1199,1360145915297792014),(1200,166033839439910),(1201,123155906691105),(1203,1771076599854733148174),(1204,139104596893867),(1205,1139543212648366288),(1207,196828017123363),(1209,9298167939323516395550),(1210,1139532216458199154),(1211,3514721),(1212,247617327665756847825800650775),(1213,123155973406774),(1216,1035927979517337616),(1217,202326045237345),(1218,436899745416740896),(1220,3416379),(1221,5369282591),(1222,126454441230351),(1223,1139542662825083061),(1227,1017933924591100018),(1229,1085491219281461263),(1230,3481903),(1232,139102919499964),(1233,157232243359766),(1235,13356005721448725045307),(1238,2150183024433192946639856491315210),(1239,56628540211214),(1241,67706339863979995392180257),(1244,3416445),(1246,139103388975218),(1250,3416411),(1256,100956448816204169169207310),(1258,138550948626493),(1260,1035930179346415677),(1262,8633787858466026315806),(1265,13355960682153648021546),(1266,963870386419859479),(1267,124257364779122),(1270,132505111175335),(1276,3481969),(1279,129206173802669),(1280,1058472916629209118),(1282,120410080493651),(1283,1135039063399309484),(1284,3449203),(1285,1035947773277192231),(1286,9335151504415446753448),(1287,132506655137965),(1288,1504264402646474766),(1291,1360145915297710094),(1293,111829881547431942942285874),(1295,1612345298024710199),(1296,129207784136843),(1300,3481963),(1301,139104060407989),(1303,8597002492448422625334),(1304,3416427),(1305,117276946786431952537042978),(1307,58827899101234),(1308,563008781253271600),(1309,16107307057),(1310,14020088508102268911676),(1314,9298240003516101091443),(1315,132506654777458),(1318,120410617782426),(1319,63779392733266),(1323,1085494518152036504),(1324,8633895941007986835498),(1327,123709823721632),(1328,9335137983717805637662),(1330,14362927238),(1331,8671014676764995158130),(1332,1139539913039519898),(1333,1099002568590942322),(1334,139104060145778),(1336,1139544861244612796),(1339,16980443250),(1341,131951865110620),(1343,11585118260681968443421),(1344,563003285842837578),(1346,1085494517279621265),(1348,1053963273782313164),(1349,132506654998704),(1353,100956448811631300309286926),(1354,8670987648570161209459),(1359,11142914413086481104910),(1360,1139539913509396685),(1363,1657386792527921249),(1364,307042983687456028022492430370),(1365,126455716831366),(1367,72846303590546747498651680),(1368,68725986557981),(1370,139103389237362),(1371,72846303590546747498659872),(1372,1612345298024849463),(1373,32989308665882),(1374,100954161410866409458188302),(1377,175929444237344),(1378,127008761110697),(1379,124257096343666),(1381,119861130453138),(1383,1044962122311319752),(1385,129758143275051),(1386,1008908581313396769),(1387,8892371075658583056529),(1388,138554908246131),(1389,139102986403954),(1390,1058466873409683661),(1392,9298244509318174712016),(1394,1062978719844090060),(1397,12322934004627232448586),(1398,1139534414742806685),(1400,132506990731472),(1402,132505379643537),(1403,9335151511563212128460),(1405,15089999657227509891106),(1408,8892168412026620747834),(1411,123708816728209),(1412,68723436568618),(1413,68723436552224),(1414,193521630584864),(1415,1139543212379873485),(1416,58827899101210),(1420,1053963273782337650),(1422,15975961310915394265102),(1424,1139539913844637810),(1426,3874208114831176294440),(1427,1067473522573025395),(1430,554653358480336185025299095566),(1432,436896997509955606),(1433,1139543212648267957),(1436,2332724718724998253256490438705158),(1438,1139544860908757149),(1440,9298240005718076661856),(1442,1058458625931436205),(1444,175925887369248),(1445,123155772538913),(1449,1540414696841625607),(1450,3221569574),(1454,32988167667729),(1456,1058466873409265803),(1457,1058466873409249419),(1458,990912328638914717),(1459,168229171781655),(1460,517972787932618807),(1462,1085496717980950733),(1463,131951059927055),(1465,13318999609771288756258),(1467,123155906789409),(1468,8634112156672665083962),(1469,8707921659766699933834),(1470,517946946456313882),(1472,139104060137653),(1475,623994324019964650324212531314),(1477,14020088505352482938909),(1479,8043600154838469697559),(1483,1135039612953428137),(1484,1085481871217631337),(1488,128654740119690),(1489,990912328974811250),(1490,8634058098082430205982),(1494,1900661),(1495,1044962122311057576),(1496,1139544862318362829),(1497,1085496718383489169),(1498,12618090908207934595091),(1501,8670987640872774353051),(1503,127558852821206),(1505,1139539913106604205),(1506,1585320401255899168),(1507,1441220604195110944),(1509,1139544860908806325),(1510,139102986395829),(1513,67707963312575267686416417),(1515,97318256050320),(1516,129758144053347),(1517,1062978719843696715),(1523,1135039612953878729),(1526,130306826453197),(1527,517964540790104090),(1530,202317723697232),(1533,9335137989767737180274),(1534,9335070434673949311090),(1535,282282369181081190045405478946),(1536,139102986281074),(1538,1058470170803519626),(1543,13651153627726985224245),(1548,53332421115933),(1549,9298244509318241714379),(1552,1666430276136091730),(1553,131951999451151),(1555,950361788171845811),(1556,100067437764751),(1558,16376455337),(1559,1540294300586926102),(1563,17044175241230),(1566,100066161770511),(1567,70730646787462470421659686),(1568,188023401275474),(1570,8080637785666051260531),(1571,134706349572304),(1573,138554035830899),(1574,1292595222442418224),(1575,27808651491857247890653210),(1580,129207784349810),(1584,1747451634491203618),(1586,1837530227665338408),(1587,1819509228529131554),(1588,819754099772031030),(1589,131951059501088),(1590,50031738830877),(1593,767614100285683726121861111835),(1594,1630361895557619754),(1597,139102986313901),(1598,15638102220),(1599,58827831918618),(1602,11585118287072999202845),(1603,1080950781651591198),(1605,1058470170803470504),(1606,118209982709815),(1607,1058470170803372146),(1608,8486322015906839584791),(1613,56628808704011),(1615,1139527816330846322),(1619,1040455772025569414),(1628,11031603344631304355874),(1629,896339319089276680710371368990),(1630,120906233110587044828446770),(1631,29922832695026112912244742),(1632,1139543212648112304),(1634,1441220604194979857),(1635,1139531115805270173),(1638,1035951071812124711),(1640,1080963972637048864),(1641,1139539913106628796),(1644,10604380175),(1648,1080966171660525626),(1649,1058469622188712090),(1651,1085496716772876457),(1652,1080987068353953824),(1654,563012083009732650),(1655,68727060520992),(1657,517972784979566618),(1658,837768498281513018),(1660,1035914781552861214),(1661,810742502202261534),(1662,9298244509318241452204),(1663,1040455773099180166),(1667,1139539913509134509),(1668,8855491084563197567006),(1669,123159598211216),(1671,1139543212648366256),(1676,8634112154473641828406),(1678,12618608874397790560338),(1681,1085496716369961130),(1683,1139544861982433437),(1684,8892141388778314014750),(1686,132506990731440),(1689,1630362445917470779),(1690,9298140884736309698590),(1693,1080963972637270070),(1695,3800421136335905357838),(1696,129206643695786),(1697,157232310509590),(1698,711652309847171095),(1702,53330273763357),(1704,13691691161),(1710,1080990366620844071),(1711,132506655056048),(1714,1062978719843827884),(1715,9298240006267967209642),(1718,1080987066475348001),(1719,124806650757288),(1722,1085496717980688557),(1724,15100985430),(1725,34563579159943353538542336342077063198),(1726,1080992565912535083),(1734,11437373171306787553299),(1735,7583793184),(1740,1053944579600334891),(1741,1008905284121591904),(1744,7896044219949998620695),(1746,1288077324331507737),(1751,196819494387753),(1752,1504258906229653535),(1754,123155906297871),(1755,132506654974128),(1757,11142315362309506523184),(1759,1139514620849135674),(1764,13356005721448725102651),(1766,72543223797119520225738892),(1767,1035914785915191329),(1768,1504258906229702670),(1769,1085497268072366262),(1771,10551803340134145040398),(1773,91284894117785883143143462),(1781,16376537319),(1782,5903674260600472608903),(1783,9298240000211928178720),(1786,9298240000217968279584),(1788,1085496717511073962),(1791,123705662603297),(1794,10604478497),(1795,1585388572453380128),(1796,9298240006267967348906),(1809,224307486441571),(1810,139102986346675),(1815,1771076599854733115406),(1817,76472675437228434505547921),(1821,29922943411521552621125642),(1822,108816532138533191453835302),(1824,1085496718316380305),(1828,1085491220019667089),(1829,503638508409663170661393010583121042931746),(1830,61479310108601461262377078136464834594),(1831,4126065276986384654138953477574499029129510946),(1834,837755302798901281),(1835,9297978721614216740896),(1838,12323560027517237338186),(1840,6678442016945168629896),(1842,1414189110893436978),(1845,76472675473257231524511897),(1847,132506654998701),(1852,1598832846787977250),(1856,1085496718316142765),(1857,1139540462795194525),(1858,1080962878159519856),(1859,111829881506892948957519927),(1868,13208386729564038815799),(1869,981870487184031777),(1870,9335151502765776666776),(1871,1080947480969617441),(1873,1080990361923018823),(1878,9298140900131283918875),(1880,1135035761441079339),(1881,1080950778497736734),(1887,8486484144393913065499),(1892,5792966772361025167496),(1895,139103053611165),(1896,1139531116342124698),(1897,1035914782559707169),(1899,203417369329699),(1900,121510666264714),(1902,1441249195926708256),(1904,123155504037921),(1905,104580717184511244448808986),(1907,3874275662226906251298),(1916,990912328303599755),(1919,132506655146198),(1921,9298244509318174752950),(1923,102264782405687),(1925,1008926173902356513),(1927,1053965468711075873),(1930,1053928081825472543),(1931,1080987066341130273),(1932,72846451538343741617324062),(1936,132506990543017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236290854f0119 0x14b2059c4091219 0xb0c47f881f020a 0x97434b82c9058a) (w 0x13b404a81df0af2 0x8420986af0e26 0x63e35a81f681cb 0x25bc0c788f70165)) (q (w 0x39411c87dd0f96 0x55a010c00d0042 0x146a059ca1705ca 0x52c03983fd0666) (w 0x1ddc35a81c1157a 0x23e43a786d106aa 0x2934098813280e7 0x4c624f80e58ee2))) (q (q (w 0x2e8c544842f188d 0x24a43bb80b70a42 0x29ac098814b0382 0x1fb458081470b2e) (w 0x1b4459845108be 0x127c096885f1052 0x152c35f40b78372 0x52c1d2851b116e)) (q (w 0x101c0ef83fd1b42 0x22bc05b8239105e 0x2540dc88ab10ce 0x127c0dc80e4816f) (w 0x51c76e807081cb 0xdb4758407188a2 0x177416f834f06a6 0x127c34880710b2e)))) (q (q (q (w 0x2e8c1fe88c680e3 0x12bc26d854d0782 0x1c4260817d0c76 0x24a44c4874d0e56) (w 0x52c0e086eb0dde 0x4b4414806d01ca 0x1b605b8095093e 0x2c645fd85db14ed)) (q (w 0x46a038c18d011a 0x4f403980710ad6 0x52c08a896f063a 0x77c2bc87770f96) (w 0x1b411c83550fba 0x840068095016e 0x2d8c110400d8032 0x2cb42a7838f008e))) (q (q (w 0x185436c82c10fea 0x17440218d0f0af6 0x17440dc8db5010e 0x348c31f856e8043) (w 0x104451087810aa6 0x1b64023887500c2 0x11e08485d1042e 0x1c24030c2c11abd)) (q (w 0x36d402388ef04ee 0x6e401088f506da 0x8600688a90032 0x4ac2508b6310e9) (w 0x52c0a88529106a 0x1eb420d891e808f 0xd0c3658193095e 0x11c4b3826f0682))))) (q (q (q (q (w 0x1a2c2d688730db2 0x23a4164820d0f76 0x1d7a023c3e10bc6 0xda40af815b020a) (w 0x259c71783410686 0x11c47782770e12 0x13b46da82c9102a 0x23c447488730372)) (q (w 0x20d42ab88ee808f 0x7046eb895f0296 0x24a449d8db50592 0x23d41b68ac30e56) (w 0x6e401088f1008e 0x8600688a90032 0x23d4023c2231615 0x1024478406d85ee))) (q (q (w 0x22a4010806d00e3 0x8600688e910e6 0x77c47788d70695 0x28242cc88a90086) (w 0x2cc732406d8fba 0x235c060851d1b6a 0x9641df8b6d11de 0x13a41b68b0b09be)) (q (w 0x21cc0dc806d11ea 0x1c4c454859911d2 0x1c447686af0da6 0x28c447488730032) (w 0x1ce00680210cbe 0x113401f82e51cc9 0x36d448081df022a 0x6e403688f506da)))) (q (q (q (w 0x1cac474887309fe 0x1d3c36888a906aa 0x2ed435786d30e26 0x8e41e488f90ec2) (w 0x28c4039807111da 0x21cc00c80210cbe 0x2c62010c00d11d2 0x2a2c54288190d3e)) (q (w 0x1c245ae82c10fea 0xdb404e8db504ee 0x23bc0dc80f911ea 0x175c38c406d80aa) (w 0x9dc3848a7706ca 0x23bc33a8db50592 0xc4c53f407380aa 0x116422a822b0482))) (q (q (w 0x28f434a8915096a 0x1cbc38f89b913f2 0xdb4561872b0e5a 0x23c403988f51682) (w 0x6e402a88ef00da 0x1b647488a909fe 0x1a4411c84eb03bd 0x51c47740739152)) (q (w 0xd445e382770582 0x24a440c89890e56 0x52c0e081410dd6 0x36d409684df01ca) (w 0x1cc47a836d0372 0x64010806d11da 0xfa043c00d1152 0x43c08a82c309c2)))))) (q (q (q (q (q (w 0x101c58581df0e9e 0x8e41e488f90d5e 0x1cc47a836d010e 0xc9c27f81b91b6a) (w 0x23b447488731152 0x3400c802100da 0x3443988e900e2 0x15ec2c98432801b)) (q (w 0x3407a40218ba2 0xfe5848910801b 0x57c0488369094d 0xcf467980591b1e) (w 0x2bdc5f686a280db 0x195432c866d08fe 0x1ce2eb83be80e3 0x85443d8ced110d))) (q (q (w 0x22b429940878422 0x1fa046c6bf09f6 0x1daa03fc95f0022 0x44477409d8cda) (w 0x2ce205873c8023 0x196432a84b30921 0x30610a8374816f 0x28da072c1170845)) (q (w 0x1eda07cc2e506de 0x396013802d01ca 0x522082c39f0099 0x522084c2ed05c6) (w 0xbb41718105079e 0x23741988c3f0b96 0x22bc43388ab047a 0x1f2c36688b11116)))) (q (q (q (w 0x60438341058fba 0x1c3c4d7804f0522 0x43e0868113037a 0x45645786ed114d) (w 0x46e45782cb0fd9 0x1dac2f6866d0d55 0x28c429085030a0a 0x1224540412b8cbe)) (q (w 0x3a1c22d8786825b 0xd44136850c8263 0x237c45783351d7e 0x4f6670837e8267) (w 0x2c0c384111889 0x3acc4b989448283 0x55e35a885c82a3 0x30408c80fb0885))) (q (q (w 0xf2455c8c9b1b1a 0x1abc38e85e3047a 0x5e20c7c7dd0f96 0x14e45c541798f5e) (w 0x6f62c786588377 0x73e4de8c271569 0x26ba0eacea3143d 0x229a0f6cc8719b2)) (q (w 0x180c5ed41ef8fc2 0x1f42b1804483ef 0xa5a022c6291232 0x1eda101cc8719b2) (w 0x29415e420b805a 0x3a1c2ca40a58152 0xa9c20a40a98b16 0xd3210acc05194e))))) (q (q (q (q (w 0x22435842179182 0x116c10f422188c2 0x246c35a88f48457 0x90e08c81808483) (w 0x8f4127cd8d015d 0x1ee423b87f884a7 0x214a12cc2c1058e 0x1a440f4415782ae)) (q (w 0x15740094035806a 0x4641b941e98d7e 0x25441988d8d0422 0x9a61a3825f847a) (w 0x26bc4a8804b1359 0x392a139c867115e 0xbac1b4825f10ee 0x363c19e831504e6))) (q (q (w 0x1abc38e87130592 0x2b6a12fc7dd1412 0xa466c7836511aa 0xa5e2d1859d0ca9) (w 0x23da10ec3270439 0xcc12f859f07aa 0x1a2c193833f043a 0x7ea10ec7dd0f96)) (q (w 0xa9e6c6829d8232 0xcfc40f84ed0066 0x21b41988a331936 0x23fc48688b31aba) (w 0x1c4c193821d10fe 0x29b210ec6af0e3a 0x363c14883650c36 0x7560ea890c8523)))) (q (q (q (w 0x162c01a80330522 0x178c193821d06b6 0x2baa10ec7dd0f96 0xa46454878f03ee) (w 0xa5c198829d0d89 0xa441758d8d04de 0x844136833d0676 0x8f44d789510096)) (q (w 0x393a148c2c90b32 0x21dc47b82eb073a 0x1a2c2f18291115e 0x357412742918416) (w 0x21fc47f88b3053b 0xd543d883270522 0x1abc369871d0e26 0x1f7450488f90e9e))) (q (q (w 0x82a148c21d0416 0x13ec767413f827e 0x1e3c017860310ae 0x4fc47682a903e2) (w 0xd6c2c583550f62 0xd6c2c581d5064e 0x1f2c10e820b0522 0x201209fc3270fba)) (q (w 0x186c2c041d589f2 0x11241fe85f7043b 0x114410588af0792 0x662148c1cd0d6e) (w 0x6662c087e5160e 0xeec2c042cb89f2 0x14042a042d98cea 0x219c455884b067e))))))) (q (q (q (q (q (q (w 0xc9c12f8d7885c7 0xcf419d827285cb 0x22ac45982c91b1e 0xb92139c6af0e26) (w 0xb963ee8a09052e 0xbc619f84f9103d 0x178c13982eb05ca 0x4fa172c13f0d16)) (q (w 0x166447c874f0522 0x540fd429185ca 0x8f44d78d8d0662 0x8441378e4b0d8a) (w 0xcf419d8723069a 0xa5c10582c9073a 0x21fc14e401585d6 0xa441758297002a))) (q (q (w 0x178c19382e50416 0x1abc369871d0d16 0x4fc16c87dd1412 0xa46006884a827f) (w 0xa7642e8cef10c1 0x178c139813f001a 0x97c0d9882285b3 0xa5c1938cef067e)) (q (w 0xb9617587dd1412 0x1ec0dd852702d5 0xcec36e860f0196 0x326c5be82c3058a) (w 0x2c2c519833108a6 0x21fc4868d5d06da 0xb640dc82e51236 0x1c4c38e8a09052e)))) (q (q (q (w 0x1f7417587770fa2 0x37d413983550d5e 0x6ee09f85e3064e 0x2a0403d826d03ed) (w 0x58c42989731612 0x82c785848906fa 0x2f4a0fbc2eb0d86 0x180c1fd807b0a42)) (q (w 0x9b40a585f91c12 0x1b0c1b68b0916fa 0x166409f82a505d6 0x172414d42f78376) (w 0x33841ea878f013e 0x22dc459833d0676 0x4fc43388a9115e 0x1ec43bb81bb0416))) (q (q (w 0xa6e3ee87cb06aa 0x1b4c38e80151235 0xc763ee8a090d5e 0x82c07e811101cd) (w 0x1e2424681bc81cf 0x6f636586c503f6 0xcf419d823d0476 0x9bc0a580e70662)) (q (w 0x2c245be87230422 0xbac14b831d06da 0x1b4c50482f70536 0x82c35787dd0e3a) (w 0x6ee09f85e30376 0x60a14dc4391095 0x160217bc8611d5a 0x156a199c02d12aa))))) (q (q (q (q (w 0x9b445a879708fa 0xbdc1b68b0901aa 0x4fc14d82eb0666 0xa6e0e681bb0b32) (w 0x363408c872303f5 0xdb417bca330662 0x246c43f8d5d0066 0x1c4c19382e509ca)) (q (w 0xa5c35786d30e3a 0x1f74504827305d6 0xcce0dd813f0bc6 0x13e4406429b8536) (w 0x206a1a4c33f066b 0xcc419f823d09f2 0x2df4108814b01ce 0xa5c18e836d1612))) (q (q (w 0xccc14d834905d6 0x1abc3ee871d1412 0x6ee09f85e30376 0x15e20a8c15110a5) (w 0xa74425429b87a2 0xa6e09f82d90536 0x243440f818f0365 0x4fc1208cef067e)) (q (w 0x178c13981bb064e 0xb66307807a8483 0x31ac19f83a1103d 0x4fc0f289d51b1e) (w 0x35e20f2c29b0482 0xa6e1938911031e 0x1d6c18ec799107d 0xcfc47187fd103e)))) (q (q (q (w 0x79414d8cef198a 0x90413983550e56 0x7960dd813f0bc6 0x2bac4b0860315a5) (w 0x22bc459823d0f1e 0x1c4c1aa87b11152 0x82c47c874f0d5e 0x63c488424183ca)) (q (w 0x82c0c7824084e7 0x134214dc1bb03ca 0xcf40578b250222 0x1e3c04f86390c16) (w 0x23b448682c908ba 0xdb420e829b10ee 0x6ec09f824104e6 0x1ec43bb81e50416))) (q (q (w 0x1abc36983550fa2 0x82a09fc8f90ec2 0x63c4764241831e 0xcce27c87e48537) (w 0x22d41a4c4f91ca9 0x79410588b30236 0x63c40d411b827e 0xc9c08d80bd09f2)) (q (w 0x6ec0f2820b027e 0x7ec13a8068817b 0x13b40198d8d0232 0xcc4519833f1046) (w 0x221c48888e7047a 0x1abc38e8713064e 0x1f7450482eb052e 0x2364558816a80d3)))))) (q (q (q (q (q (w 0xc5419e82688237 0x1c74389846712a2 0x7dc152413f8d5e 0x4b4453416b8b32) (w 0x1afa096c8a9116e 0x149448841bb96da 0xcfc41141e590c2 0x2142134cb0b03ef)) (q (w 0xd2e43088530f5e 0x171c1a7cbb30d7d 0x28cc153833086a3 0xdbe1938398854f) (w 0x4641bac18b09ed 0x2ce4620437d9b1a 0x1124049808f08ae 0x22dc1e4882f08a6))) (q (q (w 0x1ddc43388ab115e 0x23e43b0874f06aa 0x36344418a3286ff 0x244411e882f0717) (w 0x90c198438f910e 0x9d41588c671b1a 0x2c24585833b0422 0x1c4c1758297071e)) (q (w 0x1f7450486af0e3a 0x90c1bf88a88487 0xcc0a08c0507fa 0x10c1938b6d095e) (w 0xdfe1b780bd0b32 0x32c37087af0235 0xac45be8c670662 0x2c2c19d821104ea)))) (q (q (q (w 0x1a414b8b0906da 0x1abc38e850f05d6 0x46e0dc87dd1412 0x13b422d81190065) (w 0x205419d8b7d18ce 0xcfc1b68b0b0662 0x23d446c8ccd05d6 0x46c454887311d2)) (q (w 0x1c74193836f06fe 0x2f42cc80430d5e 0x113c04087c48237 0x30146f683fd10d2) (w 0x1fb40a083c902ea 0x166415288af032e 0x6e6105802d039a 0x1c740d4884504a5))) (q (q (w 0xa5c10586af0da6 0x94e3ee8a0905d6 0xcc42be82b70895 0x52c30180e700f6) (w 0x8441368b7d0bf2 0xff41c78b0906da 0xa5c1298141180a 0x1c7438981b905d6)) (q (w 0x282447c874f0d5e 0x7cc105802d0fba 0x10c0f8802f03c2 0x1ee08d80bd0b32) (w 0x464088816917dd 0x4b408a8527080a 0x45643388a7116e 0xcec11d822b1415))))) (q (q (q (q (w 0x52c0738331067a 0xdb4108826f16fa 0x45417580691612 0x78403d816b1196) (w 0x1abc38e832703d6 0x1f7450488f90ec2 0x10c08d820b005a 0x93a03dc0bd0b32)) (q (w 0x22a443988e9199a 0xc9c08d820b00f6 0x1ee35786d30e3a 0x136c25781c91499) (w 0x127c2c58a1f0782 0xe643ee87cb055e 0x13b440d4115864e 0x2d2208ac115067e))) (q (q (w 0x1fb4160800913aa 0x2b4228845f028e 0xd5439588a7116e 0x316425884ae8237) (w 0x111c16389ae825b 0x210c0048e5d1002 0x4b42c58a1f016a 0x1db43a7891111ce)) (q (w 0xd43ee87cb11f2 0x2c2c3d7815c816b 0x137c1cc811b016a 0x2f41938035022a) (w 0x243fa40b580f6 0x23d43ad8cc5106a 0x45405a88d91152 0xe641aa872b006a)))) (q (q (q (w 0x5e201ac32700f6 0x22bc45b80b58792 0x23b208ac8ab1152 0x63c4b786cb01de) (w 0xcf419d841d0586 0x454139836d1616 0x1f2c1aa87d10eee 0xd4019807b0fba)) (q (w 0xb044644035864e 0x215c536836508ce 0x1ec05e80350c2a 0x3be55c88ae806b) (w 0xaa42bd85db1d9d 0x162c077818f127e 0x1f2c30a804310ae 0xd410580bd0fba))) (q (q (w 0x2064324411580f6 0x144462c86771602 0xf542c587ed0b8e 0x22a445780ef03e6) (w 0xc9c3ee87cb017a 0x3be03d80350416 0x102c2a6846f0939 0x10a208dc6bf0c2e)) (q (w 0xcf4057800102ca 0x24fc154811b11be 0x7c4017824112de 0x1f743e586af0da6) (w 0x1f441b6841d0416 0x3bc139829b06aa 0x1ec01a820b022a 0xe847834001817a)))))))) (q (q (q (q (q (q (q (w 0x253c08b874b0fda 0x7f478340358d5e 0x7bc03e80351096 0xc9c45784e50066) (w 0x301201ac0bd0002 0x90c1fe836f0282 0xc9c00084e50066 0xd42cc80bd0086)) (q (w 0x84415882a680f7 0xdb45858b090e46 0x1394019807b00d2 0x282401a82eb052e) (w 0x1f74389871d0da6 0xc9c2cc80430d5e 0x10201ac001017a 0x171c36a4041833e))) (q (q (w 0x1f2c272803307aa 0x405e88af0fba 0x101c14c407b864e 0x7f440d40af8946) (w 0xcfc585818f04b2 0xe64272803304e6 0xc9c01a804100f6 0x22ba01ac001017a)) (q (w 0x8f419840ef83de 0x1c7406a8ebf01ce 0x1f7450488cb0d5e 0x2df40a582eb005a) (w 0xdb458482110c52 0x230c07782eb00d2 0x73403e820b0b32 0x1a605e8001006a)))) (q (q (q (w 0x1ec13982410265 0x23e43e886d30eda 0x246429083550d5e 0x1f403480410c52) (w 0x401a81cd0416 0xda43354001817a 0x363c3ee833d0676 0x1a60ba87d8806b)) (q (w 0x6f203dc1190519 0x18440c940bd84de 0x1afc40240d586d2 0x4562ae8b3c81df) (w 0xe2435f861b0d49 0x2d845bd411b8d02 0x186c2a5840b0d52 0x171c5538666825b))) (q (q (w 0xd543d88327175e 0x51e2ec8bbe8267 0x175c32286030265 0x41938147175e) (w 0x207c34e8a2a8267 0x1ec419f85211d3a 0x1a0435f835504fe 0x4b425781331ade)) (q (w 0x1afc406415d86de 0x2eb432a4165867e 0x28240b2816b85d6 0x63e00085d90fba) (w 0x191432a85d71759 0x5740b2861d05d6 0x162c3ee818f1412 0xdbc09684af0266))))) (q (q (q (q (w 0x186c25741338002 0x2b94216878c82bb 0x5760ae8d650bee 0x40a0c7c2c90c69) (w 0x63c47186bf076a 0x1ec41938baf0b8e 0x2ec2de41b986aa 0x180c0dc40bb8bb2)) (q (w 0x6e66b2861b0176 0x72619380330002 0x10b42eb815512d1 0x1e346458baf0bf2) (w 0x55611682270c3a 0x4193815d0392 0x15ac351415d8266 0x72634084af0c36))) (q (q (w 0x1a8c3528ecf0719 0x323417586550cda 0x72425783b30c36 0x7262c587dd1412) (w 0x1a8c352874513fd 0xecc17586550cda 0x282430e84af191a 0x7262c587dd0392)) (q (w 0x59405486bf07cd 0x57400081c90066 0x1f7450483270266 0x7be2b58a2a82cb) (w 0x229c2448bad149d 0x7bc6b785d902d6 0x1f7450481650c36 0x40e480330b16)))) (q (q (q (w 0x596193813302ba 0xbac054886f1c99 0x22ca0b5c5ad0bc6 0x2824465816b113e) (w 0x1a2c00083550fba 0x59414783270066 0x4ce099815d0392 0x23a447882eb0069)) (q (w 0x178c09988a910e6 0xd6000868b0b5a 0xf6c27689470599 0x12e40b78b7b000a) (w 0xb5c33f83f102a6 0x25ac2bd84510d5a 0x174403586151a1e 0x160008327006a))) (q (q (w 0x3a1201ac6bf11a1 0x2a9c78b8e9f0236 0x19143d8878d0c06 0x171c2eb83550a8e) (w 0xb454a80bb175e 0x40dc820a8237 0x4193811b02aa 0x8bc59e411b800a)) (q (w 0x4ce34086bf1696 0x7c4017c6bf005d 0x556002802d0a6e 0x40cb80a91d35) (w 0x454099415d8416 0x6bc52741158d02 0x5963ee8a090caa 0x30b46b7861d1a4d)))))) (q (q (q (q (q (w 0x57408a81650cda 0x162c3ee8a0902aa 0x1410580010236 0x2ebc2eb8644822b) (w 0x2ec0998d9b0c3a 0x3b6205dc02d152a 0x17fc2fb8a2b00ca 0x1afa032c1330c36)) (q (w 0x366c3c6822f085a 0x2ec03281471916 0x140168001064e 0xcfc0174065822a) (w 0x2ee002802d0a6e 0x2ec46c81890151 0x408a88a900ca 0x592032c0050416))) (q (q (w 0x3bfc2c586bf025a 0x1ab44b18ee10cda 0x174430a896b0af6 0x14016820b00ca) (w 0x2a842c040058002 0x2ee2eb84c480cb 0x4562c0861b1ac9 0x89c3c680bb175d)) (q (w 0x87451540bb822a 0xdbc0ba838c822b 0x4542c08ce319a6 0x160208ac0050a86) (w 0x150c08a8bc30816 0x16040024115800a 0x4b627280048237 0x4542c581650065)))) (q (q (q (w 0x155430d86a30cda 0xc9c00080bb0236 0x3592002c12d000a 0x45600280bb8c5a) (w 0x408a84af1dfd 0x102c5dd819a822b 0x456002811516da 0x1a8432c814b1409)) (q (w 0x46e3ee8a0905d6 0x4b62c5826d0bea 0x2f1c58482c51181 0x37d4586891b0cde) (w 0x1ec1aa87770e56 0x123432a86af0e3a 0x1f7450482eb0cb2 0xcec19e82168267))) (q (q (w 0x282435786d3073a 0xbe20aac2eb0fba 0x12340aa415d8d7e 0xbac099807b0cb2) (w 0x1f7438e8a0902ba 0x12bc019858b0d5e 0x4ce1938005022a 0x2e44ea8b4b08cd)) (q (w 0x35bc2e686bf0986 0xb0416a88e5077e 0x2bc469683f108f6 0x1408a81330ba2) (w 0x1c62240b98002 0x30a42b2824b0342 0x1c141fc89ed05ae 0x22b428988c9097e))))) (q (q (q (q (w 0x12bc05c85f10272 0x1419381330ba2 0x20b205cc1150002 0x22dc14880a300d2) (w 0x1409688b31152 0xa1c08d86e9032e 0x4542c585fd04da 0x1a605c840b0766)) (q (w 0x282432c878f10d9 0x37d41aa87dd0f62 0x2c9c5f6802d08fe 0x1419380690c06) (w 0x1a605c81150b16 0x2b7448184d502a5 0x36dc5d988e517ae 0x102c03485d11bf2))) (q (q (w 0x405c83b30772 0x28e09e88a880d3 0x2e64718cef11cd 0x363c19e833b037d) (w 0xa5c443891b022b 0x84405e411b85d6 0xcec19e834d0e46 0x282403d8297073a)) (q (w 0x1abc3ee871d0da6 0xb6205ec2eb0416 0x21fc13782c50676 0x2f145848b0b0a4e) (w 0xbac05c811b19de 0x16b42f18df50146 0xd543bb80050002 0x15fa051c7dd1412)))) (q (q (q (w 0x22dc4538ce10a4e 0x1ddc05180bd1152 0x42d685e306aa 0x4b603480a3800a) (w 0x382099c527155d 0x221c41182690586 0x2a477f40e1920e 0x282407084ed0066)) (q (w 0x22dc47a88e70fba 0x1a40028001064e 0x142c45440a9825a 0x1400080a9008e) (w 0x1fb2034c12d00d2 0x2b540f986bf1c82 0x178c05e40a99152 0x4b403480a90b5a))) (q (q (w 0x1a3c0a140698002 0x282438081931bb6 0x1f7436287b10e26 0xcec19e83550d5e) (w 0x22cc45b82c91b1e 0x16b42f188671156 0x20fa054c0050002 0x31ac14e80091562)) (q (w 0x145c1b68cef001a 0xcc2070c00519d2 0x1c74158827506fa 0x2c2443f88ff0eee) (w 0x33bc1aa86af1616 0x37bc28b80e10066 0x141938ce905d6 0x342c3428dea81c3))))))) (q (q (q (q (q (q (w 0x4b67378e8105a6 0x8b4002800101c2 0x1c141c840e180d2 0x1fb46f6824b10d2) (w 0x65c0f9814102ea 0x89c45482a515aa 0x6f209cc02d039a 0x1c8c14b834d0422)) (q (w 0xe7419d833d00f6 0x1f7438e86d31412 0xbac10585e30d5e 0xa3c2d683270272) (w 0x28c00080e100d2 0x4034822d025a 0x12e43714069800a 0x7e445a879708fa))) (q (q (w 0x27546c782f08147 0xdbc03480050146 0x2bec71180a88147 0x22dc19e8d8f06f2) (w 0x178c43388ab1166 0x2a600280010b5a 0x1f3c635831d103d 0x46c1b68cef067e)) (q (w 0x1f7405c86d31412 0x28c05482eb0d5e 0x1400085ad0bc6 0x174436a400580d2) (w 0x160348001000a 0xd2445a80390669 0x42d685e3017a 0x352002c00500d2)))) (q (q (q (w 0x363c19e842706ce 0x221c483891b1292 0x11b2034c3550f62 0x21fc16182c50676) (w 0xdb46778b0b083a 0x1ddc3e8848300d2 0x16b42f18df506aa 0xc9c00080051642)) (q (w 0x51c0598c8e80d3 0x165403482a109ca 0x66a034c0050002 0x2ea051c411030e) (w 0xefc2eb88c5044e 0x124c0518c050816 0x2572051c5951642 0x12a418183b9045a))) (q (q (w 0x2a62ca879f0976 0x2a4003800b0429 0x28c1cc40a98b2a 0x2c84034802d0152) (w 0x1a600283270002 0x1654034801b0339 0x2362000c001000a 0x2432002c8f50ffe)) (q (w 0xcfc40e4069860a 0x2a619f881a8147 0x2ce430836d101d 0x3c540ee88b50ff5) (w 0xbb465e40b990b6 0xa4c06c81490df2 0x2b0c19d8a9f12c2 0x22c4459823d0b96))))) (q (q (q (q (w 0x22ac4578b7911ba 0xd54395832710ce 0x28243e586af0e26 0x6ca05dc0010fba) (w 0xc9c489881d04be 0x2ec50482eb052e 0x2f619f80010fba 0xbac51b839b1b75)) (q (w 0x116c7418a0a81ab 0x64c10f823b0c06 0x2764164833d12c2 0xd9c1b480d5121a) (w 0x33cc51b820f06ca 0xbac14b80bd04ee 0xd543d883270176 0x1f7450486af0e26))) (q (q (w 0xc4c52740bb8d16 0x258426581490cb2 0x287c2e581190222 0x22c44598105047a) (w 0x22ac4578b7911ba 0x1f2c3578713064e 0x2f600087dd1412 0x1b4c38e80151225)) (q (w 0x43ee8a090d5e 0x2ec10580bd0d16 0x38613b8820802b 0x2ec10580bd002a) (w 0x1d942238a9e802b 0x22cc45b823d143e 0x1c4c4578b791162 0x28c43ee87cb0d5e)))) (q (q (q (w 0x2ee00a80010cbe 0x5400082e51225 0x35401f40bd8176 0x82a01fc2eb04ee) (w 0x2f41b6823d05ee 0xfc43d89171216 0x5405d82eb052e 0x1c4c38e86d31412)) (q (w 0x5600086af0fba 0x3405dc89f10a5 0x3442e40bd86aa 0x1b448b40bd817a) (w 0xbac14b808719de 0x244a043c7dd1412 0x2f2082c91b026a 0x844107411b85c6))) (q (q (w 0x392c03681d4825b 0x363c19f833b06d2 0xbac14b868b067a 0x1c2036c7dd1412) (w 0x1bc41b383691c76 0x1564639815f02b6 0x35f442e8cf3146e 0xbac03689130566)) (q (w 0x1c742d6868b0236 0x2f400a87dd1412 0x43578713025a 0x1c6209884a80db) (w 0xa7414b80870209 0x4b4036807105d6 0x1f7450486af0e26 0x13e4454406d8002)))))) (q (q (q (q (q (w 0xde40c940878906 0x21c40641058c0a 0x7c5384087867e 0x454489401f8a86) (w 0x1f7450482eb052e 0x4563578713025a 0x7ec069809d0d49 0x64c11d80490c06)) (q (w 0xcf44b0895f0d8a 0xa5c1aa87b10592 0x1c4c09687dd1412 0xd9467982770d5e) (w 0xbac51b836906ce 0x26842558ed08093 0x100c0958508813b 0x24019809d11c6))) (q (q (w 0x20fc04d86250ffa 0x52c1b2836b0092 0x45413b8cf3146e 0x1abc38985ad064e) (w 0x1a2c17588f90eda 0x11445b781208137 0x7c576820511c6 0x1241b2836b107e)) (q (w 0x26c08a8277146e 0x1d3c00a85ad0d16 0xbac036800111f2 0x33bc48b401f810e) (w 0x227c6fa40499226 0x9dc58483551236 0x21c00f804905d6 0x13e4411406d8002)))) (q (q (q (w 0x2c2419f806d0137 0xbac00f804904ee 0x12aa00fc001010e 0x3b440d884bd01e2) (w 0x3b440d140498a9e 0xa24255809700ce 0x38cc132830b19ea 0xee42ae80771cd6)) (q (w 0x2b546f68197005a 0x229a033c1cd054a 0x22c40a581750076 0xec03386be8077) (w 0x2b540cb81f30fda 0x23e43b682a51152 0x1c8201dc0010416 0x229c11085410216))) (q (q (w 0x22c4459803b09c6 0x23e43b0874f064e 0x1a2c00f820b039a 0x384008403b8002) (w 0x4c40c140678002 0x82c3ee8a0911c2 0x73403384e301c2 0x1abc38e82eb00f6)) (q (w 0x4b401d820b0002 0x1abc38980150b5a 0x1efc4544015803e 0x22cc00080150592) (w 0x7343cb83488077 0x2454228803b00db 0x1ec445888b3116e 0x400a801f06aa))))) (q (q (q (q (w 0x54033801e802b 0x19e27c881c8077 0xec0008097867e 0x5600a801f01c2) (w 0x26f40e78319131d 0x7e00a8001064e 0x180c4bb8e0710ad 0xee56186cf0e62)) (q (w 0x29b429086030efd 0xee01d836515b6 0xcec1bc87b10325 0x34e1648d8f06aa) (w 0x2d5400f89271d61 0xb242cb88af047a 0x445888a91166 0x2b6c07f8ece81e3))) (q (q (w 0x3fe33a8c2d1b7e 0x22a40cb80f10f7e 0xb240438001002a 0x179422540f19166) (w 0x1894168808908c2 0x1b423987ed0113 0x23e43d887130e9e 0x5433d83550d5e)) (q (w 0x21c45980011162 0x1144036410b81e2 0x3c408588b70f6a 0x22c445980870592) (w 0xc9c07a40878002 0x214c01d885c81e3 0xec3be883481eb 0x42e6c7836506d6)))) (q (q (q (w 0x215c663852114f5 0xd6430188e307fa 0x23c46be8d3318ea 0x197c518810b1226) (w 0x5404380f101ea 0x3c6000801f0b16 0xb843e0832916a9 0x29b41b28e650426)) (q (w 0x28c469986030842 0x1abc32f83590da6 0x162c078801104ee 0x54000868b003e) (w 0x17c47a401f810e 0x794019405f91e2 0x2d401940f1855e 0xca407482be816b))) (q (q (w 0x2c2438982e105d2 0x28e447f887f0d5e 0x1ad448d89131afa 0x37d4000801f010e) (w 0xe7429d40e9803e 0x8ec3c7808f0c0e 0x25244b0807f046e 0x4413b89071236)) (q (w 0x1c4c36983550f62 0x4043801f0d5e 0xe8c51c410b81d2 0x21c008810b022b) (w 0x4402f80e90002 0x21c000801f01d2 0x207c4038266803f 0xdb419f841d103a))))))))) (q (q (q (q (q (q (q (q (w 0x31aa02fc3550fa2 0x131456d820906ca 0x541b7867b09ea 0x26a074c001003e) (w 0x7c0438cef067e 0x13e402f409b81d2 0x54043809b1236 0x17e0748001003e)) (q (w 0x2fd427a86030bbd 0x5433a86b708a2 0x7c1aa87b1039a 0x2dbc487409b80be) (w 0x11cc35b40e99476 0x433d809b01d2 0x73400f8087002a 0x28e4051401580be))) (q (q (w 0xb2419f84f91046 0x400a801f010e 0x207c1d088e28137 0x22d441f81e3190a) (w 0x246c4898a391476 0x5435786d30136 0x4043801f00be 0xca44418a16802b)) (q (w 0x119c51b8c6105d2 0x7e19d86af0e26 0x28dc69982df09b9 0x1a9c35183650c06) (w 0x392401c880c80bf 0x150201cc55909e2 0xe441681e303ce 0x12bc46a40398d16)))) (q (q (q (w 0x73c18c8e250796 0x2dcc2e74087937a 0x9c416189508137 0x18bc5bc814c8147) (w 0x22ac433868b002a 0x28c3ee8a090f96 0x22c445786af0e26 0x15ac71240e98002)) (q (w 0x165c07489bd039e 0x295a085c001064e 0x16fc31086bf095e 0xeaa08dc5d11ba6) (w 0x3ac08d41218d22 0x22a408580eb8ba2 0x42e00a8001064e 0x35402b81b31039))) (q (q (w 0x1c743898327047a 0x32fc29140578d5e 0x31cc1b4823b10ee 0x31fc51b815b02be) (w 0x1c4c02b890b04ee 0x197c51886af0e3a 0x1f7450482eb052e 0x7ec1cd872280af)) (q (w 0xcc08c8d8d027e 0x21ec40e8a3309da 0xc9c11e80d50662 0x1abc369871d0e26) (w 0x1f7450482eb052e 0x27446f40d5867e 0x72c22d8127023a 0x2d540fa8081002e))))) (q (q (q (q (w 0xe6c4ec821f12be 0x28dc0a5836506d2 0x21dc40d827718fe 0x15c1e380d51216) (w 0xa5c19d833f067a 0x1a2c317800105d6 0x2824357871300d6 0x21c00a810b0fba)) (q (w 0x3ac00083270b2e 0x5e00a8001064e 0xc9c02bc5930235 0x28da043c0150002) (w 0x354485829906d6 0x407482eb067e 0x73a04ec017002a 0x2740cf89bd1c4a))) (q (q (w 0x5c00083270b2e 0x2745878580813b 0x53200bc015002e 0x2de4457809d8146) (w 0x5431788671156 0x1c4c00080110d16 0x1f7450487cb0d5e 0x400880e1002e)) (q (w 0xadc32040e1802e 0x52c10880e70662 0xe8c1ce8b7d069a 0x2824465803905d6) (w 0x1f74389871d0da6 0xb400083270d5e 0x54070851f0596 0x2ff201cc017039a)))) (q (q (q (w 0x73c25b8e2512ea 0x165c01c8ab5137a 0x5c0168001064e 0x2ec201cc087002f) (w 0x29da043c3b3115a 0x5400b85d10072 0xe619e8672802f 0x22bc11e80a30676)) (q (w 0x219c45588b116f2 0x1abc38980150c5e 0x38600087dd0f96 0x38401f80d51215) (w 0x39e0fc862881ab 0x5c357871301a9 0x36340fd40d58002 0xdb411e8a330e46))) (q (q (w 0xfc43d89171216 0x384175829700f6 0x1b4c50480d50416 0x1abc3ee87130e3a) (w 0x8ca01fc001002e 0x1ddc27b407b88a2 0x28c19d833d0d96 0x22bc45886af0e26)) (q (w 0x22a443388ab116e 0x13e4000801706aa 0x21206ac33f101a 0x5c19388f501e2) (w 0x5401f80010b2e 0x133c0b38032810b 0x165c1938019055e 0xdb40e8814b007e)))))) (q (q (q (q (q (w 0x6604280d50002 0x1ebc42882af0169 0x2184429885910aa 0xfc2cb83270032) (w 0x210a00cc001002e 0xca042c1f709e2 0xc9c1e882af015e 0xcfc01f8597002a)) (q (w 0x20ca057c0d50002 0x7440b180af07a6 0x128c042836d067e 0x21606a8017002a) (w 0x64042833f03a9 0x28dc109801e8033 0xabc1c58032803f 0x1c7401f8597064e))) (q (q (w 0x35411e8907110e 0x244438786af0e26 0x21600080171d62 0x8cc44187a70849) (w 0x240198d8d04d6 0x2144738c6d1086 0x28c38782c71002 0x3ac44888dbb047a)) (q (w 0x18bc1938917110e 0x28c4357871d0e26 0x35400080170cbe 0x9fa004c0150032) (w 0x8f464d837d0132 0x21ec477890b0d96 0x1d84357871d0eee 0x1f441b6841d11f2)))) (q (q (q (w 0xcec58582c50586 0xabc019801f06aa 0x107401f8597064e 0xd5400487d106da) (w 0x238204cc0d50002 0x26400f88ef0f5e 0x1f44004836d083a 0x2606a800106aa)) (q (w 0x39c4738c6d1085 0x5c00a8eb1010a 0x2400c80d50002 0xcfc00f80668033) (w 0x2400c836d083a 0x41aa87d101aa 0xef460d851a8013 0x661d381751032))) (q (q (w 0xea442380cf02d1 0x644538527080e 0xf5404780930b8e 0x7cc0f587ed0bce) (w 0x22a4152819703c2 0x5443388af116e 0x23e43b6803f0b2e 0x82c00b87dd0f96)) (q (w 0x6600480010022 0x45448883a31b75 0x1c4c0088019003f 0x2400080170d5e) (w 0x1b403d88a68033 0xfe10588b1115e 0x1f401f801f012d 0x5c3578713002a))))) (q (q (q (q (w 0x240e680190002 0x229c5b283988013 0x196c55887af105a 0x22a46f58be7115a) (w 0x3c0c2c985d1116e 0xc9c0048017002a 0x2aa469940198002 0x119c48b888706d2)) (q (w 0x106c6db82c11616 0x37ac5f38677077e 0x28c400c833b067a 0x164c2c5862f0cbe) (w 0x2400b80151e06 0x19c200cc001064e 0x7cc2c287ed1602 0x3c0c2c985d11152))) (q (q (w 0xc9c0048017002a 0xba00fc0190002 0x23d446981f108de 0x2bc469682c11472) (w 0x28c400f8d330c06 0x162c00c80110cbe 0x5c00a83271e06 0x208a00cc0090002)) (q (w 0x13e419f880d1616 0x5c5078cfd0582 0x5400485d10002 0x71c1f4401f8032) (w 0x734016891915c2 0x42e88019003e 0x600a8009002e 0x48a004cdd71005)))) (q (q (q (w 0x1abc6c7871306ce 0xc5408240158592 0x30b41318436802f 0x19d43be86bf09f6) (w 0x7e1b683ec8033 0xbe1cb800100a5 0x334201fc03b1141 0x25ec05e83970002)) (q (w 0x363a033c001017a 0x222c053882b06d6 0x1b60338001113a 0x2cc101806500cd) (w 0x28ec66c80710d2e 0x26742cc8067116a 0x1961aa872b0fbe 0x10c41b584091049))) (q (q (w 0x1c403dc2c91b1e 0x267403282b3025a 0xa72032c7df13f2 0x31ac34b83650efa) (w 0x19c45a8a3b19b2 0x1ec159408580e2 0x26740968071010a 0x19603287df13f2)) (q (w 0x1ee0388a3b08f1 0x1ec45a831103bd 0x196032807100ce 0x233437385af1421) (w 0x209445a8cd90fd2 0x21741648d8f06d6 0x1d34038806510b2 0x19c3ef89f9133a))))))) (q (q (q (q (q (q (w 0x11ca032c06d072e 0x363c4ea86b709de 0x81c401407b916a 0xaf466c88b500f6) (w 0x1f7c4ce834304aa 0x1024018407b8592 0x9dc1a3807b1c96 0x541b3836b06d2)) (q (w 0x4b46c78b0b0862 0x19c00082c900e2 0x26744fc80650b5a 0xe5c3ee8a090fbe) (w 0x22d458e401580da 0x1abc42e8c230566 0x19c0368015072e 0x369404a8008802b))) (q (q (w 0x13d429f82088013 0xdac5ae406589de 0x29c3f5882b1b32 0x26ca033c0011116) (w 0xb72036c2611556 0x1bb42218f0b08fe 0x82c47c87610792 0xc2418d80b080e3)) (q (w 0x1b403880fd0672 0x2ddc0e68a2100ba 0x166400080270352 0x5f4622405d87e6) (w 0x278c3198f0b07fa 0x1bc02e8f0f04ee 0xa945bb802d07e6 0x1760d487df1452)))) (q (q (q (w 0x20dc4d98ecf18f5 0x1dc0148245148a 0xc2427d86bf0672 0x17409480371cc2) (w 0x9c4688b77039a 0x312a02ec001002a 0xce42f0802505ea 0x13ec130803d077e)) (q (w 0x2c08f84f31d92 0x23445bb805d000e 0x960008015004e 0x1766d88aeb10a5) (w 0x36d478789830bf5 0xaf413682770b16 0xf2415289610b6e 0x214a036c2c90416))) (q (q (w 0x52c38a8b87000a 0xb7c5848abb056e 0x1741fe865f1312 0x161b687df0e9a) (w 0x1c619c80fd080d 0x82c0f480050d85 0x1f4a002cb7711a2 0x36d458483650efa)) (q (w 0x3c3c03f8277146e 0x8d403882df000a 0xb2402e83fd00da 0x26743a68791004a) (w 0xa940d487df13f2 0x54013820b16ee 0x22d46ff40058002 0x1600a8005004b))))) (q (q (q (q (w 0x5402ec33312c5 0xce42c58c2080db 0x16c234407b99fe 0x186c5038dcd106e) (w 0x9b44a58d410c3e 0x1ec11a824712c2 0x103c0c28f0b0912 0xb40e684f3077e)) (q (w 0x1f7450487df133a 0x401384fb0416 0x1bc4688741000a 0x16e036801516ee) (w 0x71478584110fb1 0x180c22e878110a6 0xb242e38635063e 0x3f419b8cff0b86))) (q (q (w 0x1ec45bb83f300b6 0x23e436882a506aa 0x401384fb07b6 0x23440368741000a) (w 0x3c2a02dc015005a 0x1ec07184890722 0x82c5bb802d0672 0x23440008027023e)) (q (w 0x2b643a28cd280df 0x1a24116861f0546 0x35042dd8dcd0186 0x8d44b0826d0bfe) (w 0x13cc1df807700de 0x73402d800b0142 0x28243ef899d16ee 0x1d0400284fb0fba)))) (q (q (q (w 0x2e00a88d100da 0xdc19c8e610611 0x73400382490252 0x1712003c001004e) (w 0x3c3c2c98277090a 0x13ec00383db0016 0x1401687df133a 0x1d041528b7700da)) (q (w 0x35a003c01511a2 0x16a43e186bb0506 0x165400d85ff158a 0x401381cd00aa) (w 0x170c2e3892a8017 0x1c4c3d88961046a 0x9dc36187a50f36 0x6e00a82a51e1e))) (q (q (w 0x3c2c4cb818507e5 0x6c6e489a70b16 0x4013802d07b6 0x3c3c36182a516ee) (w 0x1b4c1a94055802a 0x1c3431a814b0f76 0x26cc05f87ab0582 0x734567802b0b8e)) (q (w 0x2ddc03b82a5005a 0x4a419c82df006e 0x4013824911a2 0x1a242dc801a8057) (w 0xa942c582ad1a66 0x1b0c3a08f0f0c0a 0x1a1c43c401b802a 0x4a400d8acf0056)))))) (q (q (q (q (q (w 0x9dc30280550492 0xefc03b800b1e1e 0x6436184fb09e6 0x23445bb82a5000e) (w 0x140008027005a 0x9403680150e82 0x31a002c01500da 0x1600a80050002)) (q (w 0x32003c72510a5 0x1394006400b89f2 0x1a5c45a82e6802b 0x1b4404a80091b4a) (w 0x23e4368848f11f2 0x5411c800d0016 0x28dc1878aa88013 0x36bc2f785230802))) (q (q (w 0x216c4ee8cbb04ee 0x1a2c1e38043051e 0x211442580050c5e 0x197c518885910aa) (w 0x2e2cc87df0f22 0x3658582c308e1 0x34430800b0241 0x212c47c834312ee)) (q (w 0x244428855108a 0x13940048853000a 0x5654a86be801b 0xbf400cc27b05dd) (w 0x277407c801b946e 0x11c4402801510b6 0x2c2c42882c3058a 0x2c43087af06da)))) (q (q (q (w 0x2154422884b0b32 0x197c51883550eee 0x3411c885919f2 0x151c30940158012) (w 0xb4c29080791e32 0x30043118a61026e 0x212c00283c7045a 0x940bc8860804b)) (q (w 0x21542b487e9002a 0x271411c8cf910b2 0x343ef874d0cbe 0x2a542c040158012) (w 0x216c4ee801a804b 0x193c1a08851004a 0x22d43928825100a 0x2c2c66282c30fd2))) (q (q (w 0x1664005886106da 0x33e442c88551096 0xd543e8872b0472 0x28c44e286af0da6) (w 0x54429800d0cbe 0x4941e3400b8012 0xd045ff85b68037 0xb0c16282770562)) (q (w 0x1c94585801f100a 0x2c00d866910c2 0x1f7c3c8801510a6 0x2164006823919f2) (w 0x24425884510aa 0x39ba005c0050002 0x14006c3c714c2 0x540238860802b))))) (q (q (q (q (w 0x24425800b000a 0x2c640998850802b 0x11dc40c8853097e 0x2d743f48d291516) (w 0x9dc006886106da 0x540188a01148e 0x1400580091096 0xb045cc85b08013)) (q (w 0x3c3c03f858d1a66 0x12005c2a5000a 0x1f8478540158376 0x3744228800b002a) (w 0x166446881a90792 0x197c51888f90e9e 0x1abc38987df0f22 0x2e00480950416))) (q (q (w 0x14842a28bef07ad 0x2c48c88b500fa 0x82c0e680050d66 0x4dc1e3400b8012) (w 0x23442cc80148037 0xb40b840158012 0x147400c8a36804b 0x3c3c4ee82fd01f2)) (q (w 0x21841b68025002a 0x145bb89630036 0x33e442c88551096 0x82c005865f1462) (w 0x2e00482cb0012 0x173407b8077036d 0x13ec62588e50d7e 0x240e688d116ee)))) (q (q (q (w 0x1400580210ba2 0xb477f85930daa 0x1400585d10012 0x560078bfa8017) (w 0x339c64780f31765 0xdc050401988de 0x3c2c3bc80c30dd2 0x3c3c03f84030582)) (q (w 0x2546d883fd0032 0x1f7c389874d0f22 0x82c0d483c90d5e 0x11bc03b83b3054a) (w 0x381431488d10d7e 0x174002800b039a 0x2b5c48240198012 0x359200dca47035a))) (q (q (w 0x185c57a8bb301e6 0x1e441e484f30d7e 0x234400d81a90fbe 0x38143148001004e) (w 0x140e6805d0016 0x6aa012c0090416 0xfcc69480230052 0x265c563807117a6)) (q (w 0x9c10581850a9a 0x381403b83b30002 0x8e02e800508de 0x3c2c393852b05e5) (w 0x52c16f80d10046 0x3c3c2cb8b11146e 0xd541b687d1004a 0x6c0d4801910a6)))))))) (q (q (q (w 0x13cc1d980150d86 0x18a446882a50d7e 0x9c02e800b1c0a 0x400481cd0416) (w 0x2e0178009800a 0x5645083c90641 0x660008c191121 0x18340c680151131)) (q (w 0x18c11c84ff004e 0x56002800b0002 0x228433a854f00bd 0x22543ef801f1452) (w 0x5444d8d99004e 0x4449888b0016 0x1b6c51785608037 0x1ebc450861503de))) (q (w 0x1400080270c5e 0x7e00088910016 0x26f45368319039d 0xd6445086030b16) (w 0x9c00587af14b2 0x3664000889b0806 0x224c00d8891003e 0x1b8002)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1805962143481282566),(2,1966266),(3,711652863495634974),(4,1523870),(5,1523827),(6,1139543212379324446),(7,9335137991967364071457),(8,128657893703713),(9,1139539913106628722),(10,1058466321439047777),(11,911161652015348941385139355682),(12,8043618185730123366429),(13,123157786050717),(16,1139543212379218035),(19,12214255649),(22,1761313),(25,14362787926),(26,123158993813537),(28,59485224696296469153621115415109615650),(29,1139473385471615008),(31,55010700098468393855139872),(32,1139543212648308850),(34,9298244504365607141406),(36,5131991912145547659635698408038515),(38,2515303549404408924402198767779874),(41,12214755382),(43,9335137997465593495667),(44,4169414539314941124622),(48,132506655055921),(49,986406528108871734),(50,123709756268689),(51,8634089638679024893984),(52,8855491124144945102947),(53,139104395567159),(57,128108608520396),(58,596753294007457792766359249038),(65,2170458015767001518921044707213329),(67,1139544862318461133),(68,13578308006559611707409),(70,72846451646451575701053555),(77,277330306792363168098576302114),(78,4126125196258468209495277348782905516739715106),(79,12987070831177098764368),(81,1360145918250639405),(82,1360131620237221905),(84,126454038577207),(85,31738066224962816010682402),(86,563003285842821152),(91,916177787546131378791088799762),(92,1053966018466889761),(93,15201126009922203680798),(96,4206335084793312657414),(105,37783101313562658608529440),(108,517972787932028935),(109,58830448975883),(110,226505905635360),(114,100057772974106),(115,132506251944093),(118,569507429509121542460664840206),(119,112160789479448),(122,76473413536673861485199390),(125,108210298300753607003660310),(127,1139537709854769210),(129,63228026216470),(132,284758551490908695319070179334),(135,262474420308425724203454652439),(141,1139543212379881654),(144,139104395911282),(150,20268843043),(151,594280737921218397416102019094),(157,131955824656408),(163,127008761364649),(164,32342455257716895141478406),(167,9298244509318174343339),(168,76171182081803192493146142),(169,127006882013353),(171,1080987066474692638),(180,143611321533501596293037899782),(182,222846737750257574251306500102),(184,8486484176283508826142),(185,131956429209654),(187,4612167956919937654801),(188,37783138171019262377377824),(189,67707963308071667656384545),(192,1823976541990764550),(197,1841990940500246534),(199,202317723697256),(200,1013430323286081569),(204,123705662570529),(210,465521978768795551508016021619),(211,183632065593358),(212,1035951070201561121),(214,8892371070160420970641),(217,12215066710),(218,132506923622514),(224,1288047087694594062),(225,2213825479221526577166),(235,1747451636638908488),(237,120410617364633),(239,2147737626),(246,8855148803293459177502),(253,1751918947952836614),(255,131955825270896),(261,704545),(262,15975330754185635553294),(268,94018043199622),(269,1625818158386462726),(273,1135039612751601713),(274,103367400792108542871396383),(279,139103053217825),(280,9335137989766931775669),(293,100066833784966),(294,111834161457776018038775858),(299,1139534415615213601),(302,20267163662),(318,10994736881380184383498),(325,128654404575370),(335,1085487363003785247),(336,1058472921126355058),(341,1139539913039093874),(348,8670960626971792859293),(357,15100788769),(358,123157517369440),(359,10551929453568162258958),(365,72543223819644666194804872),(381,100058779615263),(382,517972787932479526),(383,14942272545964605792262),(384,102816350888050),(387,819754100241612915),(395,309519468376650186454355689504),(399,62129386946608),(405,31133529438102815655477258),(421,9298167939323515895838),(423,1085496718383063185),(424,1085496713081397353),(426,413),(428,58830449360938),(429,1139539913509093490),(440,8782565638935489725668479438503968),(441,50180385232885341968700090921890496518),(442,7139717695721933646154166979084294),(450,563012083009683516),(456,581898015048859899945064489075),(466,36390151940858402927818110337867309083),(467,124259512524914),(472,10994750418568285085706),(475,626470202142698595616620208144),(479,14228750536),(481,1823976542863245327),(483,1139543208419901470),(490,1612345848116207671),(494,4612194984015663161376),(500,1044962122311319761),(501,139103321661585),(507,2028377149487147582856308617043978),(511,14351814606019314769930),(516,508961735756218399),(536,202317723639856),(542,508960086354550806),(563,4026925088),(565,130869909538289826031460366),(568,7139717695721933691194562373222425),(576,32156760415885819592554069687225327770176944455686),(589,1008868445380673567),(599,1761484),(600,1085496717980836020),(611,14430077081),(614,188022327492678),(617,1540278906820018198),(632,132506251927705),(635,15054128499942016950304),(640,450378656582459409),(648,1099007516862759026),(649,1810641),(663,309515236545922659105659748386),(664,8892366527523834789912),(676,8302021209459227050017),(696,1013409981917290519),(698,66196141802114400741752854),(699,594280736224072889046363529242),(700,2147737622),(706,15570739314),(708,132505581265041),(711,194620672491619),(712,194621209395299),(713,15705333875),(714,129208120270962),(715,15705358563),(716,15436898419),(722,9335137993614417010803),(735,1044962122311057585),(755,481941790816395278),(761,1058466323184050376),(767,129207784546474),(788,132506251952285),(802,1139540462795325640),(811,123323641973908741550309414),(815,416),(816,124808731189362),(817,517972787999858726),(824,76171219020334484220420210),(825,59485224696296469153607600217912557602),(826,16980549746),(827,16443416690),(833,517973337956999210),(844,1711436585126035516),(845,9335137989217914257522),(854,139104597410001),(855,432),(857,1085454381278830623),(858,7584096288),(860,96723363439837994205577246),(862,11437499269896189689875),(863,1671321),(865,1135030262003892257),(866,14315123789751604543522),(870,3449143),(872,3514655),(879,1035914782559182865),(889,10402136095),(893,3187043),(896,3186987),(902,986403230916870298),(903,56628540162062),(905,3547439),(909,30238918754318),(914,1013396787845799966),(916,711649014735487006),(921,3547457),(922,1013396788046209054),(924,3318099),(925,391843406298734606),(928,131951999451169),(934,3481935),(935,3514703),(941,563012631691485213),(942,3449175),(944,3514711),(946,13356005721448725102666),(948,14315231909132372639788),(951,17594266599438),(952,986406526230118514),(965,2941249),(967,202317723697249),(968,3481959),(971,123709018079389),(981,7564079388915934544008),(986,563012083009585200),(990,3416435),(993,98967590625448),(997,3449191),(998,1139543212648169641),(1006,420),(1007,424),(1011,1771058585456223633422),(1016,1035907085977788447),(1036,132505379938449),(1047,56630687907854),(1048,1139535512979595432),(1051,98967590600871),(1067,139104060407922),(1089,213857293451279),(1090,118208103432216),(1095,9335070435771178877042),(1099,1013430325232271517),(1103,226506979418144),(1106,30238717501465),(1110,132506722214088),(1114,15100780689),(1121,1139543212648317146),(1122,8671014676762847412338),(1125,1666451723256750181),(1126,111230030553349177599197214),(1128,123155906756641),(1148,428),(1162,1657393389933256784),(1166,111230473644551602149589088),(1168,1504264404458881094),(1171,563012083009724464),(1175,4612194984015327363104),(1177,2941215),(1179,986399381619105906),(1187,6510215200),(1192,1360143716006101034),(1198,76171182131347190468673708),(1200,166033839439910),(1201,123155906691105),(1209,9298167939323516395550),(1211,3514721),(1212,247617327665756847825800650775),(1216,1035927979517337616),(1218,436899745416740896),(1221,5369282591),(1222,126454441230351),(1223,1139542662825083061),(1229,1085491219281461263),(1230,3481903),(1233,157232243359766),(1239,56628540211214),(1244,3416445),(1246,139103388975218),(1250,3416411),(1256,100956448816204169169207310),(1262,8633787858466026315806),(1266,963870386419859479),(1267,124257364779122),(1280,1058472916629209118),(1284,3449203),(1286,9335151504415446753448),(1293,111829881547431942942285874),(1295,1612345298024710199),(1300,3481963),(1303,8597002492448422625334),(1304,3416427),(1309,16107307057),(1318,120410617782426),(1327,123709823721632),(1330,14362927238),(1331,8671014676764995158130),(1332,1139539913039519898),(1334,139104060145778),(1353,100956448811631300309286926),(1370,139103389237362),(1371,72846303590546747498659872),(1372,1612345298024849463),(1381,119861130453138),(1389,139102986403954),(1400,132506990731472),(1424,1139539913844637810),(1426,3874208114831176294440),(1432,436896997509955606),(1433,1139543212648267957),(1442,1058458625931436205),(1449,1540414696841625607),(1450,3221569574),(1459,168229171781655),(1460,517972787932618807),(1462,1085496717980950733),(1467,123155906789409),(1472,139104060137653),(1479,8043600154838469697559),(1483,1135039612953428137),(1488,128654740119690),(1490,8634058098082430205982),(1498,12618090908207934595091),(1509,1139544860908806325),(1510,139102986395829),(1515,97318256050320),(1516,129758144053347),(1527,517964540790104090),(1530,202317723697232),(1534,9335070434673949311090),(1543,13651153627726985224245),(1553,131951999451151),(1558,16376455337),(1559,1540294300586926102),(1563,17044175241230),(1566,100066161770511),(1570,8080637785666051260531),(1574,1292595222442418224),(1575,27808651491857247890653210),(1584,1747451634491203618),(1586,1837530227665338408),(1587,1819509228529131554),(1588,819754099772031030),(1598,15638102220),(1607,1058470170803372146),(1608,8486322015906839584791),(1615,1139527816330846322),(1628,11031603344631304355874),(1632,1139543212648112304),(1638,1035951071812124711),(1644,10604380175),(1660,1035914781552861214),(1661,810742502202261534),(1667,1139539913509134509),(1668,8855491084563197567006),(1676,8634112154473641828406),(1678,12618608874397790560338),(1684,8892141388778314014750),(1686,132506990731440),(1690,9298140884736309698590),(1693,1080963972637270070),(1695,3800421136335905357838),(1696,129206643695786),(1697,157232310509590),(1698,711652309847171095),(1702,53330273763357),(1704,13691691161),(1710,1080990366620844071),(1715,9298240006267967209642),(1718,1080987066475348001),(1719,124806650757288),(1722,1085496717980688557),(1725,34563579159943353538542336342077063198),(1735,7583793184),(1740,1053944579600334891),(1754,123155906297871),(1767,1035914785915191329),(1773,91284894117785883143143462),(1788,1085496717511073962),(1794,10604478497),(1796,9298240006267967348906),(1810,139102986346675),(1815,1771076599854733115406),(1822,108816532138533191453835302),(1828,1085491220019667089),(1829,503638508409663170661393010583121042931746),(1835,9297978721614216740896),(1852,1598832846787977250),(1868,13208386729564038815799),(1873,1080990361923018823),(1881,1080950778497736734),(1892,5792966772361025167496),(1897,1035914782559707169),(1899,203417369329699),(1905,104580717184511244448808986),(1907,3874275662226906251298),(1916,990912328303599755),(1919,132506655146198),(1921,9298244509318174752950),(1925,1008926173902356513),(1927,1053965468711075873),(1932,72846451538343741617324062),(1936,132506990543017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xdac35783711a99 0x222c00580151b32 0x20ac4498027112a 0x6200ac0010036) (w 0x20ac00a8893004e 0x119a00ac0010036 0x9c03287eb058e 0x54073882b06d6)) (q (w 0x444580050012 0x1043ad88a08033 0x39c415888b0016 0x22440028009002a) (w 0x313a005c0010032 0x19c6cc8e490a42 0x564005889b0806 0x20ac1b580191122))) (q (q (w 0x222c013801501ce 0x600480050002 0x2002cacb1569 0xd14000c009072e) (w 0x2e1c080008013 0x200ac2810001 0x5fc0004019850a 0x7e1b180008037)) (q (w 0x9f2011c3870001 0xe4c00040258012 0xae1ca80008053 0x2017c35d0001) (w 0xd84000403186be 0x10e1ab80008083 0x2023c3010001 0x24dc00040558706)))) (q (q (q (w 0x1765e6800080b7 0x2d9a02fc9e70001 0x2e0400040658012 0x1b60048dda80cf) (w 0x5b2037cb450001 0x240b440718012 0x1ee77c800080f3 0x203ec0090105)) (q (w 0x20c4000407f82f6 0x21668380008107 0x204bcd750001 0x28340004099912e) (w 0x29e00483b08143 0x2057c2b90001 0x2f2c00040b183fe 0x60d280008167))) (q (q (w 0x43a05ac0090749 0x2407f40bd8012 0x33c68c86588013 0x2282061c10d019a) (w 0x2b669d8891015a 0x1faa04cc0990321 0x25444c640c782ee 0x702066c2c90576)) (q (w 0x26ba05ec76f017a 0x3241b940d1812a 0x9b415b80d58002 0x38616482fa81af) (w 0x1b61498cb900d9 0x212411e8951067a 0x4b42f180e110b2 0x363c18a87df133a))))) (q (q (q (q (w 0xd543d882c90862 0x9b406c80d481c7 0x8f44a889af067a 0x38442c884910b6) (w 0xd9418a843101c6 0x26746c782c9025a 0x3561aa87df0f62 0x29a042c08519f5)) (q (w 0x2f2053c2951972 0x23e436880e19846 0x243444e885d10fe 0x272071c5e301aa) (w 0x1f7c3de899d0f22 0x38c03489130cbe 0x21fc47f889d121a 0x33204ec68b01aa))) (q (q (w 0x35c066c7df133a 0xd9419d80590122 0x363c096833d0862 0x26741aa87b10592) (w 0x30f402c40d58fbe 0x38e431889501af 0x1c0401240d581aa 0xddc362804b01cf)) (q (w 0xcf44b082bd06f2 0x218411e82c91b1e 0x211442a88591092 0x178c3ef899d01aa) (w 0x242c00b891081ab 0x9b4064800081d3 0x3a411e895106e6 0x11ac1b2833b0122)))) (q (q (q (w 0x363c096833d0862 0xd543d886af0592 0x38e07187df133a 0xbf448a84410ec9) (w 0x216c430823d13ba 0x1ec407188591092 0x35432f83551462 0x21fc2f180e081ab)) (q (w 0x28c01c40e190ba 0x38401cc0691226 0x1b444ce87910676 0x24346ae88f90fbe) (w 0x35443f88ff113a 0x8941054069813a 0x3c2c0d488f90ec2 0xb45bb80230092))) (q (q (w 0x27616581cd11a2 0x401e80df1d91 0x25841368085003e 0x26743a08599013a) (w 0x8c46889630fbe 0xb2c0d4823d16ee 0x172c0844001804e 0x198c50d804d079e)) (q (w 0x3b5c000801105fa 0x8f44658f0b0912 0x23440d480230092 0x73434582cb16ee) (w 0x1d04013820b005a 0x7a000c65f0f7a 0x20ea008c26d1c12 0x8f44c08ccd116a)))))) (q (q (q (q (q (w 0x258416f8010809b 0x74c0ee804d0662 0x82c2cc811703c2 0x1b343ef899d004e) (w 0x1c3f440118fba 0x2fd434c80a50afa 0xcf40258805014e 0x258415e833f073a)) (q (w 0x218411e82c90676 0x44422885510b2 0x26e43a080270bc6 0x26741aa87b10cbe) (w 0x2e478740078fbe 0xcf417680910292 0xcec4b08331057a 0x74c0ee8431009a))) (q (q (w 0x82c08b82c903c2 0x26741aa87b1004e 0x463ee86cd0fbe 0x216c11e8cf905f9) (w 0x1c008804d90b2 0x1d04013820b0002 0x8c024400180d2 0x7341658b7711a2)) (q (w 0x2543874049805a 0x198c2cf814880d3 0x2f40618113058a 0x23e4368876f135e) (w 0x8443ee833b1412 0xbec1608cc0810b 0x185446183c70c8a 0x212048c0970962)))) (q (q (q (w 0x27611e8069012a 0x45c051c1b31035 0x274052c579114a 0x10840fd8768813b) (w 0xafc3418359047e 0x86a053c7df133a 0xac417e8e3d079a 0x36c16282c3014e)) (q (w 0x15e404a82fb0196 0x226468c889b03be 0x1a2c317809d10c6 0xf1a04ec7df0f22) (w 0x27442480a780d6 0x24600085990122 0x1a410880950179 0x1a647c86d10bc6))) (q (q (w 0x23e4368825d0179 0x9204ec7df133a 0x195a012c2bf009e 0x44c12d82790316) (w 0x1dbc4d7870f0186 0x8f42d987dd1412 0x28a05cc7df0f22 0x1b443b782cf020e)) (q (w 0x1a405240a391f2 0x180422881a6814b 0x1c3c160826d1e32 0x36d205ec859135e) (w 0x3c64228899b128e 0x1d3c05e8cd91a52 0x166400080a511f2 0x2742c680b8814b))))) (q (q (q (q (w 0x2543ef899d04ba 0x254051809d8c5e 0x96c138809a8173 0x192a04dc9af0e1e) (w 0xcc2f486030b12 0x336467c8d29088e 0x171c1f18c0f0136 0x21844ee8e99143e)) (q (w 0x211442a885910b6 0x1e445148a090172 0x18bc05287df0fba 0x120204dc0010122) (w 0x262c44983c5003a 0xb04324845108ee 0x1dbc0e080cb041a 0x25dc3a786d10d5e))) (q (q (w 0x225428087eb11f2 0x25c5178c3d10c6 0x1952052c8490c5e 0xa3c195866f00ca) (w 0x1c5c3ee8a09112a 0xe431823f0006 0x31a45cb82c108d5 0x3192032c89510c6)) (q (w 0x741f1825b0316 0x7617e8663057a 0x36c00e800300c9 0x18bc3b781c10186) (w 0x1b4435788a110c6 0x28243ef899d11f2 0x226c68c88990fba 0x212445080a5187a)))) (q (q (q (w 0x1664048809b1132 0xe8c4d740038002 0x74c0ec853080cb 0x25403240919da6) (w 0x40488065804e 0x11401a409b8006 0x25c1e384b1006b 0x216a022c1cd0b32)) (q (w 0x216402280a596d2 0xc10580270136 0x31f434440018002 0x186c340805d097e) (w 0x359a001c00100ce 0x1b440704045845a 0x9b4066890d11f2 0x42cc8003008a))) (q (q (w 0x11607386c48007 0x363c19e806d12c1 0x35c44e405d8592 0x19e43188951092) (w 0x84420440038006 0x1f7c3c88e990b3e 0x1b4045804480db 0x258404284310526)) (q (w 0xb246c7812d067a 0x1f7c4ce83550f62 0x23fc01c4045847a 0xc3411e804510fe) (w 0xe63ef8791133a 0x363c1b2898f01d1 0xe443b890d0592 0x196201cc3550f62))))))) (q (q (q (q (q (q (w 0x5241768331019e 0xb244b089af01b2 0x277411e8e990b96 0x215442c885d10b6) (w 0x1e444ce830d0072 0x1f7450486cd0fbe 0xe000800300ce 0xaea01cc23d16a9)) (q (w 0x2162022c7df133a 0xbfc05b406d85f6 0xb3c0e0810d065e 0x1ce411d82b50ede) (w 0x1f7450488f90da2 0xf0c1ff86bc810b 0x1b3404282bf0116 0x163c3ef87dd133a))) (q (q (w 0x1b46338c610df6 0x21dc2f18001061a 0x2a2036c85911ee 0x1b413685ff0d7e) (w 0x43435e406d8b32 0x1a6034806c810b 0x22e19f85ff01dd 0x22a04dc03904da)) (q (w 0x2214019408b8b32 0xbb419881110202 0x22c136870f1106 0xc342cc809b18c2) (w 0x1f74366823d0002 0x1a442a884500da 0x225461e820c80d3 0xca036c6af1092)))) (q (q (q (w 0x2db4045c4af105e 0xcac17f80511122 0x22544318599047e 0x70406580251132) (w 0x23e436885e30ede 0x1c0461e87df133a 0x1b46338c610586 0x218c0018001061a)) (q (w 0x960348849112a 0x9c413c823707ed 0x267402282bd0ede 0x21dc18680950fbe) (w 0x2141e1405191ee 0x14463380a3056a 0x1f743668001061a 0x242c42c88f710ee))) (q (q (w 0xcfc4424051804a 0xbf467c803300d3 0x26bc04a806d90b6 0x2160128051047a) (w 0x277416282c30ce5 0x21404e884510aa 0xc3178001061a 0x8f401287df0f22)) (q (w 0x30c195405180a2 0xaf43b7827904e2 0x28243ef899d008a 0xb0c19540858fba) (w 0x218c317830d003a 0x21406180db112a 0xc3461e876f0382 0x1f7c4ce88f90da2))))) (q (q (q (q (w 0x226444a87dd1412 0x14444d8d191092 0xe0008003004a 0xd200ec0d10121) (w 0xe413685ff039a 0x9c2cc801d10b2 0x7402640258006 0xc01380250416)) (q (w 0x741d18002803b 0x3e12b800e803b 0xc8c52f807f0515 0x38940598231003e) (w 0x74005800f1666 0xc0e68001045a 0x3c0038002801f 0x1fc41f58dce800f))) (q (q (w 0x8ba00ec8590352 0x7c71285ff0d7e 0x1c000800b0b32 0xb243a040018006) (w 0x9c000826d0072 0xc003801d001e 0x2164008890c8003 0x1e001800f0002)) (q (w 0x29400080110005 0x1c105800f0e82 0x600180270002 0x2122001c00b131d) (w 0x1bcc000400783be 0x18041fe808a8017 0x1664387826d0bfe 0x134a007c00b10b2)))) (q (q (q (w 0x13dc429401181f6 0x351408887250316 0x4400ec855108a 0x12ba012c85919f2) (w 0xcc2cc80410bfe 0x33640478093004a 0x25dc3c886cd001e 0x23e43ef87dd0ec2)) (q (w 0x1c000800b10c2 0xf1a007c0010296 0xcec02e885d012e 0x21142f187df133a) (w 0x2c42c823d10aa 0x2122007c00f0b32 0x3e00780010de6 0x2c42c823d00d9))) (q (q (w 0x40a58007001e 0xcec47f8c66800f 0xaf413c81810592 0x1dbc089810d057e) (w 0xcb4357871304ba 0x23ec02c400b8ede 0x1c4c12e800b1226 0xcb415e400b8d5e)) (q (w 0x25402b800a801f 0xfac05d400b800e 0xcfc04488050fd2 0x1abc38983550f62) (w 0x217442d88f90e9e 0x15c003400b8016 0x1ad46da400b8016 0x217419f880507d6)))))) (q (q (q (q (q (w 0x2c029402599b2 0x1741948e4a8017 0xcec3898a090526 0x363c3ee8045067a) (w 0x29c42e82c90d5e 0x2c2f1884510aa 0xd600385ad0d16 0x9601a80a70049)) (q (w 0xd620880190bf9 0xfc41df80431a81 0x1ab416b867f0b4a 0x46c6968af10042) (w 0x1c005806b0c2a 0x238c53484c68043 0x23fc40f83b712f2 0xcc16482c70296))) (q (q (w 0x45c00781df04ba 0x1abc3b78713020e 0x2e01080250016 0x2a010c73b0065) (w 0x4ea005c025012a 0x1c4c083800f0592 0x14a012c6af0ede 0x94019400b8016)) (q (w 0x2f6432a40258e76 0x11415e832904da 0xb246c786030d1e 0x2824357871301a6) (w 0x2114430885d0fba 0x1c00585ad004a 0x1c4c030800e8073 0x1c01086af0ede)))) (q (q (q (w 0x23440240218072 0x2142026c5d1067e 0x23e43b0804d185e 0x88c007404d909e) (w 0x1c4c01c8069009a 0x84003800b0d5e 0x36d2010c095001f 0x336435c88b5113e)) (q (w 0xd5435787331846 0x7402640398016 0x23c66c8069109e 0x218447c89770126) (w 0x8401c80070016 0x254012400f801e 0x742c98f02803b 0x76007800b000e))) (q (q (w 0x16b442e8d0901a5 0x21840078845000e 0x1c781801d0016 0x1e005800f0b26) (w 0x14a005c5010fd5 0x1ec400b4007800e 0x1a007c3551b1e 0xb1423840078052)) (q (w 0x6c5bb40178586 0x2ed200ec2cb0092 0x1c4176848d049a 0xaf402782350476) (w 0x45c6da89a3008a 0x1c4c47c87610da2 0x82c3ee8a090d5e 0xb2c0818f0a8043))))) (q (q (q (q (w 0x1a012c20b022e 0x84013401d803a 0x1d04164809909fe 0x4b40e981e1039a) (w 0x8600386af0e26 0x9c0108025000d 0xd3c2c94021800e 0x2344012c5d11dfe)) (q (w 0x52c2a486b3005a 0x9c08b81cd186e 0x8400380950416 0xe4081829e8073) (w 0x82c01381170042 0x3940034021800e 0xa401080010296 0x5402a801e8043))) (q (q (w 0x220c1ef81d68073 0x12600d80c90722 0x16fc16d81531add 0x94441b404d818a) (w 0xf0459285c30072 0x1eac6a88921060e 0x1ca4622803707fa 0x7344e880810092)) (q (w 0x2114003820b005a 0x171c00d802110aa 0x1e3c301860b006a 0x25dc38987b1013e) (w 0xd5418f885b0e9e 0x218449388f90d5e 0x258c429820b003a 0xb2400388d116ee)))) (q (q (q (w 0xf04266401d8042 0x1d84244824b0b86 0x2994026403591f2 0x2fba01cc02d039a) (w 0xbb4356807912e6 0x162c32986590cda 0x1224422802d07d2 0x1f74504802110a2)) (q (w 0xe2024c0070416 0x258c01a8229007a 0x124040885111a2 0x1c4c4e8808f0126) (w 0x180c47c874f0d5e 0x171c1aa87b10f1e 0x74164820b063e 0x7ac42e80271d66))) (q (q (w 0xd6010800710a6 0xdc05f80770d7d 0x258c0e68049006a 0x9c0f588d116ee) (w 0xd543d8878f0c06 0x2744049808f0102 0x23e43a786af0e26 0x1c00e831f0b8e)) (q (w 0x217416488531d66 0x5c200ec0290042 0x201ac02d0036 0x65bb80350052) (w 0x7600e8021000e 0x23444b1802d0049 0x84000801d000e 0x11445494001800e)))))))) (q (q (q (q (q (q (w 0x22d43cb8cd9119a 0xb2400081cd0e6a 0x1abc38988f90e9e 0x1c42e83550f62) (w 0x7b4013401d8042 0x439a88b50052 0x8400e8859000e 0x743148734803b)) (q (w 0x8400381cd0002 0x14e41bd892e8003 0x7608d8f02800f 0x2008c3c90021) (w 0x175c2f940018056 0x860a388c5191e 0x96402833f1091 0x224c40580171141))) (q (q (w 0xec1664017912a 0xd600081210162 0x15e201cc0a1111d 0x234401a803d93ca) (w 0x205c1ba8822806b 0x41c0898161102a 0x9743b88017171e 0x1c4c0a580cb01fa)) (q (w 0x1abc0ef857912ee 0xbec000809511f2 0x234401e803511a2 0x15c42bc4017804a) (w 0x9400b8199002e 0x224a00bc02b0052 0x17645334025815a 0x544ae87c30766)))) (q (q (q (w 0x5a00ac59500be 0xe9c010803589da 0x8600085950052 0xf600b80010555) (w 0x217435c878b143d 0x12608b8c9119f2 0x36d447882c90fcd 0x287a026c853199a)) (q (w 0x3a8c48682cf1266 0x39e2027c85d1846 0x1463f385910676 0x304164808f1a7d) (w 0x124429885d1d66 0x45c64881110232 0x10f42bb40498002 0x102c2ba814b025e))) (q (q (w 0x5c024804d0d7e 0xf401a80330bc6 0x350a01ec0670042 0x45c0284049989a) (w 0x21fc6ae88ff009e 0x13e000885d1846 0xf435f854d015d 0x1042fe403d802e)) (q (w 0x1afc27d84350e1a 0x20415d4051802e 0x5143b180bf0e26 0x10ec01b83251a3a) (w 0xb045eb868708fe 0x190c526851b1ade 0x10c10c8f210c8e 0x9b400c802f0082))))) (q (q (q (q (w 0x37e4037805b00a2 0x1afc5b686170816 0xd40198001002e 0x84014803d0052) (w 0x34fc1498ee68033 0x12438d81c31c5e 0x45c04a845d1662 0x13c026833b0592)) (q (w 0xbe01985e3022e 0x51c2ff80731189 0x144433b8035002a 0x560008b210b2a) (w 0x261402640378032 0xcc02781170592 0x1484536836502e6 0x1afc009861b01ea))) (q (q (w 0x178c00b800109da 0x1ad40584013806e 0xf60a880b10936 0x54401e802f0049) (w 0xa400980370032 0x20c28987cc8027 0x41ad8a6d10ae 0x6d2009c0130c2a)) (q (w 0x45c2bc40258002 0x2242017c0350066 0x4c01788931cae 0x4c00c834b0032) (w 0x8415040138052 0x13e400b40198002 0x52009c013006f 0x6a200ac0250042)))) (q (q (q (w 0x56009801500ca 0x2ae404981110181 0x26bc02580010022 0x8f410582c912c2) (w 0x5c1a883d48043 0x21740008a0110b2 0x1d743e5899d0042 0x178c3ee87df0d9a)) (q (w 0x4c105802712c6 0x400a8a0110b2 0x3b469f86de802b 0x1e5c66c8a3b08a2) (w 0x82c0e68019116a 0xa400a84f1004e 0x4e0098e05002e 0x1afc616854b0071))) (q (q (w 0x5c00080030cea 0x19d404386be8007 0x174400ac0170002 0x2ad427d869a8033) (w 0x76a010c001002e 0x400b86610062 0xb2400788a0804b 0x226c431889d0006)) (q (w 0xdec55b40038b5a 0xb546b7400f8a72 0x743388201035a 0x5c00085d10b0a) (w 0x3c415800b0063 0x218c00180191142 0x1c01f4003912a 0x4c44d88931056)))))) (q (q (q (q (q (w 0x2b6a003c89d0002 0x14ba005c0230a9e 0x11940c780dd0b96 0xc5c1aa87b50f62) (w 0x1c00588a10c0a 0x2254431889d0592 0x2264009889b1126 0x2d40ef40078002)) (q (w 0x226400380211142 0x18c01980030b2e 0xbc43188951126 0x12001c0130002) (w 0x44de804709da 0x401d4005802e 0xf744504007913a 0x226c448889d000e))) (q (q (w 0xc406340078026 0x54450800f1056 0x226c44880070ba2 0x1472b40078026) (w 0x224c00385971122 0xe0098003005e 0x22b403d400582ae 0x1afc0a78ba109f6)) (q (w 0x942338365003e 0x174400e80170036 0x34d403e4007801a 0x1fa4163800710a2) (w 0x218400788250062 0x214c4228005001a 0x16009800310b6 0xd40198cf902f1)))) (q (q (q (w 0x2184429800110aa 0x140ab8849014e 0x2ff2001c0290006 0x8c64f80090b2e) (w 0xb400080058016 0x2600881a8800f 0x9c411b833b0155 0x21cc6da8045057a)) (q (w 0xf943ef899d03c2 0x35b448e82c9122a 0x1ec44b185ad0062 0x78400386c306aa) (w 0x9c0098f0f1c0a 0x1b3408b80090006 0x9c3ee87cb0eba 0x12003c0030416))) (q (q (w 0xc0008e05005a 0x3acc48a40058026 0x258c70280311ada 0x1b0c1aa87b110a6) (w 0x4c7878007000a 0xe741c240098006 0xd543d889150afa 0x20403a8d7a8017)) (q (w 0x217440c8d290bce 0x6a402f83a70016 0x5c00d80090b2e 0x3c3c0008e05039a) (w 0x14361885312c6 0xc1058027000e 0x23c03c40018026 0x100c2f3848b16a6))))) (q (q (w 0x6547878ba51dc6 0x197c4e288451c0a 0x1f7c3a687dd0eba 0xc78580130416) (w 0x6a442980051a6a 0x9c00380010012 0xac01b80290006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h28 h32 h39 h55 h59 h61 h95 h96 h97 h108 h124
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3917,(R u1 Z9 1),(R u1 Z9 1)⟩,Z814,(R u39 Z1855 39),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z300,Z4010,Z300,Z300⟩,Z1058,Z2065,(R u124 Z3004 124)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1280,Z2281,Z3498⟩,⟨Z656,Z1533,(R Z2458 u44 44),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3937,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z901 82),(R u34 Z1911 34),Z2793⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4049,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R u82 Z1109 82),Z2103,Z3223⟩,⟨Z542,(R u82 Z1332 82),Z2329,Z3591⟩,⟨Z701,(R u32 Z1621 32),(R u34 (R u18 Z2560 18) 34),Z3806⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3958,(R Z190 u66 66),(R Z190 u66 66)⟩,Z937,(R u39 Z1959 39),Z2904⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,Z1182,(R u108 (R u98 Z2157 98) 108),Z3319⟩,⟨(R u108 Z598 108),(R u32 (R u28 Z1406 28) 32),Z2357,Z3652⟩,⟨(R Z748 u31 31),Z1746,(R Z2643 u119 119),Z3841⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3980,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R u39 Z2021 39),Z2958⟩,⟨⟨(R u65 Z447 65),Z4128,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1236,(R u108 Z2253 108),Z3447⟩,⟨Z633,(R u95 Z1487 95),Z2377,Z3722⟩,⟨(R u32 Z787 32),(R u34 Z1800 34),Z2696,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z824 u96 96),Z1877,Z2762⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z4016,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,(R Z1071 u87 87),Z2076,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,Z1286,(R Z2297 u61 61),Z3536⟩,⟨Z660,Z1545,(R (R Z2485 u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),(R u34 Z1924 34),Z2802⟩,⟨⟨Z373,Z4056,Z373,Z373⟩,(R u82 Z1119 82),(R Z2112 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨Z546,(R u28 Z1343 28),Z2333,Z3613⟩,⟨Z706,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3964,(R u1 Z205 1),(R u1 Z205 1)⟩,Z963,(R (R u39 Z1979 39) u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,Z4115,Z406,Z406⟩,(R u32 (R u23 Z1191 23) 32),Z2170,Z3327⟩,⟨(R Z612 u92 92),Z1455,Z2362,Z3682⟩,⟨(R u95 Z762 95),(R u39 Z1763 39),Z2653,Z3854⟩⟩,⟨⟨⟨Z249,Z3986,Z249,Z249⟩,(R u82 Z1012 82),Z2031,(R Z2963 u125 125)⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,Z1247,(R u124 (R u108 Z2257 108) 124),Z3460⟩,⟨Z639,(R u32 Z1502 32),(R u63 Z2388 63),Z3737⟩,⟨Z792,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3929,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z836 1) 18),Z1898,Z2778⟩,⟨⟨(R u23 Z317 23),Z4040,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u18 Z1077 18),Z2086,Z3196⟩,⟨⟨Z528,Z4157,Z528,Z528⟩,(R u18 Z1293 18),Z2307,Z3542⟩,⟨Z669,(R Z1552 u96 96),Z2512,Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z914 82),(R u98 Z1938 98),Z2872⟩,⟨⟨Z383,Z4060,Z383,Z383⟩,(R u23 Z1130 23),(R u34 Z2122 34),(R u63 Z3266 63)⟩,⟨Z558,(R (R Z1367 u31 31) u59 59),Z2341,Z3618⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3971,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,Z2011,Z2932⟩,⟨⟨(R u1 Z423 1),Z4119,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1202 32),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),Z2367,Z3688⟩,⟨Z779,Z1780,(R u124 Z2678 124),Z3873⟩⟩,⟨⟨⟨Z276,Z3998,Z276,Z276⟩,(R u23 Z1027 23),Z2054,(R Z2989 u60 60)⟩,⟨⟨Z486,Z4137,Z486,Z486⟩,Z1256,(R u108 Z2262 108),Z3465⟩,⟨Z646,Z1509,(R u63 (R u39 Z2396 39) 63),Z3745⟩,⟨(R u32 Z796 32),(R u108 (R u98 Z1836 98) 108),Z2732,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3933,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1904 u97 97) u103 103),Z2783⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,(R u18 Z1089 18),Z2094,(R Z3201 u61 61)⟩,⟨⟨Z532,Z4162,Z532,Z532⟩,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3561⟩,⟨Z694,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2538 u97 97),Z3800⟩⟩,⟨⟨⟨Z173,Z3954,Z173,Z173⟩,(R u23 Z924 23),(R u98 Z1948 98),(R Z2884 u55 55)⟩,⟨⟨Z395,Z4081,Z395,Z395⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2148 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u28 Z568 28),(R (R Z1391 u92 92) u123 123),Z2345,Z3635⟩,⟨Z724,(R u98 Z1739 98),Z2623,Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3975,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u28 (R u18 Z981 18) 28),(R u39 Z2017 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1230 u87 87) u96 96),(R u108 Z2205 108),Z3395⟩,⟨Z628,(R u95 Z1476 95),Z2371,Z3716⟩,⟨(R u32 Z783 32),(R (R Z1793 u97 97) u103 103),(R u124 Z2682 124),Z3881⟩⟩,⟨⟨⟨Z289,Z4006,Z289,Z289⟩,(R u23 Z1039 23),(R Z2058 u103 103),(R u124 Z2995 124)⟩,⟨⟨Z498,Z4142,Z498,Z498⟩,Z1268,(R u124 (R u108 Z2268 108) 124),Z3491⟩,⟨Z651,(R u32 Z1515 32),(R u63 (R u39 Z2402 39) 63),Z3759⟩,⟨Z807,(R u108 (R u98 Z1840 98) 108),(R (R Z2748 u119 119) u125 125),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3918,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z816,(R u39 Z1866 39),Z2753⟩,⟨⟨(R u39 Z307 39),Z4011,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1059,Z2067,Z3010⟩,⟨⟨Z516,Z4147,Z516,Z516⟩,Z1282,Z2283,Z3500⟩,⟨Z657,Z1534,Z2459,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3939,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),(R u34 Z1916 34),Z2794⟩,⟨⟨Z353,Z4051,Z353,Z353⟩,(R u82 Z1113 82),Z2106,(R (R Z3224 u125 125) u128 128)⟩,⟨Z543,(R u82 Z1334 82),Z2330,Z3595⟩,⟨Z702,(R u32 (R u28 Z1623 28) 32),(R u34 (R u18 Z2561 18) 34),Z3808⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3960,(R Z191 u66 66),(R Z191 u66 66)⟩,Z941,(R u39 Z1962 39),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z403,Z4097,Z403,Z403⟩,(R u32 (R u23 Z1184 23) 32),(R u108 (R u98 Z2158 98) 108),Z3321⟩,⟨(R u108 Z600 108),(R u32 (R u28 Z1411 28) 32),Z2358,Z3665⟩,⟨(R Z749 u31 31),(R u39 Z1751 39),(R (R Z2645 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),Z2025,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4129,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1239,(R u108 Z2254 108),Z3451⟩,⟨Z634,(R Z1498 u125 125),Z2380,Z3724⟩,⟨(R u32 Z789 32),(R u34 Z1802 34),Z2700,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z826 u96 96),Z1886,Z2767⟩,⟨⟨(R u23 Z314 23),Z4034,(R u23 Z314 23),(R u23 Z314 23)⟩,(R Z1072 u87 87),Z2077,Z3177⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,Z1287,(R Z2299 u61 61),Z3538⟩,⟨Z663,Z1546,Z2488,Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z909 82),(R u98 Z1932 98),Z2804⟩,⟨⟨Z378,Z4057,Z378,Z378⟩,(R u82 Z1120 82),(R Z2114 u97 97),(R Z3228 u125 125)⟩,⟨Z551,(R u28 Z1344 28),Z2335,Z3614⟩,⟨Z711,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3965,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z964 u87 87),(R (R u39 Z1982 39) u55 55),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u23 Z1192 23),Z2185,Z3328⟩,⟨Z618,Z1464,Z2363,Z3683⟩,⟨(R Z772 u111 111),(R u39 Z1764 39),Z2654,Z3861⟩⟩,⟨⟨⟨Z261,Z3995,Z261,Z261⟩,(R Z1021 u92 92),Z2051,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,Z1248,(R u108 Z2258 108),Z3462⟩,⟨Z640,(R u32 Z1503 32),(R u63 (R u39 Z2390 39) 63),Z3738⟩,⟨(R u32 Z793 32),(R u108 (R u98 Z1827 98) 108),(R (R Z2722 u55 55) u61 61),Z3901⟩⟩⟩,⟨⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1899 u97 97) u103 103),Z2779⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z4041,(R u39 (R u23 Z319 23) 39),(R u39 (R u23 Z319 23) 39)⟩,(R u18 Z1081 18),Z2089,(R Z3198 u61 61)⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,(R u18 Z1297 18),Z2320,Z3543⟩,⟨Z670,(R u127 (R u95 Z1592 95) 127),Z2513,Z3791⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),(R Z2880 u55 55)⟩,⟨⟨Z385,Z4061,Z385,Z385⟩,(R u23 Z1132 23),(R u34 Z2125 34),(R u63 Z3267 63)⟩,⟨Z560,(R u95 Z1378 95),Z2342,Z3619⟩,⟨Z721,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3972,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z971 18),(R u39 Z2013 39),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4120,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,(R Z2196 u59 59),Z3339⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),Z2368,Z3697⟩,⟨(R u32 Z780 32),Z1781,Z2679,Z3874⟩⟩,⟨⟨⟨Z277,Z3999,Z277,Z277⟩,Z1032,Z2055,(R Z2991 u60 60)⟩,⟨⟨Z491,Z4138,Z491,Z491⟩,Z1259,(R u124 (R u108 Z2265 108) 124),Z3467⟩,⟨Z647,Z1510,(R u63 Z2398 63),Z3749⟩,⟨(R u32 Z797 32),(R u98 Z1837 98),Z2736,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z864 65) 82),Z1905,Z2787⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4045,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u18 Z1094 18),Z2096,Z3220⟩,⟨⟨Z536,Z4164,Z536,Z536⟩,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨Z695,(R u32 (R u28 Z1617 28) 32),(R Z2539 u97 97),Z3801⟩⟩,⟨⟨⟨Z175,Z3955,Z175,Z175⟩,(R u23 Z934 23),(R u98 Z1949 98),Z2897⟩,⟨⟨Z399,Z4085,Z399,Z399⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u98 Z2151 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u28 Z579 28),(R u32 (R u28 Z1395 28) 32),Z2351,Z3637⟩,⟨Z725,(R u98 Z1740 98),Z2624,Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3976,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z983 18),(R u39 Z2018 39),Z2946⟩,⟨⟨(R u65 Z441 65),Z4125,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1232 u87 87) u96 96),(R (R Z2222 u111 111) u123 123),Z3424⟩,⟨Z630,Z1478,Z2374,Z3718⟩,⟨Z784,(R (R Z1794 u97 97) u103 103),(R u124 Z2690 124),Z3882⟩⟩,⟨⟨⟨Z293,Z4007,Z293,Z293⟩,Z1043,(R Z2059 u103 103),Z2997⟩,⟨⟨(R Z509 u66 66),Z4143,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1271,(R u124 (R u108 Z2269 108) 124),Z3493⟩,⟨Z652,(R u32 Z1516 32),Z2435,Z3760⟩,⟨Z808,(R u98 Z1841 98),(R Z2749 u119 119),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3919,(R u65 Z24 65),(R u65 Z24 65)⟩,Z818,(R u39 Z1867 39),Z2755⟩,⟨⟨(R u23 Z308 23),Z4012,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1069,Z2070,Z3016⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,Z1283,Z2285,Z3517⟩,⟨Z658,Z1535,(R Z2460 u44 44),Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z903 82),(R u34 Z1917 34),Z2795⟩,⟨⟨Z362,Z4054,Z362,Z362⟩,(R u82 Z1114 82),Z2109,(R (R Z3225 u125 125) u128 128)⟩,⟨Z544,(R Z1337 u92 92),Z2331,Z3596⟩,⟨Z703,(R u32 (R Z1630 u31 31) 32),(R u98 (R u82 Z2577 82) 98),Z3809⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3961,(R Z193 u66 66),(R Z193 u66 66)⟩,Z951,(R u39 Z1965 39),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z404,Z4101,Z404,Z404⟩,(R u32 (R u23 Z1187 23) 32),(R u98 Z2160 98),Z3323⟩,⟨(R u108 Z604 108),Z1447,Z2359,Z3670⟩,⟨(R Z750 u31 31),(R u39 Z1752 39),(R (R Z2646 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1008 82),Z2028,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1242,(R u124 (R u108 Z2255 108) 124),Z3452⟩,⟨Z637,Z1500,Z2381,Z3733⟩,⟨Z790,(R u34 Z1811 34),Z2710,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3924,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z828 u96 96),Z1887,Z2768⟩,⟨⟨(R u39 Z315 39),Z4036,(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1075 u87 87),Z2080,Z3194⟩,⟨⟨Z524,Z4154,Z524,Z524⟩,Z1288,(R Z2300 u61 61),Z3539⟩,⟨Z664,(R Z1547 u96 96),Z2499,Z3786⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),(R u98 Z1936 98),Z2805⟩,⟨⟨Z380,Z4058,Z380,Z380⟩,(R u82 Z1121 82),(R Z2115 u97 97),(R Z3229 u128 128)⟩,⟨Z554,(R u28 Z1349 28),Z2336,Z3615⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2594,Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3967,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z965 u87 87),(R (R u39 Z1983 39) u55 55),Z2912⟩,⟨⟨(R u1 Z420 1),Z4117,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1197 32),(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨Z619,(R (R Z1469 u31 31) u61 61),Z2364,Z3684⟩,⟨Z777,(R u39 Z1765 39),(R Z2671 u60 60),Z3866⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3996,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1023,Z2052,Z2965⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,Z1251,(R u124 (R u108 Z2259 108) 124),Z3463⟩,⟨Z643,(R u32 Z1504 32),(R u63 Z2392 63),Z3739⟩,⟨(R u32 Z794 32),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3931,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1900 u97 97) u103 103),Z2781⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z4042,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,(R u18 Z1083 18),Z2091,(R Z3199 u61 61)⟩,⟨⟨Z530,Z4159,Z530,Z530⟩,(R u28 (R u18 Z1299 18) 28),(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),Z2525,Z3793⟩⟩,⟨⟨⟨Z146,Z3952,Z146,Z146⟩,Z917,(R u98 Z1943 98),(R Z2881 u55 55)⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,(R u23 Z1135 23),(R u34 Z2134 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z562,(R u95 Z1379 95),Z2343,Z3620⟩,⟨Z722,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3973,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u28 (R u18 Z972 18) 28),(R u39 Z2014 39),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),Z4121,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1227,(R u108 Z2198 108),Z3341⟩,⟨Z624,(R u95 Z1474 95),Z2369,Z3703⟩,⟨Z781,Z1782,Z2680,Z3875⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,(R u23 Z1037 23),Z2056,(R u124 Z2992 124)⟩,⟨⟨Z492,Z4140,Z492,Z492⟩,Z1264,(R u124 (R u108 Z2266 108) 124),Z3488⟩,⟨Z648,(R u32 Z1512 32),(R u63 (R u39 Z2399 39) 63),Z3756⟩,⟨Z804,(R u98 Z1838 98),Z2745,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z2788⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4046,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,(R u82 Z1103 82),Z2097,Z3221⟩,⟨⟨Z539,Z4166,Z539,Z539⟩,(R u82 Z1323 82),(R Z2327 u125 125),Z3579⟩,⟨Z697,(R u32 (R u28 Z1618 28) 32),(R u34 (R u18 Z2551 18) 34),Z3803⟩⟩,⟨⟨⟨Z184,Z3956,Z184,Z184⟩,(R u23 Z935 23),(R u98 Z1950 98),Z2898⟩,⟨⟨Z400,Z4091,Z400,Z400⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u98 Z2152 98),Z3317⟩,⟨Z593,(R u32 (R u28 Z1399 28) 32),Z2354,Z3639⟩,⟨Z735,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3977,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u28 (R u18 Z985 18) 28),(R u39 Z2019 39),Z2947⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1233 u87 87) u96 96),(R u108 Z2250 108),Z3441⟩,⟨Z631,(R u95 Z1484 95),Z2375,Z3719⟩,⟨(R u32 Z785 32),(R (R Z1795 u97 97) u103 103),(R u124 Z2691 124),Z3883⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4008,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1048,(R Z2060 u103 103),Z2998⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,Z1274,(R u108 Z2271 108),Z3495⟩,⟨Z653,Z1525,Z2450,Z3761⟩,⟨Z810,Z1852,(R (R Z2750 u119 119) u125 125),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,(R u39 Z1868 39),Z2757⟩,⟨⟨(R u39 Z309 39),Z4015,(R u39 Z309 39),(R u39 Z309 39)⟩,(R Z1070 u87 87),Z2074,(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,Z1285,Z2294,Z3524⟩,⟨Z659,Z1536,(R u108 Z2472 108),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3941,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),(R u34 Z1922 34),Z2799⟩,⟨⟨Z363,Z4055,Z363,Z363⟩,(R u82 Z1115 82),(R Z2111 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨Z545,Z1341,Z2332,Z3602⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3810⟩⟩,⟨⟨⟨Z194,Z3962,Z194,Z194⟩,Z952,(R u39 Z1971 39),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,(R u32 (R u23 Z1190 23) 32),(R u98 Z2161 98),Z3325⟩,⟨(R u108 Z606 108),Z1452,Z2361,Z3680⟩,⟨(R u95 Z753 95),Z1754,Z2647,Z3849⟩⟩,⟨⟨⟨Z244,Z3985,Z244,Z244⟩,(R u82 Z1009 82),Z2029,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4132,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1245,(R u108 Z2256 108),Z3456⟩,⟨Z638,(R u32 Z1501 32),(R u63 Z2385 63),Z3735⟩,⟨(R u32 Z791 32),(R Z1824 u44 44),Z2719,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3926,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z833 1) 18),Z1888,Z2776⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z4039,(R u39 (R u23 Z316 23) 39),(R u39 (R u23 Z316 23) 39)⟩,Z1076,Z2083,Z3195⟩,⟨⟨Z525,Z4155,Z525,Z525⟩,(R u28 (R u18 Z1290 18) 28),(R Z2302 u61 61),Z3540⟩,⟨Z665,(R Z1548 u96 96),Z2511,Z3787⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z912 82),(R u98 Z1937 98),Z2859⟩,⟨⟨Z382,Z4059,Z382,Z382⟩,Z1126,Z2117,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z556,Z1355,Z2339,Z3617⟩,⟨Z719,(R u34 Z1726 34),Z2604,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3970,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z966 u87 87),(R (R u39 Z1984 39) u55 55),Z2922⟩,⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1200 32),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨Z620,(R (R Z1470 u31 31) u61 61),Z2365,Z3686⟩,⟨Z778,Z1766,(R Z2673 u60 60),Z3868⟩⟩,⟨⟨⟨Z275,Z3997,Z275,Z275⟩,(R u23 Z1025 23),Z2053,Z2972⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,Z1254,(R u124 (R u108 Z2261 108) 124),Z3464⟩,⟨Z645,Z1507,(R u63 Z2394 63),Z3741⟩,⟨Z795,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3932,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1901 u97 97) u103 103),Z2782⟩,⟨⟨Z328,Z4043,Z328,Z328⟩,(R u18 Z1087 18),Z2093,(R Z3200 u61 61)⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,(R u28 (R u18 Z1303 18) 28),(R Z2324 u111 111),Z3559⟩,⟨Z692,(R u127 (R u95 Z1598 95) 127),(R Z2537 u97 97),Z3799⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,(R u23 Z922 23),(R u98 Z1944 98),(R Z2883 u55 55)⟩,⟨⟨Z393,Z4064,Z393,Z393⟩,(R u23 Z1141 23),(R u108 (R u98 Z2145 98) 108),(R u63 Z3272 63)⟩,⟨Z564,(R u95 Z1384 95),Z2344,Z3632⟩,⟨Z723,(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3974,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z974 18),(R u39 Z2016 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4123,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1229 u87 87) u96 96),(R u108 Z2200 108),Z3372⟩,⟨Z626,(R u95 Z1475 95),Z2370,Z3704⟩,⟨Z782,Z1792,(R u124 Z2681 124),Z3880⟩⟩,⟨⟨⟨Z288,Z4005,Z288,Z288⟩,(R u23 Z1038 23),Z2057,(R u124 Z2994 124)⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,Z1265,(R u108 Z2267 108),Z3489⟩,⟨Z650,(R u32 Z1513 32),(R u63 Z2401 63),Z3758⟩,⟨Z805,(R u108 (R u98 Z1839 98) 108),(R (R Z2747 u119 119) u125 125),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z2789⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4047,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u82 Z1107 82),Z2102,Z3222⟩,⟨Z541,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z699,(R u32 Z1620 32),(R u34 (R u18 Z2557 18) 34),Z3805⟩⟩,⟨⟨⟨Z185,Z3957,Z185,Z185⟩,(R u23 Z936 23),Z1955,Z2901⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3318⟩,⟨(R u108 Z595 108),(R u32 (R u28 Z1400 28) 32),Z2356,Z3641⟩,⟨(R Z747 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3978,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z997 82),(R u39 Z2020 39),Z2948⟩,⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,(R u124 (R u108 Z2252 108) 124),Z3445⟩,⟨Z632,(R u95 Z1485 95),Z2376,Z3721⟩,⟨Z786,Z1799,Z2692,Z3884⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1057,Z2064,(R u124 Z3003 124)⟩,⟨⟨Z513,Z4145,Z513,Z513⟩,Z1277,Z2276,Z3496⟩,⟨Z654,Z1532,(R Z2456 u44 44),Z3762⟩,⟨Z812,(R u39 Z1854 39),(R Z2751 u125 125),Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

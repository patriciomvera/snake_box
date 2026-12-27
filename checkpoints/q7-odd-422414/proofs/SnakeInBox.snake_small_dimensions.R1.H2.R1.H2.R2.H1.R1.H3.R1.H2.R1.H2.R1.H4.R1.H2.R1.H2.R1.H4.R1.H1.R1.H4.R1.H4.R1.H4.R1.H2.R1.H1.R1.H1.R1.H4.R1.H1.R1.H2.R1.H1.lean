import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133051376877596) (lf 90119) (lf 90119)) (lf 18144022470681) (lf 102816283967642) (lf 136905372803303)) (node (node (lf 112710479093899) (lf 105565330604086) (lf 112710479093899) (lf 112710479093899)) (lf 1876149) (lf 7047028807) (lf 1693419988130136120)) (node (node (lf 14161207443) (lf 136353267253326) (lf 14161207443) (lf 14161207443)) (lf 1360113478899384334) (lf 7852466261) (lf 3424567)) (node (lf 119309428007061) (lf 12416622771) (lf 14765670554) (lf 3375481))) (node (node (node (lf 4764803079) (lf 10604068894) (lf 4764803079) (lf 4764803079)) (lf 35736342700049) (lf 1441187618644951072) (lf 7181262891)) (node (node (lf 25840603750407) (lf 113262180548666) (lf 25840603750407) (lf 25840603750407)) (lf 127005875364007) (lf 13893214411) (lf 1999084)) (node (node (lf 30238247673875) (lf 868453) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446957) (lf 1540279456911474710) (lf 3293509)) (node (lf 87421711769747) (lf 101167352135846) (lf 123709890928797) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (lf 123705863938201) (lf 696393) (lf 16175177905)) (node (node (lf 113811198828687) (lf 15369502784) (lf 113811198828687) (lf 113811198828687)) (lf 12416589993) (lf 13893198023) (lf 3514795)) (node (node (lf 100615985504407) (lf 136355548954736) (lf 100615985504407) (lf 100615985504407)) (lf 106114751733905) (lf 66526426882121) (lf 3424599)) (node (lf 6862900449933387776138) (lf 66524816023605) (lf 106994141370980030466244642) (lf 10200834072))) (node (node (node (lf 2885902347) (lf 100067235512366) (lf 2885902347) (lf 2885902347)) (lf 417827) (lf 98531217785703672605851654) (lf 66528306159669)) (node (node (lf 792721505079361672) (lf 868419) (lf 792721505079361672) (lf 792721505079361672)) (lf 837764100167843978) (lf 7583899665) (lf 3260709)) (node (lf 7896026205551489900678) (lf 133603213631667) (lf 136904298930377) (lf 3457383)) (node (lf 10551681742394114621454) (lf 106115288604825) (lf 15638257891) (lf 133051108442136)))) (node (node (node (node (lf 1204359) (lf 95668115193886) (lf 1204359) (lf 1204359)) (lf 18144022437905) (lf 102816283967642) (lf 136905372803241)) (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (lf 56628003282983) (lf 7047159881) (lf 136905641107641)) (node (node (lf 29139004497941) (lf 126458199326806) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 14564368595) (lf 3277117)) (node (lf 7969714099905612644488) (lf 16443187381) (lf 53332555767837) (lf 3506553))) (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (lf 88521357631641) (lf 12953518240) (lf 15906480301)) (node (node (lf 113809185431691) (lf 15369453626) (lf 113809185431691) (lf 113809185431691)) (lf 8486285992611741450374) (lf 927853687049044106) (lf 16376496348)) (node (node (lf 47832447000599) (lf 16241279077) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 119311441649815) (lf 3293511)) (node (lf 102814874558611) (lf 100617260679318) (lf 14832803997) (lf 113259361976336))) (node (node (node (lf 9740205152083120300038) (lf 15033720928) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106113677861009) (lf 1745091) (lf 7852679267)) (node (node (lf 7600842271574514024582) (lf 133053792796736) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15637881001) (lf 113813011087502) (lf 3178773)) (node (lf 118209782161559) (lf 8855301943827497320616) (lf 123709622509781) (lf 3244381)) (node (lf 121506840682651) (lf 106115288719541) (lf 860261) (lf 102264782405656))) (node (node (node (lf 11476770955) (lf 13087653934) (lf 11476770955) (lf 11476770955)) (lf 1466531) (lf 118210990497927) (lf 136905641320661)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 12470512450370236071954) (lf 3211559)) (node (lf 84628054252200188107210760) (lf 8929043885775664726162) (lf 9150593986187843240136) (lf 3309929)) (node (lf 1288046537603203086) (lf 7084382990303170461848) (lf 15638257831) (lf 95667980976156)))) (node (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (lf 53328528793617) (lf 35738222026781) (lf 8855486620552901755048)) (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 88858040197222780681601030) (lf 13490512009) (lf 136905573990584)) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 792729753094504590) (lf 16443449557) (lf 3473729)) (node (lf 7969822190145161560200) (lf 1396146674501828646) (lf 15101305037) (lf 3383707))) (node (node (node (lf 10134560903) (lf 12482723875) (lf 10134560903) (lf 10134560903)) (lf 88521357598865) (lf 581699) (lf 1974447)) (node (node (lf 96217938927759) (lf 133053390143546) (lf 96217938927759) (lf 96217938927759)) (lf 3825606697) (lf 15906480331) (lf 3227907)) (node (node (lf 30238650327047) (lf 15435907174) (lf 30238650327047) (lf 30238650327047)) (lf 97318524493969) (lf 118761685926038) (lf 3457359)) (node (lf 12550643867) (lf 66524279136309) (lf 1585320401323098144) (lf 15369109520))) (node (node (node (lf 110511187370119) (lf 868387) (lf 110511187370119) (lf 110511187370119)) (lf 7084274890716363292816) (lf 1745101) (lf 134706483716275)) (node (node (lf 3288473609) (lf 14362001475) (lf 3288473609) (lf 3288473609)) (lf 58827026571307) (lf 7583948873) (lf 3244315)) (node (lf 100615985488007) (lf 1466419) (lf 136904298930391) (lf 3473761)) (node (lf 720662262378037388) (lf 106115288719513) (lf 1941733) (lf 113259898847256))) (node (node (node (lf 13624270987) (lf 11677769774) (lf 13624270987) (lf 13624270987)) (lf 1384611) (lf 127008023044231) (lf 16712114389)) (node (node (lf 5570256915) (lf 117661569302606) (lf 5570256915) (lf 5570256915)) (lf 11879686285) (lf 16309215443) (lf 3457327)) (node (lf 88520954929289) (lf 4094074931) (lf 9150593986187843141784) (lf 3457393)) (node (lf 87421577519247) (lf 1531963) (lf 15503777959) (lf 13087506460)))) (node (node (node (node (lf 873787397950750854) (lf 123155906297886) (lf 873787397950750854) (lf 873787397950750854)) (lf 53328528777241) (lf 1581121) (lf 7315742763)) (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 96218610196615) (lf 1044953874296258696) (lf 942139)) (node (node (lf 954862087250813074) (lf 15033253984) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416622121) (lf 16443416725) (lf 3178821)) (node (lf 32437673631771) (lf 101717107957927) (lf 1810637) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 123705863954577) (lf 1630403) (lf 131956832059566)) (node (node (lf 113810124955787) (lf 113262583201856) (lf 113810124955787) (lf 113810124955787)) (lf 11879653543) (lf 15906480269) (lf 3326211)) (node (node (lf 87421443301523) (lf 16107044970) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849681) (lf 1777753) (lf 3162451)) (node (lf 10671579275) (lf 31339772715033) (lf 15101296800) (lf 133050571571216))) (node (node (node (lf 110512261243017) (lf 16241279011) (lf 110512261243017) (lf 110512261243017)) (lf 8265006124671490523280) (lf 56630687899719) (lf 134156727763122)) (node (node (lf 720655664502898824) (lf 1597541) (lf 720655664502898824) (lf 720655664502898824)) (lf 102815948431499) (lf 7584096333) (lf 3490079)) (node (lf 6715326495144419672198) (lf 133602945179827) (lf 136903762043033) (lf 3309923)) (node (lf 990878240020267148) (lf 136901614297241) (lf 1612345848116297798) (lf 15369175064))) (node (node (node (lf 7453250302387237781643) (lf 131953073193006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482921) (lf 8486466154191170060422) (lf 2039929)) (node (node (lf 12013707411) (lf 126457662455886) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 8929188018558074372242) (lf 3277107)) (node (lf 119307280507017) (lf 7852204085) (lf 14832722075) (lf 3277173)) (node (lf 87971601793166) (lf 3959840811) (lf 66527500755017) (lf 15369207836))))) (node (node (node (node (node (lf 155655) (lf 136349911810076) (lf 155655) (lf 155655)) (lf 18144022470673) (lf 12550815914) (lf 136904835915977)) (node (node (lf 112711552835723) (lf 12214362166) (lf 112711552835723) (lf 112711552835723)) (lf 1026919682631073954) (lf 4899528713) (lf 1693419987324829752)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 1360112928808026126) (lf 7852499029) (lf 3473719)) (node (lf 101715631349897) (lf 12148170901) (lf 14765605018) (lf 3424633))) (node (node (node (lf 1543626759) (lf 131951999451166) (lf 1543626759) (lf 1543626759)) (lf 53328528744465) (lf 106115288670369) (lf 1941613)) (node (node (lf 43433863667727) (lf 117660227125306) (lf 43433863667727) (lf 43433863667727)) (lf 127005338427527) (lf 113813212455051) (lf 1999068)) (node (node (lf 30238650343447) (lf 1876074) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 1540279456911376406) (lf 3342661)) (node (lf 87421711769739) (lf 101167352135830) (lf 15101305037) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 14362001443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677893777) (lf 11953940565911115726914) (lf 132507057856689)) (node (node (lf 7600842263877932630150) (lf 126456722931776) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11879653513) (lf 113813078204559) (lf 3547567)) (node (node (lf 118208171548823) (lf 136355683172466) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 66526426882073) (lf 3473751)) (node (lf 1286173) (lf 35737953443865) (lf 1035953273856082082) (lf 10939990040))) (node (node (node (lf 5033385995) (lf 102266258800686) (lf 5033385995) (lf 5033385995)) (lf 811043) (lf 118211393167559) (lf 66528305913909)) (node (node (lf 1204243) (lf 1597546) (lf 1204243) (lf 1204243)) (lf 837765199679471754) (lf 7584096273) (lf 3309861)) (node (lf 7896026205551422750854) (lf 133602945163411) (lf 123709622395033) (lf 3506535)) (node (lf 1288047087694594070) (lf 136902151184553) (lf 128108608643271) (lf 136349643374616)))) (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (lf 35736342749209) (lf 102816283967642) (lf 132506789159081)) (node (node (lf 918820095555379338) (lf 123157516910646) (lf 918820095555379338) (lf 918820095555379338)) (lf 30239724199943) (lf 7047028745) (lf 136904835801273)) (node (node (lf 46731190542357) (lf 14362165334) (lf 46731190542357) (lf 46731190542357)) (lf 11879702671) (lf 14832804051) (lf 3350935)) (node (lf 7969822190145161576596) (lf 16443154581) (lf 53332555702301) (lf 3539321))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (lf 88521357631633) (lf 12953452704) (lf 1080994217999302828)) (node (node (lf 87420906365063) (lf 126456320278586) (lf 87420906365063) (lf 87420906365063)) (lf 1384489) (lf 1679437) (lf 3162371)) (node (node (lf 30238650327059) (lf 16242221170) (lf 30238650327059) (lf 30238650327059)) (lf 97318524526737) (lf 118211661586583) (lf 3342663)) (node (lf 10537361555) (lf 1515577) (lf 14832738461) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 1335397) (lf 84122371432583) (lf 84122371432583)) (lf 123705863905425) (lf 1679561) (lf 7852679251)) (node (node (lf 1187857) (lf 136352327729216) (lf 1187857) (lf 1187857)) (lf 15637749897) (lf 6510207053) (lf 3424537)) (node (lf 100615985488019) (lf 8855234388183685070992) (lf 136903762043093) (lf 3318163)) (node (lf 86322065875085) (lf 101717107974297) (lf 958565) (lf 105563317338136))) (node (node (node (lf 13624254603) (lf 113261375242286) (lf 13624254603) (lf 13624254603)) (lf 1859747) (lf 127007083520135) (lf 136905641320629)) (node (node (lf 3422740499) (lf 16241942642) (lf 3422740499) (lf 3422740499)) (lf 11879686315) (lf 14430150867) (lf 3309863)) (node (lf 84628054252200188107194376) (lf 8929061900174174208146) (lf 8265118743802991411352) (lf 3342697)) (node (lf 88521357615255) (lf 9150449853405433594024) (lf 15504007367) (lf 100066027552796)))) (node (node (node (node (lf 1597579) (lf 13087522846) (lf 1597579) (lf 1597579)) (lf 53330676293663) (lf 35738221977629) (lf 9150634525732254580904)) (node (node (lf 17043571204103) (lf 12214681654) (lf 17043571204103) (lf 17043571204103)) (lf 88859811084653856798556166) (lf 15638143177) (lf 136904768684216)) (node (node (lf 99516339658901) (lf 15033213024) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 14564368533) (lf 3506497)) (node (lf 1269787) (lf 1396146674501828630) (lf 1843421) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (lf 106113677910169) (lf 614467) (lf 1892559)) (node (node (lf 113810124972175) (lf 136351925076026) (lf 113810124972175) (lf 113810124972175)) (lf 3288670217) (lf 13758980237) (lf 3260675)) (node (node (lf 47830836371463) (lf 131956831289446) (lf 47830836371463) (lf 47830836371463)) (lf 132503030849705) (lf 972895731106496662) (lf 3490127)) (node (lf 102815008776339) (lf 35737953558569) (lf 123709890961569) (lf 126453501706256))) (node (node (node (lf 92919001391241) (lf 1335402) (lf 92919001391241) (lf 92919001391241)) (lf 8264866511433774596240) (lf 1876181) (lf 134706483585203)) (node (node (lf 79724190736521) (lf 14362894422) (lf 79724190736521) (lf 79724190736521)) (lf 58827831894059) (lf 7584096335) (lf 3359007)) (node (lf 118208171532423) (lf 63225610002451) (lf 123709622509721) (lf 3490145)) (node (lf 8117288054694580748428) (lf 136902151184567) (lf 2007269) (lf 117657945423896))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 1417379) (lf 8486466157489772093634) (lf 16712114357)) (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (lf 15906250925) (lf 14430134419) (lf 3506479)) (node (lf 101715631349911) (lf 3557187605) (lf 9150593986187708924056) (lf 3482023)) (node (lf 720663361889681550) (lf 4094124083) (lf 1044962122311188646) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 10604027934) (lf 1105927) (lf 1105927)) (lf 35736342732817) (lf 35738222010417) (lf 59930564976683)) (node (node (lf 25840603750411) (lf 105565599039546) (lf 25840603750411) (lf 25840603750411)) (lf 100616656707719) (lf 1663051) (lf 876603)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622097) (lf 1761367) (lf 3195205)) (node (lf 32437673615379) (lf 101717107957911) (lf 14832738461) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 123708011454623) (lf 1663171) (lf 1974385)) (node (node (lf 113811198697611) (lf 117660629778496) (lf 113811198697611) (lf 113811198697611)) (lf 12416524455) (lf 1062970472097464460) (lf 3350935)) (node (node (lf 100615582834835) (lf 16241279082) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766673) (lf 66526426882133) (lf 3277139)) (node (lf 12550660251) (lf 66524279136297) (lf 15101264032) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 16241680498) (lf 1138699) (lf 1138699)) (lf 1335331) (lf 56630687948871) (lf 1099011914909499570)) (node (node (lf 792713258540826760) (lf 1876163) (lf 792713258540826760) (lf 792713258540826760)) (lf 102816082649227) (lf 6510190609) (lf 3522847)) (node (lf 7895918115861830975622) (lf 102816485367955) (lf 136904298930389) (lf 3342691)) (node (lf 990879889489035404) (lf 106115288703129) (lf 1612345848116297766) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 133052584837166) (lf 86321394720907) (lf 86321394720907)) (lf 1876137) (lf 8486466157489704943750) (lf 66527500640313)) (node (node (lf 14161191059) (lf 13825294414) (lf 14161191059) (lf 14161191059)) (lf 26941189316623) (lf 6241820755) (lf 3309875)) (node (lf 119307817394325) (lf 4094074901) (lf 14161633435) (lf 3309941)) (node (lf 87971601760398) (lf 3959840795) (lf 66528037642313) (lf 126454307012636))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603487262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749213) (lf 12550815898) (lf 136904835915945)) (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 1368103) (lf 860233) (lf 136905641238745)) (node (node (lf 14161240211) (lf 14362124374) (lf 14161240211) (lf 14161240211)) (lf 97318524510375) (lf 6241820693) (lf 3506487)) (node (lf 119309428072601) (lf 16443154611) (lf 14094516378) (lf 3449251))) (node (node (node (lf 2617368583) (lf 133051511095326) (lf 2617368583) (lf 2617368583)) (lf 53330676293657) (lf 106115221553312) (lf 16175177933)) (node (node (lf 81605370651179753903570950) (lf 123157785346106) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 127005875298439) (lf 13758980235) (lf 1933532)) (node (node (lf 47830836387863) (lf 16107044965) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 1540278906820018198) (lf 3162439)) (node (lf 102815008792731) (lf 828762948696850582) (lf 123709890863261) (lf 9664225296))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (lf 123705863938193) (lf 1646787) (lf 132506990739632)) (node (node (lf 7600842271574581174410) (lf 12885770304) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 15637815465) (lf 13893197967) (lf 3293449)) (node (lf 100615582834823) (lf 132503030800529) (lf 66526963769429) (lf 3490135)) (node (lf 33537051025429) (lf 66524816023593) (lf 1089996469384528034) (lf 95667712540696))) (node (node (node (lf 9597722763) (lf 105564793733166) (lf 9597722763) (lf 9597722763)) (lf 1368227) (lf 113812943986823) (lf 13724904574675183108148)) (node (node (lf 1812111379) (lf 16107044931) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 12396716463577138528272) (lf 3326245)) (node (lf 1253401) (lf 133603213598867) (lf 136904298930329) (lf 3539303)) (node (lf 1288047087694594062) (lf 136902151184537) (lf 128108608643239) (lf 86871887822876)))) (node (node (node (node (lf 1597575) (lf 102265185058846) (lf 1597575) (lf 1597575)) (lf 53328528793625) (lf 35738222026805) (lf 136904835670185)) (node (node (lf 918828891648401546) (lf 12214640694) (lf 918828891648401546) (lf 918828891648401546)) (lf 56628540203047) (lf 14564270279) (lf 136905574121688)) (node (node (lf 10182981059645553156114) (lf 131955757547606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11745452199) (lf 16443416787) (lf 3375425)) (node (lf 7969822186296669536392) (lf 1098979476296319124) (lf 1567303803253391388) (lf 3187075))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 106113677910173) (lf 106115221553312) (lf 1974503)) (node (node (lf 96216999387271) (lf 12483117114) (lf 96216999387271) (lf 96216999387271)) (lf 3288670247) (lf 761933) (lf 3187075)) (node (node (lf 47830836371475) (lf 16643981413) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849709) (lf 118761685926086) (lf 3342667)) (node (lf 102814874558603) (lf 35737953558581) (lf 1843297) (lf 123154966773776))) (node (node (node (lf 110510650499207) (lf 1876131) (lf 110510650499207) (lf 110510650499207)) (lf 123708011454617) (lf 1745097) (lf 7852679219)) (node (node (lf 1140973577) (lf 13825065027) (lf 1140973577) (lf 1140973577)) (lf 8560118009301034123400) (lf 7583948877) (lf 3490073)) (node (lf 118208171532435) (lf 8855301943827497320592) (lf 119311441764505) (lf 3375457)) (node (lf 121506572230805) (lf 136901614297269) (lf 1876195) (lf 10201096216))) (node (node (node (lf 10403045515) (lf 117659421818926) (lf 10403045515) (lf 10403045515)) (lf 434211) (lf 127008023109831) (lf 16443662549)) (node (node (lf 5570224147) (lf 16643981379) (lf 5570224147) (lf 5570224147)) (lf 11611234445) (lf 133605092925651) (lf 3359023)) (node (lf 101715094462613) (lf 1482805) (lf 9150593986187843240088) (lf 3285391)) (node (lf 88521357615247) (lf 9150418326558640242840) (lf 15504007335) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 113260301500446) (lf 1335443) (lf 1335443)) (lf 18143888220177) (lf 35738221912093) (lf 9150666052578913616040)) (node (node (lf 25840603766799) (lf 131953610063926) (lf 25840603766799) (lf 25840603766799)) (lf 88859811120682653817520134) (lf 14564270217) (lf 1121530463204868280)) (node (node (lf 117108525703317) (lf 15369764960) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622125) (lf 16443482325) (lf 3522881)) (node (lf 17044376608787) (lf 1396146674501730326) (lf 15101304989) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 123705863954585) (lf 680003) (lf 1892527)) (node (node (lf 113811198713999) (lf 12885450816) (lf 113811198713999) (lf 113811198713999)) (lf 7046832169) (lf 15906611405) (lf 3285391)) (node (node (lf 47832447049751) (lf 133056342933606) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783057) (lf 118761685827734) (lf 3539279)) (node (lf 10671579283) (lf 35737953558553) (lf 15101296856) (lf 9664544784))) (node (node (node (lf 110511187435657) (lf 16107044899) (lf 110511187435657) (lf 110511187435657)) (lf 8265006124671624773784) (lf 1026937276964864194) (lf 134156727894226)) (node (node (lf 97316511015053) (lf 15033172035) (lf 97316511015053) (lf 97316511015053)) (lf 58827026554891) (lf 6510206993) (lf 3440927)) (node (lf 118209782210711) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3514795)) (node (lf 990879889489084564) (lf 101717107875993) (lf 1892455) (lf 123155503644696))) (node (node (node (lf 13624369291) (lf 126455514972206) (lf 13624369291) (lf 13624369291)) (lf 1482915) (lf 7896134315035445444742) (lf 16443416757)) (node (node (lf 10134659219) (lf 13825253454) (lf 10134659219) (lf 10134659219)) (lf 15906218125) (lf 133605092909203) (lf 3522863)) (node (lf 119307817394327) (lf 7852171315) (lf 14832787659) (lf 3539313)) (node (lf 720663361889681550) (lf 4094124075) (lf 1908841) (lf 117658213859356)))) (node (node (node (node (lf 1006706695) (lf 15369224222) (lf 1006706695) (lf 1006706695)) (lf 53328528777233) (lf 1441187618913452064) (lf 7181459531)) (node (node (lf 43432789794827) (lf 12482797626) (lf 43432789794827) (lf 43432789794827)) (lf 127005875314855) (lf 58829174300683) (lf 16443613405)) (node (node (lf 1237015) (lf 133055940280416) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 48934106488855) (lf 3227973)) (node (lf 32437673615371) (lf 100617327796375) (lf 1810589) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 1597603) (lf 11208417415) (lf 11208417415)) (lf 88521223381137) (lf 1728707) (lf 1657386792527921200)) (node (node (lf 96217938911367) (lf 123158187999296) (lf 96217938911367) (lf 96217938911367)) (lf 11342766217) (lf 1695823) (lf 3449251)) (node (node (lf 118207768879251) (lf 16643981418) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 66526963769431) (lf 3342675)) (node (lf 12550627475) (lf 66524279136281) (lf 123709823844512) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 16643981347) (lf 1812062219) (lf 1812062219)) (lf 319523) (lf 47834057990151) (lf 133605831098546)) (node (node (lf 792721505079378060) (lf 15435874371) (lf 792721505079378060) (lf 792721505079378060)) (lf 837765199746654370) (lf 7584096329) (lf 3178789)) (node (lf 7896026205551489900690) (lf 133603213615283) (lf 123709622493337) (lf 3359079)) (node (lf 1302559) (lf 136902151184565) (lf 1612345848116068390) (lf 10201415704))) (node (node (node (lf 95117487743115) (lf 136351119769646) (lf 95117487743115) (lf 95117487743115)) (lf 1482925) (lf 1646665) (lf 1693419988130267224)) (node (node (lf 10403111059) (lf 131955220676686) (lf 10403111059) (lf 10403111059)) (lf 1360113478899417126) (lf 7852433491) (lf 3326259)) (node (lf 101715094446217) (lf 7852236853) (lf 14765670602) (lf 3342709)) (node (lf 87421510402190) (lf 3959775259) (lf 108807456308923179341512744) (lf 10469851164))))) (node (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (lf 53328528793629) (lf 12550750362) (lf 136905372803273)) (node (node (lf 112710479126669) (lf 113261912113206) (lf 112710479126669) (lf 112710479126669)) (lf 30239724216359) (lf 598025) (lf 136905641238713)) (node (node (lf 14161436819) (lf 15369683030) (lf 14161436819) (lf 14161436819)) (lf 11879702699) (lf 7852433429) (lf 3522871)) (node (lf 6789122479188201341064) (lf 12416622741) (lf 1810525) (lf 3473785))) (node (node (node (lf 4764852231) (lf 136350046027806) (lf 4764852231) (lf 4764852231)) (lf 53330676293649) (lf 12953518256) (lf 16175177901)) (node (node (lf 87420906365067) (lf 12483076154) (lf 87420906365067) (lf 87420906365067)) (lf 8486322024707362447522) (lf 13893197963) (lf 16376496348)) (node (node (lf 30238247673863) (lf 16108003440) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446929) (lf 119311441748119) (lf 3211591)) (node (lf 10671595675) (lf 101167352037526) (lf 15101304989) (lf 13087408144))) (node (node (node (lf 40133852274697) (lf 15033172003) (lf 40133852274697) (lf 40133852274697)) (lf 123708011454621) (lf 1679555) (lf 1990771)) (node (node (lf 7600842271574581174406) (lf 131954281152576) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12416524425) (lf 13893165199) (lf 3244303)) (node (lf 118207768879239) (lf 132504104607889) (lf 66526963769369) (lf 3539287)) (node (lf 51131384569877) (lf 66524816023577) (lf 827491) (lf 100065759117336))) (node (node (node (lf 10403029131) (lf 11677491246) (lf 10403029131) (lf 10403029131)) (lf 1400995) (lf 127008023060679) (lf 16712114419)) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (lf 4094009387) (lf 1728595) (lf 3162407)) (node (lf 84628054252200188107210772) (lf 6863008549520194945170) (lf 136903761928345) (lf 3211625)) (node (lf 1288047087694561294) (lf 136901614182553) (lf 15638257863) (lf 10940022812)))) (node (node (node (node (lf 1204363) (lf 105563719991326) (lf 1204363) (lf 1204363)) (lf 35736342749201) (lf 35738222026797) (lf 9150666052579048063144)) (node (node (lf 918828892453707914) (lf 15369420854) (lf 918828892453707914) (lf 918828892453707914)) (lf 56628003266567) (lf 15638012103) (lf 136905574121656)) (node (node (lf 86321931657363) (lf 133055269191766) (lf 86321931657363) (lf 86321931657363)) (lf 11745452175) (lf 14832836821) (lf 3440961)) (node (lf 7969822190145161576584) (lf 1499191) (lf 15101305045) (lf 3219847))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (lf 123705863954589) (lf 1597507) (lf 1974479)) (node (node (lf 113809185431687) (lf 131953878499386) (lf 113809185431687) (lf 113809185431687)) (lf 3825541159) (lf 14832738507) (lf 3195139)) (node (node (lf 47832446984211) (lf 16644874360) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 972895731106496662) (lf 3440975)) (node (lf 10537361547) (lf 31339772813337) (lf 6510321697) (lf 9664503824))) (node (node (node (lf 92919001325703) (lf 15436374118) (lf 92919001325703) (lf 92919001325703)) (lf 123708011454609) (lf 1876169) (lf 134706483716307)) (node (node (lf 3288473615) (lf 13826023502) (lf 3288473615) (lf 3288473615)) (lf 1400875) (lf 6510207049) (lf 3522841)) (node (lf 118209782145171) (lf 8855301943827497287824) (lf 123709622509769) (lf 3440993)) (node (lf 121506572230797) (lf 106115288719529) (lf 1908965) (lf 13087473688))) (node (node (node (lf 11476787339) (lf 123156980039726) (lf 11476787339) (lf 11476787339)) (lf 10773348927599370633250) (lf 118211393151111) (lf 16443662517)) (node (node (lf 3422773267) (lf 16644595832) (lf 3422773267) (lf 3422773267)) (lf 15906218155) (lf 16309199059) (lf 3440943)) (node (lf 119307280507029) (lf 3825639475) (lf 9150562459341049888920) (lf 3375473)) (node (lf 88521357582479) (lf 9150449853405299277976) (lf 127008828350631) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 117658348077086) (lf 1597587) (lf 1597587)) (lf 35736342732825) (lf 11658617006051033448476) (lf 7315742819)) (node (node (lf 43432789811215) (lf 133053121708086) (lf 43432789811215) (lf 43432789811215)) (lf 100617059377319) (lf 15638012041) (lf 942187)) (node (node (lf 954848893111279762) (lf 126458870415456) (lf 954848893111279762) (lf 954848893111279762)) (lf 62125695688749) (lf 14832803989) (lf 3547567)) (node (lf 17044376608779) (lf 1396146124410372118) (lf 1810645) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 106113677910161) (lf 811075) (lf 1695919)) (node (node (lf 96217938911371) (lf 13087801408) (lf 96217938911371) (lf 96217938911371)) (lf 7046897705) (lf 14832738445) (lf 3293443)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607919) (lf 118211594469526) (lf 3211601)) (node (lf 102815008776331) (lf 66524816023607) (lf 123709823844512) (lf 131951059927056))) (node (node (node (lf 110512261177481) (lf 16107462768) (lf 110512261177481) (lf 110512261177481)) (lf 8265006124671624773776) (lf 1630279) (lf 134156727894194)) (node (node (lf 97316510998665) (lf 15033983072) (lf 97316510998665) (lf 97316510998665)) (lf 102816082665643) (lf 7583948817) (lf 3473695)) (node (lf 118209782145159) (lf 102816619602099) (lf 119311441666201) (lf 3539297)) (node (lf 990879889489084556) (lf 136901614297257) (lf 57731273252903) (lf 10201374744))) (node (node (node (lf 13624500363) (lf 11677810734) (lf 13624500363) (lf 13624500363)) (lf 1417385) (lf 8486430125394151096454) (lf 9150688575524852891828)) (node (node (lf 10403094675) (lf 15369617486) (lf 10403094675) (lf 10403094675)) (lf 1062946280693907596) (lf 16309182611) (lf 3162419)) (node (lf 101715094462601) (lf 4094107701) (lf 14832787611) (lf 3195253)) (node (lf 87971601793174) (lf 4094124059) (lf 66528037642343) (lf 123155772080156)))) (node (node (node (node (lf 2617319431) (lf 126454441230366) (lf 2617319431) (lf 2617319431)) (lf 53330676293661) (lf 1441187618913386528) (lf 7181459499)) (node (node (lf 43433863536651) (lf 13087752250) (lf 43433863536651) (lf 43433863536651)) (lf 100617059360903) (lf 12175328511995280900106) (lf 16376496348)) (node (node (lf 17044108140563) (lf 136354475212896) (lf 17044108140563) (lf 17044108140563)) (lf 62125695688721) (lf 1540279456911474758) (lf 3260741)) (node (lf 10404224881745549475850) (lf 828762948696850582) (lf 15101305045) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 13825064995) (lf 13355901063) (lf 13355901063)) (lf 106113677893785) (lf 1859779) (lf 16175177961)) (node (node (lf 113810124955783) (lf 12885729344) (lf 113810124955783) (lf 113810124955783)) (lf 15637749927) (lf 1504245711217672206) (lf 3482023)) (node (node (lf 87421443301511) (lf 133057014022256) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833297) (lf 53332287348761) (lf 3359063)) (node (lf 12550627467) (lf 35737953542169) (lf 1859683) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 16644333688) (lf 2885804043) (lf 2885804043)) (lf 352291) (lf 98530627489893313900199942) (lf 2007157)) (node (node (lf 792721505079378056) (lf 15436636262) (lf 792721505079378056) (lf 792721505079378056)) (lf 783720904639398026) (lf 6510157841) (lf 3195173)) (node (lf 7896026202252887867526) (lf 102816619585683) (lf 136903762026649) (lf 3424615)) (node (lf 17044242358287) (lf 136901614280857) (lf 1612345298024710182) (lf 131951596797976))) (node (node (node (lf 95118293049483) (lf 102266795671606) (lf 95118293049483) (lf 95118293049483)) (lf 1876141) (lf 598087) (lf 1693419988130267192)) (node (node (lf 12013723795) (lf 133054732320846) (lf 12013723795) (lf 12013723795)) (lf 1360113478899417102) (lf 5704933397) (lf 3359031)) (node (lf 119307280490633) (lf 7852171285) (lf 120960373571738) (lf 3252619)) (node (lf 1318945) (lf 102816351084699) (lf 108807751456828358694338600) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ba4a2c4f10a59 0x21924a3c7ad063e 0x1e8a4a4c31f064e 0x25264a4879d063a) (w 0x252e21884370bb1 0x253612e82630bb5 0x1d724a7c09505fd 0x1e44369475d8f22)) (q (w 0x78c4a8c70d0da7 0x25563c286ee92a7 0x255e48b85f7123d 0x1f7a4acc7910e19) (w 0x256e4a0891b0a8e 0x1d8433f86bf0f0d 0x1c5636187148f0f 0x1b04389495d8842))) (q (q (w 0x10124afc6d90842 0x1e143c149618326 0x19fc4b2c70f12c7 0x1a04361878a92cf) (w 0x155c22a49698db6 0x25b63c886ec92d7 0x1d3a4b7c6d30f01 0x19f24b8c7830f0a)) (q (w 0x1b4c3a649738bee 0x25de3c8878092eb 0x1e0e35e87830d01 0x1e024bcc7910e99) (w 0x25cc2ec897b8eba 0x138c3d9497d8bee 0x138c3cb497f9266 0x1d2c37149819046)))) (q (q (q (w 0x260e221826f0e42 0x1bb23b0c6bf0ec1 0x25dc37f46ed92b2 0x1e1e3c385da92b3) (w 0x1ed24bbc3ab0745 0xd8c1d1498589c6 0x1b6e36186da930f 0x1dba4c4c28d05f9)) (q (w 0xc74210498b92da 0x1bc43b986d6931b 0x264608e83a2931f 0xbfa4c9c1470a69) (w 0x83c3d642d385a6 0xd9400c49958426 0x8e40fd499784d2 0x1bde3c686f69333))) (q (q (w 0xe424cdc15503f9 0x263c0f2499d876e 0x83409181e6933f 0x268e1c083669343) (w 0x7ea4d2c2ef0d41 0x164c45e49a78476 0x26ae33386589353 0x26b620f895103cd)) (q (w 0x7ea4d7c3db0505 0x50c0fb49b18286 0x26d6404886d1367 0x26de46988450031) (w 0x1d4a4dcc3d5030d 0x26ee38987538eaa 0x10b2398c7730e61 0x1d5439947738686))))) (q (q (q (q (w 0x1af635e87008e67 0x20de45b88370031 0x212642488d70031 0x20ce44f88330031) (w 0x16e244fc1a10346 0x158c2ae84550b46 0x167c22a49bd8b76 0xbcc21549bf8b46)) (q (w 0xf844d749c18d4a 0x270e25388b8935f 0x27162cc84a10b05 0x16e24b5c54d12d5) (w 0x1afc37849c78b26 0x272638883010de3 0x17444e5c5d30d41 0x22e431b8864939b))) (q (q (w 0x4c00b81c0939f 0x2136426801893a3 0x274e21d843d0af9 0xe524eac7910dfd) (w 0x259434049d792b2 0x276e4ea870c93b3 0x1b0438249dd872a 0x278636c839513bf)) (q (w 0x278e2e885d30d3d 0x1b543a0c7850e81 0x1cfa4f3c52313cb 0x27ae3c089e98f22) (w 0xe5a4f6c6bd0da9 0x624f7c6d913be 0x1bd2417c885105e 0xca421546c38d86)))) (q (q (q (w 0x22241db89108deb 0xa841d449f19176 0x27d62cc845493e7 0x222c444853d1131) (w 0x27e64f4874c93ef 0x247a360c6c10db1 0x1b6644588bd076e 0x27ee0db80b903f1)) (q (w 0x7824fec1b70031 0x1ad437c41e193ce 0xa0a35ac6e106aa 0x110a4ffc907108a) (w 0x9a42014a018e32 0x27344d74a0384ce 0x1aec37249af9406 0x1cfc29146bb84de))) (q (q (w 0x1cfe05b81f88dcb 0x6cc501c13903ed 0x281e3338690940b 0x211642288d313f9) (w 0x100a4fec1bf080d 0x195a504c42705d6 0x107a505c5cd0ba6 0x6ec0fe4a0d9376)) (q (w 0x21bc16d8848941f 0x284e27985309423 0x285613282690751 0x285e0db80b703f9) (w 0x286621c843d0a6d 0x195a50dc337084d 0x272420f4a1d8cce 0x28860da81f6943f)))))) (q (q (q (q (q (w 0x1a4c30389bf0b69 0x2896333868c9447 0x1b5a513c9bf0b71 0x1d843a14a298e62) (w 0x1c064aa87009457 0x10a24aac33d0855 0x28be1e88a2d849a 0x79a23cc43908f1)) (q (w 0x129c2be4a3193ce 0x22ac20887fa9467 0x28de2fb85dc946b 0x6251cc95f03cd) (w 0x6251dc82b10d2 0x46a50aca19142a 0x28f607b8517039a 0x210646788410031))) (q (q (w 0x195251fc3830235 0x79a520c5cd0ba6 0xaa2521c301131e 0x6643fd42a984ca) (w 0x100a522c8ab103e 0x174c3474a4786ae 0xd7c1d14a498b9e 0x1afc3b84a4b8276)) (q (w 0x21b429e887c949b 0x9dc13e83ec949f 0x294e18d842094a3 0x94a4c5c98b0c79) (w 0x8a40fb4a558362 0x14ba52cc14314af 0x9f41f54a5b89d6 0xaec1534a5d84ee)))) (q (q (q (w 0x10e421e852e94bf 0x298e4b5852e94c3 0x100a532c4eb08a9 0x62533c2cf06a2) (w 0x1012534c153029a 0x1e343554a6b8702 0x9bc00286dd14db 0xb5616882d514df)) (q (w 0x46a538c5470d01 0xedc4624a738a26 0x1bb420f4a75927a 0x1aac0024a7785fe) (w 0x1bc417e46ab8d5a 0x29e60da88488d5b 0x29ee1ca89590d05 0x29f61da83b70fc5))) (q (q (w 0x2192153c265054d 0x160253fc861076e 0xef43404a818376 0x29c61de8a709507) (w 0x7ea542c28d0bbd 0x276c4ce4a87817e 0x1082545c4211513 0x138c47e4a8d876e)) (q (w 0x2a462fb8682951f 0x1afe3b886bf0e21 0x1f7a3b8c65f0d45 0x138c4114a9389c6) (w 0x2a5e1db880e952b 0x2a6645b83b711dd 0x27d254dc4e30f55 0x2a762be89f58b2e))))) (q (q (q (q (w 0x19da4c5c98b05fd 0x276c1c94a9f8a22 0x101a551c41d1543 0x161c3b84aa58aee) (w 0x2aa60de8580954f 0x13e2555c46313e9 0xf3c2134aad8a1a 0x2ac631186a4955f)) (q (w 0x1612559c5150d49 0x1ce255ac43b087a 0x2ade38c87398f1a 0x1f5255cc65f0d01) (w 0x8ec0fb4abb8252 0x2afe2c985b4957b 0x2b0605f80c11475 0x2b0e43c831b0f6d))) (q (q (w 0x2b0a562c2f9063a 0x14242da4ac39292 0x2b261de88ca958f 0x14c4231854908a9) (w 0x118c29a4acb8a6e 0x13c42c24acd8a9e 0x1d7e3c2875e959f 0x19fa568c59108a9)) (q (w 0xef42fb89d793ae 0xf4020853695a7 0x2b5e287845495ab 0x2b6601c80410991) (w 0x115256dc1b503f9 0x115256ec511092a 0x14da56fc5490a9e 0x8bc2dc4ae188de)))) (q (q (q (w 0x2b9638082fc95c7 0xfba573c56108a9 0x2b7c2da4ae984ee 0x2bb62a1868095d7) (w 0xd361a782770699 0xfa21a7c3510815 0xb243084aef8702 0x19fa578c68d0d22)) (q (w 0xaec1544af38cbe 0xea457bc3a315eb 0x1f3c3e1801895f3 0x9f41a5842a8f87) (w 0x29b438c4afb84f2 0x10a238cc443000a 0x18d42e14a6d9346 0x1fe03f81d095fb))) (q (q (w 0xfb2138c2710031 0x2bfe21584290582 0x195a580c0a703f1 0xd841d44b038b7e) (w 0x11442b785ba960b 0x17d43474b078896 0xd842054b098756 0x2c3626b890c9617)) (q (w 0x1a32572cae5072d 0x8e40fc4b0f8c1a 0x17342e14b11814e 0x9ec02b84548b87) (w 0x11d6246847480af 0x14c2506ca0d0b61 0x25ac4c94b1389e2 0x2c5628a86549327))))))) (q (q (q (q (q (q (w 0x281258bc4ef0b02 0x14fc2d84b19846a 0x2c762c986a29637 0x2c7e34682c90d21) (w 0x2c8629b848d0a61 0x2c8e1c989db0841 0x2184592c0950f3d 0x1ad635a826e964f)) (q (w 0x1482594c3750c9a 0x16c2595c1e313ca 0x161c0f18b2d92ea 0x2b3c597c57d0326) (w 0x12bc2c04b3189e2 0x4940f14b338b0a 0x2cde1b0865c966b 0x12a259cc24f0b71))) (q (q (w 0x2cee2c0857d00ea 0x2cf61c989ed03cd 0x2cfe1c286530ced 0x10125a0c9d90839) (w 0x8fc2144b438376 0x158c2ae8454968b 0x156e2ad8ae68abb 0x78a573c3850805)) (q (w 0x14fc4f34b478332 0x1ef25a4cb35024a 0x14da5a5c7930406 0x8c40fd4b4d88da) (w 0x2d460d381f8969f 0x7ca5a9c4d310dd 0x1d125aac0a70462 0xe4a4efc39313be)))) (q (q (q (w 0x27b41c94b5786a2 0x79a5adc1e316b3 0x21e25aec52113ca 0x279c0f14b5f89a6) (w 0x1fa25b0c13513cf 0x83410c88090346 0x2d962a385b096c7 0x3625b3c3410859)) (q (w 0xae41544b6980f6 0x2db610387e896d7 0x1b925b7c20d0f89 0xeac5a046e58f22) (w 0xa6c1ea83a68f23 0x1c8e391844296e3 0x78a5b9c04b030d 0x2db60c981b116da))) (q (q (w 0x1bfe2d889790dfd 0x26f24bcc0b903f9 0x1d543a24b75849a 0x1c1e38b87068e8b) (w 0x2dde296803f0a61 0x7ea5bcc5110b69 0xb242164b7b846e 0x2dfe4df86a296fb)) (q (w 0x109a5c0c5390b69 0x1c1c1cb4b838686 0x2ddc23b852c970b 0x1e740598808970f) (w 0x2e2e29c85b09713 0xaa25c6c5510b69 0x2e3e1d083a3007a 0x16d25c8c13503c5))))) (q (q (q (q (w 0x1d2c3bd4b93896a 0x2e5622186650e42 0xe9a5cbc5f70bb1 0x1d042904b998582) (w 0xf3c1d04b9b8e9e 0x1c7638e8442973b 0x1f125cfc6010d19 0x218453f83bd049a)) (q (w 0x2e8e333869e9743 0x4f45b7cb6f1011 0x21a4415801914d2 0x2e9e15f8610974b) (w 0x2ea64358b5310f1 0x15ca5d5c1250f89 0x2eb629685370292 0x2e22390c7210885))) (q (q (w 0x625c4c213044e 0x29a40fd81a10156 0x20243f4879d0346 0x84c10f8227136a) (w 0x146c434882b03fe 0x13a455b84429057 0x2ade0df858494d3 0x1a7a5d7c1350725)) (q (w 0x259420e4bb18b2e 0x6942024bb38d06 0x2ede07f81f6976b 0x147a5dcc9bf0d3d) (w 0xf1c5a04bbb93d6 0x2efe1da8420977b 0x170a51fc0f9147d 0x9a41b545c384d6)))) (q (q (q (w 0x19de2e9867686d7 0x11ea2e2c26b0b89 0x10e4239447b8872 0xda6134836888e7) (w 0xb8216ec26705b9 0x99c16f42e184ce 0x13e621e84f885bf 0xd9a23bc43908ed)) (q (w 0x99c171436784d2 0x18ae2e8862a85c7 0x183a254c43b0951 0x173c308460f8b9e) (w 0x18562e786148c23 0x268a309c5cf0c25 0x106456149a384d2 0x2b0605c8ac09587))) (q (q (w 0x2b7252fc26514bd 0x10f45564add8ba6 0x2a7e2e98a9e955b 0x11d257ec26b15f9) (w 0x174c59f44758872 0x17f62e485fc967f 0x127a332c5cb0cc9 0x17242ff449f8866)) (q (w 0xd5613083548bff 0x13a2148c25d0521 0x97414a44e9886a 0xa4e12e8292852b) (w 0x117a230c43108c1 0x98c2e0445f8862 0x17060a28b7084c7 0x2ca2536c26914d9)))))) (q (q (q (q (q (w 0x28645654b298b96 0xb5612f82d49597 0x12511ca491445 0x1ae400246b78d6e) (w 0x1abe35780048d73 0x12358c6b10009 0x1b7413740058d66 0x1b7636f826e8d67)) (q (w 0x9ba36fc6e104dd 0x1c6c221426f8dc6 0x110e38f84428dc3 0x1b32365c7850d95) (w 0x1c5c36746cd8eaa 0x1b8e3c687248d9f 0x1dda373c78d0dcd 0x1e3c35747178f1e))) (q (q (w 0x1b763c786dc8d5f 0x1ac2370c78f0dc1 0x1dfc38e46b18efe 0x163b680048e37) (w 0x110a36fc76d0dbd 0x1d2c36244438eda 0x1c763a587288d8b 0x1c8235bc74b0d6d)) (q (w 0x1c2c37e471f8e96 0x1ae638586b88dfb 0x62132c2650031 0x9ac00c427584ea) (w 0x96e12d801884d7 0x62133c2670031 0x9cc00c426984d2 0x1c2e41d801884e7)))) (q (q (q (w 0x62390c84b0031 0x213c00c4725900e 0x1d2e42d80188e53 0x623aac8570031) (w 0x217c00c476d8fce 0x1dfe42980188eef 0xa0a00cc79b0031 0x44141400b8016)) (q (w 0x5600a82828023 0x98a141c83d0505 0x2132131c5c7086e 0x10fc2e1478591b6) (w 0x17162e685c48f1b 0x2cfa3c7c5cd15f9 0x10fc135479b8a1a 0x96e41c825a84d7))) (q (q (w 0x1c82385c42f0e15 0x236c141472191b2 0x1c9640987248507 0x1d2a394c8df0e51) (w 0x239c3aa474b91d6 0x1db63f8876c8eab 0x1dfa3bbc8ef0eed 0x1e9c00c477f91c6)) (q (w 0x1f9e1308b288033 0x1c7a403c20d1691 0x25ca41cc5410a76 0xe6c4d1483b9776) (w 0x106e20d867e907b 0x13bc2c78b790ca9 0x21a42e1887308aa 0x213601982a89097))))) (q (q (q (q (w 0x9a2427c0390751 0x16e2429c0110016 0x104420e48578b4a 0x217e01b815e90b7) (w 0x2be246cc07305bd 0x101246dc0090202 0x1c5420f49a3820a 0x2ca635b86fa95fb)) (q (w 0x15f459fc4b10d49 0x160a5b8c5911693 0x277c2904b79894a 0x15bc11a8809026a) (w 0x16e42da8ba10a72 0x11441a8836110c2 0x21b4273884b0b22 0x14825ddc87d09e2))) (q (q (w 0x4d45e0c68113d6 0x20241d188611742 0x15bc0c2823502ea 0x197c2dc85b50a72) (w 0x21a42e18bbb0cae 0x21b4273859108a2 0x21f44258b7109e2 0x2e8634d88629097)) (q (w 0x15ba425c8771096 0x199c58e4bbb846a 0x9ba425c84b1787 0x142c58a48399072) (w 0x195c286865c962b 0x12fc51481e4978b 0x2f26319886a978f 0x11542c784bd1675)))) (q (q (q (w 0x212c5e4886910e6 0x21cc22a858f158e 0x9142dc4ac790d2 0xb7a5e6c5a51797) (w 0x25943414bcf80de 0x2c51d49658842 0xcf45e8c011002a 0x10a421583e107b6)) (q (w 0x135c4354bd390e6 0x2f5e04881e497ab 0xe8a581c3511605 0xe825ecc3630296) (w 0x18943524bdb8bca 0x21e43198bd497bb 0x15bc125879d17ba 0x16d42dc84511096))) (q (q (w 0x28ea425cac70b22 0x2d225eac14f02ae 0x2b1c2c8884b09e2 0x2f7e15c83a09097) (w 0x64c5f0c4e70b01 0x10125f1cb350a42 0x16445c64be586c2 0x2fa60928b2a97cf)) (q (w 0x2fa440481bb1741 0x1f140ff819310ee 0x16d427385390aca 0x12c42be85830b72) (w 0x212c5f3886d1746 0x14da425cac70b22 0x4a45e04ac788e2 0x2f0628686a29743)))))))) (q (q (q (q (q (q (q (w 0x2e825f3c1290a41 0x8245ae4ba1877a 0x1a025aec543024a 0x2fb63c08beb8ee2) (w 0x1d9c2fe4bef93d2 0x2ac0fd4bf18dba 0x116c04b81e097e7 0x1b54325878283c3)) (q (w 0x28ea3c1cb3517d2 0x15f42c080fd00ea 0x21da5fac53116ee 0x212c5fbc87b0d2e) (w 0x2fee11a89b097f3 0x1a8a5fec11d03f5 0x64c2c04bff8ce2 0x300e0c985829803))) (q (q (w 0xf3c1a54c058936 0x236e08388da980f 0x30260c983510809 0x1952605c03b0a6d) (w 0x21cc5e84c0d8cda 0x303e10f8a0c97a3 0x14c24fcc9f90a3d 0x16ac22a4c118286)) (q (w 0x89420e45a98b52 0x20ae41587c49827 0x1e7460ac3470855 0x7fc112822310ca) (w 0x20ae112882a982f 0x63260cc1430a69 0xde43324c1b8716 0x13b432a43798d06)))) (q (q (q (w 0xde433e4c1d8cda 0x307e337865686f3 0x147c29180ed09d1 0x87c5e9886481db) (w 0x2f4e60b87c503fe 0x1632610c4b10951 0x14da2c6c71b0e92 0x10b238dc471028e)) (q (w 0x12cc06c4749868e 0x54c0a38b6e9847 0x55c5634b6f974a 0x2e962788bf4958f) (w 0x16c25fac6bb0ed5 0x1aaa4ddc41d1376 0x28fc0c64c2580b6 0x30a65c88808984f))) (q (q (w 0x30ae2be8b3f1675 0x78a616cb3f0951 0x30c608e8c2f8db6 0x2d7a619c077080d) (w 0x2cb45c84c358c5a 0x64c0dd8809040e 0x30e603b84a8986f 0x21da5cdcb9b0b61)) (q (w 0x30f64318c3b8d36 0x30fe43485c3166d 0x81c61f8b6110c1 0x6c40dd87e91012) (w 0x21d422d85810326 0x293c5fb8c35187a 0x30fc61e4c4190da 0x30fe03b82de987b))))) (q (q (q (q (w 0x303a621c1b10809 0x30cc2544c0f8822 0x218c61b8585188b 0x16642ce87e91876) (w 0x161c25e8c3d10c2 0x293c5fb8c351882 0x30cc6164c3790da 0x1c62616c4bd0b06)) (q (w 0x12b42c484cf013a 0x81c09685b103ca 0x1fa4404801b16da 0x6fc0d881bb1476) (w 0x1a6c4318c2d0326 0x20a4433887110ee 0x1d3c3a386db09ee 0x116c273851f0e82))) (q (q (w 0x293c61b8bf710ea 0x1fa2414c86d186a 0x16c443c859d17a6 0x1d3c414858709a6) (w 0x30dc273851f0e82 0x21b461a887508b6 0x11c429a4829949e 0x2fdc2788c2a90e3)) (q (w 0x2db641484bd10d2 0xd8443083bd0725 0x18b42e14bd386a2 0x1d5c3838bd30cba) (w 0x4743e28c170b62 0x21a429685370aae 0x30cc5674bd38b0e 0x170c32e8997037e)))) (q (q (q (w 0x305e278846908ce 0x305c296853917a5 0x21f4439886913ea 0x218c5fb8b5f09e2) (w 0x20a64148b6d1876 0x2db6337835d0cad 0x13e25e9c1ad080d 0xe8a60bc583020a)) (q (w 0x116c28f4c2d8206 0x30ee273851e986f 0x13e44d1c1071345 0x20a44e3886e987b) (w 0x20a45fc886e9883 0x311e254858297f3 0x2cec27c800f020a 0x112c25e88691893))) (q (q (w 0x16d2625cbf9089a 0x21bc5fc8c4b0a9e 0x20a443785931052 0x158c5d5852097f3) (w 0xd841d04bab8a72 0x64407a811a9897 0x194c58e40f5831e 0x160c61c840a989b)) (q (w 0x30e2627c1bb1873 0x313c4048be90326 0x218c59d84e7189a 0x21b43e288770d36) (w 0x16d429c854f0ac6 0x212c22584bd10d2 0x7fc414886f17f2 0x1aec3be4bf99882)))))) (q (q (q (q (q (w 0x27604e8a6e9873 0x20a4437859317f1 0x29c111879c9053 0x26d40fc8b6f0f8a) (w 0x7fc436880903ee 0x2fe62348534936b 0x1a7a620c3d3084d 0xe041b54c4d8c4a)) (q (w 0xa94627c3a9074e 0x152c22a4c5182a2 0x55c438454b8aaa 0x159c2af845498a7) (w 0x30066008b908abf 0xf942164c5589ce 0x305e60b857c98af 0x1a3a62cc1ab0b01))) (q (q (w 0x2d7a62dc673079a 0x19cc3514b5f8c4a 0x317e04780da98bb 0x100c203810306d1) (w 0x318e1af83a898c3 0x1814632c3d70d25 0x31a6029818e98cf 0xf9c3e2812910c1)) (q (w 0x13dc32e4c6b87ae 0x31be09181e298db 0x31c625a84b10af9 0x152a639c5991745) (w 0x152c63984f118e2 0x31d60dd840698e7 0x4d45e88809134a 0xd84430839318d6)))) (q (q (q (w 0xeac33383510702 0x30d661a886e98d7 0x27d422a8b5f1745 0x218c635868f0926) (w 0x147c3a387070d36 0x195432b84e70a12 0x30d443a85c308b6 0x199c43b8c7310da)) (q (w 0x2fdc43988690a72 0x7e25afc86f1052 0x84c3f488090362 0x1a8261ac1ff043e) (w 0x18945d14c778c4e 0x2e8e27789f508aa 0x180430385c30caa 0x21cc4348b5310f2))) (q (q (w 0x2fdc5af86670d1a 0xd845c74b539052 0x31e6003815896bf 0x2fdc4258561157d) (w 0x7e2414cb531052 0x18425a9c0b30456 0x2dbc0fd4c7b858a 0x26d43ce8b630166)) (q (w 0x7fc10682231012 0x69c05981f8936b 0x88c40487e90f3a 0x1fa60ff820d0432) (w 0x305a4dac51b1369 0x19c45784b638942 0x143422a4b6f889a 0x2bc0548a3a98fb))))) (q (q (q (q (w 0x2f9e29f8be698ff 0x2d8a5ffcbff08a9 0x2e2461a4c8188a2 0xfc01a818c9713) (w 0x16a42c14c3588f2 0x147c01584609907 0x1e6c353402b8a42 0x25c64b885b08d4f)) (q (w 0x321619083250d75 0x4d40f34c878842 0xeac2148a7e9913 0x323612184289917) (w 0x1952647c3d30851 0x18cc2e18c9189e2 0x199c414886b10d2 0x2f22649cbf710fa))) (q (q (w 0x2b045074bc99052 0x218409a88091583 0x1484431811d06c2 0x195c27381070d36) (w 0x27a45e485c30caa 0x20a443588690e9a 0x2b5a64ac8770cce 0x15d43514c97895e)) (q (w 0x219264dc6671933 0x218c6358b890852 0x147c3a387070d36 0x31fc64d84c908ae) (w 0x195432b84e7020e 0x138c3ce8bc90b86 0x21b464a85b103fe 0x21f433388771926)))) (q (q (q (w 0x21bc414886b10d2 0x2cc2635c87917ee 0x1f142538809136a 0x21ac0a48bd502aa) (w 0x1602598c11d1052 0xcec4d74bd58206 0x1e74649c4290856 0x20ac27187c510ca)) (q (w 0x1d4c2d881ff136a 0x25cc34d878910c6 0x21dc2e186550cbe 0x20a4435886909e2) (w 0x2022415c87510f2 0x4a409a87c50466 0x14844308a7f1916 0x195432b84e706c2))) (q (q (w 0x25cc34188630cbe 0x1d3c4f489630d36 0x21924dac5f70e9a 0x1a6c4318b891926) (w 0x1fa427187c50f3a 0x170c4da85b103fe 0x21d4415886d10ee 0x21ac4348c6b1792)) (q (w 0x21e45fb886f1052 0x13d40a785308fd3 0x19a633486549057 0x219630189f50d45) (w 0x14e4346887310d2 0x21f45fb86670fd2 0x218c55286a2936b 0xe045e889a50d36))))))) (q (q (q (q (q (q (w 0x26d42e186550cae 0x199c3488b1f10ee 0x14e45fb886910fa 0x2aac5d249b58fd2) (w 0x293c4398869128a 0x1fa429c89b50cf2 0x2fdc437882910d6 0x1fa6414886b0c5e)) (q (w 0x26d622584510ad1 0x1dea53fc66d0d45 0x13dc62c4aa58e3e 0x41407e8b4c9557) (w 0x2f46228862a9713 0x21840f1896f14e1 0x54c08e8b311012 0x40c2318a3b0a6e))) (q (q (w 0x195432e85730cbe 0x1f1431985c3183a 0x21f4250819312d6 0x31cc2be8a330b02) (w 0x21a45d284f10a72 0x1fa42c3886f10e6 0x1f16414886b17ee 0x293c439c6670d45)) (q (w 0x6ec6148860949f 0x21862c08b370326 0x115c264857b0809 0x13dc329883b18fe) (w 0x1e7436d886109ce 0x25cc43184e30f16 0x197c333887d0d36 0x170c31788790d46)))) (q (q (q (w 0x2f2443a8a4f10ee 0x21a45fb87c510da 0x161c437882910d6 0x21bc3f485af0fd2) (w 0x1e764b58c188b5f 0x7da3e2c9970809 0x4a41ca47e98296 0x13c4231852c9077)) (q (w 0x202408e8ac090df 0x139c27b8bab0a42 0x218c36d89e910c2 0x25cc34d878b0f02) (w 0x170c43c86a30cbe 0x21b4319862f10ea 0x212c2b0854f10fa 0x14e40ff887717ee))) (q (q (w 0x16bc2c985b50b72 0x16be434882910d6 0x26fa2e1c6730d21 0x20a62dd85b90ac2) (w 0x13e2425c1231679 0xbcc3504861820e 0x21ae259808c90c7 0x21d601e810104c9)) (q (w 0x14d243bc15303f9 0x138c4454a4f88de 0x192430b82629583 0x2e96271879e9663) (w 0x221a5d5c2db080d 0x6844174bc989a6 0x221c26b879e97ef 0x30a627188949833))))) (q (q (q (q (w 0x316644a84d31115 0x2252635c4d31129 0x130c2c24ac19582 0x2262261c4f30a6e) (w 0x1cc1334c7f878e 0x2f265e488949917 0x22525fbc1a317ed 0xf1c4dd4c95974a)) (q (w 0x1bb417f49bb8a8e 0x66c0ce86b8993b 0x16942d08454993f 0x10341df841c8b43) (w 0xc5418c826e9943 0x32960dd85849947 0x223c00a8011105d 0x32a60d88406994f))) (q (q (w 0x942653c00b194d 0x142432a4cab8aba 0x143c5684cad8a22 0x28c60928a3095a3) (w 0x32be0d2822f03f1 0x100a658c5870b61 0x30e43324cb386ba 0x15b422685709873)) (q (w 0xde655283788adb 0x10b22b8c88f194d 0x329e1a08aa587c2 0x10aa65ac3db0851) (w 0xd942024cb78676 0x32ee0d481d49973 0x259618e85f712c9 0x25ee341897b0bb9)))) (q (q (q (w 0x258c4b94cbd8bee 0x2bc054882e997f 0x20bc4cb8c6c9983 0x19ac32b4cc3910a) (w 0x8dc2164cc586ba 0x101c0818402998f 0xf6c1f085709993 0xdd43bd86649997)) (q (w 0x333e10e87e4999b 0x334623780af0991 0x2062669c9f50b01 0xda254ac797152a) (w 0xdc1344cd5870a 0x1b0c17f4cd781fe 0x2b6e0a68ada99b3 0x21224eec9dd0841))) (q (q (w 0x3fc1344cdb82a6 0x19541c2836699bb 0x5345104cdf8cba 0x338624684769443) (w 0x13cc671c5370a62 0x339e26b87ac99cb 0x1972674c4f10cb9 0x33ae2788655070a)) (q (w 0x1972676c2e714dd 0x33be2788ceb06ce 0x14d24eec3b513b9 0x33c62378ae10a12) (w 0x7da53cc1b914f1 0x25641c94cf3829a 0x1f4c0a687c299eb 0x33e60dc81f899ef)))))) (q (q (q (q (q (w 0x115267dc59d03ad 0xdac1d14cfd88ce 0x313c15482790576 0xa3c1448a6e99ff) (w 0x340618f87a0851f 0xbf41cb82cf069d 0x340e524892e869f 0x2efa682c3850d41)) (q (w 0x1bb417e4bbf863a 0x341e19e84268ddb 0x3426249848f0a69 0x342e38689d50721) (w 0x14dc298803b19c1 0x33fc01c8c4e99c3 0x343e59f85829a1b 0x17cc684845513ea))) (q (q (w 0xec01c8a190b8a 0x6427187549a23 0x69c2ce85829a27 0x5440a589b69a2b) (w 0x13e428585829a2f 0x346e2538d19956e 0x3476003800f02bd 0x18aa68fc65f12e5)) (q (w 0x109c3508d2185e6 0xe840a88cdc9a47 0xa3448b4d25874e 0x11542778cd29a4f) (w 0x165c5e08cd29a53 0x15725e0cab5089a 0x18a4352485790ae 0x34b624784789a57)))) (q (q (q (w 0x7e2697c48d08f1 0x135c3d04d318346 0xc744c54d339142 0x34d626988b89317) (w 0x28c3cb4d37917a 0x2543d44d398132 0x23ca69ccd39102a 0x349c4454d3b99ce)) (q (w 0x34f622d8a309a4f 0x231a69fc1350a41 0x8443d14d379a6e 0x20626a0c8bd101e) (w 0x351640a8d4389a6 0x24346a3c4d31205 0x352e0d281f69a93 0x1fca6a6cc59110d))) (q (q (w 0x353e45088150332 0x22bc41181990ffd 0x354e0918a389aa3 0x2cf26a2cd451045) (w 0x134c40a4d55826a 0x23c26acc8231aaf 0x203a6adc90d09a6 0x1d2a6aec8b90146)) (q (w 0x357e49580110016 0x358619783290015 0x358e197832910a5 0x22a4008800b1065) (w 0x359e0dd840a9acb 0x2cea6b4c1b51405 0x13543d04d6b8c6e 0x359600a8d649adb))))) (q (q (q (q (w 0x22826b7c1b7080d 0x135c40a4d7189a6 0x2c00887249ae7 0x35d640e8015103a) (w 0x20da6bbc4d70f2d 0x6cc0fe4d79817a 0x2dc6bc4d7b8272 0x30440c281fa9af3)) (q (w 0x35f64b886809823 0x7ec54380c10551 0x6cc0db88369aff 0x360e08385849b03) (w 0x3616461845b1175 0x12a26c3c23117e5 0x3062c28b330182 0x622559cab30ced))) (q (q (w 0x18c43154d8980a2 0x1a8c35082df096a 0x18c416f4d8b934a 0x145435282ef0c56) (w 0xea26c6cd8b08a2 0xe042014d8f8206 0x2a3e26a8a8e9b23 0x22940db81b31091)) (q (w 0x365611a81fa9b27 0x22bc6cbc4e30f41 0x30460a08c109b33 0x184a6cdc78f0cad) (w 0x153c5134d9d9a12 0x367e0d08cf2944f 0x33ca6d0cadf0b75 0x2dc00c4cf38366)))) (q (q (q (w 0x231a6d1c0bd0162 0x134c3db4da59a6a 0x161459984a89b4f 0x36ae05e81fc9b53) (w 0x30456d4dad82a6 0x2ad46d6826709e6 0x24e2060c2db0376 0xa7c1d44adb89c6)) (q (w 0xf741f1800a9b5f 0x29c0558a149b63 0x1a1c3224db382aa 0x36de1b484049b6b) (w 0x36e666e80c303f9 0x36da6ddc4d50f69 0x138c3dc4db794d6 0x36fe17786a49b7b))) (q (q (w 0x7e46e0c06f080d 0x18b43c64dc3836e 0x7e466b84049b8b 0x371e33386a099af) (w 0x335a6e4c45b110d 0x29cc0c34cd79b86 0x29ce09f804f031e 0x18aa6e5c4e30f25)) (q (w 0x373635186a1096a 0x61a6e7c4d50fa1 0x12dc0464dd18586 0x246a6e9c1d103aa) (w 0x1ea2673c8f319ce 0x37565478da79b4e 0x135447d4ce799ce 0x37661f1842c9baf))))))))) (q (q (q (q (q (q (q (q (w 0x376e65c81050cb1 0x196a6eec3891b99 0x2ddc0ac465b8aee 0x2b41884ddf8a62) (w 0x378e19882991bc3 0x1a3c3488493174d 0x37960ff85ba974f 0x379e40e8813137d)) (q (w 0xc746f4c5f70c79 0xcfc1a28d749bd7 0x37be12785ba9bdb 0x184a6f8c0750381) (w 0x1a82309c6450c5a 0x23645354df38ce6 0x18c43478df59b22 0x37e630389f49bef))) (q (q (w 0x19cc40e88131bee 0x1a5c4124df798ba 0x1a7416086449bf7 0x15845878dfd8d26) (w 0x182440e8813137e 0x18246fe8b1e961f 0xa34383883a9bfb 0x202440f8757102e)) (q (w 0x18c431685b10a96 0x202c32282250c4a 0xf5c160880f0f7e 0x18241d583e307ce) (w 0x14e458788190b0e 0x1e5a404c813103a 0x18bc6f6881509aa 0x2024347869d0c8a)))) (q (q (q (w 0x2c3c40c86091bfa 0x20ee34b88209013 0x2092587c3e3084d 0x1a8c333883b9076) (w 0x20266fb8d751012 0x20826f6c6991049 0x20246fbc80d0d36 0x37f621185ba9013)) (q (w 0x16024aec31312b9 0x124c30a4dff8362 0x2e8230ac68b0592 0x1a4047468b8a86) (w 0x124406f80db0486 0xf4c1d04ba18896 0x18bc31986109c03 0x22cc2a187c89c07))) (q (q (w 0x22642a187c69c0b 0x1f0c2a187769c0f 0x382e1e986929c13 0x383629e85430fa9) (w 0x38343f1853f123d 0x240c2a387d29c1f 0x384e2a387be9c23 0xcbc70ac3cf0859)) (q (w 0x52c6c787e89c2f 0x3866083836a9b1f 0x99270dc3850ca6 0x244270ec1b50372) (w 0x23c270fce0f1c22 0x26da710c7d10a7e 0x35cc4114e23942a 0x1644252857e9ae7))))) (q (q (q (q (w 0x14b42478b868aff 0x246429f87dc9c4b 0x1f8429f891c9c4f 0x38ae26987de9c53) (w 0x2a3e4818a8f0f55 0x109a716c78d0cb9 0x3fc1b54e2f8652 0x232718c3a70742)) (q (w 0x76c35280670972 0x15742dd408d83aa 0xf8c1ee8d749c67 0x31be1008c6e9c6b) (w 0x36c400880150efd 0x36c61f183dd1246 0x101271bcadb0f69 0xb6c66e4e3986b6))) (q (q (w 0x160271dc405080e 0x89c40c4e3d8b0e 0x23a4cac9950f2e 0xd042b84e3f80d6) (w 0x16542dc4e418676 0x39162d28e329c87 0x221a723c1130321 0x69c67d4e498146)) (q (w 0x157c1ef8e4699f7 0x2b462a78ad09c97 0x393609c813f105d 0x1712727c2390b71) (w 0x10fc3c745c5887e 0x21d621e88748f1f 0x345a435c06b10d5 0xf446654d1782aa)))) (q (q (q (w 0x26564ca8d409997 0x329a6a0c23f1969 0x38347084e518492 0x325e21d8c969c1b) (w 0x2ec2708c1411c99 0x544294bb18cda 0x19363268ccc90a7 0x36ba666c13f1b0d)) (q (w 0x344c94d8782ae 0x2cee4e98b3a9327 0x31425b7c45316dd 0x10f45d14c518012) (w 0x2f062298bc09747 0x29ca5d3ca49174d 0xa047254a7384f2 0x29fe2cb8a7e9b5f))) (q (q (w 0x3122147c25d051d 0xdc6884c4993a6 0x31400380c69a23 0x5740048160818b) (w 0x5761418852818f 0x29ca0b0c3651bb5 0x8944dd48538012 0x29ce177862a9377)) (q (w 0x35926edca51084d 0xdc60548a99152 0x1c00481c09817 0x4440d08dd29acb) (w 0x1dc1704111801e 0x392e1e484269ba7 0xaa2726c45b0bb9 0xe9a729c36b0012)))))) (q (q (q (q (q (w 0x6843f44e55806e 0x4414182649caf 0x20641278d769cb3 0x135c11c87a29cb7) (w 0x397e10c87ee9cbb 0x1fa272dc4d31cb5 0x2de2616c14b185a 0x2de60098d2913ea)) (q (w 0x7da72dce5b1029 0x8b42144e618282 0x2fd65fa85fe9cc7 0x992732c5ed0cad) (w 0x2662733cd25053e 0x17dc4a149998162 0x17dc49e4e69926a 0x543bb4e6b9262))) (q (q (w 0x39b6497800b0022 0x344db8d171431 0x39c62da88bc9cdf 0x23a739c50d0a61) (w 0x3f42024e758972 0x236646c84049cef 0x1a9273cc27d148e 0xd0c5574e7b8b26)) (q (w 0x39fe0a483a29cfb 0x31da740c6270d49 0x1912741c6271566 0x169456f4e858bea) (w 0x2d7c15c8c4a9d0f 0x22e04582f696bf 0x3a2618883990805 0x3a2e3dc84d711fd)))) (q (q (q (w 0x2c008801504d5 0xd5c0ae4e8d8b9a 0x3a4600a82649d1f 0x109a749c2830022) (w 0x1c22182ca47060a 0x41c20247098dbe 0xf8c19784269d2b 0x3a6670388889d2f)) (q (w 0x101274dc5f70cfd 0x2dda6c1c1bd1b06 0x65435c4e9d89e2 0x6c42c14e9f832e) (w 0xcec1a08e8e9d43 0x3a961b084029d47 0xd84625803d0745 0xa6c74783a29d4f))) (q (q (w 0x9f46ee4ea9807a 0x2ace55986a09d57 0x3ab63cd85770d45 0x14dc50c848d15ad) (w 0x2f4433b4eaf8a62 0x18aa5e8cdcd1566 0x5140c64eb198e2 0x395601c8e549d67)) (q (w 0x3ad62a8856502b5 0x3ade5e882f31565 0x38f275cc31f0f2d 0xa747474e3d89ce) (w 0xb7a75dc3a3074e 0x116c40a4ebd801e 0x150c0948a7a9d7f 0x18d416f4a7b877a))))) (q (q (q (q (w 0x1dc5674ec185de 0x54c67b4ec380e6 0x543e14cf78a36 0x1f6400587d90022) (w 0x44005877e9d8b 0x3322763c923002a 0x2c1334ec985ae 0x2c4204ecb802a)) (q (w 0x3b3647b80150022 0x3b3e47c828d110d 0x3b4635086430d1d 0x22a4769c69b1d8d) (w 0x1a5c2d8891c9dab 0x3b4676884269daf 0x546af86971d8d 0x3b442e986670ce6))) (q (q (w 0x2e0e213833d1706 0x201a768c6670d1d 0x1a1c3504ed988b6 0x1a246fe86449db7) (w 0x37f65c18edb0d42 0x156c346869d0b69 0x189c14185d10c4a 0x2e0c1ee83e31bfa)) (q (w 0x1a1c3038b7e9db7 0x174431382831db6 0x2e0c1f183dd1bfa 0x1a6c20188a896ff) (w 0x540058ec704ce 0x189c141801102ba 0x2e0c1f183dd0ba2 0x357c34b8db09bfb)))) (q (q (q (w 0xa0c7468269143a 0x36c65c183dd07c6 0xf746d889cb0015 0x36c66fe8b8307c6) (w 0x37f46d889cb0021 0x272e5c183dd07c6 0x3b1c34b8c911255 0x1a34229856b1d1a)) (q (w 0xf945bf844f0b9e 0xf8c4e580150ba6 0x36a24e5cb8307ba 0xb8c0454b7f820e) (w 0x36c604c88fe85c7 0x3b6e34c86971159 0x3b7609a81230fa5 0xcf45c18db50d41))) (q (q (w 0x21224e5cdfd1396 0x36d600880150016 0x37f610e82190f25 0x1f2440681251145) (w 0x1f1c09288889dbf 0x8343d64edd9dba 0x4400c4ee18412 0x36d648a8db49dc7)) (q (w 0x290a6afc0151abd 0xa3449b4ee5851a 0x3abc2c04ee79132 0x2512774c4f11666) (w 0x3892775c48f0926 0x178c07f8269094e 0x2c5474e89450cb2 0x3bac22a8c970a2a))))))) (q (q (q (q (q (q (w 0x2ccc55a8ee9159e 0x12fa28ac4f10b02 0x2c5622d85e38146 0x10aa776c1350729) (w 0x4d44f74eef846e 0x3bce66e85309de3 0x2c0a324c6490bb5 0x19fc4ce85db0cbe)) (q (w 0x2c0e4b186bd0ebe 0x7da77ac2cf05f9 0xc7420f4ef7806e 0xed4105841c9df3) (w 0x3aa675483a69df7 0x3bf609e814704cd 0x28e277fc0a31485 0x1df2780c31b012a))) (q (q (w 0x173c34646fd8dfa 0x25244634f038ba6 0x234c2ae4949958a 0x154c48387f50b4a) (w 0x3641618348958b 0xcd42154f0581ba 0xf7c1f38ecc9e0f 0xed45508bbe9e13)) (q (w 0x3c3607f85309e17 0x2ba2787c78f05bd 0xbcc06e4ae984fa 0x2540f24f1185ea) (w 0x3c5611d81f89e27 0x26da78bc095102d 0x7da78cc1f90346 0x3c6e0d28cd799ae)))) (q (q (q (w 0xe9a78ecc850ef9 0xec435d4f1f828a 0x6945a94f218776 0x3c960d489b69e47) (w 0x280a793c1a90809 0x4745824a038342 0x3cae27b8aa89e53 0x792796c0b103f1)) (q (w 0x68c5804f2f8146 0x6941168cd69e63 0x3cd605e89b69e67 0x38ca79bc5650d21) (w 0x1eac3fa8f39979a 0x84c10782051206 0x1f4c469890703fe 0x6840f94f3b8416))) (q (q (w 0x15946a341f38272 0x3cfe1f089fe9e7b 0x2d8a7a0c4e31205 0x1eaa5b1c4510b22) (w 0x135c4784f439e82 0x3d1e26a88f09e8b 0x27fa7a4c1310d55 0x10a419783290702)) (q (w 0x8dc7a14f4b8856 0x228c34d890a9e9b 0x3d4617881d09e9f 0x16e22a2c5450e45) (w 0x156a7a9c5a70482 0x16642af4f558c4a 0x23c27abc6670d22 0x1a743464f598c6e))))) (q (q (q (q (w 0x3d761ed8a2c9eb7 0x2a927afc3890d45 0x2e043414aa58466 0x3d260958f489ec3) (w 0x16ea7b1c3dd0851 0x3d962dc85a50ab6 0x1ada3bcc7790cc9 0x205a7b3c0a10136)) (q (w 0x17142f94f699dba 0x3db64c782fe9ed7 0x3dbe1a2833f13fd 0x26da7b8c3890d41) (w 0x124c63d4f738276 0x1a4263dca071da2 0x316c33986110926 0x3dde1ac8c1e9eeb))) (q (q (w 0x19927bcc11d0319 0x140633f86830a02 0x1a927bdc6731b99 0x159c3494f7d8b3a) (w 0x31b27bfc3d90c06 0x2ab434f4c6d86c6 0x17dc20d8de89f03 0x2c7454f85b48837)) (q (w 0x3e1611c87aa9f07 0x1fd27c3c11d074d 0x92c2dc4f89848a 0x3e3611c89c69f17) (w 0xbfa7c7c08503b5 0x10727c8c31b0132 0xedc3f54f93876e 0x2ca659483549f2b)))) (q (q (q (w 0x2f4a7cbc31b1519 0xbac2034bd385b6 0x302660483929f33 0x3bb27cdce8f0809) (w 0x1b440cf4f9d93da 0x6fc205419f8d62 0x79c4c783028da3 0x9927cfc2cf131f)) (q (w 0x1a5c49e4fa1837e 0x3e9604a8a429f47 0x14924a8c95103c9 0x2ca27d3c431086a) (w 0x1082077c26101de 0x2e42594c3b30646 0x105a7d4c13516b2 0x134c49f44178e12))) (q (q (w 0x3eae02a80da8e13 0x23ec7d6c4d31271 0x3ec622d8a849f5f 0x34fa7d9c0530319) (w 0x12c7594fb593d2 0x3ede29e85b09d67 0x109a7dcc53d0f75 0x13543dc4f999f32)) (q (w 0x14f44a04fbb91fe 0x15aa7dec5b109c6 0x1a44347850f0926 0x3f0604384549f7f) (w 0x202a7e1c01305bd 0x38ac3e84e499c92 0x1f1c6aa87be9c57 0x29f463f87c69f8b)))))) (q (q (q (q (q (w 0x29f456487ca98ff 0x3b7409487be9593 0x28c0f34fc78a36 0x3b2a7e5c1251f93) (w 0x1a82765c2830022 0xf9c0c64fcd8ba2 0x1afc31e43e780a6 0x1a0455385b08d7f)) (q (w 0xf0420a826e9f9f 0xc744c6841f078a 0xcfc1a2815c9fa3 0x3f561ba80ee9fa7) (w 0x1a9432f85871af9 0x3f664fa88729faf 0x3f6e69f89e51911 0x3f7647d869711fd))) (q (q (w 0x23642014fdf89a6 0x3f8634b893e91b3 0x24ac6af4fe39272 0x232434b88c49abf) (w 0x247434b89189fcb 0xc6c04c8a769fcf 0x1eec1db879e9fd3 0x3fb63168ee69fd7)) (q (w 0x2362610c0771841 0x1a5c3bf4fef9d1e 0xd847f14ff18e96 0x3fd613283a09fe7) (w 0x248a7fbc3611fcd 0x3e8c4a14ff98d2e 0x3dc28c811a9f47 0x3ff628c8a3e9ff7)))) (q (q (q (w 0x101a2a2c4cb0a89 0x16243914fff85be 0x15142d850018b16 0x400e209841c8a8b) (w 0x1c0618187011339 0x243c802c6971215 0x402634d88faa00f 0x2312805c69b1125)) (q (w 0x2462806c89b0d36 0x4046452900f8d36 0x260a14ec29d1c61 0x1ed23ccc7990f5e) (w 0x1a6c3fe50138d36 0x405e34d893ca02b 0x40662e585c90cf9 0x10844edc9db1dd9))) (q (q (w 0x25845c8501b8426 0x407e04280d8a03b 0x2e3a810c2d9080d 0x6b479250239d1e) (w 0x409604281d69e4b 0x409e03d80a901b1 0x40a60df81bd1081 0x3b8a815c17d01c1)) (q (w 0x1ed2771c00b002a 0x20ca816c7b90d2e 0x3fc2817c74b0d32 0x10f4009801719be) (w 0x61a818c43f001a 0x44c0ea50338226 0x3fd61348ff4a06b 0x1dfa81bc2bd074d))))) (q (q (q (q (w 0x5c81cc8330d36 0x31a281dc00d0026 0x1d4c6584c6987aa 0x10c42198bc6a07b) (w 0x3c9e1af8f26a07f 0x41060d681a91091 0x362821c37101dd 0x89c3ca5045896e)) (q (w 0x1c2447f5047843e 0x412e26988aea093 0x1c92826c2a504e5 0xa94135504f8276) (w 0x299c4ce50518f1a 0x39361468e4ca0a7 0x415628785170311 0x2402401cf951005))) (q (q (w 0x1ffa7cac887076e 0x543b6505789a6 0x228282cc0110016 0x68c5aa505ba096) (w 0x2c00a875496ab 0x87c3f9505d8022 0x24944728982a0bf 0xaf4426498390aa)) (q (w 0x21062698840909b 0x63a830c6091da1 0x2442645037a06e 0x41961a88396a0c7) (w 0x194434750678806 0x41ae10387eea0d3 0x3b2a836c1ad106d 0x81c3f6506f85d6)))) (q (q (q (w 0x22c434d893aa0e3 0xd0c0ae48b19db6 0x79276dc9cd17a2 0x255476a50738332) (w 0x36ec34d8d6ca0eb 0x36ee80488a09adb 0x1a6c82550099ada 0x22ca83bcdbb1f5a)) (q (w 0x8443ca5017a02e 0x9f46e65079840e 0x41f60ae88d8a0f7 0x10aa75cceb91045) (w 0x18043c6507f8492 0x402e805887ea103 0x39fa841c69b1149 0xd2a613c149184e))) (q (q (w 0x1d2273fc27904fa 0x333c3cb47498492 0x9242144ccfa0f2 0x340668088aea10b) (w 0x421e47e831f0f51 0x339a844c207168d 0x80c3fb508b8676 0x1e840cc8794a11b)) (q (w 0x42463378dcca11f 0x1a8a849c175074d 0x8343e550959f7e 0x8943df50978426) (w 0xcec76250998426 0x426e108820d0f26 0x427610682070f79 0x42743df82190fc9)))))))) (q (q (q (q (q (q (q (w 0x109c1a38252a13b 0x1d34658509f8852 0x249e493905ca143 0x24ca82ec4d311f5) (w 0x1a6c49c50a388b6 0x3f7c7f150a5915e 0x1f442a38900a14f 0x256c855c4d32153)) (q (w 0x42b61218cb692b7 0x3bba2e1c3cd0b85 0x3b2c20150af8676 0x42ce4e68e8f2163) (w 0x42d63e982230f55 0x1e5285bc7b11dc5 0x37f66fe87bd0446 0x42e6762821920b1))) (q (q (w 0x13a285dc09503cd 0x49485d50bd8006 0x1eac7898816a17f 0x16b44ad85b09e27) (w 0x84411187be92b7 0x1e5c1068792a183 0xf3c3b950c1a182 0x431611b8dd4a187)) (q (w 0x1fe2863c1a5080d 0x42e685c8ec50432 0x7440eb85170231 0x432e681815ca193) (w 0x380a866c15d1439 0x380e7688a070926 0x433e3338fbf10e5 0x433c824869920b5)))) (q (q (q (w 0x146c0b285ad1706 0xf4c70150d187a6 0x41da701c8b121a2 0x341c76a50778c5a) (w 0x2e3c1ac863921a3 0x25c2869c2f920ee 0x1a9457689718b0e 0x3b5463b86270cbe)) (q (w 0x41dc31c853f202e 0xbe486983ab0792 0x94a869ce03041a 0x109c19d82f31efa) (w 0x27a45f150d58852 0x2bb43c587810db6 0x2f8e09286a30cbe 0x1a0c6a885f71489))) (q (q (w 0x1d3c36d8963166a 0x161c2ce85b10eae 0x3b5486a83ab17c6 0x8340b285ad202e) (w 0x18cc3c68f770a7e 0x291670190d30c5e 0x22c26a8c27d1d05 0xdc5824a45948a)) (q (w 0x3a0e319878c9c07 0x36fa69ec0a31a79 0x2cdc2d88f0f0b0e 0x2fa436984e70e9a) (w 0x10140c98073166a 0x14fc10683611d4a 0x6c41e4909e9b7f 0x3a3c20184051d96))))) (q (q (q (q (w 0x427e4e689cb1aa2 0x5945228dbf214e 0x3a8c1a550a78b5a 0xf4c62090d5171e) (w 0x435481150d3939a 0x13142be50d7939a 0x16c4022858701b6 0x1b4c365874d02d2)) (q (w 0x64c7568b350daa 0x101c654840304a6 0xbd43148a730856 0xf245598bd11d6e) (w 0x83486990d70756 0x59484f81250a7e 0xbe485386330b5a 0x3fba022ca451b7e))) (q (q (w 0x29164e689cb1aa2 0x197414d84f702b5 0x3fbe1e78b9d0746 0x427e455869b1261) (w 0x36ec0518a3108b6 0x41dc31c50a78c5a 0x14fc10682f9214e 0x429e75886a4a0ef)) (q (w 0xd0470d82530b3a 0x9dc21484271b9a 0x18bc3c68fef21a7 0x5942d690770c66) (w 0x22c402283cf0a36 0x10145e088609fdf 0x21860d8859d1bfe 0x10a41a0907784a6)))) (q (q (q (w 0xf3c7f78dbf084e 0x5942d6851b008a 0x14dc0208ce2808b 0x25d44ad4dbf874e) (w 0x15f40c9858703c6 0x25d62f6865c92b7 0x17848344fef9c02 0x382c2f38944a0d3)) (q (w 0x435e2f885368bcf 0x14a42f950d9874e 0x32442f38685073a 0x179e2788fef20d2) (w 0x16124bac9750741 0x28c6a7495b92b6 0x3d427f7c1e703c6 0x17bc29b4f518846))) (q (q (w 0x41a622885728bdf 0x9aa86dc5ed0f19 0x2cba86ec14f02ae 0x388a597cb33094a) (w 0x33fa86fcc4f054a 0x236e46d8c4f0082 0x39e214ec2790539 0x3a8c2134cff86ae)) (q (w 0xe845048e589cf3 0x18542f94e599cf2 0x388c23888710c2b 0x101c1af839905b2) (w 0x33a47a74871880a 0x3ddc868839b1cf3 0xcf432250e19b8a 0x39b46ce90e38c4e)))))) (q (q (q (q (q (w 0x31da736c9cb1222 0x3b541d586271fae 0x197c63b4fd7a1a2 0x5740058af8a1a3) (w 0x37147bb90e321cb 0x367631689cb1b3a 0x18b48708fd71cd9 0x39b673e8dc51eee)) (q (w 0x189c7ebc5770d49 0x100c202807305be 0x37147368361166e 0x2c7484e6d85f2) (w 0x22c2748c0110506 0x438610680451cda 0x4384522ce7d1489 0x11410682f91cda))) (q (q (w 0x43864e590169cdb 0xd84873cdc519d1 0x151c70f90e1148a 0x16b417c89cb1cda) (w 0x179c1d34e6d82ca 0x179e76885e9219e 0x256c2c0807519b9 0x4744e984f112ea)) (q (w 0x1d342d8858702ae 0x37546468fef0da6 0x179c319811d1ab6 0x112c69149758b5a) (w 0x436460e8e1b0ae6 0x17c42f68d5b0a6a 0x179c4ba83a3074e 0x36a2f8c6330b5a)))) (q (q (q (w 0xcec03e807115ba 0x256c597852d0cb2 0x10fc2f590dd1d1a 0x4743198ce909e2) (w 0x256e2698dba80fb 0xe6c6ad807d1ba9 0xf3c1e983c90c66 0x30742b9407d8be2)) (q (w 0x14c429b848d0bd6 0x1f46ad84f112eb 0x16b431985f107a6 0x39b4022820d02ca) (w 0x17c617c863880fb 0x290486a90d302b9 0x3732597c4f119d2 0x2cbc7a7486390c6))) (q (q (w 0x2cbe2d6878d1eee 0x2cbc1cd878d1cf1 0x1f4736804502ca 0x14dc2468572965f) (w 0x30743338d238a62 0x1e347a78c9109e2 0x39e63338ba69c37 0x1140b285ad1c35)) (q (w 0x348a03ecb2f00fa 0x386e60e8b2f89e2 0x434e29c8a07202d 0x151c86983d3202d) (w 0x2cea03ec8b100fa 0x19dc31490d38a1a 0x19da86cc6a30d4a 0x752739ca9f1ce6))))) (q (q (q (q (w 0x268c69150e18486 0x23c446782a504ca 0x79408e80a3160a 0x16c43ab86db03c6) (w 0x36343528dc70b0e 0x1cc0c985ad1d82 0x43a67528361080a 0x387c4158c530eed)) (q (w 0x43a46e385390a8e 0x16b417c86391d82 0x1014039820d02ca 0x3f5a874cea506c2) (w 0xb7c59b8fd785de 0x1cc87486330f1a 0xbe41b08ea5080a 0x43a603e8e6d008a))) (q (q (w 0x53c6ea83411cb1 0x43ae17c8cff02ae 0x356c87590d51d75 0x27342d683d31882) (w 0x43ae75786a29d77 0x3ab46ad90ed9ce6 0xbbc20184070736 0x2f4455984270c52)) (q (w 0x33fc4e68ebb1d6e 0x7243524d5b85f2 0xbac1798ebb880e 0x17c2877ce8f04a6) (w 0xae47474d5b9ab6 0x273421383a3074e 0x43ce1e790e4a1e3 0x39b402281651ab5)))) (q (q (q (w 0x43ba6add0e900fa 0xf4c4e68b8f1cb2 0x101a72ccc8f1882 0x27340e485a91f86) (w 0x382c2aa85271bfe 0x9dc1a082c504a6 0x16b40ab814f1cb2 0x31046478cff0c66)) (q (w 0x396486a90f09cb3 0x39662d683d3200e 0xe6c75690ed200d 0x18a41778403080e) (w 0x3adc5e88ab3084e 0xbe44e68cff1cb2 0x1140b28e6d21d2 0x37dc022cd5b00fa))) (q (q (w 0xe8c07e8c8a80fb 0xd8475384050806 0x11403e883b1026 0x18cc3168d589917) (w 0x2cdc7eb84049ab7 0x37ec72cc3611d4a 0x35d44108d5b0f1a 0x1f464583c9079e)) (q (w 0x14a423a4045808a 0x18cc715407d807e 0x1ec46a08ee288eb 0xd2a3d8c21120f2) (w 0x18cc6ea4c8b85e6 0x38ae02082a89bf7 0x394e5c78e531c61 0x39b63e4869b0fb9))))))) (q (q (q (q (q (q (w 0x424c62b4ee3808a 0xf445038c7b1cf2 0x195421e8fd898af 0x199c62b86030bc2) (w 0x402262bc3d11da2 0xf443a48fc38c5e 0x42144c247499dc6 0x3b8c1e8869b1272)) (q (w 0x42143d04fd78e92 0xf447eb88af09c6 0x315a3a4c7491dc6 0x20325c1c3d11706) (w 0x267c17f4c579bda 0x37b63fc9058933f 0x17b460f8a091d95 0xd846258ea516be))) (q (q (w 0x3aea771c427139a 0x29141a58c8b05d6 0x10a412984271dc6 0x29141a18a92948b) (w 0x1142d682f90f26 0x37ea522c749084e 0x341c8114a938c5a 0x5146894ebb939a)) (q (w 0xe9c56c82a89dc7 0x15e431c81bf1dc6 0xbac352835f080e 0x3aec1a58c8b1412) (w 0x291421382f91526 0x382c75b4a938e92 0x9e421490f102ea 0xae462582c504ee)))) (q (q (q (w 0x109c5498343148a 0x33fc7624a458e92 0x2914124833b0682 0x11417c84270852) (w 0x11d43c64a458e92 0x1f8223ace591b8a 0x1f7423a8a938d2e 0xf241e883cf1d8a)) (q (w 0x1163a48045148a 0x10a4705817521e1 0x129c7fa447587a2 0x389c48547498876) (w 0x389e2a38dca948b 0x2fca67cc0a719f1 0x29047744ee382a2 0x28527ebc4f10372))) (q (q (w 0x2e2603680c31712 0x3f6600482a91b1d 0x7ea804c1b50fd1 0x408e0aa8fd91a1a) (w 0x39d26d8cdb10f71 0xe2c7fd4e7585ea 0x252617c89488717 0x145267bc14319ed)) (q (w 0xe3c7e345158b9e 0x39be0098e6e8b9f 0x35420f9c22903e5 0x8ac7984fc79396) (w 0x3fee07f8e769e63 0x425a088c27d0221 0x167c3515059a136 0x2fd62e48bf48b3f))))) (q (q (q (q (w 0x3c0279cc23d1e71 0x2ad46414f01841e 0x41e62bc84069907 0x2d421bcd01906f1) (w 0x5c7375093845a 0x44611681109cdf 0xc122cfc66d0b3d 0x114462343058792)) (q (w 0x426e6d484f90a16 0x21c450a80bf0c71 0x10145e7806f06be 0x266c0aa851b080e) (w 0xbac1ab8eda90e3 0x100a86ac407080a 0x2acc17982df1db6 0x6ec86a50e999fe))) (q (q (w 0x161286ac427008a 0x15ac2228d2500ee 0x1a3c3498aad0ce2 0x3b2c1af82b9058a) (w 0x273420384051f32 0x39fc0dd84270466 0xbe421390d51396 0x15ae02282370b5a)) (q (w 0x31d4692c2ef1d95 0xf3c1e483d31566 0x15ae4e680450ad6 0x43a2858c15d2161) (w 0x15ac6e1842b191e 0x3ada2b5c04505f2 0x15ac45850d59cfe 0x22a434c8d5e8ad7)))) (q (q (q (w 0x43be73f8e4aa1d3 0x160a87ac3611685 0x1a6c71b47498e92 0x43d411b90f79b32) (w 0x3f0a87cc0450ad6 0x1142b590f5046e 0xbac16f4fc3a1f2 0x3a942158dc321f3)) (q (w 0x15ac7e190f721f7 0x385287bc2f9008a 0xf242144e158682 0x25548618ed4a1fb) (w 0x3f0c87d90fd21ee 0x43de17c80450ad6 0x43dc8578e151da9 0x15ac02282f921f6))) (q (q (w 0x3aba2b5cfc321fa 0x12d44388fc38aee 0x2acc2e286a3084e 0x43bc0aa8e7321aa) (w 0x22c411b90f5139a 0x21c617c80450ad6 0x8cc0aa878d1c35 0x15ac43885ad008a)) (q (w 0x21c602282371bf6 0x37ee4e690f321e1 0x37ec13b8d9d1aa1 0x37ee4e68cff0c5a) (w 0x38661d18e191b7d 0x38641e78fcd21c9 0x19046824e199ce6 0x38641e48e4b0746)))))) (q (q (q (q (q (w 0x386c6fd862f1f8e 0x21c411985ad0f1a 0xbe42b5804502aa 0x3e62438c8710c5a) (w 0x34160aa90f10376 0x266c6dc84c70a6d 0x240078103020e 0x146c7378d0506d6)) (q (w 0x43bc0aa83d30746 0x39e21b5c2371396 0x272c1d3836b0bce 0xbe4119887107a6) (w 0x1142b581550b5a 0xbcc6d98c0686d7 0x2acc67984290856 0xf3c61645e7a1fa))) (q (q (w 0x5540fd90231a1a 0x348c229801490e3 0x4148578e1507a2 0x314486f8b89185a) (w 0x43f428d85e710e2 0x5540fb81fb00da 0x30b472a8a1488a7 0x5540fb81fb00da)) (q (w 0x21c62788c0a8bcf 0x7dc0fd806d142a 0x25d47ec4b8982aa 0x5542298b8909ea) (w 0x114e2f383d1079e 0x179c1e7862d2045 0x36742e98c9092eb 0x25546fd8e8d12ea)))) (q (q (q (w 0xf3c0aa90fd08a6 0xdac2f383d30bce 0xbe42d680450ad6 0xdae1898e84808b) (w 0x114e022823b1fcd 0x8ec22990f52021 0x3afc40f4453808a 0x179e72d88228ad7)) (q (w 0x33624bac4531075 0x3ae4319878b1a72 0xeac6e2878d15da 0xb7c32f8a091cb2) (w 0x101416780731b16 0x37dc17c83611d4a 0x1efc1278827102e 0x25d40228819049a))) (q (q (w 0x1147f3497588a6 0xbbc76d8aae980f 0x273420384051a4a 0x164c7c14aaf9566) (w 0x301c17c8c2d99fe 0x25bc59a4c519162 0xf4470f87d50d02 0xb7c32f8a090756)) (q (w 0x10140398d8b0326 0x240c48f83611d4a 0x7fc17c89192106 0x33660228c5112ea) (w 0x1cc16f82ef1cf5 0x34161b08ea5080a 0x34365ae908f17d1 0x16042be83631be1))))) (q (q (q (q (w 0x2548474d9d8cba 0x36ce2a18be91a1a 0x9ac08180fd0751 0x359403a878d0bda) (w 0x139c2c0857d1b3a 0x405c2c98e6d1b66 0x93417c8d051e9e 0x314466c8247049e)) (q (w 0x114e22981ff12ea 0x29246038b83219d 0x56a4bac45307a6 0xb7c1af90f1000e) (w 0x2e0e20384051f32 0x164c5b18d210d49 0x109c17c8639180f 0x114c1e989751396))) (q (q (w 0x31245568b4898a3 0x267c1678cc90b26 0x64c69c86710bce 0x2e0c319831310c6) (w 0xf4c0ff82f9084e 0x25d411d8a2f049e 0x22c42298c511396 0x2e0e21e86548bcf)) (q (w 0x179c50385b310e5 0x114e4ba845307a6 0x21222f3cf450f55 0x54454349759e62) (w 0x336670288a298a3 0x1efa690c2090f29 0x8043ff4b4b9696 0x16447194db39046)))) (q (q (q (w 0x80469045919f16 0x3adc2154d219696 0x37ee2298db9a1fa 0x255402289c71b69) (w 0x114c6fd90fd2186 0x23426fdc453191e 0x150c3ee4e199f4e 0x271c8084e1b9216)) (q (w 0x114c1e784289cb7 0x10ac17590b29cdf 0x270275fd0fd1d4a 0x404476a8edb8b26) (w 0x37ec87e8e6f1d7e 0x94a229c453008a 0x6fc0d88273015a 0x3b2463a8e89080e))) (q (q (w 0x14f44524dfb85ae 0x150c3ed48a39146 0x423440c4e6f9212 0x16ba667cccf0f5a) (w 0x36cc3ef4f4588a6 0x3e0e10087f69b67 0x3e9e499831f0f65 0x2eb621c84491759)) (q (w 0xa727e6c4d70f69 0x13c42be429d879e 0xe6c75690ec9fb3 0x109c3148d250806) (w 0x2f445598eb704ee 0x408e4e68cff155e 0x396416f508d9e8a 0x3a9420280730f1a)))))))))) (q (q (q (q (q (q (w 0x4236846908f86c2 0x354485983c91d75 0x39f6846908f1cfa 0x3aee75b8307148d) (w 0x2abc69281ed1d11 0x109c72583cf1566 0x7ac1cf508d939a 0x3adc7478405060a)) (q (w 0x42342118329065e 0xcd483b508d939a 0x5146898a10a0ef 0xcd484682f920ee) (w 0xe7c07e8a4705b6 0x3adc2028423060a 0x39f419783291d1e 0x2d246244a11939a))) (q (q (w 0x2ab45088c070b26 0xc1433a839f01fa 0x3adc4318e8f080a 0x27342118329065e) (w 0x210442444239cfa 0x346fd46758eaa 0x19d60368ec90cea 0x18dc33a859321b1)) (q (w 0x42cc5578d251d12 0x392c1e883cf1566 0x39f44e68423084e 0xe6c7568ce08847) (w 0x2abc69284031d12 0x109c72583cf1566 0x19d64e686371d76 0x39f433a84231b71)))) (q (q (q (w 0xb5c5ce90b28847 0x3a943c68c1f061a 0x39f4318842306c2 0x3672211c8b1061b) (w 0x40443c686758b26 0xc342d780450846 0x28465ef8b8e9083 0x8ec50886531081)) (q (w 0x109c4319011048e 0x108c18685af008a 0x55411d8b2e9083 0x26fa523c78d183a) (w 0x10f41cd827f159a 0x195432b8dcd0d46 0x19d62788674955f 0x20c25d4b2f8f1a))) (q (q (w 0x26fc50a84c10c52 0x2b3457085371596 0xd8c329815d1432 0x2cba041c5d30736) (w 0xf445239011048e 0x16bc22980451082 0x16ea25dc423061a 0x197421e84c1944e)) (q (w 0x404455785d30106 0x1e3431c8429079e 0xc342d78453008a 0x20e25d90fd0846) (w 0x2d2c3f282150f2d 0x8046ba44bb9a42 0x12ec19d8ec51bda 0x8ec86290109083))))) (q (q (q (q (w 0x289e0418637061a 0xa0c0fc81b91ccd 0x289c216832f0616 0x108c5ec878d1eee) (w 0x3b52523c0831c5e 0xf241e78a270dea 0xf26041830d148e 0x2504486853d1235)) (q (w 0x7fc1d58be2944f 0x2abe6b888a4948f 0x23ec565c4d31231 0x4294557caaf0d36) (w 0x228e45188b2959b 0x2442c18dd30621 0x343419782970326 0x38bc2738ed51656))) (q (q (w 0x164c52381251b3a 0x405c7a78df71cda 0x9341238f7703fe 0x18dc566878d049e) (w 0xc3404183c90846 0x405c34d8e1a8793 0x9341e48a4799b2 0x20c1868637159a)) (q (w 0x43f470b8ed48793 0xc341e48acd8dea 0x8dc6ce43c98106 0x16c46ea85870486) (w 0x1e243a9901103fe 0x32442fb865f0cfa 0xc3480b909f09e2 0x108c31b83c90f1a)))) (q (q (q (w 0x2b3418690a50106 0x572597c083061a 0x3bac2488d63059a 0xe7423b84391c5e) (w 0x251452085310736 0x3ddc2788ce91d3a 0x1e3421186371056 0x2cbc29c80830792)) (q (w 0xc3433a842288ef 0x91c11d83c90f1a 0x20c1868acd08ee 0x16bc02290108107) (w 0x22c2211c30d0793 0x1e3411d82470cea 0x108c18685af08a6 0x430c87e90748847))) (q (q (w 0x18c4041830d0846 0x114c5d440838106 0xc3604186332046 0x17ac86e864f0a6d) (w 0xb7c6c58f451cb2 0xd84752840500e6 0xc361e48083061a 0x10a475b83cf1d7d)) (q (w 0x30b21e4d0fd0856 0x22c41e7c30d1a0a 0x1d486e85368847 0x19d42c0857d0bd6) (w 0x108c23bc4f10b26 0x91c1e785af08a6 0xf3e18680830476 0x2e2427a90d71b1d)))))) (q (q (q (q (q (w 0x16bc229847702aa 0xc3404183cf0792 0xc341e78e430846 0x20c31680830c6a) (w 0xc3616b8eca8107 0xf26222843d1759 0x25921e7c14f1425 0x1d543e18423878e)) (q (w 0x203a229c729106e 0xaa223bd0972132 0x88c3d142a9857a 0x19d60d987e8857b) (w 0x284e6bc82271b45 0x3604566c2250f85 0x7fc50981f9036e 0x7fc23b867508ee))) (q (q (w 0x226c11287c88ceb 0xd8457b8b04965f 0x2d2e11587e895ef 0x2e261af814f15f1) (w 0x7fc0a08a1303f5 0x292c57a8c629427 0x8c45024a4b8276 0x2e765028a1295eb)) (q (w 0x2e725d4c1491c45 0x2c45a74b9d83fe 0x134c4e18d18975b 0x2f4c79388369387) (w 0x2f7e5ce867497b3 0x270a368c2db0da1 0x55441b89c397ca 0x13225f1cd810296)))) (q (q (q (w 0x129c2c28c078a56 0x1e8c69a8c2d8152 0x56c0df8c6389c6 0xd7c73b4cd9906e) (w 0x3f925f1cbe319b2 0x2f8e5f18cd995ee 0x34161af81bd0809 0x4ec41b81bf1385)) (q (w 0x3eca4e1ccd90292 0xb647cd4cd987aa 0xb645e84d0d880e 0xd7c1ab836104d2) (w 0x41b2689c407080a 0x203c10387ef0352 0x270c5f14d219b02 0xf1c3c949c38106))) (q (q (w 0x25fc5f1c96509c6 0x134c68d87d092ff 0x346e4b283c7001e 0x134c68c84a711f1) (w 0x3c0aa8be51a36 0x7f4053897e9a37 0x25fe4e185af1a36 0x1ecc40f83c71e01)) (q (w 0x1f425f1cbe30fb6 0x25941e384d3185a 0x134c61688f89a37 0x56c5f1cbe31a36) (w 0x1f7268dc00f023a 0x1f844b283c70d2e 0x24c26b8c965078e 0x35c46bcc9350d2e))))) (q (q (w 0x16bc4bf8d1b15ee 0xd7c202497f9386 0x20c4bf84531a37 0x6f4229497f8b5e) (w 0x16bc041897f037e 0x134c61690a892ff 0x16b470f8c2d9c4e 0x37040fe4d71837e)) (w 0x1b03 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(21,846849518089030855946956030024),(34,106115153797167),(43,7822338328240803946633),(62,119310837670039),(63,6383294111765882896523),(65,16644579511),(69,584369360253532965990552436874),(70,8117342099539577962640),(78,136126074233601554334350604022784301588486),(96,968376735967305887),(98,927837191354318991),(99,963870386419859607),(118,103375628089503363965288518),(119,282270278373146871828672757766),(122,534854176828936409132123234440),(136,7121258451406152687760),(174,1026919683100868776),(176,134156727574675),(207,163425615864559321056148537350),(240,2089306092920087586909012038434833),(249,716158662683549838),(301,80273610948643),(305,194621209395299),(306,873790146729820294),(307,873792345753075846),(308,873796743799586950),(309,124804368777350),(311,14905419600110310195234),(312,873791246241448070),(313,873793445264703622),(314,873797843311214726),(321,107214464712872),(327,2089335797133173826439968242941962),(328,10846928735012546469894),(329,10847144907794660253702),(330,10847144912192706764806),(334,8929264569304701395113),(339,1035927981531660455),(340,1035923583015133318),(350,7084198295981418356761),(361,11142315338119512449038),(362,2170465435547780508135207559380998),(366,102266259734699),(367,95669055742090),(368,102266125508746),(369,4787153802219367304919365920620682),(386,7121285486199667286183),(390,8412557569709665771688),(422,1080969475564880016),(423,6288294749438710112992674367979542),(426,11289920815357093109778),(435,837769598330101906),(436,1089971177462849682),(437,132506989699121),(444,7626485626920758319577906935300162),(453,134700644655253),(484,1117015867320197303),(487,118761685704851),(499,75263602025642968384438417),(523,247606446115881701997610811420),(525,7627097171416228316220263823319101),(529,299615645461891771488432029721),(545,14794739153262386675778),(553,326709291443578763060133405436107263696928),(559,12027664488512367419398),(560,12027736546106405347334),(569,1035945575865450695),(570,75264192429558412059443353),(571,864778000075071521),(572,1035945575462789254),(573,1035945575865442438),(591,1486246156249423882),(596,113263389532298),(605,711654513233231905),(608,1026944424528593056),(609,7933032281490435760271),(628,1522279351851835410),(636,1089988771796639890),(640,113652751966364216383176756),(650,133606300901530),(674,67797767492822911137718506662618742816),(677,9187505488733838868674),(685,9187505493132019597506),(686,8412728726838417309849),(687,9187505488733100589209),(693,8486430102296889712670),(694,1117015867454570648),(696,819754099772031030),(703,1013425378637856907),(710,30226576963107594317611036),(712,8412728714191080464529),(719,16309297365),(720,8412728729037172129949),(724,1026942224498704541),(727,1425454),(736,100616656593031),(737,136903694672053),(738,1982691),(743,711652309847171095),(753,12322780866295170981919),(755,963883579619549270),(759,8523418197380820164758),(760,131956832059439),(766,13282160193960348811304),(767,13282196222757367775272),(775,1117024664621465768),(776,1080992019110232232),(777,9150670557825929183400),(778,72544072590572630381633702),(789,131957301805228),(804,13208395741161340067878),(806,222109201236019),(813,9003105606939358675099),(818,1675403390463148084),(820,1121529913046376658),(826,475425499119949553959544037409),(827,1117027414004367540),(837,4464634531228745654297),(851,1117022464725639347),(853,14351864145614343323654),(854,1914056233065988134),(855,14499438098204019736582),(856,14647012050793696149510),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,1445717610041507888),(864,3514655),(865,3547439),(866,3318025),(869,3449113),(870,3514649),(871,3547417),(872,102816284008587),(873,3383583),(876,9150593972441799458873),(877,3547423),(878,14499591230488700059682),(879,14794739135668052885538),(880,14499591248083033849922),(881,3187015),(882,1860035030454681622),(883,3186983),(886,1445681871819456550),(888,3481903),(890,106114617548960),(891,3186995),(894,3055923),(895,1400672816600907808),(896,299601136580997818180438376462),(899,3547447),(900,1090003058870198351),(901,80273610948675),(906,3547457),(907,3219829),(908,2028448957264014187361744988487686),(909,1040449725516685447),(910,3318087),(911,14942313105852063088706),(912,80273610948709),(913,15052993570294320398402),(914,711649014735487006),(916,1035908187906162790),(920,3481935),(921,3514703),(924,3187027),(927,788217906391629963),(928,3449175),(930,3514711),(932,66498557859614067449282694),(933,1089951383434608754),(937,3514721),(938,1080944184179867760),(942,3383655),(943,3449191),(944,3481959),(950,702641815480746012),(952,1802357),(953,1085473625417785504),(955,1116972981198831736),(956,1801504180029521972),(959,80273610948714),(961,2454456314850465775970684909076505),(962,125903880405126),(963,36574286156398625823326246),(966,1884387),(967,1859759),(968,55917283791708376690819104),(972,2920874979824687686025321394798608),(973,136355885244595),(974,68916704736828746720600217),(984,477896845173195353846318374943),(993,684627416971264024),(994,8965991420965225054342),(1011,4316799350066922192914),(1012,824246703410593939),(1025,9150404801458388541468),(1027,3579060201952221806617),(1028,1121528809910419486),(1044,1121521666641903776),(1045,1094493471136735379),(1047,819735405792378934),(1049,837749804301860922),(1051,864771402066083904),(1052,20106601897586841678289148997976522786),(1053,16241639454),(1054,837771247530205330),(1056,477899263356943538126392066081),(1058,64684431147823790921138262),(1060,1008886590141939808),(1061,16926990841650492131713038),(1062,126455515504777),(1063,824256598411174023),(1065,55616823422433217888854151),(1067,68917073730254814762475673),(1069,11806208973589243494429),(1071,7896026202252887867535),(1072,133055269789853),(1073,16376529073),(1074,9187577555125043757250),(1077,111611974123661),(1079,1094493471136932041),(1080,133605092352135),(1081,16712098012),(1082,116009685147786),(1083,968361341394993287),(1103,6862904954082770862138),(1105,9150593984536695742522),(1108,837768498281513018),(1112,1982650),(1132,102816284000428),(1133,599232500034174211926862971030),(1171,1080962878159519856),(1186,133605160050886),(1187,8264925050529462878257),(1188,1080969473349263407),(1189,196819561537603),(1190,196819561537571),(1191,11142049619144025038865),(1192,1445673074652561422),(1193,1445673074652561430),(1194,132504104575136),(1195,9150621011627119288416),(1196,3088695),(1197,113262180835425),(1198,1950155949793017888),(1199,1292568830941724704),(1200,12550815771),(1201,3449209),(1202,299615645461891771489036132384),(1203,1445722008624889912),(1204,1292599621294161976),(1205,8412692696941886718105),(1206,3383599),(1207,3088671),(1208,1697978562063826976),(1209,13872496542763753201752),(1210,67705712670180088998838368),(1211,100617260548153),(1212,932332544376094859),(1213,36573843430029008950460454),(1214,36574286196931022469922886),(1215,22655951781143670890710764534181287618666987978784),(1216,1080950781651984414),(1217,594245071879327059109264850984),(1218,79172421369953),(1219,1094475876802936979),(1220,11142297321521979711530),(1221,34156139369243293977493518),(1222,11806425149669892284448),(1223,14206428078128464511811598),(1224,101167352135703),(1225,8412683683694915035271),(1226,1008911880251637793),(1227,8965991420966902775942),(1228,1013406134097330321),(1229,968374535870169230),(1230,11437526296992653131814),(1231,14508844018487257410519054),(1232,10551974489564368805902),(1233,14161502355),(1234,16375980203),(1235,1013416029701980302),(1236,121508920557632),(1237,136905506832562),(1238,19647258394216945615552526),(1239,869297544836251801),(1240,968361891486441614),(1241,968361891486449817),(1242,1117015867454570701),(1243,963850593868234838),(1244,55314591967526261657600136),(1245,4464548965583463874585),(1246,1026944423119028377),(1247,1026944424931295426),(1248,120959232483488),(1249,5030607090647719899080273555103808),(1250,13893214362),(1251,1843360),(1252,1445681871819423758),(1253,16712081601),(1254,229),(1255,105558351282222),(1256,878304192523108507),(1257,1802435),(1258,3383607),(1259,36574286156372784414244886),(1260,1445722008624758840),(1261,11843201539279130247199),(1262,19647073926779507122053142),(1263,1544765462205054998),(1264,1292563883072208918),(1265,1876188),(1266,2810143),(1267,26599578080260235488083990),(1268,3383639),(1269,3088727),(1270,2547999),(1271,1292563332980850710),(1272,9150548936445525671993),(1273,1040432131183337622),(1274,125359158264002),(1275,9150593984536427307062),(1276,1589819052812550214),(1277,932347937941610635),(1278,12550750347),(1279,963869287847886934),(1280,14315123807345938333762),(1281,720663362091032723),(1282,842261101920067731),(1283,136905506881720),(1284,869297544769192109),(1285,16309330098),(1286,29319845722916825407553568),(1287,102815008735374),(1288,8486331036855090684078),(1289,475424289898909977107539697697),(1290,7932924192900087103622),(1291,842269348257251467),(1292,14430003350),(1293,132504104665263),(1294,136905506963634),(1295,19647258394225192422604814),(1296,118208238706835),(1297,9187564039927108223160),(1298,136905507012824),(1299,9150666047630171045977),(1300,2744607),(1301,2941271),(1302,123708011643033),(1303,123708011634841),(1304,26599578080260235488075790),(1305,120960373612683),(1306,8486340029205837258813),(1307,13208413754460270542886),(1308,19647110820264355939139598),(1309,783706608773414958),(1310,121508115734677),(1311,116560246309013),(1312,16309330130),(1313,14508844000472858901004302),(1314,1008923974476578905),(1315,1117010367815549017),(1316,16711983288),(1317,69520134534379144507187334),(1318,3481969),(1319,972895730904776839),(1320,1116994424628682904),(1321,11806208971939372072977),(1322,67706745705869212984213648),(1323,716158662750707862),(1324,968361341596418201),(1325,972895731307823254),(1326,1116998273120780461),(1327,1035929631336022183),(1328,118761685803158),(1329,564565645425489045818807885974),(1330,8412683687543608770754),(1331,12549775403),(1332,282280555201983913344918634514),(1333,102816753819802),(1334,7121280982050149761170),(1335,2028404384168011861222355525255174),(1336,13872496542762679066649),(1337,131957301805227),(1338,1116998267818156087),(1339,19647258394225192691040270),(1340,1008893738108371040),(1341,4464580488031405129753),(1342,1116976274834137143),(1343,1990869),(1344,120960373448863),(1345,13872496542762075086873),(1346,13208332681418425950255),(1347,932333094467453063),(1348,11843354666614263267366),(1349,299601136617913825975664427040),(1350,11806461178466844147744),(1351,8855446079358685544534),(1352,13872496541113814548536),(1353,133051108384792),(1354,1080987066475610142),(1355,7084261359569871495198),(1356,1116999922856960055),(1357,963849492678582358),(1358,1026936177319018690),(1359,1117027414004408500),(1360,1445686270402904086),(1361,19647258430258388293386262),(1362,869291496448450713),(1363,958557),(1364,120960373448851),(1365,133605428011155),(1366,1103514963975757970),(1367,123159128260721),(1368,1802349),(1369,136355684122804),(1370,1597594),(1371,115462278439051),(1372,1693488158186602552),(1373,8264825944947636494359),(1374,1013416029702013078),(1375,1843416),(1376,1080987068085485585),(1377,1080959577744744497),(1378,8302030247994227081244),(1379,1040449725516931207),(1380,1116998270905163831),(1381,123152886480975),(1382,45944568216195854194188321),(1383,133605092835482),(1384,8412728729038313152706),(1385,299616552525258912430752473110),(1386,118211594215559),(1387,8412710712439907877058),(1388,113813010833543),(1389,131948509667345),(1390,1103501219409182857),(1391,8412728726839155589314),(1392,968389382498336903),(1393,123709823377565),(1394,16624574910307145563291670),(1395,134702725243050),(1396,1116998273120706712),(1397,8412728728488423030978),(1398,13872496542762007986201),(1399,7084382990303103352984),(1400,75264635363109006095352008),(1401,1693488158186733624),(1402,842260551761551505),(1403,73450729886136376067539078),(1404,8486326530506415587462),(1405,8855306449626147848336),(1406,1950094376806252576),(1407,9150454355355659141272),(1408,720663361889640587),(1409,8539496118570289373311757392994342),(1410,1094477526070509718),(1411,9150598488137598763160),(1412,136905573081145),(1413,1094477526070542490),(1414,1080981564085100561),(1415,136902151110825),(1416,1013397337668722827),(1417,133605160050838),(1418,100949106358957323512569887),(1419,133605831123098),(1420,1013412731167121555),(1421,12986944727638752886809),(1422,1999073),(1423,136905573990569),(1424,118211594494102),(1425,19647110851799450076315670),(1426,6715263390866586460175),(1427,6715398548333900587023),(1428,11806208971389213605905),(1429,26599578134303431016529942),(1430,1292586425544015904),(1431,7084387477404552478753),(1432,194621410746467),(1433,14094540954),(1434,10551929440923711389721),(1435,1094498968359362743),(1436,123709823656081),(1437,120960373604556),(1438,16926990841650492131688462),(1439,14765629643),(1440,36574286084320138514333728),(1441,12550815903),(1442,106115221397657),(1443,10551803340134145040406),(1444,14765670605),(1445,6752224489640446550161),(1446,1040449725517127830),(1447,716156463458951310),(1448,87971601817742),(1449,932332544577454225),(1450,5866771764703841624203),(1451,1396214294534086678),(1452,1292563883072307222),(1453,16926990841650492131721238),(1454,36573216146123571549315086),(1455,73450729886136926427553966),(1456,26599578080272879938953242),(1457,1089994819244777677),(1458,12987052816778924392473),(1459,869295894494970001),(1460,5903665248452677296264),(1461,1035925232752582790),(1462,133605830910133),(1463,1121528264047395029),(1464,15101214925),(1465,55616491349509745386070151),(1466,1026944423119298713),(1467,118761685926023),(1468,1094500067199631499),(1469,869282149324431502),(1470,1049444827861950624),(1471,927839939864977546),(1472,15101296729),(1473,134156727894211),(1474,1950088878576943126),(1475,69521204589670402503540930),(1476,69521167570066619963170950),(1477,1585386372356341792),(1478,136904298954967),(1479,8486331036855090659496),(1480,10551929453568162258970),(1481,130307229155533),(1482,289712427268365160154757873716),(1483,13208413754460270772294),(1484,824256049930616982),(1485,29319845722928921511723030),(1486,475425499119949557809109803041),(1487,1121530463808970968),(1488,497712046973484638866670493838),(1489,9187573055923261432008),(1490,819734304602726454),(1491,9187577558973266985127),(1492,64986515001748312434982998),(1493,102816082509963),(1494,788217356233130129),(1495,11437373169657520209951),(1496,16309387477),(1497,36573843362462369485094944),(1498,102816283877533),(1499,806232304901111955),(1500,9003074082841747325122),(1501,614086269569752754112901161119),(1502,36574286084320138514137113),(1503,96718234826095207838384153),(1504,1745050),(1505,16712098017),(1506,133605831123122),(1507,23879015370781403396653070),(1508,1080977172481187894),(1509,123709823361169),(1510,123708816728209),(1511,95669055742095),(1512,1117025764602445996),(1513,102816082534539),(1514,120960373383315),(1515,1288108110657085466),(1516,58035339248040717371621440),(1517,8597223194669492920498),(1518,16175038669),(1519,475425499119949557807834734625),(1520,14765211731),(1521,1410056794130901168422639387753532456399872908451249389590),(1522,133603213631642),(1523,12618009843415447429145),(1524,26599578134303431016529945),(1525,1693474414291255352),(1526,1855604000876593208),(1527,1544855626588028984),(1528,2271889873848535090615370251567138),(1529,720663361621205127),(1530,297137347494716228791800496162),(1531,6715331001493094449206),(1532,972895730502123655),(1533,1013428124329910414),(1534,87971601694743),(1535,9187505490382368080066),(1536,86446313615642172389064735),(1537,14765604891),(1538,14764564507),(1539,7933050325029493072014),(1540,11437823529620257071126),(1541,118211594018951),(1542,133605831123154),(1543,29319845722916825340444701),(1544,64987511270063823201181838),(1545,11806353092076122865689),(1546,132504104468625),(1547,1089992070465749194),(1548,927841588461051958),(1549,74054676273597726984421512),(1550,133605831139541),(1551,133605830860978),(1552,130305953980587),(1553,7564079388915934544008),(1554,14352192925980401221638),(1555,534855084556336815274632355976),(1556,1080963972637048849),(1557,120960373604546),(1558,41210428968728654021744425241812934745),(1559,1950076232918056982),(1560,1950141653927059482),(1561,111612980838539),(1562,569517707961641409315949715604),(1563,12618036865563303231567),(1564,289712427268365146958739079202),(1565,1540347076943732806),(1566,1089988771796639931),(1567,111612108570795),(1568,136902151168176),(1569,12550815901),(1570,927853687048986778),(1571,990905181410640010),(1572,8929215041255417430220),(1573,1094477526137757862),(1574,134156593627341),(1575,8929061901822569136274),(1576,932345738918355079),(1577,1040450275608289415),(1578,86446313061697219199238175),(1579,133053390503966),(1580,1080987068085690422),(1581,136904768413877),(1582,16711909557),(1583,505132735110880798464608911496),(1584,1089973926376145066),(1585,532372251014332315076926382144),(1586,1121523865061089449),(1587,1121523315305275561),(1588,65288746528717261354746001),(1589,1080963972637253686),(1590,133605830877331),(1591,10551785325185745502233),(1592,15906521293),(1593,9187573048775697686722),(1594,12550750367),(1595,16376537261),(1596,6715326495144419672203),(1597,9187573055373639614641),(1598,9039931532844889342146),(1599,1116992773347090489),(1600,1089992070465708237),(1601,1026931779137937562),(1602,123616834470152191827386402),(1603,8296297843674519892463142905856032),(1604,10551929453568162258958),(1605,8855504605810728960144),(1606,106115221397649),(1607,136902151168160),(1608,134156727894231),(1609,869297543158374545),(1610,1080963975791517750),(1611,1026942225639629000),(1612,16376291531),(1613,136905506840779),(1614,1445681871819456526),(1615,123615100291544634567647238),(1616,11806208973589042167833),(1617,122105197422654854925770786),(1618,115462278439071),(1619,869287647553724561),(1620,12550750365),(1621,37887561959358563428460754992710779024),(1622,133605831155925),(1623,1013412731167154318),(1624,1585388571379564576),(1625,133603213615274),(1626,106115020095641),(1627,106114483224721),(1628,133603213394067),(1629,8117409653533988520083),(1630,36574175471422335722389542),(1631,15532703509397612847192),(1632,7637771781922016583734),(1633,73450582312183234219262006),(1634,1121529913046163637),(1635,869295894964723857),(1636,12550750355),(1637,869296444452053046),(1638,87421443252359),(1639,1008893188419747873),(1640,968387732895309959),(1641,1026936177184751770),(1642,1103514961828012178),(1643,873801142785794202),(1644,65288746528713412862705809),(1645,67707778714526292569571424),(1646,873796744135131270),(1647,8966135548799832473746),(1648,8486470663288824971407),(1649,8486470663288824971398),(1650,8486470661086043594886),(1651,131956429406352),(1652,133605831139506),(1653,133605831139509),(1654,16616688737389691836617105506075492358),(1655,8966135551548611543186),(1656,968391031765778567),(1657,968376734960574611),(1658,1697887849535651862),(1659,968361341193633816),(1660,87971601719435),(1661,87971601817740),(1662,69823878766432928203858114),(1663,102816619602094),(1664,8855274904080005603375),(1665,15369437304),(1666,12550856851),(1667,132504104665261),(1668,128107534688406),(1669,1445686270402904102),(1670,8412557571358463312011),(1671,14765629594),(1672,599232802892890485976024080519),(1673,74962256127063533745815686),(1674,13557293213),(1675,824246153117778006),(1676,73147908202978552159813771),(1677,102816619380883),(1678,963870386017198219),(1679,13873054991866326212696),(1680,58035339121917383789772833),(1681,74961665925842512922214550),(1682,1067478468093370536),(1683,8486511180284925698087),(1684,8966144552701491953818),(1685,14765629613),(1686,1049465171377447046),(1687,1035947225669755014),(1688,720663362090942603),(1689,927843787484307514),(1690,927847083938684992),(1691,1080987069697228864),(1692,927828394320977935),(1693,1008919575893254240),(1694,255042247670909137507758366745),(1695,12617969311018801094687),(1696,106115020071065),(1697,1008893185533534238),(1698,1080987069696950302),(1699,1008923971859169359),(1700,1080987070233231439),(1701,842261101920100502),(1702,1080987069697146934),(1703,7600896314770914394139),(1704,136355684163757),(1705,160949132097932079029763121166),(1706,26296202859679909463449614),(1707,927828392241012766),(1708,1080977170870575134),(1709,127004197003294),(1710,7600923336362504347663),(1711,1089970077414260850),(1712,8412584591307564245127),(1713,564559297937638673671957897362),(1714,837756402579759239),(1715,102816283967647),(1716,87971601784979),(1717,990907380434223279),(1718,102264245854287),(1719,102815747006603),(1720,5030500617225059685494775756890201),(1721,1080977170870026257),(1722,810742502202261534),(1723,711647913545687070),(1724,16242229350),(1725,842260551761551502),(1726,36574286124867380446691360),(1727,69520872336584250657857686),(1728,842260551828684939),(1729,13557522579),(1730,8486466149785069477952),(1731,968374537145409671),(1732,65289410570967669760229511),(1733,16375963786),(1734,14295589002),(1736,102816753819818),(1737,8264857502583775559738),(1738,1013397337601654926),(1739,837748703112208442),(1740,1080966174814773306),(1741,1099011912761753775),(1743,968361891486474387),(1744,8412728725738905682080),(1745,788217355763310608),(1746,1080977173152276544),(1747,1080977169931051024),(1748,115462546604170),(1749,788217356300238983),(1750,968370137823658119),(1751,616555801939071663091001532552),(1752,8929151952371149299727),(1753,8855148809893817745441),(1754,1008905284121591904),(1755,8929066406522781909138),(1757,13825949774),(1758,1089950282312196193),(1759,69521167673662056447795350),(1760,102814673133707),(1761,102815075917963),(1762,1974499),(1763,16712098028),(1764,7600878270131204579382),(1765,684626315781611544),(1766,16376529068),(1767,927825092631789585),(1768,55617118610871343442477204),(1771,113256811995153),(1772,1121502421899878560),(1773,9150454355355390812312),(1774,131953811955884),(1775,65289927304997658451706002),(1776,6494042137350181625991),(1777,788223404620783751),(1778,15101263905),(1779,1013431425616298014),(1780,13577348635934797389872),(1781,111225640025577860217970735),(1782,810742502202245148),(1783,123709555220625),(1784,7490215850328657715346),(1785,16712040629),(1786,842274847291981996),(1787,12483543070),(1788,9187564044325960261826),(1790,702645114417979425),(1791,120960373448861),(1792,1121502422369714342),(1793,8965959893569615552647),(1794,9150422813659485626426),(1795,9150404799260976144438),(1796,74959009283906837427200087),(1797,1121523865061171383),(1798,1008923974476701785),(1799,1117015863091470423),(1800,716156463526002742),(1801,5829855740962542395422),(1802,869295344739156113),(1804,188030850195478),(1805,963853891262038105),(1806,873790147602374790),(1807,1117015867252736089),(1808,7896134288640320413774),(1809,6752183951195412414550),(1810,70428415467721786926940354),(1812,8929233021562488823895),(1813,1035937327380496551),(1814,133606099534002),(1815,106115221545133),(1816,8929061902373466046630),(1817,8412728719690920362137),(1818,9187347845151808798750),(1819,131951059877985),(1820,102816485163155),(1821,7158178969947227742342),(1822,10335526995),(1823,918845935957803149),(1824,7121262966551994310710),(1825,15100805277),(1826,68917073748269213271957657),(1827,65288783476248604570755208),(1828,7600878300365559554063),(1830,108202698242195238399959087),(1831,123709823377553),(1832,106114214731921),(1833,599232499111769452597506064552),(1834,101167351849095),(1835,824246703410618515),(1837,12483559520),(1838,68009161628214154310049856),(1839,7084252339176946802713),(1840,824246703410593945),(1841,106115221414045),(1842,1099011915244781735),(1844,9150675058121249792105),(1845,1117019159009247337),(1846,12483493912),(1847,8486466127797655748697),(1848,990910678162997312),(1849,9150688575523980214422),(1850,130302598029450),(1852,9187573055373639614631),(1853,1933537),(1855,1080963428250927248),(1856,16175038637),(1857,1859791),(1858,132506990280809),(1859,68917073748281861346967709),(1861,1089984369185931377),(1862,124806650757288),(1863,8412557571359201657000),(1864,1026919682631073959),(1865,8412526040113757872262),(1866,116011027349651),(1867,136902151102633),(1868,9150548930945954291766),(1869,13872496542763753201720),(1870,133605160050823),(1871,123615100178952994481725446),(1872,120959836577949),(1873,68915893003520062491336849),(1874,133603213631658),(1875,1094477526137757831),(1876,68915671629080378624622727),(1877,16107643061),(1878,136353603281051),(1879,8412710711340798935190),(1880,131957301854380),(1881,65288783485251954930753671),(1882,75263934283211826116313222),(1884,8855148803289835233310),(1886,95669055742099),(1888,130307631440010),(1889,133605092581515),(1890,810742502202212376),(1891,98967590600810),(1893,1026919682631098536),(1894,927840490828922958),(1895,8486430115490425069607),(1896,136905507012792),(1897,98967590600763),(1898,102266662387880),(1899,106394401359084189374939168),(1900,31133418915283601272815641),(1901,123708011552928),(1902,963870386016215063),(1903,7896044219949998620695),(1904,1008885483583037465),(1905,824246703410520199),(1906,255032272593907155633241767950),(1907,9150620988537844391975),(1908,1094500068206264470),(1909,133606300901577),(1910,11437373169657520111647),(1911,106114684543121),(1912,10588822941716789379103),(1913,65289927305004256930644102),(1914,1360181098931675174),(1915,720663361889624199),(1916,11806425149670160719904),(1917,11806208974138932191257),(1918,7932973744041330139274),(1919,23878056036510077672480790),(1920,2398328957001978265617),(1921,16711983320),(1922,594269253716565678909459382412),(1923,106114617442449),(1924,9187406391946964574286),(1925,279794095952431733781381193750),(1926,972895731106341011),(1927,124806113878154),(1928,1067448230181216398),(1929,708166385832406592823859871770),(1930,1013416029702013070),(1931,7895918079570966880271),(1932,529886699713699103678827380822),(1933,873801142785794205),(1934,112736502093620529255030818),(1935,828762947891437703),(1936,123617129618052973334986786),(1937,932347937874485393),(1938,7896048723000072126550),(1940,1094477526070509591),(1941,133605428256915),(1942,788217906391629969),(1943,10551893420373096783898),(1944,87421711687819),(1945,873804443132616861),(1946,64683988425961073888280662),(1947,1121530462734844057),(1948,8412728714190879137937),(1949,963817603619627039),(1950,75263639121793096551678031),(1951,64684652625860011387723862),(1952,1008923971859169297),(1953,1008923973939765334),(1955,963883576465211409),(1956,117570471175457090184601610),(1957,7896075756693806645334),(1958,67707741974166030911414358),(1959,14362820694),(1960,58337496888945382551404692),(1961,15100780697),(1962,75264524669132665242984642),(1963,75264598415572713063514265),(1964,117659488927822),(1965,1121526614914212056),(1966,123708011618457),(1967,14765465781),(1968,13872964974300141256760),(1969,136902151151776),(1970,9187505493130475733149),(1971,122406174417886809864421391),(1972,7896026205551489368087),(1973,1089998668676251814),(1974,1292559484488859662),(1975,8892294512816187121750),(1976,15839207605),(1977,64684283546847403920375894),(1978,75264487744095128357609640),(1979,133605830877365),(1980,7969822186296535220247),(1981,136905305268396),(1982,1933469),(1983,1121523314298642585),(1984,8929287102148124500114),(1985,8264843959342521901081),(1986,8301998692010912563216),(1987,101167352037399),(1988,8301998692009973039132),(1989,123709823328401),(1990,15100797073),(1991,8117346603139205333137),(1992,11142189240628413808657),(1993,11806461178467179749408),(1994,9150512902143969075257),(1995,96718529974000387191210001),(1996,869297544769151130),(1998,10588822942266880737311),(1999,51683312953622706023219214),(2000,7158178965549248299142),(2001,16644980856),(2002,14508844000472858901004305),(2003,8855473062466562695215),(2004,26296202859679909463449626),(2005,7416383835288028430476),(2006,131948509667407),(2007,131955220627553),(2008,108202661326189092844003375),(2010,15237406969485557424159),(2011,12987052816778924843040),(2012,9150233632238566301712),(2013,1089984369185931361),(2014,871584749912597875665628561425),(2015,75264635291046463315312792),(2016,68916594038347704447410317),(2017,8412710711340395880598),(2018,3691789782859409328379071029248014),(2019,133057081778349),(2020,10551893420373096783894),(2021,86441406191725022686732313),(2022,79172421369935),(2023,113652014096591921078534176),(2024,67132504457827065467285634022837059613),(2025,8892357563211104788625),(2026,289712426013869455805281026054),(2027,1094492917622554763),(2028,133605428486346),(2029,26599578134316075467399182),(2030,16242032718),(2031,133054732312673),(2032,133057014005867),(2033,16242311280),(2034,16241918016),(2035,16242180192),(2036,23878683284360327426474001),(2037,9150404794861318774800),(2038,9150670528133745467431),(2039,5801279234161443803717103689916438),(2040,133050705985670),(2041,1080966727188504688),(2042,7158165463545855164550),(2043,1008909133150576736),(2044,1876083),(2045,12550594707),(2046,134702188167317),(2047,842268799373885578),(2048,123314123386407213708361757),(2049,11806208971939774726173),(2050,14362239062),(2051,16242098262),(2052,100616052662419),(2053,12483739702),(2054,12886425664),(2055,15033172027),(2056,15033909344),(2057,9664159760),(2058,10469466140),(2059,16644522104),(2060,206716307021912),(2061,240186664156269352916145717279),(2062,86445095986418119482802207),(2063,6383294111765278867592),(2064,102815948292235),(2066,8117346603139205382289),(2067,7637672708777528352904),(2068,927844337978490958),(2069,55919313131750608111542412),(2070,16241524752),(2071,1089973374204067974),(2072,13087752374),(2073,55617266144289887205113992),(2074,8117382631936224346265),(2075,65288783485260751829147798),(2076,102264380407942),(2077,1597626),(2078,1932165742687092768),(2079,2914887322415409610766),(2080,8264983604474263158880),(2081,282270278483854357868694290438),(2082,8154384206473894936712),(2083,702640713217089569),(2084,1090003065044353121),(2085,1080966171660509242),(2086,69822624243699284918288522),(2087,55314186107630342338822174),(2088,1022417731935420554),(2089,93698650647388621143105574),(2090,8154420235271450837128),(2091,1080949678986092572),(2092,54408192786748712834834463),(2093,1080977172749623354),(2094,113257281831009),(2095,7600761173241754034209),(2096,1121529914052772009),(2097,113813011087375),(2098,1396214294466838550),(2099,11437823592292419944470),(2100,9150593986187239162008),(2101,7084252339176946802719),(2103,1026919682966642856),(2104,6862891410292029530143),(2105,10551803340134145040398),(2108,121509659500714),(2109,16376529077),(2110,8412557569709598671016),(2111,106114684493969),(2112,136905372803299),(2113,123157785436256),(2114,106115221364881),(2115,8855364976073895190575),(2116,10551974491763392094230),(2117,8855446074959766888621),(2120,133606770385068),(2121,106113543676046),(2122,9187577550176100221080),(2123,864774697848676383),(2124,711652310518341665),(2125,8929188015255713890442),(2126,711654513232846881),(2127,15436562534),(2128,1855604549021794336),(2129,8855473044873370263623),(2130,16107651184),(2131,131956161003692),(2132,9150512885652569923662),(2133,9150512885653643731033),(2134,106114483200145),(2135,106114483216529),(2136,1026923531458674856),(2138,7895891089862395871265),(2139,810742502202146832),(2140,54408008319310178454085665),(2141,10551749296938616537105),(2142,1522279351851835399),(2143,86441406047601588206510097),(2144,711652313672720417),(2147,102815747006621),(2148,54407565547911714012545164),(2149,6789212565475876470904),(2150,75264598415575460902961320),(2152,16174653557),(2153,1103502869280702668),(2157,1859751),(2158,1022435325195247754),(2160,8117436673482283974801),(2161,132506721984685),(2162,569521333595312034896233693334),(2163,133606837772466),(2164,1089973376486047912),(2165,9003038046896896180374),(2168,7121285486749557293206),(2172,97318457401482),(2174,106115154485408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118e23189c508a9 0x1f643e784eb2156 0x387c29a85310a8e 0x35c40df85390b5a) (w 0x151c70f8b890f86 0x3c6a4bfc5ad12fe 0x89423b87bd0f9e 0x20c4bf81ff043e)) (q (w 0x129c7ef497f9386 0x5245f2800f1a32 0x40f43794b8992fe 0xb3c03b82fd0b06) (w 0xeac1d38285080e 0x2e242d7831d12ca 0x2e2457b8d791386 0x10141af82669713))) (q (q (w 0x363e55a8d71880e 0x36760df8b899712 0x3f442d885030e3d 0x258c386874d12e6) (w 0x1b5436984d909ba 0x2bdc7f84db983c6 0x1c943b68db9023a 0x1ca4390825b0e16)) (q (w 0x36740de81bb0362 0x16bc4e18b890326 0x134c25388f084b7 0x3c0a48be51a32) (w 0x7f405c86388e17 0x2e267fc892a8e43 0x309e1ea8059184d 0x16745c48d0d13ea)))) (q (q (q (w 0x346455b858309d6 0x3676007801300ee 0xf5481b8cd904ad 0x33645c48d0c99b3) (w 0x401c29884eb147e 0x1c846ce840b1952 0x16b4041870b15ee 0x96c29e853912fe)) (q (w 0x1c860a48f728e17 0x388c6cec0171ae1 0x14f44bf870b0e42 0x6f4711470b84b6) (w 0x14f438581bf0e42 0x344a12dc97f04b6 0x7fc4bf8e611026 0x1c2e4e1825b0426))) (q (q (w 0x25fe0db81ad0fc9 0x1db2689c141209d 0x1c926e9c1b3034a 0x25fc6e987e50352) (w 0x96c10f82130e16 0x2f947f1425b9386 0x1bb420f470b84b6 0x270e68d87548ddb)) (q (w 0x6fc68dc1bd0ea9 0x96e12d870b1bab 0x2594385c3c71cd9 0x55470f900d213e) (w 0x96c2d785ad0106 0x318c6168be29bf7 0x16bc0418dfb02b6 0x1e525f1c11d001e))))) (q (q (q (q (w 0x160c2c3859d181e 0x303e3d087a9094e 0x2e6e27385871735 0x256a616c5850b06) (w 0x14f4631cc2d094e 0x4745f181491e9e 0x16a48124be384b6 0x37ee06c8f0500aa)) (q (w 0x2b3c2d889f91e9d 0x22c4273858708ae 0x2a42c285830992 0x134c6078dbb094e) (w 0x236a4fcc31d09c6 0x236e298853509e2 0x27e429c853d1e9e 0x28d450649f98b5e))) (q (q (w 0x4032607c5870b3a 0x96c0418be313f2 0x4c0548dfa93f3 0x1fbc69a8be380f6) (w 0x2c0423b880f040e 0x7fc46084e30f46 0x398458087929a6b 0x20745f18d569bf7)) (q (w 0x37ec23b89950fca 0x87c1138213044a 0x2f8e0ff85ad1a6a 0x2c0415ec2bd0f95) (w 0x27e269ac1ff1cc2 0x40324fcc08317c6 0x355e12d8be38106 0x37ee087823d030d)))) (q (q (q (w 0x9c413982751da5 0x4ee55a813b1066 0xe9613482650749 0x4ec1d289871161) (w 0xeac1e38ab51cda 0x43a209dc5af12ca 0x9cc13a87211dd2 0xf3c3e1878504e2)) (q (w 0x14f42a38f4f0792 0x4ee2d6813b0a72 0x14e429e882b1e9d 0x24d427b8581181e) (w 0x4ec45587290d32 0x355c18e89f904b6 0x344c0fb413b8b5e 0x2aaa1e7c7c30e4a))) (q (q (w 0x1ca63f48c570b3a 0x8941e787e90fca 0x4ec0ff821f0426 0x4ee12d89f91aae) (w 0x14e429e85311e9d 0x50410c87ca8f0b 0x7fc0d181fb0fde 0x41ac407498780da)) (q (w 0x1efc6dc87bc93f3 0xf1c3eb87c10f9a 0x42842be47c192ca 0x2cac0f184e70da6) (w 0x1f040a48f4f1bee 0x404c6cc47c1823a 0x2dac15480da8faf 0x1f043eb83a70553)))))) (q (q (q (q (q (w 0x64c4b284e30756 0x6bc0dc806700ea 0x16bc12d900d00da 0x96c84f813b0106) (w 0x236c0a48e6c8f83 0x14e429e85471e9e 0x40e23e0c25b0f82 0x1a6c47147d781fa)) (q (w 0x236e0da8833074a 0x40c0828e2d1161 0x274c1d241c18382 0x236c0e081ab0b3a) (w 0x427c4b283ab0fae 0x345c50a41c18b5e 0x1c843e143a5836a 0x13c4817472181fa))) (q (q (w 0x3d3c3908785020a 0x1f040e0853d0a8e 0x20c12d813b201a 0x68c0a087bc8383) (w 0x1f060d787e48e43 0x1f04036872103f5 0x69c0da876c8f83 0x1c940d587e48faf)) (q (w 0x84c11287c10fae 0x40340e081ff043e 0x4ee12d80830276 0x4ee09d825b2149) (w 0x2aba0e0c0131c75 0x7047a78c2d094e 0x266c08e81411c3e 0x4ec2d680b703fa)))) (q (q (q (w 0x70631b8fde816f 0x96e16d840b06c2 0x10841be8f1d0a01 0x191c1d5867f083a) (w 0xa142e38c4f074e 0x17dc4a68a37172e 0x176c5988de88b8f 0x1ba43ad82910642)) (q (w 0x1ae41e283c10d66 0x25cc34186ab0d5e 0x258c4a5894d2032 0x1d443a7875d149a) (w 0x36ea3a8c5f70e9a 0x134c2c38583094e 0x4b43a847c18b62 0x1f0402d8c630266))) (q (q (w 0x1f5e27888b08ea3 0x5242e384570a6e 0xf1c3a88f4f1cda 0xbe41c785f70d06) (w 0x1d743ab8715001e 0x1f043a789630e9a 0x171e8068df7213e 0x39b40a487d70f09)) (q (w 0x171c29e85471e9e 0x4ec04180b704b6 0x96e2768658816f 0x6fc2d68637155d) (w 0x1f0a05bc13b016e 0x99c20545c79752 0x1f0655a875184d2 0x9c413a816507dd))))) (q (q (q (q (w 0x146c1e485c71fea 0x1f063e090388b8f 0x22c23ebca930fb9 0x367446dc78d18da) (w 0x2caa4a5c0b70f82 0x10f427382651e52 0x3fc44a6c26b166e 0x26dc29e81bb0e4a)) (q (w 0x16b42e390390326 0xeac2df87869527 0xe8c32e865f050a 0x17dc45886590752) (w 0xe8c32f87908f0f 0x6ac49a8a350cb2 0x1e1c46188ab0d32 0x3f408281bd0f0a))) (q (q (w 0x2dc4a58a930206 0x84c3f240b78106 0xf3a3c2c9f9043e 0x1e145ec8bd30426) (w 0x7fc33a8b9d02ca 0x1e1e2ce85808ceb 0x1ef21e7c225079d 0x261c0d1821f044a)) (q (w 0x1c923c8c00f1426 0x34840d4894b8426 0x252c41b49f98f0a 0x1fa439f90389297) (w 0x20dc5098acc8e7f 0x2f7c39f8791036a 0x84c6fb473f83fe 0x3c33a8791a01a)))) (q (q (q (w 0x1ca4109900c8ceb 0x19d43e080171ae2 0x252a33ac78503fe 0x19d4394c1af0356) (w 0x20c05b873f0f0a 0x15406c40b78276 0xb6c7f9840a8ceb 0x270c852473fa14a)) (q (w 0x4ee05b813b0e7e 0x2dc09d8dd52149 0x405c5f28fa2816f 0x6fc3bb413b816e) (w 0x405c09d80b7037a 0x8a473040b7816e 0x1dc0078d188277 0x2ad463a8d710e7f))) (q (q (w 0x270e5d58d708f83 0x2ad46b8873f080d 0x284e1c286a28e7f 0x28d624684910319) (w 0x363a549cd851171 0x2b362c28aaf9866 0x160a598c96b19b1 0x3748164aaf955e)) (q (w 0xc4c18d8b3104aa 0x28c7e482ff023a 0x1a4037899b1076 0x1b0c7f28b89059e) (w 0x16c43ab84070db6 0x2e2468685870b5a 0x151c61387d69663 0x3f7408d8b310a72))))))) (q (q (q (q (q (q (w 0x3464686862f04f2 0x2e246c789a313ea 0x16bc55a80b70106 0x15d42cc85970b3a) (w 0x18c44588acd155e 0x3e1c2914aaf816e 0xeac6b6845b0552 0x1d3c4f489630d02)) (q (w 0x427c29e85b10e9a 0x3fbc2a38b2c8553 0x4740a48df71cda 0xaa47a78ee91336) (w 0x1c403584a71b76 0x161c2ce82690cbe 0x29042c2865d0caa 0x16bc3c68ab50b02))) (q (q (w 0x36ea154cbe511b6 0x27a428f845b0c5e 0x160c2c385b10e9a 0x182c02b84989337) (w 0x2e3c31386a6959b 0x15b45668ed507de 0x2c546fb81fd0282 0x147c3a187311ada)) (q (w 0x2de46dd847b08b6 0x16b403884a7094a 0x126c2d78f77156a 0x3d3c4cd857513c6) (w 0x2f9484f84e709e2 0x1e3458b80b70106 0x9cc1388ed48adb 0x3d3c29e856d1337)))) (q (q (q (w 0x2f9446d82a909e2 0x1e345578f77156a 0x26da154c0b70c62 0x6fc7f8456d8b8e) (w 0x1d5a2e3c2a9037a 0x28d423c495d92ba 0x146c0dc83a4955f 0x171e2e388b0874b)) (q (w 0x41608181050cb9 0x15b4392853d1299 0x16b404181bb037e 0x15b62e382a90326) (w 0x16c427385870af9 0x1b4c3a0874d0a3e 0x37dc05181e50daa 0x40e40c980750372))) (q (q (w 0x18bc84f8dbb08b6 0x3d3c29e82a9016e 0x37da2b6c56d0b5e 0x16c43ab86db03c6) (w 0x25342a38e6c929b 0x1664757811d0292 0x9a403a857d0b0e 0x33a41d28b371482)) (q (w 0x16b42b683c909e2 0x171c3c681050326 0xaa605b86310552 0xf2611382250f25) (w 0x7fc69a81411602 0x15b41e788368adb 0x7fc0ee87e903ee 0x6dc10f8dd2879f))))) (q (q (q (q (w 0x894390456d9a42 0x1b44c381fb043e 0x6b44fc45c783fe 0x87c3b647218f0a) (w 0x171c41b81a70fd3 0xf3e0ff9009079e 0x155c4b584a51905 0x408487245c78026)) (q (w 0x2be41ab85c718d2 0x23042e3c73f0292 0x84c40e85c6929b 0x16b44ca894b129a) (w 0xf3c3c281ff08ee 0x226c34c88c88b8f 0x20c15485c70d33 0x261e1098c56929b))) (q (q (w 0xaa41e785c7129a 0x292c23b45c78106 0x171c34c894d879e 0x25344c380830552) (w 0x20c15483cf0b8e 0x171c5f287908b8f 0x1ca404182a9079e 0xaa404183cf0f0a)) (q (w 0x1fbc10e87a28553 0x84c46043cfa08e 0x18c415445c7903a 0xfc26440b7816e) (w 0x1a66250855a8553 0x1322394c1ff138d 0x6e44bc47918af6 0x25e616d840a929b)))) (q (q (q (w 0x346212dc66d04b5 0x15f24c3c00f037e 0x13ac5c349f9894a 0x10f421c852c9483) (w 0x11442588c169497 0xea40a083ee959b 0x9c413282691fea 0x53c6724b2d84ea)) (q (w 0x12940df85829663 0x263418e89c8970f 0x1a6621d8698973b 0x2cea5d4c4f31551) (w 0x128456f49f993f2 0x129c4c34bd38876 0x2f7e2e78f6897b3 0x153c49788ef08a9))) (q (q (w 0xcf47654c0f8aa2 0x309e2ba84c8982f 0x335a60ccc191129 0x86c3c94c338376) (w 0x2fce0a98bf2989f 0x318e10b82210f29 0x7f2627cc4f0f79 0x4fc5434c839a3a)) (q (w 0x3396110801899b3 0x33f64a28a4b19f9 0x1a4458f8aef0cad 0x6cc0db875495df) (w 0x10f400b8cde9a27 0x3ec08c4d17887e 0x34660db8b1081f7 0x6240c783870235)))))) (q (q (q (q (q (w 0x313e6318c4e9a43 0x220269acac91101 0x203c6ae88c31dca 0x83c10287949aaf) (w 0x1f5477088189adb 0x84c4624d71a182 0x89c3da4d859232 0x36666c288209b1f)) (q (w 0x1fbc3e58201101d 0x36e610587bc9b3b 0x385e46282250fb9 0x382713c3dd1cc5) (w 0x3372716c0530682 0x82c45b4e4b82a6 0x3bec09189529cb3 0x363e6c7891892a7))) (q (q (w 0xf243ea82210f59 0x399e1a18dd88793 0x20f273bc60918c9 0x3c0c578483d81fe) (w 0x39f61238f6495e3 0x247a6dcc2051b71 0x11a44c94e8989a6 0x385e70b89189d6f)) (q (w 0x22f43fb82051031 0x27840f14ebb8f0a 0x2fe60ab8bf89d7f 0xaf61e482bd1179) (w 0x1082764d05f1171 0xd046ec4ed398fe 0x1f0c68c87929bb3 0x318a770c2170436)))) (q (q (q (w 0x1ef43b6897f1622 0x1f924bfc1dd1dc2 0x313a770c7bf042e 0x25fc0a981fb0156) (w 0x36e4770497f99e6 0x154c2dd4d9d9b3a 0x184c5be86449b73 0x1ecc146879e8c27)) (q (w 0xd7416b815c96fb 0x3bee7868dde9dc3 0x3b862038ee10809 0x3c1603d808505bd) (w 0x1f0a52cc1a514b1 0x48c7e44f0d9e62 0x225441187df1e37 0x3c9e3ab86db09a6))) (q (q (w 0x99a794c2411ec9 0xedc5814f4585b6 0x3bd61898ef49607 0x3d96499828d1129) (w 0x16ea4f0c9e11f91 0xc9c51c4f698472 0x185c6f44f73812e 0x37a6365870e8c2f)) (q (w 0x1e5a7c3c12313c1 0x2d3a7cdc7e50436 0x3b244794b4f8286 0x222c109880a9d93) (w 0x3e1e1468f869f67 0x3f7e41089310fba 0x3fbe6e688631bb5 0x305a57dcafb15fd))))) (q (q (q (q (w 0xb0463d4c178686 0x3fe674690cc9feb 0x40865f280731d49 0x99a6b6cd6d1f35) (w 0x53e1d48d87029e 0x2ffa7cdc2c11abd 0x408e475892b0c4a 0x3d562da8f550c89)) (q (w 0x148a5c1c43f1705 0x2f7c405502f8e8a 0x28c5184bdf9dba 0x411e4f28524a06f) (w 0x2052827c45b0a49 0x417e47888871aaa 0x242440f8d551121 0x27464e88ab4a0d7))) (q (q (w 0x205c4448ee51211 0x3c5e78b87aa9dcb 0x41b621383dd18c1 0x41b41ee89cd0619) (w 0x79a186c427161e 0x134c48e506d812e 0x2eb65d685aea0eb 0x17fc31e861b093d)) (q (w 0x117425f84d1099a 0x1dac37382950002 0xb9c35d86b30e5a 0x2934378873105fe) (w 0x28e436b82af06ee 0x4947e58eff135a 0x1aea000c31d0146 0x135c49f42958786)))) (q (q (q (w 0x127e258845488bb 0x952266c4970d25 0x293a268c0db010a 0x181c63e45ff82ae) (w 0x3e6a30dc6930d22 0x3db40f346e785d6 0x24fa3b5c0950e5b 0x39438c40018002)) (q (w 0x37a40b347198a0a 0xabc6764a4f931a 0xbfc07480610052 0x1b0c0f381e50602) (w 0x1ae2157c3770db6 0xbfc074802900c2 0x25b47e481e50602 0x37a014c0a30da6))) (q (q (w 0x6dc6c0406189a2 0x69411581f689a3 0x2fd615b8bf498fb 0x1c5421082af083d) (w 0x59c07281e2855f 0x6843a540e5823e 0x47e5aa8ccd03ee 0x2d5605580a70e95)) (q (w 0x1ee20e7c1cf01b1 0x87c4008227023e 0x84c41282250fc2 0x3cc43a54ced83fe) (w 0x1ee46768139027e 0x89c41287e11002 0x33b61098225043e 0x3cc469880b91f75)))))))) (q (q (q (q (q (q (q (w 0x4e43a54d8183fe 0x2d545a84139827e 0x1f8411187b903fe 0x1c226f4cd810272) (w 0x3f45a988ff182a 0x1f8411187b91bd2 0x23240ff8d810272 0x32d46af4d8199da)) (q (w 0x19c06e833b0682 0x1ee409c80a703f2 0x200410c821d0fc2 0x33b446481ff1b02) (w 0x4e60b68c8c80cf 0x32326c0c3db1abd 0x2141a08d5f07b6 0xf846c04de99002))) (q (q (w 0x2146f484251b03 0x1d2c01b803101b2 0x1f8446480fd035e 0x37a6f4c8010f72) (w 0x36048424eff8062 0x7427b6c801010a 0x37a44008f6d0272 0x84410387e10f72)) (q (w 0x7fc0338825041a 0x742033cced1192 0xcec0428c8d2056 0x44c7168d5e8273) (w 0x357a6f4c1d10272 0x36045b3c11316ce 0x61c06b84249c5b 0x4e46c08de91c5a)))) (q (q (q (w 0x84410387b91002 0x23240ff81f7104a 0x357a06bc06719da 0x36040c380531a82) (w 0x20048568d8116ce 0x7fc10882070f72 0x4e60338ced1192 0x47c3a580bf1f75)) (q (w 0x47e0fd806d0342 0x8743dc81b516a9 0x20940fd811f1002 0x19c0ff80d70272) (w 0x6845aa81fa81af 0x20943dc880103ee 0x1f8410682230432 0x19e0ff806701ae))) (q (q (w 0x247206bce0b0105 0x622033c0670e52 0x16e208fc5b7147a 0x5fc07041399c8a) (w 0x13e20bfc08703a6 0x2d9e6ff81b11d2a 0x1b544b1877115d9 0x258c5f54771878e)) (q (w 0x5ec08c4beb8daa 0x7640eb85130706 0x3c203840500d2 0x13645ca4069835a) (w 0x16c42fd850306fe 0x258c3a986830d02 0x2634527870f0e26 0x16d448e4119878e))))) (q (q (q (q (w 0xd520bdc50909a6 0x1a8a0ecc6650dfa 0x7da1bfc5110a1e 0xc7c4a743838466) (w 0x24ac747840289b3 0x1bf61178d4a8bf7 0x2be24a7c1bb0b05 0x27a4290484f909e)) (q (w 0x102a527c78109ce 0x426a676c35f01fa 0x36a26a5c35f07fe 0x37a60de8d818202) (w 0xe8c14f835f04c9 0x27ac5764e2d874e 0x1b9637287809c8b 0xe8a5c9c56f1725))) (q (q (w 0x15e42644f6d87ae 0x40ae40488269f37 0x1a526c8cd9118c1 0x2f7c0f143df87be) (w 0x421603b8986a0ef 0x42146c5508d85be 0x1f2c0948880a10b 0x31fe63f8d34a11f)) (q (w 0x2f7269ac5931891 0x82c7e550a18b46 0x139c0c98b2a9f97 0x42ae2588c710b06) (w 0x234a859c6350b5d 0x389434650c19496 0x1a1c24c50c3973e 0x43363128b3aa18b)))) (q (q (q (w 0x161463a80771b51 0x2fe413450cf8376 0x36dc2028e771a1a 0x289434989a3187a) (w 0x3d6e7ad86449b6f 0x2f1a16ed08d05b9 0x15f4669849b0326 0x216c3fb508d93a6)) (q (w 0x1a7a86ac8bd114a 0x23dc467868d1bf2 0x39dc2e18ecd0c4e 0x1a1e3438b8e9bf3) (w 0x18bc6fc86671fb9 0x435e866869e9bf3 0x199c5778c771e11 0x3f743178df9140e))) (q (q (w 0x2bbe316862f0f1a 0x37e6091820b13b9 0x2192784c53f1859 0x233c7ee8a250cce) (w 0x82c4a950d991ee 0x437e7ca88b892a7 0x43962a181250a41 0x3522874c20b1669)) (q (w 0x6cc79a4d498b26 0x240c7ae87d29e6b 0x86c10e82151176 0x26dc7928e38a1db) (w 0x3cc457a89b6a1df 0x34644db4af5999a 0x240c40b8b19199a 0x7fc6198f4e9633)))))) (q (q (q (q (q (w 0x6c45354d1991a6 0x346440b82010fea 0x3d3c21483db0fa6 0x23c0704d1983fe) (w 0x27fc1a0842aa1e7 0x34660ff8cb71a32 0x87c1028b190fa5 0x346445d8f4f042e)) (q (w 0x2ac7fd89b69633 0x3d3c6578b1118fa 0x205a63ecb190fea 0x346445d8c7d1e76) (w 0x3cee16080de98fb 0x1fd47a781b118f9 0x2bd440b4c7d9632 0x240c11282130fa6))) (q (q (w 0x22ec58c87f518fa 0x3c6258ccd191e9e 0x84440b81ff03e6 0x42d43d5821d0fea) (w 0x3d3a0f9cb191206 0x26dc036806f080e 0x84440b8a0303e6 0x42d43d5821d0fea)) (q (w 0x7ce0ff8b191206 0xe0c501c1a51e9d 0x1fd440b81f3027e 0x87485a82111176) (w 0x2c643d58903044e 0x2b1656285b883e7 0x16ec0e181f303fe 0x2c3263ec1f303fe)))) (q (q (q (w 0x3d741f089ff067a 0x2c643d5842b0852 0x33640ff88f103e6 0x86c10188bb102e) (w 0x1eac0ff8c7d0fea 0x3bdc6574b0d9632 0x323c0414c7d834a 0x205c63e8f4e995f)) (q (w 0x1fd40ff81f30412 0x1eac58687d3042a 0x7fc6574b0d9632 0x1fd4863881698fb) (w 0x1f4c83782150412 0x1eac48383e507ba 0x10a41608f4f1632 0x26da657c1ff0856))) (q (q (w 0x2c340ff8a051ade 0x3c942034d199e9e 0x346440b82030fea 0x1eac4838aff20de) (w 0x31f47a78b0d1632 0x7fc21584290582 0x4440af4caf995e 0x824792881703ee)) (q (w 0xf6c87687d30fea 0x1eac0ff8429195e 0x31f47a78b0d1632 0x1f4c09c87f48223) (w 0x44445d82210436 0x7fc58c87ab03e6 0x16ea088c90711a6 0x8a40e18ac50452))))) (q (q (q (q (w 0x26dc05c8f4683e7 0x7dc0fc87ab027e 0x8a47a78a0515ea 0x7ce50181f31206) (w 0x26e602781451371 0x2d12501c1b11e9d 0x3dbc0704ac587c2 0x2c3647884d3121a)) (q (w 0x2c66344838907d5 0x79263ec03701bd 0x234c79c4caf92be 0xba420b4d19920e) (w 0x1b4c386841d06e2 0x4740f38b3d1472 0x24140c881890756 0xfc444481111086))) (q (q (w 0x2b1445d82ab0386 0xaae04888171e9e 0x63c03d82c101c1 0x43c469816304e2) (w 0x35be11e80530556 0x38478cc4991f81 0xec0c782c10592 0xaac08a8d6f006e)) (q (w 0x14c11e890711a6 0x140c01487228557 0x27c421086810e1a 0x3dbc0bf855f1222) (w 0x134c2658587121a 0x1d5c3c585b1099e 0x210c48288d3055e 0x8f4088890711a2)))) (q (q (q (w 0x22ec13c8d191206 0xa629c8a03158a 0x8f40708f05080d 0x23c4014831300a6) (w 0x3d3c05680af10da 0x3220bfc0911406 0x18bc07080650c62 0xaac0bf8053047a)) (q (w 0x161c65d40c9902e 0xc7415787570b62 0x17dc484863510da 0x234442189050d06) (w 0x161c0ea4cbb8222 0x32ec3c487530b62 0x157c087891113e2 0x234c032808704e2))) (q (q (w 0x240c11e8111120e 0x3d3c56288bb1a32 0x5fc29c80911406 0x32448688170556) (w 0x326029823d01c2 0x161c138810f03a5 0x1d5c47885b1204e 0x35443682af0052)) (q (w 0x5fc06483130662 0x234c04882ab0a72 0x4444688843120a 0x14c68c8903047a) (w 0x205c5018ac51176 0x259431989088053 0x21c2af891113e2 0x234c26980d911e2))))))) (q (q (q (q (q (q (w 0x240c11e8111120e 0x2b1445d80531a32 0x326198886d0052 0x58c01f8f1901b1) (w 0x6440c78115021e 0x234c16082c50192 0xa4029823d120e 0xa4029823d01be)) (q (w 0x24347b780de8193 0x14c13c823d0192 0x3cec0c840c98052 0x14e40148053047a) (w 0xfc24c417f8192 0x21c0c7827108aa 0x36416082c500f6 0x5fc08a810f01be))) (q (q (w 0x234c01480c90a72 0x7cc029823d120e 0x12bc33a84548053 0x43c4db82d900f2) (w 0x2140e881d7022a 0x280c7a7890711a6 0x257406f4079847a 0x3262c385390b62)) (q (w 0x44c0e8807b21dd 0xa411e8a0313fe 0x27fa03cc0791e9e 0x280c0e8808514d6) (w 0x5fe7a78029047a 0x2d1445d89f10191 0x27fc6d7817f1c8e 0x7540e884b7010a)))) (q (q (q (w 0xa4481811111a6 0x12c11e8d191406 0x407c4ff40c980f2 0x8f401480c90226) (w 0x105a03cc0790096 0x10741ca82e9055a 0x36bc45d89f10842 0x34c4ff842b06da)) (q (w 0x74425b808501aa 0x43c35e870d03aa 0x3c940b186d50da6 0x234c08e803703ce) (w 0x22240888843120a 0x205c11e81c307e2 0x2447a7802915ea 0xad420b40c980f2))) (q (q (w 0x108420e868305d2 0x1d5c3a7871512c6 0xeac48888bb0b62 0xdb46d783db0a72) (w 0x34c4ff8189030e 0x7442c384b7010a 0x210c48288d303aa 0x8f40e183f10222)) (q (w 0x3d3c0148d191206 0x2c32064c0c900f2 0x26da069c04b015e 0x27fc04280d31b82) (w 0x280c064810f0226 0x3464481802900f2 0x235a014cf4f047a 0x188c6e3407989a6))))) (q (q (q (q (w 0x32435f84208193 0x1a3434885f50756 0x2f3c64140c98222 0x156c06440d385be) (w 0x234c43986670b46 0x205a06ac90d120e 0x18ec6e6417f9e5e 0x37320e9c66b04fa)) (q (w 0x9dc31d81f38cce 0x2f7c5ac8c6e8557 0x12be3e98889102e 0x12bc11d90af1e85) (w 0x7240c983510fea 0x101c20183ab07ca 0x218c4d284270856 0x18ec7a7866710e6))) (q (q (w 0x12de0e982ab13fe 0x234c503855f1f7d 0xfa2335c667120e 0x12d433580c90abe) (w 0x199c4398dc701aa 0x21b425b88bb063a 0xaac31d890711a6 0x3d32064c63503a6)) (q (w 0xc4c6ed40d58476 0xb3c03982ff05be 0x1b5c20184050de2 0xef442581e706a2) (w 0x222408887d317be 0x205c4368f4f1222 0x9341248a8e83a7 0x18cc47880a303a6)))) (q (q (q (w 0x354436863b102e 0x240a155c0c90c6a 0x27043d584e30b26 0xb041c489ff196e) (w 0xaac215842910c6 0x28c64e42ab8c76 0xb3c859831d131a 0x254225bc8f10222)) (q (w 0x18d4436898d0146 0x44425b84070326 0x22ec7a7863311e2 0x205c06482ab13e2) (w 0x240c26b8f848193 0x6ec4788cd709a6 0x3d3c46980c90c66 0xaae18e8df88193))) (q (q (w 0x1ac436384d30149 0x96402f80cb014b 0x7f40fd82fd034a 0x474093812112da) (w 0x1f4c5df89dd0e1a 0x24408888d11086 0xc7420c81dd0b5a 0x333442281f88243)) (q (w 0x2a6c093cd7b0462 0x21b4444828d0242 0xd3a090cf4f0122 0x10a21a7c6c30e0e) (w 0x22ec27187ab046e 0x157c50341218242 0x177c26e845e896f 0x1c9c485861f08bf)))))) (q (q (q (q (q (w 0xbf41ca812b0d5e 0x1c344b689d50eba 0x4444688843131a 0x28c050809b051a) (w 0x98c22f466b863a 0x1bb438682d10eba 0x9bc39384151df2 0x28c7b386af0eb2)) (q (w 0x117e18e80a10136 0xd4433ac78d1439 0x78c36a86bd072e 0x243c22f81950256) (w 0x27c41d983ad200a 0x1f4c01487f50cd6 0x210c48288bb0556 0xa342ea811111a2))) (q (q (w 0x48440b8f171112 0x19d4487445f90da 0x1af41cb835106a6 0x4ac0ca8c6f0daa) (w 0x1c0c16a86ac86a7 0x24141aa83971216 0x9bc18b900511a2 0x24441a98f670df6)) (q (w 0x24141de83af0772 0x17541f888d11086 0x90c3fa80a1051a 0xc5e21482490fa6) (w 0x1bc42138ef5080d 0x3afc1ca81930e06 0x10a41248bdf062e 0x48440b8f1708be)))) (q (q (q (w 0x222414681111e9e 0x93c214412190da 0x3c5c0dd8f14862f 0xc5e048886d062e) (w 0x47411a89dd0fa5 0xd4e08881fd03f2 0xd4a1d7c2351379 0xc740488f170376)) (q (w 0x4744ee43539176 0x8e409381fb0fa6 0x27c44b243b98222 0x16ec29c85651222) (w 0x205c15587d30496 0x22ec18e83530772 0x2440908903062e 0x222414681111e9e))) (q (q (w 0x65c7a4412190da 0x210c40b8ee503ca 0xc5e444811111a2 0x28146668dc3136d) (w 0x105435983170462 0x1f4c36080290fea 0xed41d983ad0de6 0xc745ce8301143e)) (q (w 0x210c4828f4f1176 0x222414685d50222 0xc4c213402990da 0x8dc1248bdf1dca) (w 0x175408880290852 0x240a18bc12110da 0xeb45ce445f945a 0x287c594841504de))))) (q (q (q (q (w 0x44442189051176 0xc7c180896d0e1a 0x65c35b84e308be 0x3c4c07488d11086) (w 0xa3418086f30d82 0x484772813117be 0x21b418b87ab063e 0x205c44481110baa)) (q (w 0x138c794890281d3 0x2d1445d8b9d13e2 0x3b945ef80e90fea 0x1754483811111a6) (w 0xa3418b87ab063e 0x3a6090886d1112 0x2efc45d823b0851 0x44446983af0fa6))) (q (q (w 0x3a42718903120e 0xc7c180896d0e1a 0xa3409083170f56 0x401a074c86d1112) (w 0x3a4090c9090192 0xed425b87d281d3 0x241c44488d313e2 0x11345ff43179176)) (q (w 0x351a22fc59708a2 0x41c1b446758b26 0xa341a983008d5b 0x222480380c91212) (w 0x1c344b6831d0832 0x21b407483ab131a 0x1eac7a08f4f0222 0x8c07580a486a7)))) (q (q (q (w 0xbf41ca839100be 0x210c090828d0052 0xc7420c888911a2 0x263438689d512da) (w 0x44443680e90756 0x8e0ee83530196 0x26dc14680ab0771 0x3240db81b31212)) (q (w 0x240c11c900719ae 0x3d3c44488d30046 0x8e1a9886d063a 0x2f7c02fc24b1379) (w 0x2224469828d072a 0x263438689d5120e 0x44443680e90756 0x296090802306a6))) (q (q (w 0x1064444866b0051 0xa643680e90756 0xa448480c9121d 0x8c40b80a51206) (w 0x32da011d00506a6 0x3642014c9af0492 0x3b9439680c9059e 0x3c5c7a780e90222)) (q (w 0x21b43d5831f03ba 0x36441778ab2814b 0x138c5ba89028243 0x241c46980290f56) (w 0x387c2d889028367 0x1a946e3824f0b0e 0xbf41898a730856 0x1d4c20389c5059e))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c38281930de2 0x27841ca8ebf11e2 0xa340d98bdf014a 0x222408880c91212) (w 0x3a41d5886d0c76 0x7747a780231176 0x8cc61940a5a00e 0x3d3c01188bb11a6)) (q (w 0x2bfa0d9c0a5102e 0xd4e31d80d51d56 0x3a21dcc23b1e81 0x29440b81b306a6) (w 0x36420d9c0231176 0xd4e17582f31b8e 0x1eac1a983b90855 0xf8c1ee89ff215e))) (q (q (w 0x22ec05288170366 0x8e0748f4f0046 0x3cfa052c4af0fe9 0xdc435a40e987b6) (w 0x19fc3c58715083a 0x6ce19283210fce 0x1d7452686170bb5 0x6cc210870d0e22)) (q (w 0x3ac50e89110bee 0x444421890506a2 0x2bcc6e640eb921e 0x18ec4888a5d0bee) (w 0x3d620d9c3ab0f02 0x6cc1dcc8730cea 0x8c064890913aa 0xe4407583948367)))) (q (q (q (w 0xeac485878d0366 0x242445d83f11112 0x6ce7a7890f0192 0x2424485878d01d5) (w 0x3ae1f88391072a 0x188c32f841b1221 0x19d435286a310e6 0x106e20e863711e2)) (q (w 0x2754526870d0f02 0x243c08880eb0e06 0x3cf450340eb9212 0xed43e9863711e2) (w 0x3240d980eb13e2 0x3d3c0118889121e 0x3cf47ac40eb9176 0x401407541b38046))) (q (q (w 0x1eac05a8b7a81d7 0x2d626984e311e2 0x240c4d38f351579 0x2a4205aca17016a) (w 0x1e041f189111c3e 0xe540c989d51dc2 0x9241d58bdf1d7e 0x3bbc7838427102e)) (q (w 0x241c4448111066a 0x8c48780c91212 0x16b407590051e9e 0x197c56944af9536) (w 0x242431d8fef1222 0x9345ef87d30192 0x3ac25789030476 0x2f0c4449005121e))))) (q (q (q (q (w 0x12bc4819005121e 0xe2432d85b88c2f 0x101420182c120de 0x185c7a584290856) (w 0x3243c684af1206 0x8c4839005121e 0x1a82075c0eb1e9e 0x18dc2f344af8c46)) (q (w 0x40c4db80ad0bcf 0x100a30bc06d0046 0x3d3c0118617061e 0x2f7c617878a8c2f) (w 0x109c1d580e90cfe 0x19bc2fb8ecb065e 0x28746e689110cbe 0x205c31d89070222))) (q (q (w 0xb5c064878d1212 0x188e0118f4f0806 0x40c1ae8d630621 0x241c469862307fe) (w 0x3ac1428f4f0046 0x3ae80386170326 0x2d40f58f070bcd 0x2d601180eb1e9e)) (q (w 0x2d420280d51e95 0x362a06ac0231e9e 0xe4c4ea878115e6 0xeac07485f717be) (w 0xcbc74b84271222 0x22240648ee11212 0xb5c2028351120e 0x8c05a840705b6)))) (q (q (q (w 0x3b2a05ac0d51e9e 0x37341c28bd11d2e 0x2d480340d585ae 0x3a613e8f7a816b) (w 0x3ae48388d300bd 0x7e407e8eff02bd 0x8c05889990472 0x2f7c6048c6e8163)) (q (w 0x3d3c44480b1102e 0x2c607587d30626 0xed450381b30fa5 0x22ec44483ab13e2) (w 0x324484841b016a 0x1c343b78781200e 0x2d445d80230222 0x2c47c485b881d7))) (q (q (w 0x1eac07589d50da6 0x22ec0888421064e 0x19d42698903016a 0x2c6011863711e2) (w 0x197c7ac86750d45 0x2c438789630cfe 0x401c06489090bee 0xee448840b18046)) (q (w 0x8e01190070162 0x27c418b859910e5 0x2d480380230756 0x2c657386a08047) (w 0x2fc205acf711565 0x90409c40c9856a 0xb7c03980d281d7 0x28c31788f08273)))))) (q (q (q (q (q (w 0x21b409c881703a6 0xd0c21383e11396 0x29209cc023121a 0x101c0c98ca918ea) (w 0x4e47a7840306a2 0x109c1d583e10c62 0x8c48689ff0686 0x240c3178f46814b)) (q (w 0x2944124824d0f56 0x24344e589551a0e 0x15dc32c41398046 0x19bc0d9c4050d46) (w 0x4e405281d386ba 0x2432052cf4f200e 0x27c209cc0230c62 0x8c48683ab20c2))) (q (q (w 0x34a0f5c0a5200e 0xc0c0518817024e 0x3d3c1678bcf07fe 0x64c0bf40d390da) (w 0x1eac069840718ea 0x1bc4360870d14a6 0xe44381870513aa 0x222408888d906a2)) (q (w 0x7ac43688bb1e9e 0x23c45b6828d13fe 0x18b43178dc51212 0x2434444813910da) (w 0x2947a790070046 0x10142bb865c81a7 0x10841b5867e824f 0xe444ea870d0f02)))) (q (q (q (w 0x2424146812706a2 0x24444f8862d1b8a 0x371c352865f10da 0x34c3138c770c62) (w 0x8c48688890222 0x29445d8f4f200e 0xd7413e88d88047 0x22645488890814b)) (q (w 0x13f432580ec81a7 0xda209cc73d0a3e 0x41ba0bfc4f309e2 0x7ae21584290582) (w 0x7da117c22f1c85 0x38440fb431797ee 0xba41bd8a6e86d7 0x3940b382b3003a))) (q (q (w 0xdee0f381690842 0xee626d84df1401 0x25c43c863711f9 0x93c41187b7012a) (w 0x37c42c0441b8476 0x6fc3aa44db8afa 0x239c4e18cc909bf 0xb6c68d45e7853e)) (q (w 0xa7c47389c30bce 0x179c5828fe28bcf 0xf2c1ea89268bcf 0x188e7558bd08c2f) (w 0x25e21bdc37b0839 0x52c0a887551a26 0x3914872465b8bce 0x33a4273865f121a))))) (q (q (q (q (w 0x1a5c49f865d0cae 0x24e44a083ab0f1e 0x179c1cd865b1046 0x249a30bc6170fbe) (w 0x185e30b83cd07ae 0xe6c30b82d70805 0x196e1d086178bce 0x102c32d829f09bd)) (q (w 0x137e7f985e719da 0xa8443a878d166d 0x185c7f082db1896 0x137e26f89390bce) (w 0x179e45983b71135 0x185e13982710691 0x225c41280671911 0x250c1db898c8cb7))) (q (q (w 0x22f2335c8971192 0x2ebc40c4675a12e 0xeac21386d88d63 0x1b1e18e82fc8d7f) (w 0x1b6c17f81e71d71 0xef43dd46ed8d86 0xacc02446fb8f26 0xace24986108093)) (q (w 0x29da308c2f50d49 0x107a39ec99f07ee 0x1cf41fa83fd12a2 0x19404747598146) (w 0x1f4e06f80e10f13 0x15412a484380a6 0x27d404780dd01b6 0x1d62422c5930b3a)))) (q (q (q (w 0x24ac575486d863a 0x117243cc59311d6 0x23fc59c87b92142 0x2ce222ec8790b26) (w 0x117483a48798b26 0x6f44d18da89113 0x31041b448bb801e 0x2416203840521f2)) (q (w 0x23fc745887920e9 0x21e64e5893f0c66 0x632483c59d1d41 0x1dc4874490980a2) (w 0x398c53581ea921b 0x24460d28407045a 0x24ae350804519a9 0x2a2a4a8c3b51aa5))) (q (q (w 0x6ec796495d876e 0x10a41c081ea92f3 0xed4105884a934f 0x62c24a8ad6936f) (w 0xb3c4cf49dd830e 0xc7420284030326 0x27fe32f8d7c93e3 0x3c2a501c5871635)) (q (w 0x7240e74a1f8246 0x2a2e1da8394839f 0x83c85d4a8f8246 0x2544e48a529523) (w 0x92407049c98636 0x4d48238c889537 0xd7c1b08ff0958b 0x116c106903695a7))))))) (q (q (q (q (q (q (w 0x243c43d8e2915af 0x24d4412891d0fc2 0x323c7518a5490f7 0xd7c1b08427120a) (w 0x8343ed490586ae 0x10b249ac81f122e 0x82c33a4a559d46 0x11de23b87d51032)) (q (w 0x29560ff8d7114aa 0x20943f08001121d 0x642c892911fe 0x401c3eb8ed91fb9) (w 0x426c0c9883b1af2 0x1e6247fc62f0c5a 0xf0c1df898309c6 0x3c4417289490842))) (q (q (w 0x13ec25686a50c56 0x132458d84a10b0e 0x10c422c870d0e9a 0x78c4038be90da6) (w 0xa3a1e1c53f1fca 0x26c3d780f106ee 0x1484506842105fa 0x25243768a911c32)) (q (w 0x1c5436186db13d2 0x1d5c3a680df05ca 0x16c416790f905be 0x16042c2858720f2) (w 0x3f9429f83c30326 0x9546bc90070fae 0x13e417c863910c2 0x1a9217eca4908be)))) (q (q (q (w 0x27d45ff8377959a 0xf0e2e285f30c06 0x24141e182fd1075 0xd845248a5511fe) (w 0x341ce811d06be 0x55c0a2839b1caa 0x54417c803f0062 0x3f9a17ecff715a6)) (q (w 0x1f5c7ee845b100e 0x20ec0c98d79200e 0xd8431b86352136 0x16bc0ab814506be) (w 0xbf656982fd02a2 0xb7a1e1c4b31c7d 0x156a376c0db05da 0x18e42c985b516c6))) (q (q (w 0x34ac5ff47999492 0x1814301800b137e 0x34aa3d7c00d1ed6 0x13e45b848ff8b46) (w 0x2dbc69a490588a2 0x1e6431b89050ab6 0xd5c1af83610f5e 0xfc0ab800d073a)) (q (w 0x2b4c1cd82fd1492 0x1ebe2ad8abe8f33 0x942482c1932135 0x26fc5ee4251868a) (w 0x292451185610ab6 0x2b4c00682fd0f32 0x6fc68642fd8736 0x2024487c2770f33))))) (q (q (q (q (w 0x260e1cd8a4905fa 0x27f2487ca49121d 0x2652506c72d059e 0x288e4e581ff1052) (w 0x288c50680952059 0x288e0098313068a 0xb3456e86250c89 0xccc51185ae859b)) (q (w 0x182473b868f059a 0xd5c1b0890f02ba 0xbf4009839d023a 0xb364c1839b1492) (w 0x56e2a5855f02b5 0x1f02199cfd301b5 0xb34347c155036e 0xb3617e800706c2))) (q (q (w 0xbf400383610d1d 0x1c0df89c28d1f 0x1f062d782fd0026 0xe6c524879905f9) (w 0x1a4c16580f4921f 0x367479b85650ce2 0x12e453940f583fe 0x6b435281d7080e)) (q (w 0xd5c48780f50b4e 0x10a434782cd05fa 0x1cfa07ac39b03fe 0x295475d8149035a) (w 0xd840ff842901ea 0x292434782fd000e 0x16ac03440f58736 0x1a147b5863880d3)))) (q (q (q (w 0x56c03e85990d46 0x18e203ec013000e 0xd5c314815d18ce 0xb343e082f91492) (w 0x29cc4fe41498736 0x1f0417c807d0292 0xbf4166868f1492 0xe6c1b0835f073a)) (q (w 0x27f417e41498d4a 0x343430689f48597 0x1a4c0a482cb07fe 0xe741af836100fa) (w 0xe6c52482fd0026 0xb343e0868f05f2 0x3f2451485e280fb 0xb2e2e389148293))) (q (q (w 0x94a25cca490f31 0x382c23a815b00d2 0x1c25c8277058a 0x10a42138a490026) (w 0x1a475a8abe80d3 0x1c1af84271d46 0xe6c524868f05fa 0x123c7cd8d0c80d3)) (q (w 0x4c4fa8a490c1a 0x1d2223ac6931492 0xe6c23a8007037e 0x11d61af82fd00fa) (w 0x128c264852908f1 0x18cc23a815b0896 0x1f45248013000e 0xd7c1cd82fd0d1e)))))) (q (q (q (q (q (w 0x2524506883a82b7 0x24405480bb0b5e 0xbf408e836102b6 0x1a407a807d059a) (w 0x11451d40698d1e 0xe1483d407d9092 0x3d6367816a8177 0x56e15c8ff51c61)) (q (w 0x208a0b5cd391485 0x1c5436d898d03c6 0xbf62428bf4859b 0x148a1cdc12d03c5) (w 0x128e29f84758252 0xe8c71782971d1d 0x39547cd44b9874e 0x2dac71586a50b8f))) (q (q (w 0x109c13b8633080e 0x18dc6dd468587a6 0x8ec46d8eb48d1f 0x10b415f80d72022) (w 0xf4c3198b6b171e 0xf42d780450106 0x290c40c40d7873a 0x40421cec91b128e)) (q (w 0x20c0228c8f049e 0x1e6633388628e93 0xf4c6208e7f1c62 0x16bc06b87490106) (w 0x203476f8fa481af 0x42fc3fa47498f42 0x1e563f287950f7a 0xf4c45886331cf1)))) (q (q (q (w 0x1fd61238c8e8f83 0xf4c06b87c1074d 0x43f486540d78106 0x1f061278e15196e) (w 0x36ea3a4cd010e91 0x205206bc68f01ae 0x31020b5c23b02d6 0x421c0b5468f8676)) (q (w 0x3b320b5c1ff11e6 0x243e1e98e2f01d2 0x1bcc36090730f29 0x272c04147958602) (w 0x243a06bc0d7128f 0x243e31b80831d2e 0x23cc3198b5f1fcd 0x20c02283d31882))) (q (q (w 0x243e48785af01ae 0xa5c14f83051d25 0x38bc25c80690742 0x35c04183d31492) (w 0xc1603483a6852f 0x23c225cc3d31c02 0x1f4409285771d5e 0x1a94342816b102a)) (q (w 0x23fc17982eb1f32 0x16b403490f1084e 0xf4c52482970b5e 0x323c11d824f145e) (w 0x20c25c8285121e 0x282446c416b81ae 0x20c1e9829702d6 0x20c4e580d781ae))))) (q (q (q (q (w 0x189c09386a482d7 0x18c446c8dc506c2 0xfc582429786c2 0xe470146858082) (w 0x9ac21e8b368073 0x243e7528ffb04ce 0x4143c785ed15ed 0x247fd83a917ca)) (q (w 0x436c1d4498386c2 0x1e4459b49c386c2 0x18e4342c0390d0a 0xd841d48be5054a) (w 0x2f944c182971f42 0x270c59b843d0752 0x18dc814479186c2 0xea45f28791053e))) (q (q (w 0x1e34342479186c2 0xf5c3b889008d0b 0x49c1c48ecb21d2 0x23dc40a87d111e2) (w 0x18dc3c78d9b139e 0xd840b582f905ae 0x345f281931d4a 0x5440ab81451d4e)) (q (w 0x1dc63c89021121e 0x43a2342c6330d09 0x23c418e820b12be 0x23f445c88150fa2) (w 0xeac3b885af0d0a 0x3a9c0a2815702a2 0x2f948108193121e 0xa5e0b582970f22)))) (q (q (q (w 0x1a1657c80fd1fe1 0x1b6c16681e3101d 0x1dc67cd86a4859b 0x1dc23c8c03f006e) (w 0x1e441d4884f0082 0xbbc7ee86330d0a 0xa5c202840300e6 0x1a1605f8a0e8083)) (q (w 0x1b4c386898d1fc5 0x1f5c803820b21d2 0x3723b8c1931076 0x161412a87b5098a) (w 0x49455685931e02 0x1a5c8428f7d0d4a 0x1823c8c83b0fae 0x1a9422a8593009a))) (q (q (w 0x2443dc89c51b1a 0xc740928a390ed6 0x1e4449f87e1104a 0x34003862f04fe) (w 0xbb417782eb059e 0x43246ce4061a00e 0x101c176806103fe 0x3f94317827d0ee2)) (q (w 0x5ac1d583d90d0a 0x18614b835f00d2 0x85c4108e610fb9 0x2612342c1ff040a) (w 0xe9c72a803301b6 0xb7487c806105da 0x16bc49c8bd90e7e 0xd5c55980690c6e)))))))) (q (q (q (q (q (q (w 0x29cc35285931232 0x23ec3178407138a 0x152c29a479186c2 0x2acc034879108c6) (w 0x23ec31789c514e6 0x101c1ab88e31246 0x388a231c3611782 0x34245fc8c651a1a)) (q (w 0x1e4628d84550a96 0x1e42427c5991a1d 0x3f9a3c8c35f00d2 0x1c3168fa3016e) (w 0x2acc6c58b1d14e6 0x10141ab84070cee 0x23c65f2884f1782 0x24fc48e80db1b79))) (q (q (w 0x118c1d386970066 0xb7487c806105da 0x12f431786370b5e 0x16046a584c50b26) (w 0x1cfc27c80070b0a 0x213c47880690f22 0x2e241af8ab51782 0xce2038be5080a)) (q (w 0x1dc2030c4650b8d 0x16bc03083ab07b2 0x9a40dd8fdd0c6e 0x1f82030c1bf037a) (w 0x18e44038e2d07b2 0x36a231c4bd08b6 0x138c17987b9009a 0x1a942628e750c56)))) (q (q (q (w 0x5ac7f280610afa 0x6c40c984631fba 0x13e480381bb1076 0x9a40348b8908aa) (w 0x24fc01981bf037a 0x47f240619af2 0x21e43198f7f0b5e 0xe3c03085d50c6a)) (q (w 0x115433c80330376 0x2e243d7891d00ce 0xf642af89088003 0x3f74317800080c3) (w 0x632231c8b110f6 0x21841d38a3f109a 0x171e03483d90abe 0x134425484c503f9))) (q (q (w 0x171c2318ca50376 0x13e40348b890f5e 0x2231c8b106be 0x2268c8b10c62) (w 0x134423188b10c5a 0x3f7431687088003 0x2e243d7891d0c66 0x64c40387d688c7)) (q (w 0x2e3c019883b07b2 0x30f446c8277219e 0x116c45890490c62 0x24748038d791fba) (w 0x118c0008b890f5e 0x1836306868689a3 0x1a2412a8a1101bd 0x1a8c30684990abe))))) (q (q (q (q (w 0x2443dc804d1f36 0x20ec23289f1012a 0x3f940de81bb0e96 0x5ac2d78405127e) (w 0x12f431b8bd90c5e 0x1154430806709a2 0x44588b890f5e 0x109c464400188c6)) (q (w 0x1af41ca8a8f0756 0x290c0f383130daa 0xd04573907c88c7 0xd1c431833b21f2) (w 0x1d4c50186a489a3 0xb7448e870505de 0xeac6c8824f072a 0x2e2426884270856))) (q (q (w 0x225c28d80671162 0x14e455f8e288c1b 0x1b34360870d06f6 0xed4547870513aa) (w 0x225c146860d1fca 0x19c49488e910b2 0x49404a87b90136 0x22c428d8bd90fae)) (q (w 0x16bc41d80a31fba 0x1c262cc8c808d0f 0x4226859717fd 0x1cfe38488eb1712) (w 0x1f843dc83ab1d65 0x14f421184e312ca 0x18dc2d785b5123a 0x259c4c6477180ce)))) (q (q (q (w 0x2aa43b8874a8f23 0x1a8c28c850d0a22 0x5ac7f28bd9127e 0x146c39f8943097a) (w 0x144645886331af2 0x2f7459d850d1891 0x14665f58c6e8a1b 0x14f41db8beb1721)) (q (w 0x1dc62c98b808e7f 0x268c2028a1306d1 0x21ee54081bb109b 0xb7a426c84d0b01) (w 0x23c642681bf1aa2 0x318247bc27d18c1 0x23dc35188d9070a 0x1c22478c8f11247))) (q (q (w 0x3f74577855f0ab2 0x3b5a384c9cb1712 0x196c29e86d30e9a 0x247232dc91d00ce) (w 0x161c2c98ed70a7a 0x181c2a58db692bf 0x1f845aa8b4e92cf 0x19c76b85471f76)) (q (w 0x2b241ca4983923a 0x7e45a78237023a 0xc0c0488db103fa 0x260c3ab86c30e0e) (w 0x329461e89671286 0x165c2c982cf188a 0xa342c3859913ea 0x2e2444b887b080e)))))) (q (q (q (q (w 0x35e42d7893b11d6 0x18c431788bb0c5a 0x6ec01988b10376 0xcc458487b9162) (w 0x260e458884d12cf 0x1ee447b83e71abd 0xc6c1678559028e 0x2a3c18083030fc2)) (q (w 0x1a921f3c897051a 0x152a2accbf92046 0x1bc41f3855917ba 0x1d2c36a86d70d7a) (w 0x6c40df81e50236 0x2e2462e89830326 0x18b46bc806711d6 0x20ec05188b11176))) (q (q (w 0x16bc3178fdd10f6 0xf9e4e58fe50c62 0x2fe42acc1bf0e95 0x22c431788bb0066) (w 0x318437386449307 0x1a4c339869d1306 0x27d42a586070d1a 0x22c45c483e70b32)) (q (w 0xdfc52043e791d6 0x18b447583e7089a 0x3e0484643e78c5e 0x19c47589f52046) (w 0xa3409a89e08dcf 0x434988970756 0x1b9c225844d0c0e 0x22ec03388eb1712)))) (q (q (w 0x21ec41d80a31162 0x401c22d86310b5e 0x35e43178fdd07ce 0x166484646e78c5a) (w 0x30f43f0855f0ace 0x1b9c29c837f1a7a 0x2e241f3900708b6 0x35e403388eb1162)) (w 0x21ec41d80a30c5a 0x18c42d7862f1fba 0x6ff 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,616567287472367400796730876018),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(17,14362787926),(20,869297544836096145),(21,846849518089030855946956030024),(25,12550856858),(28,1094477526070321287),(32,6899906540167394336846),(34,106115153797167),(36,9740205157030922625030),(43,7822338328240803946633),(47,1026944423118971025),(48,41376846263335430834019385453212500103),(51,16241279009),(52,1121499123834839191),(60,123158389465167),(62,67706967165886084789911686),(63,6383294111765882896523),(65,16644579511),(69,584369360253532965990552436874),(70,8117342099539577962640),(78,136126074233601554334350604022784301588486),(82,133603213615278),(88,129754922918058),(90,136355684122809),(91,9150620989088540336225),(93,16107610291),(96,968376735967305887),(98,927837191354318991),(99,963870386419859607),(100,2271889873848535090615370587144226),(105,931005871429744064899861381174),(106,599235522975885525957647655083),(107,131954348843086),(114,708186330525489717430808944659),(116,16712073397),(117,1026944423119003801),(118,103375628089503363965288518),(119,282270278373146871828672757766),(122,130869466852459754039705608),(125,954879131560116373),(130,133605830647955),(136,14362001441),(140,1349350272047792569611518550783156927389179926),(143,557138306314228841378277933192),(144,74962329882513531613905069),(147,1094498969097560242),(156,15054083459546891345990),(157,824246153520562329),(164,23879015370789649801011222),(167,532372856547274895651708911754),(173,5050914272048220563494363479810217),(174,1026919683100868776),(176,134156727574675),(181,12953509966),(189,73148129613460224030416975),(191,968389930576674995),(207,163425615864559321056148537350),(217,134156727574706),(224,133052651937889),(231,8154168030943002083464),(233,16308986037),(236,35365286459710967164330002),(240,2089306092920087586909012038434833),(245,1026926829993549984),(249,136905507078316),(279,15100797085),(296,596745133905803393653261172888),(301,133605092925618),(305,194621209395299),(306,873790146729820294),(307,873792345753075846),(308,873796743799586950),(309,124804368777350),(311,14905419600110310195234),(312,873791246241448070),(313,873793445264703622),(314,873797843311214726),(321,107214464712872),(327,2089335797133173826439968242941962),(328,10846928735012546469894),(329,10847144907794660253702),(330,1012665177679264893948108488729),(331,133603213631566),(334,8929264569304701395113),(339,1035927981531660455),(340,932356183674699911),(341,34154552728566677006180377),(343,71946493676246668789299004826024402958),(345,1080992019110371496),(350,1008911879848984609),(357,1031447472856350753),(358,8782877627634299040958023794376726),(361,11142315338119512449038),(362,2170465435547780508135207559380998),(366,1089988769246183595),(367,95669055742090),(368,102266125508746),(369,4787153802219367304919365920620682),(382,36271648864092855810228258),(386,9187320823005027131558),(390,75264561364439886183399599),(395,55012028466727876987764790),(409,596756014348905416957197648008),(422,1080969475564880016),(423,1072112596985051201050039861270),(425,9187320823554715820205),(426,11289920815357093109778),(435,837769598330101906),(436,1089971177462849682),(437,5903674260600472551478),(443,133055672664269),(444,7626485626920758319577906935300162),(445,239478555724302879372056982676053456799775627191435274),(447,136905439977586),(449,869282149592932502),(453,134700644655253),(461,10551929440923711389715),(462,326708294157513406181957256344753058005006),(466,968374535870177414),(471,1026944423119020185),(476,14315123814493300736017),(481,111611974221965),(484,1008889889078911009),(487,864776900026572833),(495,9187577554574280925337),(523,247606446115881701997610811420),(525,8855450571410420662287),(529,299615645461891771488432029721),(545,14794739153262386675778),(553,326709291443578763060133405436107263696928),(558,8929237559802907336818),(559,136904500224194),(560,12027736546106405347334),(561,40211459203376132047637477525943402510),(569,1035945575865450695),(570,12617969311017995788313),(571,1008911880251703329),(572,1035945575462789254),(573,1035945575865442438),(591,8744783628215225221314),(593,12618009843414642122777),(596,113263389532298),(599,1998957),(603,75264598415563367214678169),(604,1121502422638190758),(605,711654513233231905),(608,1026944424528593056),(609,7933032281490435760271),(614,1121515067961442441),(616,68915893003516763620647050),(620,11142342353119804121105),(621,8117513250619136376978),(623,1080966727188471920),(628,1522279351851835410),(636,1089988771796639890),(640,113652751966364216383176756),(646,9039994599733420802254),(648,599235522680827703766226452567),(650,133606300901530),(652,4462429720891308869868042066280473),(674,67797767492822911137718506662618742816),(677,9187505488733838868674),(684,8929066390027691409522),(685,9187505493132019597506),(686,8412728726838417309849),(687,9187505488733100589209),(693,8486430102296889712670),(694,58035339139943329654644769),(696,819754099772031030),(703,1013425378637856907),(710,30226576963107594317611036),(712,8412728714191080464529),(719,16309297365),(720,8412728729037172129949),(724,1026942224498704541),(727,1425454),(736,100616656593031),(737,136903694672053),(738,1982691),(739,22747317934228863776048830940229993565286284247193),(743,711652309847171095),(753,12322780866295170981919),(755,9150449853946866901047),(759,8523418197380820164758),(760,131956832059439),(765,73146911993221933660700786),(766,13282160193960348811304),(767,972895730905047175),(774,329425402496696138554908529686185767018518),(775,1117024664621465768),(776,14765367437),(777,74962293209710013011329184),(778,72544072590572630381633702),(779,594269858843580798572375916678),(781,616566985757439349450776002744),(785,1117025764602486956),(789,131957301805228),(804,13208395741161340067878),(806,222109201236019),(813,40213690582902854463893860698729144334),(818,1675403390463148084),(820,1121529913046376658),(821,6490985164575116540406651842584608),(826,8265006119717513207839),(827,1117027414004367540),(834,6752201943598789566493),(835,4908793786852107129988781846487055),(837,4464634531228745654297),(839,1121502422369673361),(844,9187505493132019622091),(851,1117022464725639347),(853,14351864145614343323654),(854,1089987120515678387),(855,14499438098204019736582),(856,767590530032437710360200798258),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,9150593966943838666809),(864,3514655),(865,3547439),(866,3318025),(867,11142342363015744405542),(869,3449113),(870,3514649),(871,3547417),(872,102816284008587),(873,3383583),(876,9150593972441799458873),(877,3547423),(878,14499591230488700059682),(879,14794739135668052885538),(880,14499591248083033849922),(881,3187015),(882,1697905443869343766),(886,53199156300176595014992008),(888,3481903),(890,106114617548960),(891,3186995),(893,9150269686871960772624),(894,1013412731167154326),(895,1400672816600907808),(896,299601136580997818180438376462),(899,3547447),(900,9187568552321351884878),(901,837753101695328313),(906,3547457),(907,3219829),(908,16617236399593237087901235419493253126),(909,1040449725516685447),(910,3318087),(911,14942313105852063088706),(912,58035339135439730027274273),(913,15052993570294320398402),(914,711649014735487006),(916,1843233),(918,14508844018487257410486286),(920,3481935),(921,3514703),(924,3187027),(926,160950038534037874867708354574),(927,4462429723612535707182718316175386),(928,3449175),(930,3514711),(932,39881180769764110437079925278097326112),(933,1089951383434608754),(936,7158178958401818673286),(937,3514721),(938,1080944184179867760),(940,23878683279857277890461727),(942,3383655),(943,3449191),(944,3481959),(949,14508844018487257410486289),(950,702641815480746012),(952,1843289),(953,1085473625417785504),(955,1116972981198831736),(956,1801504180029521972),(959,80273610948714),(961,2454456314850465775970684909076505),(962,864778000343506977),(963,14094147738),(964,918828892453724301),(966,1884387),(967,1859759),(968,299616552525263421529146122272),(970,2386394820621699909863410024581905319058464782),(972,136905507078321),(973,136355885244595),(974,68916704736828746720600217),(983,1121521666641985730),(984,477896845173195353846318374943),(992,68009198625298291727933560),(993,684627416971264024),(994,8965991420965225054342),(1001,61661710828967140980301960),(1003,16241590296),(1011,4316799350066922192914),(1012,47153494035810483368894497),(1018,1121520015226888349),(1025,9150404801458388541468),(1027,3579060201952221806617),(1028,1121528809910419486),(1044,1121521666641903776),(1045,1094493471136735379),(1047,819735405792378934),(1049,837749804301860922),(1051,864771402066083904),(1052,20106601897586841678289148997976522786),(1053,16241639454),(1054,102266997989527),(1056,477899263356943538126392066081),(1057,505132735110939353507041583249),(1058,310374242693371374894703473801866182246538),(1060,1008886590141939808),(1061,16926990841650492131713038),(1062,1089992068653564058),(1063,1679514),(1065,55616823422433217888854151),(1067,68917073730254814762475673),(1069,11806208973589243494429),(1071,7896026202252887867535),(1072,133055269789853),(1073,16376529073),(1074,9187577555125043757250),(1077,111611974123661),(1078,34155069282443334821085215),(1079,1094493471136932041),(1080,133605092352135),(1081,16712098012),(1082,116009685147786),(1083,968361341394993287),(1084,1121529363625943154),(1085,133057081499762),(1092,73147945114484393938657359),(1103,6862904954082770862138),(1105,9150593984536695742522),(1108,837768498281513018),(1112,1982650),(1117,13825958035),(1132,102816284000428),(1133,126456320942227),(1144,74962330125727153280958638),(1147,1089973926376087722),(1151,15101173933),(1154,8929188015255176953883),(1155,13557522589),(1156,65289410679054060817121415),(1158,66495384582719346110054425),(1159,8965959893568608878726),(1160,1026926830463213725),(1169,8929215026409996927146),(1171,1080962878159519856),(1173,73148719819181000149966895),(1178,8486511167094544711713),(1186,133605160050886),(1187,16174817463),(1188,1080969473349263407),(1189,58034269170230913495998497),(1190,113810125013131),(1191,120959836577951),(1192,19647073926776208520060942),(1193,2398346975798534291481),(1194,132504104575136),(1195,9150621011627119288416),(1196,3088695),(1197,113262180835425),(1198,36572404367797585294180384),(1199,871582935823000277407930966048),(1200,12550815771),(1201,3449209),(1202,299615645461891771489036132384),(1203,16241844378),(1204,1292599621294161976),(1205,8412692696941886718105),(1206,3383599),(1207,3088671),(1208,1697978562063826976),(1209,13872496542763753201752),(1210,67705712670180088998838368),(1211,100617260548153),(1212,842269348324434065),(1213,36573843430029008950460454),(1214,36574286196931022469922886),(1215,4564074531561704300151951996756001),(1216,1080950781651984414),(1219,1089988771125354635),(1220,11142297321521979711530),(1221,34156139369243293977493518),(1222,11806425149669892284448),(1223,14206428078128464511811598),(1224,101167352135703),(1225,8412683683694915035271),(1226,1008911880251637793),(1227,8965991420966902775942),(1228,1013406134097330321),(1229,7158174469095842463878),(1230,11437526296992653131814),(1231,14508844018487257410519054),(1232,10551974489564368805902),(1233,14161502355),(1234,16375980203),(1235,1026926829926441120),(1236,121508920557632),(1237,136905506832562),(1238,19647258394216945615552526),(1239,869297544836251801),(1240,968361891486441614),(1241,968361891486449817),(1242,1117015867454570701),(1243,2398324455051618361358),(1244,6752269527285920596103),(1245,4464548965583463874585),(1246,1026944423119028377),(1247,1026944424931295426),(1248,120959232483488),(1250,13893214362),(1251,1843360),(1252,19647110815764054913835025),(1253,16712081601),(1254,229),(1256,107214867251356),(1257,1802435),(1258,3383607),(1259,36574286156372784414244886),(1260,1445722008624758840),(1261,11843201539279130247199),(1262,4624936620792319960538468557439124),(1263,1544765462205054998),(1264,195611453197918226425913270294),(1265,1876188),(1266,2810143),(1267,26599578080260235488083990),(1268,3383639),(1269,3088727),(1270,2547999),(1271,1292563332980850710),(1272,463043376060961994285355622414),(1273,1040432131183337622),(1274,125359158264002),(1275,9150593984536427307062),(1276,120960373604491),(1277,932347937941610635),(1278,12550750347),(1279,74051171000361621958098976),(1280,14315123807345938333762),(1282,842261101920067731),(1283,136905506881720),(1284,869297544769192109),(1285,16309330098),(1287,102815008735374),(1289,14765433011),(1290,7932924192900087103622),(1291,842269348257251467),(1292,14430003350),(1293,132504104665263),(1294,136905506963634),(1295,279794095952431733781381242905),(1296,118208238706835),(1298,136905507012824),(1299,9150666047630171045977),(1301,2941271),(1302,123708011643033),(1303,123708011634841),(1304,26599578080260235488075790),(1305,120960373612683),(1306,7416487435122425118868),(1307,13208413754460270542886),(1308,19647110820264355939139598),(1310,121508115734677),(1311,116560246309013),(1313,14508844000472858901004302),(1314,1008923974476578905),(1315,1117010367815549017),(1317,14497276099),(1318,3481969),(1319,1697973063901700118),(1320,1116994424628682904),(1321,11806208971939372072977),(1323,716158662750707862),(1324,968376734893449369),(1325,972895731307823254),(1326,1116998273120780461),(1327,1035929631336022183),(1328,118761685803158),(1329,564565645425489045818807885974),(1330,8412683687543608770754),(1331,12549775403),(1332,282280555201983913344918634514),(1333,102816753819802),(1334,7121280982050149761170),(1335,2028404384168011861222355525255174),(1336,13872496542762679066649),(1337,131957301805227),(1338,1116998267818156087),(1339,19647258394225192691040270),(1340,1008893738108371040),(1341,4464580488031405129753),(1342,1116976274834137143),(1343,1990869),(1344,120960373448863),(1345,13872496542762075086873),(1346,13208332681418425950255),(1347,932333094467453063),(1348,11843354666614263267366),(1349,11437274089914821189654),(1350,11806461178466844147744),(1353,8486466157489234174016),(1354,1080987066475610142),(1355,7084261359569871495198),(1356,1116999922856960055),(1357,7121235930108675588232),(1358,1026936177319018690),(1359,1117027414004408500),(1360,1445686270402904086),(1361,19647258430258388293386262),(1362,869291496448450713),(1363,958557),(1364,120960373448851),(1365,133605428011155),(1366,1103514963975757970),(1367,569517102945257196904988704902),(1368,1802349),(1369,136355684122804),(1370,1597594),(1371,115462278439051),(1372,1693488158186602552),(1373,8264825944947636494359),(1374,1013416029702013078),(1375,1843416),(1376,1080987068085485585),(1377,1080959577744744497),(1378,26297162157928485549760526),(1379,1040449725516931207),(1381,123152886480975),(1382,1090001416717254861),(1383,133605092835482),(1384,8412728729038313152706),(1386,118211594215559),(1387,255044967790932804961032200217),(1388,113813010833543),(1389,131948509667345),(1390,1103501219409182857),(1391,8412728726839155589314),(1392,968389382498336903),(1393,123709823377565),(1394,16624574910307145563291670),(1396,1116998273120706712),(1397,8412728728488423030978),(1398,13872496542762007986201),(1400,9187577558973267247304),(1401,1693488158186733624),(1405,614090802155988457352766619792),(1406,1950094376806252576),(1407,9150454355355659141272),(1408,720663361889640587),(1409,1042418959786412277015595376678),(1410,1094477526070509718),(1411,9150598488137598763160),(1412,136905573081145),(1413,1094477526070542490),(1415,136902151110825),(1416,1013397337668722827),(1417,133605160050838),(1418,100949106358957323512569887),(1419,133605831123098),(1420,9039881982802352586920),(1421,12986944727638752886809),(1422,1999073),(1423,136905573990569),(1424,118211594494102),(1425,19647110851799450076315670),(1426,6715263390866586460175),(1427,6715398548333900587023),(1428,11806208971389213605905),(1429,26599578134303431016529942),(1430,614076899472173896322188918918),(1431,7084387477404552478753),(1432,8486470661088258187398),(1433,14094540954),(1434,10551929440923711389721),(1435,1094498968359362743),(1436,123709823656081),(1437,120960373604556),(1438,16926990841650492131688462),(1439,14765629643),(1440,36574286084320138514333728),(1441,12550815903),(1442,106115221397657),(1443,10551803340134145040406),(1444,14765670605),(1445,6752224489640446550161),(1446,1040449725517127830),(1447,968361341327909006),(1448,87971601817742),(1449,932332544577454225),(1451,1396214294534086678),(1453,16926990841650492131721238),(1454,36573216146123571549315086),(1456,26599578080272879938953242),(1458,12987052816778924392473),(1459,8929215041255417274525),(1460,5903665248452677296264),(1462,133605830910133),(1464,15101214925),(1465,55616491349509745386070151),(1467,118761685926023),(1468,1094500067199631499),(1470,8486322008206566809616),(1471,927839939864977546),(1472,15101296729),(1473,16376553667),(1474,1950088878576943126),(1475,120960037904523),(1476,1982693),(1477,1585386372356341792),(1478,136904298954967),(1480,10551929453568162258970),(1481,614089896642359503180113969304),(1482,289712427268365160154757873716),(1483,13208413754460270772294),(1484,824256049930616982),(1485,66800936496604915538591766),(1486,34154552733070276633559054),(1487,1121530463808970968),(1488,497712046973484638866670493838),(1489,9187573055923261432008),(1490,819734304602726454),(1491,9187577558973266985127),(1492,120960708993171),(1493,102816082509963),(1494,716156463458951214),(1495,11437373169657520209951),(1496,16309387477),(1497,36573843362462369485094944),(1498,102816283877533),(1499,806232304901111955),(1500,9003074082841747325122),(1501,614086269569752754112901161119),(1502,36574286084320138514137113),(1504,1745050),(1506,133605831123122),(1507,23879015370781403396653070),(1508,1080977172481187894),(1509,123709823361169),(1510,123708816728209),(1512,1117025764602445996),(1513,8412728726839155613899),(1514,120960373383315),(1515,1288108110657085466),(1516,1089988771460898955),(1517,8597223194669492920498),(1518,16175038669),(1519,963870386419859479),(1520,14765211731),(1521,136351925592128),(1522,133603213631642),(1523,12618009843415447429145),(1524,26599578134303431016529945),(1525,1292654047455281208),(1526,1855604000876593208),(1527,1544855626588028984),(1529,968361891486376071),(1531,6715331001493094449206),(1532,972895730502393991),(1533,1013428124329910414),(1534,87971601694743),(1535,9187505490382368080066),(1536,86446313615642172389064735),(1537,14765604891),(1538,14764564507),(1539,7933050325029493072014),(1541,118211594018951),(1542,133605831123154),(1543,8302012232500166361208),(1544,64987511270063823201181838),(1545,11806353092076122865689),(1546,132504104468625),(1547,8892357570357997478059),(1548,1080977172481572918),(1549,74054676273597726984421512),(1550,133605831139541),(1551,133605830860978),(1552,130305953980587),(1553,7564079388915934544008),(1554,14352192925980401221638),(1555,995411530018766990),(1556,1080963972637048849),(1557,120960373604546),(1558,61056435924611024069853206),(1560,1950141653927059482),(1561,106665178562719),(1562,569517707961641409315949715604),(1563,12618036865563303231567),(1564,289712427268365146958739079202),(1565,1540347076943732806),(1566,1089988771796639931),(1567,111612108570795),(1568,136902151168176),(1569,12550815901),(1570,927853687048986778),(1571,990905181410640010),(1572,8929215041255417430220),(1574,134156593627341),(1575,702645114417717281),(1576,932345738918355079),(1577,1040450275608289415),(1578,86446313061697219199238175),(1579,133053390503966),(1580,1080987068085690422),(1581,136904768413877),(1582,16711909557),(1583,505132735110880798464608911496),(1584,1089973926376145066),(1585,702640711069343769),(1588,65288746528717261354746001),(1589,1080963972637253686),(1590,133605830877331),(1591,10551785325185745502233),(1592,15906521293),(1593,9187573048775697686722),(1594,12550750367),(1595,16376537261),(1596,6715326495144419672203),(1597,9187573055373639614641),(1598,6493974572909001244807),(1599,1116998272919207993),(1600,1089992070465708237),(1601,64684246680382504472526987),(1602,123616834470152191827386402),(1603,8296297843674519892463142905856032),(1604,10551929453568162258958),(1605,8855504605810728960144),(1606,106115221397649),(1607,136902151168160),(1608,134156727894231),(1609,869297543158374545),(1610,1080963975791517750),(1611,1026942225639629000),(1612,16376291531),(1613,136905506840779),(1615,123615100291544634567647238),(1616,11806208973589042167833),(1617,122105197422654854925770786),(1618,115462278439071),(1619,869287647553724561),(1620,12550750365),(1621,37887561959358563428460754992710779024),(1622,133605831155925),(1623,19647110820264355939172366),(1624,1585388571379564576),(1625,133603213615274),(1626,106115020095641),(1627,106114483224721),(1628,133603213394067),(1630,36574175471422335722389542),(1631,15532703509397612847192),(1632,7637771781922016583734),(1633,73450582312183234219262006),(1634,1121529913046163637),(1635,869295894964723857),(1636,12550750355),(1637,869296444452053046),(1638,87421443252359),(1639,1008893188419747873),(1640,968387732895309959),(1641,1026936177184751770),(1642,1103514961828012178),(1644,932333094467477639),(1645,67707778714526292569571424),(1646,873796744135131270),(1647,8966135548799832473746),(1648,8486470663288824971407),(1649,8486470663288824971398),(1650,44131105699797613446176793),(1651,131956429406352),(1652,133605831139506),(1653,133605831139509),(1655,8966135551548611543186),(1656,968391031765778567),(1657,968376734960574611),(1658,1697887849535651862),(1659,968361341193633816),(1660,87971601719435),(1661,87971601817740),(1662,73450766964290252902662348),(1663,102816619602094),(1665,15369437304),(1666,12550856851),(1667,132504104665261),(1668,128107534688406),(1669,1445686270402904102),(1672,599232802892890485976024080519),(1673,8855279415932480438384),(1674,13557293213),(1675,133603750527158),(1678,963870386017198219),(1679,13873054991866326212696),(1680,534854175943384603354314457224),(1681,74961665925842512922214550),(1682,1067478468093370536),(1683,8486511180284925698087),(1684,8966144552701491953818),(1685,14765629613),(1686,1049465171377447046),(1687,1035947225669755014),(1688,720663362090942603),(1689,927843787484307514),(1690,8929237559253554282700),(1691,1080987069697228864),(1692,927828394320977935),(1693,1008919575893254240),(1694,255042247670909137507758366745),(1695,12617969311018801094687),(1696,106115020071065),(1697,1008893185533534238),(1698,1080987069696950302),(1700,1080985420965789775),(1702,1080987069697146934),(1703,7600896314770914394139),(1704,136355684163757),(1706,26296202859679909463449614),(1707,38219483530618670629929661365341126678),(1708,1080977170870575134),(1709,127004197003294),(1710,7600923336362504347663),(1711,1089970077414260850),(1712,8412584591307564245127),(1713,564559297937638673671957897362),(1714,837756402579759239),(1715,102816283967647),(1716,87971601784979),(1717,990907380434223279),(1718,711654512695713825),(1720,1008893188151312417),(1721,1080977170870026257),(1722,810742502202261534),(1723,711647913545687070),(1724,16242229350),(1725,842260551761551502),(1726,36574286124867380446691360),(1727,69520872336584250657857686),(1728,927826195768303754),(1729,13557522579),(1730,1008911876761067551),(1731,968374537145409671),(1732,65289410570967669760229511),(1733,16375963786),(1735,1008885488482263073),(1736,1089973926577488042),(1737,8264857502583775559738),(1738,1013397337601654926),(1739,837748703112208442),(1740,1008911880251326497),(1741,1099011912761753775),(1742,864778000343957537),(1743,968361891486474387),(1744,8412728725738905682080),(1745,788217355763310608),(1746,1080977173152276544),(1747,1080977169931051024),(1748,115462546604170),(1749,788217356300238983),(1750,968370137823658119),(1753,8855148809893817745441),(1754,1008905284121591904),(1756,123709487841433),(1757,13825949774),(1758,1089950282312196193),(1759,69521167673662056447795350),(1762,1974499),(1763,16712098028),(1764,7600878270131204579382),(1765,684626315781611544),(1766,16376529068),(1767,927825092631789585),(1768,55617118610871343442477204),(1769,6899798441129537486876),(1770,1080966725309087856),(1771,113256811995153),(1772,1121502421430042769),(1773,9150454355355390812312),(1774,131953811955884),(1775,65289927304997658451706002),(1776,6494042137350181625991),(1777,788223404620783751),(1778,15101263905),(1779,1013431425616298014),(1780,927844337710162058),(1781,111225640025577860217970735),(1782,810742502202245148),(1783,123709555220625),(1785,16712040629),(1786,842274847291981996),(1787,12483543070),(1788,2398324453952576544793),(1789,55616380669045303061651592),(1790,702645114417979425),(1791,120960373448861),(1792,1121502422369714342),(1794,9150422813659485626426),(1795,9150404799260976144438),(1796,74959009283906837427200087),(1798,1008923974476701785),(1799,1117015863091470423),(1800,716156463526002742),(1801,5829855740962542395422),(1803,1008911879848673313),(1804,188030850195478),(1805,963853891262038105),(1806,873790147602374790),(1807,1117015867252736089),(1808,7896134288640320413774),(1810,70428415467721786926940354),(1811,1121502422235340957),(1814,58639802162356030840946826),(1815,106115221545133),(1816,8929061902373466046630),(1817,8412728719690920362137),(1818,9187347845151808798750),(1819,131951059877985),(1820,102816485163155),(1821,7158178969947227742342),(1822,10335526995),(1824,7121262966551994310710),(1825,15100805277),(1828,7600878300365559554063),(1829,7932973748439779303562),(1830,108202698242195238399959087),(1831,123709823377553),(1832,106114214731921),(1833,599232499111769452597506064552),(1835,824246703410618515),(1836,878307482668359705),(1837,12483559520),(1838,68009161628214154310049856),(1839,7084252339176946802713),(1841,106115221414045),(1842,1099011915244781735),(1843,1121528811319795872),(1844,9150675058121249792105),(1845,1117019159009247337),(1846,12483493912),(1847,8486466127797655748697),(1848,990910678162997312),(1849,9150688575523980214422),(1850,130302598029450),(1853,1933537),(1854,9187505493130476003485),(1855,1080963428250927248),(1856,16175038637),(1857,1859791),(1858,132506990280809),(1859,68917073748281861346967709),(1860,1117015860944183375),(1862,124806650757288),(1864,1026919682631073959),(1866,116011027349651),(1867,136902151102633),(1868,9150548930945954291766),(1869,13872496542763753201720),(1870,133605160050823),(1871,123615100178952994481725446),(1874,133603213631658),(1875,1094477526137757831),(1876,68915671629080378624622727),(1878,136353603281051),(1879,8412710711340798935190),(1880,131957301854380),(1883,8412683683695116361863),(1885,1008911880251736097),(1886,95669055742099),(1887,16926990787607296603275286),(1888,130307631440010),(1889,133605092581515),(1890,810742502202212376),(1891,98967590600810),(1892,8265069192108703334433),(1893,1026919682631098536),(1895,8486430115490425069607),(1896,136905507012792),(1897,96723215973969593341706272),(1898,102266662387880),(1899,106394401359084189374939168),(1901,123708011552928),(1902,963870386016215063),(1904,8966144543353965183130),(1905,824246703410520199),(1907,9150620988537844391975),(1908,1094500068206264470),(1909,133606300901577),(1910,11437373169657520111647),(1911,106114684543121),(1912,10588822941716789379103),(1913,65289927305004256930644102),(1915,720663361889624199),(1916,11806425149670160719904),(1917,65289927304997659861041304),(1918,7932973744041330139274),(1921,16711983320),(1922,783720353943920781),(1923,106114617442449),(1924,61056435924610470622994454),(1925,279794095952431733781381193750),(1926,48060594291948071934803992),(1927,124806113878154),(1930,1013416029702013070),(1933,86441110935733452277014553),(1934,112736502093620529255030818),(1935,828762947891437703),(1936,123617129618052973334986786),(1937,932347937874485393),(1939,7160284856319851290378725927280672),(1941,133605428256915),(1942,788217906391629969),(1944,87421711687819),(1945,873804443132616861),(1954,7158178969948368552070),(1959,14362820694),(1960,58337496888945382551404692),(1961,15100780697),(1962,616566985905067352933635997872),(1963,75264598415572713063514265),(1965,9187564043775734644912),(1967,14765465781),(1968,13872964974300141256760),(1969,136902151151776),(1970,8855473083357954695207),(1971,122406174417886809864421391),(1972,123709554942097),(1974,1121496924475957398),(1977,279798327561762279809043578897),(1978,75264487744095128357609640),(1979,133605830877365),(1980,7969822186296535220247),(1985,8264843959342521901081),(1987,255039526444008785631066185753),(1989,123709823328401),(1990,15100797073),(1991,8117346603139205333137),(1992,11142189240628413808657),(1993,11806461178467179749408),(1994,9150512902143969075257),(1995,96718529974000387191210001),(1997,995409330391179406),(1998,10588822942266880737311),(1999,51683312953622706023219214),(2002,14508844000472858901004305),(2003,8855473062466562695215),(2004,26296202859679909463449626),(2005,7416383835288028430476),(2006,131948509667407),(2007,131955220627553),(2008,108202661326189092844003375),(2009,8264961087019841667105),(2010,15237406969485557424159),(2011,12987052816778924843040),(2012,9150233632238566301712),(2014,871584749912597875665628561425),(2015,75264635291046463315312792),(2017,8412710711340395880598),(2018,3691789782859409328379071029248014),(2019,133057081778349),(2020,10551893420373096783894),(2021,86441406191734919298015257),(2022,79172421369935),(2023,113652014096591921078534176),(2024,67132504457827065467285634022837059613),(2025,8892357563211104788625),(2026,289712426013869455805281026054),(2027,1094492917622554763),(2028,133605428486346),(2029,26599578134316075467399182),(2030,16242032718),(2031,4665345443835390588589431562035232),(2034,16241918016),(2036,23878683284360327426474001),(2037,9150404794861318774800),(2038,9150670528133745467431),(2039,9150684070823364837528),(2044,9187573048773214306472),(2045,12550594707),(2046,134702188167317),(2047,842268799373885578),(2048,123314123386407213708361757),(2049,11806208971939774726173),(2051,16242098262),(2052,100616052662419),(2053,12483739702),(2054,12886425664),(2055,15033172027),(2056,15033909344),(2057,9664159760),(2058,10469466140),(2059,16644522104),(2060,206716307021912),(2061,240186664156269352916145717279),(2062,86445095986418119482802207),(2063,6383294111765278867592),(2064,133603213631627),(2066,8117346603139205382289),(2069,1085462078800461854),(2071,1932092624492609558),(2072,13087752374),(2073,55617266144289887205113992),(2074,8117382631936224346265),(2076,102264380407942),(2077,1597626),(2078,1932165742687092768),(2079,2914887322415409610766),(2080,8264983604474263158880),(2081,282270278483854357868694290438),(2082,8154384206473894936712),(2084,1090003065044353121),(2085,1080966171660509242),(2086,69822624243699284918288522),(2087,12618036865013211848726),(2088,1022417731935420554),(2089,93698650647388621143105574),(2090,8154420235271450837128),(2091,1080949678986092572),(2092,54408192786748712834834463),(2093,1080977172749623354),(2094,113257281831009),(2095,4340945741489597362302450498011150),(2097,113813011087375),(2098,1396214294466838550),(2099,11437823592292419944470),(2100,9150593986187239162008),(2101,4665484102188652763256395961466894),(2102,10551893412126692392977),(2103,1026919682966642856),(2104,6862891410292029530143),(2106,1089994262777307215),(2107,708166386717913395039578611738),(2109,16376529077),(2111,106114684493969),(2112,136905372803299),(2113,123157785436256),(2116,10551974491763392094230),(2117,8855446074959766888621),(2118,4624934146725851007201300017569806),(2119,7084369463005371957271),(2120,133606770385068),(2121,106113543676046),(2122,9187577550176100221080),(2124,711652310518341665),(2125,8929188015255713890442),(2126,711654513232846881),(2127,15436562534),(2129,8855473044873370263623),(2130,16107651184),(2131,131956161003692),(2132,9150512885652569923662),(2133,586850077104910489725822033942),(2134,106114483200145),(2135,106114483216529),(2136,1026923531458674856),(2137,1892398),(2139,810742502202146832),(2140,54408008319310178454085665),(2141,10551749296938616537105),(2142,1522279351851835399),(2144,14497112150),(2145,616567892931419408538531381442),(2146,75264672148494817525440648),(2147,102815747006621),(2148,54407565547911714012545164),(2149,6789212565475876470904),(2150,1085497817089851598),(2152,16174653557),(2153,1103502869280702668),(2154,792349332072929274772731658272),(2155,1099010814995218638),(2156,1121523315305463886),(2157,1859751),(2158,1022435325195247754),(2159,9150512907648506642489),(2160,8117436673482283974801),(2161,132506721984685),(2163,133606837772466),(2165,9003038046896896180374),(2169,505132735110898818910633672840),(2172,97318457401482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c003890503c9 0x257c32d8757016e 0x34d4624891d0b0e 0x18b449d844b089a) (w 0x28c45888bb00ce 0x18bc7ee887b1076 0xdfc4a186310b5e 0x143435143e7a00e)) (q (w 0x23ac5c483e713ea 0x299459d43e78c5e 0x38232dc9f517ba 0x23c02180c504aa) (w 0xb7c1d38ca9058e 0x1c13b85c10536 0x189c16f85fa818b 0x1c31780c50c8a))) (q (q (w 0x161c29c8ed6818b 0x190415786a50eae 0x2b7c24980c50626 0x22c40ab846917f2) (w 0x24ec49488e910b2 0x21ec41d80a300ce 0x112c31885af1fba 0x23ac31783e70cb6)) (q (w 0xdfc0418fe51712 0x17ee2c98aea818b 0x250c31680c5016d 0x196c22585fb123a) (w 0x23ac1f3862f06fe 0x18c447840c59712 0x1b9e062837f1162 0x4ac3a986b90a89)))) (q (q (q (w 0xc0c4c786f30262 0x16c0df8407059e 0x28c49488e910b2 0x48c2314545912e) (w 0x1d2c23489930fae 0xa3437385870a8a 0x17ec48e80c5112e 0xf9c32d844b08fa)) (q (w 0x20ec051837f1286 0x35e47ee88bb10f6 0x16bc316862f00ce 0x23ac4588b890c62) (w 0x1ee40148426818b 0xc7418f87e11192 0xdfe52184630626 0x1f841f3ceb70045))) (q (q (w 0xe3c2258123026a 0x1a94539892288c7 0x112c1f345458896 0x134c31990d887cf) (w 0x3b5c48e89430a72 0x24ec2c3859312be 0x22c42a280c5127e 0x151617c8067018a)) (q (w 0x19ac1de8af31fdd 0x1f5c2fa86031286 0x2e242e283e70be6 0xe3c03380c5127e) (w 0x35e42a28d7908d6 0xa344b1870d0e9a 0xdfc36a86d3050a 0xe3c033893f03ce))))) (q (q (q (q (w 0x2e2445880c508c6 0xf9e29e897286ff 0x176c7f2861f0d8d 0x1a4c0c885f50492) (w 0x1bc41f389430ace 0x1a8c36b865f0716 0x101407785791722 0xe5c1d5835106de)) (q (w 0xfc435e875f072a 0x24fc49d88e91162 0xa34026801b018a 0xda46f9894288d7) (w 0x101c202895f14e6 0x31449d88b10b02 0x11aa2a2c00900ce 0x64c2a2446b92c6))) (q (q (w 0x11ac36a874f1722 0x30f4430805f123a 0x112c033851b0d0e 0xbe4231838f03ba) (w 0x35e4264809b1162 0x2e2404a87b90c66 0x3f74232844d11d6 0x118e1bf80910146)) (q (w 0x364412182ed011d 0x1344213842b01b6 0x3adc3eb82ab1192 0x35e414684630046) (w 0x3f743dc804d0c66 0xdfc04880a3012a 0x24fc4588b8905f2 0xe3c2258007018a)))) (q (q (q (w 0xb5c1838c5e85db 0x357c31580b086ff 0x109a231cde311ee 0xdfa186c30d016a) (w 0x118c483837f8896 0x12a404b87b9009a 0x1c06286371fba 0xbb42d7838f0896)) (q (w 0xdfa231c0911162 0x100c056804d0362 0x3dcc1a887b9080a 0x24fc7f289b7076a) (w 0x48c4588007018a 0x222431b8fdd0fae 0x3adc23186371fba 0x19c062893f1712))) (q (q (w 0xdfe17685af0896 0x118e53988f70c55 0x2d45598c1b0d41 0xe3c1bf802288d7) (w 0x3f7469a907486ff 0x112c062893f0c6e 0xdfc28d82ed0b5e 0x31482442ed889a)) (q (w 0xe6a1bfc593123a 0x3f441578f67032a 0xdfc31b85af063a 0x20043ab87150db6) (w 0x23a442c859d12be 0x31449f893b1252 0x3f944a1900700ce 0x23ac22580010106)))))) (q (q (q (q (q (w 0xdfe1768897089a 0x1b1c6bc86191bd5 0x24fc49d8285054a 0xe6e3788a4d018a) (w 0xeac1e38f1f0fc1 0x14402145459286 0x7943f0811d0122 0x1c343698b3503c6)) (q (w 0x31449f8545131a 0x7940968f668a8b 0x1c4436b8fd103c6 0x23a442c85450736) (w 0x250c062893f1252 0x151631b85ae8737 0x119440081930736 0xdfc6248b670b02))) (q (q (w 0x13e400080831fca 0x2403388eb200e 0xbb444b844d0896 0x2b46de40019162) (w 0x31449f829f0086 0xa942f9437f82ae 0xdfc2d784231af2 0x250c041891d1fca)) (q (w 0x14e42a58adf092a 0x3adc5fc8d090fae 0x225c000846902ae 0x23ac5c485c505da) (w 0x112c03380c5127e 0x426c68886388003 0x5440fe80bf017a 0xbb60dd8009000e)))) (q (q (q (w 0x101416f827d06d1 0x426a1bfc009000e 0x101c1bf80c10c6e 0x441281bb05da) (w 0x3144588b89089a 0x1a92000c009000e 0x44fa80c508c6 0xbb645888eb1712)) (q (w 0x2e2400089f50d49 0x27d41768acd11d6 0xe6e4758b890002 0xdfe0dd837f080d) (w 0x11bc2bcc4a10991 0x176e04880a31fba 0x1a9431482df1245 0x44fa800705da))) (q (q (w 0xbb645888eb1712 0x1a7c0048cd50809 0x44fa85830962 0x12c645888eb1712) (w 0xc94190812b0139 0x1b6c21081e303ca 0x197c33f878b0e2a 0xedc31a86a31cd2)) (q (w 0x21641b68c5d1286 0x31449f892911d2 0x44fa801b00ce 0xbb444b88eb1712) (w 0x22c40dd883b0326 0x1a8a04ecfdd1fca 0x4192c9f50cee 0x27422888eb1712))))) (q (q (q (q (w 0x2e3483a409d8962 0x31449f8fdd013a 0x23ac5c4800113ea 0x18dc7ee88890736) (w 0xbb41cd80c5127e 0x11542758d6a813b 0x27d41cd82ed013a 0x2764758b890002)) (q (w 0x401a176c15719e1 0xc92176c2ed0a22 0x361c1ab88eb08a2 0xf5c6958d5e864b) (w 0x361c7168357064a 0x44fa800702ae 0x22c404e88eb1712 0x2e2400089f506ee))) (q (q (w 0x5ec59d432591d6 0x31449f845502f7 0x23ac5c4800113ea 0xc9619286371fba) (w 0x12f448e845d1599 0x31406b80450d4a 0x23ac5c4800113ea 0x35e19285af013a)) (q (w 0xa942388615074d 0xe6e0ab863918a6 0xdda22ec0a313e1 0x27d406285c50736) (w 0x2744758b890002 0x18a47544377864a 0x1a8c3528ead0d12 0x17fc41d85db13e2)))) (q (q (q (w 0x12840ab81bb153a 0x24fc1bb8c81138a 0x44fa8067018a 0x22c404e88eb1712) (w 0x35c7f283250b5e 0x24fc0bd8fdc81af 0x44fa80d708aa 0xbb40628b8911d6)) (q (w 0x27d406b809d08aa 0x3145c488eb0002 0x276682874a8003 0x27406bc1bf0065) (w 0x23620bdc0011162 0x16642318df306d2 0x3c20382d9109a 0x159c266818c85db))) (q (q (w 0x287c80d87e10756 0x247480381fd1076 0x164c75784c5051a 0x2aa466985851af2) (w 0x268c1a889c50c66 0x101445d80f901fe 0x22c45c482ed0e96 0xbe4000806711d6)) (q (w 0x225c062893f063a 0x6f42ac40f982f6 0xc96685898c85db 0x445882ed01f1) (w 0x335483d836881f3 0x37ac30c898886ef 0xbb4202439b863a 0x5ec00783770002))))))) (q (q (q (q (q (q (w 0x22ea1bbc8b1018a 0xddc3a584b18c66 0x25b4526839b1af2 0x250c335870d0e22) (w 0x10640bd889701f2 0x19c062893f1276 0x94a033c8b10002 0xa34094860d03fa)) (q (w 0x35e43eb9007098a 0x1a2443c83e50a62 0x10ac3c385930242 0x225c4268427134a) (w 0x360c45d89a306b6 0x27416f90f919ba 0x101c17c88eb0e96 0xbb403388c9080a))) (q (q (w 0x247204ec8b10002 0x37342c9869d1256 0x3c03b82d90b06 0x23242038405013a) (w 0x417680c500ce 0x1e6c35140679162 0x1d2c74a8580813b 0x22c400082ed06ee)) (q (w 0x3140e0893e8003 0x164c48e80670b5e 0x18dc6d440018002 0x101c06a840480cf) (w 0x1a9456687ae818b 0x24e456580d58b26 0x434b88e31712 0x19c462440f98a36)))) (q (q (q (w 0x146c35286a30c4a 0xd147ad4121897a 0x16c426a85390f6a 0x1a5c09086090b0e) (w 0x3d52090c7570002 0x20a42da856504a2 0x6c4427417b8c12 0x164c2da817b0ab6)) (q (w 0x3b1c07c81211232 0x1a5c47188b11712 0x3e60ee84190002 0x1ed2090cc771f59) (w 0x13543038645067e 0x27d434e84d31272 0x189c7d6417b91c6 0x2464090817b0d4a))) (q (q (w 0x1a5c4718b8901aa 0xf7a090c51b0002 0x2c6c2d887dd0a72 0x161c4fa86071232) (w 0x317433980e901aa 0x238c5c4812101f2 0x1d5c28d80010d2e 0x4862c38fb681f3)) (q (w 0x1a5c58e86a31232 0x143449c417b8002 0x14f42d884d30b0e 0x24f43ab84bd0a36) (w 0x18aa128c0010d2e 0x164c352850d159a 0x146c0bd82511232 0x1a5c49e8757097a))))) (q (q (q (q (w 0x23fc86942ed8002 0x9f448c86770b26 0x24f40bd82ed04a2 0x12f4000869701f2) (w 0x28c15740f98eae 0xbb618283a084a3 0x7f2182cd3d1af1 0x3f347ee4377817e)) (q (w 0xf7e2a985b48737 0x7da266c45b1875 0x14360dd81430462 0xf1c288c96315d9) (w 0x5140f187d70daa 0x197c1c4839f023a 0x64c0748dcd127a 0x401c14f81bb1076))) (q (q (w 0x1dfc13e88d91b0e 0x22c420281bf037a 0x1b522acc0010d2e 0xf1c3c145118a22) (w 0x434b87d71c36 0x22c40dd883b0326 0x18c42ac45c5a00e 0x1566458827d11b2)) (q (w 0x51414d83d5073d 0x166403089f4873f 0x26943528ab30716 0x5141cf8ec71a4a) (w 0x1dfc0d8840311c6 0x18620281bf037a 0x10452282a50609 0x15dc75783a9200e)))) (q (q (q (w 0x1a942d785990b26 0x100c7638d2505ae 0x20ec0df81bd0efe 0x1843eb84050376) (w 0x2e2445880010d2e 0x53c2e2893c8083 0x9dc14d8f6d11b2 0x1dfc20188e30082)) (q (w 0x18420281bf037a 0x22c400086970ab2 0x71c20e40419712 0xc1658d814f82ce) (w 0xbb448c8a450756 0x1b2c386874d01aa 0x171436a86d3127a 0x55c01e81e3200e))) (q (q (w 0x1843eb8041023a 0x1dfc41d87fd0ab2 0x6f40dd81b1037e 0x238c5c484050326) (w 0x10645880010d2e 0x1a449e85c50065 0x434b88b102ae 0x31c487540618082)) (q (w 0x259c2e28ead1ce6 0x1a5c5c4893d1566 0x22c402083570002 0x16647e1406980c2) (w 0x11542a58bf8873f 0xa6c1eb82ec8ab3 0xe7c695855887af 0xefc14a455988be)))))) (q (q (q (q (q (w 0x11fc58d814f2002 0x201c365870d0e9a 0x246452286d50da6 0x401c06a8125166a) (w 0xf5c76382e50ab2 0x6ec0d8883b0ffa 0x18403480330326 0x21444908b890fae)) (q (w 0x434b88e311c2 0x186458804106ae 0xa942e385991a55 0xf5c1768e2d1d8e) (w 0x1c1ab88e308be 0x17dc3244069828a 0x35446bc893912e6 0xe9c7638285054a))) (q (q (w 0x1a5c49e81450b82 0x1a43af89630002 0x434b80610756 0x22c402083571712) (w 0x62c0258256852b 0x5ec7fe8a9f031a 0x1a449e82950e9e 0x434b8b890756)) (q (w 0x51402083570832 0x22c4430900700c2 0x1ed402580da8317 0x79418980cf0122) (w 0x33e38786d50842 0x10c7b3829f0b5d 0xba415a809104de 0x1b6c210841d03ca)))) (q (q (q (w 0x115c09680510e2a 0x147c59589f50eae 0x192c33086a302f6 0x1d0434086830cbe) (w 0x2acc73a80cf12c6 0x21444908b89127a 0x434b88e311c2 0x1a2067c145000e)) (q (w 0x62c067806987b2 0xd5c00086971712 0x1044b3819300c2 0x7744588861200e) (w 0x35454f8abe819f 0x238c5c480cf163a 0x1041ab80010d2e 0x5ee3b880cf9162))) (q (q (w 0x246429e80691279 0x22c45c480cf02f6 0x18402080010d2e 0x15647394069a00e) (w 0xe7c2e086a31d8e 0x259c0dd883b00d2 0x238c5c48061028a 0x1041ab80010d2e)) (q (w 0x35c3bf40619162 0x22c4020835f00c2 0x4132020c0010d2e 0x341431c8ec7037e) (w 0x3a418482b90066 0x12e425e89cb1882 0x238c458816b0106 0x3612019c0010d2e))))) (q (q (q (q (w 0x7fc619883b138e 0x22c40198fe50082 0xce000869711c6 0x1f5c63f85191279) (w 0x14e42a985510083 0x64c20c80331126 0x434b81b10ffa 0x16d445881bb1076)) (q (w 0x17142ae8abe80c3 0x18406a8acd127a 0x1ff410288e31712 0x20ec00086970362) (w 0x18645886a50376 0xc12034c4631161 0x1c243eb8a45076a 0x1b2c386874d00d2))) (q (q (w 0x24f436a86d3097a 0x1cfc09a8b911676 0x238c8038aad159a 0x6f40c980331126) (w 0x20ec0d887fd040a 0x1a8c45886a50376 0x434b80611232 0x15544b5804080d3)) (q (w 0x224c4718b890a72 0x1ff40c984190066 0x20ec00086970362 0x10603488b10376) (w 0xe243ee81471211 0x197c49e867714e2 0x3567ef85ae819f 0x3adc30d86310756)))) (q (q (q (w 0x115431680331126 0x434b88e309d6 0x47448440d79712 0x1b6c63781e30fba) (w 0x19dc06783890f16 0x13ac22a804101ae 0x2e243178fdd219a 0x64c019889311c6)) (q (w 0x8140de81bf0efe 0x1a940dd883b0ffa 0x22c40d886a30716 0x434b80611232) (w 0x1a94019846300d2 0x12c12a40419162 0x2362034c0dd01b6 0x18a431289390382))) (q (q (w 0x335403089190082 0x6f401986a50d46 0x10645880010d2e 0x22c4019863b08c5) (w 0x1262030c0410b32 0x16c4011853908d2 0x16bc128875701f2 0x248418986430672)) (q (w 0x434b88e110a2 0x393480340cf809a 0x14e424c852f0bea 0x1b4c3af874d0b62) (w 0x35e40f285af0daa 0x244056803b006e 0x3f7406788450c5a 0x18449c8c770c5e)))))))) (q (q (q (q (q (q (q (w 0x10640198893009a 0x6f40df877f0326 0x20ec0d887fd040a 0x16642c388b10376) (w 0x15dc4718b8913ea 0x434b85931232 0x2b6a030c0410d3a 0x1ed426a88fb0c5e)) (q (w 0x1042c9891900c2 0x3e6a030c0010d2e 0x298a067c465015e 0x4d43ee802308d2) (w 0x224c471811d0246 0x11ac862818c81af 0x1a842978a4500a2 0xedc33f40dd8a72))) (q (q (w 0x134c49c8607127a 0x12647cd85f51fba 0x224c06e8031006e 0x184350838b0cbe) (w 0x16c429c86d512c6 0x35c0f186d30e9a 0x166447189f50aee 0xcc0de81bf0efe)) (q (w 0x1ff410281931712 0x22c40dd883b0362 0x1042c989190b0e 0x3f72030c0010d2e) (w 0x11a4232900701f2 0x35c0f186db00c2 0x1042cc89f50aee 0x20ec3fe877f040a)))) (q (q (q (w 0x6f40dd81b1037e 0x238c4588b890326 0x10601980010d2e 0x1c23484652135) (w 0x1864fa85350012 0x18c42d7837f1fbd 0x1842a5896b18fe 0x22c426989390c5a)) (q (w 0x166420c80331126 0x246410f88e31712 0x1a5c2ce87fd0b26 0x2484d8fdd0002) (w 0x31d2030c0070082 0x35e1bf80c18182 0x224c316863101a9 0x3eb400086970066))) (q (q (w 0x1840a387d7076a 0x22c47ee909b01ae 0x87c02080331126 0x16743fe85931232) (w 0x2400380010d2e 0x118c66a86a080c3 0x166431780d5880a 0x10401988b10012)) (q (w 0xb947ff406180c2 0xa345218f6704de 0x24e46bc8135063a 0x35ec31786331076) (w 0xed41d983ad0fba 0x224c47088511242 0x246410f80410066 0x401c2ce87fd0b26))))) (q (q (q (q (w 0x22c45ec877f01c6 0x16bc000869700c2 0xa342588d7881af 0xcc44988b12036) (w 0x434b85931232 0x18bc49c40dd8b5e 0x401c41d80dd063a 0x1844588bd90efe)) (q (w 0x35c2d780010d2e 0x3767fd81fc81af 0x1dfc06e863701ad 0x1a5c02088b117b2) (w 0x35206bc0610002 0x16643178eaf1346 0x18bc7fd80d481bb 0xcc45880d701ba))) (q (q (w 0x35e5c485990082 0x5342048f9f1075 0x37608e88b101fe 0x18bc5618a431075) (w 0x3743bf80a90172 0x16bc3198d79051a 0x224c458811d1c76 0x246410f80410066)) (q (w 0x1842ce87fd0b26 0x1a5c47180d70122 0x18bc71b40dd8002 0x35c2c989190152) (w 0x1dfa071c0010d2e 0x18402080e30986 0x374000869701ae 0x1dfc2628d8281bb)))) (q (q (q (w 0x35c06e88b117b2 0x35e000869700c2 0x2eac2028b7f0efd 0x22c406b88ba81bb) (w 0x22c4020840481c7 0x16c42a387d681f3 0x1ed441d87530a1a 0x267418d80a30e0a)) (q (w 0x87c2c3895d0e02 0x16743fe85931232 0x101c16783511fba 0x261c3168d79051a) (w 0x37343bf8599188a 0x3e41b4827d19aa 0x35c06e85af01c6 0x224c458804100c2))) (q (q (w 0x37600086970066 0x37449e854b0c35 0x37346228987156e 0xda466a827d0702) (w 0x35c071877f01f2 0x22c45c4859900c2 0xcc000869711c6 0x22c4020884d0082)) (q (w 0x1ab42c040418066 0x18c45e84061880a 0x1840df82df1d2e 0x1a9463082ef1a4a) (w 0xcd431b839a80c3 0x236450d84271272 0x18413e83850712 0x23140198b890d46)))))) (q (q (q (q (q (w 0x22c400086970082 0x35e34e8d8a80c3 0x37603088b1037e 0x236406e83070619) (w 0xcc02088c50806 0x37600086971162 0x1a8483d8641084d 0x6f406e8cd50702)) (q (w 0x10446280331162 0x38e13e80010d2e 0x109c06a86410d41 0x1014535835b070a) (w 0x104462803301c6 0x1a5c03085991162 0x1d4c58d40d58002 0x1f5c7578705200e))) (q (q (w 0x109c1d583e50722 0x35e42d790f9051a 0x2acc3178633018a 0x360c08384a901ae) (w 0xd441b480ff001e 0x16642c38893080a 0x7fc03085931232 0x2e240198c6103d6)) (q (w 0x1a5c02088c501aa 0x23ea062c8b10002 0xf942698253019e 0x28241778939016a) (w 0xffc3bf80dd1f8e 0x3140de81bb037e 0x246406a8c6103d6 0x1844fa85930b3a)))) (q (q (q (w 0x2e240198041118a 0x434b88e31162 0xce810890e8003 0x1060008ea70746) (w 0x20a030cea50001 0x3c3c60f40b587a6 0x316000800704fa 0x1e5c3d58be90f25)) (q (w 0x16d40348e1f09ae 0x39d4315844b0ade 0x6c426f86a51b3a 0xa5c04184e70aee) (w 0x1e3c59b8bc50c62 0xe400382df060e 0x64c0a881450002 0x2ba201cc06102ae))) (q (q (w 0x5140208039016a 0x33e2e88d248073 0x31401c83d71b8e 0x45f280610002) (w 0x27a42908d488073 0xe401940618e1a 0x349435240338002 0x2db42bb85d31d4a)) (q (w 0x6f48288b370cae 0x2c1415d8be5037e 0xce02080010066 0x272c15f85e90565) (w 0xf4c7008a071da2 0x436c50e40398106 0x293c57640418002 0x17b4062c65f0cba))))) (q (q (q (q (w 0x89408c40d59cca 0x227445388af114a 0x3d3c08e80d481af 0x40341e38155148e) (w 0xe8c0a08e6d0072 0x41d08041202e 0x31432b40d58066 0xf1c06a878d018b)) (q (w 0x39b40209017148e 0x4740aa81411e9e 0xe480683a10746 0x307a06ac0330002) (w 0xe415d83ef21b6 0x59433c80d50002 0x385c11787fc81bb 0x3c7406440e38d0a))) (q (q (w 0x103c07cc5070cca 0x107421081671942 0x191c456885101c6 0x11f40b2900d0002) (w 0xba41be80f881c7 0x3e620e842102ce 0x7fc1108b010f41 0x38c34d883101f2)) (q (w 0x1e0434090190d06 0x1d1c4f487150d9e 0x6e480680010c8e 0x35f480740e388fa) (w 0x7e42d781ff01ae 0x164c038862d0c6a 0x16042c2865f0b0e 0x38c29084e70cb2)))) (q (q (q (w 0x173413581b916f2 0x3541d5900d0c8e 0x5547a7814b02a2 0x401c80dd0752) (w 0x3143c685d50066 0x3741d481551e9e 0x3541d580010066 0x29c68a8258818b)) (q (w 0x38740fe81f700e2 0x2c7427b82a520a2 0x307c5c186590f1a 0xea415d83ef0cde) (w 0x35e06a80010072 0x4740aa8a470189 0x19e4019816501ae 0x35e80788a2818b))) (q (q (w 0x37611a85930b6d 0x19e47a7853d01ad 0x20ac5bb8a1481af 0x37406b8fd709e2) (w 0x38e0a080010a72 0x33a427885ef0f19 0x486d865c81f3 0x197c86d86568233)) (q (w 0xeac4f487810d02 0x5041d480e301aa 0x401980c51cda 0x5962f284988297) (w 0x197c6be862d1235 0x2e742c381650cae 0x8d40c181850b06 0x2de4048807103fe))))))) (q (q (q (q (q (q (w 0x387459681fd03ee 0xe415082a50b5e 0xea414286790756 0x18bc56141658282) (w 0x8c438a829f0842 0x35fc3c5826503fe 0x197c6dd8681129a 0x1e3484f865708b6)) (q (w 0x52c28f845702ca 0x46421e84e709ee 0x9fc07180f91e9e 0x5041e583a91daa) (w 0x40340628e6d07aa 0xeac01980010072 0x2c6c86a40c581aa 0x7fc5808c6281c7))) (q (q (w 0x14844f4874d01c6 0x9ac7a7853900c2 0x4740a88dbb144a 0x161c2bb85930b3a) (w 0x178427384f709e2 0x1a8c1d486330c5a 0x104736878d0cb2 0x405c1ec8a1d0cce)) (q (w 0x403406a83ab018a 0xe601980010072 0x714418889d033d 0xfdc02e8041803a) (w 0x79c072816902ce 0x1c5436d86cf083a 0x82c59585210e8e 0x20c40cf4061824a)))) (q (q (q (w 0xfdc02e801d038a 0x79c072816902ce 0x1e2c36d86cf03c6 0x199c80b86811682) (w 0x139c21a86590cbe 0x82c000812500c2 0x7601980391bee 0x59c02d83f70081)) (q (w 0x43740f181e702d2 0x1b3c07283a9023a 0x1a045a0878b0db6 0x199c1f790170576) (w 0x13c432c865f0712 0x82c00e8f4f19d2 0xe46fb8001201a 0x1061d580331cda))) (q (q (w 0x11b423389f513f1 0x292c2e6878d04d6 0x13c44158e9d128a 0x1e32030c00119d2) (w 0x2894781843f10ca 0x1845238a1d0cce 0x405a80410a72 0x2f6c3c640418066)) (q (w 0x405aced1143a 0xf1c00e40c58082 0x39b47a78a47003b 0x314041900d202e) (w 0x263485240d58066 0x1e2c38a86350b5e 0x196429c865f0d02 0x33a427880610f1a))))) (q (q (q (q (w 0x403410583c701aa 0x406290170106 0xcc73680391bee 0x748738f4e818b) (w 0xcc73680c50002 0x14e40308a46803b 0x745f140d58066 0x76019901701aa)) (q (w 0x7476890811439 0x760008041018a 0x7400083d90169 0x19b427786588083) (w 0x3162b185b4816b 0x3563c685ed0741 0x40346c282132105 0x3e680987a081c7))) (q (q (w 0x1152062c5930189 0x173421f81199a56 0x462062c0c50b26 0x4662e6843f13ea) (w 0x31429c806101ad 0x3541ea83cb1daa 0x10480b8001016a 0x322030c033003a)) (q (w 0x1a0c4c6837d10aa 0x258c2d78421083a 0x1d5c3a789f30e2a 0x3d3c61685b1023a) (w 0x13c42bb85750b0e 0x172c32f86590d46 0x18b403082e50baa 0x404408c847d0f1a)))) (q (q (q (w 0x3b546fb80c501c6 0xf4480683d50796 0x2d406a83ab003a 0xcc01c8041202e) (w 0x18cc59d414b8002 0x161c351864f02cb 0x464225814b1afa 0xf44062901101c6)) (q (w 0x37dc02090170756 0xf2c76a80610072 0x1e3406a801d07aa 0x1860008033016a) (w 0x36ec3ae845b146d 0x17dc33f86370f02 0x429484f83ab050a 0x18c44f983a30752))) (q (q (w 0x195c32f8041202e 0x40308ce91e9e 0x301425f40c58066 0x1d0c36d873103ca) (w 0x429206ac51f0e8e 0x1a0208cc4d30c5a 0x6141d1414b92ee 0x5ee2c989bd0b6a)) (q (w 0x26340c5c6272149 0x3b543c587150d4a 0x26441d583d50d02 0x16bc806865f1eee) (w 0x4740bd80d7018a 0x195c2e9865d087a 0x1846749017003a 0xcc02080830002)))))) (q (q (q (q (q (w 0x161c4bb8d7c818b 0x5ec80880d7018a 0x33a480b801d023a 0x195c2e9865f0066) (w 0x4030865d087a 0x1e040a540c58082 0x5ec06b852113d2 0x174c32f9017003a)) (q (w 0x1974273843d0cae 0x40308ce91e9e 0x31606280410066 0x405c8088633016d) (w 0x26f40ba85b48297 0x52e0a2814b0b26 0x164c2da8175138d 0x404408c80b682f7))) (q (q (w 0x405c0a58dbb02f6 0x10400e80c5028a 0x10f432b85d30066 0x7600080610cba) (w 0x7fc4e3808301c5 0xe46fb8041003a 0x2d4000401d8066 0xe62738fb48067)) (q (w 0x3334020ccf92071 0x2d680a87ec80c3 0x39b4030cd6900c1 0x37dc10e80f90432) (w 0x76a062c1ff040e 0xbd46468a9b02fa 0x19bc6538ed50676 0x167400086a50d46)))) (q (q (q (w 0x1ec5a984a88233 0x29c30b4087810e 0x36419883450156 0x3b54029808701c2) (w 0x69c68a9025206a 0x7fc08c80e31bee 0x274c0008aab0b5a 0x38606280b50b3a)) (q (w 0x69c046816d03ed 0x40346fb8e631382 0x38407c82270422 0x31405a859d03fe) (w 0x21cc1c48afe811b 0x40346fb8e630d46 0x2347368225041a 0x406280b50b3a))) (q (q (w 0x7fc00e8e5b03fe 0x3c1c65b88d8811b 0x310c6198ccf1d76 0x3860ff89c711ae) (w 0x3aec78384d10855 0x10140df81bb199e 0x16b462189cd03fe 0x1e8a046c08d01c2)) (q (w 0x35b43f7880f0406 0x38e67c877e81c3 0x303a08ccd69199a 0x6dc6e9414b8a92) (w 0x99633386548383 0x2d2a052c6310149 0x2459841a18342 0xace51989f8852b))))) (q (q (q (q (w 0x3ada15fc8411b39 0x3c6f442f58896 0xc1e1188978860b 0x2722186c20b12a1) (w 0x292c7124339841e 0xd5e0ff897e868b 0x37d2064c5c90191 0x85c0a7435f84fa)) (q (w 0xda6109873e829f 0x1e521bfc4b52155 0x19e405b438b8976 0xbd622782f4816f) (w 0x3dd21cdc20f1ee5 0x154c74e439f879a 0x14dc238878c8747 0x8c08e84f119d2))) (q (q (w 0x740008b9103c6 0x14e455c43bf811a 0xf362788e9d0cb2 0x175c2fe84d308c1) (w 0x1b8c27480f3072e 0x110c50087690e76 0x16c42c584fb0e3e 0xf6c00543d18902)) (q (w 0x947ea43d587c2 0x1747768baf0d02 0x103e232845487af 0x76222fc13f1b55) (w 0xe4c1ba850701ce 0x4a41de8a8302ce 0x1d1c38386cf0a86 0x30b20ecc9e90f02)))) (q (q (q (w 0x69c52b44638a7a 0x1a8c658901088d7 0x1a0432f846d963a 0x46c0c685390963) (w 0x21aa261c13f0012 0x8a468a81d7010e 0x130c043c1a70b3a 0x1c4c4b1875304ee)) (q (w 0xc4c16084210e1e 0x9dc04344c3a02e 0x2fc26a8dba810f 0x210c24680f90086) (w 0x271c80889b50ad2 0x214c15d8277027e 0x1236019813f0312 0x134605e82990621))) (q (q (w 0x1c4c4b187530961 0x13442d78f970e1e 0x8d411880d701f2 0x130c043811b091a) (w 0x1c046827705c2 0x405c1db80330012 0x62a043c01d2016 0x6344da82e309c6)) (q (w 0x8a480880f90236 0x2400382350462 0x33ea0c5c2f9027e 0x61c08d859d0c22) (w 0x62e09f80090316 0x18c422d8cbd2149 0xa141518dbb213e 0x15a451a80430c6e))))))))) (q (q (q (q (q (q (q (w 0x365408d80d7031a 0x2428d80bd08d6 0x1a02151d017027e 0x8c429c834d21a2) (w 0x33ea170c187031a 0x258c170811b0452 0xc4c17884210e1e 0x3b5415185af0316)) (q (w 0x146c046808707d6 0xcc09f80090832 0x2d0c8059017076e 0x138c8524087803a) (w 0x2ee462690110317 0x258c4fa86810cbe 0x37406b42a38e1e 0x18c485242e18a72))) (q (q (w 0x3e5c21085af064e 0x9fc22a86290546 0x12c02780f91daa 0xcc046808700a2) (w 0x7480583b7001a 0x146c5a1901705c2 0xa8e11a89c6810f 0x134c84f86331b75)) (q (w 0x366c2d742e392ca 0x4294151901105c6 0x2344fa8455189a 0x7480583b7001a) (w 0xa06000866f0502 0x1054418845b0191 0x108442d851f0d06 0x1c544f48963083a)))) (q (q (q (w 0x11b43ab874d0e9e 0x36ec2548d15016a 0x1c315863b0c5e 0xdb413e851b05c2) (w 0x11f422580010cde 0x433786a085c7 0xdb638f864c864f 0x139c14082e3064d)) (q (w 0xb84043866f0cb2 0x480b8033076e 0x74805851b011a 0x3a0c6dd40339686) (w 0x159c5cf408789a6 0x4292140c6671746 0x28743c68281010e 0x450586670cb2))) (q (q (w 0xb862b280dc8503 0xcc17082812021 0x1d3423640339686 0x14fc5f3828193d2) (w 0x139c333900b1cda 0x2c7480842e18002 0x4333865905c2 0x745a18033011a)) (q (w 0x1be459486de85c3 0x1e2c45383550e2a 0x2d0420984150822 0x69c32f80b515da) (w 0x160432c825d01e6 0x3e427383950726 0x2fb4727852113aa 0x4323859317de))))) (q (q (q (q (w 0x39b41da8129011a 0x291c80b801d2016 0x146c0198b4305c2 0x53c0d380b485c7) (w 0x161c38a86cf0b02 0x1a2c6be878b09ce 0x53e1da812915da 0x1c1c20e83f30725)) (q (w 0x14843a381d90e2a 0x53c32f865909ce 0x405c52382e32022 0x39b409483b505c2) (w 0x23400086470066 0x745a1900b0a36 0x9bc44e871e8067 0xdc42568503090a))) (q (q (w 0x1a0c12e82ad07e6 0xe4c2d890190d02 0x1c1c3a68781072a 0x14f4290874713d2) (w 0x3094359414f85d2 0xb8e418883305c3 0x1a6c42882e10efd 0x2eb407c42e185c6)) (q (w 0x7d2171c3230632 0x6bc1148d1500e2 0x10342098833016a 0x248434d88a68453) (w 0x10740a784208647 0xedc29087470e2a 0x1a6c44e414f8a7a 0x2e521f9c8e1064f)))) (q (q (q (w 0x16c423f84ad0a06 0x258c3a9851f0d02 0x1c34387871313d2 0xb8c170440d8a7a) (w 0x103420e842105d2 0xfcc19180010c8e 0x1ae402d826a85c3 0x12b484f87230be6)) (q (w 0x175c22b847f0bea 0x147c34185b1050a 0x27a44b187530722 0x1c4c331837513aa) (w 0x10745a0870d0e1e 0x39b4170826d0452 0x474094812f026e 0x427384f7029e))) (q (q (w 0x14f41db83f30646 0x2d4208883280b7 0xacc2c081a7036a 0x197c5a08d7d0b0e) (w 0x429e805b0cb2 0x405c1db8033011a 0x16e00e8b432016 0xacc33781b51335)) (q (w 0x274c00086590b02 0x2fbc29042298b26 0x39b4523812904db 0x164c11484e70546) (w 0x405c1db805b2022 0x2d0c00e900b0a36 0x326c616405b8066 0x157c8088e6d0252)))))) (q (q (q (q (q (w 0x180c51285390ac2 0x9ac0dc8b790896 0x282c32c878d09ee 0x16c50e86671a2e) (w 0x402c04680010066 0x2019cb43003a 0x12141b6405b90e6 0x1a2c34183930a06)) (q (w 0x12b402d9017077a 0x1d343c085b10b0e 0x2f9c3a389e90e0e 0x4a41f98323011a) (w 0x14fc00e8b432016 0x120c0738a688453 0x5a40b383930946 0x1e04367870713d2))) (q (q (w 0x1a0425684fb0f16 0x19641de865f1afa 0x2340008647202e 0x402c09483f30646) (w 0xa8e273853f003a 0x411484e71356 0x282c7ab42299686 0x41f2805b1a2e)) (q (w 0xf6c76a42e1803a 0x25540c542e387c2 0x18407c842905c6 0x40341148e6d0466) (w 0x271a030cb430066 0x403403090110476 0x29ea019cb430066 0x62e14680618bee)))) (q (q (q (w 0x7641fd8707175d 0xa8c69f8be90e8e 0x402c04680010c8e 0x19e40198df7003a) (w 0x161c4ff88628453 0xb8c4e089550856 0x404404682291cda 0x10aa171c3ab138e)) (q (w 0xdb600089cb0f32 0xdb480b853d05c5 0x1a8a171c9c72022 0x23400086591736) (w 0xb847df436d8a7a 0xb86000866700b6 0x8a2206c63312b5 0xb8c2144229877a))) (q (q (w 0x19bc19b907a85c7 0x10ac17581eb11b2 0x41718403139a 0x11b629e8d7c85c7) (w 0x6140c1849913e9 0x23642f085eb14a2 0xb8c00e84270c6a 0x6cc3c6843f0cce)) (q (w 0x3c3a0c1c9cd0002 0x3b04352447f85d6 0x1cc3c6847f0306 0x10a0c1c403080a) (w 0xf541638473018e 0xa6431584270896 0x18c431b8d61061e 0xbbc0678ec111b2))))) (q (q (q (q (w 0x41421e86a504ce 0x740c1865d024e 0x101403989cd0066 0x146c0d9866f0806) (w 0x197c1b640cf8002 0x4d4046901708da 0x7480580331bee 0x33c2c990110b0e)) (q (w 0x15d478441838756 0xf9432c8e6d0aee 0x23400081830cce 0x402c0198df7026a) (w 0x33c2c99011003a 0x175c04a82928307 0x1bac1cb867d01f2 0x1adc077865f0492))) (q (q (w 0xec41dd86591cda 0x20c427382a3004e 0x148c0cb819507ae 0x2e446448b471a7e) (w 0x1b6c38389e912c6 0x16c43ab874d0e9e 0x60c17090170a7a 0x164c2ce9011016a)) (q (w 0x23400086470b0e 0x4d41f982e30a36 0x33c80580331bee 0x42f41e84183803a) (w 0xee439c8681056e 0x34fc29185b10b12 0x1af43a0874d0cfa 0x300436a86d312c6)))) (q (q (q (w 0x92411f80f9016a 0xfcc19180010c8e 0x402a14cc53d026a 0x405c29e801d0452) (w 0x8a6067818300b6 0x24c2c486ab0771 0x1b6c3a68c890b62 0x6543a389e91062)) (q (w 0x2cac2908199032e 0x197c14c4093826a 0x2d404984e70cb2 0x39b4124823f01f2) (w 0x234000853d0452 0xc8c00e900b05c6 0x405c0198df707e6 0x24e067818300b6))) (q (q (w 0x1964600865f0a21 0xcc6fb808d0002 0x40441268e6d077a 0x16c80b82e30126) (w 0x74067900b0306 0x14840cc81d8832f 0x2d40cb84e71656 0x9341238e6d148e)) (q (w 0x16c80b80932022 0x402c6fb81350306 0x191c00e82e3019e 0xcc28d808d0002) (w 0x164c5c0826c8127 0x234273814f2022 0xedc0198df7026a 0x24c806801d2016))))))) (q (q (q (q (q (q (w 0x14e455f80d6819f 0xdc4537414f8a36 0x3c402e802704ba 0x34fc29182e9055a) (w 0x2e4464483950726 0x1b6c38389e90842 0x1a043c587810e2a 0x196432f814f1682)) (q (w 0x23400083b7019e 0x24c80683f30646 0x402c0198df7026a 0xa0429040cf803a) (w 0x53e0008667026a 0x53c29c88651449 0x282c32c878d09ce 0x405c50e86671a2e))) (q (q (w 0x48058df7019e 0x33e019808d003a 0x15dc25a8a730811 0x1e3430086a31b8e) (w 0x450e8667144a 0x15dc202414f819e 0x65e06781838d46 0x1d1c114c6db2039)) (q (w 0x24dc22d82478a4a 0xa0609a84e70c6a 0xa0614086371201 0x10140c6857b0551) (w 0x129c26442998096 0xa640b18777155e 0x17c48f901b0756 0x24404a87e30f76)))) (q (q (q (w 0x250418e89f10556 0x146c3198ee70c5e 0xa042d7892f087a 0x7444c80931196) (w 0x46c0468033104e 0x13bc27b80cf1886 0x65c3378539029e 0x27c44a041978002)) (q (w 0x2b1422d89370c5a 0x226446584e70146 0x65c48042998b5e 0x209c44c82810532) (w 0x23400e8539029e 0x53e06780930066 0x4d40cbc9611655 0x7441388990503))) (q (q (w 0x139c0678033011a 0x1174443414f829e 0x3f6a14cc281112a 0xa6614c88811aba) (w 0x115435184b51b8d 0x60a151c6670c06 0x53c00080cf0cce 0x60e0b2878c829f)) (q (w 0xaae22580010cba 0x250426986331201 0xaac2c9862d123e 0x432e878d1356) (w 0x19b45a48454856f 0x23bc4fa865905c3 0x40a789ab125e 0x2cec2c98e8885c7))))) (q (q (q (q (w 0x40a789ab1282 0x18b425e82e30896 0x40a7865d0f1a 0xdb6741865c85c7) (w 0x26ac17189010002 0x20620a7c001029e 0xb8e2c3859308da 0x10fc32c85d305c1)) (q (w 0x202a170c0010cba 0xdc406443b9952e 0x19fc340841d0912 0xc5418e89630e1a) (w 0x355436a86d304ba 0x28c7e489e11472 0x8a43c54409826a 0xb842258b3a8453))) (q (q (w 0xc5406442e1897a 0x220412884d30782 0x406433e8883105a 0x1d3c36d89631912) (w 0x14f47db80a30eae 0x32633c86d90772 0x11b444584091179 0x18d42d780c905c6)) (q (w 0x161c4fa859308fa 0x10fc3c685d505c2 0x196432f85d30cba 0xcc046801d0002) (w 0x413a064c14f0126 0x10140674251826a 0xb8e064857705c3 0xba42e5837d1071)))) (q (q (q (w 0x28c51c8409083a 0x1c344f0828704ba 0x117609a8fc90da6 0x11fe29c853d1ce1) (w 0x1e041ebc3d71911 0x1d1c4f486db0e0e 0x22d423f85211656 0x4d41f880010c8e)) (q (w 0x1b842e485008907 0x117414986e90e2e 0xdc44f184550956 0x1074016845b055a) (w 0x3bb45d785250842 0x258c35e87410e1a 0x4d480e86d50da6 0xb614085410a76))) (q (q (w 0x2b1404b8f8b0f49 0xb421887cd11aa 0x120c14085430a7a 0x33c049808d0c8e) (w 0x13bc273843d029e 0xb617180010192 0x117629c85b513ed 0x2fbc28f44838a36)) (q (w 0x2252241c6790906 0x123626984898c5a 0x18b431a82990b5d 0x2252255c4bd0533) (w 0x17c316879f0736 0x12ac4fb8e070a3a 0x220444786790a36 0xb4241845b1122)))))) (q (q (q (q (q (w 0x24c019808d003a 0x139c21e814f019e 0x2242016c2e30192 0x2fbc28f845b0532) (w 0x53c0678033011a 0xb8c06484e7097a 0x7422e8093003a 0xb8c0a786790a36)) (q (w 0x2e442548c028533 0x1d1c2d786db0da2 0x23456285250146 0x32427384bd019e) (w 0x4d4016844b05c6 0x1024859402d8532 0x146c45e8a2712ae 0x14e42da853d0cf2))) (q (q (w 0x8a433f439b88b6 0x1a8c32f802d0736 0x53c0678093011a 0x245a016c29905c6) (w 0x16d4123845b0c5a 0x139c067808d005a 0xa6409a82e30192 0xa040a7853d0a72)) (q (w 0x139c067808d0532 0x17c6bb402d8192 0x207441184d31032 0x16d45ee855c8453) (w 0x15ac3168228848f 0x173c5f689e90a3e 0x139c21e84bd04da 0x14f42da88188453)))) (q (q (q (w 0xb440582290a72 0x3240a78033003a 0x91c44a402d85c6 0x1354445888f09ae) (w 0xedc33c8c7f1fd6 0x91e31885ae8453 0x224422d80d50146 0x222c63584e70c5a)) (q (w 0xcc1dc822900be 0x31fc447808d05c6 0x32421e80930cf2 0x740a7802d076e) (w 0x223c114805f13ee 0x32421e851b076e 0xb433c8c7f05c6 0x35600e8093029e))) (q (q (w 0x17c45e853d032d 0x1b62114c1351182 0x34fc29c853d0b6a 0x1e8c83686d50e82) (w 0x35444081350452 0xb8c0168c7f0772 0x74064843d09ce 0x33c0498033011a)) (q (w 0x1572016c14f0cf2 0x7640c987cb138a 0x22dc4608d3f1656 0x271a064c539026a) (w 0x139c2be84a11956 0x164c62185b50192 0xcc04680010c8e 0x22040a780cf07e2))))) (q (q (q (q (w 0x22e445b88c1003a 0xf42064c093005a 0x1d34340867d0776 0x1b5436989630d7a) (w 0x20dc5c88b610036 0xacc32f87ef0326 0x139c32c8dff0b02 0x22fc45a808d0c8e)) (q (w 0x14f400e8881026a 0x24c0678f2b029e 0x18bc46340d58002 0x1e8c01688b909c6) (w 0x32604980c9117a 0x27a469f84e706d9 0x26a47db853d0e9a 0x53c04680010b0e))) (q (q (w 0xb445c801d1102 0x14e44b442298126 0x17c2da8b9118fe 0x160445e865f0326) (w 0x427380d50cb2 0x22040a78679011a 0x24c45b88c1003a 0x65a064c2290192)) (q (w 0x744408135011a 0x11fc0648093019e 0x3260a780930452 0x149206ac5d708c1) (w 0xd5406ac0d501e6 0x1c743be86f70a02 0xab413786bb0d66 0x10742108371082a)))) (q (q (w 0x6c4b187410e1a 0x21243fb86d50da6 0x6c45c88fa91d7e 0x4d41708193037e) (w 0x244c42389f70db2 0x234323801d0b6a 0x19e41f880930a36 0x14f429c80c9005a)) (w 0x33c795814f0a82 0x2fac62a41978002 0x114c13504da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,242),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1499314),(17,14362787926),(20,869297544836096145),(21,846849518089030855946956030024),(22,11946090575),(25,11946680407),(28,15237960912789815353375),(32,6862909458781305970822),(34,106115153797167),(36,9740205157030922625030),(43,7822338328240803946633),(45,2040028),(47,1026944423118971025),(48,36574175471421784959795225),(51,115460466229386),(52,4543735173391625697801987450568839),(60,123158389465167),(62,67706967165886084789911686),(63,6383294111765882896523),(65,16644579511),(67,124807052927073),(69,584369360253532965990552436874),(70,1458209),(73,12953469015),(78,136354207522995),(82,133606837543093),(88,129754922918058),(90,12483526684),(91,1035928528602734689),(93,16107610291),(96,118210050777247),(98,102261091213341),(99,963870386419859607),(100,97862373867551),(103,12483706967),(105,931005871429744064899861381174),(106,465560446118540486866688387123565201350662),(107,1008923976758403161),(110,123709554942105),(112,864778000343892001),(113,5903674256201889136746),(114,708186330525489717430808944659),(116,16712073397),(117,1026944423119003801),(118,103375628089503363965288518),(119,282270278373146871828672757766),(122,130869466852459754039705608),(124,12483428368),(125,954879131560116373),(130,133605830647955),(136,14362001441),(140,720663361822531690),(143,557138306314228841378277933192),(144,12987503189936136970272),(147,1094498969097560242),(156,15054083459546891345990),(157,824246153520562329),(164,23879015370789649801011222),(165,1013429227600052344),(167,11946360919),(173,5050914272048220563494363479810217),(174,1026919683100868776),(176,134156727574675),(178,127008358678732),(181,12953509966),(189,15100747927),(191,968389930576674995),(193,124809335423180),(197,36574175471421784959868953),(203,990889780529782815),(207,163425615864559321056148537350),(208,824246153520504977),(217,134156727574706),(224,842260551895662620),(231,8154168030943002083464),(233,16308986037),(236,849263441162063704976221536281),(240,2089306092920087586909012038434833),(245,1026926829993549984),(249,136905507078316),(276,544730190538629464418628665375),(279,15100797085),(291,1974318),(296,103366957998188231465033759),(301,133605092925618),(305,194621209395299),(306,136905506963666),(307,873792345753075846),(308,873796743799586950),(309,124804368777350),(310,66495384587235043788128278),(311,14905419600110310195234),(312,873791246241448070),(313,873793445264703622),(314,873797843311214726),(320,463043375138723889034677190687),(321,107214464712872),(327,2089335797133173826439968242941962),(328,10846928735012546469894),(329,10847144907794660253702),(330,1035946125621125267),(331,133603213631566),(334,8929264569304701395113),(337,75264598438096211040436418),(339,1035927981531660455),(340,932356183674699911),(341,120960373563570),(343,71946493676246668789299004826024402958),(345,14765670539),(347,115462211256440),(350,1008911879848984609),(351,54408192786752015330115617),(357,1031447472856350753),(358,8782877627634299040958023794376726),(361,11142315338119512449038),(362,2170465435547780508135207559380998),(366,1089988769246183595),(367,95669055742090),(374,1121499123901980838),(378,118210990121095),(382,36271648864092855810228258),(386,113262248255635),(387,842269348257276049),(390,2398324453952106733582),(395,55012028466727876987764790),(401,1523813),(402,279794095989347741577211330592),(403,12483125315),(409,596756014348905416957197648008),(412,2398328957002448101393),(418,8597218685024632193230),(422,1080969475564880016),(423,1072112596985051201050039861270),(425,9187320823554715820205),(426,11289920815357093109778),(427,557138004341023851702978617377),(431,102816753819822),(435,837769598330101906),(436,544730190870670862693202911258),(437,5903674260600472551478),(443,932332544376094855),(444,7626485626920758319577906935300162),(445,239478555724302879372056982676053456799775627191435274),(447,71636418373601597629653014),(449,869282149592932502),(453,291307961501672352278248294016345864134670),(462,326708294157513406181957256344753058005006),(463,9187559539074045223080),(465,1094498418938814599),(466,968374535870177414),(471,1026944423119020185),(476,7084369466306188484638),(479,10552339325116261589018),(481,111611974221965),(484,1008889889078911009),(486,113647993129766750744682552),(487,864776900026572833),(490,8412584594056007590023),(491,281384922989241347832020821767123728593132939672543259),(495,123709823836313),(499,113643491678320666228826199),(505,1523779),(518,127006076182625),(519,68916594069878402216116359),(523,247606446115881701997610811420),(525,8855450571410420662287),(529,299615645461891771488432029721),(545,14794739153262386675778),(553,326709291443578763060133405436107263696928),(559,788217356300263559),(560,12027736546106405347334),(561,61056436032702362929070102),(565,87421711753366),(566,36574286124867380379582496),(569,1035945575865450695),(570,12617969311017995788313),(571,1008911880251703329),(572,1035945575462789254),(573,1035945575865442438),(580,127005807738934),(582,1040431575990919222),(591,8744783628215225221314),(593,12618009843414642122777),(596,113263389532298),(599,1998957),(603,75264598415563367214678169),(604,1121502422638190758),(605,711654513233231905),(608,1026944424528593056),(614,12618523262569463603279),(620,11142342353119804121105),(621,8117513250619136376978),(628,1522279351851835410),(636,1089988771796639890),(640,113652751966364216383176756),(650,133606300901530),(674,1695790),(677,9187505488733838868674),(685,9187505493132019597506),(686,8412728726838417309849),(687,9187505488733100589209),(693,8486430102296889712670),(694,58035339139943329654644769),(696,819754099772031030),(700,113813212414094),(703,1013425378637856907),(710,30226576963107594317611036),(712,8412728714191080464529),(719,16309297365),(720,8412728729037172129949),(724,1026942224498704541),(727,1425454),(736,100616656593031),(737,136903694672053),(753,12322780866295170981919),(755,9150449853946866901047),(760,131956832059439),(766,13282160193960348811304),(767,972895730905047175),(775,1117024664621465768),(777,74962293209710013011329184),(785,1117025764602486956),(789,131957301805228),(806,222109201236019),(818,1675403390463148084),(820,1121529913046376658),(826,8265006119717513207839),(839,1121502422369673361),(844,9187505493132019622091),(851,1117022464725639347),(855,14499438098204019736582),(856,767590530032437710360200798258),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(861,15089887040847405711394),(862,3449143),(863,9150593966943838666809),(864,3514655),(865,3547439),(866,3318025),(867,11142342363015744405542),(869,3449113),(870,3514649),(871,3547417),(873,3383583),(876,9150593972441799458873),(877,3547423),(878,14499591230488700059682),(880,14499591248083033849922),(881,3187015),(882,1697905443869343766),(886,53199156300176595014992008),(888,3481903),(890,106114617548960),(891,3186995),(893,9150269686871960772624),(894,1013412731167154326),(895,1400672816600907808),(899,3547447),(901,837753101695328313),(906,3547457),(908,16617236399593237087901235419493253126),(909,1040449725516685447),(910,3318087),(911,14942313105852063088706),(912,58035339135439730027274273),(913,15052993570294320398402),(914,711649014735487006),(916,1843233),(918,14508844018487257410486286),(920,3481935),(921,3514703),(924,3187027),(926,160950038534037874867708354574),(928,3449175),(930,3514711),(932,39881180769764110437079925278097326112),(936,7158178958401818673286),(937,3514721),(938,1080944184179867760),(940,23878683279857277890461727),(942,3383655),(943,3449191),(944,3481959),(949,14508844018487257410486289),(950,702641815480746012),(952,1843289),(953,1085473625417785504),(955,1116972981198831736),(956,1801504180029521972),(959,80273610948714),(962,864778000343506977),(963,14094147738),(964,918828892453724301),(966,1884387),(967,1859759),(968,299616552525263421529146122272),(973,136355885244595),(974,68916704736828746720600217),(984,477896845173195353846318374943),(992,68009198625298291727933560),(993,684627416971264024),(994,8965991420965225054342),(1001,61661710828967140980301960),(1011,4316799350066922192914),(1012,47153494035810483368894497),(1018,1121520015226888349),(1025,9150404801458388541468),(1028,1121528809910419486),(1047,819735405792378934),(1051,864771402066083904),(1054,102266997989527),(1060,1008886590141939808),(1061,16926990841650492131713038),(1067,68917073730254814762475673),(1069,11806208973589243494429),(1071,7896026202252887867535),(1073,16376529073),(1074,9187577555125043757250),(1078,34155069282443334821085215),(1079,1094493471136932041),(1080,133605092352135),(1081,16712098012),(1082,116009685147786),(1083,968361341394993287),(1103,6862904954082770862138),(1108,837768498281513018),(1117,13825958035),(1132,102816284000428),(1133,126456320942227),(1151,15101173933),(1155,13557522589),(1156,65289410679054060817121415),(1158,66495384582719346110054425),(1160,1026926830463213725),(1171,1080962878159519856),(1178,8486511167094544711713),(1186,133605160050886),(1187,16174817463),(1188,1080969473349263407),(1189,58034269170230913495998497),(1190,113810125013131),(1191,120959836577951),(1193,2398346975798534291481),(1194,132504104575136),(1195,9150621011627119288416),(1196,3088695),(1197,113262180835425),(1198,36572404367797585294180384),(1201,3449209),(1202,299615645461891771489036132384),(1205,8412692696941886718105),(1206,3383599),(1207,3088671),(1208,1697978562063826976),(1209,13872496542763753201752),(1210,67705712670180088998838368),(1213,36573843430029008950460454),(1214,36574286196931022469922886),(1216,1080950781651984414),(1220,11142297321521979711530),(1221,34156139369243293977493518),(1222,11806425149669892284448),(1223,14206428078128464511811598),(1225,8412683683694915035271),(1226,1008911880251637793),(1227,8965991420966902775942),(1228,1013406134097330321),(1230,11437526296992653131814),(1231,14508844018487257410519054),(1232,10551974489564368805902),(1234,16375980203),(1235,1026926829926441120),(1237,136905506832562),(1238,19647258394216945615552526),(1239,869297544836251801),(1240,968361891486441614),(1241,968361891486449817),(1242,1117015867454570701),(1244,6752269527285920596103),(1245,4464548965583463874585),(1246,1026944423119028377),(1247,1026944424931295426),(1248,120959232483488),(1250,13893214362),(1251,1843360),(1253,16712081601),(1254,229),(1256,107214867251356),(1257,1802435),(1258,3383607),(1259,36574286156372784414244886),(1260,1445722008624758840),(1261,11843201539279130247199),(1262,4624936620792319960538468557439124),(1263,1544765462205054998),(1265,1876188),(1266,2810143),(1267,26599578080260235488083990),(1268,3383639),(1269,3088727),(1270,2547999),(1271,1292563332980850710),(1274,125359158264002),(1275,9150593984536427307062),(1277,932347937941610635),(1278,12550750347),(1280,14315123807345938333762),(1282,842261101920067731),(1283,136905506881720),(1284,869297544769192109),(1285,16309330098),(1287,102815008735374),(1289,14765433011),(1291,842269348257251467),(1292,14430003350),(1294,136905506963634),(1296,118208238706835),(1298,136905507012824),(1301,2941271),(1302,123708011643033),(1303,123708011634841),(1304,26599578080260235488075790),(1308,19647110820264355939139598),(1310,121508115734677),(1311,116560246309013),(1313,14508844000472858901004302),(1315,1117010367815549017),(1317,14497276099),(1318,3481969),(1320,1116994424628682904),(1321,11806208971939372072977),(1324,968376734893449369),(1325,972895731307823254),(1326,1116998273120780461),(1327,1035929631336022183),(1328,118761685803158),(1331,12549775403),(1334,7121280982050149761170),(1335,2028404384168011861222355525255174),(1336,13872496542762679066649),(1337,131957301805227),(1338,1116998267818156087),(1339,19647258394225192691040270),(1340,1008893738108371040),(1341,4464580488031405129753),(1342,1116976274834137143),(1343,1990869),(1344,120960373448863),(1345,13872496542762075086873),(1346,13208332681418425950255),(1347,932333094467453063),(1348,11843354666614263267366),(1349,11437274089914821189654),(1350,11806461178466844147744),(1353,8486466157489234174016),(1354,1080987066475610142),(1356,1116999922856960055),(1357,7121235930108675588232),(1358,1026936177319018690),(1360,1445686270402904086),(1361,19647258430258388293386262),(1362,869291496448450713),(1363,958557),(1365,133605428011155),(1367,569517102945257196904988704902),(1368,1802349),(1370,1597594),(1373,8264825944947636494359),(1374,1013416029702013078),(1375,1843416),(1376,1080987068085485585),(1378,26297162157928485549760526),(1379,1040449725516931207),(1383,133605092835482),(1384,8412728729038313152706),(1386,118211594215559),(1387,255044967790932804961032200217),(1388,113813010833543),(1390,1103501219409182857),(1391,8412728726839155589314),(1392,968389382498336903),(1393,123709823377565),(1394,16624574910307145563291670),(1396,1116998273120706712),(1400,9187577558973267247304),(1405,614090802155988457352766619792),(1406,1950094376806252576),(1407,9150454355355659141272),(1408,720663361889640587),(1409,1042418959786412277015595376678),(1411,9150598488137598763160),(1412,136905573081145),(1413,1094477526070542490),(1415,136902151110825),(1416,1013397337668722827),(1417,133605160050838),(1418,100949106358957323512569887),(1419,133605831123098),(1420,9039881982802352586920),(1421,12986944727638752886809),(1422,1999073),(1423,136905573990569),(1424,118211594494102),(1425,19647110851799450076315670),(1426,6715263390866586460175),(1427,6715398548333900587023),(1428,11806208971389213605905),(1429,26599578134303431016529942),(1430,614076899472173896322188918918),(1431,7084387477404552478753),(1433,14094540954),(1436,123709823656081),(1437,120960373604556),(1438,16926990841650492131688462),(1439,14765629643),(1440,36574286084320138514333728),(1441,12550815903),(1442,106115221397657),(1444,14765670605),(1446,1040449725517127830),(1447,968361341327909006),(1448,87971601817742),(1449,932332544577454225),(1451,1396214294534086678),(1453,16926990841650492131721238),(1454,36573216146123571549315086),(1456,26599578080272879938953242),(1458,12987052816778924392473),(1460,5903665248452677296264),(1462,133605830910133),(1464,15101214925),(1465,55616491349509745386070151),(1470,8486322008206566809616),(1473,16376553667),(1474,1950088878576943126),(1475,120960037904523),(1477,1585386372356341792),(1480,10551929453568162258970),(1481,614089896642359503180113969304),(1483,13208413754460270772294),(1484,824256049930616982),(1488,497712046973484638866670493838),(1489,9187573055923261432008),(1490,819734304602726454),(1491,9187577558973266985127),(1492,120960708993171),(1495,11437373169657520209951),(1496,16309387477),(1497,36573843362462369485094944),(1498,102816283877533),(1499,806232304901111955),(1501,614086269569752754112901161119),(1502,36574286084320138514137113),(1504,1745050),(1506,133605831123122),(1507,23879015370781403396653070),(1508,1080977172481187894),(1509,123709823361169),(1510,123708816728209),(1512,1117025764602445996),(1513,8412728726839155613899),(1514,120960373383315),(1515,1288108110657085466),(1519,963870386419859479),(1520,14765211731),(1523,12618009843415447429145),(1525,1292654047455281208),(1526,1855604000876593208),(1527,1544855626588028984),(1529,968361891486376071),(1531,6715331001493094449206),(1533,1013428124329910414),(1534,87971601694743),(1535,9187505490382368080066),(1539,7933050325029493072014),(1541,118211594018951),(1542,133605831123154),(1544,64987511270063823201181838),(1545,11806353092076122865689),(1546,132504104468625),(1547,8892357570357997478059),(1548,1080977172481572918),(1550,133605831139541),(1552,130305953980587),(1553,7564079388915934544008),(1555,995411530018766990),(1556,1080963972637048849),(1557,120960373604546),(1558,61056435924611024069853206),(1560,1950141653927059482),(1561,106665178562719),(1562,569517707961641409315949715604),(1563,12618036865563303231567),(1564,289712427268365146958739079202),(1567,111612108570795),(1568,136902151168176),(1569,12550815901),(1571,990905181410640010),(1574,134156593627341),(1575,702645114417717281),(1576,932345738918355079),(1579,133053390503966),(1580,1080987068085690422),(1581,136904768413877),(1582,16711909557),(1583,505132735110880798464608911496),(1584,1089973926376145066),(1588,65288746528717261354746001),(1590,133605830877331),(1591,10551785325185745502233),(1592,15906521293),(1593,9187573048775697686722),(1594,12550750367),(1595,16376537261),(1596,6715326495144419672203),(1597,9187573055373639614641),(1598,6493974572909001244807),(1599,1116998272919207993),(1601,64684246680382504472526987),(1602,123616834470152191827386402),(1603,8296297843674519892463142905856032),(1604,10551929453568162258958),(1605,8855504605810728960144),(1606,106115221397649),(1607,136902151168160),(1608,134156727894231),(1609,869297543158374545),(1610,1080963975791517750),(1611,1026942225639629000),(1612,16376291531),(1615,123615100291544634567647238),(1617,122105197422654854925770786),(1618,115462278439071),(1620,12550750365),(1622,133605831155925),(1623,19647110820264355939172366),(1625,133603213615274),(1626,106115020095641),(1627,106114483224721),(1628,133603213394067),(1631,15532703509397612847192),(1632,7637771781922016583734),(1633,73450582312183234219262006),(1634,1121529913046163637),(1635,869295894964723857),(1636,12550750355),(1637,869296444452053046),(1638,87421443252359),(1639,1008893188419747873),(1640,968387732895309959),(1641,1026936177184751770),(1642,1103514961828012178),(1644,932333094467477639),(1645,67707778714526292569571424),(1646,873796744135131270),(1647,8966135548799832473746),(1648,8486470663288824971407),(1649,8486470663288824971398),(1650,44131105699797613446176793),(1651,131956429406352),(1652,133605831139506),(1653,133605831139509),(1655,8966135551548611543186),(1657,968376734960574611),(1658,1697887849535651862),(1659,968361341193633816),(1660,87971601719435),(1662,73450766964290252902662348),(1663,102816619602094),(1665,15369437304),(1667,132504104665261),(1673,8855279415932480438384),(1678,963870386017198219),(1679,13873054991866326212696),(1680,534854175943384603354314457224),(1681,74961665925842512922214550),(1683,8486511180284925698087),(1684,8966144552701491953818),(1686,1049465171377447046),(1687,1035947225669755014),(1688,720663362090942603),(1689,927843787484307514),(1691,1080987069697228864),(1692,927828394320977935),(1693,1008919575893254240),(1694,255042247670909137507758366745),(1695,12617969311018801094687),(1696,106115020071065),(1697,1008893185533534238),(1698,1080987069696950302),(1702,1080987069697146934),(1703,7600896314770914394139),(1706,26296202859679909463449614),(1707,38219483530618670629929661365341126678),(1708,1080977170870575134),(1709,127004197003294),(1713,564559297937638673671957897362),(1714,837756402579759239),(1715,102816283967647),(1716,87971601784979),(1720,1008893188151312417),(1721,1080977170870026257),(1722,810742502202261534),(1726,36574286124867380446691360),(1728,927826195768303754),(1732,65289410570967669760229511),(1733,16375963786),(1735,1008885488482263073),(1737,8264857502583775559738),(1739,837748703112208442),(1740,1008911880251326497),(1742,864778000343957537),(1743,968361891486474387),(1744,8412728725738905682080),(1745,788217355763310608),(1746,1080977173152276544),(1747,1080977169931051024),(1748,115462546604170),(1750,968370137823658119),(1753,8855148809893817745441),(1754,1008905284121591904),(1756,123709487841433),(1757,13825949774),(1759,69521167673662056447795350),(1762,1974499),(1763,16712098028),(1764,7600878270131204579382),(1765,684626315781611544),(1766,16376529068),(1767,927825092631789585),(1768,55617118610871343442477204),(1770,1080966725309087856),(1771,113256811995153),(1772,1121502421430042769),(1773,9150454355355390812312),(1774,131953811955884),(1775,65289927304997658451706002),(1776,6494042137350181625991),(1777,788223404620783751),(1778,15101263905),(1779,1013431425616298014),(1781,111225640025577860217970735),(1782,810742502202245148),(1783,123709555220625),(1787,12483543070),(1788,2398324453952576544793),(1789,55616380669045303061651592),(1790,702645114417979425),(1791,120960373448861),(1792,1121502422369714342),(1794,9150422813659485626426),(1795,9150404799260976144438),(1796,74959009283906837427200087),(1798,1008923974476701785),(1799,1117015863091470423),(1800,716156463526002742),(1801,5829855740962542395422),(1803,1008911879848673313),(1804,188030850195478),(1805,963853891262038105),(1807,1117015867252736089),(1808,7896134288640320413774),(1811,1121502422235340957),(1815,106115221545133),(1816,8929061902373466046630),(1817,8412728719690920362137),(1818,9187347845151808798750),(1820,102816485163155),(1822,10335526995),(1824,7121262966551994310710),(1825,15100805277),(1828,7600878300365559554063),(1829,7932973748439779303562),(1830,108202698242195238399959087),(1831,123709823377553),(1832,106114214731921),(1833,599232499111769452597506064552),(1835,824246703410618515),(1836,878307482668359705),(1838,68009161628214154310049856),(1839,7084252339176946802713),(1841,106115221414045),(1843,1121528811319795872),(1845,1117019159009247337),(1846,12483493912),(1847,8486466127797655748697),(1853,1933537),(1854,9187505493130476003485),(1855,1080963428250927248),(1856,16175038637),(1857,1859791),(1858,132506990280809),(1859,68917073748281861346967709),(1862,124806650757288),(1864,1026919682631073959),(1868,9150548930945954291766),(1869,13872496542763753201720),(1870,133605160050823),(1871,123615100178952994481725446),(1879,8412710711340798935190),(1880,131957301854380),(1885,1008911880251736097),(1886,95669055742099),(1887,16926990787607296603275286),(1889,133605092581515),(1890,810742502202212376),(1891,98967590600810),(1892,8265069192108703334433),(1893,1026919682631098536),(1895,8486430115490425069607),(1896,136905507012792),(1897,96723215973969593341706272),(1898,102266662387880),(1901,123708011552928),(1902,963870386016215063),(1904,8966144543353965183130),(1905,824246703410520199),(1907,9150620988537844391975),(1908,1094500068206264470),(1909,133606300901577),(1910,11437373169657520111647),(1911,106114684543121),(1912,10588822941716789379103),(1913,65289927305004256930644102),(1915,720663361889624199),(1916,11806425149670160719904),(1917,65289927304997659861041304),(1918,7932973744041330139274),(1922,783720353943920781),(1923,106114617442449),(1925,279794095952431733781381193750),(1926,48060594291948071934803992),(1930,1013416029702013070),(1933,86441110935733452277014553),(1936,123617129618052973334986786),(1937,932347937874485393),(1939,7160284856319851290378725927280672),(1942,788217906391629969),(1944,87421711687819),(1945,873804443132616861),(1954,7158178969948368552070),(1959,14362820694),(1960,58337496888945382551404692),(1961,15100780697),(1967,14765465781),(1968,13872964974300141256760),(1969,136902151151776),(1970,8855473083357954695207),(1971,122406174417886809864421391),(1972,123709554942097),(1979,133605830877365),(1980,7969822186296535220247),(1985,8264843959342521901081),(1987,255039526444008785631066185753),(1990,15100797073),(1991,8117346603139205333137),(1992,11142189240628413808657),(1993,11806461178467179749408),(1994,9150512902143969075257),(1997,995409330391179406),(1998,10588822942266880737311),(2002,14508844000472858901004305),(2003,8855473062466562695215),(2004,26296202859679909463449626),(2005,7416383835288028430476),(2007,131955220627553),(2008,108202661326189092844003375),(2009,8264961087019841667105),(2011,12987052816778924843040),(2012,9150233632238566301712),(2014,871584749912597875665628561425),(2015,75264635291046463315312792),(2018,3691789782859409328379071029248014),(2020,10551893420373096783894),(2021,86441406191734919298015257),(2023,113652014096591921078534176),(2025,8892357563211104788625),(2027,1094492917622554763),(2028,133605428486346),(2036,23878683284360327426474001),(2037,9150404794861318774800),(2038,9150670528133745467431),(2039,9150684070823364837528),(2044,9187573048773214306472),(2048,123314123386407213708361757),(2049,11806208971939774726173),(2052,100616052662419),(2053,12483739702),(2054,12886425664),(2056,15033909344),(2059,16644522104),(2060,206716307021912),(2062,86445095986418119482802207),(2063,6383294111765278867592),(2066,8117346603139205382289),(2069,1085462078800461854),(2071,1932092624492609558),(2072,13087752374),(2073,55617266144289887205113992),(2074,8117382631936224346265),(2076,102264380407942),(2077,1597626),(2078,1932165742687092768),(2079,2914887322415409610766),(2080,8264983604474263158880),(2081,282270278483854357868694290438),(2082,8154384206473894936712),(2085,1080966171660509242),(2089,93698650647388621143105574),(2090,8154420235271450837128),(2091,1080949678986092572),(2092,54408192786748712834834463),(2093,1080977172749623354),(2094,113257281831009),(2095,4340945741489597362302450498011150),(2097,113813011087375),(2098,1396214294466838550),(2099,11437823592292419944470),(2100,9150593986187239162008),(2101,4665484102188652763256395961466894),(2103,1026919682966642856),(2104,6862891410292029530143),(2107,708166386717913395039578611738),(2111,106114684493969),(2116,10551974491763392094230),(2117,8855446074959766888621),(2118,4624934146725851007201300017569806),(2119,7084369463005371957271),(2120,133606770385068),(2121,106113543676046),(2122,9187577550176100221080),(2124,711652310518341665),(2126,711654513232846881),(2127,15436562534),(2129,8855473044873370263623),(2130,16107651184),(2131,131956161003692),(2132,9150512885652569923662),(2134,106114483200145),(2135,106114483216529),(2136,1026923531458674856),(2137,1892398),(2139,810742502202146832),(2140,54408008319310178454085665),(2141,10551749296938616537105),(2144,14497112150),(2145,616567892931419408538531381442),(2147,102815747006621),(2148,54407565547911714012545164),(2149,6789212565475876470904),(2150,1085497817089851598),(2152,16174653557),(2155,1099010814995218638),(2159,9150512907648506642489),(2160,8117436673482283974801),(2161,132506721984685),(2169,505132735110898818910633672840),(2172,97318457401482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c07783711681 0x2ebc013865900ba 0x275429184e71912 0x2fb45f7826d17d6) (w 0x234000864706d2 0x4d40a780cf07e2 0x221c7ca82288533 0x53c33c808d003a)) (q (w 0x8a60cb80c9005a 0x64c340896f1721 0x139c32c85810cbe 0x33c04680010502) (w 0x321a140c197029e 0x104c26e90010e2a 0x1a045a0846d0f16 0xb8e68f865685c3))) (q (q (w 0x1aec3c5841515f9 0x13743918379190a 0xda67db84ad0b12 0xda43a7896305c5) (w 0x191c3c688910bee 0xf141e0808d0002 0x19e40678c431006 0x2254446882d1106)) (q (w 0x18cc0a783b7003a 0xda60648229032e 0xda4351865f05c1 0x22343f5862f112a) (w 0x23400e8883105a 0x310c0cb80c9029e 0xa62170c229019e 0x4d41db826d086a)))) (q (q (q (w 0x65c064814f05c2 0x53c1db828084db 0x157483b42818192 0x15f42c084a10326) (w 0x64c5eb429993a6 0x157425089c50992 0x147c29084571dba 0x2fbc5f5829909ce)) (q (w 0x236214cc9d30a36 0x31fc2ae88ff0c6e 0xa0444585b50532 0x8a44e9826d13c6) (w 0xcc046801d032e 0x53c33c80cf0126 0x22441718894832f 0x4319862f0f1a))) (q (q (w 0x3edc3a78963003a 0x7444389f71116 0x53c33c851b011a 0x65c2c98587005a) (w 0x1b6c38383d68453 0x2cac616874711aa 0x139c2bb85751a7e 0x191c340865f0cb2)) (q (w 0x33c1f8808d0002 0xedc09a81970b26 0x9b60a780c90452 0x148c02e80272085) (w 0x32245c88baf1c32 0x1b6c38389e9083a 0x9b43c587810e2a 0x146c04680010c8e))))) (q (q (q (q (w 0xedc09a80cf07e2 0x9b60a780c90452 0x104c02e802501dd 0x32245c88eed175e) (w 0x1c5436d8707083a 0x33c046901c804b 0xc06a42818452 0x1df437b850106aa)) (q (w 0x9bc35d86b30e3a 0x10841568371082a 0x1c347768baf083a 0x4d436a86d30d7a) (w 0x1d1c3c58281076e 0x235442387f7004a 0x9b429e85411226 0xfc404680010c8e))) (q (q (w 0x16742c9802d019e 0x32411483b7032e 0x2a2420e4025829e 0xac20983750bae) (w 0x1dec27380ed0cca 0x163432c86e30e72 0x121432f8a010e3e 0x1a0c34084ad0a06)) (q (w 0x1d1c3ab878b1f6e 0xb404680010c8e 0x206c408880f1016 0xcc04980250772) (w 0x3260a7853d003a 0x1aec39b8b2909c9 0x12b480086e1190a 0x18bc41140d58b12)))) (q (q (q (w 0x20147db80d509ba 0x35640a881b1022 0x4bc2eb87e71339 0x139c24085210056) (w 0x1aec32c872b0272 0x1a0c34082b50cbe 0x1d343a789e912c6 0xfc4000841301aa)) (q (w 0x206c402880b019e 0xba4383853d005a 0x32438a841d0842 0x53c01283b9101e) (w 0x23400e80330126 0x16bc4b288228057 0x18cc40f86370c5e 0x20642c985b50a72))) (q (q (w 0x205462187e50056 0xb4012880f0772 0x24c019808d003a 0x1962012c14f019e) (w 0x1a04015c65f09e2 0x940118781005b 0x33a2019c001003a 0xa4c2ea80938f1a)) (q (w 0x1ad4374839105f6 0x9401186470dba 0x2064c001003a 0x7401280230126) (w 0x32418c85af0c6a 0x78c0f2812b0262 0x105401986d313aa 0x23420e84210826)))))) (q (q (q (q (q (w 0x1c3c4b1802c8067 0x7401280230066 0x6f4135402d8002 0x78c08e8ee9037e) (w 0x1b6c6748033877e 0xb445390190f16 0x940118a0b011a 0x2d02016c001003a)) (q (w 0x8c04684110056 0xae000801d004a 0x6f4049c47104d5 0x4747748537037e) (w 0x1a043c586db03c6 0x33a432c878d0cbe 0xac016887f09e2 0x940118a0b011a))) (q (q (w 0x9aa016c001003a 0x334c54e84a501fa 0x14c43c6846719fa 0x33a474e89451496) (w 0x8c505825b09e2 0x326000801d004a 0x9aa016c02d0a72 0x33a40df81bd077e)) (q (w 0x1c144188ee90d82 0x3afc4ce869b023a 0x98412e882d10a2 0x8c505808d005a) (w 0xb6000801d004a 0x2e1c5d4871b04d5 0x1e342ab896b13ea 0x22142788ce90192)))) (q (q (q (w 0x282c63f83b72016 0x400e80250046 0x1c92067c4190cf2 0x3ba429b81bf08e2) (w 0x371416640d589e2 0x1b7400186e90526 0xe541c982ad0d6a 0x206c40287070832)) (q (w 0x3ba40de80d48007 0x2d0c4058003023a 0xe2ea8ce90c8e 0x3ba429b81b50125) (w 0x1ad2049c4f11fae 0x39b4156816701ce 0x4740a183950726 0xc8c6fb88310126))) (q (q (w 0x1c1c21080032016 0x104c20a87150d9e 0xac3408b410f16 0x19643c685390cbe) (w 0x191c2788ce90192 0x940118a0b011a 0x33c0168001003a 0x6e43c380b48007)) (q (w 0x54c0a6826b1686 0x13c4674878d0126 0x7401280231416 0xacc135402b8002) (w 0x2d41df859d1556 0x33a4278900b1bee 0x400e80250046 0x1f9401987ea805b))))) (q (q (q (q (w 0x1e2c36d802d1886 0x196429c865f0d02 0x2342788ce90192 0x7401280231416) (w 0xc01580cf0002 0x350411f81ea8007 0x5d45288a088057 0x17ac46c81eb0a6e)) (q (w 0x32450586350806 0x19643378ce90f1a 0x74012802309e2 0x31fc1e6402d8002) (w 0x1b5429b89631dfa 0x6f441b83bf08e2 0x1014201880f037e 0x1e3421f84f11686))) (q (q (w 0x4012802319d2 0x7433c802d1102 0x127c35240038006 0x282c12d8fd90556) (w 0x8c2788ce9087e 0xce000801d004a 0x13c47ec8b3f02c9 0x39b41de8d7c8127)) (q (w 0x16642c9896b2022 0xc80580930b0e 0x10fc3c685390cbe 0x13c467480c90cb2) (w 0x940118a0b011a 0xca001c001003a 0x10fc50582b713ea 0x9401184f119d2)))) (q (q (q (w 0xc019c001003a 0x22f40e2841c8007 0x1c54367802d02ce 0x1e2c80887f70faa) (w 0xcc04686811afa 0x47429c87871356 0x16042c985871dd2 0x2ccc5058ab512d6)) (q (w 0x197c06480030326 0x9401184f10cb2 0x39b2016c001003a 0xb4202900b077a) (w 0xcc5998ab512d6 0xc0c984f10192 0x7401280231416 0x273485840038002))) (q (q (w 0xb603290c8803b 0x9e404183d302b5 0x1814768829c8067 0xe82046c08307a6) (w 0x19e468190cb1d22 0xca064c08307a6 0x17a47294033811a 0xb1471880c91c5e)) (q (w 0x154434985c3140e 0x20a046c08307a6 0x322c6e340cf9882 0x38bc3478e31084e) (w 0x12e41e9827d04ee 0x18d41cf40d58106 0x394a073c08304f2 0xcc1cf80c91c5e))))))) (q (q (q (q (q (q (w 0x3b604183d318f6 0x19cc06482f31cf5 0x3b41768ba70572 0x3f604183d3019e) (w 0x1a942d985e90d25 0xae4150824f1916 0x20c1e982ed191e 0x371c62b40fd81fa)) (q (w 0x1d2469c838b1916 0x12f40ff823b049e 0xc4c04187f5145e 0x3f42d7808d0066) (w 0xf4c142842902d6 0x1f041a5408d8106 0x19e40468e0101aa 0x3f4019808307a6))) (q (q (w 0x38bc07380c8811b 0x3f4019808d01ab 0x20c620808307a6 0x20c1e980d4811b) (w 0x316a06ac0cf0066 0x19e4681867310ca 0x33c076808307a6 0x3542d7804511ae)) (q (w 0x1a3c69d40e7811a 0x11448d80e70192 0x12f401980d50b5e 0x33c046808302d6) (w 0x33fc83789fc8067 0xae433c8d030612 0x33c04183d305da 0x3324152807d0066)))) (q (q (q (w 0x2341848cff20de 0xbb415c86791a06 0xcc067808307a6 0xcc17683090c72) (w 0xf4c0b584bd019e 0x2292019c9470106 0x3e0c3ea4045965e 0x2d94413407da13a)) (q (w 0xf1c45940839032 0x3641a6408d8f92 0x33e4f78fc88193 0x35627a83650cb9) (w 0x109a073c2b91731 0x75c75d40eda116 0xee441340fd83fe 0x4c62f3887e8257))) (q (q (w 0x225446383b71281 0x53e86f84d30273 0x37ea0adc30d0fa9 0x56c4454165827a) (w 0x2404854842282b7 0x5ae47c88fd0fa2 0x23f20cbc35111b1 0x2fb20dec8230146)) (q (w 0x7164ce83b713aa 0x333a0ebc22b1dc5 0x96e6b882299a82 0x9860dc81b5106d) (w 0x9b63828457205d 0x207a140d0a311f9 0x1952142c891026a 0x371445088ab099a))))) (q (q (q (q (w 0x27a442d862f0c5a 0x2d43ab874d0e2a 0x3d3c2ce82251636 0x155480690111cda) (w 0x28941d585390ace 0x3b4433389cb0b26 0xa4e30385870002 0x2e0c14cc9cd13e9)) (q (w 0x4149829d8cce 0xa7614e80008527 0x148444881290fb5 0x368c18842a5986e) (w 0x40344c684e30b5e 0x37dc01983630732 0x14845f381252016 0x1d5c3a6871513d2))) (q (q (w 0xeac001853f1636 0x3d3c2788eae8557 0x113c2c3883d0556 0x199c43190a50006) (w 0xa4c14e844b14e6 0x164c80880b5018a 0x3efa062c0011b8e 0x164c3338ed11dd6)) (q (w 0x139c04382648557 0x429473682ab018a 0x164c808829d0526 0x1e3413240878002) (w 0x28941b3860309ee 0x21c2b384b707b2 0x2e0c149800301d2 0xa74227844b0cce)))) (q (q (q (w 0x1eb2043c59d0002 0xf3c3fb88bd0436 0x12c1188188818b 0xa7650980028527) (w 0x21e000808710e5 0x147c69f8dc90509 0xa1628f856b0a42 0xeec09b812f14dd)) (q (w 0x14f474e8f4e825f 0xc3c20341378a72 0xab61ae80008557 0x9f46e683850005) (w 0xade5e68da0856b 0x4ac1de8a2d0f7d 0xb36413880b0756 0x24f2069ce9901a5))) (q (q (w 0xb864628893151a 0x63e0c783870311 0x37a141ce510505 0x15c3e942e38f12) (w 0x76429140578682 0x2f7c3df88170a86 0x180c4df42e99016 0xbee3338b1e85db)) (q (w 0x22da184c3510005 0x2bfa186c7f1040a 0xbec7fc434d8066 0x7a64f681e886ab) (w 0x1b22064c2f10191 0x11c08684610dc6 0x59c0b484ff06e6 0x2d7436a80f30d96)))))) (q (q (q (q (q (w 0x5a2023c54303ce 0x11c36a80210d96 0x150c091884b03ce 0x30cc3c24021877a) (w 0xd740f5404783fe 0x2079c405080e 0x1534298410d83a6 0x32b4779435d89da)) (q (w 0xda62768449178a 0x1ef43ea821f0f95 0xdc610b87f686db 0xdce4458fa91031) (w 0x20da1bac4870e31 0x2b8a1bcc13d028e 0x3134623438b8b42 0x281c2ad8fbe8733))) (q (q (w 0x7d21cdc667096e 0x2d421cfc0ab027e 0x11da1d0c1a71dee 0xee601981ff18a2) (w 0xaba14bc2970001 0xa5a1dfc31b012a 0x43e437643cd897a 0xf4656c83a6879f)) (q (w 0x26521e9c4c9007e 0xf5e01981ff18a2 0xf461e9803707a1 0xf4e3db80951045) (w 0x17c064827b0691 0x103a1ecc24b01be 0x31a402189b50a26 0xd2413d82b91372)))) (q (q (q (w 0xf640a280df0192 0xcc00680af0096 0x9ee1e680868193 0xbde210831305ed) (w 0x11bc4c98c2319a1 0x3b8c165804b015e 0x40ca1a4c1ff0066 0x11942b443cb8796)) (q (w 0x26e46348043022a 0xf2c80f800b0536 0xd246288ebb0596 0x7fc1eb80af0096) (w 0x4560a2827b0066 0x405c06b8965213d 0x15ec606429ba14a 0x291a165cd2908aa))) (q (q (w 0xd8413d85390bfe 0xee21a4c0010006 0xd244b281ff138e 0xcc8068e6d078e) (w 0xd84852827b202e 0xd2631780010006 0x18cc84f85c10a8a 0xc1b083591daa)) (q (w 0x18cc84f43598002 0xd8431b85af0692 0x40421a4c0010006 0x14424c43b989c6) (w 0x45414d43cb88ca 0x17fc1e589f50b6a 0x9fc019900d001a 0xc1b086370b5e))))) (q (q (q (q (w 0x18cc30783490002 0x9ec317835904ee 0x4564de81148537 0x3429c818512ca) (w 0x9fc1d5829b0756 0x403431b85af06b2 0x18cc84f83490066 0xd84852827b202e)) (q (w 0x61631780010006 0x45600681ff0229 0xf2c1e884a10595 0x9dc307878d001a) (w 0x614317827b0c66 0x41ac827f0692 0xb2e64c86548537 0x1e6c1f389710b01))) (q (q (w 0x8f46b282cb0cbe 0x138c07c80c90462 0x15744b590111e9e 0x18dc00683d10942) (w 0x429413d9017213e 0xd2408a81850c5e 0xc1b0835904fe 0x1e34000829b0a72)) (q (w 0x38345de40c98c66 0x40e41b18002822b 0x3eda0c2c0c9079a 0x614000427b8ea6) (w 0x15f404e8002830b 0x27625383cd010e 0x164c8088633016d 0xf3404380c9202e)))) (q (q (q (w 0x1fe204ec185013a 0x154c6f240c9840a 0x2304064881c830b 0xa6e67c876c8193) (w 0xb2e278840719bd 0x68e0d180a703e9 0x621a4c1430705 0x5340a98cf70446)) (q (w 0x68e11581a286b3 0x3cb21b1c22d1a61 0x29ec48f43838472 0xada1e5c88b0faa) (w 0xac20042b7848a 0xf367b181ea8057 0x5a21e8c38703a1 0x14f429143d781a2))) (q (q (w 0x308435243d988b6 0x10261de83948803 0x21a207c54308e9 0xa8405b442387e2) (w 0x934719429f853e 0xb601681f88543 0x2d22224c0331fdd 0x39b4086836102fe)) (q (w 0x1f3c4df8adf0006 0x2afc000854f0fb2 0x11767618000889f 0xbb643982ed1449) (w 0x1f0a23ac5a70b6d 0x11fe7988bf31b3e 0x3c320d1cd1d0345 0x2d4a240cee31cae)))))))) (q (q (q (q (q (q (q (w 0x426420c836d034e 0x1f0a241c3c90faa 0x68c1d084831b02 0x7fc0fb83c90902) (w 0xdb43ea9099034e 0x42641b6847f0832 0x1f540ff84190792 0xdb667480008347)) (q (w 0x1a8c1c4834120b1 0x7fc2ce8c8d0856 0x7fc3ea847f0f7e 0x373a1e4c1a30f96) (w 0x288484987c30172 0xf246b887930742 0x7fc0d187cb0faa 0x2fcc51087c28793))) (q (q (w 0xf2484e8dfd19f2 0x2e4a1e4c7d503fe 0x209a23fc62b0896 0x8c22d82e985d2) (w 0x381c0f0879e8903 0x417c05684811096 0x265c5ef8fc520d6 0x64c0f6806d06a2)) (q (w 0x24418782ab0806 0x7fc32383f10046 0x11ca056c6350c6e 0x1a94021862b0896) (w 0xffc082812704e2 0x28c2093cb6d003a 0x8c7e2884b1c0e 0x1e7c04b888683c3)))) (q (q (q (w 0x1eec04b890083db 0x106c74d8e6e8557 0x1e042918e1f0556 0x2ebc38289d50e8a) (w 0x7fc01181e103da 0x2e84174803317be 0x265c021845708e6 0x31c093840506a2)) (q (w 0x7fc1d5864707e2 0x197c4d780330856 0xb1c15d8dcd0cce 0x49e2138b6d003a) (w 0x49c11d8eef19cd 0xaec056831105b6 0x26bc6e6801d0cce 0x18dc21584270756))) (q (q (w 0x18d43c78b6d0c62 0x15dc13240ad8066 0x194c351412790e6 0x18a459d41e18aee) (w 0x166404541ed8d4a 0x19540df81ed0d3a 0x2944014823f03c2 0xb5c2038403024e)) (q (w 0xcc31b878f015a 0x204a014c42b084e 0x8cc0c983511f52 0xb5c5288ee10806) (w 0x22140ff83ab04ee 0x1b944b9408b8066 0x233c473865f08b6 0x18c40948b8311be))))) (q (q (q (q (w 0x1f3c70486350c6e 0x994477808b135e 0x10f40098017110a 0x10ac014843f001a) (w 0x27340198023084e 0xca4848801c8053 0x40148337065e 0xbac3338dda8053)) (q (w 0x2bfa045c033134a 0xcc214842b06a6 0x322c6ed40ad84fa 0x9dc01986a510e6) (w 0x2b41278593024f 0x3b6a0f6c0010052 0x294468342ab849a 0xcc15581ed1396))) (q (q (w 0x8cc0dd80f283db 0x209a155c001139a 0xdcc23688991f52 0x1eec108891e85d3) (w 0x25645d7430f904e 0x84429e879f0d02 0x4d404a81e8866f 0xcdc44587ad175e)) (q (w 0x197c174830f152a 0x161c20186a106a2 0xeac1f282f30326 0x3cc65b89c103d6) (w 0x8c214842b12aa 0x7b4000827d139a 0xaac01480330b5e 0xc3e59381e483d3)))) (q (q (q (w 0x26043c58fa90db6 0x14f42c386811d02 0x8c184837305d2 0x7fc15581ed0052) (w 0xf941d581e90492 0x2546aa42e98066 0x11b444587ad1032 0xbbc1a886a50b0e)) (q (w 0xba40c98407080a 0xa42d781ed0046 0x7a412481ff0556 0xc3a174c0330756) (w 0x1d5c36d89811f52 0x101c0c983731f6e 0x6cc4d2858706a2 0xba432f86a318ee))) (q (q (w 0xcc0f680010046 0x9240ff82ab0052 0x25020d9c3ab03d2 0xb3c77384d90c5a) (w 0x1af437884031dda 0x2cf436a86d706a2 0x1eec09a809503ce 0xf940d98899104e)) (q (w 0xcc2d780230756 0x9240ff82ab0052 0x3ef448f41b383d2 0x18cc07642e98f76) (w 0x222c09a83971a4e 0x1af43a682e91f6e 0x3b601986d50da6 0xcc0768b91061d)))))) (q (q (q (q (q (w 0x64c2c38a950b5e 0xbcc20386a51b8e 0x109c683835105d6 0x7fc12481b31412) (w 0xcc01182ab03d2 0x3b60f680010052 0x49c0e48c7504a5 0xa42138d070676)) (q (w 0x22c20380ad03da 0x417a093c00101da 0x14e404885b11e4e 0x17b4026868d0086) (w 0x18cc13582a30bd6 0x27340df859713ea 0x16bc5c185871992 0x72412980c70052))) (q (q (w 0x994333878d18ea 0xfb44e5887303c2 0x7b4203827704fa 0x2b40ff81270756) (w 0x3b4045840306a2 0x31d41b980330002 0x64c1a881270756 0x2b4203840303fe)) (q (w 0x40f680ed0116 0x7cc026c0330046 0x1674129408b9396 0x7458783410b26) (w 0xcc63081eb009a 0x19cc056c9cd0116 0x322c1278fbe81db 0x9e41c084270852)))) (q (q (q (w 0x3b43508029015a 0x3dc08b40ad9396 0xf741c641178a2e 0x1a542d98252824f) (w 0x2c3c16082c50682 0x72408b8127003a 0x2b42028403079a 0x2b602689cd01da)) (q (w 0x3352076c9cb1b99 0x31845a181179d7a 0xcc05680ed0ce6 0x2b6045804d0052) (w 0x45c026802911b1 0x2b43518c5d18c2 0x13401480330116 0x3b60198afa815b))) (q (q (w 0x45e3968a671679 0x1eec5be80610f65 0x1861e980950f26 0x3b9c14683bd0fb5) (w 0x45e0308a43022e 0x208c413818b103d 0x3bb2093c7bf1016 0x109c14686bd0756)) (q (w 0x79c1898fa70daa 0xcc0938061022e 0x18f432f84ae80c3 0x1b5c4b18a4d0cfa) (w 0x79c2fb831f0daa 0x22643cf88951122 0x49c0308e07164e 0x7fc11d85af17be))))) (q (q (q (q (w 0x2b4014802301da 0x18bc44340618066 0x2244518845b01db 0x8c7038b270f8e) (w 0xa40ff8061015a 0x1af483341178066 0x79c4c786d5059e 0x18bc69c41b3851a)) (q (w 0x65c42541c98366 0x1ecc3ed8095077a 0x13408b81c9126e 0x16bc0ff8061015a) (w 0xcc11d8bdf0052 0x148c317856a822f 0xa341ca87050e8a 0x40ac40f82cd0a86))) (q (q (w 0x2f7c08b87bf1016 0xa4011823b0b5e 0x18401980ad009a 0x45e1af8afe80c3) (w 0xcc03081c98852 0x2bfa030c0ad0052 0x93c60a84291bba 0x2b4026803300c2)) (q (w 0xa401981c880c3 0xe146e641c9815a 0x246c2fb83ca83d3 0x7ae48f8d27122e) (w 0x64c2038c3f0b09 0x16c43ab86db03c6 0x7b42c390a683db 0x7fc70f8dcd0f36)))) (q (q (q (w 0x1840f5804d0392 0xa42d7812717be 0x23640198023015a 0xb7a093c029009a) (w 0x6ec63a8c2d094e 0x7240ff8e1f009a 0x18401485af03d6 0x49c0198023015a)) (q (w 0x31d44a682de83db 0x1f7c094889483e7 0x372c0948ba484f3 0x16bc0f581ed04f2) (w 0x8c05680610052 0x72409382370066 0x724093823719ce 0x7cc3e8412780c2))) (q (q (w 0xa4026879309aa 0xcc5ef8237023a 0x7cc44341ed8392 0xa4019804d09aa) (w 0x8c0f681290f3e 0xcc5ef8237023a 0x2aec44541ed8392 0x184019802303da)) (q (w 0x116c31788f283db 0xe5438287450a46 0x245c44587d5077a 0x49c2d7891f1a4e) (w 0x8c03080ad1c3e 0x7ce0f680290066 0x16c2151c62f024d 0x1c1474f87532002))))))) (q (q (q (q (q (q (w 0x1fcc2fc83951d7e 0x90c53d83bd0142 0x233441f88f50366 0x3b3c3d488f91202) (w 0x16bc0ff82a3102a 0x1840568e1f0392 0x7b401480330046 0xf5c18042ab83e6)) (q (w 0x1c0c38286f10d9a 0x6cc81583bd072a 0x3340b442cd851a 0xef41ca87050d9a) (w 0xa3416680952056 0x2540108a30819b 0x70c066881f126e 0x13415580cb04a6))) (q (q (w 0x72409385af03fe 0x8c03080ad1c3e 0x860f680290066 0x28c1de81971679) (w 0x32e2d7881f126e 0x3c6c1ca83bd2055 0x148c3a386db0e0e 0x84065828d08b6)) (q (w 0x49c2d781ff009a 0x1840568e1f0392 0x7b401480330046 0xe5426a86fa8043) (w 0x116c29187470e0e 0x18bc48040cb851a 0x3f3c48040cd877a 0x27543a987810c5e)))) (q (q (q (w 0x32c06683950e0a 0x49c2d781ff051a 0x8c03080ad1c3e 0x7cc0f680290066) (w 0x3360e48021046e 0x1ecc31784d511f1 0x49c0108237019a 0x1f42010c1f30392)) (q (w 0x8dc06580cd8c5e 0x843ed81f303da 0x387c0e481270b5e 0xcc0118061015a) (w 0x28c06640cb8052 0x1f6c06587bf0366 0x49c2d781ff0042 0x860f680290392))) (q (q (w 0x202c1518ad7110d 0xa40118e1f0b5e 0x1f1c056806103e6 0x18601980211122) (w 0x8dc3cf84d501d9 0x49c0f9802100c2 0x2f42010c0330392 0x82030c8d903d2)) (q (w 0x32e01988870c66 0xcc01084d70911 0x336019879f0196 0x3054076c1d300c1) (w 0xcc056804d15fe 0x222a093c0cd0052 0x334093824f091a 0x32e01080330196))))) (q (q (q (q (w 0x19441c9826d0be5 0x23646e6862306a2 0xaec164862d0756 0x72066c341084e) (w 0x387c5ef80cd01da 0x84065824f046e 0xcc0118029015a 0xd7c21340ed809a)) (q (w 0x33400e80ed068e 0x93c11b8e1f17be 0x2b402680290046 0x32e06580210066) (w 0x39ea066c62d0041 0x3734030866d08fe 0xa406680ad009a 0x3b63198ce680c3))) (q (q (w 0x33403080cb0042 0x2b401981168043 0x8601480210852 0xae4153862d0695) (w 0x10a412484270066 0x84014804d135e 0x58c01b8f9a80c3 0xc042d88d26815b)) (q (w 0x1b5c36986f10e9a 0x14e47cd809103ca 0x18e454a80ad031a 0x161c51e86510be6) (w 0x16bc75886a50d42 0x64c11981ff0626 0xd2c16182c500c2 0x318420181e11992)))) (q (q (q (w 0x109c0148e7f0066 0x26bc214824d0492 0xe72030c021009a 0x349c3d68135012a) (w 0x3ee45b040ad9116 0x2df2065cb27012a 0xc04066cf6509c6 0x32c0f286d70de2)) (q (w 0x16bc0198a95015a 0x10a40ff84270626 0x22c030845701da 0x934019802318c2) (w 0x92473f81930466 0x26bc21380290852 0x43e2030c04d0042 0x109c014806100e6))) (q (q (w 0x186010804d135e 0x7446c83ff0161 0x109c03083430c82 0x84014804d135e) (w 0x18cc5be8ae4803b 0x1e7c09a872d1a72 0x1dac09a8ac080c3 0x16bc54a803300c2)) (q (w 0xd4420382cf0626 0x74c16e4061880a 0x742038061182e 0x7fc12682490466) (w 0x844d784270852 0x8c4e68029009a 0xee407c401d8066 0x41c2c04021a14a)))))) (q (q (q (q (q (w 0x164c50983670206 0xac418040298006 0x1b5435e82871dda 0x1602026c6d70de2) (w 0x197400040618b26 0x22e2c989d280e7 0x2c627385bf00e5 0x331a065c3511709)) (q (w 0x3bc464440ed868e 0x45e4cb8000820f 0x49e00780090006 0x3240ff88130b21) (w 0x6366ce8ebb01c2 0x7fc0c6830d0b21 0x3aec6ce80e10192 0x7fc37a86748193))) (q (q (w 0x6360d187ca81c3 0x1e4a0cbc7b11ae9 0x1efa0d1c7970416 0x68e0d18221041e) (w 0x233a0e4ce6b1271 0x209a0e9c8130146 0x13c400041e19c26 0x7b632a800083d3)) (q (w 0x20f9c6590001 0x199c000426d8ca2 0xa8e3368000850f 0x13e2155c4ef0001) (w 0x13dc00042b18c8e 0xb1627a80008577 0x2164c6530001 0xd9400042cd86c2)))) (q (q (q (w 0xbae567800085bb 0x2177cb170001 0x307400042f38b3e 0xc3e5d88000861b) (w 0x218fc9450001 0x2e8c000433798e6 0xd4e65680008697 0x21afc86f0001)) (q (w 0x2aac000436194fe 0xe16677800086cb 0x21c6cceb0001 0x34a4000439d998a) (w 0xf2e66180008773 0x21e6ccb90001 0x3a7400043d3943a 0xfb6648800087af))) (q (q (w 0x220dcdc70001 0x1454000447399be 0x1206774800088ff 0x2241cb6d0001) (w 0x3bac000416182c2 0x12265038000890b 0x2246cf770001 0x31b4000449f9fae)) (q (w 0x4160828000894b 0x2255cfd90001 0x1f1400044af9606 0x12d658580008963) (w 0x2132c2650001 0x29400044b7944a 0x24e0498000814b 0x225cc6470001))))) (q (q (q (q (w 0xd5400044c38cd2 0x3ce079800086ab 0x217dc2fb0001 0x3540004137826e) (w 0xe6e1cd800081ab 0x2266ccb30001 0xda400043a38746 0x1346589800086d3)) (q (w 0x21aec35d0001 0x21c400042cb8596 0x6176800089b3 0x36b2176cfeb0f45) (w 0x15cc52544dd8376 0x45c1b48287088a 0x1e346e6823b0466 0x18d416b82db134e))) (q (q (w 0x137420389cd080a 0x3d14203423b8c62 0x6ec11d4369879a 0xf360f48da88477) (w 0x18f226ec017024d 0x2fcc4ba42fd85fa 0x1ff4103882089bf 0xc5e708831689cb)) (q (w 0x41a2275cf8f1995 0x17c3cf44ed8896 0x8642ce87ea89df 0x13d62c9888a89e3) (w 0x10a2278c7c709e2 0xa8227bd0af1996 0x1e7c10e888b0b46 0x7fc442888f09ee)))) (q (q (q (w 0x13bc44542a189e2 0x223c10f821b09df 0x80c277421b910a 0x13be442888f040e) (w 0x220427782a11015 0x30a2150c4f10436 0x22047318ccb12aa 0x7fc10882271016)) (q (w 0x1fac2d3888b09e2 0x2ac0e744f98542 0x1ec70841cf873e 0xdaa0fac1f501b2) (w 0x73c5fb81f5014e 0x223c44285a900aa 0x2160428a9a839f 0x10a41ed8ccb1c82))) (q (q (w 0x1540e78fb31102 0x16a42d384f90f3e 0x223c27882a10fd6 0x2120e7c1ff110a) (w 0x13ac6658e4102fa 0x3ecc440842907b6 0x223c02f81cf03fe 0xb0458c4085910a)) (q (w 0x384414981870d46 0x7d403d8bf70396 0x5f627b80df01b2 0x5f405380ab062d) (w 0x409481a857082fb 0x5f4025805317ee 0x14e0e781ff010a 0x13bc44084f71015))))))))) (q (q (q (q (q (q (q (q (w 0x7fc02987eb0436 0x2162dc888a80a7 0x73c0ff87eb0432 0x39020bec0530f8e) (w 0x72e7318eef1ebe 0x22041128e4f1115 0x14c3e381cf0396 0x834042417d82fa)) (q (w 0x14c3e3817d1016 0x16f2029c1cf03fe 0x8443e3888b10ae 0x2214447880b0412) (w 0x14c3cf81cf03fe 0x1f1c4e08cca82fb 0x398c2dc888b0446 0x14c3cf81cf03fe))) (q (q (w 0x89c042417d82fa 0x73c0ff817d1102 0x2120bec0530f3e 0x1e7c0be87eb043a) (w 0x14e0ff81cf00a6 0x20ba042c1ff0855 0x10a20bec0a70156 0x7fc2dc41cb83fe)) (q (w 0x139c0f641cf8b2a 0x3ce12180f283eb 0x27541a88c750d61 0xbdc38680252022) (w 0x86e1c788bd0db2 0x31d41808095101d 0x1d9c2fe900d051a 0x22fc41a86dd0cfa)))) (q (q (q (w 0xbb41d886c312c6 0x1d5c3a783b70776 0x86c29e8fb708da 0x86e1c785af05ca) (w 0x209c09a8fed1f49 0x24f434d88b318ea 0x1a8432f821b0f76 0x41bc17880c50b5e)) (q (w 0xc4c19f833d065a 0x9dc13e838f0c76 0x16742c3862704fe 0xe5a10dc47d0b26) (w 0x1f8c1a88a3f1ef2 0x1c1c3a284a3004a 0x125c72687650ec6 0xfac32285f50926))) (q (q (w 0x89e480845b071e 0x3b9c113801d202d 0x9f448f887d126e 0x18bc1c7802304ee) (w 0x89e313862d0c62 0xeac32f846d2021 0x255468381ff0d42 0xe3c0118627003a)) (q (w 0x1d8474285dc8487 0x941a883910e06 0x23cc693891708b6 0x25ea149c38f0db2) (w 0x2312150c3b71d0a 0x4bc04f83030c3e 0x1d741d883971f62 0x1d3423686c30e0e))))) (q (q (q (q (w 0x1a847db865f0eae 0x22d441a900d008e 0x941a882a1117e 0x14f42ce858705ca) (w 0x189c31885af051a 0x4344236404788b6 0x4be86f8ec9013f 0x230c1db821f013d)) (q (w 0xa4c09780470ff6 0x18b411382430b5e 0x8c10d862f0c62 0x161c313830f071e) (w 0x9fc4fa85930b3a 0x29f45508ed2808f 0x6fc6ab826905ea 0x41bc20380c518ea))) (q (q (w 0x11cc2d78313067e 0x1914317863106a2 0x18b408e80ff21c6 0x7a4757848506da) (w 0xe3c4fa8dc5008e 0x189c13f827704fa 0x11e2cc85930b3a 0x3241468a991d7d)) (q (w 0x237c4aa88691026 0x5d43188ca50326 0xbac08e85730c5a 0xe3c7578a4b070a) (w 0x1674313830f04fe 0x111421f85990b26 0x11c21d8017087a 0x2a64064846c813f)))) (q (q (q (w 0x197c818801d194a 0x235c04f802318ee 0x11c21e843b11de 0xe3c2c3859d0b26) (w 0x189c20d86270d4a 0x1fb410f88a4808f 0x85c3e7409f9136 0x16a097c8b70fe2)) (q (w 0x8ec00e421b8b26 0x8ee12d8994844f 0x34009894b11ad 0x207410387f88487) (w 0x15454d425b922a 0x165c13fc34708aa 0x3c00b808f0527 0x112c31286128543))) (q (q (w 0x1f2172c3471396 0x333c172825b0542 0xcc029804703fe 0x4272150c59d1d76) (w 0x23c15088190526 0x14c023825b05ca 0x167475d8ccf0066 0xa4e0ff8017001e)) (q (w 0xa861ea804b0321 0xbb61ed83e10021 0xa8439282f1884a 0xb8a150c50f0a2e) (w 0xa8422a827f00aa 0xa4c4098819213a 0x333c172834704b6 0xcc029804703fe)))))) (q (q (q (q (q (w 0x81c3b642a19d76 0x31f482a42e39092 0xb8c006804b04fe 0xa8403e82f1011e) (w 0xd1c1728053008e 0x3aec667825b0066 0x6212dc29303fe 0x96a13fc8490422)) (q (w 0xe1c008425b8b3a 0xa4e21584290582 0x367c7988bf3106d 0x5360a68cda8543) (w 0x22f2171c22506e1 0xb8e0c682e31cbe 0x2122172d09d1031 0xbc65f98cf91442))) (q (q (w 0xbde3fe821d0f69 0xdb408280ff0901 0x117487c40ff870a 0x31fc21384071ac6) (w 0x22644458d7d0756 0x14e44b5854b15be 0x197c1c6888500a6 0x3fc1b682dd07da)) (q (w 0x161c599878d111e 0x1e7a187c1e90b02 0x134c26a88950666 0x1ac27a8317911e) (w 0x20bc248888700e2 0xc3c1eb831f06be 0x16041758b3308aa 0xe340f4888505de)))) (q (q (q (w 0x1e3407f836d05ba 0x2dc456f42ef911e 0x32fc44a430f83d2 0x2cec0f1862f0daa) (w 0x15cc24285f31122 0x14c132889909da 0xd4c29c811d0cbe 0xfb4442831f061e)) (q (w 0xf4540880b0326 0x16040df83cb028e 0x7a429b888f01fe 0x1d5c6188eae807b) (w 0xc3c44585b10b32 0xf2c40583d70a72 0x221402981bf0376 0x161c44780ff03d2))) (q (q (w 0xfc2f982ee865b 0x223c240847f15aa 0x117416542ef83d2 0xdb416e82ef105e) (w 0xcb2165c88f01fe 0xc5a165c2cb0326 0x1154443888b0966 0x11bc01a8353061e)) (q (w 0xf2c26c83d708d2 0x12ac2c0803d037e 0xdb41c680ff0596 0xf60f4888f110a) (w 0xf2165c1e91691 0x60e16581e90306 0x223c0c18ad118b1 0xf46e28887110a))))) (q (q (q (q (w 0x27d2165c03d1d06 0xc7c01e878d08ce 0x22140c1888f0596 0x60e3f48836807b) (w 0x23ca027c04f030d 0x8c467341879c42 0xbbe06085ae8597 0x17a18bc5951bfd)) (q (w 0x40e2196c9cd0116 0x2e466e82670816 0xcce080843d006e 0x1a0a19fc94b1091) (w 0x2a4264434793d6 0xdae61385b486a7 0xdc641090bb0f69 0xc1c2c2c90d45))) (q (q (w 0x13241cfc575070f 0x58c01b803f0777 0x1c9201bc09d0202 0x7a401b43eb84fe) (w 0x10f41d7815e806f 0xdaa1d7c9cd0202 0x149c29585bb03de 0x76446541ef806e)) (q (w 0x3b4c34d87cb1102 0x7fc38a894905c2 0xac42dc87471e2a 0x14842ba857b1c9e) (w 0xdac29c85090d32 0x18dc26485af0c5e 0xebc05f803f027e 0x139c08e81ef0046)))) (q (q (q (w 0x2744e680370202 0xaa40809038817f 0xaa425841ef873e 0x7be21e839f03de) (w 0x3b9c174834f0ead 0x161c61689f70a7a 0x22f2154c0230b06 0x349c36c891b064a)) (q (w 0x252434882a91116 0x5d40b983510592 0x57c5a182330462 0x7e405f8101023a) (w 0x18dc2d7862f006e 0x1c04e839f0c66 0x57e1cf8c0703de 0x405a0b9c39f180d))) (q (q (w 0x8c808808708c6 0x2fc08e815f02e6 0xdc199839f013a 0xc5098366817f) (w 0xdc0f883ba82bf 0xfc81c4173817e 0x2fc0dd81b902e6 0xcca01fc0370202)) (q (w 0x57a05fc03703e2 0x7e40dd81738aee 0x7fc01b8101017e 0x4201bc09d007e) (w 0xfe4e690ad1a82 0x161205fc0b906c5 0x40601b84a7035e 0x339c036808101b1))))))) (q (q (q (q (q (q (w 0x4c4b58553047e 0x25ac04081d1139a 0x58c009816f02f2 0xcc0038159047e) (w 0x2d12040c9cd0202 0xcc003815902ee 0x64403f82ec81b3 0x1c0ac823f01b2)) (q (w 0x1fe4e680810066 0x2d1206cc5b719cd 0x1c0ac807f02da 0x73406c407f8066) (w 0x394421282c30322 0x339a06cc23f07c2 0x404040823f0b76 0x58e019800702b2))) (q (q (w 0x58a0b6c9cd056d 0x20403f80d9007e 0xcc00381590202 0x1fe1f08772807f) (w 0xfc5a2895505d9 0xcc0038159047e 0x152c6ef403f939a 0x273422a4081939a)) (q (w 0x4064e6896a81b3 0x15720b1c9cd15bd 0x273400a416f939a 0x464e68010802b) (w 0x152a005c9cd0015 0x27345ff4177939a 0x6464e6833682f3 0x16a20e6c9cd0695)))) (q (q (q (w 0x27342af41ef939a 0x8fe4e6879c83e3 0xee20aec9cd02b9 0x273454e42a9939a) (w 0xade4e68cd28563 0x325a161c9cd1ac5 0x273475742e1939a 0xcde4e684808667)) (q (w 0x2f4a1a5c9cd1d95 0x2734568434f939a 0xdae4e68fd286c7 0x3a1a1cfc9cd137d) (w 0x273484643af939a 0xeee4e689108773 0x39f2075c9cd01d5 0x27346d0440b939a))) (q (q (w 0x17e4e6805e8837 0x2772212c9cd20dd 0x27341ea4445939a 0xd564e6835487ab) (w 0xaa1cdc9cd0735 0x27341c5402b939a 0x11564e689bc8717 0x1302231c9cd134d)) (q (w 0x27340004467939a 0x3ce4e680f28003 0xa4a176c9cd05d9 0x273407f4293939a) (w 0xc3e4e6830e81ff 0x4042204c1290811 0xe040014469844e 0x11fe32f81ec88fb))))) (q (q (q (q (w 0x11f623e86f51b69 0x10a423e82c10855 0x18dc3188ce68583 0x247c67a8e9a88fb) (w 0x9941a8865f0d7e 0x48c00181e907da 0x11f412483350faa 0x246c31a89170f1e)) (q (w 0x11a440c82c10c62 0x404400e80331116 0x11a636c8bae8583 0x12b40b3837502d1) (w 0x11f632f8a7086eb 0x206431886371ab1 0xcdc56288d08903 0x64c466809d1106))) (q (q (w 0x79c0f285e3023a 0x10c437986c10e66 0x2372242c4350866 0x274441828d0c66) (w 0xc040c9903f119a 0xb4c44e8407090a 0xb3e24282ff059e 0xb4e46881351c31)) (q (w 0xbfe0f781ab03a9 0x2d3c1188bfd1c31 0xed407688b48603 0x20443d283010f9a) (w 0x12fc2f180910132 0x1d1439983ab0866 0x219c14685df0ec6 0x18b446e8431086e)))) (q (q (q (w 0x3b431788cc81db 0x1c1c00183510722 0x219c14685df0eca 0x10c431688dd0c62) (w 0x10c454240ed886e 0x17c3e64301886e 0x84c10587a511aa 0x2622105c42f041e)) (q (w 0x1d94361870720a6 0x10dc218828d172e 0x83e07688e5063a 0x18f41438b090721) (w 0x2624001861906a2 0x23b436187070ede 0xc0410787650eba 0x3b4472831d051a))) (q (q (w 0x3e3446a420f91c2 0x239426b84d30f4a 0x82c167448581da 0xc7424288110146) (w 0x233447080ed11ca 0x22d410788dd0c66 0xd8c2dc420b90ce 0x23543d2824f1ed2)) (q (w 0x204425f84d30132 0x10bc21984310bc6 0x83e26988d48133 0x2374049824f8b26) (w 0x264397875f0602 0x1342049c0ed11ca 0x474476897d0a72 0xfb41cb82650cbe)))))) (q (q (q (q (q (w 0x1c1c001835103d2 0x1e3414683010eca 0x24c466863311ba 0x239421b8431003a) (w 0xfcc105886701da 0x1f3406e88d48127 0x103c29c853d1022 0x10d4218851f05a6)) (q (w 0x18dc049409991a2 0x2e5c515809881bb 0x5ec268409991da 0xc18781e91df6) (w 0x24c060838f085e 0x233407688e5041e 0x2620bdc3f301ba 0x10dc218824f00b6))) (q (q (w 0x233446e80ed11ca 0x24a04cc17b01ba 0xa049c0990c6a 0x24c4418327059a) (w 0x165c0bc409391c2 0x75c79888368133 0x111c0b640dd8342 0x5ee1958de081db)) (q (w 0xdda0d0c1bb10ed 0x20c3df41d782a6 0x1e8c104880e8107 0x1f3a0d1c1a30f96) (w 0x90a105c8131cb2 0xc241c9420f802e 0xac2127c6bd0487 0x40c238826900ea)))) (q (q (q (w 0x7a419b8b210a6e 0x246a03aca190006 0xb3e2c385931f6e 0xb4e00182cd2149) (w 0x80c48d805f0f6d 0x1ffc4118db3040e 0xef41068d7c8407 0x15541b189411236)) (q (w 0x246a180c5870a72 0x208c101820d0b2a 0xfce4ac8680864f 0x246a217c4dd2149) (w 0x208c1018213062e 0xcce09e83328863 0x1022115c22b1e59 0xebc2dc4433851a))) (q (q (w 0x24c16a44358b76 0x16049800485ab 0x163221bc0930d6d 0x24c22144858126) (w 0x125e049871e8887 0x1aba260c0930e45 0x24c64f44dd8126 0xa3e049828e89d7)) (q (w 0x3d9a277c0931d3d 0x24c80044f18126 0x67e049819e89eb 0xaba077c09301dd) (w 0x24c1bd42af8126 0xefe04983be86f7 0x1d52049c09306e9 0x11742034375885e))))) (q (q (q (q (w 0x10bc689875509ef 0xdd46ea84f689f3 0x13fe6ea833686eb 0x92461190450955) (w 0x40448d84d50f6e 0xf5c26c88e70746 0x14dc01a8ae111fa 0xa8c691450183d2)) (q (w 0x16c42c381910d46 0x14e40f488e70b5a 0x246a281c37507ae 0x1b4c3a68503061e) (w 0x239c28087df18de 0xdd41eb8033112a 0xf5c473830e8a03 0x11f44a0450386ea))) (q (q (w 0x16c42c381910d46 0x258c3a685031236 0x78c3ef86d50da6 0x14e4280811d028e) (w 0x239c3ff83d70406 0x64c1ba8033112a 0x208a101c1b103ba 0x2af2101c2030376)) (q (w 0x1c1c5ab447d82a6 0x140632f875703e6 0xc9c1de83010b62 0x1f7c411891b1282) (w 0x161c17083630102 0x14e408e814702a6 0x161419b85811666 0x2410181e907ae)))) (q (q (q (w 0x239c019889506ea 0x268402e81e28407 0x1c5436d86cf06f6 0x1f7c2d88a7d0eae) (w 0x51c2c38081112a 0x1604599811d02ae 0x239c42a8925066e 0xf5c29c842f03d2)) (q (w 0x16c2040c21303ba 0x1b2c3a68167038e 0x254c63786d50da6 0xb8610983b50246) (w 0xc0616681570751 0xcac198838d124d 0x6f4034878d0b5e 0xac43db83b90966))) (q (q (w 0x115c23884d50b32 0x404570853711fa 0xb843ef82f5028e 0x2040c981b10ffe) (w 0x231c47381dd0426 0x14e426c891b0406 0x2b54180889507ae 0x684411406983d2)) (q (w 0x13e4034c4d900d2 0x6861b485ae8103 0x14b422b81498292 0x208c21881590202) (w 0x129c25a88fd0102 0x2ccc08e845d0936 0x375427f87550b0a 0x80c46388e700d2)))))))) (q (q (q (q (q (q (w 0x23f2034c42f03d2 0xf5c1af84570292 0x126c1b1839f0a5a 0x81447385850b02) (w 0x7a403483170ffe 0x93a040c203118e 0x1b542a8889514fa 0x78c1eb83a302ae)) (q (w 0x81404081931baa 0xc5c3ff8203118e 0x20608e81e900d2 0x208c0a98d1300c1) (w 0x20603481e90102 0x1a4040830f09a1 0x77403e406991ce 0xfe007803e80fb))) (q (q (w 0x29b203ec07d05c9 0x15b439040818066 0x37601980dc8293 0x2b5a0dec0331659) (w 0x9dc02b42038a7e 0xb6007802c80af 0x81625385930b05 0x2f7c0f58e0f1859)) (q (w 0x124425b8d2105c3 0x16142858d2f1a5a 0xb9601185830b3a 0x206217acd2f0991) (w 0x1a32056c5af015a 0xba42648af1091e 0x4d441342e99f6e 0x149434689f70a7a)))) (q (q (q (w 0x8c22b8d2d0a3e 0xba43a689e90992 0xbd405680250592 0x18dc00381e90046) (w 0x160c2c384e70c5e 0xdc4a6809d0c66 0x333a174c4a70b0a 0x160c17483018b3a)) (q (w 0x129c2c28037129a 0xba625385830b26 0x28fc5578a5d1b99 0x8c12a80250592) (w 0x95412482e084ab 0x8c2c282ab05ca 0x16742c982eb08f2 0x348403e42558b06))) (q (q (w 0x167425b825503fe 0x11e469684910b26 0xaac17a894d06a6 0x16142c18633006e) (w 0x1c174862f05d6 0x16bc04e84a7001e 0x164c18042558c6e 0x2a405c84a70b06)) (q (w 0x129c17542e184aa 0x2a4317802085cb 0x290a010c20504aa 0x25240488135019a) (w 0x18cc0568981192a 0x18dc2d7801d0c5e 0xb8412a80b90152 0xb9404e8023040a))))) (q (q (q (q (w 0x5cc23940218042 0x840df809d001e 0x1602010c6330f1a 0x12c61140a983d2) (w 0x33611a84548173 0x22844068fcb0f91 0x35c02f8e1a82e7 0x30dc32f81f4840b)) (q (w 0x118c20341f592e6 0x16c211ac1a5176a 0x27a43a985211c7a 0x12212ac70d0e26) (w 0x65a024c48701a2 0x7fc4aa8d4100fe 0x2032068c5ad1ae2 0x5620cbc89b0426))) (q (q (w 0xb8650c8a4b0aa6 0x9ac03983ff1569 0x99e81c8267087a 0xb964e9859d13a1) (w 0x2d6a174c9d90841 0x203217ac3bd0246 0x8344134301a0e2 0x6c4079430f8fc6)) (q (w 0x7fc60a8d5881e7 0xc5e10685ad1ae2 0x161407f807104d5 0x69c84983a11e66) (w 0xc9e51081e90066 0x37f45f98a210535 0xc5c10c81ff0537 0xeec81883268657)))) (q (q (q (w 0xc5c01981ff0656 0x7fc14d807c862f 0x424a14dc2190b5a 0xd6454343278166) (w 0x2fc193832b8032 0xc9e11181ff1b3e 0x8346fb81b1066d 0xcc618b829b064e)) (q (w 0x1a0c3c587070485 0x18cc49a42438bee 0xef431788230486 0xcc408e803300a6) (w 0xc3c10681e10b5a 0x90e18b829b064e 0x10a46b890ad1c69 0x16b40ff829ba13a))) (q (q (w 0xcaa187c243041a 0x7fc6fe8d9f017e 0x70444f87ec817f 0x2cc5f9842303f2) (w 0x88c0ff830f017e 0x42e2059c2430432 0x7fc6ec90af1ec6 0xd2c86388a8817f)) (q (w 0x376405f8e27215a 0x90c21181ff0486 0x255473390b6817f 0x37f40598e271b4e) (w 0x7fc1118243017e 0x7fc10682430536 0xe040f940b38b5a 0x2cc1e440bf8712)))))) (q (q (q (w 0x113c3ea40b38b5a 0x7ce6cf84de8383 0x53403283d10059 0x69c73181f703f2) (w 0x2122016c0b303fe 0xfc46798d931602 0xbc43d6406597e6 0x7fc01687f7042a)) (q (w 0x3fa016c0b30382 0x7fc510814d84d6 0x88e0ff8bf30066 0x359c55e8ab51c95) (w 0x33cc121c2670376 0xb40ff822317e6 0x119a111c1ff19f2 0x1fc2133c02d03fe))) (q (w 0x70413387a7042a 0x11ca111c2230166 0x367c019843f087a 0x153c1c5426783fe) (w 0x7fc11182670b76 0x223805a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121523315909525698),(1,178),(2,1805962143481282566),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(14,14362878139),(16,1695883),(17,14362787926),(18,1458263),(20,15101018294),(21,7121285483449277431961),(22,8265109725055307415585),(25,1581239),(27,14161666199),(28,15237960912789815353375),(30,14429896758),(31,869281600038428811),(32,6862909458781305970822),(34,8265006138415116664865),(35,16174653495),(36,145138823274502),(38,86743637538542289527496718),(39,55616823422429918951276679),(41,12214255649),(43,524948239032007570891998462097),(45,2040028),(47,123708078497937),(48,15101214874),(50,67707778840632030810742880),(51,115460466229386),(52,131955825270896),(57,15168323762),(58,15503909014),(60,123158389465167),(62,1008893188419813409),(63,1085473624411078809),(64,869296994677686418),(65,871584749322576817869876887582),(66,12953452577),(67,2039994),(69,1843395),(70,9150422813657874776121),(73,3122240456195116056904715727660354541403062278),(76,1121513418895458498),(78,1695927),(79,8265006138415385100321),(82,16174768309),(84,14765711514),(86,39881505382408466216133134021791768608),(88,11946188883),(89,968380032958079009),(90,12483526684),(91,1035928528602734689),(92,61964938354003734032400519),(93,16107610291),(95,14094377141),(96,118210050777247),(98,1008911880117420065),(99,963870386419859607),(100,105563720744993),(101,1950157048633409558),(102,123708078547097),(103,195611150781995882031524077590),(104,72844901786648922114760737),(105,7626800098753644282063944331755574),(106,124259243876499),(107,1008923976758403161),(108,116561924391106),(110,824246153520488512),(112,67706303038051334840655903),(113,5903674256201889136746),(114,708186330525489717430808944659),(115,100617193595030),(116,16712073397),(117,123708078530713),(118,1013428127416950929),(119,34456525915544701768908806),(121,106115422724241),(122,130869466852459754039705608),(124,12483428368),(125,954879131560116373),(126,67707963330589666195898401),(127,124259243868342),(128,977399330331181209),(130,15167873171),(131,26296165943667166837727246),(134,1532085),(136,14362001441),(138,4543789635498434097596882393235481),(139,873801144060690566),(140,720663361822531690),(143,557138306314228841378277933192),(144,12987503189936136970272),(147,13020651667),(149,9150449851754554531870),(151,878307490923741217),(152,9150449853955188408377),(155,837743755846754393),(156,9150666030035837517881),(157,824246153520562329),(164,7084391982655930638369),(165,1013429227600052344),(166,7932937721291155259526),(167,74962256181109477985755193),(173,554652149332885408491537424398),(174,98968060395688),(175,120958762795154),(176,16376094867),(177,1013429227600052418),(178,64986551913254707258335368),(181,41210936217151951820151936521968410656),(182,1013428126678753425),(183,1013429226861772953),(185,5801279234161443785724697627803695),(187,1121515618656944322),(188,1121517267186155714),(189,6457139642003507781767),(190,6715330995445109481526),(191,968389930576674995),(193,58034195383254618657792033),(194,123709487783969),(195,8265105228602035347534),(197,36574175471421784959868953),(198,1008911879848075288),(199,7969808679346279465096),(200,136903762043074),(203,7084387480703087362081),(207,17530678889124769464139782),(208,873801142382936110),(209,864778000075456545),(217,463020706561940834398324834318),(222,74960558977053760920043654),(224,118207701319704),(226,66495384587222947348234278),(228,1117024664419123305),(229,12953518113),(230,136905372623048),(231,15100780577),(233,927848736225615887),(235,968387730009702535),(236,849263441162063704976221536281),(240,9150296712870456139806),(244,1761491),(245,5030631862445970836595770831593519),(246,16376414418),(247,121509458231453),(248,1121515617918664857),(249,67707778719034290981707872),(250,7627032830268672708767972214890575),(257,31133418915283602346598425),(258,64684689523832513557774425),(261,878307491057958945),(263,1008913531800895521),(269,2040033),(273,7932969248688442638369),(275,106115422871711),(276,67706967156870089911959585),(277,788217356501598353),(279,15100797085),(282,869297543158423709),(285,1008905832937685025),(287,7933018794883762348185),(289,557138004562510883025924997254),(291,1974318),(295,231450956193814),(296,103366957998188231465033759),(298,97021979058146242017361942),(301,1085490670330953761),(304,864778550032515136),(305,194621209395299),(306,16711958738),(308,873796743799586950),(309,124804368777350),(310,16443531443),(311,14905419600110310195234),(312,873791246241448070),(313,873793445264703622),(314,873797843311214726),(316,8855256894083166822423),(317,15827851404130195791904),(319,67705232996282978609143839),(320,8855473096552094556231),(321,7195099482442398113937),(322,846820507706706249576388157522),(323,2040053),(327,255045873156951779398740230154),(328,10846928735012546469894),(329,869289296821133451),(330,1035946125621125267),(331,12550856782),(332,14832697538),(334,1802421),(335,824254950284402785),(336,64986847074673984699244608),(337,2007253),(338,846820506821127387566534443087),(339,1035927981531660455),(340,112163609395354),(341,1745107),(342,12550840499),(343,8782530966035846037480816169443342),(344,115462278545602),(345,14765670539),(346,1966261),(347,115462144278682),(349,1728659),(350,1008911879848984609),(351,54408192786752015330115617),(352,123158255755360),(353,58640023505268317957251218),(354,14430134419),(356,16443400371),(357,8855446074957619257497),(358,12550856883),(359,106394327558604793578184736),(361,16107626608),(362,264949393471234821048244518918),(366,12550824083),(367,95669055742090),(368,68010010331576579684188294),(369,1008911880117485601),(370,13087752350),(372,36574286084320138245832736),(373,14430060698),(374,869296444452053131),(375,118210050646062),(377,1843413),(378,36572035410388216220696601),(379,702640713821331489),(381,16711876777),(382,61146921975065661993044060364001869858),(383,7379571415782998048915),(384,6862900449929494741025),(386,113262248255635),(387,842269348257276049),(388,51),(390,15168364757),(399,14497276102),(401,1523813),(402,279794095989347741577211330592),(406,15100747921),(409,8154429269961918849171),(411,14429667478),(412,2398328957002448101393),(415,67706930159792552986853409),(418,8597218685024632193230),(419,1544801199621603384),(420,968380033428308121),(421,98967590625448),(422,1116998822540869784),(423,1013429227600077003),(426,136903694647468),(427,557138004341023851702978617377),(430,118211795427478),(432,213),(433,1013431426757615810),(434,14765236371),(435,837769598330101906),(437,1085466478256726161),(438,15168364722),(440,86444025922149901821804566),(441,4543710409148386094868209466605594),(443,932332544376094855),(444,7932964726946336424000),(445,29233222134314316329594321042099601097795785900042),(447,71636418373601597629653014),(449,1013406134097363089),(450,14765678771),(451,1802451),(454,15168364725),(460,9003096596440562221194),(461,9187473961886441554104),(462,136904365793461),(463,123709890822338),(464,87971601817735),(466,968374535870177414),(471,8302030247998388715677),(476,544757093270150541326724358158),(479,1072086299564918101250582765585),(481,111611974221965),(485,8338770594511855861814),(486,118211325673610),(487,6420237132911327920264),(489,16711958706),(490,869296444452053127),(491,14497276039),(492,103367622153040725921095702),(495,123709823836313),(499,113643491678320666228826199),(501,67705675727151245697269793),(502,16376414423),(505,1400686012351053880),(512,120960105144491),(516,11437526309087280939033),(517,1121520015294079133),(518,127006076182625),(519,12618117929805699014681),(523,247606446115881701997610811420),(525,1013428127350145184),(530,98967926169768),(537,93696215596118192817561625),(538,1013428126678778013),(539,1823976541990764550),(545,1805998431794724936),(546,547231159739103878495264227476),(548,1117026864114180248),(551,123709487775768),(553,326709291443578763060133405436107263696928),(554,123708078555289),(558,14429806731),(559,788217356300263559),(560,12027736546106405347334),(561,106114885968032),(564,51512615428902368443526764086327394335),(565,87421711753366),(566,36574286124867380379582496),(569,1017928976990388370),(570,123709554950301),(571,1008911880251703329),(573,1035945575865442438),(574,8302003213202726535303),(575,15168323701),(576,123157047656478),(577,15168135349),(578,3689767695691845009436),(580,16711876792),(582,15168102581),(587,1824012830304206920),(591,118208171524235),(593,12618009843414642122777),(594,15168102547),(596,113263389532298),(597,14765711562),(599,127243907094936548807204902),(600,873801142382968966),(603,16712007896),(604,115),(605,711654513233231905),(608,1837523629186318408),(609,136904366006482),(614,12550840490),(616,14497276054),(620,14429577351),(621,8117513250619136376978),(622,1769933346462318598),(626,711654510145839137),(628,1522279351851835410),(629,15089702383366206349318),(630,1117015867454496920),(631,15089589791726120427526),(632,14942074387581001416719),(634,15052993577442286829597),(635,118210050605195),(640,13024347136285880016918),(674,1695790),(693,8486430102296889712670),(700,113813212414094),(703,1013425378637856907),(727,1425454),(736,100616656593031),(753,12322780866295170981919),(760,131956832059439),(806,222109201236019),(851,1117022464725639347),(861,15089887040847405711394),(862,3449143),(864,3514655),(865,3547439),(866,3318025),(867,11142342363015744405542),(869,3449113),(870,3514649),(873,3383583),(876,9150593972441799458873),(877,3547423),(888,3481903),(894,1013412731167154326),(895,1400672816600907808),(899,3547447),(901,837753101695328313),(906,3547457),(914,711649014735487006),(916,1843233),(918,14508844018487257410486286),(920,3481935),(921,3514703),(926,160950038534037874867708354574),(928,3449175),(930,3514711),(936,7158178958401818673286),(937,3514721),(938,1080944184179867760),(940,23878683279857277890461727),(943,3449191),(944,3481959),(950,702641815480746012),(952,1843289),(955,1116972981198831736),(956,1801504180029521972),(959,80273610948714),(963,14094147738),(966,1884387),(967,1859759),(968,299616552525263421529146122272),(1025,9150404801458388541468),(1028,1121528809910419486),(1051,864771402066083904),(1060,1008886590141939808),(1061,16926990841650492131713038),(1071,7896026202252887867535),(1078,34155069282443334821085215),(1082,116009685147786),(1108,837768498281513018),(1117,13825958035),(1132,102816284000428),(1133,126456320942227),(1155,13557522589),(1156,65289410679054060817121415),(1158,66495384582719346110054425),(1188,1080969473349263407),(1191,120959836577951),(1195,9150621011627119288416),(1197,113262180835425),(1198,36572404367797585294180384),(1201,3449209),(1202,299615645461891771489036132384),(1206,3383599),(1209,13872496542763753201752),(1213,36573843430029008950460454),(1220,11142297321521979711530),(1221,34156139369243293977493518),(1222,11806425149669892284448),(1226,1008911880251637793),(1228,1013406134097330321),(1230,11437526296992653131814),(1231,14508844018487257410519054),(1238,19647258394216945615552526),(1240,968361891486441614),(1241,968361891486449817),(1245,4464548965583463874585),(1248,120959232483488),(1250,13893214362),(1251,1843360),(1253,16712081601),(1257,1802435),(1258,3383607),(1259,36574286156372784414244886),(1261,11843201539279130247199),(1263,1544765462205054998),(1266,2810143),(1267,26599578080260235488083990),(1268,3383639),(1270,2547999),(1275,9150593984536427307062),(1277,932347937941610635),(1278,12550750347),(1282,842261101920067731),(1287,102815008735374),(1291,842269348257251467),(1292,14430003350),(1296,118208238706835),(1308,19647110820264355939139598),(1311,116560246309013),(1313,14508844000472858901004302),(1318,3481969),(1321,11806208971939372072977),(1324,968376734893449369),(1325,972895731307823254),(1327,1035929631336022183),(1328,118761685803158),(1337,131957301805227),(1338,1116998267818156087),(1339,19647258394225192691040270),(1340,1008893738108371040),(1344,120960373448863),(1345,13872496542762075086873),(1349,11437274089914821189654),(1353,8486466157489234174016),(1356,1116999922856960055),(1361,19647258430258388293386262),(1362,869291496448450713),(1363,958557),(1368,1802349),(1379,1040449725516931207),(1386,118211594215559),(1388,113813010833543),(1390,1103501219409182857),(1392,968389382498336903),(1396,1116998273120706712),(1411,9150598488137598763160),(1416,1013397337668722827),(1418,100949106358957323512569887),(1421,12986944727638752886809),(1422,1999073),(1424,118211594494102),(1425,19647110851799450076315670),(1426,6715263390866586460175),(1429,26599578134303431016529942),(1433,14094540954),(1436,123709823656081),(1437,120960373604556),(1438,16926990841650492131688462),(1439,14765629643),(1441,12550815903),(1442,106115221397657),(1446,1040449725517127830),(1453,16926990841650492131721238),(1456,26599578080272879938953242),(1460,5903665248452677296264),(1465,55616491349509745386070151),(1477,1585386372356341792),(1480,10551929453568162258970),(1495,11437373169657520209951),(1497,36573843362462369485094944),(1499,806232304901111955),(1501,614086269569752754112901161119),(1504,1745050),(1507,23879015370781403396653070),(1508,1080977172481187894),(1509,123709823361169),(1514,120960373383315),(1519,963870386419859479),(1520,14765211731),(1523,12618009843415447429145),(1525,1292654047455281208),(1526,1855604000876593208),(1527,1544855626588028984),(1529,968361891486376071),(1533,1013428124329910414),(1541,118211594018951),(1544,64987511270063823201181838),(1545,11806353092076122865689),(1548,1080977172481572918),(1552,130305953980587),(1557,120960373604546),(1558,61056435924611024069853206),(1561,106665178562719),(1562,569517707961641409315949715604),(1563,12618036865563303231567),(1564,289712427268365146958739079202),(1569,12550815901),(1574,134156593627341),(1575,702645114417717281),(1583,505132735110880798464608911496),(1592,15906521293),(1594,12550750367),(1596,6715326495144419672203),(1599,1116998272919207993),(1601,64684246680382504472526987),(1604,10551929453568162258958),(1609,869297543158374545),(1617,122105197422654854925770786),(1618,115462278439071),(1620,12550750365),(1623,19647110820264355939172366),(1626,106115020095641),(1627,106114483224721),(1632,7637771781922016583734),(1638,87421443252359),(1639,1008893188419747873),(1644,932333094467477639),(1646,873796744135131270),(1648,8486470663288824971407),(1649,8486470663288824971398),(1650,44131105699797613446176793),(1651,131956429406352),(1657,968376734960574611),(1658,1697887849535651862),(1659,968361341193633816),(1660,87971601719435),(1678,963870386017198219),(1681,74961665925842512922214550),(1683,8486511180284925698087),(1689,927843787484307514),(1691,1080987069697228864),(1694,255042247670909137507758366745),(1695,12617969311018801094687),(1696,106115020071065),(1697,1008893185533534238),(1698,1080987069696950302),(1702,1080987069697146934),(1703,7600896314770914394139),(1706,26296202859679909463449614),(1708,1080977170870575134),(1709,127004197003294),(1716,87971601784979),(1720,1008893188151312417),(1721,1080977170870026257),(1722,810742502202261534),(1732,65289410570967669760229511),(1733,16375963786),(1735,1008885488482263073),(1739,837748703112208442),(1740,1008911880251326497),(1742,864778000343957537),(1746,1080977173152276544),(1748,115462546604170),(1754,1008905284121591904),(1756,123709487841433),(1757,13825949774),(1759,69521167673662056447795350),(1762,1974499),(1766,16376529068),(1768,55617118610871343442477204),(1771,113256811995153),(1775,65289927304997658451706002),(1777,788223404620783751),(1778,15101263905),(1779,1013431425616298014),(1781,111225640025577860217970735),(1782,810742502202245148),(1783,123709555220625),(1787,12483543070),(1788,2398324453952576544793),(1794,9150422813659485626426),(1803,1008911879848673313),(1807,1117015867252736089),(1820,102816485163155),(1825,15100805277),(1828,7600878300365559554063),(1831,123709823377553),(1832,106114214731921),(1838,68009161628214154310049856),(1841,106115221414045),(1846,12483493912),(1847,8486466127797655748697),(1853,1933537),(1856,16175038637),(1862,124806650757288),(1868,9150548930945954291766),(1869,13872496542763753201720),(1885,1008911880251736097),(1887,16926990787607296603275286),(1890,810742502202212376),(1891,98967590600810),(1895,8486430115490425069607),(1905,824246703410520199),(1907,9150620988537844391975),(1916,11806425149670160719904),(1917,65289927304997659861041304),(1922,783720353943920781),(1923,106114617442449),(1925,279794095952431733781381193750),(1933,86441110935733452277014553),(1936,123617129618052973334986786),(1937,932347937874485393),(1944,87421711687819),(1959,14362820694),(1960,58337496888945382551404692),(1961,15100780697),(1968,13872964974300141256760),(1970,8855473083357954695207),(1987,255039526444008785631066185753),(1992,11142189240628413808657),(1993,11806461178467179749408),(1998,10588822942266880737311),(2002,14508844000472858901004305),(2004,26296202859679909463449626),(2005,7416383835288028430476),(2007,131955220627553),(2008,108202661326189092844003375),(2011,12987052816778924843040),(2020,10551893420373096783894),(2036,23878683284360327426474001),(2049,11806208971939774726173),(2052,100616052662419),(2053,12483739702),(2054,12886425664),(2056,15033909344),(2059,16644522104),(2074,8117382631936224346265),(2077,1597626),(2078,1932165742687092768),(2080,8264983604474263158880),(2085,1080966171660509242),(2091,1080949678986092572),(2093,1080977172749623354),(2094,113257281831009),(2097,113813011087375),(2098,1396214294466838550),(2101,4665484102188652763256395961466894),(2111,106114684493969),(2116,10551974491763392094230),(2119,7084369463005371957271),(2122,9187577550176100221080),(2127,15436562534),(2130,16107651184),(2134,106114483200145),(2135,106114483216529),(2137,1892398),(2144,14497112150),(2145,616567892931419408538531381442),(2150,1085497817089851598),(2155,1099010814995218638),(2159,9150512907648506642489),(2160,8117436673482283974801),(2169,505132735110898818910633672840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90e0dd847d0485 0x7e4121807105d5 0xb41118cf30376 0x52c860402d83fe) (w 0x3c1a0a5c4470a36 0x8243d3422383fe 0x7fc21a42099026 0x12ec05981c10412)) (q (w 0x2cc160802d0446 0x3400b82e08447 0x742121c03302da 0x2122133c07b0526) (w 0x36d482082671c72 0x1332149c33b0682 0x36d4149800705be 0x404419d83410486))) (q (q (w 0x2cc0ff80850486 0x2ce2111c223005a 0x90e6f7854f1bce 0x90c10087f1073d) (w 0x2cc0e0802d00fa 0x153c6f742018446 0x90c1008b388487 0x806016822300fa)) (q (w 0x8240ff85a50835 0x35c425d80b30382 0x35c42dc802d0402 0xb60ff802d0402) (w 0xa0a059c1ff1b72 0xb20e0cd41215a 0x41fc01642019ca2 0x10940ae84028413)))) (q (q (q (w 0x51c5b942238676 0x9d40d682668487 0x88c1ed81130486 0xcec10081ff0382) (w 0xaa0d6c02d0412 0x6b40d4801506b6 0x82419d8201005a 0x59402a82fe8057)) (q (w 0x6bc0e841658226 0x90c0b2827500f6 0x3fa03dc3db0226 0xac03d8e8d0066) (w 0x8040ff802d0382 0x36d2015c2090676 0x32dc6f68d75040e 0x2cc01681ff1ca2))) (q (q (w 0x139448c402b8056 0xac1ed81ca80f7 0x2cc114802b805a 0x9fc4094113805a) (w 0x5960068013002e 0x51c1ea804f0015 0x4f401f83ea809f 0x2cc0158ccf005a)) (q (w 0x6bc0d583ea807f 0x296c06c41a9999e 0x4040c48051006a 0x6a40a3804f0112) (w 0xb40ff81d503b6 0x2cc0158165199e 0x51c6c440898226 0x3d4417641ab8aae))))) (q (q (q (q (w 0x14bc279842b07d6 0x6a422281890922 0x166c2ab81ab007e 0x333c01681ff03de) (w 0x224059802b02ca 0xcf40688db48113 0x14e434040d1999e 0xd0c068416592c6)) (q (w 0x2c00883ea81a3 0x44c06880848017 0xfa042c0b30056 0x333a01fc02d028e) (w 0xb4059802b168a 0x11bc01083ea81a3 0x214087853519ce 0x604059802b199e))) (q (q (w 0xfc016808901a2 0x6416285368057 0x50c4d88cd9098e 0x21626c80c2807f) (w 0x212410e85ab0ed9 0xfc29b823f058a 0x26c40368cd9098e 0x50c50c8db90692)) (q (w 0xfe0ff802d0056 0x2140dd878f01fd 0x26c40368033007e 0xac016834903fe) (w 0x7fc185842a807f 0xf54731811a810b 0x12aa027c009009e 0x21402780c3098a)))) (q (q (q (w 0xd7401f89c1053a 0x7fc4d8806d0286 0xfe016802b0692 0x5455283e11ba1) (w 0xd9c1b6404f81ee 0x324c857804f04d6 0xcc65a803f17e6 0x7fc4d8806d0286)) (q (w 0xae016802b0692 0x11aa016c553023d 0xac05580c502a6 0x7dc017802d007f) (w 0xfa016c1ff02a6 0x7fc016818f0aa6 0x7fc0fd802f02a6 0x15dc0fb402d82a6))) (q (q (w 0xbe0a985330b6e 0x7fc2dc800d06c5 0xaf4017802b057a 0xac0ff80ab0076) (w 0x8543f7402d805a 0x7ea017cc4f0f46 0xb60a981ff005a 0x154c0b180ed0345)) (q (w 0xac06483d7001a 0x2e4080403b805a 0x12ac01d8477132a 0xb4006802b03fe) (w 0x11da01dc4d907ae 0xec1d781ef0aae 0x3401580c907ae 0x65c452402d805a)))))) (q (q (q (q (q (w 0x36740b681a28077 0x15fc6278836807f 0x37940b183631c9e 0x8bc0978a21005a) (w 0xac0ff81f70286 0x6e41d2814c809f 0x7fc510802d009e 0x7fc2bb85b8809f)) (q (w 0x33dc0fb404f809e 0x2884016876d042e 0x33e4627406d83fe 0x1b60ff806d1366) (w 0x113c10a8cf90f45 0x1b43f788371366 0x7fc510802d0056 0x29e2027c04f045e))) (q (q (w 0x362036c1a70306 0x113a042ca191642 0x2982044c02b005e 0x8842278cf70aa6) (w 0xac00988b70f4e 0x2ce18885ae8157 0x11dc01fc20b007d 0x34602780b98056)) (q (w 0xb8c0d3859d0151 0x2e601580b901a2 0x288419b849f00d9 0x50c016802b03fe) (w 0x322027c04f0172 0x13c01581ff08ea 0x3662036c0b90aa6 0x1b405cc03b0d36)))) (q (q (q (w 0x2da2027c02b009e 0x7bc19f805500e2 0x2a41758b330666 0xb40ff81b103d2) (w 0x83c4ca8ebb08ee 0x61402ac04f0056 0xfe02a802b007e 0x9cc1108bfb1d89)) (q (w 0x64061827504e2 0x33cc41b80c10156 0xac0ff804f007e 0x16541ab4019805a) (w 0x20dc00c81851c9e 0x7fc679802d0056 0x22200cc04f007e 0x2c440fb8143086a))) (q (q (w 0xfc00c8013036e 0x33da00cc1ff009e 0x20dc37e8f2319ca 0xfc679801913f6) (w 0xb401581ff009e 0x1540c2835680ab 0xac00c89fb106e 0x13c01f8cf3005a)) (q (w 0x5240fb401983fe 0xb8c062814300ca 0xfc016802b03fe 0xa82016c019009e) (w 0x63415e81f3044a 0xfc00c802d14b2 0x660ff802b009e 0x7fc11a8cf905ed))))) (q (q (q (q (w 0x7dc09f87dc8057 0xac0dd82190efe 0x7fc16e82350ffa 0x6d45db402b8006) (w 0x7fc015802d8102 0x3944763402b8006 0x1ed43ee90ad1a82 0x208403d8211041a)) (q (w 0x57a015c5ad0056 0xe84020403f86ca 0xe8407140419ad2 0x87c3fe804105ba) (w 0x23146cc8e171b1e 0x7fc2d680030056 0x10611981188057 0x8cc0018d690101))) (q (q (w 0x33646eb404f87e2 0x15602087b50466 0x28143bf89fb1bad 0x8cc02788ad00aa) (w 0x3b1a020c0410f6a 0x1ed41248cb700fe 0xe3431788fb09aa 0x51c570404f8f1a)) (q (w 0x7a4010811700ab 0x24e4471800320ba 0xcc3c680ff009e 0x1dfc010905c809f) (w 0x18b449c8147027a 0x2d3482e4065809e 0x18b449c81e900ca 0xcc01f404f809e)))) (q (q (q (w 0x1960278587003a 0x57a036c63711f5 0x1484273800317aa 0x422436a87410b0e) (w 0x7445680650ffa 0x224c027890b026a 0x19602088210066 0x19429e805b1279)) (q (w 0x196027890b0b0e 0x24c2036c45b00d9 0x27a4291806d0c6a 0x19401585b10e9a) (w 0x20840198893026a 0x1b6027890b0082 0x118414690650005 0x110403685af1f92))) (q (q (w 0x14393873b09d2 0x17401380f109ba 0x32245c885210a46 0x1d3436d870713d2) (w 0xac42885b10eae 0x224c027890b026a 0x12e402088210066 0xf94244400580ca)) (q (w 0x13c485853d127a 0x3eba002c0050a72 0x1d2013c6310c6e 0x14042364041823a) (w 0x161c02d404f8b62 0x6fc27b40658b62 0x6441eb406d810e 0xc471806d022e))))))) (q (q (q (q (q (q (w 0x1b6043801d010e 0x48c1de830916b5 0x16c400f809280f7 0x1af43a68169072a) (w 0xef436a86d30d96 0x3ec870401f8a8e 0xdc43c3859d1782 0x1ec0c9819d003e)) (q (w 0x16bc015892110a2 0x1ff4036893d004e 0xcc44988210246 0x67a00fc0050fba) (w 0x28436686c101ca 0xe4c425870500ba 0x22b4621835105ea 0x21444108123003e))) (q (q (w 0xef401385af0056 0x24f42a380331126 0x1ff400287dd00da 0x7c116834c803f) (w 0x7e3fe800500da 0x1ff400f859d0539 0x4140dd8472803f 0x1d419b81e90f1a)) (q (w 0x4a4091890b1042 0x1f740198893023a 0x110c3bc4027800a 0x42c084848b095a) (w 0x5a42d88a830d06 0x1b343a9878102ce 0xd441c9870513aa 0x151c1de80030972)))) (q (q (q (w 0x24f400f802700f7 0x224c00287dd00da 0x1601589210066 0xa6200fc2d70b5d) (w 0x9e02d84b70c06 0x3ec41cb83510161 0x12b4242406d851a 0x2062ce87f680ff)) (q (w 0xdea044c2ab0985 0x24e36686c10e1a 0x2ae3bb82db13f9 0xc0a058c4371945) (w 0x2a060c25f04ba 0xe43a6400b802a 0x161c5f64015809e 0x13e7ce8c888073))) (q (q (w 0x390a061c60b0931 0x103c3e540d1848a 0x3e4c127870e81c7 0xfdc36a8b9081db) (w 0x3c61db80ed049e 0x3de4598fb71149 0x2284452862d2095 0x36ec43682d281f7)) (q (w 0x18b407d86350b5e 0x3c2080c1dd0172 0xcdc7a740f1826a 0x426316905a820b) (w 0x4745ad83f701d9 0xedc001807506a2 0x3c46a640ed807a 0x405c08480ed1e9e))))) (q (q (q (q (w 0x2e4808862d0202 0x215205cc63303ba 0x3eda076c25d0d8e 0x5609a853d002a) (w 0x30aa05cc0b92019 0x3c62c982e503d2 0x5cc702808d17d5 0x17c26b80f8811b)) (q (w 0x36ec169886d011a 0x3d3c2d7862d202e 0x2e42c980f10c6a 0x3c680681dd05ca) (w 0x2e407881cf0191 0x2e2078c09d03ba 0x12aa05cc0f10052 0x258c7b040f1869e))) (q (q (w 0x4062fb841d0e1e 0xe9a040c5930101 0x55c05b4109853e 0x42c3c680fe8217) (w 0x7a419b8061114a 0x1d347db410f8326 0x30dc35189e90b0e 0xc6d484e70592)) (q (w 0x27445088ab0326 0x1c0878f4f0a7a 0xefc39a4113816e 0x92c24d87a10bc6) (w 0x164c4e38583011a 0x18c42d78113114a 0x20c4453819303ba 0x3d3c04e88a108b6)))) (q (q (q (w 0x2e445588b3021e 0x1842c983868227 0x44c45784d3114a 0x44e0c9809d1142) (w 0x161c35182c90b01 0x229200ac003002a 0x3d3c45980150052 0x43c089813110fe)) (q (w 0x560c980b91166 0x952087c10b066d 0x64c20f8a7703be 0x167416483988227) (w 0x1c3fe80031b52 0x66434d8193016e 0x3fa407c4119813a 0x40443fe88fb1796))) (q (q (w 0x16bc80b81190102 0xfdc0cc869b0c62 0x353a08cc09d07fa 0xa4208fc1dd20ae) (w 0x107458a85df078a 0x98c38a87310ec2 0x1d6c37587470e86 0xa042758437186e)) (q (w 0x67426988551266 0x5143e8412f8336 0x4261d583c70212 0x9bc2d783210225) (w 0x2ecc1e083c50212 0x23d441f85f7086e 0x126c09788fd11f2 0x16743c3858309ce)))))) (q (q (q (q (q (w 0x4dc00d8f4f023e 0x6640c980b7021e 0x4261c7819b033a 0x16e408082410e15) (w 0x2d484f90a52022 0x1a6c80b81090102 0x2741fe83f70332 0x5425c80b90232)) (q (w 0x47409a81048103 0x40640187eb1546 0x404082c59d007d 0x6641fd83f70102) (w 0x9a200ac193002a 0x2292039c0730566 0x55c08580730b26 0xee2040c78d03d2))) (q (q (w 0x14dc14c810188ae 0x16bc05180811642 0x22cc0ee82e50c62 0x5b426d408183d2) (w 0x134c45281098b26 0x22bc0ee84d70f42 0xb940f482950102 0x20604e88a103ba)) (q (w 0x2dc10185c10f91 0x43e04e88a11156 0x22942c9832d0119 0x191431388a9021e) (w 0x176418987a10bea 0x188430e899f1f22 0x1bc43c688ad091a 0x2f1c36a86d70ebe)))) (q (q (q (w 0x18c42d780a303ca 0x3d3c22d88b303ba 0x22ac04e88a10102 0xcb44868e6c811b) (w 0x34cc26988a50b26 0x2047a7808d115e 0x20604e88b31142 0x2c8429b85870201)) (q (w 0x2dc09b810b0b62 0x2f2c26d408d83d2 0x1ed404690110b26 0x405c6dd87590636) (w 0x7740f286d30e9a 0x7a431885af0d36 0x36ea080c09d052a 0x274080810b8146))) (q (q (w 0x107a080c6310b5e 0x4042087c73d07ea 0x15f419685871f6e 0x30dc24d8e6d09ce) (w 0x36ec1028b151a7a 0xc6c3da9017213e 0x1cc4386874d021e 0x1b5436b86d30e82)) (q (w 0xb9404e80b903ca 0x18c42d7869b03ba 0x16bc080810b1e9e 0x54040809d0c62) (w 0x1dc44b941018172 0xfb4046865f2022 0x2746dd909f0f1a 0x3d3c10281f4811b))))) (q (q (q (q (w 0x1d3426b87b5011a 0x1b5436989630e82 0x36ec84f878d03ca 0x424808408d813a) (w 0x236c17281e909a6 0x42604e8dbb05a6 0x39b419684d32021 0x81422d89e7024a)) (q (w 0x25c3da81091e9e 0x427c1698dbb011a 0x20434d8101202e 0xb9404e80150172) (w 0x3ea47a7408183ba 0x402c07f8351076e 0x2043c690170006 0x30da00ac0b9002a))) (q (q (w 0x2a42738f4f0a7a 0x4032040c59d0f0e 0x84c8084015802a 0x403400a8729002a) (w 0x1b0c06082ae802b 0x25e558898a811b 0x430a05cc191004d 0x3060f482870322)) (q (w 0xa1c0c883450d19 0xcc014410183d2 0x42e12684548213 0x4042087c2c10b5d) (w 0x3ec002c69b000a 0x2a07dc6330212 0xcbc19a83290476 0xe7a005c1ff085a)))) (q (q (q (w 0x44e6f78b390ac2 0x3b12015c02b1231 0xf941f183dd01c2 0x2e0ee800b0832) (w 0xe5c1ca836f01dd 0x17602e828d0142 0x3c15d810300cd 0xcc00182b506ce)) (q (w 0x78c02e81e6801f 0x3da033c6db0e0e 0x160403385870eae 0x3d3c15d8103026a) (w 0xc15a80ff06ce 0x3c2d7878d0972 0x1443f80fb1156 0xc02007c0870066))) (q (q (w 0x774019800f020a 0x18bc007c005114a 0x1d1c03382468143 0x22ac05088a107b2) (w 0x3c04388b3114a 0x12e407f8f4f026a 0x1443f80fb0f1a 0x96c01f40a18066)) (q (w 0x229400780a10602 0x3e0ee8033000a 0x3a01fc347081d 0x37dc007c0330052) (w 0xb601680028143 0x1c1c21940e18142 0x146cb40ef8e8e 0x429407080a1046e)))))))) (q (q (q (q (q (q (q (w 0xa943e840f7a022 0x4a47a740fb97ce 0x2d4736807b01fe 0xcc4e58323202e) (w 0x8b4119878d01ee 0x3dc31680e10142 0xbe415340a1a022 0x2f605e85ae81c3)) (q (w 0x16ba07bc2f905bd 0xbe452f410385b6 0x47e16185ae8233 0x16ba092cde30b5d) (w 0x285c2d7412f9332 0x4f617c8f04826f 0x23620a1c3070b5d 0x117c2d7414585f2))) (q (q (w 0x54e17c83ce829b 0x16ba0abc3830b5d 0x12042d7415f844e 0x5b60bd85ae82c7) (w 0x2b20b9c22b0b5d 0x2ac2d740ad85f2 0x2e00585ae8157 0x2032088c0190221)) (q (w 0xb2007c00f000a 0x3e00780a103fe 0x7fc0fb885f03f1 0x1443f402d8032) (w 0x160848033001e 0x226c4c684af0e1d 0x17dc002838f0262 0xfa007c28d1166)))) (q (q (q (w 0xfe48187d51c3e 0x3c4c483f90649 0x1c344b6831d051a 0x3ac06440a1931a) (w 0x38e54980e281d7 0x262084c2311a39 0x27140bc4099889a 0x151482d41318532)) (q (w 0xe3c0144179914a 0x416a0bcc17902f7 0x5e400788ab0c66 0x5ec04388a5115e) (w 0xd9481a8366801f 0xe3c001859d034e 0xec022809f03fe 0x3e0bd8005001e))) (q (q (w 0x104405a81a702e5 0x138c06b87b51766 0x72401580ff0142 0x1a6c84f8df7076e) (w 0x403480b9011214a 0x54007838f0f1a 0x1034852400f800a 0x3e043800f2022)) (q (w 0x3a01dc0052019 0x116123800f82f6 0x9ea050c38f0209 0x26740e287050b0e) (w 0x3fc146802301ae 0xec1c7878d213e 0xc1a89011008a 0xec316800e8077))))) (q (q (q (q (w 0x1a6c04f400fa02e 0x3c01580050142 0x2622007c38f0052 0x3a015c2d1062a) (w 0x114404c400f810e 0x116007900a8077 0x3cc43fb4099813a 0x256a04fc2bd1092)) (q (w 0x134c0b540a18132 0xcdc56383a481ff 0x7f2082c15503d2 0x284852416b814e) (w 0x5ae0dc816a8143 0x37da050c0a12021 0x140438015802a 0xa601480a082e7))) (q (q (w 0x55c0a881b90379 0x135c6dd412f825e 0x1294097809901f2 0x2840b980290f1a) (w 0x21c85280a10116 0x4be1a883d28053 0x402467c8ee30379 0x17c401441518472)) (q (w 0x1400a40298132 0x16e45dd85b4802b 0x1a8c1648b3b0896 0xc1798593020a) (w 0x11404c80a1002a 0x6f200ac0870052 0x89404f4029a012 0x313c01787ca813f)))) (q (q (q (w 0x35a405b8776805f 0x5041188ccd02d6 0x8c40b580288143 0x8bc0b940298282) (w 0x41409d82bc820b 0x7fc00283a104c2 0x5cc007805301ba 0x4ec04f818c81bb)) (q (w 0x70c0ff83a1034e 0xbe066802e813f 0x427c1e38bef0101 0x39b46dd90172022) (w 0x16740548e1f201a 0x69c09d8099000a 0x317a040c173008a 0x9642768ae901ce))) (q (q (w 0xd40fd8c1107de 0x338c29b8ce1017e 0x13440f4849f1b7e 0x5cc022800502aa) (w 0xa201ac0810132 0x2a9c08a4029999a 0x3d43ab40bf9376 0x125c58d846d0a0e)) (q (w 0x132c267804909ea 0xc6465186bb0d8a 0x161c86b4049878e 0x1a0458d84e70cbe) (w 0x27a44b18753186e 0x264386870f0e26 0x20c402440e7802a 0x104c07384110842)))))) (q (q (q (q (q (w 0x39b41e380bf082a 0x6c26a80f90142 0x404484f80d7016e 0x40346dd90170646) (w 0x540028247016a 0x20404c8173008a 0x59201ac0351e9e 0x1a8c38785b50cbe)) (q (w 0x405c1e3859314a6 0x91c07c8e6d201a 0x1140028151019a 0x18b400a803502e6) (w 0x27c06e4015802a 0x5cc0ff9009000a 0xd600a800f00a6 0xd4062802905c5))) (q (q (w 0x540298173000a 0x5440174029801e 0x5cc0028029045e 0x21c007801500a6) (w 0x3e1f88005a076 0x16743c38c210d4d 0x140d889071886 0xa66548004802b)) (q (w 0x12005c20d0015 0x45c002402f855a 0x1160df8004806b 0x12024c1b10009) (w 0xffc00240538376 0x21e0d280048103 0x1204cc4030009 0x1014002409f880e)))) (q (q (q (w 0x2d616680048143 0x1200fc01f0009 0xb7400240b78206 0x31616c8004817f) (w 0x1206bc39d0009 0x31d400240dd8796 0x3d6241800481cf 0x105a07cc1610009)) (q (w 0x1d440024103801e 0x45609b8004820b 0x1208bc4b10009 0xc1400241379502) (w 0x5064a780048277 0x120a8cc330009 0x51400241438286 0x55645d8004828b))) (q (q (w 0x12052c0a50009 0xa5c0024157994a 0x596621800482c3 0x7620b5cb430009) (w 0x4340024173801e 0x35606a8004821b 0x1200ec01d0009 0x5240024127824e)) (q (w 0x5e60d980048293 0x120bdc1a10009 0xbbc00241819926 0x57e0af80048307) (w 0x120c2ca0f0009 0x1a4002418d920e 0x2ae055800480d3 0x172002c0f30009))))) (q (q (q (q (w 0x3c033405d801e 0x6342ce8400801f 0x29cc16486a880cf 0x5942ce89c50f0e) (w 0xb246c540f38092 0xc040818d9b52 0x3732040c0b70a8a 0x47c21340b7850e)) (q (w 0x240474d83ab21be 0x2b54059418f91f2 0x47c022803509b2 0x63a059c1e9013e) (w 0xac208fc78109a6 0x2c840428299167e 0x51c63f8392810b 0x47c4ea8085023a))) (q (q (w 0x7a401e8351006a 0xfb432f8101061a 0x5ea08fc0b30f1a 0x2d6a0c7c007008a) (w 0x206436c8085023a 0x63c1e6811f0326 0x7a418681010166 0x2043c68069007a)) (q (w 0xd4408681270a8a 0x53c7d440b38006 0x53e0c9809e823f 0xd445e48d59023e) (w 0xdca08fc0230006 0xd4408f86d9029e 0x16a08fc0230006 0x99404f818f8aee)))) (q (q (q (w 0x1e34059801d023e 0xa2040c5450102 0x6400e80c901e6 0x5406440b38102) (w 0x2cc0408019003a 0x3ce00c801c8167 0x3cc08fc0290191 0x2da059c0810166)) (q (w 0x2c087401f803e 0x2cc00f811f02c6 0x2d4001400b8102 0x2402005c00b0103) (w 0x14f4413893704a2 0x2ce011828513ee 0x2aa005c2470015 0x60c29e8e1f029a))) (q (q (w 0x4744ef40ab80a6 0x5340c28c7f01f6 0x36a401a84e7017a 0xd4402981830046) (w 0x34740a18ce6816b 0x91c5e480b5022a 0x2ac001854502be 0x2c0c18023024e)) (q (w 0x339c0a1803e8157 0x116c123891b12ae 0x43c48f86d911e6 0x1514055888b122e) (w 0xfe00581830046 0xfa055c173081d 0x14c0bd403f8102 0x19c01440b58016))))))) (q (q (q (q (q (q (w 0x7e123801e80cf 0x7c0b6812502b9 0x5340af806704b2 0x6146d4887503f2) (w 0x14c00380d7017a 0x15143c680b50006 0x182005c00b007e 0x31c459d401f83d2)) (q (w 0x164c58e86a50592 0x1514033c003007f 0x3440d1400b8016 0x2de0c78264816b) (w 0x232a05ec0d31129 0x42cc00540d181c6 0x34e234888a8017 0x34a071c9db0839))) (q (q (w 0x8c35e87410166 0x9f405d814481a7 0x1b603685248177 0x20d2079c2490301) (w 0xfca076c25f01da 0x3ee2048543077a 0x400a00ac0150051 0x27941ec410f8782)) (q (w 0x118c01441159f92 0x29c082411f82ca 0x29c641412583f2 0x49609281050462) (w 0x29c0fe810903f1 0x3b3c54587d0814f 0x28666e80a08213 0x116c03641438042)))) (q (q (q (w 0x222c10187c680db 0x128a0a6cb3d20d6 0x202c2b5882702e6 0x230a0afc7bf1032) (w 0x203c44088b91f0e 0x2d406441638f96 0x1f441da8886816b 0xc74127889482cb)) (q (w 0x28c7e48a390daa 0x1b43ed416d8016 0x1d0435e800b076a 0x80c448406d8ebe) (w 0x1b54036888b0f8e 0x342036c00b1f92 0x3463e588c301de 0xe4c6ef819118fd))) (q (q (w 0x434093835102fe 0x18b469b40ef8006 0x31fc097839682f7 0x1e344618163051a) (w 0x48c36a86bd02f6 0x220445c87cb1e36 0x4be23b800b101e 0x1a418e84d302b5)) (q (w 0x56e00580a30182 0x31fc316804102d9 0xc24785416382b6 0x5ec31688fc82f7) (w 0x1f4444381230303 0x22520b1c00b02c6 0x42520c1cbaf131a 0x18b40c1418f850e))))) (q (q (q (q (w 0x8c005818f0756 0x31fc316816c8307 0xd4435e870d0306 0x3f2401286d50da6) (w 0x221a0c1c0230016 0x2f7c0c187d10302 0x4bc23b800b02c6 0xf3409d8c7882c7)) (q (w 0x27b4077413b866e 0x348a077c00b1f92 0xc34077811d03d2 0x4bc0ad81630f1a) (w 0x4ea077c03d08ee 0x5940918ebf0326 0x3bc3e888871d9e 0x58c09784770016))) (q (q (w 0x941a8814c81df 0x8c00580a300da 0x26c049406d97be 0x424027870513aa) (w 0x221c7678165030e 0x1b447a883f0fa2 0x58c077802317be 0x13e09784770016)) (q (w 0x20543168d4300d1 0xe4041406d809e 0x3043a9882703c2 0xe54411870513aa) (w 0x1efc40c83b502f6 0x40469140398016 0x3d4186800302fe 0xe408e80838f1a)))) (q (q (q (w 0x2c036881f051a 0x13c097880b08ee 0x2024316815e8073 0x2f7c0bd8823008e) (w 0x1efc40580390046 0x12e423b812f009e 0xe604080670016 0x1fba027c0c11b49)) (q (w 0x20c00a811d00f6 0x13c4658d370c5a 0x22043e588bf0032 0x2408b404f917a) (w 0xaf404380a7005a 0x32c3a3400985c6 0x2a4c14684a3004a 0x2c6d2862d1186))) (q (q (w 0x13c011908f1102 0x86c027c7cb117a 0x20e068802280db 0x271a00fc053003d) (w 0xe446388b91cba 0x7c0414087809e 0x1b446580870c5a 0xe40058881009e)) (q (w 0x255c257404f8102 0x222c6938917123e 0x39a036c0ff0016 0x14c17583cd00ee) (w 0x2c05c85f08107 0x24e094817a810f 0x373204dc7d51116 0x3a40c783e904ee)))))) (q (q (q (q (q (w 0x5ea043c087050e 0x1f5444580418082 0x221a060c00b0032 0x30426987d10082) (w 0x1a400c800b009e 0x1a44c6870f00da 0x31fc005804f0032 0x24c4434041810e)) (q (w 0x1b604d84d30fa2 0x249400a807b0ffd 0x246c3ef82791282 0x8c004806d112a) (w 0xe400580870082 0x1d340324041809e 0xbec29c82a513d2 0x63c13283e909ce))) (q (q (w 0x240528dc50046 0xe4020862d0106 0x71c282807e80cb 0x59c2d88c13090e) (w 0x1b343a9870d02d2 0x4a4084870513aa 0x1f444438165030e 0x8c005806511ea)) (q (w 0x18b402780830012 0x992032c0390082 0x1c143a2852509ce 0x4a41da845b072a) (w 0x23cc4458d27122e 0x20c01180650faa 0xe4005862d1b8a 0xe2032c041009e)))) (q (q (q (w 0x1dc07b406d8106 0x2c0948c2d01ce 0x161c37f407780a6 0x1f6c14681c50722) (w 0xd4400580770fc6 0x116c0554077804a 0x1f54479891f122e 0x8c02384b900ee)) (q (w 0x1b4004862d1c3e 0x13c020806518fe 0xc40a940098072 0x5f40538125030a) (w 0x540a880e704b2 0x19402981550012 0x2601c806d0016 0x18401183850049))) (q (q (w 0x14c004801f0b26 0x232a004c0810072 0x220446388c30316 0x13c4326401f8f96) (w 0x148427e8a3901ca 0x39bc174881f0fb6 0xe4c1ca8ee7051a 0x258c36580ed017a)) (q (w 0x1b4c4b689d513d2 0xc744c6870d0e1e 0x8c63f801f17be 0xe63198008804b) (w 0xe43c6828707d9 0x151c3c586828083 0x232c091800f0bee 0x1f2c44088bd1186))))) (q (q (q (q (w 0x58463f800b101e 0x13e25c8009097a 0x2754691811d0725 0x1c341a8803d03d2) (w 0x2c027898d0006 0x2425e816118fe 0x164c0788efa809f 0x104027800303d2)) (q (w 0x1a401c878d061a 0x18bc00484bd02c2 0x30b405640418012 0xbec0218539015e) (w 0x15d408c83e9058e 0x119435185930736 0x2dc01a89c50262 0xa1c1e982650042))) (q (q (w 0x2f7c011800b01d2 0x58401c878d018e 0x13e0208009097a 0x34fc27e837d1871) (w 0x5cc07d83150632 0x3d946fc80e30a86 0x1f7c49288551282 0x7c0128823112a)) (q (w 0x2c01c804f18fe 0x12f40b080410046 0x22012c4b90012 0x9601280418c5e) (w 0x13e0e287570241 0x9601280b508ed 0x5dc23784d90af1 0x3541b68ddf006a)))) (q (q (q (w 0x8425e816103d2 0x841bb810480cb 0x3e401b806d80a6 0xe43c6828704ca) (w 0xd203bc009004a 0xc029802103ae 0x9400f802300f7 0x1dc00484bd02c2)) (q (w 0x24317800b0072 0x387c81e81ea803f 0xe4c03081370e0a 0x14c036811d006e) (w 0x8c001812706a2 0x31fc012800b00f6 0x12f40b0803900ee 0x2592020c0410012))) (q (q (w 0x2c44a807b1d32 0x224400f8c7f004a 0x1dc02088990072 0x18bc00484bd02c2) (w 0x14c016401f8012 0x2425e8161024e 0xb2004c01f004a 0x7e029816b017e)) (q (w 0x54c2f9826d0131 0x124c0ac84d915aa 0x13b42b9852915ba 0x1146ef82531a46) (w 0x4ec0aa801503d2 0x2c05d834d0066 0x7405c84490546 0x36a012c0090c5a))))))))) (q (q (q (q (q (q (q (w 0x13b456e808f09b2 0x377c023836b006a 0xfb41b6804504a6 0x4ec00a81e9007a) (w 0xd3400e80d50066 0x1e3400480a51396 0x19c00580250be2 0x192012c633002b)) (q (w 0xb6004801d0f1a 0x1b040a9814f03c5 0xe5c04a87050f76 0x2c49b8ee702f2) (w 0x33d454140398066 0x3c3c54041877a 0xe402087db12e6 0x47460583510016))) (q (q (w 0xc340f480850062 0xd4004801d0f1a 0x209a018c0030972 0x14e401887bf0082) (w 0xd440428ddf023a 0x1a4001802103d2 0x743c680d5061a 0xb4224865f0066)) (q (w 0x2400a862f004a 0x24019801d007a 0xeac0488b3c802b 0xb242ba86910992) (w 0x1ec041402586a2 0x560048015003a 0x5403e80051ae1 0x102c25d40058012)))) (q (q (q (w 0x2400280150226 0x4415f90f2805b 0x2c1c06c8057092a 0x32dc6f78019005a) (w 0x540ff811f0976 0x512008c009000a 0x2ce42c78011005e 0x2c08f84bb196e)) (q (w 0x24002801503fe 0x24019801e800b 0x230a002c005002a 0x2645c88cb022a) (w 0x1af4360805d1721 0x12e400586ef0de6 0xedc7734011826a 0x6651c8a43002b))) (q (q (w 0x9c0f8859900b5 0x159c0e6401f800a 0x14023826506aa 0xcdc011402781ae) (w 0xbf2016c11d026a 0xeb417386190eea 0x35544d6872d011a 0x2a017c31d026a)) (q (w 0x119401240318be2 0x4c401a85670d46 0xc414380050042 0xf4c13280b7005a) (w 0x27a012c01f0f1a 0x9c012402d88ba 0x95a012c01f0f1a 0x4640c480431982))))) (q (q (q (q (w 0x159c484846500a2 0x84098803701ba 0x134c05f8a3f110e 0x2c1e98265016e) (w 0x1e34044888b000a 0x167402d4027912a 0x12da013c0270063 0x9940e685670c0e)) (q (w 0x7c3c68027000a 0x18cc6a2401f804a 0xc92012c62d003e 0x4c42b389090756) (w 0x2fc01b87250236 0xec01880b706a2 0x35141e982650042 0x1e3406b880f000a))) (q (q (w 0x208c005881f051a 0x9c0238808804f 0x7e00f880b004a 0x231c26986331171) (w 0x8486f4025917a 0x51c2698b23006a 0x1a403a831d023a 0x9e1a880050016)) (q (w 0x24b442e80a3005d 0x2c8c53a83b721be 0x4d40018351063a 0x23f409c816c805f) (w 0x4d400585d5005e 0x9c0118633005f 0x1d401140278006 0xc74591811d026a)))) (q (q (q (w 0xd44013891b0db2 0x7c012800b0006 0x222c3198bc8804b 0x212012c62d004a) (w 0x2c0678027823a 0x20da018c35103d2 0x22e4010837915c2 0x2c461828d0062)) (q (w 0xc92018c1e9000a 0x2c26990df1d9e 0x33c00a8b3c8073 0x1a7432240158146) (w 0xc4c2fa80a90077 0x2d6c59189d70326 0x5486f8ecf1202 0xd441f6865f0016))) (q (q (w 0x7a4013878d06da 0x1e42013c78d061a 0xe44ab891f0db2 0xfb432f802700d2) (w 0x3541b6803106a2 0x2c00f878d061a 0x15401a4027804a 0x7a41b680270042)) (q (w 0x9e012878d000a 0x130436084ef1721 0x11642568705090a 0x3edc1cb801b09f6) (w 0xd4441b8d3f0a46 0x49c01087470eae 0x14f4146800f0006 0x22f446588c30012)))))) (q (q (q (q (q (w 0x12e40058835117e 0x4840e24009826a 0x3c29e804e8063 0x23e4767890111e6) (w 0x2c0018351002a 0xb52007c1350972 0x2e4477c8103032a 0x1b04386802b0d8e)) (q (w 0xeb438289d50022 0xc941cb80190766 0x24f44a08ee7063a 0x2c496893710ba) (w 0x460018351026a 0x1d4c69f82cf17c1 0x1c140c9831d0e8a 0x14f45d78fa91646))) (q (q (w 0x4d40058011076e 0x6c317800306a2 0x460108003006a 0xd44192862f1235) (w 0x4469386d90006 0x9c0118009001e 0x2600f80250016 0x34c5f7874f0241)) (q (w 0xa3a007c0230166 0xc5424e870d021e 0x32bc5e387eb0da6 0x22340c9804903ca) (w 0x1c40358faa8023 0x566d482b70b0a 0x13543cf801106d6 0x2204002800f09ce)))) (q (q (q (w 0x116c72489f71126 0x221c08a812d1a9a 0x224400f88991116 0xf4011800b004a) (w 0xc1a8810d0012 0xc54031828e8023 0x1cbc04681e5097e 0x2cc06987470daa)) (q (w 0x2c200cc02308b6 0x6e5e3899f093a 0xdac00d81930029 0x6427384d50f3e) (w 0xa2400883c105aa 0x2204446882d000a 0x116c6a68e491126 0x221c08a812d0266))) (q (q (w 0x224400f88991116 0xf4011800b004a 0xc1a8810d0012 0x433434e81ec8023) (w 0x139c2fa836b0c8a 0xce4007897b0f3e 0x27dc44c888b1102 0x3534448888708b6)) (q (w 0x2401e8023003e 0x434012878d0016 0x3e008800306a2 0x1ccc2ef861d097d) (w 0xc0c37786f30ebe 0x3c1e283c105aa 0x224c440888d0022 0x4b4099845b1c92))))) (q (q (q (q (w 0x22644458887022a 0x2c0128891003e 0x3e004803d0046 0x64c23289c50551) (w 0x139c01b8b2b0086 0x258c23f83e68023 0x27c0c981e30daa 0x37c11e83c2802b)) (q (w 0x2b6415c827701b6 0x14025800b01c2 0x4600880148033 0x15a461a80290235) (w 0x36200ac0050556 0x5415884a106c2 0x4408e804308ca 0x330402581530032))) (q (q (w 0x259427183ab0f3e 0x222c3c680050016 0x27dc01188911132 0xd4093810d007a) (w 0x2252008c0210006 0x220401280110c5e 0x260078009003e 0x275c03985f50075)) (q (w 0x21432f811d028e 0xd8400281e907da 0x8c29e8030801f 0xc4c4118753001e) (w 0x26744ae83250e0a 0x356c3c6881f051a 0x2c001812706a2 0x209c095880f1016)))) (q (q (q (w 0x20400f80091032 0x3f409e80288013 0x32400580490b3a 0x2004c009132a) (w 0x12000c0050aca 0x462c9800f87be 0x19ec395846116c1 0xb5431e8f21032a)) (q (w 0xb4452684e109ae 0x1341d8828b0c32 0x35547d2872d0dae 0x4401181351912) (w 0x18b404a88c71292 0x23143d187ef1196 0x2c41a88bf1102 0x1402f800306a2))) (q (q (w 0x5600480010baa 0x18cc316802f1831 0x1402f80110046 0x600a80090002) (w 0x8a008cf530009 0xa3404a800f020e 0x220446187a30b26 0x17c00183510016)) (q (w 0x240088001000a 0x5bc1bf8e7a802b 0x1409a85b50a72 0x242c9800f0046) (w 0x37ac30c8096801f 0xfa00cc00b0bee 0x1dd400c88950c5e 0x2c9444c8891077e))))))) (q (q (q (q (q (w 0x20b444688930f3e 0x2c2c9805b001e 0x4002805f0006 0x600a80090022) (w 0x207c319862d1ae5 0xc6c413895d051a 0x17c2c9879700b6 0xd44000880f1016)) (q (w 0x24002800b0006 0x204004800501d6 0x2609f83768003 0x400282cb02a1) (w 0x1b409f81428017 0x400280530016 0x3e316800b824e 0x14c0108009022d))) (q (q (w 0x20c0004009800a 0x7f40ba84988023 0x1c038847b03f2 0x18fc15484a900b2) (w 0xb240ae869f189a 0x1409b81411d02 0x1e029810d0006 0x5c406280c30695)) (q (w 0x11ec0a880e702ea 0x434002813f0142 0x1e003829900a6 0x614073806f0319) (w 0x40298003000e 0x2400780110016 0x33400240078002 0xb2000c001000e)))) (q (q (q (w 0x1e000801d008a 0x14079862d19cd 0x51c01a40098002 0x7a4003836d010a) (w 0x400e830d000a 0x2600480078f1a 0x1e0048633000d 0x4003810b0009)) (q (w 0x2002c43f0003 0x10f40004007801a 0x2e21c80008013 0x2006c0130001) (w 0x10ec000400f802e 0x22c03c80008023 0x1c0078755119e 0x2009c001001a))) (q (q (w 0x2e2c18f40158116 0x161c0f286d30e9a 0x235c2c289d30326 0x400588d30222) (w 0x2a6200bc0090022 0x146c09a8b5b003a 0x9944e9801704b6 0xc1a88081110a)) (q (w 0x204c00985850326 0x1400880090002 0x640e982468033 0x14c00080130116) (w 0x4e00480110b0a 0x5c40940198c5e 0xcc22940178002 0x286429c855302b2))))) (q (q (w 0x5c0a586332182 0x3c00c811111a6 0x4c0008007001a 0x52454c8fa8801b) (w 0x7413283510326 0x27444280030b0a 0x1400380010a36 0x235c00980110012)) (q (w 0x54000800d1026 0x44005801320c6 0x6004801102ae 0x85450025) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3958,(R u1 Z8 1),(R u1 Z8 1)⟩,Z778,(R (R Z1494 u94 94) u95 95),Z2678⟩,⟨⟨Z282,Z4035,Z282,Z282⟩,(R u82 Z914 82),(R u34 Z1802 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3575⟩,⟨Z607,(R u82 Z1316 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,Z794,(R (R Z1631 u31 31) u64 64),(R u61 Z2720 61)⟩,⟨⟨Z317,Z4053,Z317,Z317⟩,Z961,(R u109 Z1880 109),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z515,(R Z4143 u117 117),Z515,Z515⟩,Z1197,(R (R Z2193 u47 47) u59 59),Z3639⟩,⟨Z645,(R (R Z1389 u95 95) u123 123),Z2368,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,Z816,(R u34 Z1720 34),(R u119 Z2889 119)⟩,⟨⟨Z346,Z4072,Z346,Z346⟩,(R u82 Z1007 82),(R u119 Z1996 119),Z3337⟩,⟨⟨Z544,Z4163,Z544,Z544⟩,Z1225,Z2231,Z3719⟩,⟨Z665,Z1407,Z2513,Z3920⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4017,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R u1 Z838 1) 18),Z1769,Z2969⟩,⟨⟨(R Z405 u104 104),(R Z4093 u117 117),(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1074 u117 117),(R u40 Z2030 40),Z3493⟩,⟨Z563,Z1274,Z2266,Z3789⟩,⟨(R Z746 u47 47),Z1437,(R u119 Z2621 119),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3963,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,(R (R Z1498 u94 94) u125 125),Z2691⟩,⟨⟨Z293,Z4039,Z293,Z293⟩,Z924,(R u34 Z1813 34),Z3113⟩,⟨⟨Z471,Z4118,Z471,Z471⟩,(R u119 Z1162 119),(R u98 Z2145 98),Z3602⟩,⟨Z613,(R u82 Z1329 82),Z2342,Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,Z804,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u126 Z2799 126)⟩,⟨⟨Z330,Z4058,Z330,Z330⟩,Z966,(R Z1901 u117 117),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1210,Z2205,Z3649⟩,⟨Z650,(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),Z3906⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4000,(R Z164 u2 2),(R Z164 u2 2)⟩,Z820,(R u98 Z1732 98),(R u61 Z2917 61)⟩,⟨⟨Z352,Z4076,Z352,Z352⟩,(R u82 Z1011 82),(R (R Z2006 u104 104) u111 111),Z3412⟩,⟨Z548,Z1230,Z2250,Z3745⟩,⟨Z701,Z1421,(R u34 (R u18 Z2557 18) 34),Z3924⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4021,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 (R u65 Z864 65) 82),Z1781,Z2994⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1087 18),(R Z2089 u45 45),Z3500⟩,⟨Z590,Z1285,Z2270,Z3799⟩,⟨(R (R Z750 u31 31) u47 47),Z1441,(R u119 Z2627 119),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,Z786,Z1503,Z2696⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,Z938,(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,(R Z1176 u95 95),(R u98 Z2157 98),Z3617⟩,⟨Z617,(R (R Z1363 u31 31) u59 59),(R u109 Z2357 109),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,Z808,(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,(R u18 Z981 18),(R u98 Z1937 98),Z3321⟩,⟨⟨Z529,(R Z4153 u117 117),Z529,Z529⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3684⟩,⟨(R u109 Z654 109),Z1398,(R (R Z2458 u47 47) u64 64),Z3911⟩⟩,⟨⟨⟨Z176,(R Z4007 u117 117),Z176,Z176⟩,Z824,(R u98 Z1739 98),Z2947⟩,⟨⟨(R u40 Z372 40),Z4081,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1027,(R u40 Z2017 40),Z3445⟩,⟨Z555,Z1235,Z2255,Z3761⟩,⟨(R Z718 u94 94),Z1426,(R u98 (R u82 Z2586 82) 98),Z3928⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z901 82),Z1792,(R u126 Z3003 126)⟩,⟨⟨(R u1 Z424 1),Z4103,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1114 82),(R u109 Z2102 109),Z3540⟩,⟨Z596,(R u18 Z1293 18),Z2274,Z3829⟩,⟨Z761,Z1447,(R u119 Z2639 119),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3972,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z790,Z1606,(R u61 Z2709 61)⟩,⟨⟨Z310,Z4048,Z310,Z310⟩,Z949,(R Z1850 u104 104),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z509 u66 66),(R Z4136 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1187,(R u98 Z2163 98),Z3632⟩,⟨Z621,Z1369,(R u126 (R u109 Z2363 109) 126),Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,Z812,(R u98 (R u65 Z1689 65) 98),(R u119 (R Z2855 u117 117) 119)⟩,⟨⟨Z341,Z4067,Z341,Z341⟩,(R u82 Z997 82),(R u98 Z1950 98),Z3327⟩,⟨⟨Z539,(R Z4158 u117 117),Z539,Z539⟩,Z1218,Z2223,Z3697⟩,⟨(R u109 Z659 109),Z1402,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3915⟩⟩,⟨⟨⟨Z187,Z4011,Z187,Z187⟩,Z829,Z1754,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z401 u104 104),Z4089,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1057,(R u40 Z2025 40),Z3465⟩,⟨Z559,Z1265,Z2259,Z3773⟩,⟨(R Z722 u94 94),Z1430,(R (R Z2615 u55 55) u59 59),Z3933⟩⟩,⟨⟨⟨Z244,Z4030,Z244,Z244⟩,(R u82 Z907 82),Z1796,Z3071⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1129,Z2114,Z3559⟩,⟨Z600,(R u18 Z1303 18),(R u109 Z2311 109),Z3847⟩,⟨(R (R Z774 u95 95) u111 111),(R u61 Z1465 61),Z2655,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3959,(R u1 Z9 1),(R u1 Z9 1)⟩,Z779,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2681⟩,⟨⟨Z283,Z4036,Z283,Z283⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1803 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4115,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),Z3577⟩,⟨Z608,(R u82 Z1322 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3860⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3977,(R u1 Z99 1),(R u1 Z99 1)⟩,Z795,Z1649,Z2753⟩,⟨⟨Z320,Z4054,Z320,Z320⟩,Z962,Z1882,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z518,(R Z4144 u117 117),Z518,Z518⟩,Z1199,(R (R Z2195 u47 47) u59 59),Z3641⟩,⟨Z646,(R (R Z1390 u95 95) u123 123),(R u126 Z2369 126),Z3903⟩⟩,⟨⟨⟨Z139,Z3995,Z139,Z139⟩,Z817,(R u34 (R Z1729 u2 2) 34),Z2898⟩,⟨⟨Z349,Z4073,Z349,Z349⟩,(R u82 Z1008 82),Z1997,Z3339⟩,⟨⟨Z545,Z4165,Z545,Z545⟩,Z1226,Z2233,Z3721⟩,⟨Z671,Z1411,(R Z2537 u117 117),Z3921⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4018,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 (R u1 Z840 1) 18),Z1777,Z2981⟩,⟨⟨Z406,(R Z4094 u117 117),Z406,Z406⟩,(R Z1075 u117 117),(R u40 Z2031 40),Z3495⟩,⟨Z564,Z1277,Z2267,Z3791⟩,⟨(R (R Z747 u31 31) u47 47),Z1438,Z2623,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,Z783,(R (R Z1499 u95 95) u125 125),Z2692⟩,⟨⟨(R Z295 u66 66),Z4041,(R Z295 u66 66),(R Z295 u66 66)⟩,Z934,(R u34 Z1815 34),Z3117⟩,⟨⟨Z472,(R Z4119 u117 117),Z472,Z472⟩,(R u119 Z1165 119),(R u98 Z2148 98),Z3613⟩,⟨Z614,(R u82 Z1334 82),Z2344,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,Z805,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2802 u117 117)⟩,⟨⟨Z331,Z4059,Z331,Z331⟩,Z970,Z1905,Z3317⟩,⟨⟨Z524,Z4148,Z524,Z524⟩,Z1211,Z2211,Z3651⟩,⟨(R u109 Z651 109),Z1394,(R u126 Z2375 126),Z3907⟩⟩,⟨⟨⟨Z172,Z4003,Z172,Z172⟩,Z821,(R u98 Z1735 98),(R u61 Z2918 61)⟩,⟨⟨Z353,Z4077,Z353,Z353⟩,(R u82 Z1012 82),(R u40 Z2013 40),Z3434⟩,⟨Z550,Z1231,Z2252,Z3756⟩,⟨Z702,Z1423,(R u34 (R u18 Z2561 18) 34),Z3925⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4022,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 (R u65 Z866 65) 82),Z1782,Z2995⟩,⟨⟨(R u1 Z420 1),Z4098,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1103 82),(R u109 Z2091 109),Z3505⟩,⟨Z591,Z1286,Z2271,Z3800⟩,⟨Z751,Z1442,(R u119 Z2632 119),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3968,(R u65 Z30 65),(R u65 Z30 65)⟩,Z787,Z1512,Z2697⟩,⟨⟨Z305,(R Z4045 u117 117),Z305,Z305⟩,Z940,(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,Z1182,(R u98 Z2158 98),Z3618⟩,⟨Z618,(R (R Z1364 u31 31) u59 59),(R u126 (R u109 Z2358 109) 126),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,Z809,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z335,Z4063,Z335,Z335⟩,(R u18 Z982 18),(R u98 Z1938 98),Z3323⟩,⟨⟨Z530,Z4154,Z530,Z530⟩,Z1215,(R Z2220 u123 123),Z3686⟩,⟨Z656,Z1399,Z2474,Z3912⟩⟩,⟨⟨⟨Z184,(R Z4008 u117 117),Z184,Z184⟩,Z825,(R u98 Z1742 98),Z2948⟩,⟨⟨Z380,Z4082,Z380,Z380⟩,Z1038,(R u40 Z2019 40),Z3460⟩,⟨Z556,Z1251,Z2256,Z3762⟩,⟨Z719,Z1427,(R u98 (R u82 Z2587 82) 98),Z3929⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z902 82),Z1793,(R u126 Z3004 126)⟩,⟨⟨(R u1 Z426 1),Z4105,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1115 82),(R u109 Z2103 109),Z3542⟩,⟨Z597,(R u18 Z1296 18),Z2275,Z3830⟩,⟨(R Z771 u95 95),(R u61 Z1454 61),(R Z2644 u123 123),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3973,Z88,Z88⟩,Z791,Z1617,Z2710⟩,⟨⟨Z314,Z4050,Z314,Z314⟩,Z951,Z1852,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4137,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1190,Z2170,Z3633⟩,⟨Z630,Z1370,(R u109 Z2364 109),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,Z813,(R u98 (R u65 Z1692 65) 98),Z2859⟩,⟨⟨Z342,Z4068,Z342,Z342⟩,(R u82 Z998 82),(R Z1955 u104 104),Z3328⟩,⟨⟨Z541,(R Z4159 u117 117),Z541,Z541⟩,Z1222,Z2226,Z3703⟩,⟨(R u109 Z660 109),Z1403,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3916⟩⟩,⟨⟨⟨Z194,Z4012,Z194,Z194⟩,Z830,Z1763,(R Z2963 u125 125)⟩,⟨⟨(R Z402 u104 104),Z4090,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1063,(R u40 Z2026 40),Z3467⟩,⟨Z560,Z1267,Z2261,Z3774⟩,⟨(R Z723 u94 94),Z1432,(R (R Z2616 u55 55) u59 59),Z3934⟩⟩,⟨⟨⟨Z275,Z4031,Z275,Z275⟩,(R u82 Z909 82),Z1798,Z3091⟩,⟨⟨(R u65 Z441 65),(R Z4109 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1135,(R u34 Z2122 34),Z3560⟩,⟨Z604,(R u18 Z1305 18),(R u109 Z2320 109),Z3848⟩,⟨(R (R Z775 u95 95) u111 111),(R u61 Z1466 61),Z2664,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3961,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z780,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2682⟩,⟨⟨Z287,Z4037,Z287,Z287⟩,Z917,(R u40 (R u34 Z1811 34) 40),Z3111⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1156,(R u34 Z2135 34),Z3578⟩,⟨Z610,(R u82 Z1323 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3978,(R u1 Z100 1),(R u1 Z100 1)⟩,Z796,(R (R Z1653 u94 94) u95 95),(R u126 Z2793 126)⟩,⟨⟨Z322,Z4056,Z322,Z322⟩,Z963,(R u109 Z1887 109),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1200,(R (R Z2196 u47 47) u59 59),Z3642⟩,⟨Z647,(R Z1391 u123 123),Z2370,Z3904⟩⟩,⟨⟨⟨Z141,Z3996,Z141,Z141⟩,Z818,(R u98 Z1730 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z350,(R Z4074 u117 117),Z350,Z350⟩,(R u82 Z1009 82),(R u119 Z2000 119),Z3357⟩,⟨Z546,Z1227,Z2235,Z3722⟩,⟨Z677,Z1412,(R Z2539 u117 117),Z3922⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4019,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z859 65) 82),Z1779,(R Z2990 u62 62)⟩,⟨⟨(R u1 Z411 1),Z4095,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1076,(R u40 Z2034 40),Z3496⟩,⟨Z565,Z1280,Z2268,Z3792⟩,⟨(R (R Z748 u31 31) u47 47),Z1439,Z2624,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3965,(R u65 Z27 65),(R u65 Z27 65)⟩,Z784,Z1501,Z2693⟩,⟨⟨(R Z296 u66 66),Z4042,(R Z296 u66 66),(R Z296 u66 66)⟩,Z935,(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z484 u2 2),Z4120,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u119 Z1168 119),(R u98 Z2151 98),Z3614⟩,⟨Z615,(R Z1337 u94 94),(R (R Z2354 u45 45) u62 62),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,Z806,(R (R Z1657 u95 95) u128 128),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z332,(R Z4060 u117 117),Z332,Z332⟩,(R u18 Z971 18),(R u40 (R u34 Z1916 34) 40),Z3318⟩,⟨⟨Z525,Z4149,Z525,Z525⟩,Z1212,(R (R Z2217 u111 111) u123 123),Z3670⟩,⟨Z652,Z1395,Z2435,Z3909⟩⟩,⟨⟨⟨Z174,Z4004,Z174,Z174⟩,Z822,(R u98 Z1736 98),(R u61 Z2919 61)⟩,⟨⟨(R u40 Z360 40),Z4079,(R u40 Z360 40),(R u40 Z360 40)⟩,Z1021,(R u40 Z2014 40),Z3437⟩,⟨Z551,Z1232,Z2253,Z3758⟩,⟨Z704,Z1424,(R u98 (R u82 Z2577 82) 98),Z3926⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4023,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z887 18),Z1789,(R u126 Z2997 126)⟩,⟨⟨(R u1 Z421 1),Z4099,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1108 82),Z2093,Z3536⟩,⟨Z594,Z1288,Z2272,Z3823⟩,⟨Z752,Z1444,(R u119 Z2633 119),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z788,Z1514,Z2699⟩,⟨⟨Z308,Z4046,Z308,Z308⟩,Z941,(R u98 Z1840 98),(R Z3123 u128 128)⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,Z1184,(R u98 Z2160 98),Z3619⟩,⟨Z619,(R (R Z1366 u31 31) u59 59),(R u109 Z2359 109),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,Z810,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z336,Z4065,Z336,Z336⟩,(R u18 Z983 18),(R u98 Z1948 98),Z3324⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,Z1216,(R (R Z2221 u111 111) u123 123),Z3688⟩,⟨(R u109 Z657 109),Z1400,(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,Z826,(R u98 (R Z1745 u66 66) 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z382,Z4085,Z382,Z382⟩,Z1039,(R u40 Z2020 40),Z3463⟩,⟨Z557,Z1260,Z2257,Z3763⟩,⟨(R Z720 u94 94),Z1428,Z2594,Z3931⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z903 82),Z1794,(R u126 Z3010 126)⟩,⟨⟨(R u65 Z434 65),Z4106,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1121 82),Z2106,Z3543⟩,⟨Z598,(R u18 Z1297 18),(R u109 Z2307 109),Z3832⟩,⟨(R Z772 u111 111),(R u61 Z1456 61),Z2647,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3974,(R u1 Z89 1),(R u1 Z89 1)⟩,Z792,(R (R Z1629 u31 31) u64 64),(R u61 Z2717 61)⟩,⟨⟨Z315,Z4051,Z315,Z315⟩,Z952,Z1868,(R u126 Z3220 126)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1191,Z2179,Z3635⟩,⟨Z632,Z1381,(R u126 (R u109 Z2365 109) 126),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,Z814,(R u98 (R u65 Z1694 65) 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,(R u82 Z999 82),Z1958,Z3333⟩,⟨⟨Z542,(R Z4160 u117 117),Z542,Z542⟩,Z1223,Z2229,Z3706⟩,⟨(R u109 Z663 109),Z1404,(R (R Z2487 u104 104) u128 128),Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4013,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 (R u1 Z833 1) 18),Z1764,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z403 u104 104),Z4091,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1071 u117 117),(R u40 Z2028 40),Z3488⟩,⟨Z561,Z1268,Z2262,Z3784⟩,⟨Z724,Z1433,(R (R Z2619 u55 55) u59 59),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z276,Z4032,Z276,Z276⟩,(R u82 Z910 82),Z1799,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4110,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3561⟩,⟨Z605,(R u18 Z1306 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3849⟩,⟨(R (R Z776 u95 95) u111 111),(R u61 Z1467 61),Z2670,(R Z3956 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3962,(R u65 Z24 65),(R u65 Z24 65)⟩,Z781,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2690⟩,⟨⟨Z288,Z4038,Z288,Z288⟩,Z922,(R u40 (R u34 Z1812 34) 40),Z3112⟩,⟨⟨(R u65 Z452 65),Z4117,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u119 Z1159 119),(R u34 Z2137 34),Z3579⟩,⟨Z612,(R u82 Z1328 82),Z2329,Z3862⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3979,(R u1 Z101 1),(R u1 Z101 1)⟩,Z797,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u126 Z2794 126)⟩,⟨⟨Z328,Z4057,Z328,Z328⟩,Z965,(R u109 Z1893 109),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,Z1202,Z2200,Z3644⟩,⟨(R u109 Z648 109),(R (R Z1392 u95 95) u123 123),(R u126 Z2371 126),Z3905⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,Z819,(R u98 Z1731 98),Z2912⟩,⟨⟨Z351,Z4075,Z351,Z351⟩,(R u82 Z1010 82),(R u119 Z2003 119),Z3385⟩,⟨Z547,Z1228,Z2242,Z3724⟩,⟨Z690,Z1413,(R u34 (R u18 Z2551 18) 34),Z3923⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4020,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 (R u65 Z862 65) 82),Z1780,(R u126 Z2992 126)⟩,⟨⟨(R u1 Z414 1),Z4096,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1081 18),Z2064,Z3498⟩,⟨Z588,Z1282,Z2269,Z3794⟩,⟨(R (R Z749 u31 31) u47 47),Z1440,(R u119 Z2626 119),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3966,(R u65 Z28 65),(R u65 Z28 65)⟩,Z785,Z1502,Z2695⟩,⟨⟨(R Z298 u66 66),Z4043,(R Z298 u66 66),(R Z298 u66 66)⟩,Z936,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z486,Z4121,Z486,Z486⟩,(R u119 Z1171 119),(R u98 Z2154 98),Z3616⟩,⟨Z616,Z1341,(R u109 Z2356 109),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,Z807,Z1659,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z333,Z4061,Z333,Z333⟩,(R u18 Z972 18),(R u98 Z1936 98),Z3319⟩,⟨⟨Z528,Z4150,Z528,Z528⟩,Z1213,(R Z2218 u111 111),Z3683⟩,⟨(R u109 Z653 109),Z1397,(R u40 Z2450 40),Z3910⟩⟩,⟨⟨⟨Z175,Z4006,Z175,Z175⟩,Z823,(R u98 Z1737 98),Z2946⟩,⟨⟨(R u40 Z363 40),Z4080,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1023,(R u40 Z2016 40),Z3439⟩,⟨Z554,Z1233,Z2254,Z3760⟩,⟨Z706,Z1425,(R u98 (R u82 Z2583 82) 98),Z3927⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4025,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 (R Z900 u2 2) 18),Z1790,(R u126 Z2998 126)⟩,⟨⟨(R u1 Z423 1),Z4100,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1109 82),(R u109 Z2096 109),Z3539⟩,⟨Z595,(R u18 Z1290 18),Z2273,Z3826⟩,⟨Z755,Z1446,Z2636,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,Z789,(R Z1525 u62 62),(R u61 Z2705 61)⟩,⟨⟨Z309,Z4047,Z309,Z309⟩,Z948,(R u98 Z1841 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R Z507 u66 66),Z4135,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1186,(R u98 Z2161 98),Z3620⟩,⟨Z620,(R (R Z1367 u31 31) u59 59),(R u126 (R u109 Z2361 109) 126),Z3897⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,Z811,(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z340,Z4066,Z340,Z340⟩,(R u18 Z985 18),(R u98 Z1949 98),Z3325⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,Z1217,(R (R Z2222 u111 111) u123 123),Z3690⟩,⟨Z658,Z1401,(R (R Z2484 u111 111) u128 128),Z3914⟩⟩,⟨⟨⟨Z186,Z4010,Z186,Z186⟩,Z827,Z1746,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z391,Z4086,Z391,Z391⟩,Z1051,(R u40 Z2021 40),Z3464⟩,⟨Z558,Z1262,Z2258,Z3764⟩,⟨(R Z721 u94 94),Z1429,Z2604,Z3932⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4029 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z906 82),Z1795,Z3015⟩,⟨⟨(R u65 Z437 65),Z4107,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1126 u94 94),(R u109 Z2109 109),Z3553⟩,⟨Z599,(R u18 Z1299 18),(R u109 Z2309 109),Z3843⟩,⟨(R (R Z773 u95 95) u111 111),(R u61 Z1457 61),Z2652,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3975,(R u1 Z91 1),(R u1 Z91 1)⟩,Z793,(R (R Z1630 u31 31) u64 64),(R u61 Z2718 61)⟩,⟨⟨Z316,Z4052,Z316,Z316⟩,Z960,(R Z1877 u45 45),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,Z1192,(R (R Z2191 u47 47) u59 59),Z3637⟩,⟨(R Z643 u45 45),(R Z1388 u95 95),(R u126 Z2367 126),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R u65 Z129 65),(R u65 Z129 65)⟩,Z815,(R u98 (R u65 Z1695 65) 98),(R u119 Z2886 119)⟩,⟨⟨Z344,Z4071,Z344,Z344⟩,(R u82 Z1000 82),(R (R Z1984 u47 47) u55 55),Z3335⟩,⟨⟨Z543,Z4162,Z543,Z543⟩,Z1224,Z2230,Z3716⟩,⟨(R u109 Z664 109),Z1406,Z2488,Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4014,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 (R u1 Z836 1) 18),Z1768,Z2965⟩,⟨⟨(R Z404 u104 104),Z4092,(R Z404 u104 104),(R Z404 u104 104)⟩,(R Z1072 u117 117),(R u40 Z2029 40),Z3489⟩,⟨Z562,Z1273,Z2265,Z3787⟩,⟨Z735,Z1436,(R (R Z2620 u55 55) u59 59),Z3936⟩⟩,⟨⟨⟨Z281,Z4034,Z281,Z281⟩,(R u82 Z912 82),(R u40 (R u34 Z1800 34) 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4111,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2126 34),Z3572⟩,⟨Z606,(R u18 Z1308 18),(R (R u109 Z2324 109) u111 111),Z3854⟩,⟨Z777,Z1490,Z2671,Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

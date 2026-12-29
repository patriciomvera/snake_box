import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1785957) (lf 155659) (lf 155659)) (lf 7315234859) (lf 16443482325) (lf 3522847)) (node (lf 43432789794827) (lf 31339772698647) (lf 6510321749) (lf 3440993)) (node (lf 100615582834823) (lf 1441187618644951072) (lf 136904835915977) (lf 95667980976156)) (node (lf 35736342749209) (lf 128656552321162) (lf 66527500640313) (lf 14631157806))) (node (node (node (lf 2617368583) (lf 1917029) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 122609976631447) (lf 3506479)) (node (lf 14027202701) (lf 66524279136309) (lf 1585320401323098192) (lf 3309929)) (node (lf 119307280490633) (lf 811075) (lf 7584194605) (lf 1335326)) (node (lf 1400995) (lf 14832738445) (lf 1121530463204868280) (lf 15369420854))) (node (node (node (lf 110511187370119) (lf 136355548954736) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622121) (lf 66526963769429) (lf 3473729)) (node (lf 5570256915) (lf 136902151184537) (lf 1908965) (lf 3424633)) (node (lf 120407060603027) (lf 98531217821732469624815622) (lf 1657386792259289136) (lf 11677319203)) (node (lf 100617059360903) (lf 16174948553) (lf 17248952513) (lf 16241918016))) (node (node (lf 10403045515) (lf 1378130076700524562) (lf 1117012018828214424) (lf 3342667)) (node (lf 1237015) (lf 35738221977629) (lf 127558852821158) (lf 100065759117336)) (node (lf 103914386137229) (lf 14027399367) (lf 134156727894226) (lf 1876131)) (node (lf 25841543503883) (lf 1744981) (lf 3244301) (lf 1876046)))) (node (node (node (node (lf 9518817198302440800262) (lf 16107913328) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 48934106587159) (lf 3260709)) (node (lf 43433863536647) (lf 1396146124410372118) (lf 6510321693) (lf 3539297)) (node (lf 118209782145159) (lf 141300197728417) (lf 1117024664621449416) (lf 10469621788)) (node (lf 53330676293661) (lf 6241755211) (lf 1693419987324829752) (lf 126455514972206))) (node (node (node (lf 10134560903) (lf 1982565) (lf 10134560903) (lf 10134560903)) (lf 1360113478899417102) (lf 999917878962176150) (lf 3309875)) (node (lf 936836692953890952) (lf 31339772715033) (lf 1859683) (lf 3285391)) (node (lf 119309428007049) (lf 1679561) (lf 130307900154029) (lf 548894)) (node (lf 434221) (lf 1504246261309063238) (lf 958525) (lf 16241836086))) (node (node (lf 1006739467) (lf 106114751783085) (lf 66526963769369) (lf 3178821)) (node (lf 10403111059) (lf 136351858475160) (lf 57731273482311) (lf 3539321)) (node (lf 14698111123) (lf 127008023044231) (lf 141303419347121) (lf 12885426211)) (node (lf 819750800901554310) (lf 1522262859110170642) (lf 3195139) (lf 1785923))) (node (node (lf 13624369291) (lf 16308920467) (lf 121510733439179) (lf 3490127)) (node (lf 30238650343447) (lf 4362575901) (lf 1908841) (lf 117657945423896)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 133605831098546) (lf 1917091)) (node (lf 129204361732267) (lf 6241853525) (lf 3424537) (lf 1982542)))) (node (node (node (node (lf 1204363) (lf 1876064) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 1540279456911376406) (lf 3162411)) (node (lf 11745222791) (lf 100617327796375) (lf 121510666338460) (lf 3342691)) (node (lf 84628054252200188107210772) (lf 869298094524989600) (lf 129207851638955) (lf 10469810204)) (node (lf 12953329821) (lf 14027432139) (lf 136905641238713) (lf 136351119769646))) (node (node (node (lf 11208351879) (lf 15705358438) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 1777753) (lf 3473719)) (node (lf 936845490254872712) (lf 66524816023605) (lf 1053968771944571042) (lf 3457393)) (node (lf 7969822186296669536392) (lf 1876173) (lf 1067481769849749676) (lf 786462)) (node (lf 1876141) (lf 1712209) (lf 7852630109) (lf 117660629778496))) (node (node (lf 5033287691) (lf 132504104607919) (lf 119311441666201) (lf 3293509)) (node (lf 14161240211) (lf 12684976283) (lf 1612345848116297766) (lf 3391869)) (node (lf 51129237069845) (lf 1646665) (lf 1153054011597586608) (lf 639011)) (node (lf 3288670247) (lf 120410819158163) (lf 3293443) (lf 1916995))) (node (node (lf 10537246859) (lf 3557187605) (lf 122610245001371) (lf 3359063)) (node (lf 30238650327059) (lf 106115557073053) (lf 66527500755017) (lf 126454038577176)) (node (lf 1288047087694594070) (lf 15638012041) (lf 13724918087123332661300) (lf 1982627)) (node (lf 11745452171) (lf 7852433429) (lf 3244315) (lf 14362124374)))) (node (node (node (node (lf 1105927) (lf 1982560) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 119311441748119) (lf 3359023)) (node (lf 14027071631) (lf 100617260679318) (lf 14967062742) (lf 3506535)) (node (lf 88520954929289) (lf 1153027619828400288) (lf 1062978719843958954) (lf 131951865233436)) (node (lf 352291) (lf 14832771277) (lf 136904835801273) (lf 117659958689846))) (node (node (node (lf 13356032135) (lf 16108044400) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 66526963769431) (lf 3350935)) (node (lf 1812127763) (lf 94300641436780481642561560) (lf 860261) (lf 3309941)) (node (lf 17044376608787) (lf 47834058006599) (lf 62129454063665) (lf 1916958)) (node (lf 56628003282983) (lf 62128917192783) (lf 2105567) (lf 15369502784))) (node (node (lf 9597722763) (lf 16174686381) (lf 1117012018962530504) (lf 3342663)) (node (lf 86321931657363) (lf 12617859226) (lf 128108608643239) (lf 85772107743256)) (node (lf 85837127663781805736280076) (lf 5973352521) (lf 134706483716307) (lf 1785891)) (node (lf 3288670217) (lf 133605361344659) (lf 3482023) (lf 14362001486))) (node (node (lf 13758734477) (lf 4094074901) (lf 999920078253801626) (lf 3539287)) (node (lf 47830836371463) (lf 35737953509409) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 1318945) (lf 129207314784459) (lf 2039929) (lf 105564793733166)) (node (lf 8633859947400709554314) (lf 14295916693) (lf 3408159) (lf 131955757547606))))) (node (node (node (node (node (lf 286731) (lf 1876186) (lf 286731) (lf 286731)) (lf 4094042157) (lf 14832803989) (lf 3178789)) (node (lf 43433863536651) (lf 1396146674501828646) (lf 53332555767837) (lf 3473761)) (node (lf 118207768879239) (lf 106115557171377) (lf 136905372803273) (lf 100066027552796)) (node (lf 53328528793625) (lf 128657491845258) (lf 1693419988130267224) (lf 11677728814))) (node (node (node (lf 4764852231) (lf 1917157) (lf 4764852231) (lf 4764852231)) (lf 26941189316623) (lf 122609976533143) (lf 3522863)) (node (lf 11879587977) (lf 35737953558569) (lf 1585320401323098144) (lf 3342697)) (node (lf 119309428007061) (lf 696393) (lf 13429734148748914294828) (lf 11677319198)) (node (lf 1466531) (lf 8707854109071898132620) (lf 1153058409375531192) (lf 126456051843126))) (node (node (node (lf 13490135177) (lf 16644980856) (lf 13490135177) (lf 13490135177)) (lf 62125695688745) (lf 53332287332377) (lf 3506497)) (node (lf 5570453523) (lf 105565532897432) (lf 1941733) (lf 3449251)) (node (lf 10537361547) (lf 127008023060679) (lf 13577312604388730732592) (lf 11678277678)) (node (lf 127005875364007) (lf 131955422757064) (lf 141303889133760) (lf 136352327729216))) (node (node (lf 11476787339) (lf 12282388627) (lf 122610379350227) (lf 3359055)) (node (lf 17044108140563) (lf 4362575925) (lf 1044962122311188646) (lf 105563317338136)) (node (lf 121508719730837) (lf 14564270279) (lf 134156727894194) (lf 15435874339)) (node (lf 1342096881098178570) (lf 5973385299) (lf 3293455) (lf 15435874382)))) (node (node (node (node (lf 1138823) (lf 1982682) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 48934106488855) (lf 3309861)) (node (lf 43433863667727) (lf 101717107957927) (lf 121510733455517) (lf 3162467)) (node (lf 819738705199775878) (lf 141300197695665) (lf 130307900334283) (lf 117658213859356)) (node (lf 53330676293657) (lf 7315529805) (lf 141303956283625) (lf 15704899630))) (node (node (node (lf 11208302727) (lf 1982693) (lf 11208302727) (lf 11208302727)) (lf 1360113478899384334) (lf 972895731106496662) (lf 3326259)) (node (lf 936845489046913160) (lf 66524279136297) (lf 13060754226330580041762) (lf 3375473)) (node (lf 6789122479188201341064) (lf 1745097) (lf 132507057627309) (lf 639006)) (node (lf 827437) (lf 1504246261309063182) (lf 893021) (lf 136351656640566))) (node (node (lf 5033271307) (lf 11879702701) (lf 136903762043093) (lf 3195205)) (node (lf 12013723795) (lf 136352328261784) (lf 57731273482279) (lf 3187075)) (node (lf 14698111115) (lf 126458200129735) (lf 132506789224625) (lf 12886237248)) (node (lf 1035927981531652258) (lf 120410953392339) (lf 3227907) (lf 786499))) (node (node (lf 13624500363) (lf 1089971177395601554) (lf 121510733373595) (lf 3539279)) (node (lf 47830836387863) (lf 12953559213) (lf 66528037642343) (lf 14630977560)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 2007157) (lf 16107044899)) (node (lf 11611234443) (lf 5973385237) (lf 3490073) (lf 16643981390)))) (node (node (node (node (lf 1335435) (lf 15435874400) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 1540278906820018198) (lf 3244331)) (node (lf 95667109314694) (lf 101167352135846) (lf 121510666272924) (lf 3359079)) (node (lf 84628054252200188107210760) (lf 1153027620096901296) (lf 129758144512202) (lf 15369207836)) (node (lf 12953329817) (lf 14832738507) (lf 141303956185305) (lf 105565330604086))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 96768768688294) (lf 53332287348821) (lf 3506487)) (node (lf 1204243) (lf 35737953443865) (lf 1089997568963535010) (lf 3482023)) (node (lf 7969822190145161576584) (lf 1876181) (lf 1080994217999302828) (lf 827422)) (node (lf 15302230178) (lf 53331750412365) (lf 7852499005) (lf 14631305280))) (node (node (lf 2885902347) (lf 16174686383) (lf 136903762043033) (lf 3342661)) (node (lf 14161436819) (lf 12013887643) (lf 1612345848116068390) (lf 3416479)) (node (lf 51131384569883) (lf 5436416071) (lf 1085497268139327664) (lf 1335374)) (node (lf 3825541159) (lf 133605361377491) (lf 3326211) (lf 16107044931))) (node (node (lf 11610988683) (lf 7852171315) (lf 120410684874907) (lf 3424599)) (node (lf 47830836371475) (lf 105565801250972) (lf 66527500754985) (lf 15704719384)) (node (lf 1288047087694594062) (lf 8560262142083443769480) (lf 136905641320661) (lf 16643981347)) (node (lf 15772016811) (lf 14564368595) (lf 3326235) (lf 15369683030)))) (node (node (node (node (lf 1006706695) (lf 16643981408) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 122610110881943) (lf 3408175)) (node (lf 14027202703) (lf 1515577) (lf 53332555800657) (lf 3539303)) (node (lf 101715631349911) (lf 581699) (lf 129207784521898) (lf 16241623068)) (node (lf 417827) (lf 15906513101) (lf 1153058410180968664) (lf 14631223350))) (node (node (node (lf 7305658333200028598407) (lf 1982698) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 53332287348761) (lf 3375425)) (node (lf 3422740499) (lf 106115288719513) (lf 893029) (lf 3342709)) (node (lf 17044376608779) (lf 56630151028807) (lf 1657386792527921232) (lf 16107044894)) (node (lf 30239724199943) (lf 62128917192781) (lf 2097374) (lf 126456722931776))) (node (node (lf 10403029131) (lf 16174817457) (lf 977398781112287384) (lf 3162443)) (node (lf 117108525703317) (lf 103366039781530) (lf 128108608413863) (lf 10200793112)) (node (lf 121506840682651) (lf 7047094345) (lf 134706483716275) (lf 1786019)) (node (lf 7046832169) (lf 981902380739747986) (lf 3514795) (lf 1785934))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 990912328639266970) (lf 3318163)) (node (lf 47832447049751) (lf 1441187618913452080) (lf 108807751488355205353373736) (lf 10469228572)) (node (lf 18144022470681) (lf 120410282221707) (lf 66528306077785) (lf 11677491246)) (node (lf 1417261) (lf 14832836821) (lf 3440927) (lf 16242098262))))) (node (node (node (node (node (lf 548875) (lf 15436824678) (lf 548875) (lf 548875)) (lf 3288702989) (lf 16443416725) (lf 3195173)) (node (lf 25840603750407) (lf 1396146674501828630) (lf 6510321741) (lf 3490145)) (node (lf 118209782161559) (lf 141300197728441) (lf 1080992019110461640) (lf 105563585773596)) (node (lf 53330676293663) (lf 1679437) (lf 1693419988130267192) (lf 11677769774))) (node (node (node (lf 2617434119) (lf 16107044965) (lf 2617434119) (lf 2617434119)) (lf 11142049619144025096206) (lf 999917878962176198) (lf 3162419)) (node (lf 14027071625) (lf 35737953558553) (lf 1585320401323032608) (lf 3244397)) (node (lf 101715631349897) (lf 696397) (lf 132507057873101) (lf 12214255646)) (node (lf 1859747) (lf 44535523139655) (lf 958573) (lf 15704965174))) (node (node (lf 109961364447366) (lf 62126769446959) (lf 66526963769417) (lf 3522881)) (node (lf 10403094675) (lf 136352328261814) (lf 2007269) (lf 3473785)) (node (lf 120407060603019) (lf 118210990497927) (lf 141303419347177) (lf 12214255651)) (node (lf 127005338427527) (lf 1728595) (lf 3162371) (lf 639043))) (node (node (lf 13624270987) (lf 16308953267) (lf 122610379350219) (lf 3440975)) (node (lf 30238247673875) (lf 35738221912093) (lf 127558852591782) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 134156727763122) (lf 15436374118)) (node (lf 11745468587) (lf 6241820755) (lf 3277077) (lf 1917006)))) (node (node (node (node (lf 1204359) (lf 16644784248) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 1540279456911474758) (lf 3326245)) (node (lf 9961448981879698046982) (lf 101717107957911) (lf 121510733389981) (lf 3260771)) (node (lf 963853893275631750) (lf 141300197695649) (lf 130307900334251) (lf 14631010332)) (node (lf 10805813401) (lf 5436448781) (lf 141303956283609) (lf 131953073193006))) (node (node (node (lf 13355786375) (lf 16643981413) (lf 13355786375) (lf 13355786375)) (lf 1360112928808026126) (lf 999917878962077846) (lf 3359031)) (node (lf 936845490254889100) (lf 66524279136281) (lf 1594329250314862626) (lf 3408241)) (node (lf 7969714099905612644488) (lf 1876169) (lf 1080994218402152652) (lf 14362001438)) (node (lf 10773348927599370633250) (lf 1504246261309030414) (lf 892989) (lf 12885450816))) (node (node (lf 1812062219) (lf 132503030849709) (lf 119311441764505) (lf 3227973)) (node (lf 14161207443) (lf 12685041835) (lf 57731273252903) (lf 3219847)) (node (lf 981870491076804746) (lf 117661167575174) (lf 141303419117745) (lf 548899)) (node (lf 1035923583015338118) (lf 133605092925651) (lf 3260675) (lf 827459))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 122610245066955) (lf 3277139)) (node (lf 30238247673863) (lf 12953559197) (lf 62129454243913) (lf 10201333784)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 8121131093) (lf 16107462768)) (node (lf 15772000427) (lf 7852499029) (lf 3522841) (lf 14631485526)))) (node (node (node (node (lf 1335443) (lf 1917024) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 122610110882003) (lf 3309867)) (node (lf 11879440525) (lf 101167352135830) (lf 121510263619740) (lf 3424615)) (node (lf 84122774184073) (lf 1153027620096901280) (lf 129758144512170) (lf 126454307012636)) (node (lf 105563922071704) (lf 15906480331) (lf 141303956185273) (lf 12214362166))) (node (node (node (lf 11208417415) (lf 16242229350) (lf 11208417415) (lf 11208417415)) (lf 96768768688270) (lf 66526426882133) (lf 3522871)) (node (lf 1812111379) (lf 66524816023593) (lf 1089999767986790562) (lf 3506545)) (node (lf 7969822190145161560200) (lf 125358554317000) (lf 1974385) (lf 1875998)) (node (lf 1368103) (lf 62127843434573) (lf 7315628093) (lf 12885688384))) (node (node (lf 5033385995) (lf 12953460909) (lf 136903762026649) (lf 3211591)) (node (lf 7748434236364146507923) (lf 12617924778) (lf 1612345298024710182) (lf 3506557)) (node (lf 51131384569877) (lf 5973286983) (lf 1153054011597390000) (lf 14362001443)) (node (lf 7046766631) (lf 120410953375891) (lf 3350935) (lf 1982531))) (node (node (lf 11611119757) (lf 4094107701) (lf 999920078253867210) (lf 3473751)) (node (lf 47832446984211) (lf 1581121) (lf 66528037642313) (lf 131951596797976)) (node (lf 1288047087694561294) (lf 1663051) (lf 134706416615636) (lf 16644333688)) (node (lf 129204361715851) (lf 14832804051) (lf 3391773) (lf 126458199326806)))) (node (node (node (node (lf 4764803079) (lf 15435874405) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 119311441649815) (lf 3440943)) (node (lf 11879424137) (lf 35737953558581) (lf 53332555800609) (lf 3178857)) (node (lf 101715094462601) (lf 614467) (lf 1941613) (lf 136349911810076)) (node (lf 811043) (lf 14027432077) (lf 1153058410180968632) (lf 12214599734))) (node (node (node (lf 10268778631) (lf 16644915320) (lf 10268778631) (lf 10268778631)) (lf 35737416622125) (lf 66526426882121) (lf 3408193)) (node (lf 5570224147) (lf 136902151184567) (lf 958565) (lf 3252619)) (node (lf 1270030489893355530) (lf 56630687948871) (lf 1657386792527921200) (lf 1982494)) (node (lf 56628540203047) (lf 62128917192777) (lf 17249018097) (lf 15705047104))) (node (node (lf 11476770955) (lf 1080969475564880044) (lf 1117012018962530456) (lf 3244363)) (node (lf 116558434312338) (lf 11946770586) (lf 127008828350631) (lf 10939990040)) (node (lf 103914386186381) (lf 5436416009) (lf 134706483585203) (lf 786467)) (node (lf 7046897705) (lf 1089988771796639890) (lf 3547567) (lf 786510))) (node (node (lf 1171471) (lf 1499191) (lf 999919527894007962) (lf 3375457)) (node (lf 100615582834835) (lf 1441187618913452064) (lf 136905372803303) (lf 10469269532)) (node (lf 35736342749213) (lf 129207314768011) (lf 66528306077753) (lf 11677581358)) (node (lf 3288703019) (lf 16443449557) (lf 3473695) (lf 136353804124246))))) (node (node (node (node (node (lf 286739) (lf 1917146) (lf 286739) (lf 286739)) (lf 7315267629) (lf 1761367) (lf 3227941)) (node (lf 43432789794823) (lf 1396146674501730326) (lf 53332555702301) (lf 3514795)) (node (lf 118209782145171) (lf 141300197728433) (lf 1117020816129425608) (lf 10469531676)) (node (lf 53328528777241) (lf 5436448843) (lf 1693419988130136120) (lf 15369355310))) (node (node (node (lf 9597689991) (lf 16108003440) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417126) (lf 8191327264458147414166) (lf 3277107)) (node (lf 792721504878035080) (lf 66524816023607) (lf 1585320401054597152) (lf 3309933)) (node (lf 119309428072601) (lf 11953940565911115726914) (lf 132507057873069) (lf 12885426206)) (node (lf 434217) (lf 44535523106831) (lf 958557) (lf 131953610063926))) (node (node (lf 1138699) (lf 62126769446957) (lf 53332287234073) (lf 3547567)) (node (lf 12013707411) (lf 1116998273120780440) (lf 1892455) (lf 3506553)) (node (lf 14698127515) (lf 127007083520135) (lf 132507057856721) (lf 12215148598)) (node (lf 127005875298439) (lf 47834460741651) (lf 3187075) (lf 14362001475))) (node (node (lf 11476885643) (lf 133602945163411) (lf 122610379350171) (lf 3457359)) (node (lf 17044108140551) (lf 4362575917) (lf 127008761233574) (lf 10201186328)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 1099011914909499570) (lf 1916963)) (node (lf 96218878664843) (lf 7852433491) (lf 3375385) (lf 16107044942)))) (node (node (node (node (lf 1335431) (lf 827488) (lf 1335431) (lf 1335431)) (lf 11611234445) (lf 1540279456911474710) (lf 3309863)) (node (lf 11745222795) (lf 101717107859607) (lf 121510666338508) (lf 3309923)) (node (lf 1253401) (lf 141300197630113) (lf 130307900137643) (lf 10469769244)) (node (lf 106113677893785) (lf 7315628109) (lf 141303956283577) (lf 16241770542))) (node (node (node (lf 10134610055) (lf 16644874360) (lf 10134610055) (lf 10134610055)) (lf 97318524477583) (lf 999917328870719638) (lf 3424567)) (node (lf 936845490254889096) (lf 35737953542169) (lf 133606435250403) (lf 3441009)) (node (lf 7969822190145161576596) (lf 1745101) (lf 1080994218402152620) (lf 1785886)) (node (lf 1417379) (lf 1504245711217672206) (lf 761917) (lf 12885540928))) (node (node (lf 2885804043) (lf 12953460911) (lf 136903762043081) (lf 3260741)) (node (lf 12013756563) (lf 12685041819) (lf 1612345848116297798) (lf 3375485)) (node (lf 1286173) (lf 126457260597382) (lf 1153054011597586640) (lf 1335363)) (node (lf 1035927981061849222) (lf 133605361361107) (lf 3285391) (lf 15435874371))) (node (node (lf 1207006484530044938) (lf 4094074931) (lf 122610245066907) (lf 3342675)) (node (lf 47832447000599) (lf 12684992669) (lf 62129454243881) (lf 15369175064)) (node (lf 17044242358287) (lf 14564270217) (lf 8121131061) (lf 1982499)) (node (lf 129204227498123) (lf 6241820693) (lf 3162395) (lf 14362083414)))) (node (node (node (node (lf 89070240874630) (lf 16107044960) (lf 89070240874630) (lf 89070240874630)) (lf 15906250925) (lf 119311441748167) (lf 3326251)) (node (lf 10805698697) (lf 101167352037526) (lf 14967070935) (lf 3457383)) (node (lf 101715094462613) (lf 1153027620096835744) (lf 129758144315562) (lf 15704752156)) (node (lf 319523) (lf 13758980237) (lf 141303956054201) (lf 12214452278))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 96768768655502) (lf 53332287348809) (lf 3326265)) (node (lf 3422724115) (lf 66524816023577) (lf 827491) (lf 3539313)) (node (lf 1269787) (lf 1630279) (lf 62129722499121) (lf 15435874334)) (node (lf 30239724216359) (lf 53331750412361) (lf 1711431637323710524) (lf 12885729344))) (node (node (lf 5033517067) (lf 132504104607917) (lf 136903761928345) (lf 3227975)) (node (lf 10182981059645284720658) (lf 12617924762) (lf 128108608643271) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 7047028807) (lf 1153054011328954544) (lf 14362632278)) (node (lf 3825606697) (lf 133605092909203) (lf 3449251) (lf 16643981379))) (node (node (lf 13758603405) (lf 3825639445) (lf 999920078253867162) (lf 3490135)) (node (lf 30238650327047) (lf 35738222010417) (lf 108807456308923179341512744) (lf 16241590296)) (node (lf 1288046537603203086) (lf 1486229663507824650) (lf 136355885383892) (lf 100067235512366)) (node (lf 15771984011) (lf 16443416787) (lf 3359007) (lf 15705227350)))) (node (node (node (node (lf 1543626759) (lf 15436914790) (lf 1543626759) (lf 1543626759)) (lf 8707709976289488486540) (lf 122609976631495) (lf 3457327)) (node (lf 14027071629) (lf 31339772813337) (lf 53332287299617) (lf 3211625)) (node (lf 101715094446217) (lf 680003) (lf 7584194637) (lf 286750)) (node (lf 1368227) (lf 15906611405) (lf 1153058410180837560) (lf 12214640694))) (node (node (node (lf 13490004103) (lf 16242311280) (lf 13490004103) (lf 13490004103)) (lf 62125695688749) (lf 66526426882073) (lf 3440961)) (node (lf 3422773267) (lf 136901614297241) (lf 1876195) (lf 3375481)) (node (lf 10537361555) (lf 98531217785703672605851654) (lf 1657386792527724592) (lf 16643981342)) (node (lf 88858040197222780681601030) (lf 16174948557) (lf 17249018049) (lf 131954281152576))) (node (node (lf 13624254603) (lf 1466419) (lf 1117012018962432152) (lf 3293515)) (node (lf 116558702747794) (lf 1548349) (lf 127558852821190) (lf 95667712540696)) (node (lf 121508719763613) (lf 7047159881) (lf 133605898215603) (lf 1335392)) (node (lf 1400875) (lf 1089990970819895442) (lf 3383707) (lf 827470))) (node (node (lf 25840603750411) (lf 31339772796951) (lf 1810525) (lf 3408225)) (node (lf 118207768879251) (lf 1441187618913386528) (lf 132506789404873) (lf 10940022812)) (node (lf 53328528793629) (lf 119860459298954) (lf 66528305946681) (lf 117659421818926)) (node (lf 4094009387) (lf 14564368533) (lf 3490079) (lf 1785952))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd2422c3b90751 0x1b5c349484786d2 0x17da425c63b1093 0x213e31d884d8dae) (w 0x1b0c30e485182e2 0x206a42ac69510a7 0x18ea42bc81309d6 0x112437a48598dae)) (q (w 0x191242dc841102e 0x1b0c2fd46458bba 0x176c321485d8d2a 0xb5a42fc5ff0602) (w 0x1b0c3604861826e 0x1614432c63f10c7 0x1b0436186ae90cf 0x21ae25784de90d3))) (q (q (w 0x1862436c4510669 0x1b0c340486f8dae 0x129c439c6c110e3 0x129a43bc58710eb) (w 0x13ac2c14879830a 0x21f6426867c90f7 0x1b5c35f487f82ea 0x220e36b867c9103)) (q (w 0x133c442c8490d7d 0x18fa443c4eb10f6 0x176434b48898d86 0x216642c86189117) (w 0x1614446c8810c59 0xe44423488f8506 0x224e36b86aa9123 0x225607e82670529)))) (q (q (q (w 0x8e244bc5dd0c01 0x6f4113489983e6 0x22760ef82d89137 0x18640b98229026e) (w 0xa522fbc5df0bee 0x70414b489f84ca 0x91418048a18202 0x187c35985fc9147)) (q (w 0x229e0f98722914b 0x1392454c1030859 0x9a400b48ab838a 0x1b2c31248ad8346) (w 0x22be15382828c4b 0x2182349c8930d25 0xbf40b9886185be 0x177c2ec863b0bfa))) (q (q (w 0x5d22efc6190c3e 0x138230cc18301d2 0x168a458c4fd0386 0x213c0ba48b388a6) (w 0x1d5c00b48b585fe 0x22e63438684916f 0x1acc33348bb8c86 0x22fe3438668917b)) (q (w 0x175c31748c18c42 0x231643e84a49187 0x231e36886d30c79 0x23260a08145002d) (w 0x50c3adc75b002d 0x5a465c147027e 0x1d7c00b474b8e96 0xc9c2ea86528ebf))))) (q (q (q (q (w 0x113443648cd8c1a 0x233e1e9842490db 0x8ac30fc5d90c3d 0x1d8400b48d18c82) (w 0x1b5c3164761866a 0x2196432858691a7 0xa1c46ac8d30c75 0x23662ed863291af)) (q (w 0x19ca46dc5ff050e 0x237e2fd88dd8d86 0x1b5c33848e18822 0x17ea472c6bf11c7) (w 0x177435b48e79186 0x236414448e98a82 0x1d1c00b48eb8bfe 0x17762ee86228e8f))) (q (q (w 0xc5a476c8dd0cc9 0xa9c3fe48ef8492 0xa62478c7b10f32 0x10e43d548f38386) (w 0x19f247ac79d0f32 0x1b4c36848f791c6 0x176e2ed85fe8da3 0x1e743da82a71035)) (q (w 0x1fcc3ab81b28bff 0x9842e786268eaf 0x192419345cf8c12 0x6b42ea860c8c13) (w 0xc9c13b86530bab 0xc4c10582d48c1b 0x13142b148f985d6 0xb5247ec4bf11f7)))) (q (q (q (w 0xbfa47fc2d700ce 0x7c43af49019176 0x68c14c49038f06 0x7cc1194905833e) (w 0x24260f98516920f 0x1452485c0cf002d 0x234417f490d895e 0x244636b8662921f)) (q (w 0x24561d689138cfa 0x15a248bc4310821 0x1a542694919895e 0x247645e85fc9237) (w 0x1fd22ebc5d71235 0x18ba48dc7f909fa 0x95c18b485390a6 0x24864708174923f))) (q (q (w 0x8e2491c6c30cc9 0x99439e49258386 0x24a61748700924f 0x5d2495c4eb09a5) (w 0x1d0c00b485f90be 0x24164828016925b 0x15823a9c753002d 0x5d2497c4bf098a)) (q (w 0x732498c22b114a 0xdac28341cd833e 0x1672499c5550aa2 0xa5249ac4c1098a) (w 0x155a49bc0fd04c6 0x1ac249cc36906da 0x10e43c8493b8bb2 0x86c28b493d8efe)))))) (q (q (q (q (q (w 0x18c053493f841a 0x6f4402494180ba 0x21b421349438f36 0x251e2aa873a928b) (w 0x8b2298c4c30a61 0x1b2c2e2494990a6 0x6b400486031297 0x253e2248586929b)) (q (w 0x254641e82a70f79 0x254e114885905fd 0x17162e385c50011 0x171e143888d0b11) (w 0xbf24aac3f50929 0xb5c31d895785be 0xa9415386f892b3 0x72e0cf81ca92b7))) (q (q (w 0x25763bb82a70ef1 0x161a44ec2df1139 0xab44a7495f855a 0x25860de84d4929f) (w 0x12ce0d284bf0965 0x146a4b1c5d90c61 0x146a4b2c06700d2 0x16224b3c06300ca)) (q (w 0x224c331496989d6 0x1ac42ec86409127 0x1ac615387268bb3 0xbf44b5c8d50509) (w 0x25be0a4847692db 0x25c610682130469 0xf724b1c9630d2d 0x222417e497387ee)))) (q (q (q (w 0x6f4141462f8c5e 0x196e365865a9113 0x11f24bac2ad0f85 0x1b0c34a497787a6) (w 0xd401c842e92f3 0x25f61fd833492f7 0x153a440c8810cc5 0xfd419a497f8a0e)) (q (w 0x260e21f85869303 0xa1a4c2c25f05b9 0x166a4b1c4d312c6 0x187c11449878a0a) (w 0x188e47486229313 0x5a474c1cd0531 0x252c32446dd8dba 0x1fa24a5c3270012))) (q (q (w 0xb2418a498b8aca 0x263e2548562931b 0xb724c8c2650531 0xbac16c499384ca) (w 0x233646681ac932b 0xd32258c4bf0961 0x2404251499786c6 0x124419784929203)) (q (w 0x124e34386b48923 0x22a24ccc3d30851 0x10042b048a990da 0x26761e784771337) (w 0xc024cfc43b0945 0x1e444ae828511aa 0x6b24d0c7770ef2 0x128a2e7c2730b9e))))) (q (q (q (q (w 0xe4c23b49a390fa 0x3ac0b849a588fa 0x26a61328568934f 0x13924d5c4dd0965) (w 0x15824d6c36b06c2 0x1a41c049af895e 0x5d24d8c47708ea 0xbf24d9c28511ce)) (q (w 0x219417e49b585d2 0x26de27e855690cb 0x23dc25349b98b72 0x63c18a49bb8822) (w 0x26fe0358380937b 0x24e42a8852b0669 0x270e43e84a69383 0x21d42c449c582e6))) (q (q (w 0x238243ac4eb0892 0x271e4d380eb0876 0x272619a83cb06fd 0x2c405680270089) (w 0x124e24986849397 0x14ea4e6c2650ac5 0x1df24e7c4ed077a 0x274633e84a50772)) (q (w 0x15cc0d985270a11 0x27562bb856093a7 0x146c4ebc37d0f01 0x14ca4ecc1f7095e) (w 0xc5418c893f04b6 0x244c1d449db8b72 0x236433b49dd894e 0xa124efc28511b3)))) (q (q (q (w 0x96c3bc49e191ce 0x261c29381b293c7 0xa124f3c5b913cb 0x133c274859d0536) (w 0x19dc34386330d32 0x1ddc2dc89e98822 0x3bc36f49eb84be 0x1dfc19e89eb08aa)) (q (w 0x12a44f384310896 0x1d0c2b985610aca 0x27ae3c487770f0e 0x21c633988710945) (w 0x3ec380841102fe 0x11fc245833d127a 0x11ec3bf87830e46 0x1df44f58781092e))) (q (q (w 0x27ae3bb89d90f12 0x279a4f6c9c302e1 0x14ea4f7c5730896 0x125c3c049f18772) (w 0x27a607789e893e7 0x279c21884550dbe 0x1d0c2b9856504be 0x1ddc3c485b90f0e)) (q (w 0x27de470817093eb 0x4dc39189f981f6 0x27f607d872293f7 0x1c024ffc1830e45) (w 0x1d0c0bf84991192 0x24f44fd88c98e46 0xcf44fa87830efe 0x12a43bb89f30efe))))))) (q (q (q (q (q (q (w 0x1df44f580670a36 0x27ba4f5c9d90f12 0x264a4f7c573135e 0xedc25349f583ee) (w 0x28060bf870093f7 0x1c8a501c9f513d5 0x1e0c36f89ff138e 0x1d0c2b989e708aa)) (q (w 0x1e2419e81370f0e 0x7540df49ff93b2 0x1a1c34c84d5099e 0x19bc1e4840d0cee) (w 0x174c33d86390c1e 0x3e407980090ba2 0x1c8c4fb87410ef6 0x1df419e8137008e))) (q (q (w 0xf843c1893d0efe 0x19c28d84a904fa 0x1e0a0dfc9d90f12 0x1df44ff81bf1192) (w 0x27ac4f9877f1406 0x7560c186de837f 0xb720dfc9d7037d 0x183e45685690a1a)) (q (w 0x5c30781490f01 0x276a0dfc743037e 0x5e40c58779057a 0x4dc4e3460f8f0e) (w 0x183c3c0847b0e46 0x1dfc3be833d0f06 0x183c4f487768c1f 0xfec36f877d067a)))) (q (q (q (w 0x97c4f3843108aa 0x15842b2877f0952 0x1e1c3a1857313de 0x183e3c485b9065e) (w 0x6ca464c2ed1379 0x99428682d5127e 0x194c19349bd9352 0x1d0c4de87768ca7)) (q (w 0x28040b849bd8f0e 0x128a4ebc137028e 0x276623f848b1402 0x17ec4ec89d708f5) (w 0x19cc36b86c30cfa 0x1c8c07d84110ce2 0xcf449e89bd0932 0x27cc3c1877d0efe))) (q (q (w 0xdfa307c7890c1e 0xbb438049bd865e 0x161c2db895d0912 0x19c436b86bf0d9e) (w 0x3ec16c841105be 0xcf449e89a90eee 0x1dfc3c1877d0e46 0x1e444de849708e2)) (q (w 0x143c2b0856b0ae6 0x14743c4860f0a16 0x1382287c1bf0016 0x274c307c4df0072) (w 0x143c367c4af0ac2 0x6fe3c38743037e 0x1622287c4a90a35 0x274e27584cf110a))))) (q (q (q (q (w 0x128c441c8830c59 0x1de44ae8185050a 0x62c4dd49db8eee 0x1a4c26749e781de) (w 0x13ac1dc89e98a76 0x27be343867693d7 0x10924fbc1f71159 0x52c00b49ff869e)) (q (w 0x5c2500c743019e 0x28042b2487d90fa 0x1e0423e84750802 0x21a429d4a01837e) (w 0x1e34275887b10d3 0x19144da4a038f12 0x191c31a4a058d12 0x100445685668c6b))) (q (q (w 0xdf43a1801712de 0x6fc500850b0f02 0x109401b84288acf 0x281e4f386de9403) (w 0xa6c502ca050945 0x14143bc85a10312 0x1c043c389870b7e 0x28242de89e49413)) (q (w 0x27aa4f2c7870e86 0x1e0c3c6877d067a 0x16dc2be82fc9413 0x190c34c86d5099e) (w 0x128c19e86850d0e 0x1de449481890efa 0x147450485bb0b82 0x27943c887830e02)))) (q (q (q (w 0xa122bec7830f12 0x18b43bb86d593fa 0x168436b829b057e 0x1de40c4850513a2) (w 0x16ec2de85bf0f1a 0x1b7c12f87010f0e 0x12a42be893d0876 0x28042b085650efe)) (q (w 0x122c1fd84010f06 0x159c0df847508fe 0xee4501457d8f02 0x614432462d8f1a) (w 0x25740a387231252 0x170413289d18ef2 0x15cc3c8893d0c5a 0x16ec3c1851d0ad6))) (q (q (w 0x26743be83fd1402 0x15f428585610ad2 0x159e2b381bf0f02 0x15f629d84930941) (w 0x17ec4ec89d708ed 0x19cc36b86c30cfa 0x1c8c07d84110ce2 0x18d4144462d8eee)) (q (w 0x11d4034890a8ce3 0x15a42008781133a 0x159c25786cf0ac2 0x6fe0df87870e86) (w 0x14fa2b3ca0113fd 0xd40e646738772 0x1c02367c293052a 0x1d0c0d9490b828e)))))) (q (q (q (q (q (w 0x279619a852913b3 0x1c8a0dfc787037e 0x280e25289ff830a 0x1922504c0fb02e1) (w 0x1926193868b0d96 0x5e40c283170ef1 0x13ac2674a0b8b72 0x27663c389d8941b)) (q (w 0x2c2507c0cd0529 0x19341934a1182f2 0x1e041e789e48c9b 0xd320dfc1bf0f0e) (w 0x137c4f2c4e10072 0x285628484de9427 0x285e27e85bd0b35 0x3fc0eac1d50e45))) (q (q (w 0x128250cc743002e 0x276250dc41111ee 0x7b40d94a1d83da 0x1d0c3c083790a2e) (w 0x287e0df8787066a 0xcec328c651064d 0x12a430584cf0cf6 0x15bc0eb8561035a)) (q (w 0x16242a0856b0ada 0x1b1c34c86b510f6 0x128429086850d0e 0x15b61dc84eb0afa) (w 0x160a342c37908e9 0x5fc2514a2190e6 0x289612c81b29447 0x191c070860102e9)))) (q (q (q (w 0x289e48984a48c03 0x159a48ac915094d 0x6144f14a298896 0x28ae0a5847c93c7) (w 0x11f2516c0eb0e45 0x281a517c51705a6 0x1b52503c43108aa 0x1ddc50385a10536)) (q (w 0x1a6426784e904ca 0x19a435986870c62 0xcf41dc88450cce 0x12a451783750efa) (w 0x15cc2b2825f0ac2 0x1e343bc8a290efe 0x16ec2de85bf0f06 0x287c3c481bf0f02))) (q (q (w 0x3ac0c189ba8ccf 0x10c422a86df0cd3 0x1e1c3c689870772 0x133a36ac789067a) (w 0x1a1c2a7869909d2 0x10444dd86770762 0x115436f80eb0306 0x3ec14246778862)) (q (w 0x97c1328777140f 0x133c34b86b30c62 0x166c2cf84e90536 0x1c8c19e86d50cee) (w 0x125c3bf87830efa 0x12a433385b90f02 0x6fc2b985610aca 0x21ea333ca1f0f12))))) (q (q (q (q (w 0x15f233bc8451102 0x1ac1bf46978a3e 0x1e32359c5150a26 0x1a5a36ac789141a) (w 0x15b6275856d0772 0x221a34bc3fd0acd 0xcf42b689eb0b62 0xcf4132862c8adb)) (q (w 0x24f43be862d8f02 0x199c50f85650f06 0x2772440c77f0f12 0x61428385530762) (w 0x51c17987230426 0x18b42b4851105aa 0x199c50f81bf0f0e 0x1de43c4833d06ea))) (q (q (w 0x1e343c085bb0b82 0xcf43c1893d0cee 0x11d423b83750efa 0x287c440856b0802) (w 0x1e043c486670f22 0x248c34a462d8efe 0x1e3436a88450d2b 0x1c8c0c189ec9103)) (q (w 0x220419b842f01c2 0x11dc36f8375026e 0x10c41fd886d08ea 0x1e1c3be85670772) (w 0x1e0c3338791065e 0x12a450f87810c5a 0x276a443c78d0ac2 0x274439180e90b4e)))) (q (q (q (w 0x11dc36f82650eee 0x159c21883fb10da 0x170412f832f0f0e 0x199c3c88565110e) (w 0x1e0431687830b76 0x287c3168697143e 0x1dec2b6878c8c5b 0x158425487850e82)) (q (w 0x1e1c49946978f12 0x24f434b8887944a 0x1e1c3a1877d0f06 0x18b43bf85b90f22) (w 0x144a34bc1bf0cce 0x15b433b84a906ea 0x221c3c6456d867a 0x1d043bd877d0ada))) (q (q (w 0x1e243c387850e86 0x15ac3c1893d0b72 0x1e44316877f0d2e 0x24ca2b6c667037e) (w 0x15b2333c78713c6 0xb5a2b6c62d13e6 0xcf4422462d85da 0x24f427485828cef)) (q (w 0x5a34bc7911426 0x125c2148a010196 0x198c36b86bf0d2e 0x1d0c3be837f108a) (w 0x285419b878d06ea 0x2672331c06b0f0e 0x129a36bc56905a6 0x1a0450585550762)))))))) (q (q (q (q (q (q (q (w 0x1b040d986c30416 0x125c49e86970e46 0x1e1c1bf86d70b72 0x198c3a1806b059a) (w 0x1e0c19783fd0ae6 0x24342b485610ad6 0x15b40df84af0a26 0xcd41bc87808cc7)) (q (w 0x12bc28987870cc6 0x16ea2b6c56d037e 0x13f42a746638b7a 0x1b06472840c8d2f) (w 0xc0236bc2b710c9 0xd41494743854a 0x1a41bf4887852a 0x274606380de9247))) (q (q (w 0x722258c1a50961 0x13142ba41c9833e 0x12d60d284b48aeb 0x7e2135c1a304d5) (w 0x67c0e741f98342 0x27ae2628576839f 0x1422282c4c10a09 0x130c29945098982)) (q (w 0x14b6261852c8a67 0x141a297c4c30a5d 0x125c4bb45078982 0x15de200857692ef) (w 0xd0227bc4b909ed 0xc741bb43418636 0x78e0cc81e286ef 0x13ea27cc4b909f1)))) (q (q (q (w 0x12f42b844fb8972 0x9860cd82608ae3 0xf22291c4bb0a45 0xc6c19f43c9863e) (w 0x12ae0ce84aa867f 0x173a256c19d0959 0x10ec4f345cf897a 0x3e00781b293cf)) (q (w 0x222e8c5d10011 0x172400445d38ba6 0x172e2e580088b93 0x6b2004c5cd0011) (w 0x18140d645cd8c06 0x181630381ac8c07 0xc9a0d6c60b0359 0x193c19346078c96))) (q (q (w 0x17d636985f4864f 0x17aa2f4c6c30bd1 0x191c2f645eb8d0e 0x182e365868a8bdb) (w 0x18422f7c6cb0bdd 0x1b342e446118d96 0x180e36686028b93 0x195a303c6cd0c0d)) (q (w 0x1af42e546478d7a 0x181635e86048b97 0x1a32325c6bd0c99 0x1aa4004464d8d52) (w 0xc9e35483268013 0x197a2f1c67b0bc5 0x19ec2e8464f8cf6 0x194633d86508ba3))))) (q (q (q (q (w 0x185a2f9c6390be5 0x18e431546178c72 0x18de31c86368c57 0x5a2e9c6390ba5) (w 0x69400b419f833e 0x6860d08016834b 0x5a0d1c1a3002d 0x1d3c00b41af835e)) (q (w 0x195e39080168c73 0x5a32fc765002d 0x1db400b467b8ee2 0x1a2e37f80168d0f) (w 0x5a346c775002d 0x4c0d940178ed2 0x5600a81b28027 0x12b20d9c3210955))) (q (q (w 0x12dc0d944ab8642 0x12ae25b84aa8367 0x15da256c4bf0969 0x66c2e744b5898a) (w 0x15de0c189c6896f 0x19422e7c4c3001d 0x21ea21ec43d086a 0x3c0d146a98d82)) (q (w 0xe7c2aa46bd8026 0x13c427988cc8d83 0x3406688e88d87 0xb5c10681f88d97) (w 0x4406886cd85ba 0x1bfe2ec853e8da7 0x266a390c5d10c51 0xfdc2b4474f87ea)))) (q (q (q (w 0x24740b947658ac6 0x17523b6c3af0ed3 0x15cc50b477185ce 0x266e17883168eeb) (w 0xbfa4e3c0d307b5 0x97c4c746ff8dfe 0x242e4da890a931f 0xea24f9c349085d)) (q (w 0x28418b4a1f866e 0x59a512c2ed02d2 0x8442994a2981b6 0x10b2518c51b145f) (w 0x231c2db4a3381c2 0x28d6077840e918f 0x1a8251bc031033d 0x194435346a18ca2))) (q (q (w 0x1a7c27b46a78a46 0x32449646038c06 0x24b234fc4291402 0x11d423b80c900d2) (w 0xea251cc4291402 0x147c4664a3b917e 0xb7c18a4a3d8a42 0x95c1758316947f)) (q (w 0x290e09b81709483 0x29161e2837508e9 0x291e18085d90a81 0xb5a365c0d30d95) (w 0xc5a524c13704be 0xcc2174a4b8476 0x293e274854e949b 0x2762528c2fd0ef1)))))) (q (q (q (q (q (w 0x62c17e4a5384b2 0x148e352852294ab 0x1a961a184ff09bd 0xc5a52bc9ff0ef1) (w 0x12bc3524a5984b6 0x15541b585508d4b 0x170412d855694b7 0x297e2e08a5694bb)) (q (w 0x144a530c4af13a9 0x28b436f4a63895e 0x14400f85d2945b 0xf22532c3ad0752) (w 0x299e2068411017a 0x2f41e48a650cdd 0x21aa05ec40d0822 0xc9a534c1bf09fe))) (q (q (w 0xf14336856d06a2 0x1dec3c2840d14ce 0xf3c2b64a678f1e 0x24b2535c787066a) (w 0x16c42c14a6d868e 0xde428945b18a76 0x1441bb4a6f8a4a 0x2a2538c3ad0752)) (q (w 0x40c0ea4a73872e 0x4244f941d59432 0x125c1e98a3893e7 0x28e62ea86a29433) (w 0x298c53ac37914d5 0x29de4358a6909fe 0x5e402e80630151 0xd841a384a3125a)))) (q (q (q (w 0x23740df868106ce 0x11a42068a630a36 0xcdc25783c507b2 0x25dc0a2849480bb) (w 0xbf445d84a2828b 0x2984195856c94f3 0xdb42124a7b8f0e 0x29f62b6834310d6)) (q (w 0xdf4194832b0289 0x11e20a2c3d30ada 0x11ea53fc14b06fa 0x1982540c14b06fa) (w 0xdd41d54a6594ca 0x11dc4eb87229507 0x238c4fe840f078a 0x27f6344867d112e))) (q (q (w 0x146c0df81f714d9 0x29aa542c4af14c6 0x2a141bc837d14da 0x29b653b8a7b07b2) (w 0x6fc10883290a65 0x29de2578a630a36 0x169c20788e50b05 0x27f439184a101f6)) (q (w 0x139c27481c70eee 0x29ac496834710d6 0x29dc236837906fa 0x1e4453d83c507b2) (w 0xee4257893d0efe 0x23963c78a6d0f1a 0x1745318a6914ed 0x24f43bf8a7b08d2))))) (q (q (q (q (w 0xd94270405d88fe 0x17447249fd89ce 0x27aa02ec78b0f1e 0x1594258856d0656) (w 0x1dda472c2651352 0x1c8c0bf88e513f2 0x11dc09b81470e02 0x1e3c02e8789067a)) (q (w 0x2392534c77f127a 0x133a472c78f00ba 0x2754254850b149e 0x1e1c3c5856d0656) (w 0x19dc1d4878d0762 0x222c4eb847b06ea 0x19e433a8897117a 0x23943bb80fb0822))) (q (q (w 0x24f453485b90e46 0x1743c4833d0f1e 0xf9c43d48e58efe 0x238c43180bd081a) (w 0x128433e86811222 0x15921f3c33d0772 0x276a4ebc265096a 0x1c8c16e80fb04be)) (q (w 0x16ec2e089d50a22 0xcac24a814708fa 0x1e1c3c5856d0652 0xf9c3c689d70eee) (w 0x1e443bf878908fe 0x174472877b0e82 0x155a4edc93d0f1e 0x133c25184e913c6)))) (q (q (q (w 0x275444586810952 0xcac33a88dd0762 0x3ec2b684111436 0x1e1c4eb87770f16) (w 0x1c8c23f893d0efe 0xf9c3c689db0b72 0x1d043bd88e508fe 0xcf43c7893d0f22)) (q (w 0x23963bf805d0f12 0xb7428889eb0ac5 0x288a4edc26508f2 0x51c38087230912) (w 0x293e2d384a29447 0xbec0bc823b015d 0x25742c385a905fa 0x1afc33c86450ef2))) (q (q (w 0x64403d4a6991c6 0x296c05780ab0a4e 0xfc53485c104b6 0x29ac3c6807d0762) (w 0xde433b83af0752 0x24b423c89db06ea 0xf641e7879114fe 0x1e2c33a88bd0f1e)) (q (w 0x103446e86811446 0x1e2419e88e5078a 0xfe49e877f00ba 0x13a425383b10a9d) (w 0x143436a84cf0cce 0x27ac16e85630952 0x16e43c4879104ca 0x25742748a5c80f7))))))) (q (q (q (q (q (q (w 0x169c1d885870b06 0x237434084a3094e 0x199a36ac8e30d7e 0x1e4436a89d90a4e) (w 0x199e39185b90f16 0xee427585b107cd 0x1c8c03d86670f1a 0x1dec3c58a23007e)) (q (w 0x1e3c1e787910e82 0x1a0433a893b1116 0x103447186bf11ba 0xcf449e88e5078a) (w 0xfe3bf805d0f12 0x11fc2518a5f0b75 0xf9c3c688dd0d02 0x103401f847f08c6))) (q (q (w 0x1e2419e88e5078a 0x1e443a0877b00ba 0x1aca01fc93d0efe 0x1762578a630726) (w 0x10b201fc03f0f01 0x19f4511407b8692 0x10bc0708171109a 0x2864218856d06c6)) (q (w 0x51c380817f026e 0x125c1e984770e46 0xf9e01f878f0f16 0xb722d8c8c502e1) (w 0x2682333c345115a 0x153c11d85c1130a 0xdb407081d50aa6 0x199c212842f06d2)))) (q (q (q (w 0x51c4bb85110a16 0xca419589d5092a 0x275c3c5856d028a 0x1b561e984970f0e) (w 0x75436f82ad10e9 0xcdc212842f08a2 0x51c4bb83751102 0x1e244ea84950952)) (q (w 0x29f40a283290656 0x275c3bb878b0ada 0xf4c24b87910f0e 0x1e3c36a878d0772) (w 0xb6201fc03f07ce 0x1e020eac1f70286 0x441ed403f807e 0x34c36943e786fe))) (q (q (w 0x1b4e435878888a3 0x146c28981ed0a65 0xbac0f682d88dab 0x220628f853a8f23) (w 0xdd423c43b5876a 0x23961c08478918b 0x1e0a49ec2650525 0x122c19a403f807e)) (q (w 0x96c18c495d891a 0x146c1cf8a2e930b 0x196c30449a18a26 0xe2432dca710c13) (w 0x19dc21b833d13b7 0x13e21f4c3e90772 0x224c29f4a238d42 0x137c01c81c89127))))) (q (q (q (q (w 0x10c42cf4a2f89c2 0x294e529855094bf 0xcd2534c5030669 0x1ea536c44f0896) (w 0x10cc2504a7b8212 0xd8c5094a7d8902 0x115419a4a8589be 0xb0418c4a8788ae)) (q (w 0xfec1cc88469513 0x2a2e2ba859e908f 0x2a362df82c10b45 0x14fc1af81db1445) (w 0x50423b4a238a76 0xb64067826a951f 0x174c3304a9185aa 0x2a5629389d89527))) (q (q (w 0x98c14c4a5394a6 0xfdc26d842a952f 0x4142d1859f052e 0x105c2b64a99857e) (w 0x21ac2578363150a 0x2a6e1d88554882f 0x2a762b683650849 0x2a7254fc2590aa9)) (q (w 0x29da54ec3d3092e 0x15a253ac50114ea 0x3a40b84aa187b2 0xe7c1ca84749547) (w 0x2a9e070842e954b 0x1e2a554c26505ad 0xfc1e9844f0ada 0x29c2555c78f0f02)))) (q (q (q (w 0x12a42894aad8772 0x103433a888b099e 0xde45318789067a 0x15b40df8a6b078a) (w 0x13a41b6878b0f02 0x2aac3bf878f0862 0x1b7c3348722955f 0x2ac6218856d08ae)) (q (w 0x16ac53889cf0c11 0x19dc2508a7d0712 0x237445e893b0d02 0x2ac41e2840d0cea) (w 0x1e0c3bd87850772 0x105c3c4833d0862 0x1dfc3c7803f155e 0x115c51646099556))) (q (q (w 0x103420883c50ada 0x2a542a74a2d8862 0x1e3c2b68369152b 0x2702558c03f0b7a) (w 0x129c4ec872313c6 0x2a523c3c4310f0e 0x2ac41f987870762 0x16f451688dd0d02)) (q (w 0x1e2419e86090f1a 0x1e3c3c1803f082e 0x105e5578aab0efe 0x278c3bc82f11415) (w 0x18264ec8723030a 0x1e2a3c3ca7d0179 0x16fc52b4417882e 0x1b4a4f1c59b1383)))))) (q (q (q (q (q (w 0x192a369c337067a 0x29c4533865d086e 0x282e3bd87850da6 0x1b4c505849b14cd) (w 0x10341e38a649417 0x24444718a6714e2 0x286c2be867d0a3e 0x1e2c3a0877b0942)) (q (w 0x6140464a2d8772 0x134c25285e30042 0x12ac42488b90d1e 0xed44f486ab0d6a) (w 0xeb4028865b0a3e 0xee43bd87850cee 0xcf45168433086e 0x178e32484aa811b))) (q (q (w 0x25e435584cf076a 0x16da324c6651222 0x12942b58179147e 0xb0445c86d10b3e) (w 0x1de435a86ad0b7e 0x196c046851f076a 0x10cc21d86df0c92 0x1e2419e8a2d086e)) (q (w 0x1e1429a83b914ea 0x2a743bf84e90ef6 0x145a046c78b0f02 0x29ac0df8379143a) (w 0x1e1a0dfc7810a06 0x244447188b907d2 0xcf429d86ab0d6a 0xee404687890b56)))) (q (q (q (w 0x1dfc0df878d14ea 0x1dec3c284e9153a 0x2363c587810e82 0x25dc2b485110ccd) (w 0x15b4212869f115a 0xf4c24b81451402 0x2a4c1bb41459432 0x14400f8325078e)) (q (w 0x21141d680bd081a 0x286c33e891111c6 0xb62028c3b90942 0x276448581ed127e) (w 0x278c2df829b0ef2 0x29a0dfc59b0b42 0x10c0c6832580ea 0xb043bc89d91252))) (q (q (w 0x15644d043b58476 0xbdc485847908fa 0x16e42df89c10ef2 0x15ac2db83b50b46) (w 0x24ec368853f037e 0x1a24341867f0c8a 0x27fc53584a50a6a 0xdd403e83850a3e)) (q (w 0x1e1442283ad0cb6 0x1de421984370772 0x14421d86df151a 0x1dfc3bd87410da6) (w 0x2343c0878b028a 0xfc3c784170f06 0x22f43418a02837f 0x1b7c5468779037e))))) (q (q (q (q (w 0x1dec1dc80510876 0x5143bf86d30e82 0x105c046878b0f02 0x5163c7803f0f06) (w 0x6fe29382590aa1 0x5143c685bd14a5 0x1e0c20b808d0f16 0x1e220a2c03f0f1e)) (q (w 0x196c1ba89cf14ee 0x1e1445e893b108a 0xee429a878b0ef6 0xa7449e8776876b) (w 0xbf40da85d50536 0x1de427784d5048e 0x14ec29f8a230956 0x25e4355868f151a))) (q (q (w 0x244432986510dbe 0x10dc21d849d0cca 0x190433a8a671416 0x1dec3c283b9076a) (w 0x16ac2d785790e82 0x1dfc36984850902 0x1e040a2847f1432 0x1e0c20b808d0f16)) (q (w 0x11e2123c78f007e 0xea425383750c12 0x19d446e88bd0d02 0x29421dac78114ce) (w 0x1b7c3358a8d0c8a 0x10dc21d849d0cb6 0xa6c54a83b1076a 0x91c3c685bd0b46)))) (q (q (q (w 0x1c043bf81470da6 0x122424084851432 0x2340a2847f0b5e 0x1dec3c287810f16) (w 0x105c3c1803f0f1e 0x15844e38562807f 0x5161758312811b 0x1732123c2650d9d)) (q (w 0xf1e25583b58c16 0x2a7a1f4c5250669 0x10ec51a44178a4e 0x168c15f8a2e893b) (w 0x18264ae84788adb 0x5d2324c8730945 0x1ae42b8466781f6 0xe4c4be467f8ca2))) (q (q (w 0x1ab60a589f48d3f 0x11f235cc5730ac1 0x10a2369c3d90292 0xcbc22c46df87ae) (w 0x9a416e44598652 0x1e161c989808e83 0x16e425784fd0ad9 0x1e261f983de8f0f)) (q (w 0x1e2e26f836d1429 0x15023c6ca21094d 0xfc3be48738926 0x1df607489b2807f) (w 0x15d2485c4010ae9 0x26062ce892987fa 0x14224e0c255062d 0x3340cf49c786da))))))))) (q (q (q (q (q (q (q (q (w 0x18440f149cf806a 0x152411a49e38b9a 0x7c416c49e98a2e 0xe341f5860c93ff) (w 0x5640ab81d7040a 0x280e0c287248c1b 0x2402502c4891409 0x1eaa505c2e90912)) (q (w 0xcdc48a4a19856e 0x16e4214842f0862 0x28860f982dc943b 0x146a511c0670341) (w 0x22c3cb4a2d895e 0x112415b8a78946b 0xac417182fc947f 0x8f412085cc94a3))) (q (q (w 0x8f412081ac94a7 0x54009874694af 0x155a532c00f0f42 0xfcc2b04a6784a6) (w 0x24411b4a6b87fa 0x5be0b789ba94eb 0xb6253bc2530469 0x12bc5354a7983e6)) (q (w 0x2a4e1f983da951b 0x2a5623c80d108e9 0x248234bc5bd0d2d 0xe541bf492181d6) (w 0x2a7e28d8a9d8a2a 0xeaa425c84b09a1 0xcac22f49139226 0x1e84532445d88ba)))) (q (q (q (w 0x1c940c1879c88bf 0x266e12a899a94cb 0x117a555c26905ad 0x22142694aaf85e2) (w 0x122438148858b12 0x1694431887a9563 0x13ac250857d0d02 0x2ace1dc87968afb)) (q (w 0x28c653184af1461 0x2ad63a388ad1541 0xb5255bc2eb08bd 0x8ca55cc2d9019e) (w 0x98255dc2350062 0x2062139c2730c52 0x114c3764abd84ca 0x8aa55fc2a50bfe))) (q (q (w 0x25e42684ac1836a 0x1a4e34984d09587 0x273e21289cf0859 0x139c27481b50b8d) (w 0x9344994ac589be 0x188e311822a958f 0x2b2619a83fb08ed 0xc02565c21305e5)) (q (w 0x1e2421648d791ae 0x2b3606581a28f13 0x10a4567c363069d 0x2b4e1ea8ad1885e) (w 0x253256ac3d30ad1 0x26945644ad783fe 0x2b660e182969593 0x8e256dc2df05ad))))) (q (q (q (q (w 0x235a56ec1a1033e 0x72427348d7854a 0x2b860c586ea95bf 0x8aa55fcabf0f39) (w 0xd0c19a4ae3837a 0x2b9e49a882e95cb 0x89a3a1c2450e85 0xd94216485990b2)) (q (w 0x234c1414ae986da 0xcc5674aeb8c76 0x14ca567c42f0852 0xcc2734aed8436) (w 0xd0c5644aef8062 0x10b2564c42f0852 0x10c42164af18686 0x2bd6230842895e7))) (q (q (w 0x11e257bc03709cd 0x2be651583dd07ea 0x204a57dc3f507b9 0x3342b24afd837a) (w 0x2bfe27e84e0819b 0xfa2580c517100d 0x15ac43243e99272 0x2c1623685ba9607)) (q (w 0xe5628a83950a35 0x2c1e2dd84150119 0x1e72584c33d0759 0x244c2534afd95fa) (w 0x3ec20749138772 0x2c36174870e9617 0x1af429481ed0a31 0x1cb228cc33106f2)))) (q (q (q (w 0x222401f4b0f8116 0x146458286d49113 0x2c1c2b1856101a6 0x128a28cca6b0ac2) (w 0x130c35e4b078912 0x11b4289851b03da 0x14643318415011a 0x158c2b080d314d6)) (q (w 0x14662938514882b 0x146c588c92305b1 0xcd41e785150436 0x34c35e81ed072a) (w 0x10542cd84c10ac6 0x3ec4d94b138ac2 0x1584582808c962b 0x2c141e98b10960b))) (q (q (w 0x145410d8b130656 0x1af40f683950a36 0x34c20a859b0982 0x2aa20ac5630ac2) (w 0xee41d54b05805e 0x2c4e0c486fa9623 0xe5428d84731245 0x2bb416c492385a6)) (q (w 0x1992576c3950a2a 0x22c39345d78bae 0x248c5764b178f5e 0x2112491c5630ac2) (w 0x14541ba851d1126 0x1852449c3b90a36 0x93c3e04b198ba2 0x4c007867a9637)))))) (q (q (q (q (q (w 0x9240074b1d9056 0x2c8612486bc963f 0x3c0d0819f0465 0x1cd40094b238026) (w 0x2c9e39a800e964b 0x2c965938b250cad 0x8d41198061146d 0x2c9e0c98316946f)) (q (w 0x2c8a594cab9146d 0x2ca416c4b23802a 0x2c8c595c1e51653 0x545924b2d8e6a) (w 0x543a54b258e6a 0x2cbe3dc800f0026 0x28da598c24d146d 0x40414c4b338496))) (q (q (w 0x1d944f54b358382 0xe6c2984b378ac6 0x161a298c5510aae 0x83416b46498c92) (w 0xa2c1624b3985ba 0x2cf64fe834c9677 0x1ec259fc4af09cd 0x13825a0c7bb067a)) (q (w 0x21242684b43895e 0x7944b882d8968b 0x1c7422486d8968f 0x203422486ea9693) (w 0x2d3657485069697 0xe025a7c3d715a1 0x2bd25a8c47d134a 0x2bd6194832f07be)))) (q (q (q (w 0x1e5a5a9c4890e19 0x1944bb4b55867a 0x7c4047823496af 0x2d6e0f98a9e96b3) (w 0x284a5aec2eb1645 0x1ffa5afc32d0982 0x28040854b6196a6 0x7945924b638852)) (q (w 0x244047819e96cb 0x2d965b282350466 0xbea5b3c2f305b1 0x151c1e14aeb95d6) (w 0x8da2a3c39b06d6 0x2c925b4c02f006a 0x2da45664b6b8422 0x2db60f6873896d3))) (q (q (w 0x2dbe10d82171659 0x144a5b8c1e90a31 0x12925b9c51500d6 0x13ac29e4b758772) (w 0x2de612c8b2496ef 0x2dee20688ed0751 0xcd25bec4fd0aa1 0x51c23b4b7f8782)) (q (w 0x2a4e5368a929703 0x21aa2ccc599138d 0x146a5c1c36d06c6 0x2b225c2c4af13ee) (w 0x7b45924ac9892e 0xd3400683da970f 0xd241eb86569713 0xcd41bc8b889717))))) (q (q (q (q (w 0xf641be86569713 0x230411543e787ce 0x1c9c1228892971b 0xf9c4ea4b8f8e62) (w 0x1cd41958343068e 0x2e462578b87072a 0x33c0658ac90699 0x14642844b93801a)) (q (w 0x195c1a485cf1426 0x14541be83cf1726 0xe545c883350eca 0x1cbc2578735170e) (w 0x12bc5c287649723 0x2e4e0fb851a970b 0x27525cac4af1722 0x1cd41a48b8b170a))) (q (q (w 0x173a5c2cb91095e 0x12bc28d8a630422 0x2e445ca8b85069a 0x2e161ec89d48b9f) (w 0x195c5c289eb0119 0xcac1a18347172a 0x23625787350b9e 0xf9c5318b6b0a35)) (q (w 0x15cc2578329068e 0x2dac53143e7811a 0xcd45c483950b9f 0x12bc39a8b8b07ce) (w 0x1cba1f3c08d0ae6 0xcd41ca85cf06f2 0x12bc04685730e6a 0x173c1a388ac8b9f)))) (q (q (q (w 0xf9e25783e70ad2 0x13f459281ed1245 0x34c32b83471426 0xf9c2b085631716) (w 0xd321a3c08d095e 0x16ec2cd841f0a02 0xf9c2df8b8e87cf 0x158454982350e46)) (q (w 0x2c39583370e6a 0xdf41ca89670022 0x1cec28a82170a36 0x2341a381ef0a32) (w 0xd9c05543e7895e 0xf9c2b9833506c2 0x14541ca805f042e 0x1cd459281ef0a36))) (q (q (w 0x12bc046834712ce 0x7be2de8aec811b 0x2aa1a3cb6d1649 0x2dbc1328adf15de) (w 0xdac1b889eb0ac6 0x23443585090656 0xe54299821d042e 0xf9e25783470a2a)) (q (w 0x15cc2b083cf0e5d 0x2344358501066a 0x1cd42578347072a 0x1464592408d87ce) (w 0x12bc1a3808d07cf 0x107e2808334811b 0x168a2e7c36b0a11 0x10fc3764923857a))))))) (q (q (q (q (q (q (w 0x10ec40d4a638872 0x1ba2549ca630df2 0x1ff45b5c7ef0892 0x10ec3ec4a939526) (w 0xdc40554b6f8dce 0x10941b28566970b 0x205421d86f29713 0x1bdc21d88189717)) (q (w 0x2e460318232971f 0x8da18cc24f0631 0x23439e4b919722 0x16741fe83e8972b) (w 0x2a8a1f4c5a30a62 0x116c2cd453182f6 0xcb426283330982 0xb640f88acc9547))) (q (q (w 0x11dc5b04b9785ae 0x16ac29f4b9988fe 0x244433e86ab0942 0x2e762d584a09737) (w 0xddc0f186170cc1 0x1a242ee822900ae 0x14fc28f8521173a 0x185c0d581e2973b)) (q (w 0xddc32e86610c96 0x29f42508057090a 0x1ad42ee88b90452 0xc7419c8b9d0d6e) (w 0xee45cd83ab075a 0xbb42df83148357 0x19f458346b58582 0x1e9a5cdc84d14fb)))) (q (q (q (w 0x22c0bb4b9d9566 0x2e8612a845e973f 0x129a5d1ca3502e9 0x22c4894ba58772) (w 0x233e24b88ce9227 0x248a5d3c2bb08bd 0x298c5b549238b7e 0x1ad60c786b494c7)) (q (w 0x16ea520c5c11481 0x16fc5444b6b8b82 0x1af600a86bc9513 0x275255fc2f5157d) (w 0x12f433f49d5925e 0x19a621d8668897b 0x282a33fc7870cc5 0x112c54c47878312))) (q (q (w 0x28f625d8a3c9417 0x2b1a361c4b90d85 0x6445124a998362 0x28fe0c58a3e944b) (w 0x2792526c02f1499 0x134a4f2c86b095e 0x6d411b4ac7867a 0xe441bf4ba980fa)) (q (w 0xcc426186b29757 0x15425d7c4bf175b 0xa625d8c4c10986 0x27f42844bb384ce) (w 0x157c2594bb589c2 0x2ee60328234976f 0x14ca27cca3909f1 0x210a51cc515072a))))) (q (q (q (q (w 0x20f25ddc83509d6 0x2b725dec83109d6 0x2c7c0098add802a 0x543464b1f8492) (w 0x20bc5dfc00f0026 0x2cf659e84e69783 0x2f0e256855f08f9 0x5325e2c1f31651)) (q (w 0xdc40224bc78192 0x2f2e06482d69793 0x2cda5e6c1050529 0x12243984bcf84ca) (w 0x2f4e423847697a3 0x2c8a5eac4970b75 0x5458e4bd7897e 0x6925edc82b17b3))) (q (q (w 0x12fc0078013002a 0x2f7e00a819e97bb 0x9240a24be18026 0xfde1fb857497c7) (w 0x2ae416c80690299 0x2f9e275858497cb 0x28025f4c3d30ac1 0x4e42e94beb87a6)) (q (w 0x51c23c4bed8276 0x2fc61758b2497df 0x27bc2094bf3862a 0x64c18a4bf5867a) (w 0x2fe61be8a2a97ef 0x195a5fdc33d0e55 0x1af25fec9371142 0xb7416c8bff85de)))) (q (q (q (w 0x300e04882389803 0xb52602c2550d79 0xd414a4c0784ca 0xa52604c265127a) (w 0x25f2605c0350d7a 0x25f6214842f06c6 0x303612f82df05a9 0x4c2607c24b0469)) (q (w 0xcf42094c118202 0xc401782969827 0xdac1b485a2982b 0x30660478238982f) (w 0x25c260dc2650ae9 0x8e260ec2dd00c2 0x307416a4c1f8382 0x30861758a38983b))) (q (q (w 0x308e51c82170a29 0xa52612c253046d 0x70c1494c27820e 0x248e4c089229853) (w 0x2f24c0c149146d 0x233c39640bd867a 0x13a42698337067a 0x23439c4c2b8b46)) (q (w 0x24a42d14c2d8e7a 0x171a618c59d185f 0x171e156843f01de 0x30ce033806b12ed) (w 0x1b7261ac2c30b3d 0x3c3778013002a 0x3c00b46ef8dde 0x30de41180150026)))))) (q (q (q (q (q (w 0x68261cc1e51571 0x2cda61dc015001e 0x30fe15e8c3d97ba 0x1d4a620c4970fb5) (w 0x1f8400a8013001e 0x1f8c0de87969887 0x311e42a822a988b 0x1ba2350c6a109f5)) (q (w 0x258a624c0fb01d2 0x3c3af4963837a 0x1e62625c013002a 0x312662486e101d6) (w 0x31360de80e90de1 0x1992625c8111895 0x3c32f4c4f9186 0x207e40f8013002a))) (q (q (w 0xeaa628c1bd1261 0x11da460c2291182 0x125c1e989a512fa 0xd941b688ce98a7) (w 0xd841b488ce98ab 0x233c26b8b8898af 0x315419a869f0e9e 0x125c23b89a512ee)) (q (w 0x22c43f4b8987a6 0x22c1d74c5596ea 0xa1a62dc33d18b3 0x3ec4754c5d81f6) (w 0x31860808acc98bf 0xb72631cacd0851 0x52c0fb851b176e 0x20545dbc5b91456)))) (q (q (q (w 0x312a632c7ff098e 0xdf440a4c67968e 0xbea632cc650ffe 0x15ac4c7484b9096) (w 0x25e42c288af09a2 0x22ba4c7c8631186 0xf4c3f74c6984be 0xb7428889a898d7)) (q (w 0x16e40a486d307b2 0x2f3c2c789cc98db 0x9140c0885e98df 0x16f42df88170f6a) (w 0x205c2e087b498e3 0x2a4c49089d30302 0x22c19e8c711036 0x1bb444c87830fba))) (q (q (w 0xbc01a87ef0e62 0xa6c07081090202 0x1d7c6048c6f0952 0x1ffc40a8abd18da) (w 0x301a4e9c81918ca 0xc1461f8c7183da 0x22c19e876c98e7 0x1c3c39887ef02fa)) (q (w 0xde417781371152 0x145c16a82dd06ea 0xb2c625852703da 0x7043c188110b86) (w 0x274c14c80390fba 0x302463987b50b72 0x31943ff8c6d0ebe 0x274e40c8815157a))))) (q (q (q (q (w 0xb5416e8473127d 0x163c5ee856503da 0x1d7c6048c6f13a6 0x1ffc6328abd18da) (w 0x15924e9c8151032 0x24fc16284730b1e 0x7b416a82dd060a 0x31de4278a0898eb)) (q (w 0x1c3c398817d136a 0x312a63cc137028e 0x1ffc40a89d318ea 0xcf43ee4c759032) (w 0x2604275878312c6 0x3ec2e0830b102e 0xb4c63c87310f6a 0xa6c4e9879d0ffe))) (q (q (w 0x20543c88c4a92c7 0x31f604587dc98f7 0xdd42874c7f8e62 0x320619e8c5b09aa) (w 0x274c4b18c7b0589 0xea4b1c81b18ea 0x13540818129066e 0x15842e084a9058e)) (q (w 0x161c275856b102e 0x234c44586bf0b12 0x1e0c44481bd0c62 0x29344bd84311132) (w 0x258c3f783d317d6 0x20643ff85b91036 0xa6c4e9879d102a 0x89a163cc7504be)))) (q (q (q (w 0x187c16c888983be 0xa0c575863105be 0x8ca4b1c1bd048a 0x2bb40188bdd0426) (w 0x1e0c0f98c6705b2 0x2fac3f78c7912c6 0x16fc2cb88170f6a 0x31d412f82c70b7a)) (q (w 0x20643ff85b90536 0xb1e4e9879d102a 0xbfa4b1c09118cd 0x8ec174817d18ee) (w 0x51c51b870f0e62 0x258e0068963026e 0xf4c526897b1131 0x7cc4b187ef18cf))) (q (q (w 0x31f40b949638b72 0x5f417e863b109a 0x51c387873105d2 0x8ec2a94c75826e) (w 0x22c0c0885f0a16 0x1bb439889d50b86 0x211c1fd8a6d0fba 0x11dc4d280e10206)) (q (w 0x31d44bb8c531712 0x20441e98beb157e 0x1ed44b187830b72 0xbe41434c758f3a) (w 0x225c31a822b0cce 0x22c62d866b0bba 0x1f7439881bd01f6 0x1e0c2dc847d06ea)))))))) (q (q (q (q (q (q (q (w 0x1fbc3ce87b512c6 0x206440a89d318ea 0x91417f4c7b8ffe 0x213440b863b1907) (w 0x5f407d81710b7a 0x1c3c39885ff05d2 0x1e7409b814718f2 0x304c3ee4c798f6a)) (q (w 0x5d42fd8c8591ba 0x31f407d8c7b078a 0x1e0c63a87ef18f2 0x274c3ce87b512c6) (w 0x321e3ff88151032 0x31743ee8bf50c65 0x31ec1e281bd05f2 0x1ed44b1878318f2))) (q (q (w 0x31d43f7879d01f6 0x1ffc40c881513a6 0x321430e42f9990e 0x3ec63e82f90456) (w 0x31ec1e281bd0e62 0x1e0c63a87ef18f2 0x20543ce87b512c6 0xbe63ff89d31032)) (q (w 0x160c4ea843d18d5 0xe2c2d2899d0d1e 0x150429e84a90956 0x218c4bc86ab09a2) (w 0x31f4115861d10de 0x1ffc2dc880f0f96 0x170440b84eb1032 0x1cc417c85bf1036)))) (q (q (q (w 0x258e4e9879d037a 0x10f41698ad50fdd 0x169434785150b06 0x12a4255838b0a3a) (w 0x1aac26885410a7a 0x1874437886312f2 0x20643ff880f0f96 0x170440b84eb102a)) (q (w 0x8aa21ec5bf1036 0xbe44b1843d18fa 0x274c3ce81bd0e62 0x160e1bc8516887b) (w 0x64c18882eb1895 0xab446d853092c7 0x1c3c4b186ed01d2 0x258e40d8137028e))) (q (q (w 0x13440ef84a915d9 0x2fd630f888b045a 0xa1c14180f1096d 0x3844be44b78b0a) (w 0x11dc4d280fb0fde 0x2bb4029855f02ee 0x8b40ef81e305ba 0x12ac268869b0bba)) (q (w 0x17542e686910c22 0x17f431884b70542 0x258c63e8bf50d8a 0x10f411d823f0486) (w 0x1d744078811037a 0x205440c87ff0b72 0x13ac16389d30f3a 0x16fc40d85c1102e))))) (q (q (q (q (w 0x319a163c73105f2 0xc1c51b443d8b72 0x12de0f98a2105aa 0x7cc25b8b211575) (w 0x3417c82c70f06 0x15a2163c8151022 0xf643a082f98a22 0x1d7c45681490da6)) (q (w 0x1ffc40c8815058e 0xbe2163c5b918ca 0xbe62dc86d307b2 0x12de152818105f9) (w 0x152628a85491845 0x332308c24b1895 0x16f45be40cd959a 0x274e045893092c7))) (q (q (w 0x125c39880fb0fdd 0x1314260859a9577 0x97612e80ac96fb 0x8ca5fac24f062d) (w 0x301a632c2d50516 0x1592633c2eb03d6 0x25ac3a14c6b84ca 0x27c43ec4743854a)) (q (w 0x147428987f692d7 0x1f6263ac3750952 0x1aac29f8c798772 0x6d463dc22710de) (w 0x9942b1858f0526 0x1fe412287ef0952 0x31d42df87b10b7a 0x77c28d87f6990b)))) (q (q (q (w 0x31ea643c3750952 0x321c6428799037a 0x1fe412287ef18ea 0x31ee2df87b10b7a) (w 0x1f62642cc790ff1 0x32142a084c9108a 0x188443788bf0d56 0x1fe43d88245044e)) (q (w 0x6f42de85bf0fde 0xee43f74c898f32 0x21bc35585410fb2 0x13ac3cc81bd044e) (w 0x97c4474c8b8ffa 0x17541508b370ade 0x13ac6458243047e 0x1e640de87550fe2))) (q (q (w 0x18d4457488f8ffa 0x1614645c25f0d92 0x1a442ea856f166e 0x1fc43fd84a90956) (w 0x17043d887fd0eaa 0xb8c4638a50991b 0x231e25586910baa 0xec4647ca270751)) (q (w 0x147463a85530fb2 0x1fc43968185118e 0x17043d887ef0eaa 0x13c424285e2918f) (w 0x1f1c2bd88c70882 0x13a43f787fd0fe2 0x322c2c344c98992 0x1a442ea856f166e)))))) (q (q (q (q (q (w 0x323426487fb0956 0x1fc43cc88f1037a 0x1ec43fe84a90eaa 0x2f3c3fd44c98b82) (w 0x15ee0c2872c89e3 0x1322463c7b10fde 0x12a4120823d09e2 0x132611d85c10f62)) (q (w 0x2f121e3c56f078d 0xc445b4c7585be 0x146c119823506fa 0x1fb459b81f304d2) (w 0x32363bf8c8b8ff6 0x12a43fb823b0992 0x120432844c98ff2 0x12a41298c8a9923))) (q (q (w 0xa1a649c7f90fee 0x18ec13088d30176 0x2b6a64ac2fb15d6 0x1b240a3863518d2) (w 0x16a417485850e16 0x1e64348862b192a 0xad427884ab0fda 0x12a40d381b909e6)) (q (w 0x1fe42e087b10ffa 0x69e649877f0992 0x13ce575825f166d 0x13cc3b8c2e30ee1) (w 0x1e644788691037a 0x1fc427887fb0956 0x17043d884a90eaa 0x324c3bf84c90ff2)))) (q (q (q (w 0x152459441a7834e 0x1522264c2df03e6 0x2202575cc8b03e6 0x11142f148818776) (w 0x2c422f1c5890882 0x78c355804f1222 0x14740fd87d90a76 0x77c64385151472)) (q (w 0x2bac3bf84f1111e 0x12ac3488c850c2e 0x1fdc25487ef0ff6 0x1ff40d384eb0a6a) (w 0x152410d8b28834f 0x223e0f985151472 0x31a62b589cd0ff5 0x2a82643c57b0601))) (q (q (w 0x13c0f14c8b84d2 0x8ac29082271927 0x32142a0853f0996 0x1dfc25586910c2e) (w 0x1904437893b111e 0x1fe43f784a90c76 0x132e3fb81a70b7a 0x77c2ea81fb1471)) (q (w 0x1e64644829d0546 0x31ec2558691048e 0x131c3aa87f10ff6 0x223c3bf8c870536) (w 0x1fbc2df87b10996 0x12a43fb81a70b7a 0x914447877e8997 0x1ec43fc84cb18f7))))) (q (q (q (q (w 0x12a43fb85bd0b7e 0x92c3ab41a7834e 0x121424086528997 0x7ec0ef8a389913) (w 0x32661be851a992f 0x324e1138c930455 0x32424fdc44513f5 0x14745b94c91890a)) (q (w 0x223c3318aea96e7 0x326e3fb84a90b72 0x273429e84e9145d 0x1d5a64ec56b0b4a) (w 0x147428a8c9f83da 0x328e3fb84a91943 0x16dc29f83bd1921 0x16f43fc8c9d1946))) (q (q (w 0x1fd425487f10f8e 0x1b440d381b30d1e 0x1fec320893b0c7a 0xcd40da89fc993b) (w 0x1e6447883cf192a 0x15ac2b78c690ac2 0x69c3fa84a90fe6 0x31a63fe87fb05ea)) (q (w 0x13cc22281b709ed 0x1e6447885870b0a 0x14d45378c69179e 0x1fb464e87fd0b86) (w 0x12a464d877f0ff6 0x1a4431587f705ea 0x69c0d9860b0d3a 0x13ce31f88630fde)))) (q (q (q (w 0x6dc0a38aa90f31 0x175464987fb0fda 0xba4173877f0e16 0x13cc16f84c905c6) (w 0x1d543f8863b10de 0x1a4430b87f70952 0xa5a264c1a70366 0x22dc279c1c70202)) (q (w 0xacc3cc86e9126e 0x1c2c2ea81d50546 0xb7c17182e905ce 0x1fc4643829b05fe) (w 0x1fbc264857b0eaa 0x6cc34887f70fea 0x31ec3fc44c9834e 0x1fdc2548c8c98d3))) (q (q (w 0x161422284f698f7 0x294c1e382b110ca 0x1fc463d8241047a 0x6cc305869d0eaa) (w 0x18fc431823b034e 0x15ec33187fd0a6a 0x1fdc2648c690fde 0x1dfa27bc5b90952)) (q (w 0x13dc63a82e314a6 0x182c3fb87550fe2 0x132411d81a70366 0xbf40e188f089ef) (w 0x1dfc0f98c750466 0x1ff42bd8a5114a6 0x13dc63486630fde 0x12a42dc87550fe2))))))) (q (q (q (q (q (q (w 0x182c3fb82f50fea 0x132411d81a70366 0x13de5ba87d88993 0x318234ec14b116d) (w 0xeec2a14c6186fa 0x147c2f145438bc6 0xa842ea451f8a86 0x2dcc29e42a18556)) (q (w 0xa4c01b84e9159a 0xaae27384e1052e 0x1fd22a1cb0f0fb1 0x12a42df81a7176a) (w 0x2dce26487b10b82 0xa1c0d480bb04c1 0x2dcc0da8c930506 0x234c3fd8bcf0f32))) (q (q (w 0x18ac30b85bf10de 0x1dfc0d381b30d22 0x170425487f7111e 0x28ba315c4c90f62) (w 0x1afc28f84e909e2 0x1fdc447862b0d56 0x1fd425487f10f8e 0x17043fc87ef034e)) (q (w 0x13243d885bf0ffa 0xa8464b82268a3f 0x2f3c5b98799036a 0x1d543f8886f0ff6) (w 0x1a4428f85bf0ffa 0x223c3bf81a70366 0x1ec42e084a90fee 0x1484150462b8992)))) (q (q (q (w 0xaac27487990a7a 0x12a43aa87f109c2 0x17043fc81a70fea 0xaae14d85bf0ffa) (w 0x2dce1138c971925 0x13a445b803909bd 0x148451c853d03ee 0x322c3cc82a103f6)) (q (w 0xaac3fd87ed179e 0x147c348862b0d56 0x1d543f887f70366 0x1fe40d387f50952) (w 0x1ec42df87fd0b82 0x150c11542ab8992 0x220455687d88a3f 0x13a42c286c51276))) (q (q (w 0x6d427384e1066e 0xf1c59b825f0506 0x193c3cc8243047e 0x223c3478bcf0efe) (w 0x1fc43fb81b30ff6 0x69c3fa84a90eaa 0x1ff42e087f90fde 0xaac26487b10b7e)) (q (w 0xa821e3c91111a6 0x1a443bf8799047e 0x6cc3fd888f179e 0x1d543f883c70fee) (w 0x17043fc81a70952 0x13243d885bf0ffa 0x22042f143c78556 0x322c1be88b68bc7))))) (q (q (q (q (w 0xe143fd87ed1462 0x128401c84410ca2 0x14e427084df1922 0x1a3c2f184e909ea) (w 0x1fc43e387f70366 0x1fbc0d387f50952 0x16fc3fe85c10ff2 0x19f415584c90f62)) (q (w 0xf1e1e386bf0d56 0x8fc15084f10f31 0x6cc3488c9b0efe 0x69c25487550fe2) (w 0x16fc3fe85c10ff2 0xaac1e384c90f62 0x6ce29a888e834f 0x1fda155c1f11839))) (q (q (w 0x70c5da41b38366 0x13260a387ec878f 0x16ac27b41ef83de 0x13d4642853e89eb) (w 0x1904321893b1172 0x1fbc29a857b05fe 0x13de038816489eb 0xba43858c9f03dd)) (q (w 0x14d42e187f709ea 0xf3c19a41ef8f62 0x14fc2d584a489eb 0x190c45c86411276) (w 0x178e0a3870a8a73 0xbfc16f82e905b2 0x15ec3f68c790a72 0x1dfc3d881f30fde)))) (q (q (q (w 0x178c56d462b8fee 0x31e429c45e385d2 0x692327c7ef0af6 0xbec14d8c090d5a) (w 0x99463685e30c9e 0x147a2f1c7fb0fda 0x1fec25787f5037a 0x7bc3d885e30f32)) (q (w 0x7be3fb862b10de 0x32243ec835514e1 0x1f1c25384a5090a 0x6921aac6610fe2) (w 0x23fc44f8c091796 0xbfc18082df0536 0xf644b7451f84ca 0x14fc2da84a48bc7))) (q (q (w 0x1fbc2bd82ff18f2 0xc0428f88f08b6b 0x16d43d8451f8f62 0x7bc355867d0c76) (w 0x26043a087fa83df 0xc404788b70fda 0x8ec0f98233046a 0x1ec40f782450efe)) (q (w 0x2bbc1a641ef8fee 0x1fea1a6c9fd09ce 0x16d63fb81b3095e 0x6d411982490ead) (w 0x1504355884909a2 0x12c427581f318f2 0x69c0d985b50fea 0x7bc2df87fd0fde)))))) (q (q (q (w 0x193e2e98c888c57 0xc42af8bf91159 0x2604119823505ba 0x6cc25987ed03e6) (w 0x16d4315823b0b72 0x2c3c58841b38fee 0x2c3c11445b58fde 0x16fc29a8bb48c57)) (q (w 0x2302330c1ef095e 0x14541ba81df161e 0xee40d9877f0a26 0x191c1a046c58fde) (w 0x22430983511126 0x8ac5b9850903be 0x1adc2ee8a2f044e 0x6d4362851d0a7e))) (w 0x6cc3bf85350cc2 0x12bc2df8bcf098e 0x7bc3f787d90772 0x6a3))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,15302230151),(9,15302230155),(10,15302230163),(11,128652659474566),(31,1425454),(40,2292152473388800991629416713437218),(46,8966180598543021744346),(61,8523395679932774531207),(70,133606435250206),(94,56831271399655020895491023859905740834),(102,9003105565702706249862),(162,1153027619828400301),(183,1967611635298214628990811881299983),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,141301606277206),(213,279803768576640410459081924622),(214,14905419600110310195234),(215,95117554827398),(217,1157542763723366486),(223,1153054011530477741),(228,100067236438150),(229,126456052433063),(230,126455515504774),(231,126456052375686),(234,129205234016395),(241,163830185680906),(247,1157542764864217174),(252,1053937981860438154),(291,1094501165637755054),(302,594274090083935937877033205900),(304,168228769128466),(309,133053122240658),(313,222109200965650),(336,123617129618052973334986786),(341,97868280340619),(355,17247821920),(380,77682450086326068219043987),(396,1153027619828392096),(402,6494033124652764741768),(403,14794739153262386675778),(415,12027736546106405347334),(416,12027736550504451858438),(419,1400862),(422,1040455773099180175),(424,636374631107237213833253273648),(426,1010265469852385256575383240736),(443,181424519471114),(458,129207784546474),(474,13097638680886774136866),(483,9150666051479267631279),(484,185823102918674),(499,1085496717980549150),(500,5192913425520917181340212421591212),(507,16443654355),(522,9445854496203233648866),(523,1153054011530281133),(527,9187528014429429596364),(542,77682450086326070702104711),(552,128657021845651),(556,136354006221005),(558,136354006220952),(559,12215222326),(584,14832844956),(585,3023201),(590,12618009843415447429145),(597,2900067),(598,16242262243),(600,15705358563),(601,16242229475),(602,16645005533),(603,11806208974138932191257),(606,36272091504896278249619508),(612,117658281533526),(613,117659623874646),(632,1117016966764617814),(633,1040432681274515591),(634,8966144560948567441608),(635,6936696433977169445003),(636,2434149150677748454006948261855266),(637,13282196226605859799080),(642,131957033582792),(643,136355080093896),(644,136355549880520),(647,129206173646947),(652,1085496717980573866),(655,6490985164878639411553536022282272),(657,1783487032405360684),(662,131957302051020),(663,131957302050988),(664,10551785325185745502233),(665,131957301805228),(668,11843318655411108053024),(673,117653515919375),(675,15906709713),(676,1157554312018534570),(691,8486502191785355919560),(694,633900564306715417388942475417),(696,1675405039931916340),(698,16443654356),(699,3579060201952221806617),(701,963823652343128097),(702,36574175471427285001371728),(705,1062978719374221482),(716,131957033476281),(728,29319845686869884500394006),(730,100953201653239125971124271),(738,14351864145614343323654),(739,4464580488031405129753),(740,14499438098204019736582),(741,14647012050793696149510),(742,14315123789751604543522),(743,136355549880529),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,1508763056686546982),(748,3023169),(749,3514655),(750,3547439),(751,91582698169463164836765710),(753,1094496770007457939),(756,3449113),(757,3514649),(758,3547417),(759,3186971),(761,3350811),(762,3416349),(763,124828527067180799864594446),(767,1116998272918749241),(768,1950141653927059470),(769,2271889873848535090615370251567138),(770,14647165183078376472610),(771,14499591248083033849922),(772,68916963058801972490772634),(773,3187043),(774,212523165492200682788326650029407069528578917757329434),(775,127558852821127),(776,11879702624),(779,3350827),(780,10551974489564368805902),(783,3481903),(785,34155991687194967395319822),(786,3186995),(789,91281794974721052263178282),(790,106114818744474),(791,1400655222267117600),(794,3547447),(795,3350841),(796,80273610948675),(802,3547457),(804,36574286124867380446691360),(805,14647165200672710262850),(806,3285347),(807,2028481148842970340611066358218758),(808,14942313105852063088706),(809,15052993570294320398402),(811,80273610948638),(813,6774572421017909044438524787998786),(815,1035908187906162790),(817,16712081630),(819,10551929453568162258958),(820,3579060207452397232153),(824,1950088878576943126),(825,13577312604388260962352),(827,100949475365906288218857546),(829,133050705985670),(831,616567590700050082070653157529),(834,8670969634721743126733),(835,1080944184179867760),(837,702641815480746012),(838,1116972981198831736),(841,1661885444017373222),(842,2941263),(843,1121528814205984976),(846,8080637759826991038550),(847,1026942225639629000),(848,2434166482744992868098160277864488),(850,8966203116541158547657),(851,277331515718236839119298248748),(852,299616552525258930575983132742),(854,1094503916765634699),(856,864757652734271518),(857,1062978719844090060),(858,136902150955161),(860,1121529913046376658),(862,15302287532),(864,9445818454759481909424),(865,2454431560583041301546289728946210),(869,1035943925054292115),(870,1053940181017772170),(871,1035929081647349934),(872,3416445),(873,1094496769940209811),(874,1080993118353457354),(875,36574286084320138514137113),(878,684627416971264024),(879,8966117537701803770003),(887,11543969816),(895,34156139261156903793066016),(912,11326598117525976858630),(928,133602072543379),(929,279794095952431733781381193750),(931,819735405792378934),(933,864771402066083904),(935,133605831188693),(937,80273610948686),(939,14362706006),(941,119856566452358),(943,80273610948704),(944,7822338331537795268742),(946,133605831123122),(948,1508723469435748366),(950,23879015370781403396653070),(952,15089887047995372142626),(954,9187573055923462799573),(958,16926990841650492131713038),(962,1026942225236975816),(963,436897546729029661),(964,599230082440861471039386992786),(965,74962256293719262833090758),(966,36574286156395326617550880),(968,129205569691802),(1039,15436447846),(1058,12322934001327489499206),(1059,125359158403281),(1060,3383655),(1061,257522661627068779292225044518),(1062,3383583),(1063,2629919),(1064,1445673074652561430),(1065,2548015),(1066,2941231),(1067,1117019159009239136),(1068,1445681871819456550),(1069,1117024659184681049),(1070,2941215),(1071,19647110820264355939139598),(1072,11945877531),(1073,3449209),(1074,36574286084320138514333728),(1075,1445722008624889912),(1076,1697919189174255696),(1077,1094503917638443206),(1078,1026940026482163865),(1079,3383599),(1080,1544788004676763680),(1081,1589832797848731696),(1082,299615645461932312132019552281),(1083,36574286124865180886564896),(1084,12986944725439260139551),(1085,13872496542763753201752),(1086,1589788262728417302),(1087,1589788262728384526),(1088,1657386792259428429),(1089,2892087),(1090,36573843430029008950460454),(1091,101167352135815),(1092,1360181098931675174),(1093,3481959),(1094,3088695),(1096,1026940026280878283),(1098,1094475876802961555),(1099,3547423),(1100,129204361674894),(1101,11142297321521979711530),(1102,10335264811),(1103,133603012305046),(1104,828762948495417479),(1105,11806425149669892284448),(1106,2482463),(1107,129204092256286),(1108,68916963040788673358667911),(1109,1044962120431952007),(1110,133602676392070),(1111,11437526296992653131814),(1112,9187564043226314105007),(1113,9445854489604284416153),(1114,19647258394216945615552526),(1115,963850593868234838),(1116,3514721),(1117,2892097),(1118,3481935),(1119,3514703),(1120,24181431311148993462222862),(1121,3449143),(1122,999920078253408331),(1123,117660629778465),(1124,1153027619828244633),(1125,10537361542),(1126,2028448957264014187371642338213922),(1127,1094495120471548102),(1128,1445681871819423758),(1129,3383607),(1130,2629943),(1131,19647073926779507122053142),(1132,2810167),(1133,1292563883072208918),(1134,3449175),(1135,2810143),(1136,1292581477405999126),(1137,3383639),(1138,70730351792736861997449354),(1139,2547999),(1140,8486326530506415587462),(1141,1292563332980850710),(1142,2810191),(1143,9445602263833211412640),(1144,9150548936445525671993),(1145,1040432131183337622),(1146,1117010367546597430),(1147,2892119),(1148,1153027619828416685),(1149,133606032556210),(1150,16309330098),(1151,12617924747),(1152,29319845722916825407553568),(1153,770195809622556718),(1154,824241204979908742),(1155,129204428857510),(1156,129758144315567),(1157,16443654365),(1158,1094504467595583658),(1159,19647258394225192422604814),(1160,3383631),(1161,279803768576604378913216659487),(1162,29319698112943135964528654),(1163,1540350375411367958),(1164,1094503917571162290),(1165,9187528005075795230806),(1166,2744607),(1167,9445818439364976681120),(1168,26599578080260235488075790),(1169,77380440023883640663900343),(1170,1040432130981970062),(1171,12282388510),(1172,16443654361),(1173,13208413754460270542886),(1174,783706608773414958),(1175,16309330130),(1176,14508844000472858901004302),(1177,77380403125894095124070576),(1178,140754200338616),(1179,101167351931027),(1180,1153054010322264240),(1181,3481969),(1182,133603012305062),(1183,129206173802669),(1184,792727553399939208),(1185,1035947773276839975),(1186,564567761230167837053526679702),(1187,9445795929612371230750),(1188,1400645325454360590),(1189,2028448957264014187361744988487686),(1190,2028404384168011861222355525255174),(1191,13872496542762679066649),(1192,1117021363333701687),(1193,19647258394225192691040270),(1194,121510196510876),(1195,1441255788969918496),(1196,15200918842137100353568),(1197,1116976274834137143),(1198,1026942225773822109),(1199,13872496542762075086873),(1200,13208332681418425950255),(1201,1121528814205984944),(1202,129207784136843),(1203,129207784038539),(1204,13872496541113814548536),(1205,111229071119975570261942358),(1206,19647258430258388293386262),(1208,103915594293390),(1209,1103514963975757970),(1210,9150449786876590481433),(1211,1094495120404332698),(1212,3449191),(1213,999917328870465671),(1214,68916963067816319242567830),(1215,633900262407324427256386420936),(1216,986385087162826907),(1217,13872496542762007986201),(1218,1153054008711512224),(1219,633900564749477809754446954696),(1220,1914056233065988110),(1221,134154512908366),(1222,77380402909694921509437592),(1223,8539496118570289373311757392994342),(1224,133602945056918),(1225,133602945089690),(1226,106114483306650),(1227,119311374540934),(1228,8966117539351138853014),(1229,1153027619090071709),(1230,8966135555399117086874),(1231,12986944727638752886809),(1232,1080993118353596618),(1233,1292586425544015904),(1234,999919527894032538),(1235,10551929440923711389721),(1236,133605831098551),(1237,133056142303399),(1238,127007620407462),(1239,1099011915513651410),(1240,8634076146574324023500),(1241,16926990841650492131688462),(1242,1441187618644819997),(1243,9445854494553160679600),(1244,9187564043226112983216),(1245,29319698144468883111936022),(1246,119861063278730),(1247,128656552321195),(1248,1153027620096811168),(1249,1292586425275514912),(1250,29319698112917294823981070),(1251,136355549880537),(1252,68916704768357243251392650),(1253,7674746351356409479308),(1254,134156727894199),(1255,8191327264457341853834),(1256,116560246309013),(1257,23878056036510077672480790),(1258,1117026313418997970),(1259,1117026313083437239),(1260,11678351406),(1261,55497297295262840561903855236347904066),(1262,29319698112943136233275424),(1263,1544765462205054998),(1264,1292563883072307222),(1265,30225064149931420949954570),(1266,8966176093294126874824),(1267,29319661219450040407744537),(1268,77682376299340427330666638),(1269,16645005524),(1270,29319698112917294823981078),(1271,3514711),(1272,13577312604388730871887),(1273,8523395679382683443335),(1274,1094503914349478027),(1275,1094503914081181830),(1276,26599578080272879938953242),(1277,12987052816778052313120),(1278,127008761258150),(1279,103365838323851),(1280,999917878962176135),(1281,819708462857895969),(1282,3579064702804747878429),(1283,11437373169657520209951),(1284,10551929453568162258970),(1285,77380439974334700256157849),(1286,13208413754460270772294),(1287,950360688727310483),(1288,936845488912662561),(1289,1044962122311319752),(1290,74962256293719262832951494),(1291,1121530463808970968),(1292,9150404751430072582169),(1293,29319845722928921377816598),(1294,5213111645829512002355944363393038),(1295,1504311682318065738),(1296,129204563075226),(1297,94018647244934),(1298,9445723872569230336154),(1299,1508759207657734176),(1300,66498779238544706291056793),(1301,999919527894007947),(1302,1094503917571096746),(1303,1044962122311057582),(1304,8966198612941531087050),(1305,999917878962077719),(1306,819684822149750799),(1307,792729753094414482),(1308,1080993118353195178),(1309,1932088225909260358),(1310,279807395206457740615961870370),(1311,4464548965583463874585),(1312,132504104575136),(1313,1288114707726852118),(1314,999920078252826699),(1315,34155991687204313848217632),(1316,12616884251),(1317,1153027620096704561),(1318,999917328870269063),(1319,1585331396774920224),(1320,1441218405574549536),(1321,117269494144196338226946082),(1322,11806353092076122865689),(1323,122105197422654854925770786),(1324,1153054008711544992),(1325,1153054011597332656),(1326,132506722107585),(1327,1153058410180575321),(1328,74962366992199753001500882),(1329,117657945710681),(1330,100059182276633),(1331,1153054011328954543),(1332,9187564044325960188108),(1333,133605831155925),(1334,1121521666105204940),(1335,1085496717980950733),(1337,7674768884197953224840),(1338,96768768655495),(1339,132502896590990),(1340,129205234163866),(1341,8523395679932774801543),(1342,1855536378696433693),(1343,1058467972988493963),(1344,1058466873409683595),(1345,1504313881341321230),(1346,1044962122311344342),(1347,1121521666105114777),(1348,1121502421899804825),(1349,9445854495101909893304),(1350,1094503917571219669),(1351,8191345281055679815827),(1352,133053524918442),(1353,136353804386393),(1354,999920078253801619),(1355,100616455241875),(1356,77380403125894095123636397),(1357,1153054011597127761),(1358,8670987648019666911370),(1359,1058470171877130378),(1360,1094498968963268755),(1361,1153058409174188184),(1362,1067475172176052429),(1363,999917328870719511),(1364,133603280740506),(1365,133603280502931),(1367,869298644146430006),(1368,819740900598718518),(1369,819717261098623030),(1370,73450582456298422295117878),(1371,106115557146678),(1372,12617859219),(1373,1004423119869763607),(1374,12282388576),(1375,8006855301971831169081),(1376,1360178899908419598),(1377,1896072624640639014),(1378,571996609764109550677930729494),(1379,13208337187767973437478),(1380,69823878784448976383066262),(1381,105565801291932),(1382,98416425255046),(1383,8486502191235264069775),(1384,8486502191235264069766),(1385,69521425968616430548181126),(1386,1094498968963571890),(1387,16616688737389691836617105506075492358),(1388,1040432681274695830),(1389,11946639421),(1390,8412503522113875951750),(1391,8523413684433464967302),(1392,981868288160571425),(1393,11142297321521979711502),(1394,8523422700980582056135),(1395,140752857792632),(1396,1049460773398061206),(1397,77682634553770656021209174),(1398,1080993118353178778),(1399,127008760782983),(1400,8523395679932774949014),(1401,999917328065019993),(1402,5030636811788055126606656084033682),(1403,1040455769877831815),(1404,599230082477750450636423577739),(1405,1089992620221554834),(1406,1035927976296177703),(1407,1121528813870399654),(1408,129757003464874),(1409,74051170959814380025741344),(1410,7674638251220114931847),(1411,1585320401054203933),(1412,12322888959833724805134),(1413,12617969311018801094687),(1414,85768349950013),(1416,12322934001327489499150),(1417,702614872546091038),(1418,26296202859679909463449614),(1419,105557411618831),(1420,11031450212346624032774),(1421,133052786663488),(1422,16241754258),(1423,1026926829792256142),(1424,8412584590757808431250),(1425,125356138160300),(1426,1409054),(1427,1153027620096835737),(1428,103365905604778),(1429,103365905604781),(1430,103365905604638),(1431,12886310976),(1432,8892118868581959295122),(1433,788225053955416210),(1434,824256600088977543),(1435,136355751149746),(1436,11946795162),(1437,1116998273120755879),(1438,1040455773099180166),(1439,1094503917571063974),(1440,8486466149785069477952),(1441,1094503917638443174),(1442,1860043827621675046),(1443,96218878525582),(1444,9150287705671201398812),(1445,1117012564556652633),(1446,9150634525731852050582),(1447,73450730043779953600913542),(1448,8634076146023963771018),(1449,119857237205085),(1450,819711762869313590),(1451,8966104026349072146571),(1452,11812593803),(1453,1058470171877171338),(1454,1026926830597570735),(1455,127008962789590),(1456,14631010397),(1457,67103352950441142543122578),(1458,96768768491550),(1459,864785697864908954),(1460,806241102067851402),(1461,16175055041),(1462,11611234334),(1463,963853889651286094),(1464,1085496717980590253),(1466,12987016787981905813536),(1467,13577348635934797389872),(1468,16174686238),(1469,26599578134329822517215302),(1470,140754200338648),(1471,1085492868750647500),(1472,999920078253867165),(1473,1094503917571219657),(1474,8597119597583875031180),(1475,15771983902),(1476,8966167083895043580058),(1477,128653061726295),(1478,1508732266602610702),(1479,133051108237399),(1480,96768768655499),(1481,129207784521867),(1482,15772475422),(1483,846772947549085830),(1484,999914576467411037),(1485,1292586425275121693),(1486,1080963972637270070),(1487,10551893420373029634070),(1488,106115087343670),(1489,86444910960509036817276950),(1490,12987016787981637378080),(1491,869296444452053046),(1492,96768767614991),(1493,119860794843274),(1494,129207986045146),(1495,15772459226),(1496,140753663467696),(1497,1094475325906272403),(1498,1117024664487215270),(1499,9482684926257677287563),(1500,914327493124898955),(1501,1117025763930808425),(1502,1117021365884297321),(1503,136354744074360),(1504,16644407416),(1505,70730536269184798213693594),(1506,129205234172079),(1507,981870491076845706),(1508,128103306305670),(1509,103366039625875),(1510,968375087236792473),(1511,136355751149751),(1512,6241370141),(1513,68916963058810219499495578),(1514,17181663447),(1515,124806382346412),(1516,16242213036),(1517,1982636),(1518,1859756),(1519,1026915284248772742),(1520,125355869659270),(1521,1153027619828392109),(1522,981896331814846620),(1523,13872496542763753201720),(1524,1099011914909573335),(1525,8966117539351138852999),(1526,123615100178952994481725446),(1527,999920078253801629),(1528,12953559070),(1529,1153027619828269086),(1530,1153027620096827552),(1531,1153027620096901273),(1532,1058467972921311371),(1533,56630687883294),(1534,6789226074074460012574),(1535,125357010608285),(1536,125355735359642),(1537,96218677297287),(1538,125357279043761),(1539,133603280740522),(1540,133603012305031),(1541,8412544060559849742471),(1542,11409006643),(1543,96218878656654),(1544,65288783485251954930679943),(1545,12618036865013211848726),(1546,101167351849095),(1547,1153058407831904440),(1548,96218677297291),(1549,134704402981043),(1551,824254950485901447),(1552,8855495625550784340138),(1553,1080993118353236138),(1554,132502896558222),(1555,968375087236792467),(1556,1040432681274720431),(1557,487326889777570693352502436104439022796830),(1558,1892382),(1559,9445854496752922329272),(1560,1153058410046750904),(1561,1094495120404078731),(1562,77380440032882043758493848),(1563,1917100),(1564,103365838479507),(1565,125355869692042),(1566,136355750756524),(1567,8965986916268032540844),(1568,14967038030),(1569,1409102),(1570,1035927975088218151),(1571,1616818657659502606),(1572,963870386016215063),(1573,1409120),(1574,69518842685763405895426071),(1575,2744631),(1576,255032272593907155633241767950),(1577,8966144560948835467414),(1578,279803768724178316658479456278),(1579,1094495120404390089),(1580,12322780866295170981919),(1581,100949106358957323512569887),(1582,11437373169657520111647),(1583,10588822941716789379103),(1584,71032472490595090481488023),(1585,67103352950441142341681286),(1586,6936809038262981484714),(1587,1094480824605450379),(1589,134156727763127),(1590,77682450086326068554645651),(1591,1157558710065111223),(1592,1094503914685259949),(1593,77682450086311775037743282),(1595,11843201538727830872090),(1598,52779712503823),(1599,6442835983),(1600,59489727718065806582250451057600938015),(1601,11806425149670160719904),(1602,1080981564823355473),(1603,96721961212530328882053168),(1604,15052993577442286829634),(1605,133605831172243),(1607,29319845686895725909688352),(1608,14942313113000029519938),(1609,11143175519600959127590),(1612,1058470171944239243),(1615,129206978961494),(1616,1058470171608195158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191e3fd84af1941 0x16d2330c4af145d 0x1aac518891106ea 0x13a428489f10652) (w 0x2f3c3ec86470cc2 0x16fc29a87fb095e 0x6cc3bf81ef0fde 0x111415086528b6b)) (q (w 0x16942be85850882 0x150429d823f0b56 0x212435586bf1102 0x1e6464281bd09a2) (w 0x1d543f887c709e2 0x1dfc3f78535034e 0x1ff43fa84eb0366 0x1e62150c1ef0b7e))) (q (q (w 0x6d40de829b127a 0x212443184d10b0a 0xee42a086ab0d5e 0x13ac0d385a50fb2) (w 0x24f2278c4b30fea 0x6f43cc826518e6 0x13c429e453b836a 0x1cb2278c7f509d6)) (q (w 0xc44176870b02fe 0x12942c281790536 0x1fbc29b85ab0b4a 0x25ac2df87fd09d6) (w 0x22e435586bf09e2 0x14ec26886991092 0x1fd427582a10966 0x1ff43f781a70b6a)))) (q (q (q (w 0x6cc3bf81ef0b7e 0x16d6244870a8b4b 0x1fdc2d2823b06a1 0x1a4c27843518ff6) (w 0x1fd415084eb0a76 0x169411d87fb06a2 0x1ff43f781a70fee 0x6cc3bf81ef0b7e)) (q (w 0x7be12687568367 0x22dc150c37d176d 0x8d44c080310e82 0x12bc3f681ef0466) (w 0x2bac0f981b30ff2 0x7be0d987f90b7a 0x77c31543518ff6 0xe9c2e9835489e3))) (q (q (w 0x135405d804f0112 0x22bc14382270456 0x1f1c3cc88f1037a 0x16f43fe81a70eaa) (w 0x1ec42bd83510efe 0x6cc3fc87ef0b82 0xd560458172834f 0x99416e81370e5a)) (q (w 0x22e43ec84f1034e 0x21bc46989111092 0x147c31d8643109a 0x16f425787f50af6) (w 0x1fe42e087b10fde 0x147e1a8877f0366 0x21bc3fa81a70fb1 0x18ec424891111a6))))) (q (q (q (q (w 0x23c464386431172 0x1ec42de851f179e 0x6cc3fc87ef0b82 0x138401c886a834f) (w 0x14541be8545116e 0x1fb464584f10a36 0x18ec43781a70fb2 0x147c5e788f1190e)) (q (w 0x17043d887ef0b7a 0xd443bf81b30ff2 0x8da0d3c7f70ff6 0x1fda1a8cc150382) (w 0x5243a041ef83de 0x22b445b82f909e3 0x17542b785b685f3 0xecc22086530d4e))) (q (q (w 0x18f436884a50946 0x147e32188b913f6 0xf040208a1f06e5 0x10c4549849b09d2) (w 0x16141ba8379066a 0xac423c83cf10ca 0x1c2c2ea81471702 0x11fc2d384891912)) (q (w 0x218c45c89fb0a3e 0x18ec31f86431222 0x1f643f682f90fe6 0x7bc3bf8241047a) (w 0x1ff42dc857b034e 0x1fbc2e087b10b7a 0x1fe43e387f10eaa 0x23c2020c7f70366)))) (q (q (q (w 0x10417e829b1812 0x15ec2de87ed05f2 0x1fe42e087b10fde 0x146a020c7f70366) (w 0x2fe41be82dd0abe 0x1040fb87ed0296 0xb62020c5b90fee 0x1fdc3f68147193e)) (q (w 0x104174870b05be 0x6cc3fc85c10f62 0xc3c59440418ff6 0x13f42ce41a78612) (w 0x7be30285228367 0xf6a17cc5250b05 0xa221b9c5690eca 0x6d4119449b836a))) (q (q (w 0x14ee07b85c48a47 0xf0454387750669 0x194a2a2c9b9077e 0xc40e7457b8882) (w 0x169642681728b07 0x21d22e2c38d1295 0xd5c27d462b8772 0xcd227dc4d109aa)) (q (w 0x191e2aa8939073e 0x14ea330c1910621 0x12ac268453b81e2 0x1ade25584fa8d27) (w 0x1352362c1bd0511 0x8ec11547758956 0x223e0c980ae9103 0x224e042807f0ba1)))))) (q (q (q (q (q (w 0x1cb249cc1930621 0x2294114496b9892 0x26e62578b3c92df 0x145a50fcc9114ad) (w 0x85c28b4a3183d2 0x14ac5344a718416 0x2dfa295c5550aae 0x2ab62958a69877e)) (q (w 0x3844378ac1052d 0x2b0617f88b50c76 0x2da2575c2590ead 0x70c56c82931722) (w 0x13fc1e08556961f 0x2dce106890c96d3 0x1542514ca290669 0x22bc3d443e987d2))) (q (q (w 0xa9c17e4b7f8f82 0x2ede15387029723 0x161a390c72104c1 0x307635f82fd0b66) (w 0x2c54426825f12b1 0x227411449598cce 0x21fc253489d85fe 0x31a60f286bc90ff)) (q (w 0x6d41124c739802 0x38416c829703be 0x5cc0ba82df026e 0x19142ee889705fe) (w 0x31d62038498844b 0x161c17e85b30945 0x218c31d867d18f3 0x31e263dc5fb109a)))) (q (q (q (w 0x234c45c863b0d7e 0x2ea462e4c798c66 0x67c14c4ba98cce 0x1af400a800f0026) (w 0x128c0a982fc990b 0x176c45c863b1412 0xa120a9c63311a6 0x31ec63c8a091492)) (q (w 0x2c9422f80fb054e 0x1ea2524c43905e6 0xa9c3a381490e82 0x97c4568b7e990f) (w 0x5cc32b4b7f85ba 0x31e45bf81370292 0x6d424c8c8718f6 0x8cc03e8091011e))) (q (q (w 0x292412581e5046a 0xbca524c439080e 0x2dfe16b82dd041a 0x321e11a81f31079) (w 0x225c646c66700fa 0x1e1c251823b0d12 0x4c264ac4890f56 0x25c3468acd018e)) (q (w 0x2f045a38091011e 0x12f204bc18d16fe 0x22e42db84a50776 0x18f43218a3d0da2) (w 0x8ec12982ff1082 0x25a51ec7730fae 0x1c7439f8c950862 0x25e0bc818d1492))))) (q (q (q (q (w 0x564102838d1199 0xbfc2528097026e 0x21342fa863b0cfa 0xa7451e8c8d0bf2) (w 0x1dcc41687d70546 0x10dc17484890f56 0x1c7439f8c950866 0x25e0bc818d1492)) (q (w 0x94c4208b750fd5 0x213446988b91752 0x25c4da863b0c86 0x1c743d5873f0912) (w 0x25e0c681791492 0x1f0425783e113a9 0x19bc5a087bd0792 0xf140118bed0f5e))) (q (q (w 0x282458584110272 0x19f444b88e30cce 0x122407d84a30d12 0x1f0c38287930872) (w 0x101c3a487ad0e4e 0x3cc09d85d0840b 0x22c0ba817301f2 0x1a240d688970f2e)) (q (w 0x128c120823d0562 0x1c0c2448787140a 0x10e43cf87450f2a 0x172c2f8813c919b) (w 0x28f603f80bf0be3 0x5c438386fd0376 0x281462e828502ea 0xa9c07d8c7b18f2)))) (q (q (q (w 0x2812466c439119a 0x233439286fb054e 0x4e44494ba98872 0x295c44b86671412) (w 0x2814251829d0d12 0x1faa449c4890f0e 0x32563338c8d8116 0x1aec1c585710b6d)) (q (w 0xa7452b85d50ca2 0x26d42b8c23d0546 0x18ec33e82ff094a 0x32542fc884d0da2) (w 0xba444984370866 0x1c743d5873f0912 0x2ea43eb882d0ee6 0x5e41028097007e))) (q (q (w 0x52c3864097831a 0x8d412586bd05ba 0x1c4c34581f1011e 0x19ec0478b468d77) (w 0x32565bf8265163a 0x1f414a82d30469 0x4dc0b8817301c2 0x326e0a58498992f)) (q (w 0x225c64a8c9717fa 0x1e1c251823b0d12 0x228449b86bb0912 0x290a35dc4070872) (w 0xb744268a4381c2 0xbfc35e863b052a 0x23c11a823b0496 0x1cfc34682e903e2))))))) (q (q (q (q (q (q (w 0x228435d882f0e3a 0x99438d46bb926e 0x8b264acb7f17fb 0x325e0ba88a5914a) (w 0xb740da80e103be 0x2ff464ec293052a 0x327e01f87090116 0x225c0b9808b0e11)) (q (w 0x1c6a650c4a30d12 0x52c651c68b1812 0x10e409b8ca116c2 0xfc49b86fb193e) (w 0x318414b4c9f8d76 0x24cc2a884d90932 0x149c0f685190a2e 0x20ac41f883b0d7a))) (q (q (w 0x101c5bf85b904ca 0x1f542e88a5698c3 0xa54132876f1052 0x1fc04280e101e6) (w 0x195a650c17302e2 0x31d439e814b1812 0x225c63081371942 0x8ec12282b10d12)) (q (w 0x12243c38a050946 0x1aec01f8937193e 0x84416c4c618872 0xdf424c4c9f8436) (w 0x7dc16c82f3127e 0x9946468c9c9943 0x1cfc35d8843007e 0x1aee0bc818d18c2)))) (q (q (q (w 0x30240cf814b1019 0x318435d8843127a 0x1aee49b818d02f2 0x2dfa646c2650f81) (w 0x225c64682951486 0x122421c84a30d12 0x1c9c521c7c30e0a 0x6340bc80970d76)) (q (w 0x32565028c94812f 0x218c17e85a90b0d 0xa6c34486810c8a 0x2041db864e994b) (w 0x329425184a70e12 0x5c40b980f901e6 0x1bec1628c95026e 0x31ec38387110dfa))) (q (q (w 0x193e21c829b140a 0x1f04635846f0f65 0x1a0443185870ad6 0x122464684a316fe) (w 0xa6c3278705040a 0x1244a5464f8872 0x56407c80f3071a 0x2dfc09b817102e6)) (q (w 0x1294162884304ca 0x10cc42685f51172 0x18ec31e8643086e 0x26d424482e9140a) (w 0x1dcc3e1871d0e7e 0xa6c32787d7105a 0x25e0bc818d012e 0xa1409b825f16fd))))) (q (q (q (q (w 0x18ec42688d31412 0x1e742ff80fb136a 0x32363da870f0e62 0x4044818c7d1939) (w 0x240e49b82dd052a 0xb5263ecabd16fd 0x1ffc0f68471127e 0x31f46258abd102a)) (q (w 0x5e404b818d191a 0x4f42f9866e812f 0x4f2337c0c10792 0x6b42f98003000e) (w 0x12042428c910ca6 0xc6c18f84128007 0x17ce29c82fe800f 0x88c64ac237007d))) (q (q (w 0x88e11d807d036a 0x1c860cd80bf0e41 0x81c29b838b0d4d 0x2822103c5b7094a) (w 0x27421c5c0fb13c2 0x16e42cf81310ae6 0x1a9e25783948a6f 0x224a4f0c5290a2d)) (q (w 0x1e943e888210ece 0x10c454389e10e2e 0x1e9436288309127 0x139c0b885fb1186) (w 0x156c07080370a36 0xfc449859f0a6e 0x97c2dc89351806 0x92c4c046c5807a)))) (q (q (q (w 0xd429b8893007e 0x24d409b86bd0d8a 0x9ac23882d30b72 0x295a362c03d019e) (w 0x1b144564ca5853a 0x33c0a680cf04d6 0x5e42038c9b0d8b 0x16c264dc097031a)) (q (w 0xec438b8ca78912 0x4c4070802f0156 0xf406f803f1126 0x15940d28573146e) (w 0x16e449a81370ad2 0x11bc0a4893f1076 0x84c63a814b08e2 0x224e16a82f30432))) (q (q (w 0x53440381ed0029 0x32a603385b9126a 0x1c5a655c2e90e11 0x3ec62a4cad895e) (w 0x2ab43f287a51072 0x79410581ed007e 0x16dc25d8206995f 0x24d4657800e9963)) (q (w 0xcf44b04cb38b72 0xfc38a8979196b 0x28240f984af0bf6 0x122438187090e2e) (w 0x6942b984a91966 0x2c72659c5690aca 0x524659883b03da 0x224c0338ca908de)))))) (q (q (q (q (q (w 0x5e464d8893826e 0xfa64dc18d012e 0x1c32654c1e5048a 0x2824426863b136a) (w 0x32a438c4cb38f36 0x8ec16f8aad05aa 0xc0417e8bdd0ae6 0x18ec2b48565136a)) (q (w 0x28241c5884d04be 0x1712654c92f0b72 0x56425280f30102 0x17d445c817102e6) (w 0x18ec31e8643109a 0x26d400c84370866 0x1e5c24482e9140a 0x1d143ca87030e8e))) (q (q (w 0x52465485c58f3e 0x4dc659814b08de 0x18ec4da871a9953 0x5242e28a09109a) (w 0x4dc6548cb30296 0x5e464d829b0b8b 0x1cea64dc18d012e 0x10c454380510a4a)) (q (w 0x146c28b855b0b3e 0x1c7c39a85b905a6 0xbca654c7390e52 0x32ce16a85170436) (w 0x1cdc19e8ca9170e 0x1bec5e88c2d0e72 0x31d4238873d0e56 0x102c1d7872a970f)))) (q (q (q (w 0x12c06b827112da 0x179403780010092 0xe3432583270bc2 0x22e40ab8159094a) (w 0x190c0fd89110bea 0x10dc219863b0c7a 0xa6c50289b5164a 0x2f4439282e9170e)) (q (w 0x326c39487330df6 0x25c0878179026e 0x88c3384001831a 0x10c425189010d12) (w 0x22c5a3803e8093 0xbdc4c4404b80fa 0x5d44d9806f8bfa 0x77c0f9803f0116))) (q (q (w 0x81a06bc2df05b2 0xecc2198207897a 0xbfc25284a3076e 0x2134368863b0cfa) (w 0x7cc5b342718bf2 0x1f4045803f168e 0xa74138840b8cce 0x1c2438b80d712da)) (q (w 0x97c07d87070e22 0x12f465840d796fe 0x128c1c684370866 0x19f40ac800705fe) (w 0x17d436888dd0c76 0x16c42fc85fb109a 0x12f617480fb1412 0x10cc2cf856b1961))))) (q (q (q (q (w 0xbfc2518431086e 0x237431d867d000e 0x17e42fd884d0da2 0x14543f245e18b72) (w 0xb6401f821b0116 0x1f42dc8caf168e 0x167c2b9855b0d7a 0x1245bf85b9126a)) (q (w 0x35c17485e10cce 0x3ec2bc8b7f04be 0x20404385f08093 0xba42f0840a8bcb) (w 0x12438d87e91076 0x139c38a404981f6 0x192e0f98c028c7b 0x91438a85450e31))) (q (q (w 0x8ec325803f037a 0x18ec14482ff036a 0x102c2fd884d1186 0x328412f82690d16) (w 0x1c6c07d840716fe 0x122438485af0e2e 0x63400081790092 0x102e04b85b9126a)) (q (w 0x5d2338c04b08bd 0x157c20a49018bc2 0xde423d89898aba 0x24040708537150e) (w 0x9a43a3803d0ce2 0x24d42038b7f1942 0x1c0c17484890b72 0x1e6c3cb87a90f4a)))) (q (q (q (w 0x25c0bc840b16cf 0x1c5a205c18d0002 0xb7c35e82d903da 0x18ec4da82fd0e26) (w 0x97c07d828511a6 0x1e9420b87a697a3 0x22e425283b11566 0x1224559c9b50c86)) (q (w 0x2dfc5e8870308be 0x16e40bc840b0536 0x167a205c001031a 0x14541bc855b150e) (w 0xb64179821b127e 0x300e5bf85b9126a 0x1cbc39e8739068e 0x102c000818d012e))) (q (q (w 0x68c325803e868f 0x328413481b5037a 0x1ce439e82830e6e 0x26d431d88d3185a) (w 0xa6c5bf825f0df6 0x6340bc8407068e 0x1bea000c40b0002 0x6d444c43478912)) (q (w 0x102c000872498eb 0x26cc03786668003 0x26ea037c0fb0116 0xce619c8437076e) (w 0x2dfa205c379150d 0xf46084c9b84ca 0x167c60d84050346 0x304615f89370b72)))))))) (q (q (q (q (q (q (q (w 0x19c03482651965 0x32a60a688071016 0x115400785290669 0x20ec33d851708ae) (w 0x24d413282d31822 0x32c615f89370b72 0x195c0b884890bc1 0x32c414a80e10202)) (q (w 0x52c2388ca305d2 0x24dc0bc81371952 0x102c49f4ca3857e 0x32840f68c1105b2) (w 0x2dfc41d880b0d7a 0x24d42038ca31936 0x2ab2205c2bf0b72 0x7b44f04ca384b2))) (q (q (w 0x2658c3791953 0x604b818d0816 0x156c46e8a5f0821 0x146c2fd829b1682) (w 0x11c40b8838b145a 0x16e4203813705a6 0x297e12f87af01f6 0x32de60181ed165d)) (q (w 0x2c5465cc04b165d 0x97c52f8cb70536 0xfa52fc7af0e4e 0x7cc3dd8b4112c2) (w 0x32cc25484af12f2 0x11bc0b885690bf6 0x2dfc3d7813708e2 0x1ef43d987c114be)))) (q (q (q (w 0x1e4c0c6872701f6 0x404b8179080e 0x326c0a5874a94bf 0x6343d987c11812) (w 0x452f82bf126e 0x230c24d4001812e 0xcf430587748937 0xa744098a53037a)) (q (w 0x18ec40b89b50a8a 0x213411d824512f2 0x22c33388b50bf6 0xba4408875d101e) (w 0x26023aec81901f6 0x25b414d8c030c22 0x1ed438782e904be 0x20540f988190ffe))) (q (q (w 0xb742388cb28c23 0x1d7401f81f30c22 0x3ec40a87ff0fba 0x1e740c6870f0e62) (w 0x43da809702f2 0x52c604875e8eeb 0x2af448187ff1032 0x24dc00081790e62)) (q (w 0x63ba8097057e 0x138204bc49b0bf5 0x128a24dc1b30ab6 0x13f424d47758872) (w 0x77c287449b8b72 0x8b426a850f86ea 0x203e0de833d18b6 0x199a000c1930001))))) (q (q (q (q (w 0x2d1c35e49038446 0xba4480807d14bf 0x16e449a857901ae 0x7b40074cb781f6) (w 0x1f944fbcc0313ee 0x35c17489010116 0x24d42bc846708fe 0x240206bc0fb0b72)) (q (w 0x1c6c3f482e90116 0x11fc65b803f01ae 0x1ef206bc0fb08ce 0x119c06b87c113ee) (w 0x35e2dc89350922 0x8ec12286470f4d 0x14dc4a983fb108e 0x77c0f980e1007e))) (q (q (w 0xf43388c031202 0xba41348ca10e8e 0x1c0c3d487a50f2e 0x5e420380d70f26) (w 0x634248846708fe 0x35e2dc89350002 0x8144668a49007d 0x199c0258bbe8c8f)) (q (w 0x3ec4b6829d04e2 0x1c743d587eb05d2 0x191c3eb882f105a 0x124423380d7040a) (w 0x423f8179031a 0x245c615404b84be 0x18c4319888b13de 0x1cac19e85b90512)))) (q (q (q (w 0xe7c11d894681af 0x211c543878700a2 0x35c07085370862 0x195c453803d037a) (w 0xcf41348c031942 0x1cac39c873d0e6e 0x2e1c24886fb185a 0x11fc2dc8407031a)) (q (w 0x1c7c393825f0002 0x12c39287350e52 0x28140c686fa80a3 0x14439f8439054e) (w 0x5e402587270e4a 0x57c0ad82d68097 0x12442338b7e80a3 0x402580d780a2))) (q (q (w 0x2c5465c87ae8097 0x117a102c25f17a2 0x8143c987031566 0x124423382058b72) (w 0x423f8179031a 0x406b804b0536 0x155429387388c8f 0xec439d8b2504b2)) (q (w 0x190c45c84a516ea 0x63437d89b50e56 0x12c14d86470e4e 0x423f85b902f2) (w 0x191e2008c1a8097 0x994025840b0f81 0x290a205c18d0096 0x63402581790d76)))))) (q (q (q (q (q (w 0x193c42146718816 0x9940bc86710d77 0x35c205818d0096 0x249c025440b8002) (w 0x64c00080d70816 0x18443ae87828097 0x1ed40bc870f0fba 0x634025873101f6)) (q (w 0x184655e879c8817 0x3232205c04b0816 0x19c60258179031a 0x634248846718f9) (w 0x4025840b0ce2 0x60c9800101ae 0x9ac2b983ff0b3d 0x83c0b580c701ba))) (q (q (w 0x31e0f28c0e8097 0x35e2dc8c171709 0x16e449a8caf16d9 0x101c24c848b08fe) (w 0x51c16c85b90096 0x1c92025c4070932 0x12c35e416b946a 0x16e449a800102f2)) (q (w 0xb0c2dc893517fe 0x2864370404b8002 0x25d4371440b92b6 0x1d642f8446792b6) (w 0x312407786da8ce3 0xe9c58a4783880e 0x233639f87eb074f 0x31e439383a70f5d)))) (q (q (q (w 0x22e420884a7119a 0x1e0c142863313de 0x238c2f343a788ce 0x2d40608111081e) (w 0x31ec4d381750bca 0x1e5c3d582b71892 0x1e5437087930e4a 0x12c54983a70e8a)) (q (w 0x40bc8407029e 0x12e000819504be 0x40258265171d 0x12c13286f6874f) (w 0xabc52b45e58002 0x324445a82fd0bcf 0x19f425188cd8b5e 0xce40ba884d0c76))) (q (q (w 0x1dbc41487e90116 0xfc13280eb0faa 0x31cc13289270f82 0x5e424c81470bca) (w 0x16e40008aa30096 0x5d21d3c3a7080e 0x240607585e58116 0xe9e00083a70329)) (q (w 0x1cf415b8c7b1201 0xfc42187c10fd2 0x5e42038a930dee 0x9944158c72922f) (w 0x101c0ca8499028e 0x12c13283a7122e 0x4c61d404b8002 0x245e2dc8b7c874f))))) (q (q (q (q (w 0x251e00a80130299 0xc024bac2590d79 0x240e32288971206 0x1f92497c92f1055) (w 0x15ac4c549f78772 0x1b245858587078a 0xa14481825f0cf2 0xa9c21c8153050e)) (q (w 0x1e5c3f5870901f6 0x91433941538e56 0x240e1be85168ce7 0x4c4c5c19f0525) (w 0x22c64e4a19801e 0x28c5568504946b 0x9ac29b85730086 0x6340d882d51572))) (q (q (w 0xd3a521c5b90b3e 0x1144049842b01ae 0x82c107814d001a 0x114c0c68a4300ce) (w 0x2dd2521c5b91166 0x27c2524c6730926 0x1f6c4048b750926 0x1cc051821f0a3a)) (q (w 0x2ae4135814d0a6e 0x114c0c6817905aa 0x124e2dc88b309d2 0xeb42a08245162d) (w 0x19f434189111276 0x14de40483b916ea 0x10ac26b85691015 0xb4c033814d08a2)))) (q (q (q (w 0x63452184fd0926 0x124e2dc88b308a6 0x10c09880c501bd 0x101406f46838656) (w 0x156425640c5818a 0x14dc19b842b09ce 0x7242aa85050fb6 0x1a0c098803d014a)) (q (w 0x5e424982130436 0x31445984e9007e 0x6342dc84530b3e 0xee44398b748927) (w 0x156617488b48a6f 0x1cec38c808b0f7e 0x1f6c06b823b0a6e 0x2b7c65184e90a0a))) (q (q (w 0xfc135855b0ae6 0x35e2dc859f0362 0x2ac1d885b10e5d 0x18406b88ff0426) (w 0x464211814d00e6 0x124c070810301fe 0x114c0c6813702f2 0x146a249c5b91166)) (q (w 0x2ae45f2826b0ab6 0x135c215487385aa 0x29405185550a0a 0x6342dc86830262) (w 0x14540a680d101fe 0x21cc49f821b00d2 0x28e0c680c503da 0x167c05184930ffd))))))) (q (q (q (q (q (q (w 0x12645b084531166 0x81a051c18d0b72 0xfac13b838d076e 0xbfc17e84a50946) (w 0x18ec33e815702b2 0x17e442685f50da2 0xba4244808b02e6 0x1ec43ec872d0e16)) (q (w 0x125c3e387f10fde 0x5e409b818d0146 0x28e2bc803f0002 0x2024062c2450a6d) (w 0x81e20289d082b3 0x129409886010d11 0xe360bc83b1014a 0x35a0acc1590f65))) (q (q (w 0x38408180ff0846 0x29404f80990262 0x31040ac82590aaa 0x22cc274803f02f2) (w 0x16e4229859f040e 0x12645b087ff031a 0x2bac2aa40a5831a 0x3141c687f901af)) (q (w 0x168c2cf84e9040e 0x22c0c681790b72 0x2ab43fc40c58e5a 0x1e1c11d8159848a) (w 0x1224062843108aa 0x1fbc3d887d90e16 0x2dfc64f80a5092e 0x42dc80a3031a)))) (q (q (q (w 0x35a051c1b1007e 0x4dc1d887f9193e 0x22e40b984a516ea 0x26d431d8643109a) (w 0x1cb438584890116 0x2962dc87b10fb2 0x1c62062c08b0e5d 0x1840a640d785d2)) (q (w 0x84410e8ab90156 0x8ec1d880d70aaa 0x228c18084a505be 0x16e431d867d05fa) (w 0x21340b9872e871b 0x3143d98137071a 0x35c11d8a9a871b 0xbf44518301094a))) (q (q (w 0x108e2dc863b0cfa 0x124e5ba88bb1145 0x34c0d181eb00d9 0xdd419b842b0076) (w 0x27c04c83ab075a 0x258c2aa81cb0762 0x202464f85b904b2 0x31421189110926)) (q (w 0x31041c68b7f193e 0x5e401f80a5092e 0x29424b8b610f66 0x1ffa04cc03f02f2) (w 0x3163f7809f892e 0x46c092818d0132 0x4051829b024e 0x1af41d382dc8133))))) (q (q (q (q (w 0x46e35e8b7e8147 0x12642298917128e 0x49424b8756824b 0x404c818d024b) (w 0x49e3288a568133 0x4ec07b83b31295 0x5cc0ba84a50272 0x1104222884d1172)) (q (w 0x28140e5c63b0c86 0x1c2c04589b50912 0x1e6439687fd11e2 0x1fc43aa87b10fb2) (w 0x72c4da438d8f8e 0x1f2438682a7140a 0x72e40688010eb2 0x49e38886fd024d))) (q (q (w 0x1cbc3cd808b0395 0x125c5b08c410f66 0x2640c680c5071a 0x26601f800102f2) (w 0xb72062c5f70c75 0xc020e5c3a7128e 0xecc2bd40c5818a 0x27ec25284a317da)) (q (w 0x190c42688b902e6 0x120c32944238c76 0x214c4574483890e 0x14745804487845a) (w 0x24ec588867306ea 0x18ec32081df1222 0x22c12282ff12a6 0x174c24184228af7)))) (q (q (q (w 0x200409d87590f92 0x27ec05c80f70e1a 0x213445c817302ea 0xa9c17e863b0c86) (w 0x1806604869c8bef 0xafc49b87fb1936 0x2640008499031a 0x136c1ef842a8c83)) (q (w 0xf40e68a0b07bf 0x167c14b82070262 0x114c08288b304ca 0x6343208497179a) (w 0x2642dc82bf126e 0x6425781cc840f 0x3842118991166e 0xfc045855905fe))) (q (q (w 0x108e132848905d2 0xa6c49b86011469 0x8f4120851f136a 0x1fdc1328423048a) (w 0x1f1c17484890ff6 0xfc3fe87550fe2 0x1c2c24c872d0847 0x1fbc3d887d9031a)) (q (w 0x81c000809902f2 0x77c0da822c840f 0x99460389910bbe 0x136c14d8bcc89b7) (w 0x169226dc10504ca 0xbf45bf863b026e 0x136c5e682df0536 0x125c045880b04ca)))))) (q (q (q (q (q (w 0x147e24b8c410e5e 0x264103803f02f2 0x81c24b87b3031a 0x6f45c68b088133) (w 0x156658c81e2840f 0x168a2d2c29b052d 0x614560460189fa 0x1a0e46a8c5c8c83)) (q (w 0x29a286c50d0959 0x7ac10581a1007a 0xbbc03a82d91556 0x61434183008d3b) (w 0x16bc2d3886490a7 0x115c4f2892890e7 0x13f42dc81b30b46 0x1fa434e8c4288af))) (q (q (w 0x13ea2d1c07d028e 0x1a8c25587e3037a 0x294c2ea860b08ae 0x1d4414d829d0546) (w 0x8f43f285790fbe 0x1f8a22bc2450fce 0x115c2a28c5d037a 0x227411d82450fce)) (q (w 0x25e430f863b0fd2 0x17ec2fe884d1186 0x1f640c285a30cce 0x12222bc7e1028e) (w 0xa6c14e84bd026e 0x1262448579030a 0x2134504813716fd 0xbf44b6863b04be)))) (q (q (q (w 0x3ec0c282e90092 0x1f6422b87090f2e 0x26401f84990f2e 0xa140428a3c88af) (w 0x31ec63c81751412 0x54c21c82a7029e 0x1e5c07d84570fd6 0xfc3ec87c50ea2)) (q (w 0x7ac16c4153830a 0x2c006814c88af 0xbf445180d6897b 0x327c0f685148a8b) (w 0x1fdc630883c8b47 0x4ac1ff89d0913b 0xf408088870266 0x72e35e81ca8257))) (q (q (w 0x300403a820b014d 0xb7417783a687ff 0x23563f4826505ae 0xf460a83ff001d) (w 0x51c3f088d487ff 0xafc32787ea91ab 0x5243a949298256 0x32843f249478296)) (q (w 0x24a449b8753128e 0x54c24c87d911aa 0x2812494c099030a 0xa6c15f87eb0872) (w 0x1f6446a87091252 0x54e0c281530932 0xbbc16c820f02c9 0x24a6177845691ab))))) (q (q (q (q (w 0x31ea4e8c2a71629 0x2c2505c667054e 0x5a4105895d182e 0x3c177807505b2) (w 0x16e449a8147007a 0x3640f68016947b 0xbbc46a892905b2 0x51c51e80a31487)) (q (w 0x1e9a051c5b9126a 0x82c1228aad162a 0xb6406280db04be 0x6c417788d505ae) (w 0x20aa51ec1850b72 0x131458a825f0ac6 0x28f45ee845f001e 0x117a51ec08b030a))) (q (q (w 0x61451e8a4312b2 0x82c0ac49598116 0x235416c80c501b6 0x25643f9875705de) (w 0x6142dc80a30536 0x28e0a3803f0116 0xc425889ad0161 0x1a744ea8335007a)) (q (w 0x82c231848d115a 0x36c06c826b03da 0x24a416b82d902d2 0x6c4177807511aa) (w 0x10e45054159828e 0x6140ac8bc108be 0x9c650f827088c7 0xbdc2d785a90c91)))) (q (q (q (w 0x20b43b9827085ef 0x1c17e82a7053a 0x17ec42688dd0c76 0x3ec3338339116a) (w 0x22b2138c08b030a 0x118a4acc2d703aa 0x1264051803f0116 0x10c443984a288c7)) (q (w 0x56423187569417 0x54c24c80990146 0xefc4ae8a288147 0x9143fc85570782) (w 0x51c0c285b9018a 0x24c09080a682b3 0x2354494820b1822 0xffc60086bd00ea))) (q (q (w 0x16e415f857915ce 0x118e04586408243 0x61415f81211469 0x210a090c147007e) (w 0x118c34485af0eea 0x8960458185044a 0x24a40f683ff002d 0x209a1ffc9370362)) (q (w 0xffc35e84639762 0x16e4112823b048a 0xffe0c28a3504ca 0x8ec12284631801) (w 0x28d4132822507fe 0x20fa112c1850b72 0x29c0498aef1266 0x24a40f6811f095a))))))))) (q (q (q (q (q (q (q (q (w 0x6c403a8c9f11aa 0x8ec1228b1d0b72 0xb64062826504c6 0xa6c045818505ae) (w 0x89601f8147044a 0xffe5ee8bcf17b5 0x1fea112c22505de 0x614231ca3504ca)) (q (w 0x5641b5895c8c83 0x82c0b4811f0162 0x3004177807511aa 0x1fcc320829b0eae) (w 0x51c0518121044a 0x126401f808b0132 0x1b1444940a382a6 0x28c24c814b030a))) (q (q (w 0x2f4402487168243 0x46c0f687a5030a 0xb6416b85b9126a 0x120414e81268093) (w 0x1c17e8489090a 0x213446e863b0bc2 0x199c19c88b50bf6 0x49e045818501f6)) (q (w 0x46c5b38465127d 0x1e942dc8935030a 0x48402482df024e 0x28c0a98499007e) (w 0x46e0c285c48093 0x2dfc1028bd11561 0x12414d811b030a 0xedc2b840498146)))) (q (q (q (w 0xbfc25184a507d6 0x1b4431d867d02ae 0x5cc2fc884d0bea 0x1224174808b030a) (w 0x5d40dd88ea8237 0x2dfc29d85d104be 0x46c09b81390276 0xa8c14e81ad0b9a)) (q (w 0x1c2c09281fb014a 0x1f1c3f887550f32 0x22c0c285790092 0x126051803f02a6) (w 0x2ea413882e90e39 0x1eaa052c03f030a 0xfc0c280a51752 0xe3402480a302a6))) (q (q (w 0x28c01f81850092 0x6944d4867a8093 0x29649b846f0296 0x24dc0d18ca11075) (w 0x4ac0528a3504ca 0x2640c282bf0932 0x1240518153007e 0x29609580a48237)) (q (w 0xa6c32789b50e39 0x5cc426863b014a 0x22c04c8185026e 0x328444e40a5807e) (w 0x24dc0958a350346 0x29401f81850132 0x126405180490236 0x99435d412182a6))))) (q (q (q (q (w 0x2940c2812116fe 0x126405180490236 0x52c23140a582a6 0xafc49b812b116e) (w 0x2943858423030a 0x54c24c80a30092 0x1260c2803f0132 0x6fa051c2df043d)) (q (w 0x1af450c40a58b72 0x4860d1898a8237 0x13ea093cc410091 0x201425581bd188e) (w 0x1dc433f86910d46 0x31452482a31012 0x61416f85ad0b5e 0x2004405803f0116))) (q (q (w 0x2012095c8070eb2 0x18ec33f886f15c6 0x4ac2bd82ff1012 0x614405879b100e) (w 0x114c24b803f0116 0x6f41a983408257 0x15411683af0756 0xb64338865903be)) (q (w 0x101c16f82e90ee2 0x125c3e487591002 0x14c3384139826e 0x3c407b813882a7) (w 0x22fc09cc17502e6 0x1a6c34c85dd112e 0x1a4435184ab09f6 0x1d64400808b0ee2)))) (q (q (q (w 0x1a4a0acc1bd092e 0x22cc52984e90c16 0x18ec17e829b053a 0x16e42fd884d12f2) (w 0x7b41d341bb837a 0x114c48b81bf85b2 0x10ac005834e840b 0x2dfc1c8855f06fe)) (q (w 0x24fc28c8a5b0aaa 0x16e464f82ef041a 0x15ac2db4225892e 0xa740f7859f0006) (w 0xbf419d83b30536 0x22fc31d83af0756 0x186c310886f0da2 0x17c40298055045a))) (q (q (w 0x90411e82450b72 0x8940924003837a 0x4dc1028003029e 0x5cc07080f101ee) (w 0x20140ac81bb02ea 0x61440588070cfe 0x8ec0458453080e 0x1f243ac88010482)) (q (w 0x91424b88090f36 0xfc02481270256 0x49642a822c8007 0x99420283df0399) (w 0x167c099812f0056 0xa5c14a89371166 0x114c0018105057e 0x12424b80990b72)))))) (q (q (q (q (q (w 0xe0248497101a 0x21340a7815302e5 0x3c407b85f712a6 0xc0442f82df0c76) (w 0x1f240458185018a 0x244409c40c5854e 0x1a2433e85dd112e 0x110432883b3094a)) (q (w 0x16bc17b8a57088a 0x2004045818505c6 0x31412087c90eb2 0x310424b879b092e) (w 0x3160248003007e 0x13a430384410b11 0xecc40284e50caa 0x6d40de83370682))) (q (q (w 0x15411683af0756 0x2e407b85f100a6 0x22e40b9817513f6 0x2134437891110c6) (w 0x53c31d863f0c86 0xa9c06285f705fa 0x20043ac87c90f36 0x22c24b8407030a)) (q (w 0xfc02480031882 0xfc26d880a8007 0xbbc64240c5892e 0x200c06281050a3e) (w 0x125c62080030116 0xe0c2803f0092 0x682024cca505f9 0x31616a88ff110e)))) (q (q (q (w 0x1432093c5b9082d 0x13f427089630936 0x205c0da81bd1026 0x230c11d82450512) (w 0x17ec40d88b50536 0x199c4e8806f162a 0x77c12f808b01f6 0xfc16b82d90c22)) (q (w 0x12640a387dd0fde 0x4ae1778c4a80df 0x3232037c00300de 0x1c3c01f879d0eba) (w 0x2af4062412f8006 0x4dc63e4139926e 0xbf431d884d02e6 0x4bc58681390536))) (q (q (w 0x4be01f808b0006 0x18ec17e875d0bfd 0x22c3ce8667109a 0x32cc40a413985be) (w 0x31f423882cf05a2 0x1bc387812f0272 0x1fbc01f84990fba 0x2524144406f8006)) (q (w 0x20540f68c4a825f 0x1264095814705b2 0xc037817d0e1e 0x4ae03880a880df) (w 0x1d40f68527043d 0x54e60d859e8273 0xe001809f00dd 0x1be0c482e90be5))))) (q (q (q (q (w 0x27e0a3869d1649 0x1cac1dc806f0df6 0x12a41f341598e7a 0x212411384d503be) (w 0xba417f863b10de 0x1cec04f86fb0312 0x1cdc0de833d02b2 0x1c94616873d0e72)) (q (w 0x1f439584990e5a 0x13a45bc8556813f 0x187439d897909a6 0x81c11583b10772) (w 0x30b439b81bd067a 0x1cac2dc872d0e4a 0x2640018723013e 0x5661d080a8813f))) (q (q (w 0xafc49b89270189 0x12640a381be818b 0x10e43c386fb0e72 0x31439687350e7e) (w 0x1cba04fc09f0006 0xc04f80c5892e 0x13a40528b24813f 0x1cdc0de833d09a6)) (q (w 0x145a046c72b011a 0x2db429382d908e2 0x2960018499164a 0x1ce20ddc5a70b0d) (w 0x1c8c122873b014a 0x2b1a04fc09f0006 0x10e42c440a5837a 0xcf426a41bf854e)))) (q (q (q (w 0x8163058a5283df 0x27e00180c5013d 0x1bec112c2ef1649 0x1cec39583b900de) (w 0xbbc58982fe80df 0x23434d8b250c8a 0x1cb439c82df0e7a 0xc392806f0e46)) (q (w 0xdd41d88a3a80df 0xcf449f81270d32 0x1cf439b8b25011a 0x1cb4392872b185a) (w 0x1c8c122873b0e72 0x1be04f806f0006 0x1c72046c8bb16e9 0xa9c3f54271976e))) (q (q (w 0x5434542f78f2e 0x31219dc013001e 0x1b3a037c06f0006 0x1bc15f8927185a) (w 0xa6c63043418006 0x10e437d8189140a 0xd0439682250e7e 0x314037809f0006)) (q (w 0x54343406f8006 0x87a04fc013001e 0x86c28a40c58736 0xc0378730844b) (w 0x1ebc58b880e8007 0x177445e888b0e4e 0x3202037c6790cea 0x18c40ef88bd1116))))))) (q (q (q (q (q (q (w 0x3ec0de8289025e 0xecc45f8b088683 0x19b465a83270d32 0x30c2b483c90952) (w 0x10cc1e2834104be 0x2d042088413086e 0x1ebc58b806f01f6 0x1ecc3e084970f62)) (q (w 0x1ed43d687b70f7a 0x1e4c3dd87790e4e 0x2204057406f8006 0x139c577802b036a) (w 0xeac19b83b115be 0x11ea061c779075e 0xeac250837508fe 0xd0600187bc864f))) (q (q (w 0xb541c6c25f0511 0x16e4542856c87bf 0xcd46588b2e87cf 0x14043e084150ae6) (w 0x16e43d9849707ce 0xc1a0806f0f72 0xf9c25787c087cf 0xf9e001834100de)) (q (w 0x5dc09b85a3165d 0x3ec2578779162e 0xfae3c987270f62 0x15a428d82d3064d) (w 0x30c1e28375074a 0x22f433e840f0822 0x17f442688dd0c3e 0x125c3d884af0bf6)))) (q (q (q (w 0x30c24b83ea8187 0x125c3d880fb0872 0xf9c3e187c10f66 0x1ed404c87af162e) (w 0xc39387930ef2 0x1f02037c34100de 0x11c416e40998006 0xc9e0f6893f0187)) (q (w 0x1264597826518e2 0x1bc1a08099080e 0x125c3d9406f8006 0xe001806f0f62) (w 0x1d2a037c17f0e09 0x82c1d340998286 0xe9604587e48683 0xe9a1f3c5b91191))) (q (q (w 0xfae16b82dd05d6 0x30da202c6bd1879 0x105e2dc831705d6 0xc20b8255186d) (w 0x270220bc0030326 0x5408d442385d6 0x11160c989848237 0x3ec244817f18a9)) (q (w 0x146c23883ea88c7 0xbb41d386bd0396 0x290418b8bb117ba 0xfae2dc819304b6) (w 0x16e4176818f062d 0x2e407b855888cb 0x2eb40e5448180ae 0x2eb41d3449b97ba))))) (q (q (q (q (w 0x105a26dcbdd153e 0x1c4a1f5c00307d6 0xe9c3ab882708c6 0x312c24d8a39092e) (w 0x2fc455b8c4317ba 0xf9c5fb846385d6 0xc01f84170b72 0xbb423144fb87d6)) (q (w 0x209c21c81aa88c7 0x22c24b83a70eae 0x312c59284db1472 0xb045e08c4317ba) (w 0x119411d82550357 0xfac27d846303aa 0x14360018417007e 0x7dc0d581931495))) (q (q (w 0x118c2dc8bdd1472 0x147e5388b268357 0x15660f685b917ca 0x1e442ac84710a3d) (w 0x13ec231850d0356 0xc01f84170b72 0xb3436741ab87d6 0x130c5ea8a130a2a)) (q (w 0x2f7424d832d0982 0xb362dc82eb0236 0x126c0f68be514e1 0x24b44e9865687d7) (w 0x23fc07081b5128e 0xa54149888705ae 0x6000875688c7 0x43c8847114e1)))) (q (q (q (w 0xc5418983eb17aa 0x105c2dc83e7059a 0x600181ab0576 0xe0c281830dc5) (w 0x6ae0c2818b0db5 0x54009800f0eb5 0x60c12a86ee859b 0x23fc5e3829487cf)) (q (w 0x16e41898c0505ae 0x60c0bf86d887d7 0x1b6c0c386fa882f 0x209c04f4187882e) (w 0x24041dc89c2813f 0xa545e58462882f 0x16e4189823b180a 0x126e19e883288c7))) (q (q (w 0x13ee04584171242 0x143637384490fd5 0x147e2dc81911381 0x2c92166c8030599) (w 0x147c37745598a3e 0x15c662087d88adb 0x1d5a2bdc51f0599 0x15ee2bd84970a3e)) (q (w 0x171654984971695 0x16d65b084970b69 0x12241a389010db1 0x1c721a3c2210002) (w 0x122438445e18912 0x17de24487188be7 0x17cc23183b9104d 0x64425384a316c2)))))) (q (q (q (q (q (w 0x16e4189825b062a 0x245c23183ea8c0f 0x64430384310b8a 0x16e418a82210002) (w 0x118e12d809e87d7 0x15ec18b8c43082e 0x64428f856d0ab2 0x156611080010b72)) (q (w 0x1782231c25508c5 0xd1c2fd88630376 0x128c2ac85b50be6 0xa6c11080010b8a) (w 0x1d5a1a3c3eb057a 0x1bbc62184971202 0x1bca1f5c2cd164a 0x1fec49387e51202))) (q (q (w 0x156424b880a8ab3 0x156616b879104ca 0x22c37380eb0ae1 0x301a2b6c17302e2) (w 0x4dc2b6873d16da 0x88400083eb0ab2 0xd1e1a38689112e 0xc5c1f382551649)) (q (w 0x42dc834702f2 0x273441543478442 0x15665ee83eb898a 0x15b61a382eb0236) (w 0x15b415e82eb07fd 0xee442d4347868e 0xffe25184a50a1a 0x2f622b6c43b0de1)))) (q (q (q (w 0x268c4804405880a 0x125c3d887af0876 0x439380030dc6 0x5a22b8c7b30442) (w 0xb5c16c804b041e 0x125c17781470f62 0x11fc24487b30e0a 0x12e1a38b2f0ae2)) (q (w 0x1af45e085bf15cd 0x15c612a8310868f 0x170452c457b8322 0x20fa2e2c1910b6b) (w 0x10ec0c187e9082e 0x18462df85ba8c0f 0x13ea30dc33d1241 0x2f3a27dc43b0306))) (q (q (w 0xbac6384641895e 0x190427d8c430c9f 0x13ee17a804b16d6 0x13ec3f284171071) (w 0x12c5b5843b0306 0xbc4c8441785ea 0x12c308841689f7 0x22c30d441785ea)) (q (w 0x12c5b586068c37 0x268220bc41705ea 0x181e23c847d0abe 0x15ea32cca6b13a9) (w 0x1374217457b85e2 0x6444cd4671852e 0xdbe1b784608cff 0x16ec2df86410d9d))))) (q (q (q (q (w 0x193e132864f187e 0x1a4e08381090349 0x71c21783d71209 0x319c349899109ba) (w 0x16fc59b84b117ba 0x99432785bb0082 0x105c17a804b0442 0x1a7617880128c9f)) (q (w 0x1aee17a804b16d5 0x1b1604583b910fd 0x1c8e17a804b0c21 0x1d7617a804b0b75) (w 0xd2403d859909c5 0x98c14581eb120a 0x268a145c2d705b2 0x4dc0a5817116c2))) (q (q (w 0x1a4c5ee857b0f22 0x7dc61044e381c2 0x2ed4148819f11fe 0x138e083810909c6) (w 0x2f6c17588ff033d 0x138c2568bb50522 0x2ed2271c1070212 0xa3c14688ff0d26)) (q (w 0x2bb2271c4e3060a 0x19c22ccc79117ba 0x1a428d89ab0f12 0x67c0fb85990296) (w 0xa541318297038e 0x1de626084de8ce3 0x87c0a58af50a59 0x9540f58073132a)))) (q (q (q (w 0x67c3388bdb05d6 0xa5414b8263038e 0xa2a296c2f50096 0x5cc09b8791095a) (w 0xee42538689112e 0x2f6c3f4808b107e 0x104271852d060a 0x1c8c17a804b0eba)) (q (w 0x60c20b864f0d76 0x32a436a428b821e 0x20fc48983751076 0x12cc0c187e917b6) (w 0xa2e35d828b0c9e 0x1414195836d1515 0x198220bc2bd1246 0x22c3f444ad85da))) (q (q (w 0x22f4541847889c7 0x17842fe8b4b1196 0x22c62a817508fe 0xf54482452d8772) (w 0x12242f88b4b008e 0x225c33e817307fe 0xcdc1d6866b1222 0x38c0738429085a)) (q (w 0x22c1dc852d01c2 0x1dcc420850d14f6 0x12c3918a930fae 0x10c40c1810f05ea) (w 0x39e35d828b0892 0x39c42185bf082d 0xa2c224864f0d76 0x4c0078bde81cf)))))))) (q (q (q (q (q (w 0x59e0c881668517 0xb5414a80c91445 0x30245f8841785ae 0x1436073873d04ca) (w 0x2f3a296c0e71859 0x1cf4327cc710962 0xaf459282eb0a5a 0x2a22073c0e70a1a)) (q (w 0x10744cb450d8326 0x95449c441d806e 0x1704222452d8436 0x12c30886f8888b) (w 0x4a330c0e705ea 0x16fc417868d18ce 0x210a338cc090b76 0x24dc338875d0b7e))) (q (q (w 0x198415d82f50096 0x19c615d82468cc3 0x19842bc86410de5 0x1aee07386f701ce) (w 0xbac35d864f0ded 0x39c33085790dde 0x2cdc6338bdc81cf 0x1aee132893d033e)) (q (w 0x1b560f581431329 0x146c28b852d17b9 0x4840fb859900d2 0x170415d84f3126e) (w 0x1aec41d80e70eba 0xaec2798579126e 0x2fe2279c66101ce 0x202c41d8a7f15f6)))) (q (q (q (w 0xcee389833a8a5b 0x1666176818f0621 0x2f6c2b8c2eb0ae1 0x88427986710326) (w 0x1fe2073c0e70576 0x1fda279c6f50876 0x10ec38546619716 0xbc448f46718db2)) (q (w 0x125c5f546bb8b82 0x1d762608b888e47 0x1e0a0d9c5bd0365 0xbc428f478384fa) (w 0x1e260658bca8a3f 0x332407c26918d9 0x96409c40cd801a 0xf9e1f380028273))) (q (q (w 0x24ca296c0110a59 0x12e427c48559762 0x14ae0d8852a89f3 0xfa242dc1b11559) (w 0xbbc09c43e99762 0x14ae2de852a8273 0x281242dc25910b5 0x16f41f4487f8312)) (q (w 0x22060328af887d3 0xf741fa832f11c9 0x8441d343dd96a2 0x221e10581f88423) (w 0x2062440c0111101 0xb1c2dd489381ce 0x2054320889d9026 0x1cda320c0e71126))))) (q (q (q (q (w 0x184432048b397f6 0x23261758bc08c83 0xb62472c2eb17b5 0x1f1a475c2ed028e) (w 0xbac61f4007800e 0x247e07388149227 0x28e2163c2c71025 0x67c59e49238436)) (q (w 0x24a60078013002a 0x28e2496c2630345 0x23ba499c2eb03e6 0x5ec38748ef85e2) (w 0x224e449803e82f7 0x20ea49cc3371465 0x2d24387494984ca 0x26161e9847492c7))) (q (q (w 0x1d5c5e084391895 0x265e1318c269317 0x482320c641007d 0xc341a881a703e2) (w 0x3245cb41a7861e 0x98c49b8295021a 0xc341878351034e 0x308c18843098612)) (q (w 0xc2441d893303e6 0x16ec2e086410966 0xc145e2883a8613 0x16ec184830d8616) (w 0x32409043098c82 0x30f2187c2d711fe 0x227c604830f05d6 0x193c61f430f84ca)))) (q (q (q (w 0xc3e132830f060a 0x48244fc24f0621 0x227c183835116b2 0xc3c1848997034e) (w 0xc320d3c5bb0c82 0x19042dd81a7061e 0x2c3c1318b20834f 0x3192184c1c30526)) (q (w 0xc2c1828bd703ca 0x69c1e384bf0612 0x69e32085bb0b82 0x30cc11a8a3716ad) (w 0xc260d08a38860b 0x1c9a186c3b91611 0x20ea187c0030356 0x12c459b464183e6))) (w 0x24ce13289f5113f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(1,864774697848676383),(3,188030850195478),(4,14794586003383372562438),(7,15302230151),(9,15302230155),(10,15302230163),(11,128652659474566),(31,1425454),(32,17248731222),(36,67132504405819075231679726134323593248),(37,1004403328727646255),(40,121507981566109),(46,8966180598543021744346),(55,7084252339176946802719),(61,8523395679932774531207),(70,11843318655411913613344),(75,1292624905967648790),(76,7084256874667915132992),(79,16107536496),(81,8707655931444491026493),(82,108202698242195238399959087),(94,56831271399655020895491023859905740834),(97,1004423127051419818),(98,63173938086708093874684044),(99,11745468558),(102,1099011909875818634),(107,1080949679992610877),(115,106115153797167),(141,125356675096748),(144,828762946549137542),(146,1616818107568144398),(147,1085496717779533997),(149,7674566196924746129544),(151,16624574905800796888285198),(156,132506923147421),(162,1153027619828400301),(169,77380439906779054632001715),(172,8154397742012795306120),(179,8117436690524915581076),(181,100059182391311),(183,1967611635298214628990811881299983),(189,702614320642777113),(195,85772108308513),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,136354341593271),(213,83569393803297),(214,14905419600110310195234),(215,95117554827398),(217,1121530463808970936),(221,1693419986586632248),(223,113643491624268673533354039),(228,100067236438150),(229,125358956707996),(230,126455515504774),(231,126456052375686),(234,129205234016395),(241,163830185680906),(247,13208332681419566997542),(252,1053937981860438154),(258,107295856132375647535620130),(259,255041945181199821217651351566),(264,15906668715),(273,3288653839),(274,1058470169930997930),(291,1094501165637755054),(302,594274090083935937877033205900),(304,168228769128466),(309,133053122240658),(312,9150404801458388541468),(313,222109200965650),(325,15302230183),(336,1157554312287314059),(341,97868280340619),(355,17248862304),(358,1786028),(379,1116992768381034553),(380,1085496717511073962),(386,73450324183863695800156299),(388,72544220164500477556375686),(390,100949475365906288218857486),(391,105563317608481),(396,1153027619828392096),(402,6494033124652764741768),(403,8670974137769601155245),(412,3579060206902842753046),(413,11544002588),(415,12027736546106405347334),(416,15302271147),(419,869295895166156920),(422,1040455773099180175),(424,828762948562706567),(426,10551893420373096783898),(439,1117012018827821193),(441,8966135553199758000274),(443,181424519471114),(453,26296202859679909463449626),(454,1396214294466838550),(458,129207784546474),(466,128646014820367),(467,15302230187),(474,13097638680886774136866),(483,9150666051479267631279),(484,185823102918674),(494,599233709365912283561411625098),(495,11437828095892047314966),(499,797220703438118943),(500,9187564043773251289260),(501,15369781431),(507,16443654355),(511,106394622792095407274688544),(514,16644866220),(517,1116992773347090489),(522,9445854496203233648866),(523,846777897297789062),(526,14564253847),(527,9187528014429429596364),(529,140750441783456),(542,77682450086326070702104711),(546,132504104665241),(552,128657021845651),(555,103365704106123),(556,136354006221005),(558,136354006220952),(559,12215222326),(561,12953460848),(562,1004408831588147353),(563,1116998270905163831),(576,1521344144983414478845445878800407),(577,123314123386407213708361757),(579,299601136580997818180438376462),(584,14832844956),(585,279803768724178326555694850080),(589,8855473044873370263623),(590,12618009843415447429145),(597,2900067),(598,106115221553309),(600,15705358563),(601,16242229475),(602,16645005533),(603,11806208974138932191257),(606,119857237680263),(612,117658281533526),(613,117659623874646),(621,129207247405194),(625,133044061331471),(632,133605361008787),(633,8855401009271242760281),(634,8966144560948567441608),(635,6936696433977169445003),(636,297137347494716228791800496162),(637,1094475325906215047),(642,131957033582792),(643,136355080093896),(644,136355549880520),(646,136902151110809),(647,129199260655659),(652,1085496717980573866),(655,122608499925149),(657,96768768688167),(661,9187564032779745624237),(662,133055806881931),(663,131957302050988),(664,10551785325185745502233),(665,131957301805228),(667,34155991763780352463994912),(668,11843318655411108053024),(669,117570471175457090184601610),(673,117653515919375),(674,96722920708922994317451296),(675,15906709713),(676,1157554312018534570),(684,15369429164),(691,8486502191785355919560),(694,8486186877131357364311),(696,106115221528736),(698,16443654356),(699,3579060201952221806617),(701,106115221528733),(702,36574175471427285001371728),(705,126456052375695),(716,869295894964707481),(721,129207784284314),(722,100616455241785),(728,29319845686869884500394006),(730,132504104698016),(738,132504104698013),(739,4464580488031405129753),(740,14499438098204019736582),(741,14647012050793696149510),(742,14315123789751604543522),(743,136355549880529),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,1508763056686546982),(748,3023169),(749,3514655),(750,3547439),(751,91582698169463164836765710),(752,1116978477548707933),(753,1094496770007457939),(754,10551893420373096783894),(755,1000285777286411089550051131417),(756,3449113),(757,3514649),(758,3547417),(759,3186971),(760,19948530528354027813552134),(761,85768417288270),(762,3416349),(763,1080949679992873053),(767,1116998272918749241),(768,9445854494553160745144),(769,2271889873848535090615370251567138),(770,14647165183078376472610),(771,601711403312841325522302951578),(772,68916963058801972490772634),(773,3187043),(774,212523165492200682788326650029407069528578917757329434),(775,127558852821127),(776,16711925953),(779,3350827),(780,10551974489564368805902),(781,255042247670909137507758366745),(783,3481903),(785,34155991687194967395319822),(786,3186995),(789,299615645461932311582263738393),(790,106114818744474),(791,1400655222267117600),(794,3547447),(795,3350841),(796,80273610948675),(798,8338820125312871612444),(800,16241778859),(802,3547457),(803,134705006960819),(804,36574286124867380446691360),(805,129204361674887),(806,3285347),(807,9150679561725843792045),(808,14942313105852063088706),(809,15052993570294320398402),(811,80273610948638),(812,1117026313419038930),(813,6774572421017909044438524787998786),(815,1035908187906162790),(816,128657222991961),(817,16712081630),(819,10551929453568162258958),(820,3579060207452397232153),(823,378348000310943754),(824,7895909108658951888924),(825,111225344855148633803726895),(827,100949475365906288218857546),(829,133050705985670),(831,140750441783453),(833,11843201539279130247199),(834,8670969634721743126733),(835,1080944184179867760),(837,702641815480746012),(838,1116972981198831736),(841,1022435325195247754),(842,2941263),(843,1121528814205984976),(846,1026926830597415051),(847,1026942225639629000),(848,2434166482744992868098160277864488),(850,8966203116541158547657),(851,1094503917571121322),(852,299616552525258930575983132742),(854,1094503916765634699),(856,864757652734271518),(857,1062978719844090060),(858,136902150955161),(859,891425040207164604959716343846),(860,1121529913046376658),(861,1085473624679514269),(862,15302287532),(864,9445818454759481909424),(865,2454431560583041301546289728946210),(866,279803768576604364068803043350),(869,1035943925054292115),(870,1053940181017772170),(871,1035929081647349934),(872,3416445),(873,1094496769940209811),(874,106114483200139),(875,36574286084320138514137113),(878,684627416971264024),(879,8966117537701803770003),(887,11543969816),(895,34156139261156903793066016),(912,2435204432949642608646),(913,1094495120471548039),(928,133602072543379),(929,279794095952431733781381193750),(931,819735405792378934),(933,864771402066083904),(935,133605831188693),(937,80273610948686),(939,14362706006),(941,119856566452358),(942,1094502817254269082),(943,80273610948704),(944,7822338331537795268742),(946,133605831123122),(948,1508723469435748366),(950,23879015370781403396653070),(952,15089887047995372142626),(954,12987052816778924843040),(956,127008962789574),(958,16926990841650492131713038),(961,83568722632727),(962,1026942225236975816),(963,436897546729029661),(964,12617703571),(965,74962256293719262833090758),(966,36574286156395326617550880),(968,129205569691802),(1031,9482720957803475165331),(1039,15436447846),(1058,12322934001327489499206),(1059,125359158403281),(1060,3383655),(1061,257522661627068779292225044518),(1062,3383583),(1063,2629919),(1064,1445673074652561430),(1065,240186664156269352916145717279),(1066,9445849990953869033648),(1067,1117019159009239136),(1068,1445681871819456550),(1069,1153058409979478189),(1070,2941215),(1071,19647110820264355939139598),(1072,11945877531),(1073,3449209),(1074,36574286084320138514333728),(1075,1445722008624889912),(1076,1697919189174255696),(1077,1094503917638443206),(1078,1026940026482163865),(1079,3383599),(1080,1544788004676763680),(1081,4464530948985931104288),(1082,299615645461932312132019552281),(1083,36574286124865180886564896),(1084,12986944725439260139551),(1085,13872496542763753201752),(1086,1589788262728417302),(1087,436897546729095197),(1088,73148203427459768584888459),(1089,2892087),(1090,36573843430029008950460454),(1091,1053939631262097546),(1092,1360181098931675174),(1093,3481959),(1094,3088695),(1095,7674714826158548041864),(1096,1026940026280878283),(1097,133053860470958),(1098,1094475876802961555),(1099,3547423),(1100,129204361674894),(1101,11142297321521979711530),(1102,15436857440),(1103,1117026313956016306),(1104,828762948495417479),(1105,11806425149669892284448),(1106,1292558934397468686),(1107,129204092256286),(1108,68916963040788673358667911),(1109,1044962120431952007),(1110,133602676392070),(1111,11437526296992653131814),(1112,9187564043226314105007),(1113,126449676247070),(1114,19647258394216945615552526),(1115,963850593868234838),(1116,3514721),(1117,2892097),(1118,3481935),(1119,3514703),(1120,24181431311148993462222862),(1121,3449143),(1122,999920078253408331),(1123,117660629778465),(1124,136352395403384),(1125,10537361542),(1126,239461563727241191395351069539826104671591923464716302),(1127,1094495120471548102),(1128,1445681871819423758),(1129,3383607),(1130,779210707002671252),(1131,19647073926779507122053142),(1132,2810167),(1133,1292563883072208918),(1134,3449175),(1135,2810143),(1136,1292581477405999126),(1137,3383639),(1138,16241926333),(1139,2547999),(1140,8486326530506415587462),(1141,120409476645021),(1142,2810191),(1143,9445602256686251507869),(1144,9150548936445525671993),(1145,1040432131183337622),(1146,1117010367546597430),(1147,2892119),(1148,1153027619828416685),(1149,133606032556210),(1150,16309330098),(1151,12617924747),(1152,86441406191725022686732313),(1153,1062978719373934731),(1154,824241204979908742),(1155,129204428857510),(1156,129758144315567),(1157,16443654365),(1158,1094504467595583658),(1159,19647258394225192422604814),(1160,3383631),(1161,8965986918467190055090),(1162,29319698112943135964528654),(1163,136904567415000),(1164,1094503917571162290),(1165,9187528005075795230806),(1166,2744607),(1167,128655813959727),(1168,26599578080260235488075790),(1169,8855504637700055998634),(1170,1040432130981970062),(1171,12282388510),(1172,1040456873416507564),(1173,13208413754460270542886),(1174,100617327558790),(1175,1876178),(1176,14508844000472858901004302),(1177,9150679561725508010123),(1178,140754200338616),(1179,101167351931027),(1180,999917878961037335),(1181,3481969),(1182,133603012305062),(1183,129206173802669),(1184,792727553399939208),(1185,1035947773276839975),(1186,564567761230167837053526679702),(1187,120406926213198),(1188,15704973491),(1189,2028448957264014187361744988487686),(1190,2028404384168011861222355525255174),(1191,13872496542762679066649),(1192,1117021363333701687),(1193,19647258394225192691040270),(1194,121510196510876),(1195,1441255788969918496),(1196,8966176069099904516230),(1197,1116976274834137143),(1198,1026942225773822109),(1199,13872496542762075086873),(1200,13208332681418425950255),(1201,1116978479696125980),(1202,129207784136843),(1203,129207784038539),(1204,13872496541113814548536),(1205,963870386016665623),(1206,19647258430258388293386262),(1207,1292559484488859662),(1208,103915594293390),(1209,1103514963975757970),(1210,132506453434545),(1211,1094495120404332698),(1212,3449191),(1213,999917328870465671),(1214,68916963067816319242567830),(1215,633900262407324427256386420936),(1216,986385087162826907),(1217,13872496542762007986201),(1218,8966117539901095993546),(1219,633900564749477809754446954696),(1220,9445854495652940767411),(1221,136353804550233),(1222,77380402909694921509437592),(1223,8539496118570289373311757392994342),(1224,133602945056918),(1225,133602945089690),(1226,106114483306650),(1228,8966117539351138853014),(1230,8966135555399117086874),(1231,12986944727638752886809),(1232,1080993118353596618),(1233,1292586425544015904),(1234,999919527894032538),(1235,10551929440923711389721),(1236,133605831098551),(1238,127007620407462),(1239,1099011915513651410),(1240,8634076146574324023500),(1241,16926990841650492131688462),(1242,1441187618644819997),(1243,9445854494553160679600),(1244,8966176092743229816966),(1245,29319698144468883111936022),(1246,119861063278730),(1247,128656552321195),(1249,1292586425275514912),(1250,29319698112917294823981070),(1251,136355549880537),(1252,68916704768357243251392650),(1253,7674746351356409479308),(1254,134156727894199),(1255,8191327264457341853834),(1257,23878056036510077672480790),(1258,1117026313418997970),(1259,1117026313083437239),(1260,11678351406),(1261,55497297295262840561903855236347904066),(1262,29319698112943136233275424),(1263,1544765462205054998),(1264,1058458625931321514),(1265,30225064149931420949954570),(1266,8966176093294126874824),(1267,29319661219450040407744537),(1268,77682376299340427330666638),(1269,16645005524),(1270,29319698112917294823981078),(1271,3514711),(1272,13577312604388730871887),(1273,8523395679382683443335),(1274,1094503914349478027),(1275,128650444546129),(1276,26599578080272879938953242),(1277,12987052816778052313120),(1278,127008761258150),(1279,103365838323851),(1280,999917878962176135),(1281,819708462857895969),(1283,11437373169657520209951),(1284,10551929453568162258970),(1285,106393478558004242907856928),(1286,13208413754460270772294),(1287,950360688727310483),(1288,936845488912662561),(1289,1044962122311319752),(1290,74962256293719262832951494),(1291,1121530463808970968),(1293,29319845722928921377816598),(1294,5213111645829512002355944363393038),(1296,129204563075226),(1298,9445723872569230336154),(1299,1508759207657734176),(1301,999919527894007947),(1302,1094503917571096746),(1303,1044962122311057582),(1304,1062978718233125037),(1307,792729753094414482),(1308,1080993118353195178),(1311,4464548965583463874585),(1312,132504104575136),(1314,999920078252826699),(1315,34155991687204313848217632),(1316,279807093454708262015361998880),(1318,999917328870269063),(1319,1585331396774920224),(1320,1441218405574549536),(1321,117269494144196338226946082),(1322,11806353092076122865689),(1323,122105197422654854925770786),(1326,132506722107585),(1327,1026919133076471950),(1328,74962366992199753001500882),(1329,117657945710681),(1330,100059182276633),(1331,1153054011328954543),(1332,132506453704913),(1333,133605831155925),(1334,1121521666105204940),(1335,1085496717980950733),(1336,129206173704365),(1337,7674768884197953224840),(1338,96768768655495),(1339,132502896590990),(1340,129205234163866),(1342,1855536378696433693),(1343,1058467972988493963),(1344,1058466873409683595),(1345,1504313881341321230),(1346,1044962122311344342),(1347,1121521666105114777),(1348,1121502421899804825),(1350,1094503917571219669),(1351,8191345281055679815827),(1352,133053524918442),(1353,136353804386393),(1354,999920078253801619),(1355,100616455241875),(1356,77380403125894095123636397),(1358,8670987648019666911370),(1359,1058470171877130378),(1360,1094498968963268755),(1362,1067475172176052429),(1363,999917328870719511),(1364,133603280740506),(1367,869298644146430006),(1370,73450582456298422295117878),(1373,1004423119869763607),(1374,12282388576),(1375,8006855301971831169081),(1377,1896072624640639014),(1378,571996609764109550677930729494),(1380,69823878784448976383066262),(1381,105565801291932),(1382,98416425255046),(1383,8486502191235264069775),(1384,8486502191235264069766),(1385,69521425968616430548181126),(1386,1094498968963571890),(1387,16616688737389691836617105506075492358),(1388,1040432681274695830),(1389,11946639421),(1390,8412503522113875951750),(1391,8523413684433464967302),(1392,981868288160571425),(1394,8523422700980582056135),(1396,1049460773398061206),(1397,132505513893974),(1398,1080993118353178778),(1399,127008760782983),(1400,8523395679932774949014),(1401,999917328065019993),(1403,1040455769877831815),(1404,599230082477750450636423577739),(1405,1089992620221554834),(1406,1035927976296177703),(1407,1121528813870399654),(1409,74051170959814380025741344),(1410,7674638251220114931847),(1411,1585320401054203933),(1412,12322888959833724805134),(1413,12617969311018801094687),(1414,85768349950013),(1415,1040432681274704047),(1416,12322934001327489499150),(1418,26296202859679909463449614),(1419,105557411618831),(1421,133052786663488),(1423,1026926829792256142),(1424,8412584590757808431250),(1425,125356138160300),(1426,1409054),(1428,103365905604778),(1429,103365905604781),(1430,103365905604638),(1431,12886310976),(1432,8892118868581959295122),(1433,788225053955416210),(1434,824256600088977543),(1435,136355751149746),(1436,11946795162),(1437,1116998273120755879),(1438,1040455773099180166),(1439,1094503917571063974),(1440,8486466149785069477952),(1441,1094503917638443174),(1442,1860043827621675046),(1443,96218878525582),(1444,9150287705671201398812),(1445,1117012564556652633),(1446,9150634525731852050582),(1447,73450730043779953600913542),(1448,8634076146023963771018),(1449,119857237205085),(1450,819711762869313590),(1452,11812593803),(1453,1058470171877171338),(1454,1026926830597570735),(1455,127008962789590),(1456,14631010397),(1457,67103352950441142543122578),(1458,96768768491550),(1460,1153054011261788336),(1461,16175055041),(1462,11611234334),(1463,963853889651286094),(1464,1085496717980590253),(1465,8966180598543021482157),(1466,12987016787981905813536),(1467,13577348635934797389872),(1469,26599578134329822517215302),(1470,140754200338648),(1471,105565062922394),(1472,999920078253867165),(1473,1094503917571219657),(1479,133051108237399),(1480,11806461178467179749408),(1481,129207784521867),(1482,15772475422),(1484,999914576467411037),(1485,1292586425275121693),(1486,1080963972637270070),(1487,10551893420373029634070),(1488,106115087343670),(1489,86444910960509036817276950),(1490,12987016787981637378080),(1491,869296444452053046),(1493,119860794843274),(1495,15772459226),(1496,140753663467696),(1497,1094475325906272403),(1498,1117024664487215270),(1500,914327493124898955),(1501,1117025763930808425),(1502,1117021365884297321),(1504,16644407416),(1505,70730536269184798213693594),(1506,129205234172079),(1507,981870491076845706),(1508,128103306305670),(1510,968375087236792473),(1511,136355751149751),(1513,68916963058810219499495578),(1514,17181663447),(1517,1982636),(1518,1859756),(1520,125355869659270),(1521,1153027619828392109),(1522,981896331814846620),(1523,13872496542763753201720),(1524,1099011914909573335),(1527,999920078253801629),(1528,12953559070),(1529,1153027619828269086),(1530,1153027620096827552),(1532,1058467972921311371),(1534,100617327706140),(1536,125355735359642),(1539,133603280740522),(1540,133603012305031),(1541,8412544060559849742471),(1542,11409006643),(1543,96218878656654),(1545,12618036865013211848726),(1546,101167351849095),(1548,96218677297291),(1549,134704402981043),(1550,1020159310901253465836785958944),(1551,824254950485901447),(1553,1080993118353236138),(1554,132502896558222),(1556,1040432681274720431),(1559,9445854496752922329272),(1560,1153058410046750904),(1561,1094495120404078731),(1562,77380440032882043758493848),(1563,1917100),(1564,103365838479507),(1568,14967038030),(1569,1409102),(1570,1035927975088218151),(1572,963870386016215063),(1573,1409120),(1574,69518842685763405895426071),(1575,2744631),(1576,255032272593907155633241767950),(1577,8966144560948835467414),(1578,279803768724178316658479456278),(1579,1094495120404390089),(1580,12322780866295170981919),(1581,100949106358957323512569887),(1582,11437373169657520111647),(1583,10588822941716789379103),(1585,67103352950441142341681286),(1586,6936809038262981484714),(1588,125356339486891),(1589,134156727763127),(1591,1157558710065111223),(1592,1094503914685259949),(1594,129204361478183),(1595,11843201538727830872090),(1596,93998447024000802773991456),(1599,6442835983),(1601,11806425149670160719904),(1603,1116989476356341880),(1604,15052993577442286829634),(1605,133605831172243),(1607,29319845686895725909688352),(1608,14942313113000029519938),(1609,11143175519600959127590),(1610,96768164479022),(1611,14206428078128464511811598),(1612,1058470171944239243),(1615,15906218138),(1619,29319402748838783467339798),(1620,129206375235757),(1621,85767141990461),(1622,1094501718279028764),(1626,108202661326189092844003375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ea4cbc1cd1321 0x23a24cdc1a70b86 0x1eba474c263020e 0x73454b49ab9682) (w 0x1cf24e8c0fd1383 0x4144824a05830a 0x24cc0a18704920b 0x2866393874b02fe)) (q (w 0x195c37d81431265 0x286650c8189030a 0x26250fc1a5179d 0x1c9c0bf8705027e) (w 0xb5c13181a08133 0x50c37d4a2385b2 0x216642c82fe9453 0x3262037c06f0e4d))) (q (q (w 0x241436e41f583ea 0x7cc13182dc920b 0x68c0d082dc9467 0x48408782ca946b) (w 0x61437d4121920a 0x1caa037c06f0312 0x1cda0c4c7af030a 0x195a482c7bb030a)) (q (w 0x28f63a58a3b830a 0x1bc04c813f1475 0x28ee1338aa08133 0x1fa2521c1850e7d) (w 0x23c53b4a4b867a 0x1fea52dc1f114b3 0x23a40904a7b8872 0x7cc0d182dc8243)))) (q (q (q (w 0x7cc44f48e99466 0x20d244fc26505ba 0x68c59b4a4b9496 0x149c54c4a8b834a) (w 0xadc44a86ea9533 0x2d2c5814a9b8536 0x1d6c4e88a9b019a 0xb7c44f89971266)) (q (w 0x1ecc405826505ae 0x27fc5114a9b834e 0x2a861508bd493ff 0x283a551c367069d) (w 0x24cc50f4a0f81a6 0x24cc1ec89d69267 0x29fc3658a3493af 0x1bda53fc83b08ee))) (q (q (w 0x3f420889ab147e 0x58c1794aab81c2 0x98c16e820d01aa 0x238c55587fa81ab) (w 0x3f454984a30cfa 0x48451a82df01aa 0x11fc41d8bf91446 0x3560d38a9b14fe)) (q (w 0x10e44388a4b0819 0x146c0fb81210ff6 0x11fc06a83c508d2 0x2a6c41d81a714fe) (w 0x7d447440d58966 0x12cc54d883b01aa 0x24cc4eb85e281ab 0x1c1206ac0d51536))))) (q (q (q (q (w 0x52433d41218912 0x12cc06a89651016 0x8ec51b41639076 0x12c45e7816290e3) (w 0x33c06885689267 0x23fc49f82f293af 0x99450f80690286 0x58c49980d5034e)) (q (w 0x287c06489c0943f 0x19c4f449c181aa 0x145a4f4c06900c2 0x2f7429381e906fe) (w 0x275c2b289eb065e 0x27a454580cf01a2 0x266c06a89c10b76 0x159a50fc1631266))) (q (q (w 0x5245454a2387f6 0x287c4e085bb13d2 0x266c06a81631266 0x1cbc0c287b281ab) (w 0x24ce0c28b2e82c7 0x26603781430131 0x270618789d11431 0x69c06a8a050f81)) (q (w 0x27060d380d51382 0x20ea4e8c74f091d 0x266c4e08a5b11d2 0x69c04c89c1113e) (w 0x41c62940d581aa 0x23a60f882dc913f 0x2706008814b15f1 0x4b250cc37b08e9)))) (q (q (q (w 0x130c2a743f987f2 0x41c5694a1f8982 0xdec0a58478946b 0x228c12288d09497) (w 0x1de63bc878a91a3 0x14f23c5ca191361 0xdf423a4a19848a 0x1e0c4b54a5b9362)) (q (w 0x27543c289a08f07 0x6bc18447858e9e 0x2b944674309834a 0x26861b0842492d7) (w 0x4b253fc1f70341 0x119c3c94a9b81be 0x1eec62887929557 0x10b2556c727162e))) (q (q (w 0x1f72558c033005e 0x6143de41898312 0x6043764ab3902a 0x2acc39c4ab78f6a) (w 0x2b0657087b29573 0x2142563c2ad1589 0x123a569c4b701d2 0x1ffa570c3290656)) (q (w 0xe7c4e84ae382c6 0x2c9202ec05d095e 0x1b024e8c5550a4e 0x22c01f46c18732) (w 0xe641cf897e95cb 0xe4c53886c095cf 0x144c12b8bdc95eb 0xafc5e64af98d82)))))) (q (q (q (q (q (w 0x261e5be89869603 0x2c0e0c180e918a9 0x2c4e3ed83b91011 0x1cc258cc3451151) (w 0x1bc3da870f02fa 0x2c7646d817080df 0x2c9e39583b90e75 0x2fd25a0cb030dd5)) (q (w 0x45a04b4b82f2 0x2d5e20583009683 0x1e9a5b3c9eb1399 0xb625bcc6f5054a) (w 0x56c0af805118d2 0x2df6081807a82bf 0x2e1616c8c6905ad 0x7e253ac1c514e9))) (q (q (w 0x682038c07100ea 0x301c5548067027e 0x2e1e48e861883f3 0x22aa5c4c13f0349) (w 0x68416a48ab8692 0x2e225c5c8ad027e 0xe640ac4b898286 0x50c09f875282b3)) (q (w 0x2e2e0a18b8a971b 0x6825cbc0e90bc9 0xb7c5944ba983e2 0x24225d6c2fd0476) (w 0x1af25dbc39f0726 0xa9c4c74a999532 0x288e1fa8a22931f 0x8b4243825f0bbd)))) (q (q (q (w 0xcc4199848e890f 0xe4c6548bdc977f 0x2b84511848f16ce 0x31aa5b3c80700ba) (w 0x9725e5c3f50802 0x10844cb89910062 0x16e40288ae71952 0x2efc570849116ce)) (q (w 0x123c1c983a10732 0x1745e589eb18d6 0x2222028c265100e 0xe7c36085170476) (w 0x6f43d3425d8726 0x2cc446a44219066 0x1594134815f17ba 0xfd420184010e9e))) (q (q (w 0x2efc0f98bb7091e 0x100e2008c3482bf 0x123c5368401130d 0x2be2444cbbf15c2) (w 0x1aea46ac39f0726 0x1d3a0adc79102b6 0x56c46a848f17ba 0x2f7428948d58b72)) (q (w 0x265e1c9839f15ea 0x1e0440481630925 0x288c2478bb715ce 0x1ecc3ed880308fe) (w 0x1ffc403805d15c2 0x22c3be86ea95eb 0x97c54c87810002 0x123c1fa84010aca))))) (q (q (q (q (w 0x1e6c3ed880315ce 0x148a54cc05d15c2 0x1e0411d898f03e6 0x2dd42498a470d02) (w 0x2a6440483b909d6 0x201457a872f02c6 0x1ecc153805d0ffe 0x1e6c3ed880708fe)) (q (w 0x1af42b24523901a 0x56c24783f50802 0x174570880315ce 0x2f1411d853682b7) (w 0x1e021fac2ed1696 0x202427583f51682 0x1ffc40285bb02b6 0x11fc291872f00ba))) (q (q (w 0x1e6c3ed88070922 0x22c243415b901a 0x77c0de872f02c6 0xe4c5db85170f02) (w 0x2014511848f073e 0xa9c570805d0ffe 0x1e6c3ed88070f66 0xfd60ad85b9101a)) (q (w 0x6f4045812509a1 0x2edc28b878103be 0x12a4247839f0726 0x1cbc4028a2309d6) (w 0x2b8402e88090f0a 0x56c2dc83f50b82 0x1f6c4018807101a 0x13a456141258f36)))) (q (q (q (w 0x144c2a7861d0952 0xe4c1cf839904ba 0x29242d6890e82b7 0x91439781630116) (w 0x16f40ad41638f66 0x1e040de81631012 0x20adc47f176e 0x16e4444840302be)) (q (w 0x56c2478a6d1446 0x2b8402e87ff100a 0x1f6c40188070922 0x22220adc1250f36) (w 0x57e2df8bb702be 0x2c0c40488d516d5 0x1743ff815f0f02 0x56c35a872f0dd6))) (q (q (w 0x124423f879b024a 0x324a02ec7db100e 0x18142ee81b50c26 0xabc3448521127a) (w 0x2dd4524829b0566 0x265a092c2450926 0x2b0409288090b7a 0x1ecc0288b010dd6)) (q (w 0x9943ac880108fe 0x2edc3c087db0ffe 0x201c02e8bcb091e 0x123c5db878101ce) (w 0x201c02e8bcb0ffe 0x17608b816480a3 0xc02092c8db0bc9 0x21d4379415b975a))))))) (q (q (q (q (q (q (w 0x290c40d415f9062 0x976501879c82c7 0x19e5548067180d 0x6cc2de84fd185d) (w 0x68c01782388367 0x307a159c2630522 0x8d401f439f805e 0x100e11d89d287eb)) (q (w 0x121e62487830e49 0xd1e18982eb068d 0x1552247c08b1241 0x1b7a290c52714e2) (w 0x237c209452381fe 0x1cdc58a87a28a9f 0x160c11a46058fea 0x31443fa45838466))) (q (q (w 0x1802309c72d0f32 0x24e41d646018b7a 0x110c22386528dbf 0x2ac03a81948887) (w 0x12941c7853e888f 0xe3e1dd867d0d56 0xf0a3c0c4e30e79 0x247458843c38722)) (q (w 0x1e1624b8a348f07 0x3002444cb750fd1 0x122444448d5828e 0x82e1058bda91b7) (w 0xfa249cc96f02e9 0x19f425343e98a4e 0xfbc05a894a92df 0x940e98ad69297)))) (q (q (q (w 0x8ac11480b900a6 0x225c2ee817502e6 0x16f44db402584ea 0x8a622380ae80a7) (w 0x111e34b821700a5 0x1b2e00686cb15a1 0xbfa27cc1dd09f1 0x963228301004a)) (q (w 0x38c08880b502e1 0x36c53480a8816b 0x51c40540e3822a 0x15ea4cbc71b022b) (w 0x2f6c03a82f100ba 0x5fc37b871b132e 0x1f040bc873d0306 0x9ac16b405d940a))) (q (q (w 0x15ec0b282bb01b2 0x1c6c5ed807505e2 0x1f040bc873d02fe 0x25744054997940a) (w 0xcf40de8884936f 0x139421c88351776 0xc43c787fb0fd2 0x19ec0488ab10066)) (q (w 0x29c05880610b9e 0xa6c08f80d90246 0x2c2501c843107e 0x26da51ac12d108e) (w 0x280c0b68a350086 0x1aec54482bb0f52 0x95403a82f10af6 0x5fc38d882b17b6))))) (q (q (q (q (w 0x17450287c102f2 0x1cf202ec73d132e 0x17602e86f70306 0x2062178c39b0a2d) (w 0xee448a405d80ba 0x62c00086f68737 0x24561748c828d77 0xc0417e81d10ee1)) (q (w 0x19f4466899e83a3 0x3ac19c884d0c76 0x22c37b830f1202 0x1e3c00080e70096) (w 0x1cf43b787d51052 0x249441a48cd9032 0x5d4208807d067a 0x1a2433e889711c6))) (q (q (w 0x2c1c46a871a932f 0x2e3c0758997136f 0x7cc40c882b0dee 0x202c41589b69407) (w 0x2a024dbc83b03e6 0x25cc33d85750802 0xafc2cf88a1126e 0x16e421884391086)) (q (w 0x7d22bac4970ff6 0x24dc56c867b0966 0x26d43e049379142 0x1c6c49b829b0576) (w 0x265c32280e111aa 0x280c2ba89b70d12 0x7cc3f487fb0e7a 0x20ac405883b092e)))) (q (q (q (w 0x1f0458d84648577 0x5fc0c286f70e36 0x1cf440c82bb0306 0x119635d88188577) (w 0xb722bac08f018d 0xa5435dc2630192 0xb4c1ee493784c6 0x3543e143dd84c6)) (q (w 0x12e02587b492e7 0x25624cbc1490931 0x3c56e49599716 0x102c55549b78026) (w 0x28160c089009407 0xeba3b4c7690755 0x237445e8413148a 0x199c07d85fb0bfa))) (q (q (w 0x144c1c886b2946b 0x2a061268b2a9487 0x235a54cc47f0949 0x2b4a555c0e90302) (w 0x9145234ac18302 0x284c1b084de9587 0xbde17b87ae86c3 0x284e21f80eb081d)) (q (w 0x269a568c1e9181d 0xbf44308ad38302 0x21860c08645112e 0x2ca2112c1e90449) (w 0x2b5e0f9825116ba 0x152e2a584d90465 0x5e402084230ead 0x2bac05848c7918e)))))) (q (q (q (q (q (w 0xbbc3ab4ad98ff2 0x2b743f98b8495bb 0xa6c2494ae18992 0x36422b88b68927) (w 0x132456e807502ca 0x1d5a22bc757031a 0x2b74573c16500ea 0x1f6257ac18d0992)) (q (w 0x38c23f87f918aa 0x2bd43ab807502d2 0x1fbc46387f301c2 0x13243bf8add0e5a) (w 0x1ec2071c18d15c2 0x4cc3fc87d90926 0x11fc4238a6904aa 0x1d40b480a9014e))) (q (q (w 0x231c3f980db0eae 0xf40718ae7031a 0x1dfc56e87ef08ae 0x38e0c68ae10992) (w 0x1a2432285a905f9 0x124e251864908af 0x2b8656e818d15cd 0x2b661d883b915b1)) (q (w 0x9140588a690ff1 0x129434480250476 0x2443bf87d915b2 0x1f1c3aa87f1007a) (w 0x2b6603e88c70fe6 0x2b6445b806305b1 0x5a423f867f0f62 0x36c06c875700ea)))) (q (q (q (w 0x1cb407184c915c2 0x1040c687ef15ba 0x18ec02488b481c7 0xb62024c175109a) (w 0x38c38544c985da 0xbac1248b28916f 0xbac3ab4ad983ca 0x116e000845a95c3)) (q (w 0x1fdc3ab821b16e5 0x1a9c2b9841e95cf 0x12bc0f68415145e 0x1d5c3f980410fee) (w 0x30e40f28b32883f 0x2b9c3ab841f170a 0x4374441f8fe6 0x2cdc12f877d0d4f))) (q (q (w 0x1f6404584af118e 0x1cb402085bb0efe 0x2b9e3fb841f0f32 0x1e6457382ad0d4d) (w 0x1042dd841f0ffa 0x86c10b8bc4883f 0x7cc48687570d4f 0x160a20fc7f7083e)) (q (w 0x132e3ab81e50996 0x9145554ae7883e 0xc56570831495eb 0x98257cc5430efd) (w 0x234c64982830352 0x914451863b10de 0xc5602083148353 0x174430a86290351))))) (q (q (q (q (w 0x5cc09d853a8353 0x1f1c3aa872d0c26 0xb942e68799118e 0x1ba42ed80e30e16) (w 0xa94151829d0c42 0x914468822b121e 0x231c3aa87f10f62 0x1dfc3cc81bd098e)) (q (w 0x122458187d88277 0x64c396870b0dd2 0x4ec18a87ef0322 0x4ee57c877f0f32) (w 0xb963fa841f0ff5 0x34c135413b8276 0x107e0c98422862b 0x231c39684870249))) (q (q (w 0x10420f453b8f32 0x6f4172441f8eae 0xa1a172c77f0f32 0x14ec3ec45cd890e) (w 0xa6c3bf841f05ca 0x18d42e6441f8276 0x2ec00f81a88b9b 0x89c1418287009e)) (q (w 0x21bc46982e511a2 0x1ec412288a30c76 0x1dfc09d829b083e 0x1e6446387c70eaa) (w 0x13e0f9815a803f 0x7c09dcae70ff5 0x56e0ed8602803f 0x1ec447888671369)))) (q (q (q (w 0x29520d4c579118e 0x1ba415284430ee2 0x1214244870b01c6 0x1e643e387550fe2) (w 0x1c2c0a38a2483b7 0x12ac326862685cb 0xa1c26880bb04c2 0x13d220fc1bd0506)) (q (w 0x13fc25789af14de 0x1d5c106851889eb 0x1fd40de84d10952 0x13a43f987ed09ea) (w 0x26d431d87f71092 0x2b7438587b1118e 0x13fe00085ba89eb 0x1ec427a82a50dd2))) (q (q (w 0x1fe43fd80410f32 0x107a27ac221003e 0x230c4bc85850ade 0x2b8427a460390c6) (w 0x184e0f987f689eb 0x167c2188b070fdd 0x188602088c711e2 0x132e27a84cb007d)) (q (w 0x132c257822505e5 0x13d401f87fb15ba 0x1c2a112c7f715c2 0x1ff45708add0352) (w 0x15ac274801f1236 0xcac28344cb844a 0x132c263822513d6 0x24fc1c8852a8997)))))))) (q (q (q (q (q (q (q (w 0x15cc3ab83350426 0x1fcc3fb84cb0a06 0x8943fd801f0ff2 0xc4c0c982c8844b) (w 0x132e1128041062e 0x6a627481a9116d 0x1fdc3fa84af0a31 0x4f227ac63f0c06)) (q (w 0x5d4142804d017e 0x1b2444b863502e2 0x294c2f785a90b0a 0xbf45288b57136a) (w 0x842b78720817f 0xa141438585009a 0x234c431817102ea 0x2fc31d863f109a))) (q (q (w 0x1f1c3aa87f1090e 0x1ff42748799118e 0x8639688f10f62 0x1fdc17e81ed09e9) (w 0x840d487570b52 0x1fe43fd8799118e 0x1ec43fe84e9003e 0x184c594402191e2)) (q (w 0x8942658021007e 0x191452983008043 0x107c130869b0c4a 0x6f414382830176) (w 0x18ec2548b448177 0x1d5c17e81ed0a32 0x12aa05fc8c705c6 0x18ec2688301040a)))) (q (q (q (w 0x2ec31888d31116 0x231c3aa87f1017e 0xde45f740bb837a 0x438586c1017f) (w 0x1042cf8621150e 0x22e400f87f90fe6 0x12a426886990fda 0x6f41108041082a)) (q (w 0xa6c15286e905ea 0x13a4010891b0176 0x1e6400f87f90ff6 0x14ac1ce821e8177) (w 0x1d5c19a81ed0a4e 0x173209ec7f30ae6 0xc4c34d829b0582 0x2ec25487b109a2))) (q (q (w 0x1fec020813d082a 0x1fe4281822509d2 0x8448d8799037a 0x1d5a010c7f7003e) (w 0x1fe4010803f1502 0x1fe45758225003e 0x2bac3fc4021803e 0xa6c1f440bb803e)) (q (w 0x22bc14185510ffa 0x8ac30e87f71186 0x1fe42a181bd0082 0x1e6405d8021003e) (w 0x76c252413d84be 0x231c31d867d10f2 0x8b424083aa8353 0x21bc488817302ea))))) (q (q (q (q (w 0x1cb43f781a9109a 0x1f642a185570762 0x1d5409e823d0482 0x1fe402088c70f8e) (w 0x6f405d8021003e 0x1114243413d8f32 0x1e6414182890536 0xb920d4c01f0ff2)) (q (w 0x231c252847f0912 0x155c3f783b10082 0x6a431988b90fda 0x8400f87f90082) (w 0x97c09e87b10176 0x14ea09ec799037a 0x38c3ec86e9054a 0x51c31687b101c7))) (q (q (w 0xec425284890e16 0x231c34487ed0aae 0x8400f87f90082 0x76e3cc81bd0176) (w 0x1e640de80e30f31 0x15cc534855681c7 0x26d414d88f10b3a 0x231c3d880e30e16)) (q (w 0x1fe43fd87f30082 0x191405d8021003e 0x179439640e383b6 0x2902102c8c704fe) (w 0x81429d87570326 0x7c3fc81a90fb2 0x18d40718799037a 0x4f43f781db112e)))) (q (q (q (w 0x2da44f287f681c7 0x1fec02080e30fea 0x2ec010801f0ff2 0x7c09d877e803f) (w 0x10cc21b8652803f 0xf541e9826a8043 0x38e1a083168177 0x6c10182791299)) (q (w 0xc0405a811103b2 0x25c209dc1750226 0x18ec426817300fa 0x5f414a829b136a) (w 0x1efc09b82cf0e76 0x27c177871905d6 0x4f44c9883e827b 0x27fa09ec09f041a))) (q (q (w 0x202209ec13d0382 0x52440441a98296 0x70409e81a90d0e 0x8cc109809e827b) (w 0x4f44c8883e8353 0x4ee09d82fc827b 0xb520ecc85105f9 0xa3404f81e50352)) (q (w 0x27e149813d051e 0x209c0d4c971136d 0x27c0e0868700c2 0x27e09e86bb05ba) (w 0xa4411c808f0565 0xaca04fc13d013e 0xb64148823900c2 0x27e09e809f05aa)))))) (q (q (q (q (q (w 0x20e209ec185102d 0x1c7204fc09f03e6 0x69a0edc7c302fa 0x1ed2101c5b90b7e) (w 0x91411340038006 0x7941758c64840b 0x8962dc8be30492 0x29ca113c5d90ce5)) (q (w 0x11445a842618722 0x29da13cc0110292 0x89c641427f83e6 0x2dd40128688844f) (w 0x1df2159c08b048a 0x592171c2a50302 0x238c24e4165827e 0xfa6074874285cb))) (q (q (w 0x325220ac2a5050d 0x2c220fc23b048a 0x153c33344818326 0x255423e44cb81f6) (w 0xdb40a944f588f2 0x99461885050656 0x140e12686bc82a7 0xe7a20dc41b08b5)) (q (w 0x24d449683510682 0x123a1a8c28d0b72 0x1bc2247c33d0306 0x14ae39b88130306) (w 0x1bb439881810005 0x23343f4453b861e 0x42413283510ff6 0x150e2dd8351925a)))) (q (q (q (w 0x1bdc21d86c50fd1 0x1041878927107e 0x9942a185bf0b7a 0x24b4084810101c2) (w 0xf741cf4543957a 0x9942a1803f1132 0x4241468c150522 0x9944058351125a)) (q (w 0xbc61c882f086a3 0xe7e5368a870219 0x12cc0f585191075 0xd4449a86bd0366) (w 0x6ce14685bd04ca 0x54a1eec4f3102d 0xd440f8828d124a 0xfc1a8808f0366))) (q (q (w 0x2f24189822882a7 0x16ec35e800114e2 0x145c2a38221126a 0x7dc16c806100d2) (w 0x2c1328c311292 0x7c60a9828d06a2 0x8a63df80d705fd 0xfec1b6841b0b75)) (q (w 0xc4e485859f0b3a 0xdb600084970219 0x11dc1cf83f70b3d 0x24d4005836d1496) (w 0xe7e0ca89ca86db 0xb3c189836d1015 0xd440a9822103e2 0x54e1328263051a))))) (q (q (q (q (w 0x7c62f2891d18b1 0x306c1978a5b1015 0x191c1a885b907ee 0x202a131c26502a6) (w 0x130460042cf88f2 0x270420c85a10627 0x184032880b1456 0xe64082839e86db)) (q (w 0x124427a89c10652 0x98c1b68acb059e 0x16fc2dc828d04ca 0x18416c805900ca) (w 0x20ea167c15306a2 0x1ed21b6c4b315da 0x52c40543f7961a 0x1074272836d07f7))) (q (q (w 0xdae1b583c286db 0x2b405581190329 0xbcc10c806d06d6 0x6cc16c83131596) (w 0xd440a985bf059e 0x1b61a8826507f6 0x994036836d0b41 0x6cc1a88291051a)) (q (w 0x7dc41d406d84c6 0x1b61a8826500da 0x2b60a5814316c1 0x4660fb896515d9) (w 0x240a0a9c26517b5 0x202c0f5814b193e 0x6ce13281531076 0x54c11282651125)))) (q (q (q (w 0x98e0f9851482a7 0x54c2dc88f90235 0x16e447c85588237 0xfaa08dc1530236) (w 0xc0c16a428d897e 0x8961128b23074e 0xa4662580e713b1 0xbac16a81ed123d)) (q (w 0x54c14682250522 0xa34112803f0236 0x14208dc1530236 0x2f1a0a9c5b917aa) (w 0xfa112c8f30556 0xa3603e808b018e 0x1042148c35b09f1 0xc0e21d82cf81de))) (q (q (w 0x39e01f80e70fb9 0x1af414981c117c1 0xaf449a80e717c6 0x39e101811b034e) (w 0x193a036c06d052d 0x2f740e3870905de 0x40414d829910fe 0x1ebc1328c09179e)) (q (w 0xbbc0fc41a781ce 0xa6c43f8bdd0e12 0x1f9215ec0e70f5e 0x3541328b37095e) (w 0x1f743ec8439034e 0x69e2dd85bd0fd6 0x1c240fc82ef1885 0x69c37382b710fe))))))) (q (q (q (q (q (q (w 0x1fac3ee87d90872 0x39c3d785bb0b7a 0xc4c1658c088627 0x16ec2de80e7034e) (w 0x25ec1e987da834f 0x69c13281090532 0x1f6c1e98b808627 0x7e416f8a3f08fe)) (q (w 0x112415b887f0e12 0x2bca0fcc0e70f5e 0x2cdc14c82bd09ba 0x7e43738bcd020a) (w 0x1fac0d3831301aa 0x16ec2de82650fba 0x264c10683a6834f 0x7e663580d11552))) (q (q (w 0xa6601c80371321 0xb2a15ec03109f5 0x31bc25884e50b2a 0x83462142cb81ce) (w 0x4dc4c98aa90627 0x228c31d884d15a6 0x6041658899007e 0x42437387d90e56)) (q (w 0xa6c14c89910202 0x1ebc3f382bd1812 0x12a442542cb81ce 0x310c3278c6f05be) (w 0x1f8c14d87eb09d6 0xd4607387af048a 0x31c41adc2ef0e11 0x310c4e78b6f10fe)))) (q (q (q (w 0xd442cb82bf0fba 0x302414d82990016 0xfc0da87af0fce 0x39c16581c70382) (w 0x12c46374351834e 0x302416581c706a2 0x69c4cd42cb834e 0xaac0fc81ae86a3)) (q (w 0x7341a8858f17c2 0x7363f082cb04ca 0x2dbc033878706b5 0x1374228842d0ea6) (w 0x2f844e68c6b095e 0x165c2c782bf0fba 0xfc12287e10596 0xa3c13281cd11e6))) (q (q (w 0x69c3f380e70f5e 0x73407385c2839b 0x8343c441cd834e 0x251c3ed41f98d76) (w 0x7e43a981eb05ba 0x9940e682950596 0x21c401f41cd9886 0x213431d8c8305fe)) (q (w 0x1c24395817d02e2 0x1aec16e8137171a 0x38407387af04ca 0x23fc3c48752851f) (w 0xb7c189828e8557 0x1f9c0e689910556 0x69e16581a704ca 0x8341d38bdd11f5))))) (q (q (q (q (w 0x6820e6c2651326 0x2aa2147cc070f12 0x69c2dd41cd839a 0xaae1688980834f) (w 0x92165c43910f5 0x1b414943138116 0xa4e19e8a3480db 0x30da086c3d30219)) (q (w 0xe940b94351841a 0x5f417e863b109a 0x5f448987bc82fb 0x5c39c8c090536) (w 0x51c0a581490e2e 0x264c09b803f05be 0x5f6403883b06a2 0x2f721adc14b100d))) (q (q (w 0x275c09f84b1044a 0x30da09fc83b0292 0xaf40e082310426 0xb441ad813f002e) (w 0x30da09fc17d1076 0x4fc0e6417d83ca 0x5f4603413f9076 0x1c5a0bec83b027e)) (q (w 0x201c31d8147136a 0x1ef45698181109a 0x247c379829b026e 0x1ce408481010fee) (w 0x20ec0338aa9051e 0x5e44528172844b 0x80c07380e30116 0xe9411640e783be)))) (q (q (q (w 0xb441d285de85a3 0x39c3de829b1566 0x77c55481371046 0x301c1128991036a) (w 0x20ec09f817d007e 0xa3c14a40e78e72 0x4fc03380e71812 0x130c10840679076)) (q (w 0x4361ec810c81cf 0x4fe04585df0459 0x1ce438b817f1029 0x201c16b814702fb) (w 0x844176817c8423 0x4406642119572 0x89624b8984819b 0x1e12147c1ed0a31))) (q (q (w 0x119402e42d1801a 0xdae2de885a86b7 0x98a1b6c3291631 0xcac51143c38d4e) (w 0xfee2de89d087d7 0x7420adc4b902b5 0x61415941d1832e 0x8d60f982348567)) (q (w 0xdb206ac57901a9 0x52c440436d865a 0xc1600883048837 0x12c220ec1070d95) (w 0xf4c56a842f0692 0x5c400f80e1092e 0x844033883b1412 0x1196229872288a3)))))) (q (q (q (q (q (w 0x10c4248cb071029 0x91453a803e89bb 0x13ce11d86011072 0x104c27dc33d0fc9) (w 0x12c44188569078a 0x7c07d84dd09e6 0xa6c153883d08ca 0x18ec33e82ff05fa)) (q (w 0x11442fd884d11ba 0x1e941748ac10de6 0x19c41d87bd0e2e 0x5c0a381370422) (w 0x1376403814b0292 0x30da279c4fb1061 0x13ee26e85bf11f2 0xb0440a8661160d))) (q (q (w 0x101c26e821109f6 0x5c228884d0cfa 0x1c5c09b814b0292 0x205227dc807028e) (w 0x13ec248883d0872 0x1144426867d0e2e 0x5c0a381370422 0x13ee403814b0292)) (q (w 0x27ac23d832f137d 0x21122a1c2dd096a 0x134333455786ea 0x19f424845598be2) (w 0xd4416b4491909a 0x19c3d284fb05ba 0x1c8c4e388aa86a3 0x150c0a58149002e)))) (q (q (q (w 0x125c2dd8b6b0b7e 0x2b5425883d30aca 0x1b3227dc83b100e 0x20ec4bb82dd00d6) (w 0x1242035c4fb100e 0x5c39184510862 0x52c0a381490e2e 0x1e94108806b026e)) (q (w 0x19c1a8801f100e 0x192440a406b9076 0x21b4536883d08ce 0x11fc200896b0862) (w 0x1ac26e89a508ee 0x23f424b87a50422 0x15942b58ad50962 0xd4400f880707a6))) (q (q (w 0x1ae39c883b00ce 0x2de05b865104e5 0x23a2108c4390c91 0x1e0c0ba42738296) (w 0x1146358872486a3 0x3172233c0fb1825 0x99403342238446 0x9244b8831680cf)) (q (w 0x136c5d780128923 0x80c08d85ba89b7 0xcf42eb8b088237 0x137619e81f08407) (w 0x5ee0c3817b0dd9 0x1aca27dc497100d 0xd042aa45438a66 0x14961ca85251486))))) (q (q (q (q (w 0x163e359852709b5 0x1e6a08cc119153d 0x23ba2cac6eb01d2 0xbb44c64597831e) (w 0xc3e0bc830f030e 0x136c0f4c1e90b05 0x125c0f684da8b9b 0x15a208cc4970232)) (q (w 0x175e1eb84db84d2 0x16e45d785250b1d 0x46627d84970232 0x160a29bc5370f5d) (w 0x163e00081e50496 0x1f0a2ecc26d0e41 0x114439f416382c6 0x1efc153884088a3))) (q (q (w 0x2f9c39f45df8f4e 0x2c5c3be45ef8e6e 0x1efa300c7930dc6 0x1eec3e186e30c56) (w 0x2ada301c7b50f5e 0xc3e1878731061e 0x4645ee824b1655 0x310442683548c27)) (q (w 0x280c30183010c76 0x147c1aac4970e5e 0x25fc06e816d02f2 0xdfc5f28329065e) (w 0x85453880691756 0x125c2dc823b042e 0x202210ac2d9026e 0x1cbc1aa8601048a)))) (q (q (q (w 0x21521aaca03092e 0x51418783550a4e 0x401f82c9042a 0x2f7425f84b10c26) (w 0x464132826904be 0xb6409b85b902a6 0x54c257880682a7 0x14120a9c119092e)) (q (w 0x113c4f08391024e 0xb0c2cf859d14da 0x16c5d542158b72 0x149c10f85550a2e) (w 0xe5c1bf425784ae 0x16e10e805b0a2e 0x125c2dc867f17c9 0x10ac582810a843b))) (q (q (w 0x261c1b8854706ca 0x29c428b8a6d0b36 0x95c02d821d1952 0x12fc24b84af042a) (w 0x994134855f17ba 0x40a982d90b72 0x13ec08c855b0c26 0x54c0f684fa82a7)) (q (w 0x15120a9c11917ba 0xffc30186890c8a 0x141210ac8551406 0x112c22788910aaa) (w 0x1ffc10a859f0b3a 0x1734000803f0586 0x1bc27d84af127e 0xbbc565821b16c2))))))))) (q (q (q (q (q (q (q (q (w 0x156c132815305d6 0x2f7425f84970b72 0x114c1cf41538232 0x15941a789eb0856) (w 0x2f1c1eb8329065e 0x1a40d28bab06fe 0xbbc109893f097a 0x12bc16a805b05d6)) (q (w 0x54c59c849703da 0x16e27d811917ba 0x49208cc3b90e11 0x255c16a415381d2) (w 0x22c3f342158c76 0xab4315421d8e76 0xc3e19e840c84af 0x11f21a7c9f70a81))) (q (q (w 0x146a1aac47915f6 0x24aa073c51301ce 0x104a1b2c3ad0d2a 0x12921bfc28911b2) (w 0x126c3f3439f8cfa 0x1e8c07d8736875b 0x1efc1dc87ae87ff 0x19dc522830e8857)) (q (w 0x3240d285688937 0xdf42148477159a 0x16c11283d31402 0x151e6278c5c89f7) (w 0xea41c4831d0cb5 0x2c2c5aa83fe8b9b 0x1034459840f081a 0x2e9447b830e8c03)))) (q (q (q (w 0x129c1db8c888c07 0xd6430646138946 0x18361258b2486b3 0x1cf45b289810e81) (w 0x8843978739114e 0x61c398460d8c1a 0x36606c81648c43 0x596048803d0649)) (q (w 0x189603e808b07e9 0xadc381811b0e09 0x83c6034627855a 0x14e418042198432) (w 0x15542a585148a73 0x1422a5c5b90aa2 0x16c5a7455192ee 0x189c36c4555801a))) (q (q (w 0x18a607182d88c4f 0x18ae0ee81d309a1 0x12664885af0091 0x10a2323c4af13ad) (w 0x193602d83cd089a 0x16c3b28a6b18c5 0x29bc292464f879a 0x196e03e8c748a4b)) (q (w 0x19ce07f81030e95 0x1ec2353c23b1421 0x27145848431119e 0x1ac60b985fd117a) (w 0x1aee24b83d31499 0x1f0c2de8521001d 0x1ee423a847f0eea 0x132c4c887928a43))))) (q (q (q (q (w 0x429083c50d83 0x316c2bb83750dc6 0xec42158091007e 0x213445e867d0d62) (w 0xbc03e81730bfa 0x1ebc3dd87b10e4e 0x2cfc3d986bb1356 0x128a290c0310066)) (q (w 0x225c33e81750812 0x11fc1d7866b1222 0xf1423e847706ea 0x1b8c32580008813) (w 0x24400045778876 0x10242bb89210dc6 0x1f429081370d82 0x1ebc3d88727005e))) (q (q (w 0x2cfc3d986bb1356 0x14863da80310066 0x31741bf80550bb1 0x3ec0de83c502ee) (w 0xaf40a3879308fa 0x18d445e83af06ea 0x1f433c8675112e 0x1aec3d880190f5a)) (q (w 0x2c2414d854682ef 0x1044218849f0266 0x26443c980fb037a 0x26ac01f800102ee) (w 0x1bc29d80910f5e 0x1ec429081790f6a 0x1eec39387b30d76 0xc40138033167e)))) (q (q (q (w 0x1d2a0bbc07d005e 0x28820a0c0610282 0x24e049849f915a 0x11f4032852182ee) (w 0x8aa2a3c1770282 0x2c240de83b10d4e 0x10c2ee88bd007e 0x14ec33c8675011e)) (q (w 0x1f407d84cb0826 0x27d43c9405980b2 0x1c9c3d789ab00b2 0x19430484c7080e) (w 0x151c1e283d90e96 0x1660bb87b90282 0x264c3c9806f0995 0x19423e83c51356))) (q (q (w 0x101c393807d00c6 0x1662908059098e 0x16403081490e95 0x265c3a5405982ee) (w 0x127a031c17700c2 0x267c3718001011e 0x1ed40bb884d0cfa 0x199c0e687928283)) (q (w 0x148424481408a43 0x1f4382806f00c6 0x101c02c87b50e4e 0x25641778b2e80b3) (w 0x1d2a02cc05902ee 0x1eec25789671916 0x314a02cc17700b2 0x2b543a580cb0c8e)))))) (q (q (q (q (q (w 0x5dc3dc84af12ce 0x2b3a031c0590f62 0x5dc030874b0192 0x1643d883d3092e) (w 0x194049406380c6 0x1643d8806312ee 0x16c405405982ee 0x2e0c19a4063892e)) (q (w 0x51c0374093951a 0x25ca065c5b908ee 0x1e4c11b81c10386 0x225c4e28a0900fa) (w 0x1f0c21c84a70d12 0x244458487ae8283 0x1f0c21c84a70cfa 0x59459141778f76))) (q (q (w 0x257454741658f72 0x151e3d985b907a2 0xf043dc8a6900de 0x15dc5ac874a8aef) (w 0x5e4037853b02ca 0x1ee42a341658a9a 0xe0424f87c08a8f 0x1d2c2a387b309ea)) (q (w 0xefc3dc8a690782 0x16e43938141026e 0x1ed42de816516b2 0x5da1c0c3b10a9a) (w 0xe0453a89ab02de 0x10e439381650282 0x15342dc83b1080e 0x5062de87c30f6a)))) (q (q (q (w 0x8dc3d983cb12f5 0x52424f41658122 0x1ecc3a587bd0f82 0x15342dc8b5902ca) (w 0x1ee453481410f62 0x1f041e780ca8283 0x29a403787b30916 0x14843e040cb8f72)) (q (w 0x5963448137112e 0x1b8c426844912dd 0x287433980e10bca 0x1ecc3de83cb17f2) (w 0x27120bbc7c30b72 0x1ec421c84a702ca 0x1ebc3938b1702ee 0x50401f80cb14d2))) (q (q (w 0x1ee42de87b50f86 0xa2c11b40cb8762 0x10e42064141818e 0x19e033880a82cb) (w 0x28a09ec13d0e75 0x28e18082fd0476 0x26a41b980d10399 0x298c36b417784ca)) (q (w 0xfc11d8b2a846f 0xbf42a2830105be 0x2ff42df8b7e86e7 0x2b408c85b08703) (w 0xe0409b80991452 0x16f438c870f0b7e 0x2ff414a803501c2 0xbcc3c4409980da))))) (q (q (q (q (w 0xd404c868b03f2 0x16fc0368bfd052a 0x2662df806e80db 0x11fc5a985e30e35) (w 0x1c5a056c70f0b72 0xb7c641803f1442 0x1c142de871905ae 0x22b438d41f98b7e)) (q (w 0x1294344864503f2 0x1bc006870f015a 0x46438c40ad8b7e 0x2b438785bd03f3) (w 0x2b40a4870c815b 0x1c341e9871a815b 0xefe0e2864a8703 0x3ec62a83390091))) (q (q (w 0x1bf438886fb0116 0x1b4381870f0e0e 0x16fc38285bd0e32 0xfc1df87168093) (w 0x16fc384806f0092 0xe0438580ad0d16 0xea44ed84a48093 0x19d447188bd0cfa)) (q (w 0x10dc21980fb0826 0x1c4403786030df6 0xee419e83c50e0e 0x1c0c2df85bd0e32) (w 0xe04385870f00da 0x12602487150e12 0x1c2c38a8b090e11 0x1f40188a4d09ca)))) (q (q (q (w 0x6d420f43818b72 0xa940778301050e 0x115422586d90e16 0x1b438185bd0e32) (w 0xefe2df870500de 0x126c01f8bb70929 0x1d0c01f43c1996a 0x114c21e80e10db2)) (q (w 0x1c541e0801f085e 0x15944d784a904be 0x1c3438d87170ac2 0x21241c083bf0e12) (w 0x191431a891111c6 0x163425386890cfa 0x1c642dc84310b26 0x1bc03687030b7a))) (q (q (w 0x1c3c38280ad0d16 0x1bea1c0c0490b7e 0x11d424a8bb715ca 0x16e4584867706ea) (w 0x1c342de87190e1e 0x162c4d743bf8e2e 0x1c5c1df871510d6 0x282437d43bf8e36)) (q (w 0x101e5cc83c1826e 0x15cc2d089af0a09 0x16f438b871b0656 0x101c25244558092) (w 0x19ac48888970cfa 0x1b43818455077e 0x1c2c2df870f00de 0x2b434583811402))))))) (q (q (q (q (q (q (w 0x12638485b90092 0xdc098845501bd 0x14e415286d9005a 0x1240198039083e) (w 0x16f438c868b00de 0x1b4381870f015a 0x1c6a01bc5bf0e0a 0xd8c229834b1686)) (q (w 0xa9436c80370b26 0xe420f87170a72 0x1a2c03780490066 0x1c3c05685bd0e32) (w 0x16fc382806d0e06 0x16f438c870f0232 0x7dc51682a08067 0xde38b871b0e1a))) (q (q (w 0x12638b837d0e19 0x9141fa406d8066 0x1b401b40ad8476 0x2d6401f40338066) (w 0x1c24046837280db 0x16f438c870f0676 0x1bc019829b0e0a 0xa340b9408d8b7e)) (q (w 0x1c241b9863b109a 0x1c142de8713001e 0x4dc019829b0b7e 0x2a5437d868b0132) (w 0x16e43878b5308f2 0x23601b808d08fe 0x1c24488828d1621 0x1c3c19d83730c76)))) (q (q (q (w 0xa6c38285bd0e32 0xcc04c808d06ea 0xda019c6fb0b7e 0x10a402040378092) (w 0x23650080408093 0x136c0698033166d 0xd4c0e88c888133 0xf1412f840d115e)) (q (w 0x1c1c3888b9905ae 0x1c7438784390b72 0x18d447183c10066 0x1afc16f8645112e) (w 0x161c43288770d92 0x2f3c38182710422 0x10e42e0870500de 0x746019871d0e1e))) (q (q (w 0x6d426683370c79 0x218c457840d037e 0x18ec31f88d311c6 0x1c3c21c85c10e0a) (w 0x56a146c0330e3a 0x10340df84cd06ae 0x18d44718863115e 0x128c344867d0d02)) (q (w 0xbf418082e70b66 0x2f3c3818271051a 0x158c2b0825f078a 0x10e40e8856b0ade) (w 0x14d4019871d0dfa 0x1704382870f00de 0xa3632c8a0083a3 0xa34173c3d30e19))))) (q (q (q (q (w 0xdc04c868b0697 0x74402085b90066 0xa6c604827083a3 0xdc04c868b0066) (w 0x13a4561803e86a7 0x71c27083c703f2 0x1c3c03787190066 0x15ac4e6435785ea)) (q (w 0x1c741ab871517ce 0x218c0e887190066 0x1a2c03782fd0c7e 0xd4c17a80370132) (w 0x2ac444c880686af 0x10c40208be90e02 0x6fc2b581b5037a 0x13ac5f3898f0b12))) (q (q (w 0x74438c871d0b72 0x1bc17e863f10c6 0xdc04c868b0e1e 0xd5c381835305ea) (w 0x2df402043578066 0x129c21889630872 0x22e41ab871503f2 0x1c3c03782fd0c86)) (q (w 0x1a2c019871d0b72 0xbd40e880370132 0xd457b435386a6 0xd8e11d890686af) (w 0x291a1b9c033179d 0x1c3c037827103f2 0x1c7438c84eb05ea 0x8ec0a043818066)))) (q (q (q (w 0xdcc04887130702 0xdc04c868b03a2 0xe060e28bb486e7 0x26434583730e2a) (w 0xdce01981d1006e 0x263c35785ad16ed 0xd4c5e78703037a 0x13ac1b9803f048a)) (q (w 0xcc38e81d10e32 0x71e0e38bb486a7 0xdce5da8b3b166d 0x171c36c80df0261) (w 0xcac03d84e90e16 0xe450a877909be 0x16e438981b50056 0x71c1b987030e3a))) (q (q (w 0xbd41a9871506ae 0xdc04c868b03a2 0xd4c38a8bb50066 0x2ed206fc1d10066) (w 0xdc04c868b0072 0x1b12098c1d10066 0x2a6c37d817901f6 0x171c38484390db2)) (q (w 0xcac57481b50e16 0x4c450a877909ce 0x1c6438e871309d2 0x1c042dc870f06ae) (w 0x26434581d10702 0x46c3818033006e 0x1a2c30780df0e0a 0x1c0206fc0370132)))))) (q (q (q (q (q (w 0x134c38b81bd1132 0x102098c6751116 0x61c43a41c78696 0x7e408186270db2) (w 0x7e638c80330e3a 0x1c2419e81310821 0xcc38e84eb0872 0x4c40fc80408263)) (q (w 0xee38c803b01c2 0x169c2d588690595 0x1c6438a84eb0afa 0x4c6019871d0872) (w 0x4c438741f98232 0x16e406f8119038e 0xdc04c868b0066 0x37e38781d10e32))) (q (q (w 0x4642738131038d 0x1c3c06f802d0056 0x26434581d10e32 0x26601b80330b72) (w 0x16e401482e7085d 0x3341fe836e81bf 0xf5c2aa842501fe 0xcc2dc80df0d16)) (q (w 0xb455140df806e 0xdc428440df81be 0x7466568098838f 0x37a165c26900d5) (w 0x3540e740df83a2 0x139409841d18056 0xb429a8119038e 0x466019870b0056)))) (q (q (q (w 0xcc14d829704e1 0xac01489908697 0x6ee0dd877486a7 0x1a6442488b90d7e) (w 0x30943808709196a 0x10e401383530e06 0x1bc019871d0e16 0x1c642e087050696)) (q (w 0x12a406f870f0232 0x9e01580290132 0x2640138cad0e29 0xa625782ca804f) (w 0xdc013868b0132 0xc0411186668057 0x46632288970c6a 0x161c111c4390e1d))) (q (q (w 0xd2e019870b0e3a 0x46438180fd0089 0x15ac037834b0d92 0x1a2c06f870b019a) (w 0x1c1437d8037004e 0xd2c08c86c8808b 0x1bec382870b00de 0x1c140378118819b)) (q (w 0x88c585434b8df6 0x15941e2834b0cf2 0x1c2c37d80330e3a 0x33606f80cd0ad6) (w 0x1c3c0378b990ee9 0x34c50386331172 0x1c0c066825f019e 0x16e437d80451766))))) (q (q (q (q (w 0x37c38580330e3a 0x11601b80270d16 0x170438c81f90e1d 0x37c385802b008a) (w 0x12542f1870c8057 0xdc345832b0652 0xae01385b90056 0xac387802903a1)) (q (w 0xcc04c871d0b72 0xa601b80270d16 0x1c2c04c84af03f1 0x1c3c2e0871901be) (w 0x189c44a82710e0a 0xdc013868b0e3a 0xb2c01480330536 0x9e01b80270d16))) (q (q (w 0x1c8c014c4310af9 0x1b4c112868b08fe 0xdc019871d0b72 0xcdc442402b8e1a) (w 0x21b401d81bd0c4e 0x1aec4bd87010862 0x16e4389843d0e46 0x46c38180270e3a)) (q (w 0x12bc38a80330b86 0x1a2a01dc3d30132 0x14441bc803b09e2 0x13ac01b870d0056) (w 0x104019871d0e2a 0xee404c84af0262 0x1c3c38b85350e12 0x2d2429180408057)))) (q (q (q (w 0x1c742dc84310872 0x213410a403b8066 0x22c09f817303be 0x69c0e681370df6) (w 0x1c0413282950536 0x16e44c881b50382 0x1c642e0870500de 0x123c38040458056)) (q (w 0x1c5c25788990e2a 0x1b644b186fb034e 0xd401781010e16 0xcc2dc80450d26) (w 0x11601b870f0132 0x35413384af00d5 0x1c742dc80450d16 0xdc38780990066))) (q (q (w 0x1c642e0806e808b 0x178c5b040cd8056 0x15942b5864908fe 0x1c742dc803b01a2) (w 0xcc02282710e1e 0xac38c85c10e0a 0x19242d7886481bf 0x114138870f0e3a)) (q (w 0x1c642e087050066 0x4c62b2856b0056 0x16e421884390119 0x1c3c38e8131011b) (w 0x19e4585413f8066 0xf4c37d870b0232 0x11413887030e1a 0x1c642e087050066)))))))) (q (q (q (q (q (q (w 0x1020e8c3c50056 0x7440fcc43905ce 0x1c7406f868b027e 0x33401980370e1e) (w 0x1c3c0fc871c81bf 0x22e452741f98066 0xb7c17e88650c86 0x9c4387871d05ae)) (q (w 0x17043828033008a 0x3340fc802b0e32 0xec32441f981be 0x4fc5cc856b0d16) (w 0x16e406f81f90aca 0x9c438780370e3a 0x17043828033008a 0x37e066802b0e32))) (q (q (w 0x16e421884390091 0x1a2408c86fa8093 0x1c0c2dc8b990946 0x1704382804504e2) (w 0x37c2af8049019a 0xac38c870f0132 0x1bea08cc0330e3a 0x1c0c08c81370716)) (q (w 0x1704382804504e2 0x1c6406f825f019a 0x2ba08cc0330056 0x21b41d8819512ea) (w 0x1c24258837913ba 0xdd43458a4d0692 0x2d845cc8475019e 0xdc013871308fe)))) (q (q (q (w 0x1c3c02480cd0b82 0xcc38e802b0e32 0x10421783370852 0x26406f855f0232) (w 0x157c02484930b72 0x26438e80cd01be 0xcc02282710e1e 0xac38c85c10e0a)) (q (w 0xa140378c78804f 0x1c0c387871d04be 0x1c14019804504e2 0x38401587190b82) (w 0x191460e402b804e 0x4c2022c67911c6 0x1a2a015c02b03a2 0x2d2401d80410206))) (q (q (w 0x9c066802b0872 0xdc019871d0e1e 0x22ec5d240278e36 0x248c28a402b9146) (w 0xa2c5ee8afe8067 0x112c1e68566806f 0x159a01dc05b0656 0x15b440940499342)) (q (w 0x33658f82348133 0x206a06fcb5d062d 0x4663ce86ed0b8e 0x2daa098c08f0d19) (w 0x308c5e2413f80c6 0x2f120e8c1f30066 0x20ea0fcc8e5049e 0x8560678bdb0f22))))) (q (q (q (q (w 0x5ca111c439160d 0x854135427189c6 0x236c41f42158236 0x16e42e0805d1032) (w 0x2062135c84d0cfa 0x19f4000805d11b6 0x4fc3fd42cb909a 0xbb408a82d685cf)) (q (w 0x88c40c4115842a 0x20fc071817905ce 0x20ac47282d50596 0x213433e8843042a) (w 0x1c6c13581150e36 0x108c5ed40e3822a 0x17413841158326 0x38c3c781150b72))) (q (q (w 0x4dc47282d681c7 0x38e39e821501c6 0x452135c0fb0ff5 0x1b12071c0e30b7e) (w 0x1fa43fd8819171e 0x3a42df85bb00c6 0x45637b811b0f52 0xfb41de83bb016d)) (q (w 0x253c25184a70222 0x1df440c82ad0892 0x19f408a8843055a 0x17ec42688630bd2) (w 0x20a43ea80e902ea 0x1cf437b811b0f52 0x2de3c7883f01c6 0x1cf437b81831031)))) (q (q (q (w 0x1e0407180b7022b 0xbb42e240b78f1e 0xb2e5c782e684e3 0x1fec44b89010e79) (w 0x1224251813f0d12 0x2dc37b88190596 0x2de3c780e3022a 0x1fa2071c1470c59)) (q (w 0x854071871b016e 0x16a451f40b79016 0xadc22488730c92 0x2dc3e086f70316) (w 0x1fec502873c822b 0x1e3c2de8bd50fd2 0x292209fc0b70f82 0x85664187e90b5a))) (q (q (w 0x191444b813f107e 0x62c3c784a30d12 0x1e3a09fc0b70f82 0x2dc3e0818b042a) (w 0x854331883e842b 0x222441f42158c8a 0x125c10a86890cc6 0x62c09f8b8f0ff6)) (q (w 0x210c05b87c10dee 0x16ac113413f822a 0x2dc3e0818b0b5e 0x14a10ac7e90f1e) (w 0x13941d881b50806 0x19f419b84fd094e 0x123c4268921106a 0x10ec0758a050116)))))) (q (q (q (q (w 0x16f45ea87fb0e7a 0x1e3c3f48215107e 0x1bdc05b87c10316 0x202c08a8843027e) (w 0x122415940539032 0x206441487d50ede 0x1fa43c780b70f82 0x11fc4628b10822b)) (q (w 0x22c18982b30cd6 0x45438d81470fd2 0x20a43ea876f1016 0x14c000835b1032) (w 0x1e3c05b87c1048a 0x2c403a8bda822b 0x325a09fc18d007a 0xf540de87fb01f6))) (q (q (w 0x52406a847d0f52 0xd6c40c878f001a 0x14c00080b70f82 0x146c0ef88351016) (w 0x4fa0c6c83b0966 0x14c00084f50416 0xbf42bf84a2827f 0x1b4431d867d0b6e)) (q (w 0x17e4426848905d2 0x4dc0a381730e36 0x14740c6867b027e 0x20645c9851b0a26) (w 0x22c05b87c106b6 0x12cc537878f0fd2 0x45441f880b1076 0xcf44a287fa827f)))) (q (q (q (w 0x4dc239876d066e 0x2dc3e0835b1056 0x1e3c04580530002 0x20ec2598a6f106a) (w 0xdd408a883f1016 0x19ec00088a8831b 0x159a105c0531056 0x21b410583451392)) (q (w 0x19ec02980011056 0x316c476830e8417 0x22c19e84390812 0xecc36184ce842b) (w 0x184c25284ab0882 0x27ec2ea8c910c16 0x8f41208a5714a6 0x1914189867d14a2))) (q (q (w 0x1dbc1d7866b1222 0xd6c40c88290faa 0x1e3c04580b70f82 0x82e1ea820a844f) (w 0xcdc1d78695044d 0x1fec436820b084e 0xdd41be818d042a 0xd6c40c882b027e)) (w 0x14c00080b70f82 0x20d43c787e90116 0x202c41d84b314de 0x9fc115107e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(1,864774695634083871),(3,188030850195478),(4,14794586003383372562438),(7,15302230151),(9,15302230155),(10,15302230163),(11,128652659474566),(15,14362787926),(16,123314123386405015691821122),(18,71946493676246668789299004826024402958),(19,17248256028),(20,65588690335122859691311184),(21,279803768576604373966018437152),(25,1080993118353334442),(27,1121528813870416044),(29,1121529913314828501),(31,1425454),(32,17248731222),(34,103669853562903437662158880),(36,8486502191785355919569),(37,1004408282301333551),(39,11806974649298175066144),(40,133605495619799),(41,16241770648),(44,8966176086144683466816),(45,16309280983),(46,16242163745),(49,1827031),(51,15705260215),(53,1917106),(54,11812298798),(55,12886179873),(56,1053937981793214605),(61,8523395679932774531207),(70,9482572284033613176921),(73,8966176092744169758924),(75,1292624905967648790),(76,1035911484024758359),(79,131953677688944),(81,792352958149339777467081490464),(82,108202698242195238399959087),(86,765690009562390577),(90,708186330525489717430808944659),(91,16241926318),(93,986406530055585971),(94,56831271399655020895491023859905740834),(95,8670969634721743085725),(97,1004423127051419818),(98,63173938086708093874684044),(99,11745468558),(101,1157557609412689984),(102,1058471269711077518),(106,8486502173637977514081),(107,1080949679992610877),(108,6936696433977102327948),(111,9445759892569015574688),(113,120409476710557),(115,15772434634),(134,8966104024149914738822),(138,133052584828959),(140,74960116115554163516694566),(141,1581239),(144,864776896872423488),(146,195611453197918226425913270294),(147,1085496717779533997),(149,7674566196924746129544),(151,16624574905800796888285198),(152,9150373270768673931384),(156,132506923147421),(157,239478555724302879372056982676053456799775627191435274),(158,131948912058401),(159,73148498525803361535467551),(160,125356138160270),(162,1153027619828400301),(169,195611453197918226425913270297),(172,995408228329308296),(173,277330306866150144393750085666),(175,4746653345616207920511946324377632),(177,136352327729185),(178,12618117935304398225478),(179,8117436690524915581076),(181,100059182391311),(183,1967611635298214628990811881299983),(187,1094498968896454839),(189,85772107784223),(190,15704752161),(195,85772108308513),(196,12885540897),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,133605562441806),(212,125357010575502),(213,83569393803297),(214,14905419600110310195234),(215,95117554827398),(217,12282388619),(221,931037299479281017477432541216),(223,113643491624268673533354039),(227,136355549880457),(228,100067236438150),(229,125358956707996),(230,16308953242),(231,126456052375686),(232,131957167767727),(234,129205234016395),(236,19647258430245742634549270),(237,9150449837458353037343),(241,163830185680906),(244,8671005642625155195053),(247,13208332681419566997542),(248,23879015370789649801011222),(250,1058470171944280203),(252,133056679125167),(257,31435871731116696058249230),(258,11142342363015744405542),(259,255041945181199821217651351566),(264,36574286124867380379582496),(268,133602945114253),(270,131948911910927),(273,12987052816778588848157),(274,1094495670428688586),(276,96722920871102612439957536),(282,129204428857486),(283,529884280459922632698105167897),(291,1094501165637755054),(299,299615645461932311582196629529),(302,100059920646177),(304,923349534779752584),(305,129758144512175),(309,1089988761259073559),(312,16174817437),(313,120408470053003),(316,1053964373293645971),(319,132506923163790),(325,15302230183),(326,74962366951662407680409735),(327,132506923581613),(328,297137347494756763937762803746),(329,36890539555393089097514834859869331470),(332,133604018937991),(336,1157554312287314059),(341,986392234055557275),(349,133055873736879),(350,133602944868487),(355,17248862304),(358,1786028),(359,12617969311017995788313),(360,1035948325248360595),(369,2398324455051618361358),(370,15237447501882203758617),(376,129206643695786),(379,1116998272918601785),(380,1085496717511073962),(385,12618009843414642122777),(386,8966104026350548803723),(388,1080993112984207494),(390,100949475365906288218857486),(391,12618036865563303231567),(394,133055068422323),(396,1153027619828392096),(402,6494033124652764741768),(403,8670974137769601155245),(412,3579060206902842753046),(413,11544002588),(415,12027736546106405347334),(416,15302271147),(419,9445602261634456617080),(422,1040455773099180175),(423,13577857542692421771312),(424,279803768244540444497489870862),(426,73148203427459771806204050),(427,127008760848519),(428,25942769225122153660669548427196984680334556897306),(429,133052584435745),(432,1044962122311319761),(433,129204361674801),(434,299615645461855750389538013198),(437,136905372631213),(438,999917328266371207),(443,181424519471114),(447,26297162157928486757777430),(453,26296202859679909463449626),(454,1396214294466838550),(455,15200626076826045120544),(458,129207784546474),(461,34155733468823776454246414),(463,1855536378965262368),(466,128646014820367),(467,15302230187),(470,1080990361923018823),(474,13097638680886774136866),(481,129207784300717),(484,185823102918674),(494,1080981568514555993),(495,11437828095892047314966),(499,797220703438118943),(500,279794095952431733781381242905),(501,1035949974918717653),(506,96768432914478),(507,105563586035773),(508,65289853522512868277403784),(509,9187564045424129343518),(511,1035927976699158551),(514,16644866220),(517,1116992773347090489),(522,11437274089914821189654),(523,846777897297789062),(525,8929224051203584942219),(526,8486502191233452327059),(528,8855473083357954695207),(529,140750441783456),(533,1080969470195408960),(542,77682450086326070702104711),(545,123314123386405014953541657),(546,132504104665241),(547,1121528813870252205),(552,1116998272918429726),(555,1589834994254544928),(556,136354006221005),(557,8228225255655572308142),(558,136354006220952),(559,12215222326),(561,12953460848),(562,9187573043827760636039),(563,103366957998188231465033759),(576,7674714826158548025480),(577,123314123386407213708361757),(579,117659959230487),(583,255044967790932804961032200217),(584,9445602256686251507854),(585,36573585126072380780118048),(590,12618009843415447429145),(591,8966176061952877478022),(597,2900067),(598,106115221553309),(600,15705358563),(601,16242229475),(602,16645005533),(603,11806208974138932191257),(606,119857237680263),(612,106114281873562),(613,26297162157928485549760526),(622,255041945144283810672975011862),(633,128658296201287),(635,6936696433977169445003),(636,297137347494716231541116469282),(637,8966176086696251818199),(639,17181294745),(641,1085492866535792815),(643,136355080093896),(646,136902151110809),(647,129199260655659),(652,1085496717980573866),(655,122608499925149),(658,9445818462457405653197),(661,126454038577185),(662,133055806881931),(663,131957302050988),(664,10551785325185745502233),(665,131957301805228),(667,475403131077349805912721063968),(669,12886147105),(673,8855495625552462184620),(674,96722920708922994317451296),(676,1157554312018534570),(677,596758434229920724387456475306),(679,1292580927314640918),(680,1094496219915960474),(682,1094501167717859475),(683,12323339334091253866566),(684,389297484450782980684600217586529690861574),(691,8486502191785355919560),(696,106115221528736),(698,11745468555),(701,106115221528733),(702,36574175471427285001371728),(705,1035927981665935530),(711,1035950522056941721),(714,981884784525697047),(715,9445602256686251483289),(716,869295894964707481),(721,129207784284314),(722,100616455241785),(728,29319845686869884500394006),(730,132504104698016),(740,14499438098204019736582),(741,14647012050793696149510),(742,826974172819597133426425659462),(743,136355549880529),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,133605831139475),(748,2435226950947779461126),(749,3514655),(750,3547439),(751,9150666030035837517881),(752,1116978477548707933),(753,1094496770007457939),(754,10551893420373096783894),(755,1000285777286411089550051131417),(756,3449113),(757,3514649),(758,3547417),(759,113648177664727395913367582),(760,19948530528354027813552134),(761,85768417288270),(762,3416349),(763,1080949679992873053),(767,1116998272918749241),(768,12618608874393092939858),(770,569517102317698549896393785358),(771,601711403312841325522302951578),(774,1433630),(776,16711925953),(777,1010265461218782103974638534688),(779,3350827),(780,10551974489564368805902),(781,255042247670909137507758366745),(783,3481903),(784,85772107784222),(785,34155991687194967395319822),(786,792726998207422479),(788,9445759892569820758170),(789,1612345298024603689),(791,1400655222267117600),(794,3547447),(795,3350841),(796,80273610948675),(800,16241778859),(802,3547457),(803,1094503917570711699),(804,36574286124867380446691360),(805,129204361674887),(806,1094492921246458006),(807,8966135551550423122054),(808,14942313105852063088706),(809,15052993570294320398402),(811,80273610948638),(813,129204360634383),(815,1035908187906162790),(816,128657222991961),(817,16712081630),(819,10551929453568162258958),(820,3579060207452397232153),(823,378348000310943754),(824,7895909108658951888924),(829,133050705985670),(831,140750441783453),(833,11843201539279130247199),(834,8670969634721743126733),(835,1080944184179867760),(837,702641815480746012),(838,1116972981198831736),(843,1121528814205984976),(846,1026926830597415051),(847,1026942225639629000),(848,2434166482744992868098160277864488),(850,8966203116541158547657),(852,299616552525258930575983132742),(854,1094503916765634699),(857,1062978719844090060),(858,136902150955161),(859,891425040207164604959716343846),(860,1121529913046376658),(861,1094495120403849351),(862,15302287532),(866,279803768576604364068803043350),(871,1035929081647349934),(873,1094496769940209811),(874,106114483200139),(878,684627416971264024),(879,827011049595584393299989028878),(887,11543969816),(895,34156139261156903793066016),(912,2435204432949642608646),(913,1094495120471548039),(928,133602072543379),(931,819735405792378934),(933,864771402066083904),(935,133605831188693),(937,80273610948686),(939,14362706006),(941,119856566452358),(942,1094502817254269082),(943,80273610948704),(944,7822338331537795268742),(946,133605831123122),(948,24181431311140196295327758),(950,23879015370781403396653070),(952,15089887047995372142626),(954,12987052816778924843040),(958,16926990841650492131713038),(963,436897546729029661),(965,8634076146574324023435),(966,36574286156395326617550880),(968,129205569691802),(1031,9482720957803475165331),(1039,15436447846),(1058,12322934001327489499206),(1059,125359158403281),(1060,3383655),(1062,3383583),(1063,2629919),(1065,240186664156269352916145717279),(1067,1117019159009239136),(1068,19647258394225192691089440),(1070,2941215),(1071,19647110820264355939139598),(1072,130872787406022754229805081),(1073,3449209),(1078,1026940026482163865),(1079,3383599),(1081,4464530948985931104288),(1086,1589788262728417302),(1087,436897546729095197),(1089,2892087),(1091,1053939631262097546),(1093,3481959),(1094,3088695),(1095,7674714826158548041864),(1096,1026940026280878283),(1099,3547423),(1100,129204361674894),(1101,11142297321521979711530),(1102,15436857440),(1103,73450656243292862095245459),(1104,828762948495417479),(1105,11806425149669892284448),(1108,68916963040788673358667911),(1110,133602676392070),(1111,11437526296992653131814),(1112,9187564043226314105007),(1113,126449676247070),(1114,19647258394216945615552526),(1116,3514721),(1118,3481935),(1119,3514703),(1120,24181431311148993462222862),(1121,3449143),(1123,14362001441),(1124,136352395403384),(1125,10537361542),(1127,1094495120471548102),(1128,34154552733070276633559054),(1129,3383607),(1130,125359023800477),(1131,19647073926779507122053142),(1132,2810167),(1134,3449175),(1135,2810143),(1136,1292581477405999126),(1137,3383639),(1139,2547999),(1141,120409476645021),(1143,9445602256686251507869),(1146,1117010367546597430),(1147,2892119),(1150,16309330098),(1152,86441406191725022686732313),(1154,1035933474257379361),(1156,129758144315567),(1158,1094504467595583658),(1159,19647258394225192422604814),(1160,3383631),(1162,11806425149669288181789),(1163,136904567415000),(1164,1094503917571162290),(1168,26599578080260235488075790),(1172,1040456873416507564),(1174,100617327558790),(1175,1876178),(1176,14508844000472858901004302),(1177,864785692964954143),(1179,101167352070291),(1180,14508844018487257410486286),(1181,3481969),(1182,133603012305062),(1183,129206173802669),(1184,792727553399939208),(1185,1035947773276839975),(1187,120406926213198),(1189,16617236399593237087901235419493253126),(1191,13872496542762679066649),(1192,1117021363333701687),(1193,19647258394225192691040270),(1197,1116976274834137143),(1198,1026942225773822109),(1199,13872496542762075086873),(1200,13208332681418425950255),(1202,129207784136843),(1204,13872496541113814548536),(1205,601708682971479263127449272524),(1206,19647258430258388293386262),(1208,103915594293390),(1209,614087780911395617997314596928),(1210,132506453434545),(1211,1094495120404332698),(1212,3449191),(1213,999917328870465671),(1214,68916963067816319242567830),(1216,986385087162826907),(1217,13872496542762007986201),(1220,9445854495652940767411),(1221,136353804550233),(1223,1042418959786412277015595376678),(1224,133602945056918),(1225,133602945089690),(1226,106114483306650),(1227,122609909063827),(1228,8966117539351138853014),(1230,8966135555399117086874),(1231,12986944727638752886809),(1233,1292586425544015904),(1234,999919527894032538),(1235,10551929440923711389721),(1236,133605831098551),(1237,1035945574924869696),(1238,127007620407462),(1239,1099011915513651410),(1240,8634076146574324023500),(1241,16926990841650492131688462),(1242,1441187618644819997),(1243,125356071026830),(1244,8966176092743229816966),(1245,29319698144468883111936022),(1246,119861063278730),(1249,1292586425275514912),(1250,29319698112917294823981070),(1254,134156727894199),(1257,23878056036510077672480790),(1258,1117026313418997970),(1262,29319698112943136233275424),(1263,1544765462205054998),(1265,30225064149931420949954570),(1266,8966176093294126874824),(1267,29319661219450040407744537),(1268,9482711950601267404939),(1269,16645005524),(1270,29319698112917294823981078),(1271,3514711),(1272,13577312604388730871887),(1273,8523395679382683443335),(1276,26599578080272879938953242),(1277,12987052816778052313120),(1278,127008761258150),(1281,1116998272919207993),(1283,11437373169657520209951),(1284,10551929453568162258970),(1285,106393478558004242907856928),(1286,13208413754460270772294),(1287,116010826260627),(1289,12618117929806504124441),(1291,1121530463808970968),(1292,13577312604388730609711),(1293,29319845722928921377816598),(1295,140753663467728),(1296,129204563075226),(1299,1508759207657734176),(1301,999919527894007947),(1302,1094503917571096746),(1303,1044962122311057582),(1304,1062978718233125037),(1305,1058446529491320979),(1307,792729753094414482),(1308,1080993118353195178),(1309,1094498968963309715),(1310,7084207325725359611937),(1311,4464548965583463874585),(1312,132504104575136),(1316,279807093454708262015361998880),(1318,999917328870269063),(1322,11806353092076122865689),(1323,122105197422654854925770786),(1324,132502896590987),(1325,8191345281055680200843),(1326,132506722107585),(1327,1026919133076471950),(1328,74962366992199753001500882),(1330,100059182276633),(1331,1153054011328954543),(1332,132506453704913),(1333,133605831155925),(1334,1121521666105204940),(1335,1085496717980950733),(1336,129206173704365),(1339,132502896590990),(1340,129205234163866),(1341,1089988765688799321),(1342,1855536378696433693),(1343,129204093075590),(1345,1504313881341321230),(1346,1044962122311344342),(1348,1121502421899804825),(1349,1117026308049682566),(1352,133053524918442),(1353,136353804386393),(1355,100616455241875),(1356,1585388571379499040),(1357,534854175943384603354314457224),(1358,8670987648019666911370),(1360,1058472370967863435),(1362,1067475172176052429),(1363,999917328870719511),(1364,133603280740506),(1365,2398324453952576544793),(1366,569510453225519528251844984854),(1367,869298644146430006),(1368,999917878961627271),(1369,128655745622047),(1370,73450582456298422295117878),(1372,15705047073),(1373,1004423119869763607),(1375,8006855301971831169081),(1376,2398346975798534291481),(1378,571996609764109550677930729494),(1379,571996609764109550677863374870),(1380,69823878784448976383066262),(1382,98416425255046),(1384,129204361732238),(1385,10551929459065653248025),(1386,1094498968963571890),(1387,1085496718114955439),(1388,12953444525),(1389,11946639421),(1391,8523413684433464967302),(1393,14631305249),(1394,95662813470735),(1398,1080993118353178778),(1399,127008760782983),(1400,8523395679932774949014),(1402,34154552728566677006180377),(1406,1035927976296177703),(1409,279803768724178321057532600345),(1411,1585320401054203933),(1412,12322888959833724805134),(1413,12617969311018801094687),(1415,1040432681274704047),(1416,12322934001327489499150),(1417,131956025860177),(1418,26296202859679909463449614),(1419,105557411618831),(1422,16926990787607296603275286),(1424,8412584590757808431250),(1425,125356138160300),(1426,1409054),(1427,131947905556510),(1430,103365905604638),(1431,12886310976),(1434,824256600088977543),(1435,136355751149746),(1436,11946795162),(1438,1040455773099180166),(1439,1094503917571063974),(1441,1094503917638443174),(1443,96218878525582),(1446,9150634525731852050582),(1448,8634076146023963771018),(1453,1058470171877171338),(1454,1026926830597570735),(1455,127008962789590),(1456,14631010397),(1457,67103352950441142543122578),(1461,16175055041),(1462,11611234334),(1463,963853889651286094),(1464,1085496717980590253),(1466,12987016787981905813536),(1468,8855256894083166642233),(1469,26599578134329822517215302),(1472,999920078253867165),(1474,125356943466650),(1475,12359755408787904864270),(1476,124805107114118),(1480,11806461178467179749408),(1481,129207784521867),(1482,15772475422),(1483,86441110935733452277014553),(1485,1292586425275121693),(1486,1080963972637270070),(1487,10551893420373029634070),(1488,106115087343670),(1489,86444910960509036817276950),(1490,12987016787981637378080),(1491,869296444452053046),(1492,96218744242310),(1496,140753663467696),(1500,914327493124898955),(1502,1117021365884297321),(1504,16644407416),(1505,70730536269184798213693594),(1506,129205234172079),(1507,981870491076845706),(1511,136355751149751),(1513,68916963058810219499495578),(1514,17181663447),(1517,1982636),(1518,1859756),(1524,1099011914909573335),(1527,999920078253801629),(1528,12953559070),(1529,1153027619828269086),(1532,1058467972921311371),(1539,133603280740522),(1540,133603012305031),(1541,8412544060559849742471),(1542,11409006643),(1548,96218677297291),(1554,132502896558222),(1556,1040432681274720431),(1561,1094495120404078731),(1563,1917100),(1569,1409102),(1570,1035927975088218151),(1573,1409120),(1574,69518842685763405895426071),(1577,8966144560948835467414),(1578,279803768724178316658479456278),(1579,1094495120404390089),(1580,12322780866295170981919),(1581,100949106358957323512569887),(1582,11437373169657520111647),(1583,10588822941716789379103),(1589,134156727763127),(1591,1157558710065111223),(1592,1094503914685259949),(1595,11843201538727830872090),(1599,6442835983),(1601,11806425149670160719904),(1603,1116989476356341880),(1605,133605831172243),(1607,29319845686895725909688352),(1608,14942313113000029519938),(1609,11143175519600959127590),(1611,14206428078128464511811598),(1619,29319402748838783467339798),(1621,85767141990461),(1626,108202661326189092844003375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63619e84390821 0x19ec105c37d1725 0x6343fd810301fe 0x3842f285fb11ba) (w 0x14c41a84b3027e 0x2dc3e0835b1032 0x1e3c3f4883b1016 0x8f40ad8584827f)) (q (w 0xbf418085a904de 0x4543b782a71366 0x218c09f84c70116 0x19f44fd863b0bf6) (w 0x20643c785e5109a 0x2dc3e0835b0fd2 0x414296867a842b 0x8543d4810101fa))) (q (q (w 0x416029800101c2 0x1c6c26c85a51369 0x96409c828f0aa6 0x1ea431d8bdb0a4e) (w 0x1e3c2f28215109a 0x20ec05b87c106b6 0x4fc3f48115107e 0x22a453d4215820a)) (q (w 0xdf414d867b10fe 0x145c26b8297152e 0x154c38d84d905f2 0x96409c828f03da) (w 0x1f044158bdb0a4e 0x14c0008819016e 0x124a113c83b1016 0xbe2137c2a710e6)))) (q (q (q (w 0xd0c33d833503ee 0x10b403d83d50796 0x20ac13784310852 0x14c000835b1032) (w 0x2dc3e0880b1076 0x89c3d480fb0ff6 0x85408a883f020a 0x2a0c1aa4105827e)) (q (w 0x271433e81371222 0xf443fd8439094e 0x1f041ad88190796 0x202c0298001016e) (w 0x22c4158a690762 0x45441f81050fd2 0x289c1d5413f8f1e 0x11f423b837508fe))) (q (q (w 0x2134244839e842b 0x4dc0a381730e36 0x1fa4045813f042a 0x20643c781050762) (w 0x405b87c106b6 0x11d205bc80b00a6 0x21341ba867d1532 0x85409b81730ed2)) (q (w 0x16f427f8052820b 0x45441f80b71086 0xd7c2c086a080a7 0x14c39e40b783ba) (w 0xd4017889880a7 0x4561568286805f 0xa5209fc43f059d 0x9ac3d441dd857e))))) (q (q (q (q (w 0x89e02982bb00c6 0x20fa135c64100a5 0xdd403e854b1622 0x24fc4b882130436) (w 0x14c1e18a910966 0x1fa42fe88bd17b6 0x20ec15d822702e2 0x9ae135881900a6)) (q (w 0x1f0438d859717b5 0x60c0c2817f0dee 0x25c0ba426f80a6 0x288403e823304be) (w 0x3ec41d814103e6 0x14c53c883a852f 0x2064137826b026e 0xd4441f426b8b72))) (q (q (w 0x160c1ba87e90a96 0x20ec15d8227127e 0x84c2dc881904de 0x25c403e821b041a) (w 0x836135805317b6 0x89e029824b17b5 0x9ae22384fd06c1 0x198c106c20d0e79)) (q (w 0x7040e180d484df 0x20ec0fc80528383 0x19ec0e18aa083f3 0xee410a80d3062a) (w 0x8cc51080310fd2 0x8d40f9898100fa 0x20ec405820d00ba 0xa9c317421580a6)))) (q (q (q (w 0x70412f87a9115e 0xb7c1198a21036a 0x1745e281f31302 0x14c41d880b041a) (w 0x85441f826f1086 0x1cf20e0c1f90f82 0x19ec51987a9052e 0x106c4c082330062)) (q (w 0x7043fd823503e6 0x202c106805d1056 0x206411380531076 0x30a42818b0e80a7) (w 0x14ec21d86c480bb 0x70639386e30f6a 0x46c08481070e95 0x7e62ac8170820f))) (q (q (w 0xcdc106cb3f00a5 0x6ae0d586ec842b 0x13ea113cad500a5 0xf9c18b42358126) (w 0xf9c164831084df 0x9ba14bc11b02f2 0x1b6c14b81790b7e 0xbb437681ab0dc6)) (q (w 0x1bb40c381ab0dc6 0x16fc33f86ee84df 0x77c46183de852f 0x6f40ba8c970bf6) (w 0x205c27581188567 0x46640d8afd1026 0x8aa15dc6c50759 0x230c0db8c5d03ae)))))) (q (q (q (q (q (w 0x6de2fe861f0bf6 0x14a0ebc4c50d79 0xf1425482cb8ad2 0xb5e08d8ba0859f) (w 0x2c4c981cf1831 0x8cc0188c8685cf 0xba41098bc085d3 0xb7417388ad05b2)) (q (w 0x2d1c5e042e79086 0x1ff462f866685d3 0xc5439f8ac903b6 0xc40e18acd0f56) (w 0x194119890d036a 0x84c10d82ef101a 0x20bc5e088c9127e 0xb7412f82d905ce))) (q (q (w 0x70e174807d03e6 0x24434681491019 0x20ea0edc1c300c2 0x44006806b115a) (w 0x4c20edc1db0437 0x14a098c1db0122 0x155402941db8e82 0xba61348b3685cf)) (q (w 0x2cba189c1210945 0x1643dc81a918e2 0x1ef401f805b0932 0x2b4459741a98096) (w 0xd0e3d9831580b2 0x1b8c00083150931 0x1ec43de87b50876 0x19f4189431580b6)))) (q (q (q (w 0xd0c01f85e5109a 0x1e4c07d83150f5e 0x1bc3da87bd0352 0x6a602d87b10e4e) (w 0x2d1c14481b50699 0x19e435e845b0c6a 0x2a1458584c10a02 0xc4e07d825f0862)) (q (w 0xb7c559896d0f79 0x3ec12f8b8515b2 0x9943d2805b003e 0x1bca18ac06b0d7a) (w 0x27bc24e83150002 0x167c14d8a070c66 0x11bc1e78313122e 0x97c2dc8561078a))) (q (q (w 0x16c00f8739102a 0x1ac13288070f4a 0x7060e087ae8627 0xfa40e08255068d) (w 0x28bc2c886f30306 0x15e42dc803f0002 0x1ce407d881504be 0x131403586bd0f4a)) (q (w 0xd3404b86668383 0x5a04bc0fb00fa 0x8e45a381c50296 0x37c559431583ca) (w 0xd34117809702f2 0x9ac41c81c1062a 0x9a412f85b90d7a 0x1e9439c805b003e))))) (q (q (q (q (w 0x13140358265100e 0x2acc33340978626 0x1ce418a8ad900fa 0x1d44242894a8383) (w 0x129c026835d0fbe 0x44c4d38b97133e 0x640c1877d0222 0xfc00081c90de6)) (q (w 0xcdc2728bdd0382 0x27bc45c80070822 0x281c31985eb0bb6 0x1ce440a87a501f6) (w 0xa6c00f806b04be 0x9a402d85b90b3a 0x1ac04b855b04ca 0x24ec1a740198862))) (q (q (w 0x70411985fd0476 0x70641c881503ca 0x1bcc0c186c50fc9 0x3ec0e0803f0002) (w 0x1ce440a87a51072 0x13a426c84fd17ba 0x7c13484310032 0x1ac04b805b04ca)) (q (w 0x5460a8866e8033 0x2c2c251804d07de 0x10ec3be811102e2 0x176c4f788b90306) (w 0x431986f30bd6 0x1e9407d81c1140e 0x13645ee8739102a 0x285c2cd829b09d2)))) (q (q (q (w 0x97c2dc80190b3e 0x16c132801f04d2 0x201c03580970ab6 0x1bcc2c786bc8033) (w 0x2054218843b122e 0x1ac02d8265003e 0x297c01f40978032 0x199c2f28a1f00fa)) (q (w 0xee409b88971072 0x26ec4fc86790762 0x20542dc80970822 0x1f9439c87a501f6) (w 0x99400f801909e6 0x30da00cc05b00d6 0x1bcc0008a890492 0x640bc8ab30306))) (q (q (w 0x5ea00cc739102a 0xe0bc800311de 0x2a2202dc1ab0dc5 0x60c5924097849e) (w 0x7060c3851f052e 0x4ba0e4c24b136d 0x4be0cc819b032e 0x14a0cdcbbd1071)) (q (w 0xf4c029422f921a 0xa5e2b1805284d7 0x14a189c56500a5 0x22b40294315895e) (w 0xd1e2af80528687 0x14a1a5c3cd00a5 0xf64029434d879e 0xd4e1eb8052869f))))))) (q (q (q (q (q (q (w 0x14a1aac55d00a5 0x15cc029426584ca 0x9a6134805286b7 0x14a133c26700a5) (w 0x26a4029435d92ee 0xd864ce805286bf 0x14a1b7c9d500a5 0x298402943719322)) (q (w 0xe06352805286e7 0x14a1cfc74f00a5 0x233c02943ab8eca 0x91e1238052877b) (w 0x14a1dfc6d300a5 0x2ad402943c194d6 0xf2e59b8052878f 0x14a1e6c9e500a5))) (q (q (w 0x2fa402943cf8e46 0xf4e604805287a3 0x14a1ebc9cd00a5 0x24f402943d9980e) (w 0xfa6635805287bf 0x14a1f6cc3300a5 0x31c402943ef887a 0x100e3ae805287fb)) (q (w 0x14a203cc5700a5 0x31bc029440998a6 0x107e40780528837 0x14a213cc8b00a5) (w 0x178c029443d945a 0x112e4d78052888f 0x14a22ac60700a5 0x2a2c029445b9476)))) (q (q (q (w 0x124e5e7805288f3 0x14a182c30500a5 0x144029449b913e 0x896112805280a3) (w 0x14a257c96b00a5 0x262402944b3931e 0x13664c9805289af 0x14a26dcb4300a5)) (q (w 0x69c02944e39552 0x7360e68052834f 0x14a232c46500a5 0xaf4029410d821a) (w 0x139e47e8052857b 0x14a14cc29900a5 0x13ec02944f18d72 0x13ee2a8805289eb))) (q (q (w 0x14a27fc5d700a5 0x191c02942198432 0x24e04980528a03 0x14a02cc05900a5) (w 0x193c029449f893e 0x141635680528a07 0x14a284c99900a5 0xa3402945138c9a)) (q (w 0xee01d8052851b 0x14a0bbc17700a5 0x26e402945158d76 0x148e48c80528a43) (w 0x14a11ac23500a5 0x6a402942e985d2 0x6600c80528353 0x4a029c34705a9))))) (q (q (q (q (w 0xa4429e452d8496 0xee44ee42918a7e 0x151e0bf87248a73 0x152e480843b1385) (w 0x151e38185470f39 0x2e842a6c25d0f25 0x15560bc80af0aa3 0x5e40b083110a99)) (q (w 0x5745e941618a8e 0xfcc3c9879b0622 0x4d41b4833504ba 0xe740bc87a102c2) (w 0x29a050c0a10a8e 0x5e42aa80a10aa2 0xc4455785468143 0x26c0bc825d0f26))) (q (q (w 0x2e84058409b8142 0x254256413582f2 0x151c12e8793026a 0x1e9204ac0a10136) (w 0x2e9c3cd81470f22 0x151c12e8793012a 0x151c557854c812b 0x151c4ae879a8137)) (q (w 0x28604a80430f42 0x5e408f8ba10621 0x2745d38310823f 0x47c050816d00ea) (w 0x25404d825d0f26 0x117a04ac54702f2 0x16e42a3817911de 0x254000854d012a)))) (q (q (q (w 0x25453286e0812b 0x1e4c501813a812b 0x27618a81d08137 0x90c27781b90c45) (w 0x64417686288143 0x4d62b58584823f 0x160a0aec4970849 0x1d4058416183ca)) (q (w 0x5fc345419184b2 0x40c3af41b98ebe 0x1c340bf87fe8487 0x12a42b583d084bb) (w 0x1e84536836e86d3 0x9ac4d284b106c2 0x25d405543f380c6 0x10963d083b90f4e))) (q (q (w 0x17c3ce8095191e 0xcdc1b3879700ca 0xfcc1e783bd0e8e 0xcd423f8375080e) (w 0xd8423b835d134a 0x89c134826b00c6 0x2c1a02fc7a10962 0x1c0c09b872510fa)) (q (w 0x38404a8b8108ee 0x10c41358063085e 0x17a1b3c3bd0f3a 0xf3c257874717f2) (w 0x9ac03189a514da 0x17e3d0822704d2 0x2a40558ba10329 0x38403e842f005a)))))) (q (q (q (q (q (w 0x1c9404a817102e6 0x10c4251867d109a 0xe641d083cf08ca 0x51c0a58495078e) (w 0x2541b7805f026e 0xe7c23f826b00c6 0x10944ee405f8f3a 0xcd43cb879d072e)) (q (w 0xb421883c11122 0xf1c28a83cf068a 0xd9c1ba814b066e 0x89c02f822508ee) (w 0x9ac03187a1012a 0x12241dc85b080bf 0x25423086970f4e 0x384081879d0e4a))) (q (q (w 0x1e5c2588349085e 0xcbc55283790722 0x4dc112805f0652 0x2e0438183cf08ee) (w 0x26c2055c26b00c6 0x2e6c2f24195862a 0x12c401787970eee 0x17c04a80e1032a)) (q (w 0x18c5c087030862 0x2ac3ce826b0e4a 0x5ac3b64195879e 0x1e5c4d888990eee) (w 0x2ac0ca842f066e 0x8941ba80950e4a 0x25ec28a8477026e 0x1d1a055c06304d6)))) (q (q (q (w 0x11dc03480ab088e 0x2ae1358063044a 0xd243bb864b0961 0x25419b839b02d6) (w 0x25ec2d88aa70f2e 0xefc0a581a50e4a 0x18c34f84fb026e 0xee423f805f04d6)) (q (w 0x1e5c3d080ab0f3a 0x1e8a0cac0950862 0x11fc3d280930afa 0x10c43cb879d0772) (w 0x1eac3d080ab0652 0x6563d38195089e 0x5d40268a5d0135 0x21b407086e102e2))) (q (q (w 0xe4c201840914da 0x1e543a2879f08d6 0x17b444b8645108e 0x1e843ce84a30d12) (w 0x2ac23f8431012a 0x1dda04dc1950e4a 0x14544bd816b184a 0x28ac09b81a502e6)) (q (w 0x1c9404d84fb077e 0x17c1358063032a 0x1e742518689112e 0x2ac23f8431012a) (w 0x3245fc87468137 0x18c04d8509079e 0x174c221419584d6 0x128c1d980870102))))) (q (q (q (q (w 0x22f433e83a9075e 0x1dda040c5fd109a 0x1e7c04085e5093e 0x11fc04a87950e8a) (w 0x1e5c07083370156 0x1b840598375077a 0x17c0d2872501fe 0x14240ca835d06fa)) (q (w 0x1e7404d83cf00c6 0xf94187405f8f4a 0x26e25f8b5e8103 0x24a2055cb6f0fb9) (w 0x2ec204dc09b17ba 0x8040f140b384b6 0x81c0458734832b 0xfc1dc881f048a))) (q (q (w 0x1f841e687570f42 0x12fc1e883d704c6 0x130c26084c5065a 0x209c40881b1165e) (w 0x130425f8a2e83c7 0x208c0f188028403 0x208c0fa8a2e83c7 0x34c3b083d71006)) (q (w 0x131419684e7125e 0x137c01c83330662 0x34e25f84c109c2 0x262c45788d90819) (w 0x198c0de833d105e 0x1d5c236803f0fc2 0x1e841e880e704c6 0xf141eb88031046)))) (q (q (q (w 0x207c273892f04be 0x131425f81e301a6 0x34e0d88b2f0986 0xee435485a70af9) (w 0x8043f0881f067a 0x98c41787571316 0xf1426b80bb8176 0x139c49788031046)) (q (w 0x34c08d84c3097e 0xf1405d41e38362 0x139c49788031046 0x130c25f81e30b7e) (w 0x209c0d880d30236 0x2ec2e080b28177 0xbb418b40b381a6 0x2ce05988108177))) (q (q (w 0x4a069ca3d0ebd 0x1a720d8c0b303ce 0x42c0c784f70166 0x4a0f1c11b0016) (w 0x42c0f181170af6 0x50c059811b0016 0x17042cb8b22822f 0x29b45b141438166)) (q (w 0x123402841e38166 0x7d6059852483cf 0x2242100c0b30669 0x2cc436425b8166) (w 0xc3e059837284c7 0x4a00ac0b30029 0x2cc00740138166 0xc5e0598846801f)))))))) (q (q (q (q (q (q (q (w 0x1af2194c0b312b9 0x2cc590432d8166 0xcce059869e8663 0x302a19ac0b31645) (w 0x2cc5ae43458166 0xdce059897c86cf 0xe9a1bcc0b30811 0x2cc20243918166)) (q (w 0xe66059849a872f 0x25d21d0c0b31709 0x2cc53443a78166 0xefe05989b6877b) (w 0x23520e5c0b30395 0x2cc56b43c18166 0xd060598340878f 0x24a145c0b30515))) (q (q (w 0x2cc06f40938166 0xde059803681bf 0x502066c0b30199 0x2cc11a41418166) (w 0x72605981c8846b 0x14b202ec0b300b9 0x2cc08f43cd8166 0x45607781148167)) (q (w 0x1f1208fc4b508f5 0x3ec00343e598b2 0xc6c1f243f38f8e 0x22fc3948405863a) (w 0x10960c287ca8813 0x50a230c4b50625 0x60c3d686e504a2 0x18c24c4143830a)))) (q (q (q (w 0x132c03e827e88d7 0x125c236c7c704ff 0xc7c18d81430f92 0x9fa23dc7cb0fa2) (w 0x1f1a13fc31f0636 0x1c1c0bf827f00c6 0x11ee3e587d108f6 0x22c62c8b870dc9)) (q (w 0x1f1423d877b0002 0x16ec18e831b0f96 0x13d41cf830e88f7 0x10c43e4826b062a) (w 0x1eb43eb82a710fe 0x1f1c23d85c10b7a 0x1f44383817f04fe 0x2dc40eb427f8f96))) (q (q (w 0x9ac18a844b0a46 0x50c23687d10f92 0xc7c18d87cb04fe 0x22f41f241438fa2) (w 0x804200823483af 0xc541c08a6f07a2 0x19d211ac7d10f92 0x1f1c07d800703ae)) (q (w 0xc6c0a1877b046a 0x18e20a1c729063a 0x14241e780ff17f2 0x112437287c904d6) (w 0x16f43eb85b90862 0xe9c2a941d78f96 0xdbc288850b05ba 0x122c201835d080e))))) (q (q (q (q (w 0x9ac5c081470652 0x75c43f87070f92 0x17043d685bd0b72 0xe7c52d41d78f96) (w 0xdbc1468343065e 0x12c43e4826b044e 0x75e2de85b903ae 0x6f417d83630ef5)) (q (w 0xc6c26a85a9036a 0x1afc2c387d10642 0x19d447186451116 0x1f1c21c840d0cf2) (w 0x1f5c3e582a703ae 0xc6c2e085bd0f5a 0x75e0a187cf063e 0x133c1d884e914cd))) (q (q (w 0x19d445e888b0752 0xc7418d80fb000e 0x1f3c3e381d70642 0x196c26a42358286) (w 0x19d445e888b075e 0x9fe190831d0636 0x8d63e282350e51 0x75c11a80630b75)) (q (w 0x4d6274813483af 0xc8426a84090d31 0x75c3bd81bd0636 0x25820a1c1430f9e) (w 0x1ca20ebc3210636 0x101211ac7ad084a 0xee446042fb9222 0x2bb40ef87c50116)))) (q (q (q (w 0x18ea1b1c7d3063a 0x51c383891505f6 0x1f4c12287cb06c6 0x1eb411a83150286) (w 0x1f243bd87d10e52 0xa8c0ff89e285f7 0x8d418082ff053a 0x1a6c32285dd1136)) (q (w 0x1f3417d87cf03ae 0x1eb412280050e9a 0x163bd81430fa6 0xbee45f88450f95) (w 0x121c3e5818303e1 0xc6c00087290dca 0x1f5a1b1c77b063a 0xee45bd84390c22))) (q (q (w 0x1f2c18f831d0636 0x1f143e3800506c6 0x9f613e81430fa6 0x2fe4187828d0a05) (w 0x75c3e887cf062a 0x1f2c422866512f2 0x1f2424b861104d6 0x50c3e9831d0636)) (q (w 0x1dec00287c504fa 0xc7c18d8164800b 0xd44140804e82cb 0x184403e87ad046a) (w 0x191439480051132 0x1f4c18e88450cd6 0x1f440da831b0286 0x25e450684d50fae)))))) (q (q (q (q (q (w 0x18c3e588450cca 0x1f3c190831d0636 0x75e3e281430fa6 0x1f4c18e831b05f5) (w 0x1ca211ac7c50286 0xebc33288dd07e6 0x1418e889900fa 0x13540da81d70f8a)) (q (w 0xc6c19082350d32 0x2720ebc7d10f9e 0x75c3e880050286 0x50e132806a800b) (w 0x1b943eb80e103b9 0x237421d8439000e 0x21141dc866516f6 0x1e5418f831d0636))) (q (q (w 0x9943e287c7000a 0x1f4c3e580050f2a 0x116c105863883af 0x9ac03189f3062a) (w 0x18e211ac0050f2a 0x143ca82d10a0a 0x1b940c5853884fb 0xc6c1e784650862)) (q (w 0x1e5408d87ad063a 0x1f4c0eb87cb000a 0x75c13e87d08317 0x8d43e8418b8316) (w 0x10f20c5c1d70316 0x116c31c83ed06fa 0x1f3c4f987d1062a 0x25e40c587d7141a)))) (q (q (q (w 0xc7418d88450cca 0x1f2c00287950642 0x75c13580630fa6 0x29dc3bd418b8f8a) (w 0x1843b6808b03af 0x62c18e831b026e 0x46c3d68729030a 0x8d63e580050f2a)) (q (w 0x38403281f103ad 0x61411a837906ba 0x1eb418e831b0e52 0x1f2c00287950236) (w 0x75e3e283ed0316 0x143ca81490731 0x9f60848370846b 0x143ca863912f6))) (q (q (w 0x8d40eb826b00c6 0x59447b877483af 0xa06331818a846b 0x146a168c5271461) (w 0xe4417dc2d117ba 0x3ac0f842d185a2 0xc6c3bd80010dca 0x22c2190c7c5063a)) (q (w 0x99c31c4363862a 0x1b9415f81dd1142 0x1034003843b01c2 0xb443e7837d04fe) (w 0x1f1418f831b06c6 0x1eb40c282810642 0x1f2c00287950236 0x75c3e387290316))))) (q (q (q (q (w 0x1eb2003c2810032 0x143ca811b008a 0x1160b282350872 0x50c3e7827f0f89) (w 0x62c022829b00ba 0x75c3e38165030a 0x46c3d687cb0e52 0x1dea002c0050f2a)) (q (w 0x19d445e800507ca 0x1f1c18e831b02ca 0x163e5872903ae 0x1f2400280070fad) (w 0x1e1ed830e800b 0x1892022c4951361 0xe4202ec07d0392 0x62e033816583da))) (q (q (w 0xf64177800f1195 0x62e0a3818b03af 0x8d63738ad30fb1 0x682133c3b30949) (w 0x9fe0fb81ed068a 0x6045cb884f096d 0x60460682e28303 0x73c44c41818116)) (q (w 0x1d4c44c8ae4839f 0xa0603e8657033e 0x1762168cb47077d 0x199c1448c5d009a) (w 0x1444b86351412 0xc7618a83ca8637 0xc5426d8135052d 0xa1c12f81b500d6)))) (q (q (q (w 0x4d64618863050a 0x33c1a4814b0345 0x1ac1358379085e 0x2bc2067c063100e) (w 0xa5e03182010126 0x1ec04981650729 0xc3a03dc063062a 0xc5400883530a06)) (q (w 0xa5c1a58428861f 0x29fa14bc0630126 0x1ec14b839509fe 0x92c0f44297862a) (w 0x6740f78762863f 0xc7c00c41ef832e 0x94c51c43218002 0x640f98bdd066a))) (q (q (w 0x1fd2190c0010642 0x10ec25340998132 0x25e0c98096866b 0xfc02e80c70721) (w 0xb421a2c07d0116 0x28241a5c07d026e 0x11c421e43538cce 0x239c0b843638b76)) (q (w 0xd24106437d850a 0x56a03dc07b006a 0x1efa0adc23d04f6 0x93c3df420d827a) (w 0xc540348aec84f7 0x1a1a034c1f7087a 0x205a1c0c1490296 0xe5638c873b02fe))))))) (q (q (q (q (q (q (w 0x205c15681830c91 0x11fc218844f1082 0x1cec0c188168733 0x76c0b2821a874f) (w 0x22342c343a98292 0xdce07f8372877f 0x199a1edc1bd0229 0x20221f2cb91109e)) (q (w 0x3fc21443f38752 0x102600285ca880b 0x1742004c0050011 0x142e9440d800a) (w 0x112e0028650884b 0x1722227c0050ca5 0x14648445b800a 0x2f600280bc88db))) (q (q (w 0x17c223dc0050905 0x143904483800a 0x9600280248917 0x4ea221c0050885) (w 0x14010413b800a 0xd6600283588043 0x2da24cc0050c25 0x140fc40b7800a)) (q (w 0x75e0eb84d8800b 0x20e20fcc37b1455 0x9a41a481a300d2 0x10640fc88088693) (w 0xd2416e41f984c6 0x9ac0ae838107da 0x4408581f91012 0x1a1a008c11b00c6)))) (q (q (q (w 0x4600881f987e6 0x20241c083ed05b9 0xfac24a434983f2 0x9ac1c08477134a) (w 0x7e44048269022e 0x4603180110692 0x202408bc38106f1 0x56411240118022)) (q (w 0x1454131819304c2 0x9ac217802d079e 0x10c4583402d80c6 0x19f440b8011079e) (w 0xb437a8531109a 0xb6008811b0f4e 0x213433e8b07102d 0x10c401680e102e2))) (q (q (w 0x1c640a683cf072a 0x4dc008800d0016 0xb40a38808805b 0x97c142402d8e76) (w 0x15ac34483130c6a 0xab41cc84a3029b 0x1cec40b8841074e 0x11fc19981e30dea)) (q (w 0x269421880e10206 0xf3c23e837908ee 0x34016880904d6 0x18c08d87a70022) (w 0x186402681708023 0x191444b85ed0276 0x1bd4251895b0d12 0x40c23f81e30f4e))))) (q (q (q (q (w 0x11dc4d280e10212 0x18c3b5882506f2 0xf3c21883a904d6 0x554251402d830a) (w 0x21342f4867d0222 0x3a456085310bf6 0x21fa09dc185054a 0x4ec37a84650bbe)) (q (w 0xb409b81470e32 0x10c440b80110f7e 0x25ec13e87a7079e 0xb639d806304d6) (w 0x7c401f83cd0609 0x42c131815d066e 0x13643f3873b027a 0x269407083ed06ea))) (q (q (w 0xe0408b868708fa 0x443df8063005a 0x4640483a904d6 0x12a016c5c10195) (w 0x125c284404b8236 0x45e0bd86208197 0x152a05bc4b9016d 0x10ec247413b8306)) (q (w 0x3ec2a78a08827b 0x5760e4814082ab 0x104433c889706a5 0x9ac23b417b81f6) (w 0x9941e984168393 0x104400e800483c7 0x176c4f78113016a 0x3a450386330bd6)))) (q (q (q (w 0x2d400d8482800b 0x9ea00dc04d0226 0xee4082401d84a6 0x24820fcc08b0227) (w 0xdf2112c33d0876 0x92c01f426181d2 0x94e129803e84f7 0x90a130c2ad04c1)) (q (w 0x51c059424381fe 0x61c13ec72f0167 0x144414643058306 0xb641a1826b08aa) (w 0x1ce4071814703aa 0x18c18285c10e5e 0x61c1768183030e 0x9f62df827c860b))) (q (q (w 0x61e0c18305030e 0xb2608d82c90af5 0x22720c3c18704dd 0x312a137c063061e) (w 0xb2462543058cfe 0x61e0c383050b7e 0x45a182c315145d 0x48c5584187830e)) (q (w 0x18c03a81af02da 0xdb419283290247 0x5b603181af007a 0xf419280510245) (w 0xbb436a8599035e 0x1d436a80d902da 0x166435a82ed072e 0xb52028c179030e)))))) (q (q (q (q (q (w 0x9541a080d9865a 0x312a028c2ed00a2 0x48e19d8b2502fe 0x18c54d83f90851) (w 0x29c28a87fe82db 0xf40b6826300f2 0x1e60bc81b90486 0x4a44a080c50161)) (q (w 0x1ffa062c07304c6 0x29c030806506ba 0x972039c07304aa 0x5e4039811d0196) (w 0xc4403c80c5030e 0x5fc0bc8255030e 0x34137821a80e7 0xc44160817f00e6))) (q (q (w 0x5e4028812304aa 0x9c211400d830e 0x34028812302f2 0x17bc1b4872e801b) (w 0x234c44586bf09a2 0xb5412f82830c62 0x1cdc0de84eb03da 0xfc39c873f172a)) (q (w 0xa6c2e0873b165a 0xc44160811b012a 0x48c0bc800d04aa 0x5e42118051030e) (w 0x48a006c0510246 0x36006805105d6 0x29a028c2630195 0x33a039c0af073a)))) (q (q (q (w 0xdb41944079852e 0x34031853b00de 0x18c05f8ab8818b 0x314131800d00de) (w 0x3a062c00d0a76 0x2ac4054407580ea 0xf40628075019f 0x5e4031853b00de)) (q (w 0xf406740c5801a 0x3429d817900c6 0x1d6006806f00ea 0x3a067c9051025) (w 0x1bc0bc803d0322 0xaf4054411d801a 0x4a6037807702f2 0x1ecc11584b30c39))) (q (q (w 0x5b603e84eb037a 0xe0c1d182170a5d 0x2540b680cf052e 0x79c08e820d0252) (w 0x58c08180c50016 0xfc058823b08a6 0x5e401e80a90122 0x34037826300ee)) (q (w 0x1d6006853b00ea 0x2a6006803d0a75 0x1cc1a082f11571 0x36c558836d0402) (w 0x14ec0548103025a 0x34031807500de 0x2fbc571407382f2 0x113412d831700de))))) (q (q (q (q (w 0x3403a853b00e6 0x3fc173407380c6 0x2a652c803e80eb 0x10c20380650255) (w 0x26941b9832901a6 0x51c13581c906ba 0x14ec039817900c6 0x34571800d00de)) (q (w 0x1960da8230801b 0x1ce55c8ad9186d 0x5f426486d50721 0x26b427940b18296) (w 0x11fc19480311436 0x12040b480a70762 0xb64038803d110e 0x5f407d82ed028e))) (q (q (w 0x1e9403981790e72 0x16fc41e84390236 0x2c400b800d118e 0xc655c821b100e) (w 0xc437981830e71 0x5f433f8c368063 0x1842018cab90062 0x19741bb407180c6)) (q (w 0x108c61b40738812 0x1f92053c5c10326 0xc4403826b03f2 0x20e439c80b180c6) (w 0x10c44740c5814e 0x10c403e85670092 0x1f941dc878d020a 0xcc413583d10ad6)))) (q (q (q (w 0x31401f806b100e 0x18c39c803109fe 0x66c41c84b1107a 0x2ee2024c071014e) (w 0xfc5d48a2b0662 0x2c410d8103159a 0x20e439c806b00f2 0x9ac024806316d6)) (q (w 0x25c01f4049900e 0x9dc13a815680e3 0xe2c14481d30572 0x230c2fc85f501f6) (w 0x20e2053ca090bf6 0x30da058c3bb088a 0x51c16c8169041e 0x122438b818f05da))) (q (q (w 0x82062c47f100e 0x16c405380b10c6e 0x97c1aa8477026e 0x435a871700d6) (w 0x43c17a80311042 0x1ce408d87a501f6 0x16fc2cf80c5100e 0x1fdc21c883d0582)) (q (w 0x20f404b84310092 0x2c602487f70872 0x36e0c98491186d 0xf1423b85b90002) (w 0x2824207807d026e 0x19f444b88e30cce 0xc405884a30d12 0x1e9402487f701f6))))))))) (q (q (q (q (q (q (q (q (w 0x31440387390236 0x36e2dc80da8163 0x12545a881b10991 0x1f405880db134a) (w 0xf241f083c5026e 0x1d9c02680090cda 0x30420886670046 0x201c34488971412)) (q (w 0x128c33e88e3081e 0x1e9407d80c50062 0x1243fb87390236 0x6f41c6806a81b7) (w 0x36c01f85e5067e 0x195433683c90646 0x8c060845b0012 0x28242078411009a))) (q (q (w 0x225c31a88e30cce 0x1d9c25186890cfa 0x1243fb80fb0062 0x31439c811b0f4a) (w 0x269409b80a68013 0x8412f83550c6e 0x1c5c24a838500d6 0xc441080010d6a)) (q (w 0x43c08d87a505ea 0x100406288070e72 0x20f42df82c10b3e 0x10c402487f70872) (w 0x20f404b80b10012 0x1243fb80090872 0x8e27f810a8013 0x1bcc22486111079)))) (q (q (q (w 0x220c5d240498012 0x2dac12f8839050a 0x20f4156803100d6 0x46c3d280090de6) (w 0x1e943fb80ef012f 0x1f9402480090de6 0x17045ea40a78236 0x25c07080ca8163)) (q (w 0x184405387e50092 0x25c0708078814f 0x2c441c83b902be 0xc441e845d055a) (w 0x24379811b0f4a 0x184405387e50092 0x128c0a682108093 0x29e2d3895e812f))) (q (q (w 0x234c45c86bf0eea 0x1fdc07782850c66 0x2437982ad0062 0x1ac12f811b0f4a) (w 0x12424b80090cc2 0x2400c883c8013 0x24b2004c8070092 0x70402d40498366)) (q (w 0x306126803e8163 0xfa062cad9007d 0x2c437640db83ca 0x6449f83fc8163) (w 0x3fe1328b3908e2 0x18c549846b0dde 0x198404e831e8217 0xdac1ee8c55007e))))) (q (q (q (q (w 0x2c436d86e70dda 0x18c08584871526 0xb640f68018821f 0x43a08ec14705de) (w 0x16e4161859f06b6 0x1bbc08e86710912 0x2a4c235810b0862 0x262087c6ed00c6)) (q (w 0xf74159828f062a 0xfc62a808b0032 0x12240878ad905d6 0x1bb4377811d0ce2) (w 0x121c05886db0dce 0x2a4c235810b0dc2 0x52c0d740b180c6 0x1260248b390292))) (q (q (w 0x7c3ab80ff08d5 0x2c40318a930876 0xa6c1fb81d88217 0x2ce41e98137028e) (w 0x46c13280490f6a 0x21341a9410f8e62 0x26d40c0863b007e 0xacc04c4129854a)) (q (w 0xbac01f83630116 0x4a43da8ad9132a 0x474387801903da 0x16e4625810f0f3a) (w 0x2c439880eb0fba 0x2a4c235810b0fde 0x147c625409980c6 0x26429d80b1822e)))) (q (q (q (w 0x97c16740998216 0x42e0de8cb50512 0x70a087c5e5007d 0x24044d3803f026e) (w 0x4a419e88e08253 0x4ae3f5873f106e 0xfa2096c25f0009 0x284c4c1856b078a)) (q (w 0x99443086790d92 0x179c52a414d856e 0xfc16f8345116a 0x75c0a381f309c6) (w 0x128c1db85e108da 0x213431d867d066a 0x1f0c3b9882d0252 0x1cfc07587eb0236))) (q (q (w 0x26441e80630ffa 0x169c51f415788d6 0x1c2c0a38adb046e 0x994235809910fe) (w 0x18c08d87b1056e 0x16a4108415f82ae 0x5a615b8873147e 0x16401f814705a1)) (q (w 0x2640b4804b0352 0x57c0ab846b0236 0x5b604c81688097 0x55c0af804b0f7a) (w 0x534398404b8236 0x1ed440d80630fde 0x46c29d811b0096 0x53618a8ac48097)))))) (q (q (q (q (q (w 0x25c33e83c505c9 0xd4c01f40978946 0x6e111801a82af 0xcdc12f89df0605) (w 0x3bc18a814d0796 0x213c1a940ef855a 0x5b400f414d809e 0x117a0afc7ab00c6)) (q (w 0x1b1401f416d851e 0xc540b687a7013a 0x740a0416d8f2e 0x19a403e803f0772) (w 0x1e8c19e82250c36 0x1c943cb815f02da 0x18c025801f090e 0x7602587a50132))) (q (q (w 0xc7443f87730259 0x5a4095412d81de 0x7c04c840b025a 0x740258063090e) (w 0xc0c0da8214825b 0x17ec46188dd0512 0xc743f5812904be 0x121c00f809901de)) (q (w 0x3be00e804b00c6 0x186c094c2d1007d 0x1640d487bb028e 0x6d446181148283) (w 0x9441a982330bf6 0x88c38a415f83e6 0x213412f867d01c6 0x22c480813d0c0a)))) (q (q (q (w 0x2e941d6416d803e 0x1f442689210cfa 0xfc066835302be 0x7c156814102da) (w 0x6c33340cd80c6 0x18cc2f585db1172 0xab462283db163a 0x25a200dc7e30ea2)) (q (w 0x57c2fd87e710c6 0x1f8c00d803f06a6 0x4ac15680cd0f5e 0x7c04c812d01de) (w 0x12c031846b090e 0x29c251401b803a 0xc0c471867d0d7e 0x6c39f8b951166))) (q (q (w 0x12c031801f0132 0xfc40a8401b803a 0x1afc088849d12be 0x18cc46985eb13de) (w 0x9844d98285009a 0xab404b806b04be 0x121c00f8099107a 0x6c00e804b00c6)) (q (w 0xe8200dc01b0e72 0x43a00ecbdd05de 0x1334409409786a6 0x4d42c48115027e) (w 0xab443188c311ba 0x29c2fd8096814f 0x1e7440d87310fba 0x7c04c84870036))))) (q (q (q (q (w 0x45a00dc0630096 0x11ac29d804b8166 0x47a00dc01b0b72 0xfa406489370a22) (w 0xa5408686dd06be 0x1414132801b07a6 0x128c47b818c814f 0xa6c18e88730de2)) (q (w 0x1be404c8265014e 0x1bb437380630dd2 0x25a064c01b0356 0x1b8450188731346) (w 0x1ba437c80990192 0x1bb437386db00c6 0x6c371846b0356 0x121c14d80a68193))) (q (q (w 0x62c0e640a780c6 0x121c053887f0db2 0x26423586ed0192 0x29e00d86e300c6) (w 0x1b6204ec09d007d 0x213433e82230166 0x46c37086f9012e 0x1bb4243804b0db6)) (q (w 0x18c37485b908d6 0x1b9c00d80a70236 0x6c379404b8036 0x21fc385401b8096) (w 0xd2c01f404b8536 0x269c0ba8901014f 0x18c3ab40c981d6 0xf4c0a3804a819b)))) (q (q (q (w 0x1fbc06680491672 0x7c132809908d6 0x12603187b100c6 0x12e40f80630135) (w 0x312a04dc34d09e1 0x310c00a8281044a 0x12c00c8505001e 0x3fc024846b0036)) (q (w 0x39a00ac01b08d6 0xcb41c880190186 0x5ea025c01b17ba 0x11aa061c03f067a) (w 0x29f438140cd8096 0x1e5c064811d109a 0xfa073c01b0132 0xa940c080eb809e))) (q (q (w 0x47442681a90c76 0x32600c81ed0192 0x1c2412f81471671 0x1ebc152887f000a) (w 0x33407380c90ea2 0x264024801508d6 0x3243ce40058036 0x11ac06680050fba)) (q (w 0x1600d8049002a 0x1400d8b950031 0x1364238893e802b 0x2c9400c8b6d07fa) (w 0x126002801b08d6 0x2c9c00c81271649 0x1c9c45989e70762 0x12400f87250e62))))))) (q (q (q (q (q (q (w 0x54002801b00c6 0xd8c2d140058a76 0x6418a804b03da 0x5600d85b908d6) (w 0x97c0a2829b06f9 0x4dc23882d514e2 0x1e4407382eb03da 0x6c00c85b90096)) (q (w 0x18c08d801f090e 0xfea024c46b000a 0xec459383b908c6 0x12439588b31376) (w 0x7c00d80990032 0x5408d8063090e 0x186c0614049800a 0x1e7439888130fba))) (q (q (w 0x7c04c80150092 0x12603180050236 0x2c2025c24903d1 0x124002801b0382) (w 0x12608d804a800b 0x334132832707f9 0x6400d404b88d6 0x19e444b80968033)) (q (w 0x1b8424380b18822 0x1bc419e80190096 0x16c37386db002a 0x1403186e90132) (w 0x1bc419e80b08033 0x1b6c0e08487002a 0x6408d86e10dce 0x1ba400d80990dda)))) (q (q (q (w 0x5d2002c063000a 0x13a00ac1f300ba 0x58200ac015109e 0x65c1164019849a) (w 0xa2c59e401b8332 0x1362025c063001e 0x6940d0835f08de 0x16c4cb81cc80b7)) (q (w 0x18c1328273166a 0x16e23580050002 0x418a83c30095 0x4c40ae404b800a) (w 0x244047834280bb 0x14000809982ba 0x1aa025c04b00d6 0xd0c59c40b18132))) (q (q (w 0x31c12580911302 0x1400081e50aea 0x16c22f80c388d6 0x16416f83e4818f) (w 0x57402e82d500fa 0x1400081f30132 0x16c00f80c708d6 0x1400080b100c6)) (q (w 0x218c45c81ba80bb 0x4027863f0c86 0x16c00f8439000a 0x1cfc228873900c6) (w 0x13e02d805d0e4e 0x17fc55d80150161 0x1ed439887dd0f3a 0x11ac0028001009e))))) (q (q (q (q (w 0xc84002401580b6 0x5602d80150096 0x406189330c19 0x30c6258015000a) (w 0x93c0c980de802b 0x5400280010b72 0x12ac21286908003 0x12e425d853c800b)) (q (w 0xecc24284a4802b 0x13e22184988097 0x16e02582af0baa 0x27c202ec1350c7d) (w 0x1262031c4b90976 0x12c4fd844f0882 0x22c12280248133 0x68c0d28226804b))) (q (q (w 0x30e07b81748163 0x31e0cb82050ed5 0x1754225847b04cd 0xfa064c2e1035a) (w 0x42406a406580ca 0x5bc1cd40cd8002 0x68a06fc4390772 0x39e00082cb0f16)) (q (w 0x632077c0010225 0x11fc27a40f781f6 0x3fe5d28b750862 0x1ca048c091007d) (w 0x2c241d7838700aa 0x149c145405581f2 0xc5426d81f50d66 0x30a039c4fd0b7a)))) (q (q (q (w 0x1b7c0ba4087810e 0x19f44888689112e 0xf3c07340c38002 0x16c44f6847f0862) (w 0xdd462c410984d6 0x43e0008684821b 0xc62049c4590125 0xc440a411182f2)) (q (w 0x2600488148063 0xbd416080030ddd 0x67400240038222 0x4460008b6a800b) (w 0xa24143826d0915 0x13602681bd010a 0x225c31a817102ea 0x14617c80508227))) (q (q (w 0x2dd419e80630b99 0x18e21b84330772 0x47600083d50809 0x47e33c863507b5) (w 0x10b2093c29f0ba9 0x4217412b8002 0x4c600085ba825b 0x11d209fc00108f9)) (q (w 0x44d241418002 0x5460008360828b 0x2a920aec0010cc5 0x4515415f8002) (w 0x5b60008b4c82c3 0x29320b7c00117f1 0x45e1417b8002 0x606000844682fb)))))) (q (q (q (q (q (w 0x3520c3c00108a9 0x43c540d58002 0x6460008ab0831f 0x2fba0cdc00106d9) (w 0x44b9419d8002 0x696000841c8347 0x18420d4c00104f1 0x40d341ab8002)) (q (w 0x6b60008292834f 0x4120d7c0010519 0x405f41058002 0x1160008044817f) (w 0xfa000c0010391 0x71401f41b183e6 0x6e6119803e8367 0xfa0ddc239007d))) (q (q (w 0x884517408f811e 0x70e11082468383 0x2b7a0e2c909007d 0x28dc01f41c98442) (w 0x7665ad803e83a7 0xfa0f2cb35007d 0x29dc01f41e79132 0x7ce1b3803e83d3)) (q (w 0x1b3a0fac3ef007d 0x260401f41f98442 0x83e4f4803e840b 0xfa0d2c2210349) (w 0xf1c01f42159442 0x27e04f803e842f 0xfa0d4c2210351 0x183401f42238556)))) (q (q (q (w 0x8ce24f803e8463 0xfa0e8c1d1007d 0x6401f402f805e 0x8de17d803e8033) (w 0xfa00ec01d007d 0x88418241cf839e 0x126024803e8443 0xfa0a6c14d007d)) (q (w 0x3446340038006 0xfc04080bc807f 0x238c45c8ba50942 0x162435f86c71222) (w 0x13ac259408189d6 0xcdc070812c817b 0x234c424828712c2 0xd642524239837a))) (q (q (w 0x92621980b6848f 0x136a125ca9d0879 0x702126c1b509d2 0x4ca0e0c315038e) (w 0xf1409f41c7858a 0x94628e8290849f 0x3fa08ec4530239 0x12c027425b9172)) (q (w 0x7440628bdc8097 0x1bc0908536809f 0x4a41fa81470476 0x1ed43dd805909d6) (w 0x6c402787bf0f86 0x9762e18130809f 0x16c2027c04f05ea 0x1bc090801f01f6))))) (q (q (q (q (w 0xee409b814703ea 0x1c9c3da8129039e 0x1643d787930f7e 0x4a4048823280b3) (w 0xbfc63b801e84c3 0x251c11d8cab03ea 0x98409b8205028e 0xa840d887970e56)) (q (w 0x13c0d5813100b2 0x9b6150826084cf 0x14fc00a82090191 0x3ac17f862b03de) (w 0x19144bc867d0d56 0x19944888433086e 0xee442285390cd6 0xb7c0294015867a))) (q (q (w 0x147429986ff02be 0x7440d881c514e2 0xffc65340538476 0x14c1ba80150e6e) (w 0x8ec0e884a90772 0x1cec63b8228802b 0x7c16380150f4e 0x8ec013830903ea)) (q (w 0x4dc10281470292 0xa840d8826704da 0x13c0d5813100b2 0x1bc0a38260802b) (w 0x6ac09882a1002a 0x3c1844015809e 0x136420f82230426 0x5409882a107b2)))) (q (q (q (w 0x60c00140158362 0x11fc0ce40038b7e 0x37c4fc404f86ea 0x1ce441e84f30872) (w 0x1e9441c88150fca 0x36c1c84053803e 0x13fc0d7847880b3 0x1f403240c984d6)) (q (w 0x27ac1cf818e80cb 0x36e1e8826b0192 0x51402282ef0659 0x422022c26b05b2) (w 0x1f9439c80e90772 0xd0c23286f3102a 0x26c02281370296 0x17c27f822701b6))) (q (q (w 0x16400a84b10022 0x199c032828881bf 0x19631a889701f6 0xb7c11d82ff0f79) (w 0x19612f864500ca 0x21142098375049d 0xb64032866b0cf2 0x155c0a0406581f6)) (q (w 0x17f41e2847f117a 0x4dc50481550b62 0x19a4379807100ca 0x1ac27983b901f6) (w 0x20e440a87e50e72 0x37c00f80530f4a 0xc2029c01500b2 0x540a18053002a)))))))) (q (q (q (q (q (q (w 0x20dc23387ea802b 0x180447a84390e7e 0x94c1114031803e 0x6419682d505ba) (w 0x136200cc059002a 0xbcc16a40538362 0x8140608065865a 0x46c0d883c100a6)) (q (w 0x5600c80150286 0x6600a81b1100d 0x5426489950395 0x76200cc25d0032) (w 0x1245ee405392ca 0x6400a825d00a6 0x2e2200cc015100e 0x79a017cbc7005e))) (q (q (w 0xe60c8812b0072 0x114c4f680e90dd5 0xe418440498862 0xbe0e8802f05ce) (w 0xbc0058061039d 0x23c184400b8092 0x8540ed834702f6 0xbe0e881b10252)) (q (w 0x2c4c01781370015 0x2e00c80150f36 0x1f6c017c0631749 0x22f433e8809100a) (w 0x55c2fe884d1276 0x543cd800b003e 0x5c405381748017 0x1cbc00588068093)))) (q (q (q (w 0xc571400b802a 0x8c40058019002a 0xe2001c0150ffe 0xb9c023875b1416) (w 0x26407080f1084a 0x213445c8049010e 0x53431d8643003e 0x20043d982a701d6)) (q (w 0x1e6c3ed880d0eb2 0x5400182170e5e 0xc00a815d0ffe 0x2445c482328017) (w 0x1bc05481e903b2 0x540d882170016 0x3dc3dd40038006 0x2e3e187930f5e))) (q (q (w 0xe0018015100d 0xfa44f589bd046d 0x170c107847901a2 0x136409881d7097a) (w 0xc08d80150362 0x66001801500ce 0x5cc17f807d0159 0x191444b872f0f66)) (q (w 0xb7c5b08b750d12 0x8541ec81d7026e 0x9940d3811b0362 0x54403815d013e) (w 0x543ff80030032 0x7945c4801c8033 0x3429d806f02ee 0xc08d82650032))))) (q (q (q (q (w 0x21c17b4003802a 0x3ec31a8c5d0636 0x5240a5865e802b 0x7610a806a8033) (w 0x6e40d9806d033d 0xb6410981db0006 0x7600e832d00b2 0xbf201cc30703e5)) (q (w 0x11840c040478d06 0x2440dd4049869e 0xe406c40538366 0x16412e8131018a) (w 0xc542a481d28073 0x18600181310a02 0x184031c205100d 0xe4129801d00b2))) (q (q (w 0x19413d80628073 0x27401c81ab1196 0x7602c801d0006 0x24ec31d85410451) (w 0x72030c5fd109a 0x574001805900a6 0xee41b240038072 0x16fc2118c42803b)) (q (w 0x14e08584128073 0x22fc45c86ab005d 0x6640638748805f 0xd441c4844280b3) (w 0xefa031cb030d8a 0x19608a843f055a 0xdd423f819d0e05 0x19ac5888b750912)))) (q (q (q (w 0x1dc417e40678d12 0x12c11e824100b6 0x1b631d867d00b7 0x1c62f288df0319) (w 0x15605c833d00a9 0x12e425d8a191049 0x46c0d187b480fb 0x5e42118122810f)) (q (w 0x9541f38c4a811f 0x5e404786b50176 0xbbc16d40918b7e 0x16fc047409983da) (w 0x10ec4dd409d84fa 0x311420a86e6813f 0x2a619e8052814f 0x8e18a8023052d))) (q (q (w 0x19e444b80151745 0x7240da83370822 0xc18a8b950a42 0x1ec0114015803e) (w 0x3a40de81248047 0x1c9c3c987af0f76 0x2e5c6228af4815b 0x2b605686e28173)) (q (w 0x234c0b5808b014d 0x228c122863b10be 0x5cc09b81cc814f 0x2ee0d380030116) (w 0x1ebc371842b0275 0x21fc24140c18f6a 0x1b9c0558235016a 0x31fc42685e90ea2)))))) (q (q (q (q (q (w 0x18fc03f80850116 0x914451885f0c76 0x2134036407f890e 0x1dac3d3866710be) (w 0x205c3f386f5104a 0x121c00f807f043a 0x24ec128822e80ff 0x65c0ef81ff04ea)) (q (w 0x274c49c88b50bfa 0x914263808b0bca 0xa943cb40858006 0x2145bc40ab8dce) (w 0xc060807f0156 0x8c243801f172a 0x2162bc815d0a76 0x14ec00f807f0181))) (q (q (w 0x25c09a85fa80ff 0x2e543c987af0f86 0xc54147800e816b 0x2a4c00a807f0183) (w 0xc29d80851406 0x1fe0118487172a 0x91442081350f4d 0x22c2f2885f0bf6)) (q (w 0x17445140858006 0x2143f387970fd6 0x1765ca8003016a 0x31344a1806715f9) (w 0x228c322808b11a2 0x1b9c05c8796810b 0x228c31d884d010a 0x3fc3974085814e)))) (q (q (q (w 0x22e4042872b0e62 0x1fc05688a30c86 0x216008853b0006 0x4843d981470001) (w 0x1ebc3718b0308fe 0xc39387b50f26 0x19f407f40018022 0x274c426894315fa)) (q (w 0x2afa053c0030bca 0x165413580cb01de 0x22c12280a701c2 0x2d605580110006) (w 0x2e636d82a50e49 0x1fc0428001016a 0x175402540018a76 0x2ab464b867d03fa))) (q (q (w 0xa7c07481bd109a 0x1eec05686190552 0x1e4c3d786e3162e 0x1c9c3a487b70f6a) (w 0x207402d40858a76 0x49457e81bd0de2 0x19f431d808b10be 0x1b82056c5e5109a)) (q (w 0x2b43cf879d00b6 0x187c31d867d0036 0x217c2f285fd109a 0x21fc36c405b8116) (w 0x32c1bc8431028e 0x38407486ed0dd6 0x2b402f8594815b 0x1ada056c00300b6))))) (q (q (q (w 0x16a434886a3129e 0x1b2431d82fd0ee2 0x44c46982410d36 0x1f8c07482871556) (w 0x1f743738797188a 0xc05687df0ea2 0x234c03640ad8a6a 0x89a05ac8d7050e)) (q (w 0x9ac12f82390952 0x1b4469872f0506 0xc0de87330e3e 0x12c0418424818b) (w 0x190c43788b90456 0x3b406283010c76 0x1cdc0de80b501ca 0x1b6c39587310e4a))) (w 0xc056871f0e66 0x97 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8855495619503403221144),(1,46),(2,54427033616390),(3,74962071826273027374088338),(4,1917121),(5,6937198172228675830880256253231135),(6,1761313),(7,1409159),(8,16107888752),(9,1409163),(10,41210834807582232968132169246819221526),(11,128652659474566),(12,1035948321221427302),(13,166029410197518),(14,299615645461932311583203311630),(15,14362787926),(16,15052993577442018517068),(17,1058472920454971544),(18,8782563163056112158200479070027807),(19,17248256028),(20,65588690335122859691311184),(21,279803768576604373966018437152),(22,141303419117632),(23,1062277077235704667420574212128),(24,103372308198056928628973650),(25,1080993118353334442),(27,136905372786860),(28,136902150979662),(29,136904634458325),(31,704545),(32,17248731222),(34,70730241089750571634999450),(35,215421214094086426219935694879),(36,136354140143763),(37,596756620103100824073458352160),(38,767553956226144381473485144079),(39,120407060095051),(40,72846451587902578569191574),(41,59489890163013391590610494728813535254),(42,6774579849564802025256273381089294),(44,1360219041746509859),(45,38218996653721846576023560880373620758),(46,41210936229538909475500667515590410262),(47,120410953138230),(48,710650125183237498568891039776),(49,4549505844747412921712925267519395789426311182),(50,4464634531226933575705),(51,8762543221525022813224502368141326),(52,131957167808651),(53,1917106),(54,68457270264067778926187052390984974361),(55,12886179873),(56,2454426607009606124568040807063574),(57,1121528814138876122),(58,126458266853523),(60,15503909014),(61,129208120172679),(62,1657456611046203439),(63,1058472918911467672),(64,2454451367624149537027498485153826),(66,8486367065100608077871),(67,1117019163707097152),(70,9482572284033613176921),(71,140750441644065),(72,136902149939231),(73,1117021915708072150),(74,12214255649),(75,86441406191729420733243414),(76,1058443780578058394),(77,136904366055637),(78,136902149939230),(79,29319661219450038192906262),(80,4169428075403597389838),(81,792352958149339777467081490464),(82,108202698242195238399959087),(83,39050737862759970837572795516951191574),(84,7261949482789720653150694150627350),(85,819738700300165177),(88,986406525693149318),(89,140752186777757),(90,1115169302612341434866800170630143241204473878),(91,4132543599405718667321),(92,819738699427684382),(93,157242443956255),(94,127243907135468945453539366),(95,1058466873409642653),(96,132506923622535),(97,874050957662197947152369704974),(100,1117016967100424330),(101,120411020517526),(102,8486470648441726771297),(103,126456722931745),(105,864771402066083873),(106,1035928528602734689),(107,1080949679992610877),(109,1117021365616730327),(113,120409476710557),(115,70730499366689452076449926),(119,542281209981927381692559122446),(130,542281209391555010140188172302),(131,968374535333167168),(134,12323339315397743992863),(135,1058466873409683661),(136,1974465),(137,130870020250286612505944086),(139,10470228001),(140,614090803521047506708350033967),(141,1581239),(142,1121516718168154259),(143,103669853607938883508887577),(144,864776896872423488),(146,195611453197918226425913270294),(147,1012665177384107977171185975321),(150,118211594469526),(151,247723820377620494),(152,256),(156,132506923147421),(158,31133418915283602346598425),(159,120410617757850),(161,1917111),(168,124259512524954),(169,195611453197918226425913270297),(172,995408228329308296),(173,19442231328228242143259605249863049250),(174,2040049),(176,120410617757835),(177,136352327729185),(178,1925291),(179,8117436690524915581076),(180,36573585108057432514625561),(181,100059182391311),(182,1117020816129319062),(183,129207314825355),(190,8634098664021563957402),(195,8855495621703097540762),(196,12885540897),(197,12282208411),(202,163834547757066),(205,118210990121095),(208,94018043199622),(210,1035946124077326383),(211,1499214),(212,128657558495279),(213,2040001),(214,4462672361673624434188937089769486),(219,86743637538542289527496718),(223,113643491624268673533354039),(224,74962256311735307656568879),(225,126456186724399),(227,614083548564177273733248106632),(228,8523413684433464639535),(229,14631141532),(230,1499290),(234,129205234016395),(235,12282314909),(238,1121496924475826326),(241,12617973943),(248,23879015370789649801011222),(252,1035929081647349807),(256,14228750536),(257,31435871731116696058249230),(259,255041945181199821217651351566),(261,129207784661131),(262,131954281152545),(264,36574286124867380379582496),(268,12282339469),(269,1917075),(270,131948911910927),(272,1058473471284527151),(274,255044967754003262176997089294),(275,124259512541362),(276,96722920871102612439957536),(289,968358042658750560),(291,32156202863227121072993496880998664564072807374874),(292,33853797202363193859080249),(293,8671010170416856907914),(294,129208119271463),(299,299615645461932311582196629529),(301,1062223586179400875661048012832),(302,16644964544),(305,119311441690777),(306,1499315),(308,1466515),(309,14698602707),(312,16174817437),(319,8670798477591716356242),(325,1409191),(327,132506923581613),(331,129208120172694),(332,13356163207),(336,1157554312287314059),(349,326709289516591376554363347601991036821526),(355,17248862304),(356,1116998822071083160),(358,1786028),(363,12953460790),(369,2398324455051618361358),(372,16644849811),(379,1116998272918601785),(385,12618009843414642122777),(388,1080993112984207494),(390,100949475365906288218857486),(393,16376283314),(394,15772475619),(406,1466540),(412,3579060206902842753046),(417,12013617286),(424,279803768244540444497489870862),(427,127008760848519),(437,136905372631213),(439,136354610184402),(440,12282282134),(444,120410952908950),(447,26297162157928486757777430),(453,26296202859679909463449626),(455,15200626076826045120544),(458,131951865233441),(459,2031788),(466,128646014820367),(469,15168348338),(470,1080990361923018823),(474,13097638680886774136866),(478,16174973137),(487,120411020517511),(489,12349530247),(491,16376414391),(495,12349530278),(498,299607786041985620508739362830),(500,16376283319),(502,120410953048203),(510,129205234229421),(513,128107803238554),(517,1116992773347090489),(518,1823976541990764550),(525,141302412288183),(527,1157554311548821651),(528,8855473083357954695207),(529,140750441783456),(530,1841990940500246534),(531,15168397459),(546,132504104665241),(552,1116998272918429726),(555,1589834994254544928),(562,1121516718168154247),(566,1824012831176761416),(572,136349240868998),(579,117659959230487),(585,16644849847),(588,123323420558933362301591584),(597,2900067),(600,15705358563),(606,119857237680263),(613,26297162157928485549760526),(620,12282314906),(622,255041945144283810672975011862),(625,12617965722),(633,128658296201287),(634,1058466873409732823),(636,297137347494716231541116469282),(639,15168364691),(642,129207314604171),(643,136355080093896),(646,136902151110809),(647,129199260655659),(649,118211795427478),(650,120410952818823),(652,1085496717980573866),(657,129208120131762),(661,126454038577185),(669,12886147105),(673,8855495625552462184620),(674,96722920708922994317451296),(683,12323339334091253866566),(696,106115221528736),(702,36574175471427285001371728),(730,132504104698016),(743,136355549880529),(746,15089887040847405711394),(749,3514655),(750,3547439),(754,10551893420373096783894),(761,85768417288270),(762,3416349),(763,1080949679992873053),(767,1116998272918749241),(779,3350827),(781,255042247670909137507758366745),(783,3481903),(794,3547447),(811,80273610948638),(819,10551929453568162258958),(823,378348000310943754),(838,1116972981198831736),(858,136902150955161),(866,279803768576604364068803043350),(931,819735405792378934),(933,864771402066083904),(937,80273610948686),(943,80273610948704),(952,15089887047995372142626),(954,12987052816778924843040),(963,436897546729029661),(968,129205569691802),(1039,15436447846),(1060,3383655),(1062,3383583),(1065,240186664156269352916145717279),(1067,1117019159009239136),(1068,19647258394225192691089440),(1070,2941215),(1071,19647110820264355939139598),(1073,3449209),(1081,4464530948985931104288),(1087,436897546729095197),(1093,3481959),(1099,3547423),(1105,11806425149669892284448),(1113,126449676247070),(1114,19647258394216945615552526),(1118,3481935),(1121,3449143),(1124,136352395403384),(1125,10537361542),(1129,3383607),(1134,3449175),(1137,3383639),(1139,2547999),(1141,120409476645021),(1146,1117010367546597430),(1152,86441406191725022686732313),(1159,19647258394225192422604814),(1160,3383631),(1162,11806425149669288181789),(1168,26599578080260235488075790),(1176,14508844000472858901004302),(1180,14508844018487257410486286),(1181,3481969),(1185,1035947773276839975),(1187,120406926213198),(1191,13872496542762679066649),(1192,1117021363333701687),(1193,19647258394225192691040270),(1200,13208332681418425950255),(1212,3449191),(1226,106114483306650),(1231,12986944727638752886809),(1237,1035945574924869696),(1242,1441187618644819997),(1257,23878056036510077672480790),(1269,16645005524),(1271,3514711),(1277,12987052816778052313120),(1278,127008761258150),(1284,10551929453568162258970),(1287,116010826260627),(1312,132504104575136),(1316,279807093454708262015361998880),(1323,122105197422654854925770786),(1353,136353804386393),(1372,15705047073),(1379,571996609764109550677863374870),(1398,1080993118353178778),(1399,127008760782983),(1406,1035927976296177703),(1411,1585320401054203933),(1412,12322888959833724805134),(1418,26296202859679909463449614),(1419,105557411618831),(1426,1409054),(1427,131947905556510),(1456,14631010397),(1466,12987016787981905813536),(1481,129207784521867),(1482,15772475422),(1486,1080963972637270070),(1487,10551893420373029634070),(1491,869296444452053046),(1518,1859756),(1528,12953559070),(1529,1153027619828269086),(1569,1409102),(1570,1035927975088218151),(1573,1409120),(1578,279803768724178316658479456278),(1581,100949106358957323512569887),(1582,11437373169657520111647),(1599,6442835983),(1601,11806425149670160719904),(1609,11143175519600959127590),(1611,14206428078128464511811598),(1626,108202661326189092844003375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x102a02fc05f0f35 0x14ec000804b02ba 0x6001807f010a 0x11c34485af133d) (w 0x1e5c62287e30226 0xc02d87dd0dce 0x1cdc0de80b4808f 0x1b6c39587310e4a)) (q (w 0xc023871f0e66 0xa9405486f0808f 0x25e446e88c30006 0x1b8409e87a28097) (w 0x17942fd804b0f3a 0x11c05580b90006 0x214000801f090e 0x603f80030a76))) (q (q (w 0x27ac0198519006d 0x283c1ef81e304fe 0x148c1eb841b0756 0xce1328131062a) (w 0x1d2c01bc2990259 0x1ecc282826b020e 0x69c11287b1034a 0x1b8c58b87bb0006)) (q (w 0xcc00187270f6a 0x1b2023c53b0002 0x62c38786d90e22 0xbf418082df09c6) (w 0x6c426863b136a 0x22c05d85fd0c3e 0xa00dc003034e 0xa6c00d404b8386)))) (q (q (q (w 0x190a00dc0330096 0xc451872f04b6 0x354066803680b7 0x16f4397873f04d6) (w 0x69c02d873b0262 0x1cfa01bc7310066 0xac0b4873b02ba 0xae00181a70876)) (q (w 0x1b6c01580370e59 0xa6c0e1402b8e62 0x14ec023801b0056 0x600080330006) (w 0x97c171401b8f7a 0x22c3d2806b0de6 0x6c00080030fca 0x6c00087388037))) (q (q (w 0x1622000c0010286 0x18d435f8287049a 0xcdc181867911c6 0x6e21d8315158e) (w 0xae18a816515d9 0xc5403481650495 0x11e04580ee806f 0xc39b87e31026)) (q (w 0x2104362881a80b7 0x1b1437a406d8fd6 0x248203fc6e70dda 0xab419b801b18fe) (w 0xc545ca8003158e 0x1e9c362879c8037 0x1b403f801b0f2e 0x8c00f84871526))))) (q (q (q (q (w 0xc0d58b950222 0x1b9a00dc0010236 0x2011c6ed008e 0x8fc093406d8356) (w 0x54c031812f0142 0xc1dc808b014e 0x13ac42b87eb01d2 0x44c34d84d10972)) (q (w 0x8c00181bd01d2 0x5bc02d80c90952 0xc00d811b04d6 0x1b400081110022) (w 0x203415681248047 0xc07489430fb6 0x6c03680230dd6 0x1cc2011c0010236))) (q (q (w 0x1cac39b873f04ae 0x4400d80230db6 0x17c03680010222 0xc0a011c0010236) (w 0x17ec46e843b0576 0x2a4409405b9202 0x230c46e897900b6 0x16e00189010bf6)) (q (w 0x1a244cf80b30be5 0x16c3f187dd0226 0x46c2df801f0006 0x11fc0d6405f8002) (w 0x1bc4376808b18aa 0xc02f86e70dea 0x17e000811b003e 0x17c375805b0fb5)))) (q (q (q (w 0x16e000811b003e 0x22cc3988b27013d 0x8943ce405f8db6 0x5ac3cb86e10f46) (w 0x57402f805b00c7 0x8c243801f0006 0x16e00d80010236 0x19f43ba85a7129d)) (q (w 0x2134409883710c6 0x17e480861b0bf6 0x44c2d386890ee9 0x1f8c3f587dd00ca) (w 0x17e001805f188a 0x1be437880710dd9 0x46c001805f0dce 0x47c181405f8002))) (q (q (w 0x22cc39b873f0e62 0x17e001805f0db6 0x2a4c02f80630e49 0x8c00f848700b6) (w 0x6c000811b0006 0x8e05480028037 0x6e00d80090001 0x27202dc1eb1329)) (q (w 0xcb4071405f8122 0xcbc00340638002 0xc5417480630a86 0x59a003c01b001a) (w 0x54406e836f08d2 0x51c13481870a22 0xbb413880e311d6 0x1bac09e87da80c7)))))) (q (q (q (q (q (w 0x14ac08c80630e5e 0x46c01f8003000e 0x45c02f82c904e2 0x1bca000c0010036) (w 0x439c88150306 0x5bc1a140018036 0xc54135822700f6 0x195c62a8752800f)) (q (w 0x6e070824308fe 0x31fc40b82451261 0x18e39887b515fa 0x1963d7812118a9) (w 0x214c42f808b1889 0x199c42e896080db 0x1cec10e83ad1066 0x9143c3870880ff))) (q (q (w 0x1502042c0650d8a 0x25c1dc85fd1276 0x1a64424802e8123 0x7f414e83b4805f) (w 0x325c4e981250956 0x1fc07d8667036e 0x1dac3f38421104a 0xc39d87bf043a)) (q (w 0x25e24680be80ff 0x5ac3cb802500cd 0x1e7c3c9879d0f4e 0x5bc05840258e8a) (w 0x4232826b023a 0x1a6c461805280cf 0x199c08985fb0cf2 0x2c5c3d787bb1356)))) (q (q (q (w 0x13d204ec0fb0006 0xc06583cf0036 0x6e135816f0002 0x1ebc3e180710f75) (w 0x1b40ad8586813f 0xa9c21c83e5037e 0x22c0978339106e 0x3ec2f285fb10c6)) (q (w 0x49412484108143 0x2840de833d014a 0xc41e281050766 0x17942fd88dd12f2) (w 0x7c07d80030116 0x128c22b82108063 0x1540b940a190e6 0x1a2433e88971222))) (q (q (w 0x295c0f0895280ab 0x11b42d784250baa 0x1544fd87750932 0x3e405082b50562) (w 0x1e8c0b5807101e6 0x1e743d588f50f2e 0x1563a2879f0f26 0x2c1a032c0650f7d)) (q (w 0x8a42fb80d7048e 0x1942a2807d122a 0x245440b40658006 0x19f402c80650f6a) (w 0x17d449d861f0c76 0x28242fc85fd109a 0x94013800301f6 0x2e540158137028e))))) (q (q (q (q (w 0x19c00f81310006 0x1960ff84f880b3 0x4bc45a8939040e 0x22c1dc83390122) (w 0x1f614e824501f6 0x2134469804d1411 0x128a026c0fb0006 0x320c2d787710042)) (q (w 0x1a24026863b071e 0x1f7c3a889310226 0xa8c03e8c450fc6 0x274031824500da) (w 0x15e400180fb00fe 0xc0128021803e 0x2162012c05900ce 0x185c3b88a49032a))) (q (q (w 0x1a3c348808308da 0x12ac10384ed09de 0xbc65a8245014a 0x1cec3958b27037a) (w 0x1c9c39287310e6e 0x164012871f0e66 0x170c0018067003e 0x30400a40258262)) (q (w 0x10e405040158872 0x82c0608478809b 0x942de8315084e 0x27ac18940598262) (w 0xde4289805105a6 0x9ac03a84790206 0x4c415085bd0002 0xbdc02687ea80c7)))) (q (q (q (w 0x3ec163809f0062 0x7c02a801f0006 0x164001853500c6 0xc609880250b7a) (w 0xde443f81470df5 0x1d423c8103011a 0x1cfc026801f04d6 0xc439384510e62)) (q (w 0x16f400080590542 0xc22012c131004a 0x99400081dd0202 0x2ec39f40318b86) (w 0x18ec163804d109a 0x141c2a9802d0146 0x11cc1f489eb0656 0x14428b82130082))) (q (q (w 0x8640f6852707fa 0x124c14d81cd17ba 0x11e401983d30202 0x107c282803102ba) (w 0x960008131004a 0x250c5ba85af121d 0x91404583b90186 0x422980030fb6)) (q (w 0x1cbc3ff80110f66 0x86010879a805b 0xc5403d84ff0611 0x10601280368063) (w 0xb602080250059 0xb402080250041 0x1eca010c0250e5e 0xdd40f8402d804a))))))) (q (q (q (q (q (q (w 0x7245c983370fb6 0xa5c03d803101c2 0x2032020c3150006 0x7c07d805d054e) (w 0x845ca802d0082 0xb6012879b004a 0x250c40280bd0c7d 0xc40682a71146)) (q (w 0xb4404879b0f66 0x7e2010c0250042 0x9940008003057e 0x86010825d0066) (w 0x1cc01d836b0599 0x2da016c0250042 0x1044269838707c6 0x19e434d8b090996))) (q (q (w 0xcf409284dd0cd6 0x20143ed81130116 0xb400f80fb1286 0x8403980030a6a) (w 0x1cbc012879b004a 0x4c23c402d804a 0xc54147807b09fe 0x1ffc00a880c8077)) (q (w 0x7c0168021004a 0x8401d801f01f6 0x56012879b005a 0xe5c29382590aa5) (w 0x38428983bd02da 0x44a187db024a 0xee001880d054e 0x203440280710fb5)))) (q (q (q (w 0x10600f80fb0ffe 0xc3d9879b0076 0xb400a8021004a 0x21a00ac0250e5e) (w 0x28c26c81d7097a 0x2f7410c81ed0a4e 0x18ec025829b0836 0x4c401280bb109a)) (q (w 0x54010803302ba 0x8a00ac0250e5e 0x1a6c33c85e511ce 0x8600180fb0226) (w 0x1ecc011c1470055 0x960ae801500de 0x27f40218035038d 0x544174820101a6))) (q (q (w 0x40a380970416 0x24c18a806f02f2 0x1ecc015c015001a 0x25e40294025804a) (w 0x199431a802d91ba 0x2c5c4d5830d0cd6 0xfc00680030312 0xfc07d80cf0f6a)) (q (w 0xce00a8095004a 0xcc01ac15d0419 0x143c65a4033802a 0x22f4445822d18b6) (w 0x2c5c33c86750bba 0x6f401f81890016 0xcc0018015012a 0x543da8025019e))))) (q (q (q (q (w 0x1bc01180368017 0x1ffa011c15d002a 0x2c0c280230056 0x230c0164023802a) (w 0x31fc19e822b0c3a 0x914001803f0312 0x2bf404a803f01f6 0x8c067800b030a)) (q (w 0x5401a8003002a 0x15c21a866e804b 0x2e7c11684110826 0x62463f833d18b6) (w 0x187c45e85db13de 0x17fc62e86310c66 0x33c57e802502c6 0x3ec00581850046))) (q (q (w 0x254037814f0006 0x4fa005c015007e 0x18c41e288bd0aae 0x2c92011c28906fe) (w 0x6f4011825f0132 0x22cc0a380030e6e 0x17746494023972a 0x7ec65a86150d36)) (q (w 0x3d45928005081a 0x81c04180890046 0xfc1068b27048a 0x1cdc0de87270e3e) (w 0x1bc0018095172a 0x4e45924005802a 0x540378189000a 0x2c397800b0e62)))) (q (q (q (w 0x3f408081a0800b 0xa2c1b8400b8002 0x75c0fb81ed0016 0x1600a806f000a) (w 0xde400f400b8f7a 0xa00ac0e101f6 0x9ac00887e5008e 0x18414e80648047)) (q (w 0x4bc58a88b51272 0x10dc04583b90bca 0x97c07d80850fca 0x15e441c824500d6) (w 0x8c00f8003098e 0xd42011c15d102a 0x1f940458c55009e 0x5440a80031072))) (q (q (w 0x560ae8023028e 0x39c0b083930929 0x4232826b002e 0x112011c21b0136) (w 0x8c465834307da 0x26c0008465044e 0x843f240238962 0x54011801f1062)) (q (w 0x143d280050016 0x2c00288068017 0x1ce2005c0050e72 0x4340be4015800a) (w 0x6d427284e1066e 0x17f446188bd0512 0x100c12f85e50bf6 0x40c00b87e50296)))))) (q (q (q (q (q (w 0x4001807901c2 0x2c5200bc21b00d6 0x5c00f8951074a 0x14001806b04be) (w 0x201c00287a50016 0x25440264017800a 0x1e943de883d102a 0x1425880db003e)) (q (w 0x14403800b002e 0x140a1400b802a 0x1455c400b8016 0x173c05740058016) (w 0x64c099830b0442 0x4440e081310002 0x2bbc002811b0006 0x2e23c809306ae))) (q (q (w 0x1a400381ab084e 0x1e0028111062a 0x11e200ac1ab0009 0x64c2118013001e) (w 0x4a00bc001000a 0x1423c814b00b6 0x1400380088027 0xb5c010881e800f)) (q (w 0xe42118bf3003e 0x16fc16080670a1a 0x64c003811b00be 0x43a004c001000a) (w 0x145401e826302b2 0x5bc00884790036 0x3413580750222 0x40028193000e)))) (q (q (q (w 0x9a4024400d8012 0x143c8800f0026 0x23d45ce80808027 0x1e5c3d387ab0f46) (w 0xa6c12f838b0e8a 0x15c40f682d5058e 0x40c982eb0846 0x6e002811b003e)) (q (w 0x1a34010c0fb00e1 0x643a389470ebe 0x7c001801b001e 0x52409b80050236) (w 0x2400680130296 0xbc2694019800e 0x1cec45981bd09d6 0x1cc439587370e7e))) (q (q (w 0x46c00380030e4a 0x7c0048019000a 0x66002811b001a 0x310c40f80211895) (w 0x29045d38bf11192 0xc00c84450b6a 0x240008193000e 0x1408d800d003e)) (q (w 0x1cfc21c857c8033 0x5fc59384890e6e 0x1200dc027058e 0xe5400d8023811e) (w 0x1c0048013028e 0x46c00c800d003e 0x9c40114009800a 0x1400c80090b82))))) (q (q (q (q (w 0x1e94010883c8013 0x1ce441887e5102a 0x7c002811b0006 0x1c258801501b6) (w 0x36002811b0012 0x13cc0de808b0039 0x1f9440a8839107a 0x3404a87391062)) (q (w 0x5406d801f0006 0x46c00480070962 0x170400b4007800a 0x240d48015000e) (w 0x2a003c0050006 0x1a40d582e90062 0x260028111062a 0x16fc005c4230395))) (q (q (w 0x400281930d6a 0x140c9800a801b 0xa4061400b8002 0x20143ed83b916ea) (w 0x1f6c045880d0ffe 0x1c006800316c2 0x7b4294821e8027 0x80403b800f04aa)) (q (w 0x11e4081819b0a26 0x4400982ed03aa 0x34397800100ea 0x10400280070012) (w 0x34001872f0f36 0x1408d8009000e 0x203427582028003 0x46c00188051286)))) (q (w 0x20243ff83b9000a 0x1cbc01f80030116 0x1c00680010fb6 0x9c400540018012) (w 0x1c00280010b82 0x7100e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h55 h59 h61 h62 h72 h79 h84 h90 h93 h95 h97 h103 h112 h119 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4125 u45 45),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1083 18),(R u98 Z2160 98),Z3467⟩,⟨Z315,Z1349,(R u62 Z2341 62),Z3760⟩,⟨Z546,(R (R Z1631 u31 31) u64 64),Z2681,Z3943⟩,⟨Z783,(R (R Z1901 u97 97) u103 103),Z3091,(R Z4024 u45 45)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4143 u53 53),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,Z2209,Z3542⟩,⟨(R u72 Z395 72),Z1398,(R (R Z2456 u47 47) u64 64),Z3799⟩,⟨Z606,(R u34 (R u1 Z1669 1) 34),(R u62 Z2768 62),(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),(R Z3121 u123 123),Z4043⟩⟩,⟨⟨⟨Z176,Z4163,Z176,Z176⟩,Z1187,Z2235,Z3617⟩,⟨(R u1 Z424 1),Z1439,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z651,Z1770,(R (R Z2884 u55 55) u64 64),Z3981⟩,⟨Z960,(R u72 Z2056 72),(R u127 Z3299 127),(R Z4076 u57 57)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1260 u29 29) u57 57),(R Z2275 u112 112),Z3670⟩,⟨Z512,Z1512,(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨Z714,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z4004⟩,⟨Z1026,Z2117,Z3375,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4129 u45 45),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),Z2174,Z3493⟩,⟨Z319,(R (R Z1367 u31 31) u59 59),(R u62 Z2345 62),Z3764⟩,⟨Z558,Z1648,(R Z2699 u84 84),(R Z3949 u103 103)⟩,⟨Z793,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4147 u57 57),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2219 u123 123),Z3560⟩,⟨(R u72 Z401 72),Z1402,Z2488,Z3823⟩,⟨Z611,(R u98 Z1735 98),Z2789,(R Z3967 u79 79)⟩,⟨(R u18 Z894 18),(R (R Z1979 u47 47) u55 55),(R u62 (R u61 Z3184 61) 62),(R Z4047 u57 57)⟩⟩,⟨⟨(R u1 Z195 1),Z1210,Z2242,Z3632⟩,⟨(R u65 Z443 65),(R (R Z1444 u84 84) u90 90),Z2597,Z3864⟩,⟨(R u93 Z663 93),Z1792,Z2900,Z3987⟩,⟨(R Z964 u84 84),(R (R Z2089 u45 45) u57 57),Z3319,(R Z4083 u45 45)⟩⟩,⟨⟨(R u65 Z238 65),(R u93 Z1280 93),Z2307,Z3686⟩,⟨Z518,(R u62 Z1516 62),Z2647,Z3929⟩,⟨Z721,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),(R Z4008 u53 53)⟩,⟨Z1053,(R u34 Z2128 34),Z3434,(R (R Z4111 u57 57) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨(R u72 Z332 72),Z1381,(R (R Z2378 u112 112) u126 126),Z3774⟩,⟨Z588,(R Z1653 u95 95),Z2745,Z3953⟩,⟨(R u72 Z817 72),(R u98 Z1932 98),Z3112,Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4153 u53 53),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1176 u95 95),Z2223,Z3577⟩,⟨(R u72 Z405 72),Z1407,(R Z2537 u97 97),Z3829⟩,⟨Z615,(R u98 Z1740 98),(R Z2804 u126 126),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z912 82),Z2011,(R u62 Z3194 62),Z4068⟩⟩,⟨⟨(R u1 Z207 1),Z1217,Z2258,Z3639⟩,⟨(R u65 Z450 65),(R u93 Z1481 93),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨Z678,Z1799,(R Z2907 u119 119),(R Z3993 u103 103)⟩,⟨(R u18 Z971 18),Z2097,Z3325,(R Z4093 u53 53)⟩⟩,⟨⟨(R u72 Z275 72),(R u18 Z1296 18),Z2317,Z3716⟩,⟨Z524,Z1540,Z2655,Z3934⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1841 98),(R Z2989 u57 57),(R Z4012 u57 57)⟩,⟨(R u93 Z1063 93),(R u34 Z2137 34),Z3445,Z4116⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4138 u57 57) u112 112),Z88,Z88⟩,(R u82 Z1119 82),Z2200,Z3536⟩,⟨(R u72 Z388 72),(R (R Z1393 u95 95) u123 123),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3791⟩,⟨Z596,(R Z1657 u95 95),(R Z2751 u125 125),Z3957⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z3117,Z4039⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4158 u53 53),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),Z2229,Z3613⟩,⟨(R u1 Z417 1),Z1420,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z619,Z1751,Z2878,(R (R Z3976 u53 53) u79 79)⟩,⟨Z924,Z2019,(R u127 Z3251 127),Z4072⟩⟩,⟨⟨(R u65 Z221 65),(R u72 Z1224 72),(R Z2270 u112 112),Z3651⟩,⟨Z486,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2624,Z3918⟩,⟨Z695,(R u34 Z1810 34),Z2946,(R Z3997 u45 45)⟩,⟨(R u18 Z982 18),Z2109,Z3335,(R Z4103 u103 103)⟩⟩,⟨⟨(R u72 Z289 72),(R u18 Z1305 18),(R Z2326 u125 125),Z3724⟩,⟨Z530,Z1623,Z2671,Z3938⟩,⟨Z777,Z1886,Z3071,Z4019⟩,⟨Z1072,(R u98 Z2152 98),Z3462,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4126 u45 45),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u18 Z1087 18),(R u98 Z2161 98),Z3488⟩,⟨Z316,(R (R Z1363 u31 31) u59 59),Z2342,Z3761⟩,⟨Z547,Z1643,Z2690,Z3944⟩,⟨Z784,(R (R Z1904 u97 97) u103 103),(R (R Z3092 u59 59) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4144 u53 53),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1135,Z2214,Z3543⟩,⟨(R u72 Z396 72),Z1399,(R (R Z2458 u47 47) u64 64),Z3800⟩,⟨Z607,(R u34 Z1720 34),(R Z2776 u53 53),(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1955,(R Z3122 u123 123),Z4044⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4165 u57 57),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1189,Z2236,Z3618⟩,⟨(R u1 Z426 1),(R (R Z1441 u84 84) u90 90),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u93 Z652 93),Z1780,(R Z2885 u64 64),Z3982⟩,⟨Z961,(R (R Z2058 u103 103) u112 112),(R (R Z3316 u112 112) u126 126),Z4077⟩⟩,⟨⟨(R u65 Z232 65),(R u93 Z1273 93),Z2303,Z3680⟩,⟨Z513,(R u62 Z1513 62),(R Z2644 u123 123),Z3925⟩,⟨Z716,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨(R (R Z1048 u29 29) u53 53),(R u34 Z2119 34),Z3388,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4130 u45 45) u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2179,Z3495⟩,⟨Z320,Z1369,Z2362,Z3765⟩,⟨(R Z559 u79 79),Z1650,Z2732,Z3950⟩,⟨Z796,(R u34 Z1917 34),Z3108,(R Z4029 u53 53)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4148 u57 57),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2220 u123 123),Z3561⟩,⟨(R u72 Z402 72),Z1403,(R Z2511 u53 53),Z3826⟩,⟨Z612,(R u98 Z1736 98),Z2795,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u18 Z896 18),(R (R Z1982 u47 47) u55 55),(R u62 (R u61 Z3185 61) 62),Z4048⟩⟩,⟨⟨(R u1 Z201 1),(R u72 Z1211 72),Z2252,Z3633⟩,⟨(R u65 Z446 65),(R (R Z1446 u84 84) u90 90),Z2598,Z3866⟩,⟨(R u93 Z664 93),(R (R Z1793 u97 97) u103 103),Z2904,Z3988⟩,⟨(R Z965 u84 84),Z2091,Z3321,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1285 u90 90),Z2311,Z3688⟩,⟨Z519,(R u93 Z1528 93),Z2652,(R Z3930 u45 45)⟩,⟨Z722,(R u98 Z1837 98),Z2965,Z4009⟩,⟨(R u93 Z1057 93),(R u34 Z2132 34),Z3437,(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4135 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),(R (R Z2196 u47 47) u59 59),Z3521⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1389 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3784⟩,⟨Z590,(R Z1654 u95 95),(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨(R u72 Z820 72),(R u98 Z1936 98),Z3114,Z4035⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1177 u95 95) u119 119),Z2224,Z3578⟩,⟨Z406,Z1411,(R Z2538 u97 97),Z3830⟩,⟨Z616,(R u98 Z1742 98),(R Z2805 u126 126),(R Z3973 u79 79)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2013,(R u62 Z3196 62),(R Z4069 u45 45)⟩⟩,⟨⟨(R u1 Z211 1),(R u72 Z1218 72),Z2259,Z3641⟩,⟨(R u65 Z452 65),(R u93 Z1490 93),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z681,(R u34 Z1800 34),(R Z2908 u119 119),(R Z3994 u103 103)⟩,⟨(R u18 Z972 18),Z2102,Z3327,Z4095⟩⟩,⟨⟨(R u72 Z276 72),(R u18 Z1297 18),Z2320,Z3719⟩,⟨Z525,(R (R Z1552 u90 90) u126 126),Z2656,(R Z3935 u53 53)⟩,⟨(R (R Z748 u31 31) u47 47),Z1850,Z2994,Z4013⟩,⟨(R u93 Z1064 93),(R u98 Z2145 98),Z3449,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4139 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1120 82),Z2203,Z3538⟩,⟨(R u72 Z389 72),Z1394,Z2446,Z3792⟩,⟨Z597,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),(R Z3958 u57 57)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),(R Z3118 u123 123),(R Z4040 u45 45)⟩⟩,⟨⟨⟨Z139,(R (R Z4159 u53 53) u57 57),Z139,Z139⟩,Z1182,Z2230,Z3614⟩,⟨(R u1 Z420 1),Z1426,(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨Z620,Z1752,(R (R Z2880 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨Z934,Z2025,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z4073⟩⟩,⟨⟨(R u65 Z225 65),(R u72 Z1228 72),(R Z2271 u112 112),Z3661⟩,⟨Z498,(R (R u93 Z1498 93) u125 125),Z2630,(R Z3919 u79 79)⟩,⟨Z701,(R u34 Z1811 34),Z2947,(R Z3998 u45 45)⟩,⟨(R u18 Z983 18),(R Z2112 u97 97),Z3337,(R (R Z4104 u45 45) u103 103)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),(R Z2327 u125 125),Z3756⟩,⟨Z531,(R (R Z1628 u31 31) u64 64),Z2673,(R Z3940 u79 79)⟩,⟨Z778,Z1887,Z3085,Z4020⟩,⟨Z1076,(R u98 Z2154 98),Z3463,(R Z4121 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4127 u45 45),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1088 18),(R u98 Z2163 98),Z3489⟩,⟨Z317,(R (R Z1364 u31 31) u59 59),(R u62 Z2343 62),Z3762⟩,⟨Z548,Z1645,(R Z2696 u84 84),Z3946⟩,⟨Z787,Z1905,(R (R Z3093 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4145,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1150 u31 31),(R Z2217 u123 123),Z3553⟩,⟨(R u72 Z397 72),Z1400,(R (R Z2459 u47 47) u64 64),Z3813⟩,⟨Z608,(R u34 Z1723 34),Z2782,(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1959,(R u62 (R u61 Z3182 61) 62),(R Z4045 u53 53)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1191,Z2240,Z3619⟩,⟨(R u65 Z437 65),(R (R Z1442 u84 84) u90 90),(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨Z653,Z1781,Z2896,Z3983⟩,⟨Z962,Z2064,Z3317,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1274 93),Z2304,Z3683⟩,⟨Z515,Z1514,(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨Z718,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨(R u93 Z1051 93),(R u34 Z2122 34),Z3417,(R (R Z4109 u53 53) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4131 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨(R Z321 u8 8),Z1370,Z2364,Z3771⟩,⟨(R Z560 u79 79),Z1651,Z2733,(R Z3951 u45 45)⟩,⟨(R u72 Z814 72),(R u34 Z1918 34),Z3109,Z4030⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4149,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2221 u123 123),Z3572⟩,⟨(R u72 Z403 72),Z1404,(R (R Z2513 u53 53) u57 57),Z3827⟩,⟨Z613,(R u98 Z1737 98),(R Z2800 u126 126),(R Z3970 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1983 u47 47) u55 55),(R u62 (R u61 Z3186 61) 62),Z4065⟩⟩,⟨⟨(R u1 Z205 1),Z1212,Z2253,Z3635⟩,⟨(R u65 Z447 65),(R u93 Z1478 93),Z2604,Z3868⟩,⟨(R Z666 u79 79),(R (R Z1794 u97 97) u103 103),Z2905,Z3989⟩,⟨(R Z966 u84 84),Z2093,Z3323,Z4087⟩⟩,⟨⟨Z244,(R u18 Z1290 18),Z2313,Z3703⟩,⟨Z520,(R u93 Z1529 93),Z2653,(R Z3931 u112 112)⟩,⟨Z723,(R u98 Z1839 98),(R u62 Z2977 62),Z4010⟩,⟨(R u93 Z1058 93),(R u34 Z2134 34),Z3439,(R Z4114 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4136 u53 53) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),Z2197,Z3524⟩,⟨(R u72 Z382 72),(R (R Z1390 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3787⟩,⟨Z593,(R Z1655 u95 95),(R (R Z2748 u119 119) u125 125),Z3955⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1937 98),Z3115,Z4036⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4155 u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1179 u95 95) u119 119),Z2226,Z3579⟩,⟨(R u1 Z411 1),Z1412,(R Z2539 u97 97),Z3831⟩,⟨Z617,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2859,(R Z3974 u79 79)⟩,⟨Z917,Z2014,(R u62 Z3197 62),(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),(R u72 Z1222 72),Z2265,Z3644⟩,⟨Z455,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3878⟩,⟨Z690,(R u34 Z1801 34),(R Z2909 u119 119),Z3995⟩,⟨(R u18 Z974 18),Z2103,Z3328,(R Z4097 u57 57)⟩⟩,⟨⟨(R u72 Z287 72),(R u18 Z1299 18),(R Z2323 u125 125),Z3721⟩,⟨Z528,Z1606,Z2664,Z3936⟩,⟨(R (R Z749 u31 31) u47 47),Z1852,(R (R Z3016 u90 90) u126 126),Z4014⟩,⟨Z1065,(R u98 Z2148 98),Z3452,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4141,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1121 82),Z2205,Z3539⟩,⟨(R u72 Z391 72),Z1395,Z2448,Z3793⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),Z2753,Z3959⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),(R Z3119 u123 123),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4160 u53 53),(R u72 Z172 72),(R u72 Z172 72)⟩,Z1184,Z2231,Z3615⟩,⟨(R u1 Z421 1),Z1427,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R (R Z643 u29 29) u45 45),Z1763,(R (R Z2881 u55 55) u64 64),(R (R Z3978 u57 57) u79 79)⟩,⟨Z935,Z2028,(R u127 Z3295 127),(R Z4074 u53 53)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1230 u84 84),(R Z2272 u112 112),Z3665⟩,⟨(R (R Z509 u66 66) u90 90),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2636,Z3921⟩,⟨Z705,(R u34 Z1812 34),Z2948,(R Z3999 u112 112)⟩,⟨(R u18 Z985 18),(R Z2114 u97 97),Z3339,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z300,Z1341,(R Z2328 u125 125),Z3758⟩,⟨Z541,(R (R Z1629 u31 31) u64 64),Z2678,Z3941⟩,⟨Z780,Z1898,Z3086,(R Z4022 u103 103)⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3464,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4128 u45 45) u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z1089 18),Z2170,Z3491⟩,⟨Z318,(R (R Z1366 u31 31) u59 59),Z2344,Z3763⟩,⟨Z554,Z1647,(R Z2697 u84 84),Z3947⟩,⟨Z790,(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1151 u31 31) u55 55),Z2218,Z3559⟩,⟨(R u72 Z400 72),Z1401,(R (R Z2460 u47 47) u64 64),Z3816⟩,⟨Z610,(R u34 (R Z1729 u2 2) 34),Z2783,(R Z3966 u79 79)⟩,⟨(R u18 Z891 18),Z1965,(R u62 (R u61 Z3183 61) 62),Z4046⟩⟩,⟨⟨Z194,Z1197,Z2241,Z3620⟩,⟨(R u65 Z440 65),(R Z1443 u90 90),Z2594,Z3863⟩,⟨(R u93 Z654 93),Z1782,Z2897,Z3984⟩,⟨Z963,Z2068,Z3318,Z4081⟩⟩,⟨⟨(R u65 Z237 65),Z1277,Z2306,Z3684⟩,⟨Z517,(R u62 Z1515 62),(R (R Z2646 u119 119) u123 123),(R Z3928 u103 103)⟩,⟨Z720,(R u98 Z1829 98),(R Z2963 u125 125),(R Z4007 u53 53)⟩,⟨Z1052,(R u34 Z2125 34),Z3432,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4133 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1108 82),(R (R Z2193 u47 47) u59 59),Z3505⟩,⟨(R u72 Z329 72),Z1375,(R (R Z2376 u112 112) u126 126),Z3773⟩,⟨Z565,Z1652,Z2736,(R Z3952 u112 112)⟩,⟨Z815,(R u34 Z1922 34),Z3110,(R Z4031 u57 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4150,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1161,(R Z2222 u123 123),Z3575⟩,⟨(R u72 Z404 72),Z1406,Z2525,Z3828⟩,⟨Z614,(R u98 Z1739 98),(R Z2801 u126 126),(R (R Z3971 u45 45) u79 79)⟩,⟨(R u82 Z902 82),(R (R Z1984 u47 47) u55 55),(R u62 (R u61 Z3187 61) 62),(R Z4067 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),(R u72 Z1216 72),Z2257,Z3637⟩,⟨(R u65 Z449 65),(R u93 Z1479 93),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z671,(R (R Z1795 u97 97) u103 103),(R Z2906 u119 119),Z3991⟩,⟨(R Z967 u84 84),Z2096,Z3324,Z4091⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),(R u18 Z1293 18),Z2315,Z3706⟩,⟨Z522,(R u93 Z1534 93),Z2654,Z3933⟩,⟨Z735,(R u98 Z1840 98),(R u62 Z2978 62),(R Z4011 u57 57)⟩,⟨Z1059,(R u34 Z2135 34),Z3441,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4137 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1115 82),Z2198,Z3525⟩,⟨(R u72 Z384 72),(R (R Z1392 u95 95) u123 123),(R u127 Z2420 127),Z3789⟩,⟨Z594,(R Z1656 u95 95),(R (R Z2750 u119 119) u125 125),(R Z3956 u53 53)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),Z3116,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1180 u95 95) u119 119),Z2228,Z3587⟩,⟨(R u1 Z414 1),Z1413,(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z618,Z1746,Z2875,(R Z3975 u79 79)⟩,⟨Z922,Z2016,(R (R u62 Z3203 62) u64 64),Z4071⟩⟩,⟨⟨(R u1 Z213 1),Z1223,Z2269,Z3645⟩,⟨(R Z483 u2 2),(R (R (R u93 Z1496 93) u95 95) u125 125),Z2623,Z3881⟩,⟨Z694,(R u34 Z1802 34),(R Z2910 u119 119),Z3996⟩,⟨(R u18 Z981 18),Z2106,Z3333,Z4099⟩⟩,⟨⟨(R u72 Z288 72),(R u18 Z1302 18),(R Z2325 u125 125),Z3722⟩,⟨Z529,Z1617,Z2670,(R Z3937 u57 57)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1877 u45 45) u53 53),(R (R Z3017 u90 90) u126 126),Z4017⟩,⟨(R u93 Z1069 93),(R u98 Z2151 98),Z3460,(R Z4119 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4142,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1126,Z2207,Z3540⟩,⟨(R u72 Z394 72),Z1397,Z2453,Z3794⟩,⟨Z605,(R u34 (R u1 Z1668 1) 34),(R u62 Z2767 62),(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),(R Z3120 u123 123),Z4042⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4162 u57 57),(R u72 Z174 72),(R u72 Z174 72)⟩,Z1186,Z2233,Z3616⟩,⟨(R u1 Z423 1),Z1430,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u93 Z650 93),Z1769,(R (R Z2883 u55 55) u64 64),(R Z3979 u79 79)⟩,⟨Z938,(R u72 Z2053 72),(R u127 Z3297 127),Z4075⟩⟩,⟨⟨(R u65 Z227 65),Z1235,(R Z2274 u112 112),Z3668⟩,⟨(R (R Z510 u66 66) u90 90),Z1500,(R (R Z2641 u119 119) u123 123),Z3922⟩,⟨Z713,(R u34 Z1813 34),Z2958,(R Z4000 u112 112)⟩,⟨Z1023,(R Z2115 u97 97),Z3341,(R Z4106 u103 103)⟩⟩,⟨⟨Z314,Z1344,Z2329,Z3759⟩,⟨Z542,(R (R Z1630 u31 31) u64 64),Z2679,Z3942⟩,⟨Z781,(R (R Z1900 u97 97) u103 103),Z3087,Z4023⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),Z3465,(R (R Z4124 u45 45) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

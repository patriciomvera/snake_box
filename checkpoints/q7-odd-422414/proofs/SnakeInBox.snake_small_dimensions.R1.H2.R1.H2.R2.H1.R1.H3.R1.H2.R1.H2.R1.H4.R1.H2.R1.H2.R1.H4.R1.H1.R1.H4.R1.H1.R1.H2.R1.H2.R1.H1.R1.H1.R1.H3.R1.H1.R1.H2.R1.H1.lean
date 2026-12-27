import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7852499029) (lf 141838208024582) (lf 141838208024582)) (node (lf 87971601793174) (lf 860233) (lf 87971601793174) (lf 87971601793174)) (node (lf 4094074931) (lf 3195173) (lf 4094074931) (lf 4094074931)) (node (lf 12027736546106405347334) (lf 3252619) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 113810124972175) (lf 729113) (lf 113810124972175) (lf 113810124972175)) (node (lf 160532187676712) (lf 202317388120112) (lf 160532187676712) (lf 160532187676712)) (node (lf 1515577) (lf 3522875) (lf 1515577) (lf 1515577)) (node (lf 12175328513094859710474) (lf 100065222246416) (lf 12175328513094859710474) (lf 12175328513094859710474))) (node (node (lf 47832446984199) (lf 14832853205) (lf 47832446984199) (lf 47832446984199)) (node (lf 10994736881380184383498) (lf 7852433461) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1532058) (lf 3244363) (lf 1532058) (lf 1532058)) (node (lf 14832738507) (lf 100066161770526) (lf 14832738507) (lf 14832738507))) (node (node (lf 120409073885339) (lf 1585318752055590944) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450033) (lf 3195139) (lf 1450033) (lf 1450033)) (node (lf 4094107681) (lf 3359079) (lf 4094107681) (lf 4094107681)) (node (lf 663569) (lf 126456051843126) (lf 663569) (lf 663569)))) (node (node (node (lf 4765048839) (lf 12617996333166656897094) (lf 4765048839) (lf 4765048839)) (node (lf 1318945) (lf 1630362445917470794) (lf 1318945) (lf 1318945)) (node (lf 7852204085) (lf 3326245) (lf 7852204085) (lf 7852204085)) (node (lf 5436416071) (lf 3473785) (lf 5436416071) (lf 5436416071))) (node (node (lf 3422740499) (lf 12765570287405265141786) (lf 3422740499) (lf 3422740499)) (node (lf 56628003266567) (lf 64329148424243) (lf 56628003266567) (lf 56628003266567)) (node (lf 466999) (lf 3440961) (lf 466999) (lf 466999)) (node (lf 119860593524939) (lf 1245208) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 118209782210711) (lf 778327) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288702989) (lf 7852466233) (lf 3288702989) (lf 3288702989)) (node (lf 4094124061) (lf 3424599) (lf 4094124061) (lf 4094124061)) (node (lf 12322848423588720623630) (lf 1425454) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 1286173) (lf 194621209395299) (lf 1286173) (lf 1286173)) (node (lf 401455) (lf 3350935) (lf 401455) (lf 401455)) (node (lf 1441185969645944864) (lf 3457387) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 63228026216531) (lf 119859250413626) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 1171471) (lf 118761685926038) (lf 1171471) (lf 1171471)) (node (lf 2214830105) (lf 1933547) (lf 2214830105) (lf 2214830105)) (node (lf 31339772796951) (lf 3457327) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564270279) (lf 3359103) (lf 14564270279) (lf 14564270279))) (node (node (lf 1237015) (lf 120410617757850) (lf 1237015) (lf 1237015)) (node (lf 3288670247) (lf 1666395641519685682) (lf 3288670247) (lf 3288670247)) (node (lf 12416630936) (lf 3178821) (lf 12416630936) (lf 12416630936)) (node (lf 5436448843) (lf 86871887822876) (lf 5436448843) (lf 5436448843))) (node (node (lf 50031738724379) (lf 6376087631) (lf 50031738724379) (lf 50031738724379)) (node (lf 26941189316623) (lf 206715971371064) (lf 26941189316623) (lf 26941189316623)) (node (lf 516155) (lf 3244381) (lf 516155) (lf 516155)) (node (lf 114363102445710) (lf 1753174) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 1302559) (lf 1612345848116068390) (lf 1302559) (lf 1302559)) (node (lf 32439284441139) (lf 3547567) (lf 32439284441139) (lf 32439284441139)) (node (lf 1679561) (lf 3457393) (lf 1679561) (lf 1679561)) (node (lf 133605361377491) (lf 119860592590926) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 43432789794823) (lf 1777753) (lf 43432789794823) (lf 43432789794823)) (node (lf 270353) (lf 15906726093) (lf 270353) (lf 270353)) (node (lf 11437260579116744491030) (lf 3359031) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 58829979639883) (lf 3473791) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 47830836371475) (lf 6241869853) (lf 47830836371475) (lf 47830836371475)) (node (lf 58827026571307) (lf 1990866) (lf 58827026571307) (lf 58827026571307)) (node (lf 11584834534455803985946) (lf 3342661) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 7315529805) (lf 113260167282716) (lf 7315529805) (lf 7315529805))) (node (node (lf 50029859659787) (lf 6241853473) (lf 50029859659787) (lf 50029859659787)) (node (lf 11142112669538808283150) (lf 778303) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 4228341791) (lf 3490145) (lf 4228341791) (lf 4228341791)) (node (lf 5436465225) (lf 1982578) (lf 5436465225) (lf 5436465225))) (node (node (lf 86441664369572614550765582) (lf 860263) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 63225878470707) (lf 3490077) (lf 63225878470707) (lf 63225878470707)) (node (lf 1630279) (lf 3424627) (lf 1630279) (lf 1630279)) (node (lf 1744981) (lf 119861129461846) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 1543626759) (lf 14564368595) (lf 1543626759) (lf 1543626759)) (node (lf 87971601793166) (lf 860201) (lf 87971601793166) (lf 87971601793166)) (node (lf 7852171315) (lf 3227941) (lf 7852171315) (lf 7852171315)) (node (lf 118211393167559) (lf 3375481) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 113811198713999) (lf 1794139) (lf 113811198713999) (lf 113811198713999)) (node (lf 56628003282983) (lf 202317387923504) (lf 56628003282983) (lf 56628003282983)) (node (lf 3825655861) (lf 3277117) (lf 3825655861) (lf 3825655861)) (node (lf 120410416455883) (lf 102264245534736) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 100615985504407) (lf 14832853197) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288703019) (lf 1675403390463148084) (lf 3288703019) (lf 3288703019)) (node (lf 1548349) (lf 3342667) (lf 1548349) (lf 1548349)) (node (lf 15906480331) (lf 102265185058846) (lf 15906480331) (lf 15906480331))) (node (node (lf 120409073901723) (lf 1585318751787155488) (lf 120409073901723) (lf 120409073901723)) (node (lf 3288719405) (lf 3227907) (lf 3288719405) (lf 3288719405)) (node (lf 4094042145) (lf 3424615) (lf 4094042145) (lf 4094042145)) (node (lf 114912858316945) (lf 128655075131446) (lf 114912858316945) (lf 114912858316945)))) (node (node (node (lf 2885804043) (lf 12617996333166656897046) (lf 2885804043) (lf 2885804043)) (node (lf 2214846493) (lf 1630362445917470762) (lf 2214846493) (lf 2214846493)) (node (lf 7852236853) (lf 3162407) (lf 7852236853) (lf 7852236853)) (node (lf 5973286983) (lf 3187075) (lf 5973286983) (lf 5973286983))) (node (node (lf 5570224147) (lf 120410684874907) (lf 5570224147) (lf 5570224147)) (node (lf 56628540137479) (lf 63228563054643) (lf 56628540137479) (lf 56628540137479)) (node (lf 466997) (lf 3473729) (lf 466997) (lf 466997)) (node (lf 128656686547147) (lf 102264782405656) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 1269787) (lf 778319) (lf 1269787) (lf 1269787)) (node (lf 7315267629) (lf 7047159865) (lf 7315267629) (lf 7315267629)) (node (lf 4094074909) (lf 3490135) (lf 4094074909) (lf 4094074909)) (node (lf 12322848423588720590862) (lf 1490998) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 85837127663781805736280084) (lf 57731273482279) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 401453) (lf 3449251) (lf 401453) (lf 401453)) (node (lf 1441185969377509408) (lf 3244397) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 12470404365078758055954) (lf 126456320278586) (lf 12470404365078758055954) (lf 12470404365078758055954)))) (node (node (node (lf 25840603750411) (lf 972895731106496662) (lf 25840603750411) (lf 25840603750411)) (node (lf 270365) (lf 1925322) (lf 270365) (lf 270365)) (node (lf 11437260579666835947558) (lf 3522863) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 15638012103) (lf 3383707) (lf 15638012103) (lf 15638012103))) (node (node (lf 30238650343447) (lf 1810525) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541159) (lf 1666395090623021106) (lf 3825541159) (lf 3825541159)) (node (lf 33539064487963) (lf 3195205) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241755211) (lf 1277980) (lf 6241755211) (lf 6241755211))) (node (node (lf 32437673615379) (lf 6376087583) (lf 32437673615379) (lf 32437673615379)) (node (lf 11142112670088899674150) (lf 206715166064696) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 516151) (lf 3318163) (lf 516151) (lf 516151)) (node (lf 113813011087502) (lf 1785946) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 17044242358287) (lf 1612345298024710182) (lf 17044242358287) (lf 17044242358287)) (node (lf 63225610018867) (lf 3383707) (lf 63225610018867) (lf 63225610018867)) (node (lf 1745097) (lf 3482023) (lf 1745097) (lf 1745097)) (node (lf 119861130461395) (lf 126457662455886) (lf 119861130461395) (lf 119861130461395)))) (node (node (node (lf 43433863667727) (lf 729175) (lf 43433863667727) (lf 43433863667727)) (node (lf 88521357631641) (lf 7315726385) (lf 88521357631641) (lf 88521357631641)) (node (lf 12349530262) (lf 3424567) (lf 12349530262) (lf 12349530262)) (node (lf 58829174300683) (lf 3506559) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 47832446984211) (lf 6241820701) (lf 47832446984211) (lf 47832446984211)) (node (lf 58827831894059) (lf 2007157) (lf 58827831894059) (lf 58827831894059)) (node (lf 11584834533905444192282) (lf 3162439) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 5436448781) (lf 119857237147676) (lf 5436448781) (lf 5436448781))) (node (node (lf 50031738740763) (lf 5973352481) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441967) (lf 25636356158) (lf 1441967) (lf 1441967)) (node (lf 4228309039) (lf 3514795) (lf 4228309039) (lf 4228309039)) (node (lf 663631) (lf 102266795671606) (lf 663631) (lf 663631))) (node (node (lf 88521357615255) (lf 7047274537) (lf 88521357615255) (lf 88521357615255)) (node (lf 63225610002451) (lf 3490079) (lf 63225610002451) (lf 63225610002451)) (node (lf 56630687948871) (lf 3277173) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852433491) (lf 128657222615126) (lf 7852433491) (lf 7852433491))))) (node (node (node (node (lf 2617434119) (lf 14832804051) (lf 2617434119) (lf 2617434119)) (node (lf 87971601760398) (lf 1908936) (lf 87971601760398) (lf 87971601760398)) (node (lf 4094107701) (lf 3260709) (lf 4094107701) (lf 4094107701)) (node (lf 127008023109831) (lf 3424633) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 113811198828687) (lf 12765570287955625000986) (lf 113811198828687) (lf 113811198828687)) (node (lf 56628540153895) (lf 202317119488048) (lf 56628540153895) (lf 56628540153895)) (node (lf 3825655849) (lf 3350935) (lf 3825655849) (lf 3825655849)) (node (lf 129206509478091) (lf 113259361976336) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 118208171548823) (lf 14832853149) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009387) (lf 16443662549) (lf 4094009387) (lf 4094009387)) (node (lf 4094124085) (lf 3490127) (lf 4094124085) (lf 4094124085)) (node (lf 13758980237) (lf 126454441230366) (lf 13758980237) (lf 13758980237))) (node (node (lf 119857371906203) (lf 63229100089443) (lf 119857371906203) (lf 119857371906203)) (node (lf 3288719401) (lf 3293443) (lf 3288719401) (lf 3288719401)) (node (lf 1441185969646010416) (lf 3457383) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 114912858284177) (lf 113262180548666) (lf 114912858284177) (lf 114912858284177)))) (node (node (node (lf 5033287691) (lf 119311441748167) (lf 5033287691) (lf 5033287691)) (node (lf 270367) (lf 1630361895557480490) (lf 270367) (lf 270367)) (node (lf 93091568025198314593337364) (lf 3211559) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973352521) (lf 3219847) (lf 5973352521) (lf 5973352521))) (node (node (lf 5570453523) (lf 120960977617050) (lf 5570453523) (lf 5570453523)) (node (lf 10846928735012546469894) (lf 1666395641519816786) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 466985) (lf 3522881) (lf 466985) (lf 466985)) (node (lf 128657491853515) (lf 113259898847256) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 32437673631771) (lf 778271) (lf 32437673631771) (lf 32437673631771)) (node (lf 7315365933) (lf 206715971502168) (lf 7315365933) (lf 7315365933)) (node (lf 11658617006051033448476) (lf 3391835) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 114363102478534) (lf 1523770) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 85837127663781805736280076) (lf 1612345848116297798) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 401449) (lf 3482023) (lf 401449) (lf 401449)) (node (lf 630857) (lf 3285391) (lf 630857) (lf 630857)) (node (lf 120410953392339) (lf 128655343566906) (lf 120410953392339) (lf 120410953392339)))) (node (node (node (lf 43432789794827) (lf 118761685827734) (lf 43432789794827) (lf 43432789794827)) (node (lf 2214797329) (lf 1941613) (lf 2214797329) (lf 2214797329)) (node (lf 11437260579666835947542) (lf 3162419) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14564335817) (lf 3408255) (lf 14564335817) (lf 14564335817))) (node (node (lf 47832447000599) (lf 6241869909) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825606697) (lf 16376553682) (lf 3825606697) (lf 3825606697)) (node (lf 11584834534455804051498) (lf 3227973) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 7315497035) (lf 100066027552796) (lf 7315497035) (lf 7315497035))) (node (node (lf 50029859659795) (lf 6376054815) (lf 50029859659795) (lf 50029859659795)) (node (lf 11142112670088899674126) (lf 2007229) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 516143) (lf 3375457) (lf 516143) (lf 516143)) (node (lf 1712209) (lf 1884262) (lf 1712209) (lf 1712209))) (node (node (lf 86441664369572614550798358) (lf 1900775) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 32439150206995) (lf 3211535) (lf 32439150206995) (lf 32439150206995)) (node (lf 1745101) (lf 3506545) (lf 1745101) (lf 1745101)) (node (lf 133055269994707) (lf 128656685744206) (lf 133055269994707) (lf 133055269994707)))) (node (node (node (lf 81605370723237347941498886) (lf 729173) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 88521357598865) (lf 7047094321) (lf 88521357598865) (lf 88521357598865)) (node (lf 12349530262) (lf 3522871) (lf 12349530262) (lf 12349530262)) (node (lf 58829979607051) (lf 3539327) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 30238650327047) (lf 6241755165) (lf 30238650327047) (lf 30238650327047)) (node (lf 58827026554891) (lf 7852679253) (lf 58827026554891) (lf 58827026554891)) (node (lf 1540283) (lf 3211591) (lf 1540283) (lf 1540283)) (node (lf 7315628109) (lf 126454307012636) (lf 7315628109) (lf 7315628109))) (node (node (lf 102815008792731) (lf 1585318752055656528) (lf 102815008792731) (lf 102815008792731)) (node (lf 11812593806) (lf 3162371) (lf 11812593806) (lf 11812593806)) (node (lf 4228309023) (lf 3309923) (lf 4228309023) (lf 4228309023)) (node (lf 663629) (lf 113261912113206) (lf 663629) (lf 663629))) (node (node (lf 88521357582479) (lf 7047274569) (lf 88521357582479) (lf 88521357582479)) (node (lf 63225878437907) (lf 3522847) (lf 63225878437907) (lf 63225878437907)) (node (lf 56630687883271) (lf 3309941) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852466261) (lf 126458467762266) (lf 7852466261) (lf 7852466261))))) (node (node (node (node (lf 4764917767) (lf 47834326425623) (lf 4764917767) (lf 4764917767)) (node (lf 87421510402190) (lf 1925227) (lf 87421510402190) (lf 87421510402190)) (node (lf 3825639445) (lf 3309861) (lf 3825639445) (lf 3825639445)) (node (lf 126457663258823) (lf 3449251) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 1812127763) (lf 12765570287955624935450) (lf 1812127763) (lf 1812127763)) (node (lf 56628540203047) (lf 1990771) (lf 56628540203047) (lf 56628540203047)) (node (lf 3825655833) (lf 3375425) (lf 3825655833) (lf 3825655833)) (node (lf 129207314800843) (lf 126453501706256) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 118209782161559) (lf 778331) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094042157) (lf 7852597337) (lf 4094042157) (lf 4094042157)) (node (lf 4094124077) (lf 3293523) (lf 4094124077) (lf 4094124077)) (node (lf 1695823) (lf 128653464518686) (lf 1695823) (lf 1695823))) (node (node (lf 119859250970779) (lf 194620672491619) (lf 119859250970779) (lf 119859250970779)) (node (lf 3288719377) (lf 3326211) (lf 3288719377) (lf 3288719377)) (node (lf 1441185969646010400) (lf 3391851) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1728595) (lf 117660227125306) (lf 1728595) (lf 1728595)))) (node (node (node (lf 2885902347) (lf 118761685926086) (lf 2885902347) (lf 2885902347)) (node (lf 2214830105) (lf 15839617226) (lf 2214830105) (lf 2214830105)) (node (lf 1499191) (lf 3309867) (lf 1499191) (lf 1499191)) (node (lf 14027399367) (lf 3416479) (lf 14027399367) (lf 14027399367))) (node (node (lf 46732801122323) (lf 120960977551514) (lf 46732801122323) (lf 46732801122323)) (node (lf 10847144907794660253702) (lf 1666395641519816754) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 466969) (lf 3547567) (lf 466969) (lf 466969)) (node (lf 1679437) (lf 126454038577176) (lf 1679437) (lf 1679437))) (node (node (lf 50029859676187) (lf 6376087639) (lf 50029859676187) (lf 50029859676187)) (node (lf 1433647) (lf 206715971502136) (lf 1433647) (lf 1433647)) (node (lf 12685107357) (lf 3490139) (lf 12685107357) (lf 12685107357)) (node (lf 114363102478478) (lf 1687630) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 8117414157133615939724) (lf 1612345848116297766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 178126521466952) (lf 3375473) (lf 178126521466952) (lf 178126521466952)) (node (lf 133605092925651) (lf 117661569302606) (lf 133605092925651) (lf 133605092925651)))) (node (node (node (lf 25840603750407) (lf 118211594469526) (lf 25840603750407) (lf 25840603750407)) (node (lf 270361) (lf 1639370194860736556) (lf 270361) (lf 270361)) (node (lf 11437260579666835849238) (lf 3391797) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1663051) (lf 3441023) (lf 1663051) (lf 1663051))) (node (node (lf 30238650327059) (lf 6241869901) (lf 30238650327059) (lf 30238650327059)) (node (lf 7046832169) (lf 1999091) (lf 7046832169) (lf 7046832169)) (node (lf 11584834534455804051482) (lf 3293509) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241787981) (lf 102265050841116) (lf 6241787981) (lf 6241787981))) (node (node (lf 32437673615371) (lf 6241853521) (lf 32437673615371) (lf 32437673615371)) (node (lf 11142112670088899641358) (lf 134156258083004) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 516127) (lf 3440993) (lf 516127) (lf 516127)) (node (lf 5436465229) (lf 1917034) (lf 5436465229) (lf 5436465229))) (node (node (lf 86441664369572614550798350) (lf 1892550) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 32439284424723) (lf 3244303) (lf 32439284424723) (lf 32439284424723)) (node (lf 14228750536) (lf 3391859) (lf 14228750536) (lf 14228750536)) (node (lf 133055538430163) (lf 133054732320846) (lf 133055538430163) (lf 133055538430163)))) (node (node (node (lf 96217938927759) (lf 729161) (lf 96217938927759) (lf 96217938927759)) (node (lf 88521223381137) (lf 202317388120144) (lf 88521223381137) (lf 88521223381137)) (node (lf 1499286) (lf 3473723) (lf 1499286) (lf 1499286)) (node (lf 12175256455500821782538) (lf 1179664) (lf 12175256455500821782538) (lf 12175256455500821782538))) (node (node (lf 47832447049751) (lf 12839352759550854397980) (lf 47832447049751) (lf 47832447049751)) (node (lf 58827831861259) (lf 7852679221) (lf 58827831861259) (lf 58827831861259)) (node (lf 12617998490) (lf 3195211) (lf 12617998490) (lf 12617998490)) (node (lf 14027432139) (lf 1294366) (lf 14027432139) (lf 14027432139))) (node (node (lf 120407194837147) (lf 1585318752055656480) (lf 120407194837147) (lf 120407194837147)) (node (lf 1433742) (lf 3187075) (lf 1433742) (lf 1433742)) (node (lf 4094107697) (lf 3342691) (lf 4094107697) (lf 4094107697)) (node (lf 663625) (lf 119858981978166) (lf 663625) (lf 663625))) (node (node (lf 87421577519247) (lf 7047274537) (lf 87421577519247) (lf 87421577519247)) (node (lf 11289920813158069854226) (lf 3178789) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12027664488512367419398) (lf 3342709) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 5973385237) (lf 128658296356966) (lf 5973385237) (lf 5973385237))))))
set_option maxRecDepth 65536 in
private def p2522541 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5da200c1f1041d 0xe4c1b04403832a 0x10161c9832686c3 0xe12196c2f10659) (w 0xe1c1ab4407870e 0xb321abc263070a 0xe4416d438584f2 0xe4c1aa42f385e6)) (q (w 0xd541c983908813 0x1036131840b85b6 0xc1a1b0c3610705 0x103e050833706a6) (w 0xbcc1c1441182de 0xd92168c2d10827 0x1056139836585da 0x7ca209c4130709))) (q (q (w 0x6fc20141f3858a 0xe4c1b7440383a2 0x9e416d82a50722 0x78c0f28176882f) (w 0x79617882fc83c7 0xc0c1b5c38106d5 0xcd220cc0a1052e 0xa5e0b7829706d6)) (q (w 0x5aa1b5c0a701a5 0xe6c16d441b81d2 0xb6c178839c8737 0x16c03b42fd85fa) (w 0x100e20181d2883b 0x98c165c2cb0549 0xc9c1aa836f02d6 0xbfc1c58314883f)))) (q (q (q (w 0x21a07fc0a101fe 0x4a408943158092 0x63c0ca82148843 0x6561ad8358831f) (w 0xc6a1a2c35b0689 0xe5c16d42eb85d6 0x90c0d1822e8637 0xe5e17683108347)) (q (w 0xf42211c32b01ae 0x109e02284258492 0x45c19383930631 0xd261c383488633) (w 0xb6c18883730731 0xbc4189431181ae 0x90e12181768627 0x98217dc2ef05f5))) (q (q (w 0x5ba177c2ef06b2 0xba418443318662 0x41c20742e98142 0x91c1e9410782de) (w 0xc2603183d2848f 0xd321c9c1530795 0x10141c8434d871e 0xf1a202c2db02d2)) (q (w 0x9341df43c784ca 0x10a617e8078881f 0x5aa215c2ed06e1 0x39e16c80e70846) (w 0x2021bcc38706f1 0x7040d5409b8136 0x39a118c22d0462 0xe0c16940e7814e))))) (q (q (q (q (w 0xbfc1c582dc8847 0x2f4216c0a10002 0x841d140b98172 0xdda05ec3e50786) (w 0x2ec06c4377871e 0xb7c16e800081b3 0xb7e178832085bb 0x5aa178c0a704e5)) (q (w 0xbb419543218252 0x90412142ed86e2 0x90e1b983688483 0xd9a195c0f9026d) (w 0x92c1e74367871e 0xdc616f813486d3 0xd8a1b9c0250791 0x3dc2164363870e))) (q (q (w 0x78413140f181e2 0xdd61ad837481ef 0xe521c3c40b04bd 0x56403a440b869a) (w 0x13c113442f80b6 0xd5c16944318332 0xd0a1abc2790442 0x40d082e7064a)) (q (w 0x69414c828e85cf 0x27604e8084834b 0x20a147c37506b1 0x764131429980be) (w 0xbf617e842e864b 0x5ba1a1c39505b5 0x22404043398672 0xe44204825c86b3)))) (q (q (q (w 0xd2e1ad834a84bb 0x4ec1bac2df0739 0xcbc18e413b85b6 0xb6c08a839d063b) (w 0xa8e0ed82a2865f 0x9b21c8c03f00e9 0xcd40b7439584f2 0x102602d8226866b)) (q (w 0xa5a19bc33702dd 0x97416d40cb8196 0xd3e1ad834e84bb 0xdd609b837505b5) (w 0x102e16d840b0449 0xe42210c1530841 0xb94000415d82ba 0xb86170800085cb))) (q (q (w 0x282000c2e30001 0xc0405042e385fe 0xc0618180a085ff 0x282181c3050141) (w 0xc5c08640a1860e 0x5be199816e821b 0xb6a182c39d05b5 0xe3c08642db8732)) (q (w 0xbe61ad82f8821b 0xc2a183c38b0675 0xe3419f430b8716 0xb861c682e0862f) (w 0x5ba17fc38d05fd 0xe04000416f871a 0xc061c083008003 0xc0a199c3810669)))))) (q (q (q (q (q (w 0xd4c1a3430386da 0xb961a982e4866b 0x57219bc353066d 0x5240b3415d84aa) (w 0xcee179832684ab 0x5aa0e6c1ad0399 0xbec03a433f8676 0xcec0b340758736)) (q (w 0xd1e0f382108677 0xbb60b582ed0549 0xb0a12ec1db04b9 0xad2084c2d30212) (w 0xb320f7c2c503de 0xd4411f41098212 0xb40f5423f8666 0x32a016c2af055a))) (q (q (w 0x9e414f82a5037a 0x6f40d982888197 0x9dc0c982748367 0x7ae01883468327) (w 0xac20d5c1ab045d 0xbbc1cd40fd81fa 0xc6c1bc82ac845f 0x20602580808513)) (q (w 0x82c10480070301 0x2419e817e800f 0xcf20c0c26f02de 0x3b417442ad82de) (w 0x29413742b581d6 0x61413b427f84fe 0x7360c181cc858b 0xa32177c33706f9)))) (q (q (q (w 0x87c0654333817e 0xb4c14e816a868f 0x654203832704c6 0xd461cd831b05e6) (w 0x78407b828f0549 0x7c40c1820e81ef 0x4e616f8138841f 0xa3e11c814f0769)) (q (w 0x3240dd81ff020d 0x1ae036806b016a 0x282036c22b03a5 0x4fa05ac0e301ca) (w 0x34173406180c2 0x38e0df81ac8193 0xa4c14881c30351 0x41e177810881cb))) (q (q (w 0x9c2084c1570735 0x8b20d4c2d306c2 0xc041a041ad8482 0x6fe0f681ac8377) (w 0x7420e1c31902d5 0xc640b340e381c6 0x7b616c8149024e 0x85c1088191030d)) (q (w 0x7fe0f882b88323 0x47a115c0c50859 0x9406f42418092 0x9c62078369004b) (w 0x10920e1c1270385 0xf52173c40f0092 0xe7c07382c5858a 0x840088373084a))))) (q (q (q (q (w 0x25c09380e7881e 0xb9e1b482e70796 0x103c17384270751 0x39e09480e685cf) (w 0x103c010839f0132 0xb9c08f83690796 0xb9c042840e85cf 0xf3404881ec85df)) (q (w 0x20c14c80630766 0x9dc048c3d5014e 0x61404841ed8796 0x1141d4803103da) (w 0xda41e480490796 0x9c420782ef084a 0xa4a048c2e7048e 0x9941eb81a7834e))) (q (q (w 0x4dc18f836504e6 0x29c07c82d90292 0x1b6036821683db 0x5e40c281ed07a9) (w 0xf2c0ff83d900da 0xf241d983cd023e 0x91c025806300be 0x103c138809100f6)) (q (w 0x2a4051842c80db 0x2a6156817e80f7 0xf2a0c2c0e90385 0x70e207806d062a) (w 0x6120f6c31301a5 0x1141e483a9014e 0x22413882d90062 0x6160e1840f0122)))) (q (q (q (w 0x21a0e1c0f90225 0xb14036840f030a 0x80c106840280db 0x1b60368368810f) (w 0x22408f80e70795 0x1b41b4809100fa 0x63c0e6406d881e 0x1b41e8407d82e2)) (q (w 0xdc4182406d8492 0x39e172830e8123 0xf220b8c157077d 0x47c1c9418582aa) (w 0x63c02183ca831f 0xf320c7c15302e2 0x7841ab41cd82a2 0x7c1cf4095812a))) (q (q (w 0x9040c78130841b 0x63e13283e08263 0xa82123c1db04c1 0x9c6074824984f2) (w 0xb8a030c14f00c1 0x49c19f4273860e 0x105416d4277812e 0x94c20442a184ca)) (q (w 0x9461288430855b 0x422162c2530839 0x54c13b4109849a 0x5660ac82c484ef) (w 0x972123c24b048d 0xbdc00e425d8496 0x8cc11640018002 0xb660668410858b))))))) (q (q (q (q (q (q (w 0x852137c26504dd 0x64c1424187830e 0x664146419384ea 0x46e098811a84eb) (w 0xb3a098c3030645 0xad419c428584f2 0xb160f382c485cf 0xeea177c0f90229)) (q (w 0xf8a17bc05b009a 0xf4a180c3db0176 0x70a183c3b30472 0x16c1d841c382a2) (w 0x7b4182405180a2 0xc3e0a8837483db 0x101c16782bb056d 0xc660748168862b))) (q (q (w 0x7240bd819907fd 0x4a419f431f8396 0xcfe03682f28647 0xad41bf4341864e) (w 0xd4e10e810b0586 0x5aa192c21f0649 0x1405743578682 0x36a1adc421022a)) (q (w 0x7cc15c436181c2 0xc2c05741f3856e 0x6f414b40af85c6 0xa2e121828a837b) (w 0xc1202bc05705b9 0x23419d41398272 0x4406e424d849a 0xcee01e82dc852f)))) (q (q (q (w 0xb8a173c1dd05cd 0x1b41a1430b8616 0xc16036830486d3 0xc3a195c1510655) (w 0xd040b3436d80da 0x14e02980568683 0xdc19d405785c6 0x54405d80908677)) (q (w 0x5c00982e48123 0xdc613282b285cb 0xb0a1bac12d0831 0x7f616782d303fa) (w 0x2d21bec15105e5 0x3741e440b585ca 0x34600880d105cb 0x404098c1310299))) (q (q (w 0x53609182e28203 0xe060f081db0749 0xc421c5c0e90809 0x3a41514311814e) (w 0x8f411d83388547 0x8f6090811c8477 0x8bc1a681b1044d 0xf6a0d8c2370686)) (q (w 0x3a4191422780b6 0x19e033806e8687 0xb4a037c0f9061d 0xf72169c1290436) (w 0x4a41e5430f8252 0x94611c8250869b 0x67602c819d0451 0x9461f68251076d))))) (q (q (q (q (w 0xfaa1c6c0a704dd 0x8841d64285850a 0xe4611083aa871f 0x97c13081db071d) (w 0x101c1008106871f 0x9e420981df036e 0x41e20683870636 0x108a1ccc1db0819)) (q (w 0xe9613c839d85e6 0xefa08dc0490235 0x1141d4407f80fe 0x4de0a881368757) (w 0x67209ac1510269 0x92c192419d84a6 0x12602483be8497 0xd0a129c15b0621))) (q (q (w 0x54409d431182b6 0x93e127831e8277 0x4e218fc1530645 0x544177413982a2) (w 0xc8e0aa841a85df 0x6aa126c1570499 0x8c40fa820502ea 0x5ee0bd83fc82eb)) (q (w 0xff20d5c21b07cd 0x86c1e841f58492 0x4be09783a8840b 0x832069c0e901a5) (w 0x25c1d442318132 0x10c1188084864b 0x11c08f43438112 0x27600f809c808f)))) (q (q (q (w 0x3a412d841707a9 0x25410680de84b7 0x2561d4812f07aa 0xe7c13c80ef01ed) (w 0x254021809d07aa 0x81204ac157077e 0xd0c19240f78236 0xefc07b80950237)) (q (w 0xb5a04ac18502ae 0x8cc0a18271052a 0xe1c202836f0576 0x3de07482f30826) (w 0x4be0c181a302ed 0xeca021c043077d 0x4ac16c418580ba 0xc8c13881dd025a))) (q (q (w 0xe2c193836f083e 0x87410f80e905e6 0x2541ea83c901ee 0x68e12d83c881ef) (w 0xe92021c0430751 0x25c02183d5047a 0x25407b81a3011a 0x101406682488087)) (q (w 0x80419c82b505d2 0xe94209812d0256 0x7740ef82f306de 0xea207bc40d070e) (w 0x86c11083d1008e 0x11e04a83d501ee 0x256049808d0761 0xf1207bc2450459)))))) (q (q (q (q (q (w 0x46c02141a3811a 0x2341df4043808e 0x10e02380430237 0x7dc0b98203030d) (w 0x7de0f48370830f 0xeca0c3c1870321 0x11404e41918126 0x3fe01480fe8407)) (q (w 0x592021c06d0085 0x55418c416581d2 0x8860948314840b 0x102a11ec36102d5) (w 0x1b403c424580da 0x826036820880f3 0x97a12dc06d04c5 0x1b403b425f80da))) (q (q (w 0x896036822480ef 0x82a130c06d04c1 0x1b4114420b80da 0x98e036841e8453) (w 0x72a0e4c06d0391 0x1b421441cb80da 0xbce036838685b3 0xb4218ac06d065d)) (q (w 0x1b418d42d180da 0xc6e036839a8633 0x4ea16dc06d05b5 0x1b403a413b80da) (w 0xcbe036837c80eb 0x1032003c06d000d 0x1b4150434380da 0xa2603682888543)))) (q (q (q (w 0x8ba13bc06d04ed 0x1b418f422f80da 0x2460368090863f 0x7b21b0c06d0809) (w 0x1b412941ed80da 0x6c603681b084a7 0xe3a09cc06d0271 0x1b4188437180da)) (q (w 0xdf6036838a8623 0x41a037c06d00dd 0x1b41d2410780da 0xe2e036839c870f) (w 0xe62023c06d008d 0x1b41a8438f80da 0xe66036841686a3 0xc6a036c06d05f9))) (q (q (w 0x93c1fd42fd869e 0x8dc130424f8332 0x8cc16b439b83ae 0x14059822a85af) (w 0x35c06a8027001e 0x794189807900ee 0xcb40b58169020a 0x9e0f28304801f)) (q (w 0x4ea03cc15506f9 0x38c0e940b38176 0x35e0f4822881ab 0xb6a071c1e90449) (w 0x10ac16541058856 0x7220e9c2db06ae 0x90c16d41c9849e 0x8960ed825a83d3))))) (q (q (q (q (w 0x1c40b8808b04a9 0x8ae0b883688117 0x4ea0f4c1e90519 0x15c03b424381f2) (w 0xf40918125028e 0xb641ab836103ca 0x5141714123860a 0x1ce039833b026e)) (q (w 0x1d418a80530299 0xc1416f80f100e6 0x49400a801900e7 0x5a40b58123028e) (w 0xfba078c33f064e 0xfdc1fa83f303ee 0xb14105412387e2 0x4de18c834905e6))) (q (q (w 0x5620a6c1550635 0x5440364027804e 0x54601181d080db 0x56609e82d5056d) (w 0x97a0b4c21b0709 0x5cc0df41e58436 0x56e0ad836a82e7 0x3a069c15501a5)) (q (w 0x17c04d400f82ae 0x55e09483c08137 0x7240e5817b07f1 0xdc419f835482f7) (w 0x72609483da837f 0xf120e5c2fb00ed 0x1aa0fbc3e1007e 0xc841f1406b831a)))) (q (q (q (w 0x13c02883b6831b 0xee2028c2f707d2 0x2ec09c420b8292 0x89e11383de8273) (w 0xfaa0c0c18104d9 0xf8a127c3ed04ca 0x86c1a1418f831e 0x96e05d815a84ab)) (q (w 0x67a082c1050549 0x67e0da80cd0376 0xd0a0dac0e906ad 0x6ee074815503a6) (w 0x15403a802b0451 0x106202ac31b069e 0x4cc18a41b98372 0x7b20e9c0750682))) (q (q (w 0xb6c1b2826f0536 0x8d411b833084bf 0x7fe0ff83d8851b 0xc6a14dc2b907b1) (w 0xea200dc01b0396 0xe541f54035806a 0x7c60f883d88397 0xf6215bc2b707b1)) (q (w 0x10041ec41ef83de 0x83e10783d88573 0x61a0f9c1f307b1 0x8841ec4187854e) (w 0x5d615381748443 0x48a0acc15907b1 0x99413a4123854e 0x79c17e822884eb)))))))) (q (q (q (q (q (q (q (w 0x12c120829b0726 0xf5c18483cf0332 0x396031802501ca 0xe4c093808f0681) (w 0x61c02483ab0796 0x18c012818500e2 0x4f40c9814301ca 0x99414540498282)) (q (w 0xa841f5408f85b6 0x9e413740e587da 0xfac1c683da824f 0x77c173418587da) (w 0x9be1c783e48333 0x2ca145c0f90629 0x9c1e042a181f2 0xe1a153c3db07be))) (q (q (w 0x24c1de42c58436 0xb2e15d82b68127 0x59a16ac099073d 0x86c1a841678252) (w 0x66411742e78252 0x35600880d485ef 0x16600a805900ed 0xacc0bc81e70425)) (q (w 0x75c130421384da 0x9860f7817683af 0x8e417bc16305ed 0x8e607580ed0262) (w 0xe6217ec30f0369 0xc4407483e103b6 0x62c16642fd85fa 0x37a0c5c27d04da)))) (q (q (q (w 0x47c0b8807100fe 0x73203fc1550792 0x54c1e5807f0282 0xc6a08fc25500ff) (w 0x1fc182415380fe 0x16419d828c82ab 0xd0c17982fb03b2 0x7b20b8c07f0636)) (q (w 0xb6c1cb80d9016a 0x1fc17940b580fe 0x5ae03f816a81b3 0x45203bc07f00ed) (w 0x1fc08b411580fe 0x73603f8262822f 0x462089c07f0225 0x1fc16c411980fe))) (q (q (w 0x7b603f831483b3 0xb4212ac07f067d 0x1fc12e426380fe 0x9b603f831884bb) (w 0x1d213ec07f06d1 0x1fc1a1407580fe 0xa2603f8288851b 0xd82117c07f045d)) (q (w 0x1fc0d842cd80fe 0x41e03f81068363 0xe2a168c07f070d 0x1fc17642d980fe) (w 0xbb603f838e85b7 0x8f2179c07f06a1 0x1fc122423d80fe 0xc1603f8356848b))))) (q (q (q (q (w 0x3c2039c07f00e5 0x1fc0f440f180fe 0x4de03f813683d3 0xd020dfc07f037d) (w 0x1fc013431580fe 0x63603f818c804f 0x4120dac07f0369 0x1fc02a410580fe)) (q (w 0x97e03f825e80ab 0x74a00dc07f0035 0x1fc0b241d380fe 0xb9e03f82e682cb) (w 0xb120b3c07f02cd 0x1fc15342c580fe 0xa2e03f828a854f 0x23a137c07f04dd))) (q (q (w 0x1fc072408f80fe 0xc6603f835a81cb 0xbda02cc07f00b1 0x1fc11c42f780fe) (w 0x1fe03f82fc8473 0x14206ec0e101b9 0x7c4116405180e2 0x66e0cd833285fb)) (q (w 0xb0401780f50219 0x5bc17f81450256 0xbe056830d05c2 0x2b61b6811100e9) (w 0xb7c17781610269 0x3e4136815505d6 0x23e12f808e81eb 0x93416682f900d5)))) (q (q (q (w 0x13c08480d9045e 0x5c410e8330809f 0x54c17d80590676 0x3e007815480b3) (w 0xa6a035c25904c5 0xf22084c24503ce 0xeac04d410d81be 0x64408d80970752)) (q (w 0x26e0448084812f 0xc92088c1e3039d 0x8404d4045808a 0x1ac0844021808a) (w 0xf4c12082cb069a 0x1ac0c9818680d7 0x2240408021012e 0xa2a010c2d5008a))) (q (q (w 0x46a022c06f02c2 0xc441e440218042 0x1ae12083cb0042 0x7c1d480dd04ed) (w 0x9041e5806b0406 0x3e074800e80d7 0x20610a8087042d 0xd54036839b00b1)) (q (w 0x6f414f408784aa 0x87c12a836f058e 0x99a04bc257043a 0x4c401681c304d6) (w 0xcdc1af823b046e 0xb605082e9066a 0x3cc08a81eb0561 0x25c16780b7005a)))))) (q (q (q (q (q (w 0x9f41bb82550706 0x87c10c8155063a 0x31c10d83fb043a 0x25e14e82ce805b) (w 0x8bc04b82bf05ed 0x8740c68315005a 0x9541c18327021e 0x25e11e83c8805b)) (q (w 0x6c406b80c900ed 0x26e0a9834f05f6 0xa3205bc15705e5 0x86c08340c983be) (w 0x42608383e081bb 0x162098c30b0631 0x6541cd83db0496 0x87c0b8405982a6))) (q (q (w 0x7840e64087810e 0x8c06f413581de 0x72417940238792 0x21e043806c81bf) (w 0x1d401582bd01f9 0xba402982dd0672 0x4c0a3837705c6 0x4b40ee81df002e)) (q (w 0x3c03c822b0256 0x5e03881b50376 0x51c0a280ed0261 0x5400c807280a7) (w 0x3c40ec80eb01da 0xf940ed822e802b 0x14e02981668033 0x1340a480ad0115)))) (q (q (q (w 0xf92039c255064e 0xeea045c3e904a2 0xcac039820b010e 0x54c1a780510116) (w 0x402028c15505be 0x9d413f81ed0186 0x93c02c831f02ce 0xf941f681c907d6)) (q (w 0x954193810f07d2 0x8ac1b3826d06c6 0x144034819300e2 0xcdc11d81d680a3) (w 0x1660a580a105d2 0xa1410e82bf0471 0x72406f831f02ce 0xe0c023806987b6))) (q (q (w 0x64c1f48255064e 0x21e02183ca808f 0xa5c03b408b8326 0x51c00280b100ae) (w 0x108407081d3028a 0xf2418f812902ce 0x22c08780f900fe 0x54c17d8255064e)) (q (w 0x22e0c9826d05d6 0x60201cc0390135 0x8d415582a90316 0x2c15682290276) (w 0xd3c12a8383001a 0x36136836302a6 0x15417a83170341 0xdd202ac001003a))))) (q (q (q (q (w 0x6d41388145028e 0xe4006805500f2 0x1b40d881350006 0xf7c1138279004e) (w 0x64c12a836f07c2 0x15c0688076801b 0x5140a380050162 0x59c21080e103a6)) (q (w 0x3407c831f0252 0xbec12a83270086 0x64c13682eb02a6 0x11c143808b038e) (w 0xdbc10e8346800b 0x95400c82ed001b 0xfac14383e503b6 0x9e00281a70326))) (q (q (w 0x3b401e8145015d 0x540b3842101d6 0xfcc1f080f9063e 0x9b4175832f064e) (w 0x92c10e80ca802b 0xe60ed82ed048e 0x87c17b81990195 0x59c1798145043a)) (q (w 0xe41ee830f063e 0xa1c00b8043002a 0xcbc1b78355064e 0x140d38193004e) (w 0x5e0c98042800b 0x22c002805107b5 0x1a41f44027802e 0x11e12a8383064e)))) (q (q (q (w 0xa9c1ca817901a9 0xd8c03883e1031e 0x14013801704da 0x2fc00040518326) (w 0xb402b824300ee 0xbcc0a2803d006e 0x59c08a80eb01da 0x3e418f81290622)) (q (w 0x5c023813500a2 0x9541938027038e 0x9b4175815305f6 0x8fa000c193000a) (w 0x9fc10e80eb00b2 0x92c0d9831f02ce 0xf9400c83db04de 0xc9c1f683eb049e))) (q (q (w 0x9b41b1825506aa 0x3b4004802e8033 0xe540cd81b301d6 0x92c0ed8247020a) (w 0xf8c1ee818f024e 0x9e41b3825506aa 0x84a013c26d06c6 0xc410c802d04ca)) (q (w 0x454016c2f307a2 0x9c07c812905ce 0x1fc00c801504f2 0xde41b182eb002e) (w 0x1c4115836704da 0x41118193000a 0x42c139817e802b 0xa1410f800901d6))))))) (q (q (q (q (q (q (w 0x9fc18f816705ce 0x72406f81cb024e 0xfb41f5824f07b6 0xd8c12a8383064e) (w 0xc44029401984da 0xf8407c831f0252 0x9b41758255064e 0x87c0d980a8804f)) (q (w 0xa3408f822f03f2 0xbe0e381d503c6 0x7a40a28013033d 0x1e400782710146) (w 0xbc0a883c90602 0x49c1ca81790012 0xdbc1f183a1031e 0x71c038822b06ce))) (q (q (w 0xd8c0138255026a 0x74a004c19304da 0x3e409482e7005a 0x6401382790012) (w 0xd8c00a81c7002e 0x64c002826d06f2 0x2d2000c0010446 0x3340dc400580f6)) (q (w 0x4b40af8249054a 0x8e2004c2790256 0xc7c0b382850216 0x87402183db0392) (w 0xc9c1f483eb020e 0x64c00082550706 0x15c0528420801f 0x31c0a28133007a)))) (q (q (q (w 0xc7c094816703a6 0x9b41758255064e 0x540218226802b 0x64c007805b07fa) (w 0x4bc12383e4801f 0xbf415c81730466 0xd5408382190356 0x40c983eb04aa)) (q (w 0x86410783b8802b 0x6b411980d9048e 0xd540f882fd01ee 0x474084401984aa) (w 0x8fc10082630242 0x8b40f382090312 0x8cc0db8031007e 0x86c08f81e5026e))) (q (q (w 0x134111801907a2 0x54c1a5825506aa 0x4007804b002a 0xd4c142400f8326) (w 0x72418f831505a2 0x9541c1804307b6 0x560c983eb0002 0x660f080ef05b5)) (q (w 0xb619182210651 0xbe174837f03f9 0x5140a380290009 0x2ec09c80b30026) (w 0xbec1f983f500ee 0x160a980750036 0x814191800907e5 0x9541b783270036))))) (q (q (q (q (w 0x1dc0088287021a 0x432004c15305f6 0x1dc0088009000a 0x540c9815305f6) (w 0x4b407f4005801e 0x60c0d282608013 0xbec03b80110102 0x4e03a803102a6)) (q (w 0x7140e0809f00cd 0x4441de83af0286 0xe9c039803302ce 0x954193807107c2) (w 0x740ce83d28037 0x79c1ae82f504d2 0x87c108833702de 0xe540838219043a))) (q (q (w 0x5dc0bc81af0036 0x71c067807d0102 0x9b41b18153069e 0x4d401880030022) (w 0x2409d401b84aa 0xc040da8145028e 0x6c1e4831100f2 0x54000801303de)) (q (w 0xbec03b8075000a 0x3c0c9801702a6 0x57410d8108800b 0x3c000800507a2) (w 0x64c00b815305f6 0xf4406e81f6800b 0x4002807103fe 0x3c0c9801700ea)))) (q (q (q (w 0xbb4006822e8003 0x6dc065400584aa 0x234000400982da 0x36076816a8003) (w 0x32007c1db07c9 0x24117400d824a 0x87c064400983ba 0x23c0be80b88027)) (q (w 0x39413d80fb01e6 0xfac05381850232 0xd8c17583ed07b6 0xdbc004401584da) (w 0x80c1c0400984aa 0x60200bc1bf045e 0x9e411b82350026 0xd8c1f983f104ca))) (q (q (w 0xc4109401b84da 0xc741e380f905de 0x9b41bc836302aa 0xce06d83c8803b) (w 0xf2200fc01f0791 0x80c1e44037841a 0xfe04e83c8807b 0xf22012c0250791)) (q (w 0x8c41e440498092 0x5e00b83c8809b 0x282028c02107a1 0x2419b80eb0216) (w 0x5ac00682cf02ce 0xe0c028821d043e 0xcbc16282d1064e 0x43c0ab82790786)))))) (q (q (q (q (q (w 0x261438001078a 0x1616280510009 0x1084053837305c9 0xc7c013831d01c2) (w 0x11c07c810f02aa 0xfaa023c009021e 0x35c0fa4053858a 0xa441498295032e)) (q (w 0xd64025832b02c6 0xdbc1a782df0062 0xcbc0a9815503da 0x15607c80510252) (w 0x4a4023805100a6 0xf92023c009034e 0x4a41f5800f000a 0xc7c0708032800b))) (q (q (w 0xb52007c10f00fe 0x17c1ac4033807e 0xd401980a70126 0x7b4018800f00a2) (w 0x55418e84210252 0x154007403381f2 0x2414380050066 0xf41d14005808e)) (q (w 0xf4409a83910622 0x14c12a82d100a2 0x3e08781c907d6 0xb2019c0250011) (w 0xb613c810f0392 0x10ac0e881d50549 0x2f40d4838902f2 0x14404c81ab05a6)))) (q (q (q (w 0x29c074802d0042 0xfac0e482790066 0x71c0028001021e 0x3ac0a2802e805b) (w 0xc7c18a838301da 0xca017c12904aa 0x7ec00340358622 0xbfc1bd833d0586)) (q (w 0x5940a381450606 0x86c16282810506 0x98c1a58327000f 0x71c0a6825505b2) (w 0xd409480510436 0xb601680050066 0xeca019c0370219 0x6401940358292))) (q (q (w 0x241ea812904f2 0xce026810c8033 0x1fa00cc0090032 0xb60878019005a) (w 0xa8c12e82010379 0xa040b28007028e 0xd2c193836f0436 0x53412a82d904c6)) (q (w 0x2410d8129001e 0x1400c802d00a2 0xa40734005850e 0x2c00180c50182) (w 0x56c0e18113022e 0x3a40b280a704a6 0x2601883588007 0x12005c21b016d))))) (q (q (q (q (w 0x9e400e40058326 0x2c05b83d10432 0x41e283c302ae 0xb12005c005021e) (w 0x68c000801982ae 0x2e087800b00a2 0xd4037400f801e 0xffa00ec04b00be)) (q (w 0xdbc1aa83f50072 0x74116402984aa 0x5c0f283d0803b 0xacc0f3801c802f) (w 0x7607c826d06f2 0x99400e8233002d 0xd540878029004e 0x2c007802504aa))) (q (q (w 0x514216401d800a 0xc54055802b01d6 0xc740e182ef060a 0x954193800d02aa) (w 0x6c112819b0592 0xabc159825506aa 0xd9c07c826d06f2 0x43c013826504fa)) (q (w 0x9541aa801705ce 0x14012801d0052 0x112006c00f0016 0x214007c04b0062) (w 0x84044804d02ea 0x2140078082802f 0xe040bd400f8112 0x48c0078011003e)))) (q (q (q (w 0x9b41bc8153068a 0x9400b80f90042 0x14005800d079a 0x70a006c3110017) (w 0x244053825b02be 0x40c144400f81f2 0x34c10380b90566 0xbc413d80410076)) (q (w 0x6141f68015014e 0xc4c08783eb049e 0x9b41bc836302aa 0xa008c00b000a) (w 0x95419383ff0252 0x140aa831d0626 0x240fb40038016 0xa8400780f50096))) (q (q (w 0x14400880030176 0xc74189810f001a 0xe0c9800b02aa 0xf14002c279005d) (w 0x3bc00283a68013 0x241e8806b063e 0xb9c00183cd0002 0x14400c83c4800b)) (q (w 0xaec0b480928013 0xc0f982b70532 0x14401082550706 0x40048089009a) (w 0xb5a000c005021e 0x50c151825d052a 0x98c0b282bb000e 0xc169821b0252))))))))) (q (q (q (q (w 0x9541c1836f064e 0x402881530696 0x21c0c98005079a 0x8c1d040018326) (w 0xc9c04b8129026a 0x8ea001c09504aa 0x4c09581cd056a 0xc3c12381db04aa)) (q (w 0x25400183b3012e 0x9541aa832700c2 0x18c00040038002 0x1e02e8000800b) (w 0x2004c13d0001 0x53c000400b827e 0x3e0a08000801b 0x2008c3090001))) (q (q (w 0x5640004013851e 0x60248000802b 0x13a001c0430005 0xefc1ef83b50026) (w 0xcb40a1800d02ce 0xc006809502aa 0x34032400b8016 0x10c001800b0012)) (q (w 0xf4417383ca8007 0xc01980030002 0xc1c07140018086 0xe003804b0022) (w 0x22000c1930001 0x600080790286 0xd3c00140078236 0x3c028800502a6)))) (w 0xa80070002 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2522541 : (runProg 5 (evenMask 217) (s2522541,get4 s2522541 0) p2522541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h48 h55 h59 h61 h67 h69 h73 h95 h97 h112 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u84 := (R u82 (R u81 Z901 81) 82)
  have u90 := (R u82 (R u81 Z903 81) 82)
  have u32 := (R (R u81 Z3988 81) u96 96)
  have u33 := (R u81 Z3991 81)
  have u50 := (R u81 Z4003 81)
  have u114 := (R u81 Z4004 81)
  have u56 := (R (R u81 Z4010 81) u120 120)
  have u60 := (R (R u81 Z4014 81) u124 124)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z2134 34),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z773 u95 95) u111 111),(R u60 (R u56 Z2664 56) 60),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1293 18),Z3489,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z1769 u33 33),Z3854,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩,⟨⟨Z335,(R u60 (R u48 Z2242 48) 60),Z335,Z335⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1394,Z3596,Z1394,Z1394⟩,⟨(R Z1875 u33 33),Z3901,(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩,⟨⟨Z532,(R u126 Z2361 126),Z532,Z532⟩,⟨(R Z1048 u17 17),(R u60 Z2981 60),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),Z3665,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u98 Z1936 98),Z3964,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z654,(R (R u48 Z2459 48) u64 64),Z654,Z654⟩,⟨Z1182,Z3319,Z1182,Z1182⟩,⟨(R u32 Z1618 32),Z3784,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u56 (R u48 Z2031 48) 56),Z4044,(R u56 (R u48 Z2031 48) 56),(R u56 (R u48 Z2031 48) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z2191 u59 59),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z777,(R (R Z2721 u55 55) u61 61),Z777,Z777⟩,⟨(R u18 Z1303 18),Z3496,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u34 Z1800 34),Z3862,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R u1 Z420 1),(R Z2302 u61 61),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z936,Z2922,Z936,Z936⟩,⟨(R u60 (R u32 Z1401 32) 60),Z3616,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R Z1900 u69 69) u97 97),(R u81 Z3921 81),(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩,⟨⟨Z557,(R u63 (R u48 Z2388 48) 63),Z557,Z557⟩,⟨(R u18 Z1088 18),(R u60 Z3087 60),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u32 Z1503 32),Z3719,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z1982 u55 55),(R u81 Z3982 81),(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨Z671,(R (R (R Z2513 u17 17) u33 33) u50 50),Z671,Z671⟩,⟨(R u56 (R u32 Z1191 32) 56),Z3328,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R (R u32 Z1630 32) u64 64),Z3806,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2076,Z4055,Z2076,Z2076⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2219 u111 111) u123 123),Z300,Z300⟩,⟨(R u48 Z790 48),(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1344,Z3540,Z1344,Z1344⟩,⟨(R u98 Z1827 98),Z3880,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z512,(R (R Z2328 u111 111) u125 125),Z512,Z512⟩,⟨(R u18 Z971 18),(R (R Z2935 u59 59) u61 61),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z3632,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u34 Z1906 34),Z3940,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨Z628,(R u63 Z2396 63),Z628,Z628⟩,⟨Z1135,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z1135,Z1135⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3745,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2009 u111 111) u119 119),(R u81 Z3996 81),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨Z724,(R (R Z2619 u55 55) u59 59),Z724,Z724⟩,⟨Z1236,Z3339,Z1236,Z1236⟩,⟨(R u98 Z1735 98),Z3829,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2102,Z4104,Z2102,Z2102⟩⟩⟩,⟨⟨⟨Z318,Z2223,Z318,Z318⟩,⟨(R u48 (R u32 Z797 32) 48),(R u126 Z2787 126),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1367 u59 59),Z3572,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1866,Z3884,Z1866,Z1866⟩⟩,⟨⟨Z525,(R u48 Z2333 48),Z525,Z525⟩,⟨Z1027,(R (R (R (R Z2964 u89 89) u113 113) u123 123) u125 125),Z1027,Z1027⟩,⟨(R Z1471 u61 61),Z3641,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u34 Z1917 34),Z3949,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨Z633,(R u48 Z2448 48),Z633,Z633⟩,⟨(R Z1155 u55 55),(R u63 Z3246 63),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u63 Z1569 63),Z3762,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u48 Z2016 48),(R u81 Z4012 81),(R u48 Z2016 48),(R u48 Z2016 48)⟩⟩,⟨⟨Z749,(R u60 (R u56 Z2652 56) 60),Z749,Z749⟩,⟨Z1248,Z3456,Z1248,Z1248⟩,⟨Z1746,Z3837,Z1746,Z1746⟩,⟨Z2117,Z4114,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u98 Z2145 98),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z774 u95 95) u111 111),(R u60 (R u56 Z2665 56) 60),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1297 18),Z3491,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1777,Z3858,Z1777,Z1777⟩⟩,⟨⟨Z336,Z2276,Z336,Z336⟩,⟨Z924,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z924,Z924⟩,⟨(R u32 Z1395 32),Z3602,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z1880,Z3902,Z1880,Z1880⟩⟩,⟨⟨Z544,(R u126 Z2363 126),Z544,Z544⟩,⟨(R u18 Z1077 18),(R (R Z2990 u50 50) u62 62),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1500,Z3670,Z1500,Z1500⟩,⟨(R u98 Z1937 98),Z3965,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z660,(R (R u48 Z2460 48) u64 64),Z660,Z660⟩,⟨(R u32 Z1184 32),Z3321,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u32 Z1620 32),Z3787,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2041,Z4045,Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z2193 u59 59),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z780 32),(R (R Z2722 u55 55) u61 61),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u18 Z1306 18),Z3498,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u34 Z1801 34),Z3866,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u1 Z421 1),Z2320,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z937,Z2932,Z937,Z937⟩,⟨(R u60 (R u32 Z1407 32) 60),Z3617,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R (R Z1901 u69 69) u97 97),Z3924,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩,⟨⟨Z618,(R u63 (R u48 Z2390 48) 63),Z618,Z618⟩,⟨(R u18 Z1089 18),(R u60 Z3091 60),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u32 Z1512 32),Z3722,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z1983 u55 55),(R u81 Z3984 81),(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨Z694,Z2598,Z694,Z694⟩,⟨(R u56 (R u32 Z1197 32) 56),Z3333,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R (R u32 Z1631 32) u64 64),Z3813,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2086 u33 33),Z4059,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩⟩,⟨⟨⟨Z314,(R Z2220 u123 123),Z314,Z314⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1363 u59 59),Z3543,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u98 Z1828 98),Z3881,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z518,Z2329,Z518,Z518⟩,⟨(R u18 Z972 18),(R (R Z2938 u59 59) u61 61),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1453,Z3633,Z1453,Z1453⟩,⟨(R u34 Z1910 34),(R u81 Z3942 81),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z630,(R u63 Z2398 63),Z630,Z630⟩,⟨(R Z1151 u55 55),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z3756,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R Z2010 u111 111) u119 119),(R u81 Z3998 81),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z735,(R (R Z2620 u55 55) u59 59),Z735,Z735⟩,⟨Z1239,Z3341,Z1239,Z1239⟩,⟨(R u98 Z1736 98),Z3830,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R Z2112 u73 73) u97 97),Z4108,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨Z320,(R u60 (R u48 Z2229 48) 60),Z320,Z320⟩,⟨Z804,(R u56 Z2872 56),Z804,Z804⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z3575,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,⟨Z1868,Z3885,Z1868,Z1868⟩⟩,⟨⟨Z528,(R u48 Z2342 48),Z528,Z528⟩,⟨Z1038,Z2965,Z1038,Z1038⟩,⟨(R Z1473 u61 61),Z3642,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u34 Z1918 34),Z3951,(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩,⟨⟨Z634,(R u48 Z2453 48),Z634,Z634⟩,⟨(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R u63 Z1571 63),Z3763,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u56 (R u48 Z2019 48) 56),Z4034,(R u56 (R u48 Z2019 48) 56),(R u56 (R u48 Z2019 48) 56)⟩⟩,⟨⟨Z751,(R u56 Z2654 56),Z751,Z751⟩,⟨Z1251,Z3465,Z1251,Z1251⟩,⟨Z1763,Z3847,Z1763,Z1763⟩,⟨(R u34 Z2125 34),Z4119,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u98 Z2148 98),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R (R Z2699 u84 84) u114 114) u120 120) u124 124),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1299 18),Z3493,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1789,Z3860,Z1789,Z1789⟩⟩,⟨⟨Z346,(R Z2299 u61 61),Z346,Z346⟩,⟨Z926,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z926,Z926⟩,⟨(R u32 Z1399 32),Z3613,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z1881,Z3906,Z1881,Z1881⟩⟩,⟨⟨Z545,(R u126 Z2365 126),Z545,Z545⟩,⟨(R u18 Z1081 18),(R u126 Z2997 126),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u32 Z1501 32),Z3686,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u98 Z1938 98),Z3975,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2499,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1187 32),Z3325,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u32 Z1628 32) u64 64),Z3789,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2044,Z4053,Z2044,Z2044⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2198,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z2726 u55 55) u61 61),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1311,Z3500,Z1311,Z1311⟩,⟨(R u34 Z1810 34),Z3868,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z2325 u111 111) u125 125),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z938 u17 17),(R (R Z2933 u59 59) u61 61),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z3619,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3928,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩,⟨⟨Z621,(R u63 (R u48 Z2392 48) 63),Z621,Z621⟩,⟨(R u18 Z1094 18),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z1525 u62 62),Z3735,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R (R Z2005 u111 111) u119 119),(R u81 Z3986 81),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨Z695,(R (R Z2615 u55 55) u59 59),Z695,Z695⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3335,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u34 Z1719 34),Z3823,(R u34 Z1719 34),(R u34 Z1719 34)⟩,⟨Z2091,Z4060,Z2091,Z2091⟩⟩⟩,⟨⟨⟨Z315,(R (R Z2221 u111 111) u123 123),Z315,Z315⟩,⟨(R u48 Z795 48),Z2753,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R Z1364 u59 59),Z3553,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u98 Z1836 98),Z3882,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z522,(R u48 Z2330 48),Z522,Z522⟩,⟨(R u18 Z981 18),(R (R (R Z2959 u113 113) u123 123) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1469 u61 61),Z3635,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u34 Z1911 34),Z3944,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z631,(R u63 Z2401 63),Z631,Z631⟩,⟨(R Z1153 u55 55),(R u128 (R u126 Z3216 126) 128),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3758,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2011,(R u81 Z4006 81),Z2011,Z2011⟩⟩,⟨⟨Z747,(R (R (R (R Z2642 u83 83) u113 113) u119 119) u123 123),Z747,Z747⟩,⟨Z1241,Z3384,Z1241,Z1241⟩,⟨(R u98 Z1739 98),Z3831,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2114 u73 73) u97 97),Z4109,(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨Z323,(R u60 (R u48 Z2235 48) 60),Z323,Z323⟩,⟨Z808,(R u56 Z2878 56),Z808,Z808⟩,⟨(R (R (R Z1392 u83 83) u95 95) u123 123),Z3579,(R (R (R Z1392 u83 83) u95 95) u123 123),(R (R (R Z1392 u83 83) u95 95) u123 123)⟩,⟨Z1872,Z3886,Z1872,Z1872⟩⟩,⟨⟨Z529,(R u48 Z2344 48),Z529,Z529⟩,⟨Z1039,(R u60 Z2968 60),Z1039,Z1039⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3644,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u34 Z1922 34),Z3955,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z647,(R (R u48 Z2456 48) u64 64),Z647,Z647⟩,⟨(R (R (R Z1180 u83 83) u95 95) u119 119),Z3317,(R (R (R Z1180 u83 83) u95 95) u119 119),(R (R (R Z1180 u83 83) u95 95) u119 119)⟩,⟨(R u63 Z1572 63),Z3773,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u56 (R u48 Z2025 48) 56),Z4038,(R u56 (R u48 Z2025 48) 56),(R u56 (R u48 Z2025 48) 56)⟩⟩,⟨⟨Z755,(R u60 Z2655 60),Z755,Z755⟩,⟨Z1254,Z3467,Z1254,Z1254⟩,⟨Z1766,Z3848,Z1766,Z1766⟩,⟨(R u34 Z2131 34),Z4127,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z2185,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z776 u95 95) u111 111),Z2700,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1302 18),Z3495,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3861,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨(R u1 Z417 1),(R Z2300 u61 61),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z935,Z2912,Z935,Z935⟩,⟨(R u32 Z1400 32),Z3614,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z1892,Z3912,Z1892,Z1892⟩⟩,⟨⟨Z548,(R u63 (R u48 Z2385 48) 63),Z548,Z548⟩,⟨(R u18 Z1087 18),(R u60 Z3085 60),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u32 Z1502 32),Z3704,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z1958,Z3976,Z1958,Z1958⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1190 32),Z3327,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R u32 Z1629 32) u64 64),Z3803,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2064,Z4054,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z2217 u111 111) u123 123),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z789 32),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1341,Z3524,Z1341,Z1341⟩,⟨(R u98 Z1826 98),Z3875,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z469,(R (R Z2326 u111 111) u125 125),Z469,Z469⟩,⟨(R Z940 u17 17),(R (R Z2934 u59 59) u61 61),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3620,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z1905,Z3934,Z1905,Z1905⟩⟩,⟨⟨Z622,(R u63 Z2394 63),Z622,Z622⟩,⟨Z1129,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z1129,Z1129⟩,⟨(R u126 Z1536 126),Z3739,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2008 u111 111) u119 119),(R u81 Z3994 81),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z721,(R (R Z2616 u55 55) u59 59),Z721,Z721⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3337,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3826,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2093,Z4103,Z2093,Z2093⟩⟩⟩,⟨⟨⟨Z317,(R (R Z2222 u111 111) u123 123),Z317,Z317⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2778 u50 50) u62 62),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1366 u59 59),Z3564,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1852,Z3883,Z1852,Z1852⟩⟩,⟨⟨Z524,(R u48 Z2331 48),Z524,Z524⟩,⟨(R u18 Z983 18),(R (R (R (R Z2960 u89 89) u113 113) u123 123) u125 125),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R Z1470 u61 61),Z3639,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u34 Z1916 34),Z3945,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z632,(R u48 Z2446 48),Z632,Z632⟩,⟨(R Z1154 u55 55),(R u126 (R Z3228 u125 125) 126),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3760,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u48 Z2013 48),(R u81 Z4008 81),(R u48 Z2013 48),(R u48 Z2013 48)⟩⟩,⟨⟨Z748,(R (R (R (R Z2646 u83 83) u113 113) u119 119) u123 123),Z748,Z748⟩,⟨Z1247,Z3385,Z1247,Z1247⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3835,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2115 u73 73) u97 97),Z4111,(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨Z334,(R u60 (R u48 Z2240 48) 60),Z334,Z334⟩,⟨Z814,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z814,Z814⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),Z3594,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩,⟨(R Z1874 u33 33),(R u81 Z3899 81),(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩,⟨⟨Z531,(R Z2354 u62 62),Z531,Z531⟩,⟨Z1043,(R u60 Z2969 60),Z1043,Z1043⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),Z3663,(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,⟨(R u98 Z1932 98),(R u81 Z3962 81),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z648,(R (R u48 Z2458 48) u64 64),Z648,Z648⟩,⟨(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),Z3318,(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R u32 Z1617 32),Z3774,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u56 (R u48 Z2028 48) 56),Z4040,(R u56 (R u48 Z2028 48) 56),(R u56 (R u48 Z2028 48) 56)⟩⟩,⟨⟨Z761,(R u60 Z2656 60),Z761,Z761⟩,⟨(R Z1259 u17 17),Z3488,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z1768 u33 33),Z3849,(R Z1768 u33 33),(R Z1768 u33 33)⟩,⟨(R u34 Z2132 34),Z4153,(R u34 Z2132 34),(R u34 Z2132 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2522541 ok2522541)

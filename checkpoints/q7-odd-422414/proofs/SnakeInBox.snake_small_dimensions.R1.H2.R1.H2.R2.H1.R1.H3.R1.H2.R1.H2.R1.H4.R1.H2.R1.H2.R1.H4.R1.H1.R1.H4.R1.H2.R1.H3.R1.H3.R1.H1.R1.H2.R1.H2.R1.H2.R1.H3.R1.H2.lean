import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2522839 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16912449656) (lf 548871) (lf 548871)) (lf 58827831894059) (lf 14564368533) (lf 3506491)) (node (lf 14026940557) (lf 102816485367955) (lf 139103053766861) (lf 3506547)) (node (lf 7969822190145161560200) (lf 139100906021045) (lf 129758144315562) (lf 10469916700)) (node (lf 6509830173) (lf 5436448843) (lf 68726792364093) (lf 983094))) (node (node (lf 1237127) (lf 7315365933) (lf 66526426882073) (lf 3162439)) (node (lf 12013707411) (lf 16443220149) (lf 1585320401323032608) (lf 3416479)) (node (lf 102815008792731) (lf 680003) (lf 9298240007368016167116) (lf 10604134430)) (node (lf 1008894837821505680) (lf 1663175) (lf 3227907) (lf 1876035))) (node (node (lf 1269899) (lf 3154468903) (lf 121510733439179) (lf 3440987)) (node (lf 117110136283283) (lf 3825541145) (lf 893029) (lf 128652524994576)) (node (lf 1286173) (lf 1630343) (lf 132507057856721) (lf 15704809578)) (node (lf 1482915) (lf 15101206673) (lf 3424537) (lf 14630559834))) (node (node (lf 11745353873) (lf 7583703057) (lf 68725718605853) (lf 3342691)) (node (lf 87421443301523) (lf 103366643826842) (lf 66528037642281) (lf 10201481240)) (node (lf 157232243359766) (lf 15638143177) (lf 66528306159669) (lf 15369355310)) (node (lf 1384489) (lf 119860996235410) (lf 3326247) (lf 16108003440)))) (node (node (node (lf 1335431) (lf 129205167038635) (lf 9003002018649834406036) (lf 3375425)) (node (lf 97317584773257) (lf 4094074931) (lf 123709890928797) (lf 3342709)) (node (lf 32437539397651) (lf 139100905971869) (lf 68726792478765) (lf 10940039198)) (node (lf 6509830161) (lf 7315628109) (lf 1711436585126035516) (lf 119859250413626))) (node (node (lf 22541666230281) (lf 15906218155) (lf 66526426767385) (lf 3260747)) (node (lf 14161207443) (lf 1396146674501828630) (lf 123709890896033) (lf 83572547584016)) (node (lf 102814874558603) (lf 696393) (lf 925803) (lf 11678277678)) (node (lf 352291) (lf 53331750395921) (lf 3326211) (lf 983107))) (node (node (lf 13624369291) (lf 11879702695) (lf 120960977617050) (lf 3277149)) (node (lf 954862087519248530) (lf 12416516248) (lf 1941733) (lf 138548129792016)) (node (lf 121506572230797) (lf 7047028807) (lf 132506990739632) (lf 1335410)) (node (lf 1482925) (lf 132505178579089) (lf 3408159) (lf 14630666330))) (node (node (lf 1302667) (lf 132503030849705) (lf 53332555702301) (lf 3342697)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 1925227) (lf 10469269532)) (node (lf 18144022470681) (lf 1663051) (lf 112434676557187076642734132) (lf 11677925422)) (node (lf 7046832169) (lf 5973385299) (lf 3244337) (lf 1876088)))) (node (node (node (lf 89070240874630) (lf 6862972516324592599178) (lf 1540279456911376406) (lf 3506497)) (node (lf 1812127763) (lf 7852236853) (lf 139103053717661) (lf 3424633)) (node (lf 50029859659795) (lf 1135011022027194524) (lf 139104396091627) (lf 10603749406)) (node (lf 88521357598865) (lf 14832771277) (lf 139104597409980) (lf 128655343566906))) (node (node (lf 92919001391241) (lf 12684992653) (lf 119311240331416) (lf 3342675)) (node (lf 7748434236364146507923) (lf 3825655861) (lf 123709823844512) (lf 95667175669776)) (node (lf 120407194820755) (lf 1876169) (lf 1974385) (lf 1335363)) (node (lf 1400995) (lf 12396716465226405969936) (lf 3547567) (lf 827478))) (node (node (lf 918820095555379338) (lf 3288719405) (lf 53332555817045) (lf 3440993)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 15638225063) (lf 10200989720)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 64329148424243) (lf 16912769148)) (node (lf 1368103) (lf 132506252353681) (lf 3178789) (lf 128657893703776))) (node (node (lf 1433735) (lf 797232803100295312) (lf 105181121517887267174711324) (lf 3244399)) (node (lf 88520954929289) (lf 8389107771) (lf 7181459499) (lf 102265050841116)) (node (lf 18144022437905) (lf 14698520779) (lf 134705476960436) (lf 704566)) (node (lf 12416524455) (lf 7852499029) (lf 3359031) (lf 15704408170)))) (node (node (node (lf 4764917767) (lf 4094009387) (lf 53332287348809) (lf 3195205)) (node (lf 5570256915) (lf 12685090997) (lf 9298167940976408625308) (lf 3187075)) (node (lf 85231410240267290920763402) (lf 175925887369248) (lf 139104127639725) (lf 10604027934)) (node (lf 123705863938201) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 138550948364346))) (node (node (lf 2885902347) (lf 1433647) (lf 1558296054712647754) (lf 3490135)) (node (lf 99516071190675) (lf 8120639543) (lf 13060772240729089523746) (lf 9664380944)) (node (lf 120409073868947) (lf 125358554317000) (lf 7584161873) (lf 14631067738)) (node (lf 434217) (lf 15101206729) (lf 3457297) (lf 933974))) (node (node (lf 1187979) (lf 3288702993) (lf 68725718605909) (lf 3162467)) (node (lf 30238650327047) (lf 103916399583387) (lf 1859751) (lf 119856968712216)) (node (lf 1302559) (lf 15638012103) (lf 1666395090623021106) (lf 11677646894)) (node (lf 10846928731713944436742) (lf 63228026216531) (lf 3309861) (lf 138553498501216))) (node (node (lf 10035389090458612408332) (lf 63225610002451) (lf 139103322218715) (lf 3482023)) (node (lf 7969714099905612644488) (lf 8389107741) (lf 130307900137643) (lf 123155772080156)) (node (lf 53328528793617) (lf 14698504331) (lf 1693419988130136120) (lf 1876022)) (node (lf 11879653513) (lf 16443416787) (lf 3522871) (lf 16107110512))))) (node (node (node (node (lf 9518817198302440800262) (lf 90068884478223274941366282) (lf 16443482325) (lf 3522875)) (node (lf 14026940553) (lf 98968060313746) (lf 121510733389981) (lf 3539315)) (node (lf 1269787) (lf 103916399599773) (lf 129207784521898) (lf 10469965852)) (node (lf 2214797329) (lf 6241755211) (lf 1711436585663037532) (lf 16912449590))) (node (node (lf 1368199) (lf 11879686315) (lf 66526963769429) (lf 3211591)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 1585320401054597152) (lf 3441021)) (node (lf 120407194837147) (lf 811075) (lf 8855504637150434525356) (lf 10604183582)) (node (lf 1008894837687255184) (lf 13960298694) (lf 3260675) (lf 15704342595))) (node (node (lf 1400971) (lf 1360113478899417126) (lf 121510733373595) (lf 3490139)) (node (lf 99516339658901) (lf 8120639513) (lf 958565) (lf 131951059927056)) (node (lf 86322065875085) (lf 1646665) (lf 132507057856689) (lf 16107044899)) (node (lf 1417385) (lf 16174948497) (lf 3522841) (lf 15369715802))) (node (node (lf 1302673) (lf 91882494582086001678942224) (lf 68725987057749) (lf 3178857)) (node (lf 87421443301511) (lf 103366643761306) (lf 13282160193960214593576) (lf 10201530392)) (node (lf 10805829787) (lf 14564270217) (lf 68727329415253) (lf 128654538260526)) (node (lf 3288670247) (lf 14228807826) (lf 3309867) (lf 933989)))) (node (node (node (lf 1204363) (lf 102816082649227) (lf 48934106587159) (lf 3408193)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 139103322218701) (lf 3252619)) (node (lf 32437539397643) (lf 139100905906333) (lf 68727060930637) (lf 95668115193886)) (node (lf 88521357631641) (lf 14027432139) (lf 139104664527069) (lf 123157785346106))) (node (node (lf 9740205152083657228297) (lf 12685025453) (lf 123709622493337) (lf 3342667)) (node (lf 12013756563) (lf 1396146674501730326) (lf 123709622460577) (lf 85771570872336)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 925743) (lf 442403)) (node (lf 417827) (lf 62128917192777) (lf 3350935) (lf 16912449603))) (node (node (lf 86321394720907) (lf 11745452199) (lf 120960977551514) (lf 3318163)) (node (lf 1237015) (lf 1531963) (lf 2007269) (lf 85772107743256)) (node (lf 121508719763613) (lf 5973352521) (lf 1085497268139327664) (lf 983075)) (node (lf 1876141) (lf 132506252353737) (lf 3440927) (lf 14630715482))) (node (node (lf 1433739) (lf 132503030849681) (lf 68725987057693) (lf 3244397)) (node (lf 84628054252200188107210760) (lf 4094124085) (lf 7315742819) (lf 10940022812)) (node (lf 18144022470673) (lf 58829979623499) (lf 139104664330421) (lf 138550143057966)) (node (lf 3825541129) (lf 6241820755) (lf 3162419) (lf 16912449637)))) (node (node (node (lf 1543577607) (lf 8633859947400709554314) (lf 1540278906820018198) (lf 3522881)) (node (lf 3422740499) (lf 12416622771) (lf 139103053652125) (lf 3449251)) (node (lf 32437673615371) (lf 4094107697) (lf 132507057873101) (lf 10603905054)) (node (lf 123705863954585) (lf 15906513101) (lf 139104597278908) (lf 131953878499386))) (node (node (lf 110511187435657) (lf 15906349229) (lf 123159866572952) (lf 3359063)) (node (lf 1220629) (lf 66524279136309) (lf 123709823778976) (lf 9664118800)) (node (lf 102815008776331) (lf 1745101) (lf 7584194665) (lf 704547)) (node (lf 1466531) (lf 15101206733) (lf 3383707) (lf 1876054))) (node (node (lf 918828891648401546) (lf 3288719401) (lf 53332555817037) (lf 3490145)) (node (lf 30238650327059) (lf 1414163272302936090) (lf 1908935) (lf 102264782405656)) (node (lf 8117414157133615939724) (lf 7047028745) (lf 1666395641519816786) (lf 11677384750)) (node (lf 30239724216359) (lf 8855446076609772716176) (lf 3195173) (lf 131956428636256))) (node (node (lf 1433759) (lf 1080961228892078224) (lf 105181121531399715324264476) (lf 3285391)) (node (lf 119307817394327) (lf 68723570860061) (lf 7181262891) (lf 10469531676)) (node (lf 2214846489) (lf 15772262603) (lf 66528305946681) (lf 14630469686)) (node (lf 11342766217) (lf 6241820693) (lf 3408183) (lf 15704457322)))) (node (node (node (lf 4765048839) (lf 7315234859) (lf 66526963769431) (lf 3227973)) (node (lf 5570453523) (lf 12416622741) (lf 1843297) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 175925618933792) (lf 139104396091597) (lf 15369224222)) (node (lf 123705863938193) (lf 14027415751) (lf 3162371) (lf 704579))) (node (node (lf 5033385995) (lf 26941189349415) (lf 1558296054712647706) (lf 3539287)) (node (lf 117108257235091) (lf 66524279136297) (lf 128658163130530) (lf 119856431841296)) (node (lf 120409073868939) (lf 1630279) (lf 7584161841) (lf 15033720928)) (node (lf 10773348927599370633250) (lf 16174948553) (lf 3522833) (lf 983126))) (node (node (lf 10671497351) (lf 7583703085) (lf 51133398294557) (lf 3195235)) (node (lf 47830836371463) (lf 102816351084699) (lf 127558517047462) (lf 123155503644696)) (node (lf 1288047087694594070) (lf 14564335817) (lf 2007157) (lf 119858445107246)) (node (lf 11745435815) (lf 102157552558725185994768402) (lf 3326245) (lf 15704342629))) (node (node (lf 10035389090458612408328) (lf 92484965266054652776169490) (lf 123709890977949) (lf 3359091)) (node (lf 7969822190145161576596) (lf 68723570745373) (lf 129758144512202) (lf 15369207836)) (node (lf 6509830175) (lf 15772246155) (lf 1693419987324829752) (lf 15704342582)) (node (lf 15637815465) (lf 14295916693) (lf 3359035) (lf 138554572243056))))) (node (node (node (node (lf 1138823) (lf 102816082665643) (lf 14832803989) (lf 3277117)) (node (lf 11879587985) (lf 1482805) (lf 139103053766813) (lf 3178869)) (node (lf 32437673631771) (lf 139100906021037) (lf 1941613) (lf 138548935098396)) (node (lf 53328528744465) (lf 6241787981) (lf 1711436585663037500) (lf 12482797626))) (node (node (lf 1630343) (lf 12684992683) (lf 66526963769417) (lf 3342663)) (node (lf 10403111059) (lf 31339772796951) (lf 123709890961617) (lf 3539325)) (node (lf 102814874558611) (lf 598083) (lf 9298226494919463764140) (lf 138549069316126)) (node (lf 1335331) (lf 1712209) (lf 3285391) (lf 16107044931))) (node (node (lf 1663115) (lf 97318524510375) (lf 120410684874907) (lf 3539291)) (node (lf 117108525703317) (lf 12416614568) (lf 1876195) (lf 9664610320)) (node (lf 103914386186389) (lf 5436416071) (lf 132507057660081) (lf 16107462768)) (node (lf 1482921) (lf 132506252353741) (lf 3244315) (lf 128657491050586))) (node (node (lf 1433745) (lf 132503030849709) (lf 53332555767837) (lf 3211625)) (node (lf 83573018345606) (lf 846779546229620890) (lf 16175145161) (lf 138548666662936)) (node (lf 87971601793174) (lf 15638012041) (lf 68727597867093) (lf 131953073193006)) (node (lf 7046766631) (lf 14631461010) (lf 3326251) (lf 1876082)))) (node (node (node (lf 1335435) (lf 129205167055019) (lf 1540279456911474758) (lf 3440961)) (node (lf 1204243) (lf 4094107701) (lf 123709890863261) (lf 3375481)) (node (lf 50031738724379) (lf 851282596235411612) (lf 68726792233005) (lf 10603642910)) (node (lf 88521357631633) (lf 14832738507) (lf 139104127525053) (lf 12483076154))) (node (node (lf 84122371432583) (lf 11879686285) (lf 123709622395033) (lf 3211601)) (node (lf 14161240211) (lf 1396146124410372118) (lf 123709823844560) (lf 86871082516496)) (node (lf 120409073885339) (lf 1679561) (lf 876591) (lf 1335350)) (node (lf 811043) (lf 53331750363153) (lf 3449251) (lf 14630469718))) (node (node (lf 95118293082253) (lf 96768768688294) (lf 120410617757850) (lf 3375457)) (node (lf 30238650343447) (lf 33539064487963) (lf 1908963) (lf 86871619387416)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 132506990543024) (lf 1335416)) (node (lf 1876149) (lf 123709085524113) (lf 3490079) (lf 138553095848026))) (node (node (lf 11745353863) (lf 132503030833297) (lf 68725718556701) (lf 3309933)) (node (lf 84628054252200188107194376) (lf 4094124077) (lf 7315742763) (lf 95667980976156)) (node (lf 2214846493) (lf 58829979607051) (lf 138554908639444) (lf 12482723894)) (node (lf 7046897705) (lf 7852433491) (lf 3277107) (lf 16913309820)))) (node (node (node (lf 4764803079) (lf 8633913990596238000266) (lf 1777753) (lf 3547567)) (node (lf 5570224147) (lf 12685058227) (lf 8265136760400524181660) (lf 3506553)) (node (lf 50029859659787) (lf 175925887434800) (lf 132507057873069) (lf 119857371365406)) (node (lf 123705863954577) (lf 14027432077) (lf 139104060407996) (lf 12483182650))) (node (node (lf 900812294115631238) (lf 15906218125) (lf 1794139) (lf 3408215)) (node (lf 10182981059645553156114) (lf 3825655849) (lf 123709555343520) (lf 102264245534736)) (node (lf 120407194820747) (lf 1876173) (lf 7584194641) (lf 1335382)) (node (lf 1859747) (lf 16174948557) (lf 3522823) (lf 15704342614))) (node (node (lf 10671497355) (lf 3288719377) (lf 68725987057755) (lf 3514795)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 1908903) (lf 10201096216)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 1666395641519816754) (lf 102266258800686)) (node (lf 30239724199943) (lf 1728595) (lf 3227941) (lf 15033319520))) (node (node (lf 783713206245867654) (lf 1466419) (lf 123709890978005) (lf 3309935)) (node (lf 119309428072601) (lf 8389107765) (lf 130307900334283) (lf 10469687324)) (node (lf 53328528793625) (lf 129207314784459) (lf 1693419988130267224) (lf 15033172022)) (node (lf 15637749927) (lf 14564368595) (lf 3424567) (lf 138554169589866)))) (node (node (node (lf 9666409167489918369799) (lf 4094042157) (lf 53332287348761) (lf 3293509)) (node (lf 10134659219) (lf 16443187381) (lf 1585320401323098192) (lf 3375485)) (node (lf 87421711769747) (lf 581699) (lf 139104396091565) (lf 128653464518686)) (node (lf 123705863905425) (lf 1712331) (lf 3187075) (lf 14630469699))) (node (node (lf 5033517067) (lf 3288719403) (lf 1558296054712582170) (lf 3359067)) (node (lf 99516339626131) (lf 66524279136281) (lf 827491) (lf 123154966773776)) (node (lf 6862900449933387776138) (lf 1468213065706651654) (lf 7583965233) (lf 1876003)) (node (lf 1384611) (lf 14027399313) (lf 3277077) (lf 16912449622))) (node (node (lf 11745239175) (lf 3288670225) (lf 68725718605901) (lf 3228003)) (node (lf 47832447049751) (lf 846779546229620890) (lf 1908841) (lf 128653061865496)) (node (lf 157232310509594) (lf 15638077641) (lf 68727597867123) (lf 123156980039726)) (node (lf 11745419399) (lf 102158438020455122562727954) (lf 3162407) (lf 15705350250))) (node (node (lf 9731940489) (lf 92487031301390908245950482) (lf 139103053766869) (lf 3391859)) (node (lf 7969822186296669536392) (lf 95509714816837451367415836) (lf 129758144512170) (lf 128653330300956)) (node (lf 2214830105) (lf 129207314768011) (lf 2072701) (lf 16107044918)) (node (lf 15637881001) (lf 14832836821) (lf 3391803) (lf 983154))))) (node (node (node (node (lf 1204359) (lf 129204361732267) (lf 16443416725) (lf 3350935)) (node (lf 14027202705) (lf 3825639475) (lf 139103322218709) (lf 3309941)) (node (lf 50029859676187) (lf 139100906021021) (lf 68726792478797) (lf 10603487262)) (node (lf 6509830169) (lf 7315529805) (lf 1711436585662906428) (lf 12482953274))) (node (node (lf 1122313) (lf 11611234445) (lf 66526963769369) (lf 3162443)) (node (lf 12013723795) (lf 1396146674501828646) (lf 123709890961569) (lf 3383707)) (node (lf 120407060603027) (lf 630857) (lf 9298240007367613317292) (lf 11677319203)) (node (lf 319523) (lf 62128917192781) (lf 3293443) (lf 933955))) (node (node (lf 11476885643) (lf 11879702699) (lf 120960977617098) (lf 3244381)) (node (lf 954862087250813074) (lf 12416614552) (lf 1908965) (lf 9664659472)) (node (lf 121506572230805) (lf 5973286983) (lf 132506990739664) (lf 933923)) (node (lf 1876137) (lf 123709085556881) (lf 3359007) (lf 131956025983066))) (node (node (lf 11745353867) (lf 97318524493969) (lf 68725987057741) (lf 3309929)) (node (lf 86871553228934) (lf 102816283967642) (lf 16175145129) (lf 86871887822876)) (node (lf 1318945) (lf 8560262142083443769480) (lf 112434676543674628493180980) (lf 11677876270)) (node (lf 3825606697) (lf 1744981) (lf 3359023) (lf 983141)))) (node (node (node (lf 1335443) (lf 129205167022219) (lf 1540279456911474710) (lf 3473729)) (node (lf 1543675923) (lf 7852204085) (lf 139103322218653) (lf 3408249)) (node (lf 32437673615379) (lf 1135011022429913260) (lf 110016382146554406048989228) (lf 102265185058846)) (node (lf 123705863954589) (lf 15906480331) (lf 139104597410012) (lf 15369453626))) (node (node (lf 92919001325703) (lf 15906250925) (lf 123159866671304) (lf 3162451)) (node (lf 14161436819) (lf 1515577) (lf 1013430876934635680) (lf 10939924496)) (node (lf 102815008776339) (lf 1745097) (lf 201218144944174) (lf 12482723875)) (node (lf 1368227) (lf 62128917192721) (lf 3514795) (lf 15033172054))) (node (node (lf 112710479126669) (lf 1450033) (lf 1810525) (lf 3408225)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 15638225095) (lf 95667712540696)) (node (lf 8117288054694580748428) (lf 5436416009) (lf 132506722107568) (lf 16912449571)) (node (lf 1026919682631073954) (lf 132505178546321) (lf 3522847) (lf 15369764960))) (node (node (lf 1302663) (lf 132503030800529) (lf 68725718491165) (lf 3211631)) (node (lf 101715094462613) (lf 4094124061) (lf 7181459531) (lf 10469425180)) (node (lf 53328528793629) (lf 12175328511995280900106) (lf 138554908639412) (lf 548918)) (node (lf 11879653543) (lf 6241853525) (lf 3326259) (lf 131957099724906)))) (node (node (node (lf 2617434119) (lf 3288703019) (lf 53332287348821) (lf 3178821)) (node (lf 3422773267) (lf 16443154611) (lf 9298154428528259072156) (lf 3539321)) (node (lf 50031738740763) (lf 175925887434784) (lf 139104127639757) (lf 123155906297886)) (node (lf 88521223381137) (lf 15906611405) (lf 1139544861982818492) (lf 12483231802))) (node (node (lf 1812045835) (lf 8707709976289488486540) (lf 51133398278171) (lf 3424599)) (node (lf 86321931657363) (lf 3825655833) (lf 1859683) (lf 9664225296)) (node (lf 120409073901723) (lf 1876181) (lf 7584194609) (lf 14630469667)) (node (lf 368681) (lf 14027432081) (lf 3293449) (lf 16107044950))) (node (node (lf 11745239179) (lf 7583703087) (lf 53332555816989) (lf 3539297)) (node (lf 47832446984211) (lf 103916399648939) (lf 1859783) (lf 10201251864)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 1666395641519685682) (lf 11677491246)) (node (lf 10846892702916925472774) (lf 63227757764691) (lf 3260709) (lf 15033368672))) (node (node (lf 1187857) (lf 63225878470707) (lf 123709890977997) (lf 3342703)) (node (lf 6789122479188201341064) (lf 8389107757) (lf 130307900334251) (lf 119857237147676)) (node (lf 2214846481) (lf 15772377291) (lf 1693419988130267192) (lf 827446)) (node (lf 12416589993) (lf 14832804051) (lf 3506487) (lf 16107061360)))) (node (node (node (lf 10134560903) (lf 7315267629) (lf 66526426882121) (lf 3342661)) (node (lf 10403094675) (lf 12685058197) (lf 1585320401323098144) (lf 3391869)) (node (lf 87421711769739) (lf 614467) (lf 139104127393965) (lf 131951999451166)) (node (lf 725166411895472272) (lf 1712327) (lf 3195139) (lf 15033172035))) (node (node (lf 10403029131) (lf 3288719399) (lf 1558295504352788506) (lf 3391835)) (node (lf 117108525670547) (lf 8120639541) (lf 860261) (lf 15369109520)) (node (lf 8043492070650799079562) (lf 1646791) (lf 62129722695729) (lf 15704342563)) (node (lf 1417379) (lf 16175079633) (lf 3326229) (lf 123159932829786))) (node (node (lf 1187975) (lf 7583703081) (lf 51133398229021) (lf 3309923)) (node (lf 47832446984199) (lf 103366643826858) (lf 66528037642313) (lf 131951596797976)) (node (lf 157232310509590) (lf 14027399305) (lf 66528306159701) (lf 11677769774)) (node (lf 783718705347707014) (lf 120410819158163) (lf 3309863) (lf 16107044965))) (node (node (lf 11879456909) (lf 92487031319405306755432466) (lf 121510733455517) (lf 3424627)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 1062978719843958954) (lf 131951865233436)) (node (lf 2214830097) (lf 1053962173263995018) (lf 68727329235005) (lf 933942)) (node (lf 1400875) (lf 16443449557) (lf 3440955) (lf 16912449650))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200e13082570d61 0x171a402c35b0671 0x202630488078d4e 0x1a9c304480b82b6) (w 0x203e08b815a901b 0xc6c309c5b10c25 0xc6c2d786109023 0x1a4c34848138b9a)) (q (w 0x15dc40bc60d102b 0xc6a40dc31b1033 0x45c3c5481d84c2 0x179e35385e6903f) (w 0x20860af88070d19 0x1a44411c6930ca1 0x209e2bc84a3104b 0x1932414c17b0945))) (q (q (w 0xb0c2bc482b900e 0x16b43488578905b 0x17ee35385fa905f 0x20c62bc88170635) (w 0x111a419c52b0eb1 0xe2c402483586ee 0xedc1de8338906f 0x173e2d885ce9073)) (q (w 0xc6a41dc11702ba 0x115c37f483d84ae 0x14f4251483f8f8e 0x37440748418636) (w 0x1bfa422c17b1087 0x45c0ae484785de 0x5ec0bb86bc9093 0x213629487929097)))) (q (q (q (w 0x17442f5c6990bd5 0xa9a13ec1bb04fa 0xbc418a484f8572 0x214e022850090a3) (w 0x5d442ac0cd02bd 0x21662fd860890af 0x14442a3485b859e 0x1bdc1bb86fc90bb)) (q (w 0x12cc1fa883690bf 0x218622584490962 0x218e18c880902bd 0x193a432c42d0969) (w 0x12d2433c69f0d42 0xc1c1704869877e 0x21b639a801090d7 0x1a72437c0730ea5))) (q (q (w 0x195432948718b66 0x12d2439c6110ca7 0x16b42fa48758796 0x171a43bc2ab0beb) (w 0x20ac25045c790e2 0x1a7c350860a90f3 0x18f243ec31910f7 0x21fe326863d8d4e)) (q (w 0x17f2440c5af0c01 0x220e2e485fd8d42 0x42440c8810c85 0x18f434e47398e72) (w 0x221e24287d8910b 0x42444c7510021 0xee419c473b8e76 0x12d424584871117))))) (q (q (q (q (w 0x11dc445488d8962 0x122c1d984b29117 0x2234216842b0672 0x122c2438338911f) (w 0x12041b8844a9123 0x225643983189127 0xce244bc0730eb5 0x1a9c2f848998766)) (q (w 0x227640b85789137 0x182244fc6130631 0x16bc2fb48a19136 0x1324265858e9147) (w 0x229e3498636914b 0x22ae20888a98b96 0x1a34456c6a70c65 0x22c62fa85ca915f))) (q (q (w 0x42459c0a501cd 0xae43dd472d8e5a 0x120419c48b58ee2 0x1dc420d8780916f) (w 0x22b432648b98eea 0x1a7e350869e9177 0x18ca2d7c5af0b99 0xae43eb45cd901a)) (q (w 0x16942f646338eea 0x73a2d2c5d704fe 0xcaa39ac7b30e6a 0x1d440e7480d8c2e) (w 0x14ac27147518fda 0x6ec2d585da917b 0x176e07081648b57 0x83412648bf825e)))) (q (q (q (w 0x230e10685009183 0x592462c5fd0be5 0x4c400848c78262 0x232e350863e9193) (w 0x233e21d88cd8c6a 0xce2468c3d90875 0x234e25983a3071a 0x1d6446ac8ab02bd)) (q (w 0xecc46948d78e16 0x1c7c294871c91b3 0xbc4177870491b7 0x1c04177879491bb) (w 0x1bb417c876a91bf 0x1bf417c87f491c3 0x204e409815e91c7 0x322394c7290021))) (q (q (w 0x32604f8405028e 0x239637c81070f7d 0x239e1ad83610a9d 0x23a63f7852d0ec9) (w 0x23a429585290ec5 0x1d6420d876891d3 0x23b629687d091d7 0x11843df48ef8eba)) (q (w 0xd9a478c6f90fb2 0x1402479c3bb09ca 0xf4a47ac2250466 0xb1a47bc32f0666) (w 0xc6a163c2c9038a 0x1a4c33f42c984aa 0x19ea47cc5ff0cff 0x23ee30486a78d4e)))))) (q (q (q (q (q (w 0x23f60e181c90589 0xc5a47fc1f704e1 0x240e2c3890190f6 0x17ca482c87b0b0d) (w 0x19ea483c67d0d42 0x16b4351487190e2 0x14922d6c6910b0e 0xa6417049098992)) (q (w 0x1a7c347490b8526 0x243e34c859a921b 0x15e2488c4dd0aed 0x157439149138abe) (w 0x19f6350867c922b 0x1ee43de855d0f75 0x16cc33d8554922f 0x246630482750cf7))) (q (q (w 0xc6248dc3630069 0xae43f9491d8c12 0x245648a8724923f 0x166e2ce859b0005) (w 0x16762d985f10551 0x12622d9c55d0aad 0xba418b45f187ee 0xadc15c86e29243)) (q (w 0x1e5c10087689247 0x249615c87528403 0x180a493c3bb0671 0x15742c345b18b62) (w 0x10c02285028c07 0x24ae15c831a9253 0x164a496c51109f9 0x163a497c55b05d2)))) (q (q (q (w 0x9dc2ac49318a22 0x22de23e88b69267 0xaa249ac3ff0ae1 0x164a450c3171142) (w 0x112249bc44f0ab6 0x231416749398272 0x1654150858e918b 0x24f613b82d09277)) (q (w 0x151a49fc3f907c5 0x14142a3494189ca 0x2516127854e9287 0x18ba4a3c4030b29) (w 0x252630b862f8d32 0x15e24a5c32b07b6 0x1a64313494d8ab6 0x232646487ca8c4f))) (q (q (w 0x12b2445c4751115 0x1cc394494f877e 0x225c098895180de 0x15ea44bc1650082) (w 0x137426d495389ba 0x1d9412a86c292ab 0x11dc19c49579006 0x256e1fe833892b3)) (q (w 0x12ca4aec1c904e5 0xefc2a6495f831e 0x258e23a895892c3 0x15744b2c4210af1) (w 0x25a62ad857692cf 0xe8a44cc3b91131 0x243c30b496b877e 0x42487c32b0006))))) (q (q (q (q (w 0xf2c19c41bd837a 0x12d41c884b08797 0x25b619683330862 0x25be259835b0961) (w 0x163a4b8c2e90b29 0x225424f497387fe 0x25d61d784a2912b 0xe8a4bbc193117d)) (q (w 0x11e42c9497986ee 0x25f62c9876a92f7 0x103a2d2c5a50375 0x20ac24f497f9152) (w 0x11341c684489303 0x2616067815a9307 0x572350c6a10b91 0x163a4c3c2d11106))) (q (q (w 0x22c40af49898466 0xc5a4c6c2a91317 0x227418b498f85f2 0x14961cb8524913b) (w 0x18fa4c8c13705c1 0x10ac19c463f8d42 0x13742a746a1885a 0xc6c2bd8993849e)) (q (w 0xf141e549958586 0x151c1178524878b 0xa8416f43cb8a9e 0x20ac2514297852e) (w 0x56a415c15d0a4b 0x115421e4997820a 0x10ec43f849e9333 0x154c32a86809337)))) (q (q (q (w 0x14ec2bb499d8c86 0x16a4303862a933f 0x18e24d0c00306de 0x22c415448a39146) (w 0x127a4d1c15b1163 0x57a31bc6371046 0x56a411c40f1152 0x22ac0ad45258a4a)) (q (w 0x1bb24d2c0dd1157 0xc1c37649a78302 0x115422b876b1353 0x113c22a897d1357) (w 0x187e30f832a92fb 0x16224d6c9250af1 0x59c0b2487b90f6 0x18e632a8638935f))) (q (q (w 0x26c632b8613131d 0x26522fcc6150bf1 0xe8a4d9c6090d1a 0xbcc16849b5804a) (w 0x26e6031870a936f 0x3740ad49bb8d62 0xe5c1c984ac937b 0x196434c8616937f)) (q (w 0x229c20746178656 0x186c19549c18ca2 0xdd423b84468c37 0x271608b843c9387) (w 0x271e20888bb0939 0x15d230ec61d0655 0x249418b49c9904a 0x5ec0c489ba9397))))))) (q (q (q (q (q (q (w 0x41c4d487549377 0x252419549a9822e 0x190a4e6c3dd1293 0x37415446438caa) (w 0x273e06284088cab 0xc5a4d8c9b1093d 0x3743a949d1902e 0x12cc1fe84b493a7)) (q (w 0x275e23a883493ab 0x1a4634986911359 0x15d24d6c3730671 0xe9425149d989ba) (w 0x27760b4898493b7 0x15b20efc1af03bd 0x132c2b8456d8996 0x12ee0da84ba8ae3))) (q (q (w 0x842141c1b30505 0x6c410a42118362 0x84e0d88212842b 0x148a2b7c4cb0add) (w 0x132429345238992 0x148626485208a4f 0x24d24a8c06912a1 0x6a410149358996)) (q (w 0x80e25f84e28353 0xdba271c4c30acd 0x130c2b4436f863e 0x9fe0d5827e8acf) (w 0x143a13dc1ab04f5 0xc841ee450f8982 0xf6e19083da87bb 0x75a0ecc1a703b1)))) (q (q (q (w 0xc7419e41d7834e 0x12e60d684b8867b 0x23ca2b4c4bf1179 0x1d3446448bd867e) (w 0x9f60d5827c9193 0x2362479c31f1341 0x169c00148d9865a 0x16a62d480028b4f)) (q (w 0xa2cfc59f0005 0x168c00145a18b42 0x762da801c8007 0x6ea2d1c5d10375) (w 0x17540dd45b58ba6 0x174e2eb81ba8ba3 0xcaa0ddc5d90375 0x19c4297432b8c32))) (q (q (w 0x175e337852e8bab 0x14ba2ecc6750a5d 0x1a4c2e0452f8cee 0x16e633c85b88b83) (w 0x170a2ddc6150b75 0x185400e45c38c2a 0x185634c8658803b 0x177230cc6990c41)) (q (w 0x1a6c32d45dd8d32 0x167e34d859e8c43 0xcaa2dac69b0b69 0x1a2c32e432b8d36) (w 0x168634585a08cb3 0x186a2e8c68b0ba1 0x19cc314461b8d16 0xe33980028c53))))) (q (q (q (q (w 0x16da2e9c6730ba5 0x192c2d345b78c96 0x1876325861c8b4f 0x17822dfc6070b7d) (w 0x181c2f245e18c0e 0x17be30385ee8bcb 0x422d4c6070b51 0x70400841af835e)) (q (w 0x6d60da80108383 0x420d2c1a50021 0x6cc00841b18362 0x6fe0df80108367) (w 0x42303c7310021 0x1d24008464b8e12 0x19763a280108cb7 0x42337c6eb0021))) (q (q (w 0x1d0400846718e9a 0x4635780108ce7 0x73a004c009039d 0x3c0e7400d801a) (w 0x12f419184b8801f 0x12e626284ba839f 0xe8a25dc33511b1 0x4344db46758676)) (q (w 0x3400481b28cef 0x1a2e17783168cf3 0xc6a349c2c3131d 0x89418846998586) (w 0xb8411282128d37 0x2c05686af85ce 0x1c2631f815c8dd7 0x1cc62bc88af081d)))) (q (q (q (w 0x10fa3a0c1071379 0x5743854745919a 0xe8c022837e8e93 0x153c11789088e9b) (w 0x18fc21f48d98a8e 0x26de11985229343 0xbdc2d549df8b26 0xbc4161831693c3)) (q (w 0x2796210899493c7 0x54c04e829f018d 0x198204ec165029e 0x66c25940c78b52) (w 0x279e24683c702a7 0x171e2c485c702b9 0x15ea4f4c24f0631 0x13744f5c31b102e))) (q (q (w 0x27b62a68547049e 0x3400780090e51 0x27c6083898493df 0x10ea4f9c5050b05) (w 0x233420749f5910a 0xf6421080cf0876 0x27e6299857693ef 0x184c40a899f0629)) (q (w 0x23842c386a50d46 0x1574244844f124a 0x121c3b587670ed2 0x267e3b287610672) (w 0x23844fdc905131d 0x113c4ea892502ce 0x1dac2ae84890dda 0x5fc4fd49fd890e)))))) (q (q (q (q (q (w 0x34439849fb91c2 0x1ac449289fa8e63 0x1574376844f07a2 0x1da44cf89fd0ed6) (w 0x1d8419c8489090e 0x18fc21d499f8ece 0x4344fa858693f7 0x154421d49f585e6)) (q (w 0x27fe2c3867713fb 0xc6a500c809062d 0xb0c067840f0b9a 0x200c367870b0842) (w 0x59c0cd8199031e 0x1b3c08389f69407 0x27de0ca819d0e16 0x281625b850509f5))) (q (q (w 0x268a503c3f90b25 0x21f42c34a0984ee 0x21f62ae846105f2 0x8a42934a0b82fe) (w 0x283e27d8503141b 0x67430986930d9d 0x21f42c388030d4a 0x59c2ae846105f2)) (q (w 0x2846068840e8d27 0x1c2c0c986cf0842 0x182440388ad0e82 0x200c3a989250636) (w 0xf6450186ed0782 0x1d643b3876502ce 0x1da44cf84ad0962 0x285601181ae9427)))) (q (q (q (w 0x1d4c398c2bd0e61 0x103c2e68314942f 0x1d4c1e080d11006 0x1dac2c982e90586) (w 0x267c4ea8a170aba 0xffc20a87650ed2 0x1d641ec842b0d9e 0x1d9c3b083391426)) (q (w 0x16b62d685788b9b 0x286620780d10ea5 0xba418b8609115a 0x1a4c3b582c30b26) (w 0x17340b38a030dda 0xffc3ac86cf07b2 0x1d9450984150856 0x1da44cf87610672))) (q (q (w 0x187433345cd8ece 0x33c0b888229427 0x267c4a74a1b8842 0xce41df89d4943b) (w 0x15e250fc5cd0ec2 0x184c3468317125e 0x19b2497c63b115a 0x80a336c50f0c3a)) (q (w 0x73a2dac5b50cca 0x118448240c7818e 0x157450b4905931e 0x2886034837e942f) (w 0xcec067896b0e16 0x24bc288840d081e 0xb0c4f68a170ed6 0x12ac3ac86cf07b2))))) (q (q (q (q (w 0x59c50e84150856 0xce421a85cd143e 0x1d9c3b4899f0ec2 0x17361bb844a8957) (w 0x161250bc83511d1 0x1a9c34f8553140a 0xc641bb86090c16 0x59c2ae82f911d2)) (q (w 0x2876081815c940b 0x18241bb88070896 0xba411983190a46 0x28143b5897b0b1e) (w 0x285c1ea83f9140b 0x664401870b0dda 0x1084367819d0326 0x1d9c4cf87610672))) (q (q (w 0x1c2a50fc1670eca 0x59c0c98803140a 0xf5450186ed0782 0x23a2501c765142e) (w 0x40c2258a0586ee 0x103c31d85cf130a 0x25443854a23819e 0xf7c50186cf1446)) (q (w 0x287c50b83d507f2 0x12c425681670eb2 0x1d9c4cf87610672 0x1044da87289407) (w 0x280c3b44445888a 0x3f2501c4ab0eb6 0x253c5014a1f806a 0x5c44c24a03933e)))) (q (q (q (w 0x205430489949447 0x2542512c5cb100e 0x28944c2870b0262 0x285c1df84b302ce) (w 0x1d6422486cf0206 0x280c20a83f50856 0x1d8419c84ab0eb6 0x27d2255c769133e)) (q (w 0x4c4394499f88c2 0xbc444e49f5826a 0x277e4ef858e9407 0x26f2507c377141d) (w 0x14542a44a178206 0x118408689fe944b 0x41c230843a93ff 0x200c34c86ce944f))) (q (q (w 0x165234cc1670332 0xa842b84a298542 0x1a660cd86989457 0x151a4cec99d0871) (w 0x28ac2ca4a2d89ba 0x1d844f74a2b8b1e 0x113c4d5859493df 0x28be0f682029357)) (q (w 0x124e24884930671 0xff44b94a318b2a 0xc5a519ca2b12e7 0x19ac2874a35830e) (w 0x160c26e89428a1f 0x73c2aa466b8aea 0xd641aa8546946f 0x15341ae854886ab)))))))) (q (q (q (q (q (q (q (w 0x28e6127831a86bb 0x15d42bd828f09c5 0x104404a83dc9477 0x28bc2bc4095881a) (w 0xcac3328a2f8aea 0x16c05487288ccb 0x11242258165008a 0x186c3238470947b)) (q (w 0x154c04d83da88e3 0x24842c9409b8aaa 0x191e1938a2e8c37 0x248618b8873093d) (w 0x112a04dc9490135 0x127a4a4c13b06fa 0xa541414a3f9382 0xb9c521c2e31483))) (q (q (w 0xd6c1b0885c948b 0x292609482e2948f 0x292e22580ad07c5 0xccc23b83751386) (w 0x29361e284b29387 0x1baa527c0cf0821 0x139446c4a51815e 0x20543354a53865a)) (q (w 0x11fc19c466b8d3e 0xe5c506447f8906 0x28f2241c4fb0a06 0x13ea506c123031a) (w 0xe444024a3d8a26 0x144c2a34a5587fa 0x292e525844694af 0xc6252cc2f1062d)))) (q (q (q (w 0xc142ca4a5b85e2 0xc042c94a5d8a32 0xb8c055828294bf 0xc2c2ca4a6185be) (w 0x9c2532c51914c7 0xccc2554a678446 0xf1442e4a69865e 0xc2418589ee94d7)) (q (w 0x115c53286ec93df 0xf1452b4a6d889e 0x29be1ad8a5294af 0x115c2c989ef0dd9) (w 0x21cc2514a71889e 0x269e4f789a694e7 0x128a53ac0cd02b5 0xe4419c4a778ca6))) (q (q (w 0x160c1d2894294f3 0x1154326869d093a 0x29ee28e85909287 0x27fa33ac3690ce9) (w 0x45c4dc49ff85e6 0x103433a84389373 0x292a33ac8ad0c7a 0x120e50784830666)) (q (w 0x1d2253ec3f51069 0xdc45254a7f92a2 0x1894193833c9503 0xec04885a911e6) (w 0x103421c843b0032 0x27d43a44327881e 0x10341ea844d0206 0x18961d189b50676))))) (q (q (q (q (w 0x15323a4c2290421 0x16439449f589f2 0x189c1b7472980be 0xa2c2b34627901a) (w 0x1532145c5530ab2 0xfe441a4a8384da 0x107450843f98806 0x120e1bb84829423)) (q (w 0x2832542c47f0895 0x1ac4376870b090a 0x28360c4818102f6 0x103c20680190679) (w 0x15d42998582950f 0x145c5154a898aba 0xf641934a8b8672 0x250e4ec8942864f))) (q (q (w 0x19ae327866b0ca1 0x25cc21749d9893e 0x250a546c511148e 0xff453e49438d1a) (w 0x2a3e19f83a294fb 0x29f4525842f14aa 0x20545444a9186ee 0x127432786510d3e)) (q (w 0x15ec29d831a9513 0x28f61b98a3c9527 0x112c222c0ad0889 0x161a54ac377106a) (w 0x2b453f486790ce 0xddc41a844b0206 0x2096412849e952f 0x125254cc32b0c45)))) (q (q (q (w 0x27cc3b54a9b865e 0x96c12f85aa93e7 0x97e083815c84b7 0x15d251cca390a9d) (w 0x14d429c8583121a 0x1c2a29ac55d1512 0x1a443284a1d943a 0x2a262a882a88d23)) (q (w 0x17e406882bd1422 0x2a7632688ad0cae 0x1da254fc0dd02bd 0x283418d4aa1924a) (w 0x1d6c550857b0a76 0x22b431e8815064e 0x195c32686510c26 0x1d9c3b487270eae))) (q (q (w 0x13a43ae88eb0eb2 0xf6433a4a0d8eca 0x2a8e4dd849e9543 0x1d9429a876b141a) (w 0x1d7447587670ed2 0x21744f98546941b 0x12742ba83a509ba 0x27ce326868d0d3a)) (q (w 0x88414685ab0a5d 0x1c9c3af85830b0e 0x193c34f853109d2 0x20542bc857503da) (w 0xfe449842218ca2 0xc9c3ad452f916e 0xed41dd83390a5e 0x1374110876b10ba)))))) (q (q (q (q (q (w 0x1d8432888150aea 0x22b427487270eae 0x2a8c3b389f30c7a 0x22b427483268443) (w 0x26ec31249f38c7a 0x1d6c1bb88b70776 0x19342e788ad13e6 0x1c9c3ab87610cae)) (q (w 0x7ec4d346258ece 0x12741d2885d0a9a 0x24c42c88625093e 0x156c2ae876b0a22) (w 0x1d9c3b48a0d0442 0x8863ae88eb0eb2 0x1d4c1528349138d 0x141c1f385550cca))) (q (q (w 0x15d42bc833909d6 0xe941da83bb0b06 0x19ac353869f102a 0x1d84326864f0ca2) (w 0x157429887570ebe 0x23a43b1876b1546 0x15ea283c7670eb2 0x166c152880d0692)) (q (w 0x13bc1b5836d0ab2 0x103c21c801901ae 0x186a152c3d9081a 0x137451c83bb116e) (w 0xdae3b089250af6 0x1c2c44b80e112a1 0x1d6c1b5816702f6 0x157c54e86cf054a)))) (q (q (q (w 0x20543a986910ab6 0x184c456863d0d4e 0x1d7c32b864d0ca2 0x23a43b187270eae) (w 0x1d9c11085071546 0x1d7447587590ed2 0xa961c6895a8443 0x249a1b5c3730745)) (q (w 0x25cc19c4507876a 0x10ba30dc511148e 0x272a312c32d0666 0x18f4193472785d2) (w 0x127c3268897915a 0x1c26384843a924f 0x1a1a2f6c5ed04f5 0x106c25149a78c3a))) (q (q (w 0x272e2e7815e938f 0x19942ba834911ad 0x5643ab875f1042 0x1ca447b48d78a62) (w 0xddc2258a4b015a 0x113c4748a95106a 0x1d7411084550eb6 0x173c54b48f78ed6)) (q (w 0xe943ae84a30cae 0x23ac110844f152a 0x15d41a6866493e7 0x1996326868d0946) (w 0x1da42ae89d311ad 0x1d74110846708c6 0x1d9c47b876b0eb2 0x228246bc75d11d6))))) (q (q (q (q (w 0x1d5247bc2f104ee 0x1b3c37582c31406 0x9d40b2818b12a2 0x1a9c20785570196) (w 0x1da42ae8665115a 0x23a429887570ebe 0xddc22483d50eb2 0x1d6c22781230896)) (q (w 0x1bb43b388d70e16 0x1154231846708d6 0x23ac3ae876b0442 0x215c3a946eb8eba) (w 0x235e174831890af 0x26a405b819702a1 0x1c2c42b815d0d9e 0xdec108485780c6))) (q (q (w 0x26ac4d4c4fb09fa 0x200a4d5c51114da 0x18f418c843f1372 0x274e32b864d0c26) (w 0x25c13d89b90d61 0x15644ba82bf0572 0x19f43288841087e 0x18d445386131196)) (q (w 0x18640e78a870c76 0x187c40685ef0c2a 0x25e1ec87570ebe 0x274c04b83ab0945) (w 0x164c4be82e90eaa 0x8842288453089e 0x1bac27483d90eba 0x137c4e484a29083)))) (q (q (q (w 0x21042ad80970756 0x114c1d183690ed2 0x1d643ae822108a2 0x1d94274875b0ece) (w 0x18c50e8856812f 0x186454343ab8e52 0x24942bd4729901a 0x22b439484df1083)) (q (w 0x1d5c110845308a2 0x19343b487650ebe 0x1d9c3ad875907b2 0xe942518651102a) (w 0x1ac204bc75d012e 0x173c32889750756 0xcec206863b114e 0x115c376844f012e))) (q (q (w 0x1d641ec875d0442 0x1d94375875b0ece 0x184c12788d6812f 0x154c27386830a92) (w 0x12dc2ca855b13de 0x25c4d585111262 0x88422b86ed089e 0x1d9c3ac83d90eba)) (q (w 0x28aa04bc6eb0eb6 0x25121d5c3330a36 0x29c446b84df89ce 0x184c332855b0b26) (w 0xcec206863b115a 0x1d5c3af83ab0e9a 0x23a43b48531089e 0x25c110845308a2))))))) (q (q (q (q (q (q (w 0x1d643b3875b07b2 0x210204bc75d0dd6 0x205420687290692 0x128c3268651115a) (w 0x1da43ab875f074a 0x8842288453012e 0x1d9c3ac83d90eba 0x25e3ae88eb0eb6)) (q (w 0x210604b89f30eb9 0x29fc0ae81310e15 0x1c9c2c948578206 0x199633288d78ab6) (w 0x19342518529070a 0x1d5c3af88070c12 0xf5c42087630eba 0x88422787670eb2))) (q (q (w 0x112442b87690dd6 0x25c110844f07aa 0x11a4232872887af 0x62c19c86ed0686) (w 0x1c2c4a8816507be 0x112406580dd0d9e 0x22b442b840f1422 0x1d5c3af8761100e)) (q (w 0x7bc0ef4465889e 0x139426d854f03bf 0x254403783df0672 0x215c2248a9f0e16) (w 0x1d4c1d183710ec2 0x156c3318a2e90af 0xd1419e85930c32 0x103c206872701be)))) (q (q (q (w 0x128c42b85cb114e 0x1194304864d0d1a 0x1da43a988e90a62 0x113c3ae83a306e2) (w 0x1d6437580970442 0x25e1eb88410972 0xeac19c83e70cc9 0x23a429483850ed2)) (q (w 0x22b430986510946 0xcfc206863b114e 0x1d7c3b080970676 0x884227875d0eae) (w 0x21043b187590dd6 0x235c348409787ae 0x128c32b86130ed2 0x113c3ae8097074a))) (q (q (w 0x1d7447586eb0442 0x163c1c989b6812f 0xccc29142218b26 0xc5c148857687af) (w 0x224c222844688cb 0x2a54474444586e2 0x19961ec840e8c33 0x25e3ae89bb012d)) (q (w 0x1d9a348c3d90819 0x1724465843907b2 0x1d6438580cf02be 0x18c1b4870b02e6) (w 0xd5c367875b0746 0x12ac350844f08f6 0x226425a89e70966 0x25c0cd876114d2))))) (q (q (q (q (w 0x1c9e2ae889c8dd7 0x1d761d1833b0d21 0x1d7e06783d91045 0x1d6c3b384150eb2) (w 0x239c25547638d9e 0x112c3b2824f06e2 0x184c09686990636 0x15e417886970eaa)) (q (w 0x1da4161855d0e4e 0x1b3c0b384ad082a 0x29a444c84b30332 0x1c2c3b187670ec2) (w 0x12cc0b3818f0332 0x25c5348899095a 0x1cc234cc76b0ec2 0x1d4c3b3855d07b2))) (q (q (w 0x1da420a876b0eb6 0x11ec3ac86a10d9e 0x226434c848d096a 0x1d8e3b0809714d2) (w 0x210621c88cd0825 0x1da242bc33b12d5 0x1ac43ac83d91436 0x1b3c3b3870b0eb6)) (q (w 0x11ec3b1818f0332 0x1a6637580970d32 0x1c2c4a8897712d9 0x232c4ff8a270eaa) (w 0x1a7431d86350b62 0x1d641ec86750d22 0x105424b84bb0676 0x29a444c84b50966)))) (q (q (q (w 0x1d6c2308761012e 0x12ee34c86ed0ed6 0x23842c3855d0ed1 0x1d641ec86750d3a) (w 0x25c5348899082a 0x1dac3ad84610ec2 0xb4a33ac6990dda 0x1a4c3b446b19102)) (q (w 0x1dac3ad84bb0eca 0x1a4e34c80970dda 0x1da4375c24f10f9 0x125c4df86930a9a) (w 0x12ec0b38675095a 0x25c53488990eb6 0x1dac34c86ed0ec2 0x19d650283a28977))) (q (q (w 0x23a2349c4ab06ae 0x226434980971386 0x12ec3b0809714d2 0xd5c4bc88d88d27) (w 0x29a444c84ab06c2 0x11dc54046998ec2 0x29a434986990e17 0x19d2349c4bb012e)) (q (w 0x12b423b84ab067e 0x1d8453488990d26 0x2a3a33ac0970976 0x29a444c869986ee) (w 0x12ac33a8a530ec2 0x12ec34984ad08ee 0x1d8404b8a691132 0x11dc52544bb8ece)))))) (q (q (q (q (q (w 0x19d64488a8a88ef 0x59c161892f1431 0x1da420a84bb0966 0x1d641ec842d0d9e) (w 0x1d8404b8a691132 0x19044538a188d27 0xda4349844f0872 0x1d6436783a307b2)) (q (w 0x226433a842d06ae 0x25c25d876114d2 0x1d32349c767082a 0x1a4c47446cf86ae) (w 0x15c42cc46938eb6 0x67413881c90456 0x15342a381fb0862 0x12ac448851b0966))) (q (q (w 0x12ec3b08a691132 0x291c3a64755812e 0x1d543b1c32d06ae 0x25c53488990d26) (w 0xc6a349c4bb0ec2 0x10e43228613124a 0x200c19f83a306d2 0x1da43ac83d913ee)) (q (w 0x113c25a81670eb6 0x123c37687671122 0x29a444c8693095a 0x1d9425d80970ec2) (w 0x22442728a6a8eab 0x29a444c8693095a 0x1d5404b87610976 0x1d5419f874c8eab)))) (q (q (q (w 0x1a4c25688910916 0x12ec3b08a691132 0x11e430c4693812e 0x29a444c84bb0d26) (w 0x136a30cc0970ec2 0x239c042827103de 0x12ac28e836106ae 0x12e430c84451456)) (q (w 0x11e454a84b3095a 0x29a444c84bb0d26 0x1d7a04bc0970ec2 0x3344c6444582e2) (w 0xce41cb85468957 0x186605783e28977 0x10ea349c479129d 0xc1c3774755821a))) (q (q (w 0x1d6e22a84570f06 0x26c23b0c11d0e59 0x11ac44a476588d6 0x14ac437476985f2) (w 0x200e16187808ed7 0x1df2466c20d05cd 0xbe43c148d78a56 0x47e08f876091c3)) (q (w 0x1bba3b0c87b14b5 0x14a43bd487b82fe 0x2496295875291d7 0x1dea4a2c20f05cd) (w 0x44c2d449518a5a 0xbd418b410f821e 0xa3c2c34113857e 0x168a147c2f5062e))))) (q (q (q (q (w 0xce215fc25104a6 0x6ea2d4c48d0912 0xb9a4bec25104a6 0x1cb24d5c2e3052a) (w 0x26c63bc800f001a 0x123424588e10ddd 0x117422c8a9891c3 0x18f44568327150e)) (q (w 0x15742a9432787b2 0x14a446c877c88b3 0x1dcc1d183770ef6 0xd84196857d08aa) (w 0x136a22ec35b06ae 0x14b43a984b90492 0xd8442e877b11ce 0x1ca246cc35b06ae))) (q (q (w 0x114422989751176 0x1dcc359817907b2 0x1dc454880650e1a 0x1ddc3b787790ed6) (w 0x1d4c24d8343082a 0x14a43bd877f0a56 0x11743c188d90efa 0x8c12481de88bb)) (q (w 0x136c3be854f03bf 0x26de3bd84b90a52 0x1ca442e83a70ef9 0x26742ae855f0f06) (w 0x2a1c3118621039e 0x10e424e8641114e 0x1dcc55083d90c9a 0xda44db84e91522)))) (q (q (q (w 0xe8c3bf87810ee2 0x10543bb876f0ef2 0xd6c1ab83610686 0x136a22ec45d0936) (w 0x153c2a381df09ea 0x111435946218746 0x1d4c38680650efe 0x18843be852b0ed6)) (q (w 0x11161d183770ee6 0x14a43be88d914dd 0x1b443b884450ef6 0xd6c22e8775085a) (w 0x111620a836106ae 0xabc22ec1a101ed 0x5742e588150af6 0x11240818127014a))) (q (q (w 0xff420083f50e9a 0x5e421784330c4a 0x21bc38684150eea 0x1acc1d180450e5a) (w 0x139c01a878109ba 0x1114294877d136e 0x14b43a9807100ca 0x275446946218ef6)) (q (w 0x153437586ee8e53 0xe3c0cc87830ee6 0xce421883ab06e2 0x14a43be84450ef2) (w 0x129c0b3877f0f02 0x1124093819e8dd7 0xccc21583f50e9a 0x1de439484a70dd6))))))))) (q (q (q (q (q (q (q (q (w 0x1cb4032886f088a 0x114296875300e2 0x116310877b0746 0x129e2ae845513b1) (w 0x26c2310c4571335 0xc9c4a146eb8012 0x15d41a687710aba 0x160c24e86a3102a)) (q (w 0x1cac3b784550cd6 0xc9e2ae84150eee 0x19ae2c18aa10d39 0x1bbc0c7875f0e19) (w 0x1dc40b3866b08c2 0x1dd435084b30da2 0x1e0c1fe855d064e 0x141428985110672))) (q (q (w 0x13a422284150ef2 0x1c32394c77f008a 0x4543ba86ef12be 0x10fc227845508c2) (w 0x197c1b485a70872 0x12dc0e7809309f6 0x103c2a985570032 0x1cac3b783d90d22)) (q (w 0x18f4353877109d2 0x15742ba868d115a 0x13743bf8045082a 0x1ca63c087290a8e) (w 0x186c1d588911519 0x11143bc87290f06 0x13541264729808a 0x1ca44bc877291b3)))) (q (q (q (w 0x1d6c3b64729808a 0x173c3c188490b26 0x249c4ba865708aa 0x1b44350877502f2) (w 0x1e043b883d91436 0x1dac032870d0d66 0xff41ff8a7d0ee6 0x1cac3b7836b0672)) (q (w 0x14ac3a984e9082a 0x114394877d0efe 0x249a022c779088a 0x1a843ba472988aa) (w 0x834171499d8da2 0x157444b8942936f 0x1e0c3c084550ee2 0x13a4395876f1262))) (q (q (w 0x1dd452a84150efe 0x29f43b983ff077e 0x111402283b50672 0x1dac3be48978ef2) (w 0x1d7c3bf476b912e 0x10ac3b886d102e2 0x10541e088990d66 0x1dac3868779008a)) (q (w 0x1dc43948782912f 0xf0c35981791262 0x1ca6274872b0ede 0xf4c29580650ea5) (w 0x10543bf87290efa 0x1de40228a55088a 0x225c3ba876b0e1a 0x1db21e9c3ff0666))))) (q (q (q (q (w 0x195c46185cf1092 0x14ac0bc89750ea6 0xe4c1db877d0d66 0x1de419c8837076a) (w 0x1c340228445082a 0x225c3ba83d30ed6 0x1df40388924876f 0x10405683b50e5a)) (q (w 0xddc41a844b0672 0x11452a844514fa 0x25fc40743d38ef2 0xedc3b9472987b2) (w 0xc2422e43b787a6 0x32c01a89b10532 0x136c20781db03ba 0x1dc43bf84b907b2))) (q (q (w 0x164c2a0851d0866 0x14b43a98a5512e6 0xed419c83ff0802 0x22b40ac8779088a) (w 0x1acc0bc84a30c9a 0xefc3ba84150786 0x14a43be8045074a 0xb521e9c3b70ef6)) (q (w 0x13ac2a9443389e6 0x1dfc2ae83d90b06 0x1e0c22a87810ee2 0x193c353869f07a6) (w 0x10540bc84a30c9a 0x1acc1df8775074a 0x114294877d0786 0x1c321e9c3b70ef6)))) (q (q (q (w 0x14b41e9845d90de 0x111a1e9c3b70ef6 0xfd41e98773073a 0x1df422283b50672) (w 0x29541db877b0a52 0x1dfa022c779008a 0x1d121dbc8ad0d22 0x15743c043d387b2)) (q (w 0xf6431a867d0aa6 0x1e0c53e87730d22 0x144c288877f0672 0x1de44948501096e) (w 0x1dec1bd833b088a 0x14ac3be80450ee2 0x105403587530a5a 0x62425144eb8086))) (q (q (w 0x1dfc34888ad0c9a 0x127622a849c89e7 0x1e04368855d1059 0x1e044f186d08e8b) (w 0xff4259842b02ce 0x144c26785468ed7 0x13ea1daca3d076a 0xf64467486f89ae)) (q (w 0x118437748978d22 0x12cc3b9866b0332 0x10c43bf84830aba 0x1e0c26b8781085e) (w 0x21bc28283970a2e 0xed43b883730666 0xed60228415088a 0x1892335c8bb1051)))))) (q (q (q (q (q (w 0x1de419983b51132 0x10e41b4886e876b 0x1a843a2482988aa 0x232c1ec88290eea) (w 0x1a44456868d0c6a 0xcec20a8a7d0ee6 0xce44b98783008a 0x1dfc3bc8445076a)) (q (w 0x1dac2f7827a8e8b 0x1dd40e782870cc2 0xc9c2ab85530af2 0x1cb404687810aba) (w 0x184c27484eb0682 0x22b4346867d0c76 0x18d41ec87450a0a 0x1dfc20a87710d22))) (q (q (w 0x29f43b980450676 0x1de422283b50672 0xefc24e877484f7 0x22b4326827b074a) (w 0x29f43b987710d22 0x11141da827b8672 0xcec3bf84150ef2 0x59c0ae4327808a)) (q (w 0x8cc0aa81570206 0x1bbc1938527046a 0x10041fe857d144e 0x232c31d85cf07b2) (w 0x29f43b986910c6a 0x1de422283b50672 0x11419d877f082a 0x11ca11ac7710e8a)))) (q (q (q (w 0x36c324880f02f6 0xf41b788f30c52 0x225c21f82d30706 0x504183876d022e) (w 0x16c42e783d90e56 0x1a4431a88cb0c76 0x1b42193c2e90f06 0x115c3ba86a113ba)) (q (w 0xc9c3778107112e 0x164c1a0872d011a 0x18ec2e782350f06 0xcec20a87710d22) (w 0xf9c27484eb008a 0x29f43b983ff07fa 0x1de422283b50672 0x1cc38642358efe))) (q (q (w 0x111413d4235846a 0x11419d877f082a 0x14ac3be861b0f06 0x1de41da82350ea6) (w 0x1dc452786d0846b 0xcec20a87790d42 0x11dc19c427b808a 0x9ec4548984864f)) (q (w 0x59c08181310e1a 0xfd436884b30892 0x1de419c86a107fa 0xd043968771088a) (w 0x1df41df84eb008a 0xed611a877b0a52 0xed41998371064d 0x2562193c4450ef2))))) (q (q (q (q (w 0xe8402243b587fa 0x11ce2ae886687cf 0x111e22580ad088d 0x1141a0872d07ce) (w 0xff421743e789d6 0xc9e222832707ce 0x57440388e11239 0x1acc127810702d6)) (q (w 0x1234032854d0dde 0xe5c039870d085e 0x1de41fe8a550672 0x1df42968753088a) (w 0x1dcc11a877b0a52 0x134c2a3416b864e 0xbe423085c687cf 0xf9c282851b0f06))) (q (q (w 0x66438686ef020e 0x10c4526819302ce 0x11143bc83330c4a 0x8d43bd85290efa) (w 0x5ac1938773008a 0x184c34689e487cf 0x1a8431d88ad0da2 0x14a43be877904f6)) (q (w 0x1d4c039870d0ee2 0x9ee11a877b0a5a 0x93c23bc4d30a9d 0x1dec294877d0632) (w 0x1822275c045046a 0xcec20a84eb076e 0xc9c3b980450ee2 0x14a423b877c876f)))) (q (q (q (w 0x11de02282350ef6 0x11dc13285931211 0x111419c83ff02d6 0x1d4c294877d0ef2) (w 0x11de11a877b0a5a 0x16643c184a70efd 0xedc3ba82e908ee 0xc9c3b9841504f6)) (q (w 0x111419c83ff02d6 0x1dec294877d0ef2 0x5ec4ce416b846a 0x1cc386816b02e6) (w 0x14b43a9877907ce 0x5ae3c082350ef6 0xf0c3ba84f30d65 0xcec20a83a5077e))) (q (q (w 0x1dec3b885290efa 0xc9c3b98045046a 0x33c46a404582d6 0x8d622a858282d7) (w 0x10e213dc2f10e4d 0x28ea193c49f10fe 0x1de437543b7934e 0x11161e084b287cf)) (q (w 0x54223bc9e70d41 0x1cb205ec0bd024a 0x932253c05f00b2 0x2ac16f44eb83b6) (w 0x8ac2a644f385c6 0x54411880528b8f 0xcfc19c4231829e 0x22dc22445ef9126))))))) (q (q (q (q (q (q (w 0x192617c86e68c53 0xe8a375c2770aa9 0x840d947458776 0xa541884753814e) (w 0x6ca414c22b0ed7 0xfdc53c4867814e 0xc62437c44d0896 0x1af243fc2ef02fe)) (q (w 0x95c12a87d30786 0x140c3a484fa9127 0x16441cb84948e93 0x9dc2ab48978b26) (w 0x233e13b82a69177 0x2356304889b054d 0x16002800b01c9 0x1612416c4211059))) (q (q (w 0xfdc1f148e1921a 0x11f45038628921b 0x122444c447d865e 0x24762ae87cc8c53) (w 0x140a492c33f1121 0x103a4a1c4fd071e 0x4840b2495981ba 0x1c7c08286fe92e7)) (q (w 0x11ac24f497f8f26 0x269e28a84fc933b 0x196a4d8c0dd1319 0x26e63f2800d0012) (w 0x9324ddc1310bb5 0x3400481b1035e 0x9340208a14835f 0x6ba4e9c4f31393)))) (q (q (q (w 0x274c17141af801e 0x192a4ecc20513a7 0x3c38d8009001a 0x100c2b849dd8e36) (w 0x16544f2c59113c7 0x2386470857693cf 0x15242a783931211 0x27ce412857893df)) (q (w 0xb7a4fbc0af0899 0x7c412649ff8532 0x279452e41f183ee 0x298228cc3050a32) (w 0x251c2b849e5860a 0xa4e14989fe928f 0x1c124a3c9470add 0x1cea4ffc45508ae))) (q (q (w 0x280e3c58133025e 0x28163c584570de1 0x42503c5110a91 0x2836036806100ce) (w 0x1f3250ac13705c5 0x28664ff86f708d6 0xb8a50dc55d0f91 0xb8250ec1330086)) (q (w 0x18dc33247538ea6 0x28be2ee86628c6f 0x148a3a9ca1d0ea5 0x8342814a1d872e) (w 0x291e05982a29477 0x125e196832f092d 0x25ba478ca1911e1 0x28742c94a4f892e))))) (q (q (q (q (w 0x235418a4a1d8b22 0xf1c1e6833891ab 0x9a413289dc878f 0x224445b849494bb) (w 0x29a620184930722 0x8524d3c207134d 0xf145294a6b8086 0x28a44984a6d865e)) (q (w 0x29a42ca4a298a22 0x14442c84a698b22 0x29c6296871c94df 0x112253cc3cf0671) (w 0x115438a4a7f825a 0x2a2e295871e9503 0x1662398c4210e61 0x1b4a2ccc4930616))) (q (q (w 0x1b42548c7970842 0x1b6a54ac7810842 0x1f5a54bc41b0842 0x2a6654b86e3083a) (w 0x2a763d784270dad 0x161254cca990f76 0x10743ea4aa390e2 0x10c126441d8dc2)) (q (w 0xcb435088748087 0x29d60b48a74954b 0xb84171820b10cd 0x17962f2862a954f) (w 0x212c35681890e2d 0x212e23d88608c57 0xe2e1c583930a01 0x2cc13a855b0545)))) (q (q (q (w 0x2aa62b583388167 0x2aae07080e30e59 0x2f254bca971539 0x3c33c40bd85fe) (w 0x5a60b489f08cf3 0x14623b1c35b0ec5 0xc7c31345198392 0xcde19b847c8c4f)) (q (w 0x166223ec1810ed1 0x8a429145998396 0x124221837e8ed3 0x110e17c89028093) (w 0x11224f8c479088d 0x8a410a4a9d889e 0x1522021c24d0086 0x2722556c4c70992))) (q (q (w 0x1ac3254047808e 0x250c2934aaf80e2 0x3c338452789fa 0x250e3f48009001a) (w 0x1f543df86650f5d 0x1ee42ae87bc9563 0x2ad610689d29567 0x4fa412c8250af5)) (q (w 0x81c1264ab7814a 0x289c44285869573 0x2aee1ce84fa910b 0x29ea55ec3d90aa5) (w 0x1fb253dc51d128e 0x1fb63f487e50aba 0x19c4444855d1371 0x1fb4004800d001e)))))) (q (q (q (q (q (w 0x3400781b48fdb 0x1fda444c4c50012 0x1f2255fc7fb0aba 0x1812560c70108c2) (w 0x2a543b846058ba6 0x4e44fb82e0952b 0x2b0e096844a93ef 0x15c2562c4210cc9)) (q (w 0xf5e50e89e707ae 0x13f24aac33b12a9 0x2b12563c527045e 0x21c43014ac9915a) (w 0x11ce239849e90e3 0xaa2565c1391391 0x7c44444acd84ee 0xc041704acf8526))) (q (q (w 0x26264c4859295a3 0x3c00680090ce5 0x8142794ad38fba 0x3c00481b095ab) (w 0x45c08286f695af 0x37406686d695b3 0x3c004873a95b7 0xfc0294add801a)) (q (w 0x1b9a01fc15702a2 0x1bc256fc10d022e 0x33c3b84ae1820e 0x1af2571cadb0da2) (w 0x420b8c17102ea 0x1f3c56e4ae5801a 0x26e600789b895bb 0xaaa573c3c30a9d)))) (q (q (q (w 0x5cc18b4ae981ba 0xe40d44aeb856e 0x15b2576c2cf05a2 0x9544094aef87fe) (w 0x22ee1ec88ba95e3 0x15b62b6850710b9 0x221617c84611109 0x10f2432c19310c9)) (q (w 0x14a43db46b18d62 0x299428e8af38f6a 0x2bde1bb87ac95eb 0x5924f0c2f513c1) (w 0x274a3a9c1210ea6 0x118c30f4af98466 0x14ac3db446388ce 0x95e12b875895f7))) (q (q (w 0x49457ec28105c1 0x2bb40db81d695ff 0x2b3413b88cf002e 0x75a580c5fb1136) (w 0xacc2d54b03802e 0x14a43da42b38576 0x2c1e092886c960b 0x176a2e6c12d0b99)) (q (w 0x27e42c245db823a 0x1ae24fcc69f102a 0xc0439a4b0980ca 0x2acc3754b0b860a) (w 0x17740eb46eb8f72 0x2c3600b85a30bbb 0x21b2587c377088d 0x18bc15f4b1180d6))))) (q (q (q (q (w 0xec612e83b09627 0x26a4dac3771369 0x109422a84670d4e 0x1c9c48186090846) (w 0x1c4436409b862e 0x143e2e8850e962b 0x1cd258bc3d10a99 0x187a58cc26904ca)) (q (w 0xdcc2804b1b8702 0x1cd258fc513163b 0xf442a74b21809a 0x73c08786609647) (w 0x2b3416886eb002e 0x226c2fd86a7109e 0xbc42be87330f36 0x19b2375c7b904ee))) (q (q (w 0xfbc1a883890a6e 0x15dc3018585043e 0x1a3434e88510af2 0x22d455986eb0c12) (w 0x15f43d8879b0f76 0x87e3b887b905e2 0x169c2ef85e31601 0xdd428046eb8072)) (q (w 0xf0425a43758a26 0x2c9610f87129603 0x2c02584c1771611 0x12241e3447788ee) (w 0x1bd2593c4b50962 0xf6a594c6b908ee 0x15542ac86310ac6 0x3642788117021e)))) (q (q (q (w 0x2b3416782d101a6 0x182444d85fb0d4e 0x22d413b82f1062e 0x1ee4399879b1612) (w 0x113c4a7410f8ee2 0x2acc3938903082a 0x2c922b1c7b90afa 0x43e3898787021e)) (q (w 0x5dc0b68b290f5d 0x1b5c3d9816702f6 0x64c25a463182e6 0x5c3754b09877e) (w 0x233c16882cf0122 0x182444d85fb159a 0x80a375c277062e 0x43a0ebc1d7145e))) (q (q (w 0xccc385410f80e6 0x28be23087ac8e17 0xc5a592c0610d71 0xecc3504b29916a) (w 0x2cb608289869657 0xc2c39a4b2f85e6 0x201c0ae4b318612 0x281e2738a069667)) (q (w 0x2cd628881db0085 0xd961b2835f0a9d 0xc6459bcb330c11 0x2cee1ae88b69673) (w 0x12b21c9c3930d41 0x115c3aa4b3d9132 0x14a445a86ea967f 0x1ee43b887330f36)))))))) (q (q (q (q (q (q (q (w 0x1ed427885548dd7 0x1cd42c98a290ab6 0x1edc13282691662 0x17ec35382cf0dd6) (w 0x9dc11c83190c12 0x13c612787710f72 0x1ef22b3c3ed0acd 0x2c32375c2e90b26)) (q (w 0x15dc4278acd03ca 0x1ccc3d887bb116a 0xbb43b887b904ee 0x1bac586c55b05d6) (w 0x1824306889b102a 0x1bac45a831a8dd7 0x1ef4278824f0472 0x74445a88ce89e3))) (q (q (w 0x17ec16781ff049a 0x1dc43dc82771136 0x1bac3048b288dd7 0x2c342c946eb8f0e) (w 0x1824306889b102a 0x1e1c08787bd0472 0xeec2a74b0d85d2 0x1cd42b5833909ca)) (q (w 0x2ca63d98b350a36 0x198434681cf0cf5 0xc6c29d825b0aee 0x1ccc3d887bb116a) (w 0x2bd459487b70a52 0x1ee413b810f0f7a 0x16542ad87870ee2 0x43c3de8b0d0b26)))) (q (q (q (w 0x1e1c37582eb05d2 0x13c6087878709e2 0x1dc43dc8277130d 0x1e1c37a82ef020a) (w 0x1ee2278c71309e2 0x19ee3b8878704ee 0xb4430085af1091 0x1c4c24287ad022e)) (q (w 0x261e082815c8dd7 0x1c4c3758b2d0de9 0x2bd608b8b368dd7 0x6ec12d862d0761) (w 0xe0430e861f0656 0x10ec24f84a107d2 0x201c465864d138a 0x22d418d88490b92))) (q (q (w 0xd0c3d7811715ea 0x1214249848f0f5a 0xbb417782eb0dea 0x1ecc3d8879b0dd6) (w 0x13c422787130e66 0x43c3de87870cf6 0x43e03987130c62 0x12c4259842b078d)) (q (w 0x18242fd893c84b7 0x1d64296821e8687 0x43c3c387130f7a 0x73c2338616843f) (w 0x26c48184250846 0x18c35c409b8e4e 0x1ee4559809b0312 0x14b43de87b10f36))))) (q (q (q (q (w 0x1ef417887af0eb2 0x43c3dd88b50f0e 0x113c2d6409b843e 0x59c25a84b3082a) (w 0x1eec45a8ab30ac6 0x14ac3db83bf0f7a 0xe5c19c421f8eb2 0x26a1d8c54d11ce)) (q (w 0x1ef408782f1043e 0x2314153409b8f0e 0x13c640a8910843f 0x74e15d81d3054d) (w 0x168c15dc615039d 0x235411e821e8ac7 0x1dc43c387b904ee 0xc5210fc10f0eb2))) (q (q (w 0x9dc11f824110b6 0x1dc43c3821f0f72 0x87e45a810f0eb2 0x73c2aa85670ab1) (w 0x168c2d586150d12 0x124c272856c8acf 0x14442ca85910922 0x14ac29687b70f6a)) (q (w 0x26c08787590f66 0x87c17786f505d2 0x14b43da409b8f0e 0x87e288854c821f) (w 0x54a248c3d10965 0x2b8c389415387a2 0xec61fe83b08adb 0x28ca2d6c4150959)))) (q (q (q (w 0x11e425984b10726 0x185e1df854e8727 0x1c4a316c8910961 0x24a43a4467b80e6) (w 0x8bc280468986ee 0xf2453c42238446 0x216e1e789408dd7 0xf3e27283cf0a9d)) (q (w 0x96a42dc85b1461 0x60c36b425b833a 0x18c40318712918b 0xd7e1af80f88c63) (w 0x2356380855d0e09 0x1bba473c2b9062d 0xf642d949118572 0x200422a87ca9253))) (q (q (w 0xc5c2bf8578938b 0x9544954a318d1a 0x155e1ec855694f3 0x189a524c20b1491) (w 0x139c5734af58076 0x1bf429486fe95cf 0xb8434d82e6961b 0x16842e2811a8d37)) (q (w 0x18741c385888237 0x1fca4bec2b112fa 0xc842094b298a5a 0x14a43e34b2d863a) (w 0x2cd64e480969663 0x160a5a0c24d012d 0x14b404b4b43870e 0x37445889bc968b)))))) (q (q (q (q (q (w 0x182406e859c9163 0xbf630282fc8b3b 0x18da302c5290fa1 0x13c19c4b4788aa) (w 0x248c40186d09693 0x209622a88249007 0x2d2e57180d10d99 0x2c7256bc00d15ad)) (q (w 0x115c4c045178a2e 0x3409f49818e82 0x26b427d4b1d801e 0x9b428e854c935b) (w 0xc0456e4b4d8786 0x188c19e4b4f860a 0x26e63f289b8867b 0x2d464448ad709f9))) (q (q (w 0x2d4e36382b90d65 0x2d5618c831704aa 0x1aea4b8c44f12e1 0x1c925abc6c908aa) (w 0xbe43fd4a819502 0x10409f4b598dfe 0x1bfc08387c696b7 0x2b5c58e82e696bb)) (q (w 0xb4c11e8318963b 0x172440385fd0c12 0x24f447c88ba847b 0x2d7e1d289ec91f3) (w 0x2d8620d82b91241 0x2d8e26184bf0ae9 0x1dca5b2c1ef0a91 0x168a5b3c7ad01ba)))) (q (q (q (w 0x2d425b4c59b03d6 0x2d46288821f04da 0x204c2e5823f10ed 0x4a4583487782be) (w 0x2c7633c8b1c960f 0x2b96004800f15c9 0x53a5b5c46b0e01 0x8043f9404f809e)) (q (w 0x2bd61c08af48403 0x2b9a5b6c4e70a9d 0x49439d4ae784de 0x145411b4b6f8252) (w 0x4625b8c04d0412 0x1aaa08cc5a10b8a 0x15ea2d0c1810312 0x53a2e2c2b90836))) (q (q (w 0xbfc39a4b7394aa 0x2446488870296eb 0x2dde1f382b91285 0x19ba490c41b1241) (w 0x2de60068009001e 0x34004800f0cb9 0x9dc1ec85588013 0x152411989ee801b)) (q (w 0x1fd422a87c496f7 0x227e44f868296fb 0x2dfe34185cf02c1 0xdb608a836d087d) (w 0x2e0622b887904bd 0x26a25c1c16f132d 0x5bc4c04b858992 0x5ec0c386cc9303))))) (q (q (q (q (w 0x263f08008970f 0x1c0a572c6bf15c9 0x1b325c4c80108d6 0x1aa20c2c179030a) (w 0x5d60c286ad02ea 0x1ef43dd8ab30b0d 0x1d261bb8748830b 0x18624d4c5111351)) (q (w 0x121453f82e1066e 0x2dac3ff4337825a 0x2dae08b87948c33 0x27ba502ca050f11) (w 0x6c42814b8b89ce 0x2de637d8b78971b 0x1225c7c52d0ce5 0x1cc5574049871a))) (q (q (w 0x2bfe17f8afe955f 0x295a536c33114d9 0x9b45b84a57866a 0x29ee0e48a7a96e3) (w 0x143a336c4c10cd9 0x65c23b44c18982 0x143e0bb8af088ef 0xeda19bc307066d)) (q (w 0xcc455243b796c6 0x2bc61818b70954b 0x1d921d8caad0761 0x5bc5c047658302) (w 0x2dc61148ad696c7 0x28b25c0c10d0c41 0x86c1674a2d8a0e 0xb7613a82dc8437)))) (q (q (q (w 0x10c625a89d50861 0x292a5c8c10d0e09 0x293241bc4b3106e 0x2e562588b938856) (w 0x25b425a86cf0861 0x25b6596879a8d9f 0x1b725cbc2330a4d 0x12ca5ccc7b50842)) (q (w 0x106c3c54b9b88f2 0xc2f647878f0e 0xd961b280348007 0x16242c2846111a9) (w 0x196a2f6c5851436 0x106c3de48d5888e 0x7fc1694a1b8fb2 0x1461ca8050973b))) (q (q (w 0xbcc5cfc10505a1 0x2e8e0ff82ce9743 0x2b72535ca6b0499 0x2e9639a89430836) (w 0x20d25d3c9cb0cad 0x1f4a5d4c3d5089e 0x2eae3fc87b70836 0x1f2a3c3c7870f2d)) (q (w 0x2b6438a4bad88ae 0x5e44ba4ad995be 0x2b7e0d8852692eb 0x1b4a506c1891419) (w 0x64445f4baf830e 0x4bc090866e9763 0xf542278a3e9767 0x53251fc44d0896))))))) (q (q (q (q (q (q (w 0x19344ed4bb5832e 0x184c40a8a9293b7 0x27aa549c6570ca2 0x2a4c251853d0a72) (w 0x6040bd86e68a73 0x27ae24284488a7b 0x246e07d891b01ed 0x494549c17b0c95)) (q (w 0x6b42ac4bb78a7a 0x89453d41ad8356 0x21224d4c9a9125a 0x163459d4bb99342) (w 0x2cee17884728b1b 0x11ca5ddc5070745 0x61c3544bbd85e6 0x6045d94bbf8312))) (q (q (w 0x4a45db4bc18266 0x1943154bb78a7a 0x1c6a5e2c49b1787 0x1ac3384bc782f6) (w 0xddc43789789793 0x13140e58b849797 0xccc1c78a4a970b 0x131c2648546979b)) (q (w 0x24064808584979f 0x1df22b6cb4b0ad9 0x5fc35448eb91d6 0x5f40c186aa9697) (w 0x2f4e401898e97a3 0x1b7a5a5cb4b0d95 0x2b7a5eac6c30306 0x15744814adf837e)))) (q (q (q (w 0x6d456f4bd785f2 0x2f660c984b095bf 0x2f6e09781330cb9 0x1f12063c323018d) (w 0x2f445a54b319662 0x2e465c887cc9697 0x1aaa021c0430a99 0x10ea5e8c17702da)) (q (w 0x203c31f8bdd822e 0x1b6c0b887168c7f 0x5ec3e8417182ea 0x2f7e0c486c082eb) (w 0x1c725f0c17b0e29 0x5b437b417582ea 0x5cc3654be38e2a 0x2f7e5ef87d097cb))) (q (q (w 0x2efc36d81830d79 0x2f865f087be977f 0x12d25f2c16d17c9 0x1c5a5f3c3cd033a) (w 0x14f629e86f902da 0xd721e7c26b079d 0xcb454d4be98a22 0xbbc50089969537)) (q (w 0x2fae29687ee9403 0x200c18d4bed8a56 0x1b340be86e697df 0x1926324872497e3) (w 0x1e425f2cbe517e1 0x70c5c5484d909a 0x4940d889c89717 0x4940da49c98252))))) (q (q (q (q (w 0x63c3a94bf18252 0x2fd610581b097e7 0xc5c12782e913a5 0xf340ca84b497ef) (w 0x1b9c0bf86ac879b 0x2fde5fb831a97f3 0x2fee37f81810fa5 0x2ff63eb817b0e45)) (q (w 0x2ffe3ba817b0e19 0x1c325e8cbd117f1 0xf122b6cae30ada 0x43435843c5898a) (w 0x22a6454841295c7 0x2b825fcc8810ea9 0x8da570c15b101e 0x2cdc43f4c01840a))) (q (q (w 0x264487487f820a 0x4c5b4409987d6 0x171e28e85c68027 0xb22487c46b0885) (w 0x47432d4a7394e6 0x15402d8b6982ca 0x301602a865a9807 0x14ac3fb4c0780b6)) (q (w 0x62460186c49813 0x5ec39081810e02 0x38c6024c0382ce 0x1b843628c0301c2) (w 0x5ec0c381890e42 0x38c070865a9807 0x302e2958766980b 0x32625880c901f1)))) (q (q (q (w 0x21924a2c1331289 0x5dc39088658772 0x1f940bf87010b52 0x30363628c030faa) (w 0x11dc3804c0f80c6 0x3034607872102da 0x303660187d50fca 0x2caa023c00b008d)) (q (w 0x30340b384b10fca 0x59c2598c030faa 0x300e6068c030faa 0x1b140b980630e41) (w 0x300e60186e10306 0x16a2606c061012d 0x1fc21e6c4b1079a 0xd5c4bc4c0f8a5a))) (q (q (w 0x78c4f0435b86b6 0x304e09c8ad09823 0x15624b9c18f12e5 0x1ac0d94c158d4e) (w 0x22bc4b24c1780e2 0x305660a864c92cb 0x2596562855d12c9 0x306631a88cb0871)) (q (w 0x22c260dc8a902c1 0x307e13b8c1d820a 0x10fa610c2771161 0xa642c94c2387b2) (w 0x309e1348096984b 0x18fa492c9250e99 0x220c4de4c2981ba 0x41c4d087409857)))))) (q (q (q (q (q (w 0x1b8c06887808e83 0x30be24583aa985b 0x30c6247819b0961 0x30ce247818f0961) (w 0x2242316c8750c59 0x162e256858b1282 0x2ee2531c51d14c5 0xf7c2044bb9822e)) (q (w 0x29a214fc29f0382 0x9944ec44098a22 0x30d61068bf693b3 0xb7a4a9c2bd12a5) (w 0x17940d44c3784ea 0x86401e838306de 0xb541688bdd087e 0x1a0c34085b10c86))) (q (q (w 0x261201ec1170ab2 0x41c53a41a982e6 0x5fc59287128433 0x97c33d436f82da) (w 0xdbc18c8609100e 0x2bca12fc24f05d2 0x113412683771632 0xb8c1738295015e)) (q (w 0x1c4c0ae81030136 0xdbe18c8609100e 0x1ee21c1c3c30a99 0x1ae413087bb1416) (w 0x122437a87b70782 0x121c3de84750f5a 0x9e44a54475877e 0x154c236846f06a2)))) (q (q (q (w 0x61439385770aaa 0x1ec43dc8ab304be 0x1a9c3de87bb0f36 0x2054305869f0c12) (w 0x93c17483150c1a 0x10544a787ae830b 0x110c44e844f08d6 0x1bd40bf818488db)) (q (w 0x83416f82ff0602 0x2c6413586b9096e 0x11be0ae8712830b 0x1cd22f2c3770899) (w 0x93427584d1144a 0x2bf2268c20d1632 0x21b233dc86d160e 0x252e02d80551762))) (q (q (w 0x26a027c48d009d 0x38c0b289858242 0x5dc3894a2582ce 0x289631886b9144a) (w 0x1ae4512817f0de9 0x18c435c88c50c62 0x2a942d48b94918b 0x29d6034886c944b)) (q (w 0x5dc36b8713117e 0x1ae4462809b0306 0x12c2318c1670c62 0x29d2314c4b50c52) (w 0x26c45f816501c6 0x227236bc9850316 0xabc20a87bb122e 0x8431880f701f2))))) (q (q (q (q (w 0xbfc0a28735005e 0x2c1c1748303060e 0x231622a849e828b 0x261604d8021160d) (w 0x1ae43db88b51039 0x23143d78477144a 0x182431887b3082a 0x278458d481d8c9a)) (q (w 0x1eec21184250942 0x231422a8999062e 0x32407f87af055e 0x232c304864d103a) (w 0x1ccc3d885c9100e 0x1eb408186310f36 0xbc0f081c5025a 0x5744c2809b160e))) (q (q (w 0x40c36b87130c62 0x2666318815c8193 0x29d636b81030e26 0xb24579c071012d) (w 0x20f43db4afd8c62 0x22c02e86eb0eb2 0x3140a18afd0d72 0xa442bc841501f2)) (q (w 0xc5c18d821d05fa 0x172c40388150c12 0xabc0fb87bb14ea 0x18c43d987330f62) (w 0xbc0f082cb0282 0x26c0648985160e 0x1eec45a8578907b 0x57453ac5cb102a)))) (q (q (q (w 0x105408187130c62 0x51c2c9855b01fe 0xbc4c2883d01ee 0x51406487bd160e) (w 0xb12017c09b0dae 0x201404540c9853a 0x50c39a822f0a3e 0x56a28fc7b30186)) (q (w 0x147c07b80cb14ea 0x18c42ad83ff0192 0x204228fc4150206 0x22c32b824f116a) (w 0x113c52a8149093e 0x18c43d9851f0b26 0x10543d78b07005a 0x1ef4599881c8293))) (q (q (w 0x1c4c31881490a3f 0x51409687ad0206 0x11dc04d802f0dae 0x40c4cc41498f66) (w 0x204602e8096900b 0x278415a831b04a6 0xfa41a583810c3e 0x10ec2c488c50942)) (q (w 0x3e21a5c455087a 0x22c0a1881d8042 0x95c3db483d805a 0x314375805d04af) (w 0x9998f66 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(2,10201784459),(4,1080962878159519856),(6,111829881506892948957519927),(7,1026919682631073939),(8,657604719695413264),(9,16616688727486171559200523809223426057),(14,15975195640698585022471),(23,6235720159176273633366),(30,2332739577330310856679650824142879),(31,544755279439118145865691332752),(33,72846414644858892733243558),(34,1777718),(35,96768768565387),(36,128657693171867),(39,68009641239055374371422353),(40,941338093692231818),(74,846853145309220565352855535686),(75,1425454),(76,16617236416925606785221221818539524102),(77,1523798),(78,544757696257681158551681302668),(89,6936804533559882047509),(94,8117409665079062012051),(99,3911155618682440335366),(100,16443187368),(135,15704178735),(137,1441220608355901472),(140,1338782645162543749576811622776838),(141,1825580289944514897476308764278790),(143,716158662817660982),(162,57128644779737058322358358),(164,586849168750649597885886373974),(169,1085491220019650705),(180,10551947485558790660121),(181,3247018808625517027353),(184,1008893188151312417),(186,1053965468711075873),(194,40047760301358750499244567600801710135),(210,80273610948643),(212,1288077324264357913),(214,203417369329699),(215,8412526042313250930856),(216,94018043199622),(217,98416089710726),(218,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(231,23757406307),(233,11437526291494759424041),(235,33853797089749560520400902),(236,1324087979945549830),(239,1450151),(248,101716571013289),(256,1053944579064004651),(257,1621357445551554600),(264,837765199746654346),(265,1053937981860438154),(266,1053944578930204810),(268,10551947467966604615705),(269,11585046203638290464813),(271,1139543212648169648),(272,9335151511563212128465),(273,129206173704365),(280,544755278406032920444406988938),(282,14020088509751603503195),(286,10588701346725672255514),(299,131953072980017),(301,1026944424863801489),(303,6973666493209630130205),(317,37783396492985339040170016),(318,282280554095039643588122443794),(319,11289920815357093109778),(321,12081062034),(325,921139219441970303187357958226),(327,14020966716625668972576),(329,102816753819818),(331,134702725243050),(335,4949452703104951727475511396483206),(338,1026942225639629000),(345,123617129618052973334986786),(349,26106216547),(351,14315123789751940145186),(355,1515672),(356,1441182670238515217),(366,846779545692618803),(382,2515266397298923014271456770277404),(403,29319845736440270149992480),(405,14499591248083033849922),(411,139102919286941),(414,215509111463942),(417,11843327642267988451354),(421,19084547288234218399751900366134449247733348283525530680295450),(426,132506990485703),(429,129207314882761),(430,132506990485680),(431,65289705903524282327285908),(434,8892123369431062618246),(437,129206576586950),(438,12765628834200420605963),(439,36391166227242500671442413341070721056),(442,1085496717511073962),(449,132506990280849),(453,129206643695786),(457,9335079445721829867673),(469,139104395952333),(472,1085489020795486384),(474,8412728729038447386824),(475,62476231120297846563851675032787419202),(482,1085492319867273425),(483,1026944424327389329),(485,76171219020335037466517712),(486,68917073725732523370324113),(487,132504641462417),(489,12654984398555518156826),(491,9335133493863080427692),(493,12470404365078758055954),(494,12470512453668838203410),(499,98967590600758),(508,134705946779861),(516,76473450479740094089068732),(526,1008889887065841751),(536,1013424278790733976),(537,11585037204685372932122),(545,4612208486565456117789),(546,123709823385745),(547,120960977551507),(556,13651153631026661310546),(558,3624255518),(561,123315045737123898500644930),(562,113650833504975049810419744),(566,4888370236064159992550202552877085),(567,1288116360618180634),(568,2515266406971510306941989988876316),(569,309521584070576447957808676896),(570,1013431426489131094),(571,1026944420635943057),(574,563003285641232413),(575,1026942225773822109),(577,1135039063265132763),(584,1085491220019675281),(585,1139536064882999453),(587,1135028616763613340),(590,12987070831177367224400),(595,9799082038),(597,2066283061724913590297),(604,1917155),(605,72846340947973834312122568),(608,277331515939561726010775109666),(616,72846451623915983096635478),(623,132505111175217),(625,13724936101522781667380),(629,96768768688297),(632,1896143544348737592),(633,103366643761299),(643,132506453704913),(647,252227419736555537),(651,139103993176234),(652,139103993028781),(655,41875083546297110963807042517548130330),(656,1135039063399416012),(657,1080994218401956012),(658,29319698112917294823981078),(659,9298240006267967209642),(663,76473450479740094760263880),(666,37783396492999085485949016),(668,4464621025927824343072),(670,123155906789409),(683,13651113095329869389874),(689,32040224014487368405155874),(691,503638508511097502809284319162434658304034),(692,1621353595046060072),(694,10604445719),(695,16913440948),(696,16443408564),(709,76473598080714282603577552),(710,76473450448211049077776560),(716,9335151509361906786461),(717,14351864145614343323654),(718,11843201539279130345503),(719,14499438098204019736582),(720,85771571437601),(721,14315123789751604543522),(722,2312442300355490579888528234397714),(723,14942159955973048975366),(724,1026944424931295389),(725,15089887040847405711394),(726,123709823778905),(727,3514655),(728,3547451),(729,13651153631026661179442),(730,277330306792363168098576302114),(731,3318025),(732,3481873),(733,3547409),(735,3350805),(736,3449113),(737,3547417),(738,13872496536165609562167),(739,1139543210836074669),(742,1058466873409495197),(743,3547423),(744,14647165183078376472610),(745,14794739135668052885538),(746,217710819360814),(747,215511796105262),(748,222108865871918),(749,720663362091032723),(750,1751925546499235846),(752,3350823),(754,129207314825370),(755,3383599),(757,3186995),(758,940910600227007776968172994620),(759,9335079442422825541786),(760,9298167940976341516444),(762,3449143),(764,3547447),(765,3383611),(766,3416379),(769,14020088512500852293692),(770,128657893761120),(771,80273610948675),(777,3547457),(778,3187043),(779,132506722246832),(780,1134992875655536733),(781,9335137998015148269772),(782,14942313105852063088706),(783,15052993570294320398402),(784,29319808829438021958082586),(786,15034163405),(787,32040223946946570214768650),(788,1026944424595423389),(789,123155906691105),(790,9335137994166656237728),(791,3187027),(792,704545),(793,15033172025),(795,284755528881373903497283764246),(796,3514711),(798,3383643),(799,27808651527885493341773846),(801,3514715),(803,113652309244507547402698829),(804,1134993977985441822),(805,711649014735487006),(809,3514721),(810,11437373169657520209951),(812,3252579),(813,80273610948722),(814,1080944184179867760),(818,12618090910408166268950),(821,1544788004408262687),(822,277331515939597768003812868140),(823,702641815480746012),(824,80273610948728),(825,1053922586415644778),(826,9335110972568891982024),(827,11585118278274758623261),(828,1026919683100868776),(829,56826413419408992062455894),(830,3416435),(831,3449203),(836,1058470171944370350),(837,1441184320109936669),(840,12618090910408166268998),(841,1139543211977171160),(844,129207314809033),(845,9298001285247925452954),(847,3416445),(848,1026944424662892697),(851,3383667),(855,8633918497494601515146),(856,27808651491857247890653210),(871,8634089656272955900056),(875,87421711753302),(885,1085492868750647441),(900,3394610782210772688922),(901,15101288653),(915,37783396492985339107278880),(916,284753715345052498618726211606),(918,80273610948662),(920,4464634531228745654297),(922,98967590600790),(924,981864992377716826),(925,1008886590141939808),(928,225331384312115152915699851293),(930,132504708784326),(932,8670987648568281907338),(934,1053962173532438726),(936,1135006073687965820),(937,846779545021571229),(938,12765561280206010277917),(941,6973711486325084610614),(942,103370832332375810365915223),(943,34759975017706602023346201),(944,37782916774041237999452192),(945,1139543211507392713),(946,563003285641297949),(948,1080994218401956011),(949,1135011021960085660),(963,123157785288762),(1014,1135006073687965813),(1025,1245241),(1026,157240565350431),(1027,3383583),(1028,2629919),(1029,1445673074652561430),(1030,14315123807345938333762),(1031,10551947470165694996502),(1032,9731891246),(1033,252227969559552022),(1034,3449209),(1035,3088705),(1036,1445722008624889912),(1037,4464634540572849602592),(1038,7969714099905478328455),(1039,8264979067335235330075),(1040,207260089573398),(1041,3247018815222586794006),(1042,309521583664748077786442694688),(1043,36574286124865180886564896),(1044,1135011021960126620),(1045,3579064711049474465818),(1046,1693419988130127897),(1047,1896081971361808440),(1048,4464634531776756580384),(1049,11677868118),(1050,129207382008018),(1051,68917073743779361365590176),(1052,125358554357905),(1053,1950108670390173727),(1054,4381515510643743258064598974210183),(1055,8855419025868775497821),(1056,27808651550416138681237526),(1057,86441553801713007995387935),(1058,86441775180671684450902047),(1059,1080949679992578107),(1060,1288079525166710815),(1061,8412728727934975844506),(1062,131957100331066),(1063,1396182408629731366),(1064,1441220604195176496),(1065,129758144053387),(1066,1288059732145463321),(1067,132506252296263),(1068,2629947),(1069,76473450484243692306800785),(1070,1139543212648366288),(1071,914316493377454108),(1072,8412728728488691105946),(1073,270242368069034006),(1074,123708548309145),(1075,98416425255046),(1076,132506252411040),(1077,1139513522008596634),(1078,80273610948694),(1079,8412701700842472407194),(1080,13688047119174080364604),(1081,2892097),(1082,1085491219751575712),(1083,2066283060075646148630),(1084,1292586425543950368),(1085,85765531115537),(1086,37783396492986987569217565),(1087,2176931991074107531281),(1088,2842939),(1089,2580767),(1090,4612208486017445126173),(1091,8265136760946588352608),(1092,124806650757288),(1093,1026944424931451089),(1094,1139536065151565984),(1095,1139536065151107225),(1096,1139536065151606984),(1097,1008921221938946095),(1098,3579082729847909646368),(1099,76473561110659443088392348),(1100,125359426797777),(1101,3383607),(1102,4464634531777025081376),(1103,203963433877536),(1104,2213861520664204410902),(1105,2810167),(1106,16980418780),(1107,3449175),(1108,1292580927314640918),(1109,26599578080260235488083990),(1110,3383639),(1111,3088727),(1112,26296202859679909463449626),(1113,86871821705350),(1114,704569),(1115,1139536064883155144),(1116,15033114678),(1117,111829918476942290041921591),(1118,132505648308360),(1119,842261101920067731),(1120,1058448728581857446),(1121,1062978718233223343),(1122,12987070831177367224352),(1123,986376289995899027),(1124,5866762749257175728218),(1125,3416411),(1126,1058448728716075162),(1127,11437499272096421175334),(1128,12765664863547799822362),(1129,68917073707744515891708064),(1130,8117553791810533376114),(1131,16106569775),(1132,128104917229738),(1133,131957100101662),(1134,138548934582331),(1135,102265051299901),(1136,37783396497499936803749944),(1137,1135035759427665981),(1138,8265123215508995563547),(1139,1441218405239021600),(1140,16108044462),(1141,16108044342),(1142,128657893621807),(1143,128657894260832),(1144,1135030266030686301),(1145,32039338462675541940060166),(1146,129206173802669),(1147,37783174879837282938126358),(1148,287236849089221411937397956634),(1149,3039553),(1150,1515693),(1151,833263249520951440),(1152,4612208495361817772064),(1153,4612208486565724749856),(1154,37783211917442817523449885),(1155,3039543),(1156,1135037413930401964),(1157,102816753819802),(1158,14832787602),(1159,4612208489314235187229),(1160,10469449756),(1161,13872496542212319518776),(1162,1134993975368638494),(1163,16912392278),(1164,1445753894462185570),(1165,455612715245090992391564951686),(1166,9298140864396686942298),(1167,128649974456375),(1168,36573585126071830688759840),(1169,10201014327),(1170,626468390451578603944057372876),(1171,19109802615014329022975860717146882080),(1172,111830250545370408986271794),(1173,1441218404903419936),(1174,1139543212648317098),(1175,103674724075314193145200672),(1176,1139544862318485724),(1177,13651108582383788974135),(1178,16443449524),(1179,139100838338653),(1180,990912328639144083),(1181,139104060407989),(1182,11585073225236054728730),(1183,16443400338),(1184,132506990543049),(1185,98967590600824),(1186,1058448728715944075),(1187,134706013634740),(1188,1058466873409495179),(1189,842260551761535062),(1190,1693488158186602552),(1191,132506252443864),(1192,15703916591),(1193,13873000948669119651865),(1194,124255954870343),(1195,131953073455153),(1196,12617969311018801094687),(1197,1026942225639637192),(1198,1080963428250878096),(1199,1013430876397363357),(1200,132506990682288),(1201,1026944424931451080),(1202,309521584070549423609117614102),(1203,113643639274792352479641625),(1204,1693488158186733624),(1205,132506252296390),(1206,22951780374),(1207,123709823721632),(1208,139104059367485),(1209,1013412731167154326),(1210,12987016787981636984849),(1211,1013412731167121555),(1212,129207314809030),(1213,1139544861244612796),(1214,284361177655804617240852458975203653532041354454360098),(1215,8855274911783164182555),(1216,29319808829440772280672285),(1217,120410617782426),(1218,86322065891414),(1219,1288061931168718877),(1220,139104597278893),(1221,170976205856790),(1222,2066283061724913590294),(1223,1441220603993653277),(1224,986391685037965471),(1225,132505110650929),(1226,931027632500442595834974175257),(1227,10551803340134145040406),(1228,517506392405083631726195556401),(1229,29319845736440270149648410),(1230,12987070831177165439005),(1231,4612208486017445355549),(1232,1292583126337929242),(1233,16926990841650492131721238),(1234,26599578080272879938953242),(1235,1085496717980590253),(1236,9335137998015013798062),(1237,102816485294234),(1238,8707921674062834335944),(1239,87421510402081),(1240,3209985700644520198175),(1241,124528251687765581851000857),(1242,129207314808967),(1243,1058449279075868826),(1244,98967590600818),(1245,986376289995923603),(1246,10551929453568162258970),(1247,130307229155533),(1248,1589819052812550166),(1249,129207717552333),(1250,1135026960918650973),(1251,12987052816778589241376),(1252,6899875013319594303622),(1253,238046415151126),(1254,2312442310028077872559061452996626),(1255,73752592536779443454320793),(1256,207261968826400),(1257,846779546095444138),(1258,123709354016928),(1259,1058469622188777682),(1260,1085470876840091821),(1261,1855597951952027680),(1262,810742502202261534),(1263,9335151511563212128460),(1264,15089999657227509891106),(1265,16443482292),(1266,1139513522142945450),(1267,139104060145844),(1268,175933739204640),(1269,1139531116342124698),(1270,72846488431799447536992288),(1271,9298244509318241452204),(1272,1139534415481356435),(1273,36574286124867380446691360),(1274,8892389103803269775531),(1275,986399381686542483),(1276,1042471548207216034318083653688),(1277,1292583676697788442),(1278,104576400452743212436971546),(1279,1134992874514653275),(1280,2176968019871126495254),(1281,8264857502583775559738),(1282,8265123232005697019962),(1283,1139543212647907497),(1284,284744042757759830836367278102),(1285,37783396492986987569192977),(1286,788217355762933793),(1287,9298240006267967594700),(1288,12618009843415447429145),(1289,13318999627365622546498),(1290,986391685037899935),(1291,10552235715936553009183),(1292,1135026963334570077),(1293,1135030259722166361),(1294,9335151511563211866284),(1295,4381495706021261461097490666356870),(1296,1053962173263995039),(1297,10551929440373620023313),(1298,8892357587948841181337),(1299,12765709898993713274909),(1300,1139543212648267957),(1301,139104060408020),(1302,1085497267870924905),(1303,981853444485333021),(1304,1020159311048953521966351319072),(1305,139104060408025),(1306,1441205211099496473),(1307,13652184952592550150194),(1308,11807001702241617248288),(1309,1058470170803527855),(1310,132506923581645),(1311,542278793642921171429886263318),(1312,12685041810),(1313,842271548018737298),(1314,102815746965650),(1315,9002857885867424759829),(1316,846779546028187787),(1317,120960977633482),(1318,8892357587952868163744),(1319,9298172442926029996188),(1320,1053958323832209555),(1321,1135039612953690313),(1322,125359158403281),(1323,8892389116998885998797),(1324,1441220604195176480),(1325,1441220604195110944),(1326,8892141388779454971934),(1327,1139544860908806325),(1328,103366643843242),(1329,1139543211641249949),(1330,1139539913106366621),(1331,797232803033186448),(1332,9335115476167445512380),(1333,8633913992795529773222),(1334,1135039612953829577),(1335,1139544862318485692),(1336,128653464035358),(1337,29319698112930490037305361),(1339,1932097572362125344),(1340,11806461172968749006865),(1341,139104395690157),(1342,129207314882773),(1343,990912328639144093),(1344,9298140884736309698590),(1345,1085497266528428177),(1346,8412701696994047139994),(1347,12619041168280206852168),(1348,93696068076206599713513494),(1349,131951998918686),(1350,1139543212648300761),(1351,13960298697),(1352,837753099548024890),(1353,5829828728713110102049),(1354,10201276470),(1355,123155503849561),(1356,15033630809),(1357,1008927827197239452),(1358,120410617364573),(1359,1288077325875019807),(1360,124829265238709666251997271),(1361,1670904189016703036),(1362,1085491218744606873),(1363,6936818041062713122950),(1364,9335156008563756302517),(1365,716156463526002742),(1366,16175112368),(1367,11745247262),(1368,12618581872587074895894),(1369,138546586230870),(1370,1058449279075877039),(1371,8043492070650799120522),(1372,1058442681200779430),(1373,129758144512209),(1374,13651113095330339184727),(1375,1135039055613829232),(1376,981870489063276637),(1377,990912328102273181),(1378,103367622207080622914215958),(1379,9298240006267967250602),(1380,124826055505240290765250582),(1381,8080516174183870578843),(1382,11437499272096421175318),(1383,8375664084311025746090),(1384,1139513522210095258),(1385,1053941280395296874),(1386,846779546028318867),(1387,1026919682631098536),(1388,981871590654828571),(1389,83566574952471),(1390,1008905284121591904),(1391,9298240006262598221958),(1392,86445058993852977741291542),(1393,27808651491857247890653213),(1394,810742502202146832),(1395,16174620817),(1396,11437373169657520111647),(1397,1441184869798633497),(1398,777516413555760094553181634604),(1399,16913440985),(1400,8892389092256384262289),(1401,1105966),(1402,32040223946949318993838107),(1403,129206240100438),(1404,8744598960837414461610),(1405,16106831919),(1407,102816485187731),(1408,123709554950289),(1409,1324083581899038743),(1410,15704399958),(1411,842259452384034902),(1412,1085491219751231641),(1413,1139514622124294230),(1414,131957100085276),(1415,129207382007955),(1416,96217066422358),(1417,12507342870528404086818),(1418,96217066455126),(1419,1085497267669303441),(1420,1085466478122491990),(1422,564566551271195428713596698780),(1423,132506923409578),(1424,6641584557594231545942),(1425,1085495068646047889),(1427,8412728726285708402833),(1428,15704457263),(1429,1026944424662933657),(1430,188022327369750),(1431,4611951758295341195293),(1432,131957100593242),(1434,792727003308638254),(1435,176473763995674),(1436,270242368069034010),(1437,309521584070576447957808668704),(1438,1026944424864317652),(1439,12765583798204147130397),(1440,96768433111086),(1441,14020088509750529630285),(1442,1425515),(1443,309519770017737215563647942678),(1444,8412670170694258139277),(1445,85772108693537),(1446,139104395567249),(1447,9335061411529963667552),(1448,626470506330030850226552897681),(1449,9664143376),(1450,1441231049622675488),(1451,9298140877039728304144),(1452,1135039057962598461),(1453,981871590655615122),(1454,8855419025868774957083),(1455,72846488039968137544138784),(1456,36573585126071830688751648),(1457,436899197002965021),(1458,1085497268139008167),(1459,119852807479319),(1460,48362899556348220757033074),(1461,837732208960856091),(1462,132505111232681),(1463,8264983604474263158880),(1464,1067478468093370536),(1465,564566249851307184059699069068),(1466,6973711527561804357718),(1467,98967590600761),(1468,810742502202245148),(1469,9298244509318241558704),(1470,9298212975316300472413),(1471,203961487540246),(1472,29319808829438023770046493),(1473,10551974491763392094230),(1474,129207985717422),(1475,86871619936289),(1476,1134992876058189917),(1477,1135039612953428137),(1478,8670987639219748421766),(1479,1053922586415644719),(1480,9298140883638609731611),(1481,72846193360509896332935321),(1482,8892357587952867737753),(1483,76171182140359338062487722),(1484,1053925883809448025),(1485,1139534415481405600),(1486,1414224295265525786),(1487,11584825526706189361181),(1488,11585118260681968443421),(1489,1414224295265525810),(1490,1008905284121591897),(1491,194065950040086),(1492,129207313866835),(1493,131956428636249),(1494,981850695974756381),(1495,837753100084658209),(1497,6899798441129537486876),(1498,56825306493165181198278796),(1499,6899793937529641377825),(1500,3357676757270472687647),(1501,1085492868750590150),(1502,2535600816706162261670368614023197),(1503,123155504037921),(1504,6899798441129268748321),(1505,123157047656481),(1506,96217871425569),(1507,125904685375521),(1508,96217066422392),(1509,8670996655768476369050),(1510,130306893635789),(1511,16175112400),(1512,86871888756769),(1513,1441235452031139869),(1514,1080947483117223969),(1515,37783396492987537861902365),(1516,1013430876934234265),(1517,8855279415932480438384),(1518,12765561280206010277919),(1519,1053965467771551777),(1520,1008926173902356513),(1521,981871590655082529),(1522,86871888822305),(1523,1013428676904296593),(1524,1139543212648112304),(1525,131957099724847),(1526,16108044335),(1527,175932061384736),(1528,1022419930287661190),(1529,1013413282802032797),(1530,842269349062525062),(1531,11806758476523107713056),(1532,11621863147636018077725),(1533,1080987066341130273),(1534,123155906494497),(1535,123155905953825),(1536,71333560175304735186067596),(1537,933921),(1538,716156463526002802),(1539,87420973490290),(1540,16107061295),(1541,11677876337),(1542,10671497262),(1543,15704408111),(1544,123617277192007761631961122),(1545,9335038892431912616083),(1546,1589833896957722674),(1547,12013920402),(1548,1544785255830536266),(1549,3210102802479893921814),(1550,215419400557778545337688121373),(1551,284752505349182113926925770781),(1552,284752505349182113926925770778),(1553,12765664862997775466522),(1554,1139544860908789941),(1555,132503030800430),(1556,227808473501008999829354053663),(1557,11621840609843316252698),(1558,83570937487383),(1559,139104395993293),(1560,1139534415279661201),(1561,1139534415279677597),(1562,11806974655902626807840),(1563,103366643761203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522839,get4 s2522839 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522839 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4040ab829d1641 0x128422785931332 0x18c4127883d074a 0x8407f483d805a) (w 0x1ef441e831b055e 0x1a7c304864d0696 0x20142e488071196 0x1ccc3d885050292)) (q (w 0x40c38986310f36 0x1b5c0a2812d0f5a 0x2c1c016802f0ee2 0x1ecc23b87af0136) (w 0xd2e59b831a8293 0x18c401080ff055e 0x2016583802d0206 0x18443de86531189))) (q (q (w 0xabc064831b0b22 0x147a41ec4150c62 0x261407b81470b2a 0x1c4c3188805107a) (w 0x51409687ad0206 0x2c1c016802f0dae 0x1ecc23b87af0136 0x1bac12b41478292)) (q (w 0x50c39a808b1802 0xb43d980c50186 0x147a0a1c24f160e 0x261407b80c90b22) (w 0x1eb408187130c62 0x50c583802d025a 0x5140178149028e 0x50c40e809b0dae)))) (q (q (q (w 0xbc0a28149028e 0xbe04d8b07005a 0x1d62064c7b308ed 0x50e133826f15f6) (w 0xba0a2c30316e9 0x2045b9402f832e 0x15745a1861e8103 0x128413f84250846)) (q (w 0x16ac22785eb093e 0x8740a882fd0b46 0x193418b82e90512 0x201c046869f0c12) (w 0x263440980e70b92 0x32c01087bb02be 0x1ec408080f9055e 0x1dc4318879b0e66))) (q (q (w 0x26c0f081410596 0x1bac57d41478e26 0x7dc04587590293 0x6f407f804b00ae) (w 0x2dc06287b301ce 0x1ebc018802f028e 0x2d2202bc1970192 0x7f40a4808b06ce)) (q (w 0x943ac80ff03ee 0x31402b805d0042 0x1ebc0cb87b3028e 0x9601780310192) (w 0xd8407b80c5085d 0x314375405783fa 0x20820a3c1970102 0x137402b857b0196))))) (q (q (q (q (w 0x1eec45a81470a9e 0x3240cb86310f66 0x9420a802f0062 0x18c429c40318e26) (w 0x3243d787bb116a 0xc43db8025082a 0x98a012c6d70286 0x17a41d38031847e)) (q (w 0x78c0dd85d10c3a 0xc6c18b82ab043a 0x127c25084250846 0x1cd414287bb116a) (w 0x5440a6844f009a 0x2dc2fa86090c9a 0x2c1c07385cb100e 0x1ec4065802102be))) (q (q (w 0x1dc318879b0e66 0x3243d781970ee2 0x940a2894b0e26 0xc442740578136) (w 0x17a42ae827f0a72 0x168c2e882fd0bd6 0x15ec10e80d303d2 0x205418d831702be)) (q (w 0x194430985cf0bf2 0x1eec24f89f30cae 0x3dc1428415055e 0x13403e873501f2) (w 0x1ec40a8814d089e 0x1dc403b86310e66 0x1ebc0cb81410596 0x5144a587130192)))) (q (q (q (w 0x9602b809b004a 0x2dc02f805910d9 0x2ad2012c02f004a 0x223a017c233045e) (w 0x1a6419c40318326 0x15e0578282809b 0x224403ec42d17cd 0x83461b40c984b6)) (q (w 0x50644d8b05054e 0x50e3048c351609 0x51e31883070282 0x20cc45a86310285) (w 0x97c27541438136 0x11ba0a4cb05041a 0x40c0a487ad026e 0xc0413a8735119a))) (q (q (w 0x2c140a082a7060a 0x1bd40a188071136 0x20cc3b88631028e 0x2c520a0c8b50136) (w 0x110a0a1c1390276 0x2c1c37a846113fa 0x40c0a187ad00e2 0x18f41538275119a)) (q (w 0x18c461a86091136 0x22d40a087bd160a 0x26c41987710f72 0x1cc1b787ac8283) (w 0xc1c52086f504be 0x934127863105d2 0x5040e8809b041a 0x50e41985290f6a)))))) (q (q (q (q (q (w 0x7140e4805d04e5 0x13cc530804110da 0x8341268531136e 0x1ed40a081d10136) (w 0x1c4a02ec8330a52 0x1040ae886d00da 0x201c52088cd0206 0x1ed445a8c350c12)) (q (w 0x26c31888330a52 0x4bc237414780ba 0x15520a4c6310206 0x233413a81431566) (w 0x1ee402e81470292 0x182435388070f76 0x14a43da88b5186a 0x12dc04d86311066))) (q (q (w 0x50c0a488cc8377 0x6ec563805d028e 0x22d461a8609100e 0x14a43da820d049a) (w 0x14c4419814103a2 0x136a02ec6310136 0x76c0a0c54f073e 0x50e39a8b1909ce)) (q (w 0x50c140814915a1 0x1c458841478a3a 0x15da0a3c1470377 0x16442ad856b145a) (w 0x1ecc10281430602 0x201c0a3860d102a 0x18c415c831b0c12 0xc0414b859083c7)))) (q (q (q (w 0x7f44f2814283fb 0x1743db814703c6 0xc6c30488070136 0x51e3b886310572) (w 0x185a0f1c20d1259 0x3e2117c89109ca 0xff403281a106ca 0x19ec4598139112e)) (q (w 0x1743db807110da 0xc042c981c500d6 0xa7414d80730136 0xb1c47e81431216) (w 0x95e04d805d0f6e 0xa042b580c10545 0x141c28e81430602 0x1354436854f0a92))) (q (q (w 0x30603587b303ba 0x172c2ad8a97105d 0x27c0a482a301ee 0xd940d082e11166) (w 0x714180867b0502 0x1cc038814310da 0x3041268065040a 0x1edc03588b504ae)) (q (w 0x25ea060c09b00ba 0xce43a683ff0602 0x2364269894f16e2 0x8bc2a68b6d09ca) (w 0x30461783bf0c2e 0x1743db81e30f66 0x3060a3824f0136 0x1eea0a1c1e90b69))))) (q (q (q (q (w 0x22d447040c18182 0x13742a189d305d2 0x141402e87b70136 0x8341ce8502828f) (w 0xba427981ba8293 0xc6c305869f0b0a 0x1414318824f116a 0x6ee04d820d09fa)) (q (w 0x6ec0a381490a9d 0x1edc04d820d09fa 0x2be44f7414780ba 0x292433d41498a92) (w 0xbe423641bb828a 0x1c40eec1bb0dea 0x18c458c8269116a 0x78e04d805d0f6e))) (q (q (w 0x22d42bb881717ed 0x18c40f1814909ba 0x1ef402e87b70136 0x7720a4c7bd028e) (w 0x15dc26e84db0682 0x22d418d860d102a 0x93c58c8269048a 0x1743db86310136)) (q (w 0x22d440c898e83bb 0x6ec37a81e38c62 0x1c426e8b8b0f7a 0x6ee04d805d0f6e) (w 0x27ba0f4c1991449 0x1edc5c587350376 0x77404d820500ba 0x1eec55981470292)))) (q (q (q (w 0x1eb2060c0c10f7a 0x6120a3c7af046a 0x93c45a831b1232 0x1743db87710c62) (w 0x28ba0a4c09b096e 0x1bd446689031596 0xba40a28295116a 0x1ef4559814913a6)) (q (w 0x1eec0e287b90c62 0x83402e87b709a2 0x52604d80c10972 0x8340a4851103f9) (w 0x26c06084b909a2 0x10f2060c05d0f6e 0xf6c30e810308be 0x9d413c83e905ce))) (q (q (w 0x199c31785550aa6 0x15dc1a882030cc6 0xda43cd87b10af2 0x1ebc23a83c48293) (w 0x156c498844f0942 0x194c3dd88b50292 0x184431e86a7102a 0xe9418c86090c1a)) (q (w 0xc1c42e824f0dea 0x7842738a0705d2 0x7f44f2873514c2 0x12dc3dc87710c62) (w 0x12e4288809b0a02 0x2fa20a4c05d0f6e 0x61653486eb04e2 0x151c12784dd1035))))))) (q (q (q (q (q (q (w 0x22d40c281bb8a9a 0x156c3d986310f76 0x14442c885950806 0x279a0c2c05d0f6e) (w 0x77625c81c50a22 0x115c49883f90f59 0x141c3d784a1089e 0x1bd43088653077e)) (q (w 0x77417483070632 0x18c4273885d074a 0x77612784b90f66 0x26c39a83010309) (w 0x6140ee8a06830b 0x82402e87b70182 0x52625c809b0292 0x18c415c8ab31201))) (q (q (w 0x14143dd81858f7a 0x273c54b41dd85d2 0x20d41df850711e2 0x113c353855307aa) (w 0xc5c48184150c12 0x2acc2b787270376 0xba40ee87bb0572 0x12dc3dc87b30c62)) (q (w 0x46a0eec7bd0972 0x1e42508437006e 0x364069846f0aa6 0x201c35385b90ca6) (w 0x182430786110a1e 0x1b5c12a8a790e26 0x209c54b80250d72 0x18c43cd87330f5e)))) (q (q (q (w 0x1d643dc809b0596 0x1dc415c84b70182 0x243c37a81491566 0x18c41d283bf0f5e) (w 0xae43de805d0f6e 0xde0a48ab30ee2 0xdc0dd84f714c1 0x12e431882b91566)) (q (w 0x1743db814903ba 0x1e63dd809b0ee2 0x29e42a784f10c19 0x1eec45a8ab3006e) (w 0x1dc431886b904e2 0x1743db80c10eb2 0x1e40e481c50292 0x25e44b5814680f3))) (q (q (w 0x133c2bb868f0d3e 0x34e02e87b709ba 0x113c20a894f152d 0x1a7c40a85830af2) (w 0x93c18d860b0c1a 0x1bd401280d30a9e 0x141427a818505f2 0x22d455980370376)) (q (w 0x12e43b886310f76 0x5243de805d0f6e 0x2b0c37a403780f2 0x113c22a846b0f5a) (w 0x34e53c87ba80f3 0x160a06cc47f0b99 0x1a7c3de8505122e 0xe9431884a10c9e))))) (q (q (q (q (w 0x1743db83bf0f5e 0x195c30980d28237 0x1eb422a80d38942 0xe943b8863101b2) (w 0xefc3d783c30d72 0xeec3d984090f7a 0x1d6429687b50136 0x51e02e87b70182)) (q (w 0x1bd4235811b1575 0x1ecc20487bd028e 0xefc3d783bb006e 0x14b43da805d0f6e) (w 0x34a0a3c0c10eb2 0x2d92069c63108ae 0x139c22a84db0236 0x1bd418381450f7a))) (q (q (w 0xddc1cd87ad01a6 0xe9401b87710136 0xefc3d783c30d72 0x14b43da805d0f6e) (w 0x34e0a380c10eb2 0x144408d80790f79 0x14b43da80d309f6 0x1edc04d83bf0f5e)) (q (w 0xdc060875900ba 0x34e0ef84da806f 0x1ebc03c845515ed 0x15e42278415129e) (w 0x183434f88150b06 0x2acc45a831b0c16 0x1edc318809b0f76 0x217403cc7bd00ba)))) (q (q (q (w 0x1414127852d0f6a 0x1743db85470a9e 0x46e01b80c10eb2 0x156c5598b0b0b21) (w 0x43a0a2c6310376 0x15b2087c7590a22 0xaac01287af17e6 0x160c11f86b908aa)) (q (w 0x1a7c03c87ad14f2 0x1ed406c86130bf2 0xba437a86970d1e 0x6140f185770a5a) (w 0x141408787bd1566 0x18c404d88b5028a 0x3043ac87b30ee2 0x139427384dd006e))) (q (q (w 0x1743db811b0f76 0x22e42358472804b 0xbfc0d740378eea 0x15cc45d405d8606) (w 0x17e406e8959159a 0x190433f88a70c8a 0x134c3a6407987b2 0x43e1c683a28183)) (q (w 0x3061e584d30182 0x46e20b84190c3d 0x12ca0a2ca290f05 0x15744cf41478762) (w 0x6161ca814e8293 0x230a08fc11f02c9 0x5ec3e941dd8a22 0x167c3118a8683bf)))))) (q (q (q (q (q (w 0x103c06a80db022a 0x78e348834907b2 0x306211ac80b062d 0x1c52122c69107b2) (w 0x95e348841116ce 0xed212fc2b90f2d 0x98e580825b00fa 0x1fe43fb816d10f9)) (q (w 0x1c7c3fd86ff0f8e 0x26b42678a570a56 0x98c127888f06d6 0xf044ea807d08ee) (w 0x96c58086a1072e 0x9be0328063012e 0x23a213cc16d0e05 0x223c1e0826f0182))) (q (q (w 0x306032825b04c6 0x1dfc3908c03153d 0x1f1c08b879284c7 0x25141078a4284df) (w 0x9fe4418ba0841f 0x2b32142c26909d5 0x303c04b42899146 0xa5e29487f0852b)) (q (w 0x1ff217ec52b012d 0x3743dc43418572 0xeec297850686a3 0x87c0fd885c86cb) (w 0xdae0c7896e86cf 0xdbe15b80cd1025 0x136a1c6c07304c5 0xe6e10685030742)))) (q (q (q (w 0x12aa055c0ab16b5 0x256a1cfc2b702e6 0xd8e07b80fb06c6 0x5321d3c24f140d) (w 0x10b433a43b5824a 0x5dc0af43c58856 0xfa6106809687b7 0xfe606e88a9153d)) (q (w 0x108e22585f10899 0x19e21d8ca550761 0x5cc38b442584ca 0x1f4a215cb870db6) (w 0x2a0438b442f8a56 0x10f65e387ce886f 0x1042236c20d09f9 0x135c5dd446f81a2))) (q (q (w 0x11d61998a3d06e6 0x224213fc27f132d 0x22345cd84b30ec6 0x2f3a255c3bf179e) (w 0x7244f244d1877e 0x147e09d865a89e3 0x148e3b484f10a45 0x147a297c8150b89)) (q (w 0xc144dc451f8272 0x16d620d849e8adf 0xffe25883ff106d 0x14f22e6c4c916e1) (w 0xccc52b45d193d6 0x17ae0998bb28bd3 0x13a1d5c4810755 0xe5c5e6404f8336))))) (q (q (q (q (w 0x3060ce80c08903 0x11b21b7c17306dd 0x2ab41d8402f805e 0xf2e5e783ca8763) (w 0x21fa2f8c36716a1 0x12fc0a1464582da 0x11d619a84748287 0xa7a25fc5230a41)) (q (w 0xc8404c429f8542 0x6360c683cc8133 0x162a107c00b041d 0xc4c4be42a18996) (w 0x81c28a88528627 0x148612a8b38879b 0x25a119c2331211 0x24bc207452380e6))) (q (q (w 0x198e20d89f28b17 0x1c5a33ac2b90e19 0x43437c467b9242 0x1c5449487228daf) (w 0x94c14785d28dd7 0x1cce5d7878a8ba7 0x1c8a0efc1df0e3d 0x97c3b647598cea)) (q (w 0x1df415c87f884bf 0x1ed615c8a588ed3 0x237437882f90f31 0x109613484248f7b) (w 0x2016225890d0899 0x189a3b0c2f10ec1 0xec47943818702 0x140a313c0190126)))) (q (q (q (w 0x306a27dc4fb0b9a 0xb52281c96b0676 0xf6413b843f1102 0x206656087fe9017) (w 0x12ee1fe8a550975 0x168437c817f0d79 0x1b3416187229037 0x2086096884a903b)) (q (w 0x14ec5e88b230e3d 0xc5418b84dd049e 0x220449e453b8aee 0x16a448a853a905f) (w 0x1a8c40a86a50c26 0x1c8c22787210c06 0x14ee38d88910e4a 0x14ea419c3d90e61))) (q (q (w 0x2244392875905f2 0x14ee38d85a90dce 0x1fca41bc2b91025 0x6ea41ec77b1256) (w 0xa6c07c484b8572 0x2ac16f40ff81fe 0x30a437740ab85c6 0x1bec448429b8de2)) (q (w 0x27ec0ad4853891e 0x220621089b290ff 0x281a44bc1770d65 0x20b436c48a384d2) (w 0x1bfa3d6c7ad0f96 0x1b32416c71f02da 0x1bba454c7230842 0x309245ac5b304ee)))))))) (q (q (q (q (q (q (q (w 0xb0c365429d853a 0x1dd4458871691c3 0x29f41ad833891e7 0x243e1238096921b) (w 0x9c248bc5a912bd 0x258a48cc21f06ce 0x5dc38f492180fa 0x225c386492b8d86)) (q (w 0x1aa435f81e8912f 0x2f7235fc17302ee 0x22ea03cc3d900f2 0xfd407c49458aba) (w 0x15541ec891c87eb 0x2af43d8491d8ab2 0x130c25e87c10fc6 0x1b1c49486c88f63))) (q (q (w 0x5cc39147c18d76 0x14ac3c949298dc6 0xfd61fd83f49297 0x256e05480a50bc9) (w 0xe461c883970a95 0x2f441cbc06505f9 0x23343b589b692bf 0x25ee2958af292df)) (q (w 0xfe24aec1c512b9 0x184c518497d8676 0x27e24c2c63b115a 0x13cc305860d05d2) (w 0x16ca4ccc20d186a 0x23dc304840b0d4e 0x1a6c48580fa933f 0x1a6a4d6c0ad0146)))) (q (q (q (w 0x26b64d680b10172 0x14fe18a853f0b09 0x230c2808b9d0de1 0x1ef22c0c5050b02) (w 0x1c433748c38afa 0x16042c2466f9292 0x1a5c34785b10d3e 0x14cc55188b48b03)) (q (w 0x106c37a49498aba 0x16044a48574939f 0x19bc37889cf1186 0xf5422584470206) (w 0x1bb442f86fd106a 0x113c2ae852b0a52 0x15f4478857d13fe 0x1c0a2c0c6f90e06))) (q (q (w 0x160429a86f9139e 0x1322c0c7030df2 0x154c1ea89d71132 0x1363858483096e) (w 0x24c00c81e30231 0x1a4421d88b50076 0x155c1ec84390cca 0x1a9c37a804d0dee)) (q (w 0x160c34e88ad0c7a 0x1ba437d85750a66 0x1bf42be85310de6 0x10ea00cc55d0a52) (w 0x10e433286910c4e 0x13437b855707b2 0x1bf437486fb0dea 0x1a9c34f85830a16))))) (q (q (q (q (w 0x1a3434788ad0c7a 0x16042be85310032 0x66381855d0a52 0x2bc05688cd0535) (w 0xee37a843507ca 0x19bc3098a5b0de1 0x1bdc02683df0d06 0x64c37382610076)) (q (w 0x14c41fb84b102ce 0x1aac37d88990afa 0x1ef42c3403b8782 0x1bc45ee863d0d3a) (w 0x2912049c55d0afa 0x244443f89990206 0x1bb4106815912be 0x24c37780dd0a56))) (q (q (w 0x157429486f50dfa 0x1b9a049c6f70e06 0xec4eb809300e6 0x1bb437e86fb1132) (w 0x1bd421086cb0a56 0x16042ae8529082a 0x258a01dc0190e06 0x1b9c0498979067e)) (q (w 0xec25684b50326 0x108436586fd0df6 0x160429484150dea 0x1a6200cc0190e06) (w 0x1bdc41a89631116 0x1bd400c83d507b2 0x14a437e85810df6 0x23844b386ca8033)))) (q (q (q (w 0x1b9c15c86548077 0x17e4346803b0326 0x1bda049c6830d4e 0x15f437d8945009a) (w 0xea026c6f50aba 0x1a3425884b31656 0x9dc02686a70126 0x1bc437786f50df6)) (q (w 0xee29486fd0a62 0x83416f84f3182d 0x12c420a8958809b 0x1a0404986e70c72) (w 0x9d4520855712ee 0x24e1ec86ef0aba 0x154a056cb9709f9 0x17ac37380dd16fe))) (q (q (w 0x1b2c04988cd0206 0x113c2ae883307b2 0x19ba049c6ef0dfa 0x24c37b885f088e) (w 0x25ec02680ad096e 0x1bf437a803b041a 0x113c29585290dda 0x1c0c29885810032)) (q (w 0xbc29340198afa 0x2cac258402f841a 0x984360403b8966 0x24e2138824809b) (w 0x1fe208cc5290fe5 0x1cc39141e38a52 0x834055429b8402 0x149e1a8877e8a17)))))) (q (q (q (q (q (w 0xc64304880702b6 0x161e03286c48b03 0x142c174858104c2 0x1c04081872102da) (w 0x4cc097865a8a17 0x142e28f8bf10a16 0x160603680670cb5 0x301a2f5c41b1339)) (q (w 0x13e44b54627917e 0x2a944b18b948cdf 0x26ec034865a8d1f 0x106c3fe469180de) (w 0x1ee2355c7b90d33 0x18bc1948349012a 0x94c14885a30286 0x28d42bc857b04a2))) (q (q (w 0x184c45688150636 0x1d1c32b864d0ca2 0x10d40c387670fc6 0x25660584270586) (w 0x94e1bb89b511a9 0x25424f844f181e 0x61c3b383c300b2 0x1b8460587f7084e)) (q (w 0x87c60740958ffa 0xd2621387fc8653 0x23c05a45a38dc2 0xd4c2b280eb01da) (w 0x15e42de898f0286 0xa3c2e982c30126 0x94410f87ff0ffa 0x1d9c3f18747049e)))) (q (q (q (w 0x170c30985310f92 0x2054327869f0cae 0x24e0c3849f0ca2 0xc6c128c2c30ff9) (w 0x127c32b86130126 0x28a42f84093830e 0x24c22784550ffe 0x1d9c60787c90fca)) (q (w 0xd243b38c090786 0x15a2049c0950dc2 0x15e42bd83f11426 0x2054329849f0ffa) (w 0x944164860d0c22 0x1e9c1d483ad0b46 0x1b1437081870fc6 0x29ca04ac7670126))) (q (q (w 0x1ff40c382c3084e 0x1b843b380950693 0x138a04ac0930d8a 0x16fc34380b50eca) (w 0x23c2bc861f0c3a 0x3ac07687fd07e6 0xea41d685a3093e 0xa40dc87e30f4e)) (q (w 0x194c30685c1102a 0x61c36282c90c22 0x1b8404980950582 0x24c36283490ece) (w 0x1ee2014c6e10ece 0x11ba047c6e10842 0x24e26d877f0676 0x24c27a84d70745))))) (q (q (q (q (w 0x27b430488ad0f72 0x137430b81ef077e 0xb2430688150af6 0x23c3b386e10306) (w 0x9c401487d50ffa 0x27b426e85150c2e 0x20543fe808f0af6 0x60c3b382c90c1a)) (q (w 0x1f541df86e10d8a 0x302437082510052 0xdbc3bf408f8ece 0x1dc2049c0630e42) (w 0x1b843e4821902d2 0x185a04ac721100e 0x25e44b1808506b2 0x1f9403183d1012a))) (q (q (w 0xa43ea819b0e02 0x24c3704085811e 0x17b43fe4093811e 0x182c042869f04a6) (w 0x1c044c782f90c12 0x87c3ff8c030336 0x24c127854d0a0a 0xa43ea805907a2)) (q (w 0x51c4344085811e 0x23c1e88085012b 0x24c12780290faa 0x1b8412887671812) (w 0xec2014c767181e 0x67412d8b010182 0x133c53384fe810b 0x234c25d851303f6)))) (q (q (q (w 0x275435083b1054a 0x2141df84b5154a 0xae41a8850e811f 0x23c0c987210efe) (w 0x1b1429687f10ffa 0x1d9c29587f7010a 0x9c2047c7e50052 0x15341cc84e7045a)) (q (w 0x1a8428985e906e6 0xefc042808f129e 0x14b429587f10fee 0x23e01487670fca) (w 0xf72049c0dd0efd 0x103c2da88c507d6 0x19340898b130836 0x172c40388a70c12))) (q (q (w 0x87c0af87fd0ffe 0x1f8c3a3824f0a4e 0x1ee40468c030faa 0x1641e1805f0cb6) (w 0x1fdc3b3852d0fe2 0x1f2205ac08f1816 0x16d4462844f04a6 0x23c3ea841b1806)) (q (w 0xc6c15c877e81db 0x300c07686570c26 0x44e02c83c30f72 0x2e407e808901f5) (w 0x9b44f689b9055e 0x87c1b38a8d0a22 0x106c60181130ffe 0x196c3dc87d50ffa))))))) (q (q (q (q (q (q (w 0x23c02c83c300be 0x20dc3bf40898052 0x2d43fe80890196 0x300c3b3852d0fe2) (w 0xd92044cc0b0fee 0xbe429040b58fca 0x36443787010206 0x2d43ff83770776)) (q (w 0x1b1460187670fca 0x40c29040b58112 0xeec3ff886f05e2 0x2d43ca836506ee) (w 0x2243628c030fca 0xa543b38c090ece 0x2c0208804816b 0x2d41bb89b500ea))) (q (q (w 0x2d614a808902b2 0x195c089c5cf04c5 0x1f240ac87d5118a 0x51e0478c03016a) (w 0x5a648c85c714f5 0x51a0dcc41b0f71 0x1ff43ea87b90836 0x14ac3fb81690ffe)) (q (w 0x1d9c0478089052a 0x24408a8012828f 0x57403d828f05ee 0x1a7c164831902be) (w 0x193c30985cf0b76 0x95422a84a10cae 0xc1c5b585208027 0x4c3ff840905d2)))) (q (q (q (w 0xe941dd8b630e02 0x1f2429587f7028e 0x2243628295016a 0x1f943f187a70e8e) (w 0x23c60187d50ece 0x22635584a28027 0x1f5418c86110ca6 0x1022048c08f1806)) (q (w 0x1d9c60487e50776 0x95404882e9181e 0x2463ff83a50ece 0x64402a8c0516d1) (w 0x4c390802900b6 0x14ac1e187f6816b 0x2463b380910d8a 0x1e54380818b0ea5))) (q (q (w 0xa417482f105f2 0x1a420a3c0130e42 0x11ac3e487010316 0x184432984a108aa) (w 0x1b1412a81470632 0x1d9c29587f70786 0x23c60187d50052 0x2441d280130e42)) (q (w 0x1ff407687b88123 0x244009872100d2 0xc6460786110ca6 0x3b63b38c03028e) (w 0x3b412a80630d89 0x3b600987210ece 0x1ffc048824f0651 0x1d9c29587f701da))))) (q (q (q (q (w 0x1ff42e2877e828f 0x303c42e87b909ba 0x51c18c860d102a 0x1f543b3852b0fee) (w 0x1ffc048808f1806 0x189c46f408f81da 0x1c840148191016a 0x3022009c08f0026)) (q (w 0x1ffc009829502d2 0x4e3b3809101da 0x4bc2c0402980e6 0x1e5440787c8811f) (w 0xf5408189b70bca 0x4c06e8959137a 0x6e415c85388123 0x1fdc3fe8c030efe))) (q (q (w 0x1a1400a85dc816b 0x17d427180eb0556 0x138414883ed0b82 0x10442bd85790b96) (w 0x18ec34b809112b2 0x8e421082bd0226 0x37460182e90026 0x2aa00ac7210efe)) (q (w 0x237c10689b70a3e 0x54370888f0332 0x1c405a87d50f72 0xba400987e50ffa) (w 0x5601487f70afa 0x50205ac06b0025 0x3ae27381db04d2 0x1c82076c5290fed)))) (q (q (q (w 0x201c0af811380e6 0x1ff415c83170c12 0x29455382e90efe 0x300c00980b50cb6) (w 0xaaa05ac0210196 0x3ac3fb4141857a 0x12e43f889b90a52 0x51e009820d040a)) (q (w 0x1fdc07582651371 0x4c25c87f10a52 0x9d44d887b88373 0x4c12681b9119a) (w 0x13644d34219828e 0xbcc0b389e884a3 0x9f2129c7ff0e02 0x1ac32d808d0682))) (q (q (w 0xc5c10b828703ce 0x94c12680230632 0x17f430482d303fe 0x261c59785c9100e) (w 0x4c3f18721020a 0x1e5438082f302ce 0x11ba011c0290ffe 0xc042b741e78842)) (q (w 0x1cc0ae8720842f 0x18042d7815d8026 0x9f6178825385a6 0x10a143c35102b5) (w 0x4c10f854f09aa 0xa1c3904291877e 0x2fa4204429580e6 0xefc04487d4854b)))))) (q (q (q (q (q (w 0x15ac2c94089874a 0x13944dc83390926 0x10c28e851b03ea 0x22410f854d0a9e) (w 0x237c0ae88070c9a 0x10e17480130fca 0x141c249856b0b2d 0x26e43f285450776)) (q (w 0x226009826904ca 0x156c3fe884b0efd 0x201c14a41f58b2e 0x1dfc1a0831b0c12) (w 0x4c1298043049e 0x10e13e87ff0596 0x51c03882810cb5 0x4c03582e305c2))) (q (q (w 0x114c1a283b684a7 0x22ac29288c508a2 0x1ff426e841b0b6a 0xa560bd87a70a9e) (w 0x7fc106827d0f29 0xe34009427d8026 0x30d452c8794857b 0xb0615c8c030026)) (q (w 0xb4e00983af0b0d 0x22f217bc2a5043d 0x53423f80f301e2 0x2dc112822702aa) (w 0x1f24035865b042a 0x10c08281170e02 0x300c3f280b50f2a 0x4c03880290e42)))) (q (q (q (w 0x7fc3f885290fee 0x1f241ae847e816b 0x8a4113811702aa 0x1e5410a8043044a) (w 0x3c60ff8c030fca 0x2dc078805d04a5 0x3ac01487210fca 0x12e43f885290fee)) (q (w 0x3c600980710cb6 0x37434c89c10bd5 0x1dfc1ea87fd0f72 0x2e456880b10ffe) (w 0x1c8460181470502 0x1c432d80b50052 0x2d607887010026 0x2d43ca81050085))) (q (q (w 0x1c8460180f10e02 0x1fc429487f70052 0x10e009806b03fe 0x205426d89530efd) (w 0x57c0b585cb0676 0x107406787fd0496 0xa4390849b1806 0x1ee400986e10972)) (q (w 0x201c4ed40438086 0x1ee426a82bd0a9e 0x1fdc021824d0d56 0x300c00987f10a52) (w 0xfac19585d68087 0x16d41a282d3070a 0x1934208840f0946 0x1e9c2e58807114e))))) (q (q (q (q (w 0x300c00982390fc6 0x3740af80b58f72 0x1aac3dc87fd0efe 0x13a401487211806) (w 0x1ff2021c0430173 0x300c14386ab016a 0x1ee43bf80dd0206 0x13a401487210086)) (q (w 0xd1414a89cc816b 0x10441f583a5070a 0x1aac4ac84a3093e 0x2d43f885290fee) (w 0x201c40a88a70c9a 0x1dfc14380dd0b96 0x1c432d808d0f72 0x1c8460187e30f4e))) (q (q (w 0x10c02381030052 0xcfc3a240438026 0xbfc30c8894808f 0x93c60182e9042e) (w 0x10c05c81b9038a 0x1c4279865a816b 0x1aac05a824700d6 0x136a05ac0430026)) (q (w 0xcec22781f50a86 0x1ffc208849f0112 0xbc446f88a70c9a 0x218c2e5880705d2) (w 0x1a64049824902be 0x93c01487211806 0x1fc429487f70972 0x1e5402180130172)))) (q (q (q (w 0xaf2021c7b9016a 0x296c044c609100e 0x4c03286c504c2 0x300c3ff87950f72) (w 0x45c08940b58fee 0x201c0ae40b98026 0x300c15c83170c12 0x1ff43ca80b90efe)) (q (w 0x196a05cc0b5002a 0x1c41bb89f100d6 0x4c05a80b90f92 0x218a05ac0430faa) (w 0x93c39080b981ba 0x28ec26c88c100e6 0x1dfc00987b91806 0x142c10c872081e3))) (q (q (w 0x7ec1cd80730572 0x85c18084eb03b6 0x3c41bd865b09e6 0x541068c0300e2) (w 0x4c3fe80b50efe 0x22416040158fee 0x543ff87b90ffa 0x160439040158efe)) (q (w 0x40c13a82b91162 0x300c4db82df09e6 0x1c8205ac013041a 0x4c08189bd011e) (w 0x944126408f9806 0x23344d589b9084a 0xb043048807011e 0x1dfc05a82170ffe))))))))) (q (q (q (q (q (q (q (q (w 0x1f9410682850ffa 0x23e00a87b90026 0x2d6617861b0c59 0x1ff415c8089062d) (w 0x1dfc17487b91806 0x2c5c028854c81e3 0x81c1328515046e 0x231c40c4051879a)) (q (w 0xaac2c485810196 0x201c44d869f04c6 0xd0418b86090c16 0x7443bf89610a0a) (w 0xbcc3dc8c03049a 0x8c38087950ffe 0x5404787e505ee 0x4c07880430faa))) (q (q (w 0x258c1d8887481e7 0x40c08687c910c2 0x1ffc01180f304fa 0x5460187e505ee) (w 0x23c3ca80430faa 0xa82079c70101e2 0x30bc30d8a6f0952 0x23c3f280231452)) (q (w 0x14407982691372 0x10c3ea801501e2 0x21a43ea40238026 0x9d452341138086) (w 0xb1c06882a901d2 0x13742f486a10dc2 0x44c20a8aef0af6 0x1ee43bf87fd0572)))) (q (q (q (w 0x170440a86091136 0x300c12783190c1a 0x14413489b911be 0x8c05a80f301e2) (w 0x4c02187d5002a 0x16a2011c08f0fca 0x2582028c3b110ea 0x10041e8803f0a2a)) (q (w 0x293425984b10666 0x1f5400a87e500a2 0xfe01180f10086 0x3a444e80b30551) (w 0x344210889b0b82 0x200c3fe86090c1a 0xbc452d877f058e 0x93c13482651372))) (q (q (w 0x4c05a87ff007e 0x23c3ca87b91806 0x8c0f486e101e2 0x10c3ea80150fca) (w 0x201c4568090807f 0x1ff45f784210c12 0x3c43dc8c030efe 0x543f281e90dc2)) (q (w 0x8c01f818f0e42 0x2152048c0430faa 0xb0c3bf83171012 0xbdc3ff82f10ffa) (w 0x63c3908091049e 0x8c0f486e1007e 0x54047879501e2 0x10c3ea8c030fca))))) (q (q (q (q (w 0x1ee40448aea802b 0x7a438040238efe 0x201c14b89970fee 0x10c3ea8c030fca) (w 0x18241a08a58807f 0x37401186e1007e 0x543dc8c030efe 0x5414b402385e2)) (q (w 0x10c14887d4807f 0x1fdc01187ff0596 0x11942d24023807e 0x97412c88150c12) (w 0x204c36285cb100e 0xae403282bd131a 0x196c046877f01ba 0x185c038806b09ba))) (q (q (w 0x8c60187e30e8e 0x1f5400987b90ffa 0x543f880ed0086 0x4c01487208027) (w 0x300c1a088128027 0x1ee40098093049e 0x4e3bf80290e42 0x5622884531019)) (q (w 0x2efc36d8063170d 0x233c11d82ce8047 0x5e43eb402984ee 0x1df201fc7230d8e) (w 0x2492021c6df01a2 0x10843e5408988f2 0x104420983d90db2 0x1b6c0688ab0811f)))) (q (q (q (w 0x18b44488b928123 0x10544344093954a 0x3a623c84488167 0x1c0a04ac3bf0129) (w 0x2dfc00640ed944e 0x25aa078c0dd022e 0xc040d740f3871e 0x93c40088f509d6)) (q (w 0x308c18c8a2706d2 0x13cc00982e907b2 0x140c3eb41138fd2 0x308c43f836908ae) (w 0x14a43fc801307b2 0x232c30481130fe6 0x3744de85c9100e 0x1f2c13c87bb0f02))) (q (q (w 0x49409c87230e06 0x2f22089c103025e 0x1c4338414780e2 0x1cc0af872282ab) (w 0xab413a82e682bb 0x17d4127824d03a2 0x1c8c2e5811310c6 0x1cc038815d0ce2)) (q (w 0xb8c174878100d6 0x5ac089814682d7 0x218c17484f282d7 0x19c41268177049e) (w 0x1cc391806b00e2 0x1eea0bcc0650d8e 0x7d63c081b981ba 0x76c039872302f2)))))) (q (q (q (q (q (w 0x9e40dc816a82f3 0x1e0403983030e46 0x44c27989ab1286 0x834089c14702f2) (w 0x1cc0fa8722828f 0x14a407587f882d7 0x6e6269896a82f3 0x1d3435086931211)) (q (w 0x15340dc83a1071e 0x6e63f483bf0c2e 0xe3c3a68c131211 0xa041d0839d0a9a) (w 0x10540d089ac83b7 0x28fc568805d0152 0xa0409c89f7089a 0x113c49d89c483eb))) (q (q (w 0x136c1d285410942 0xf64209833b0746 0x7d4103c7bb0f96 0x1eec00981b90fae) (w 0x2b5c29487f903b6 0x1fcc039806502f2 0x1c433884b90fd2 0x814123824b00d6)) (q (w 0x172c45381470226 0x5ac0ae88070c9a 0x20045e987028373 0x4e44fb8ad100ba) (w 0x1f5a0fac2810fd2 0x7d4103808f10ae 0x229c304864d0372 0x4c0ae85cb100e)))) (q (q (q (w 0x14a43fc81db0f76 0x1fcc0b5817915ae 0x1c433884b90fd2 0x814123824b00d6) (w 0x2f20aec1470226 0x59c13c803f00a2 0x1c8c29487f902ba 0x19c425c817915ae)) (q (w 0x194123806b00e2 0x8140a387f300e6 0x22201fc7e90226 0x14ec12d40518916) (w 0x233404b415d954a 0x5e6068802282d7 0x6e639288510e1d 0x76e35681730d51))) (q (q (w 0x76c0c181770d99 0x6600c86fe83b7 0x96a0fac2651571 0x211c3c942079242) (w 0x18c08e881a841b 0x1f5a10ac16702ca 0xae45eb4217975a 0x89e5fc86768433)) (q (w 0x1824114c89b1599 0x164c28d8aa8846f 0x1f2a11dc1cd0b2a 0x1f2a123c7bf0836) (w 0x2cfc3814249909e 0x2aac08f424b8fae 0x9362458624823f 0x200a129c0c90d65))))) (q (q (q (q (w 0xe5404e425d8326 0x204118409d8672 0x2741998401000a 0x11ec1b584b302ca) (w 0x1bba002c18f0246 0x94c3ba408182fa 0x2763bc818102fe 0x2ffa129c0551555)) (q (w 0x47a131c7790192 0x59c131805500b6 0x47c04e86ee823f 0x27404086d0813b) (w 0x1dd40228c308103 0x20404e86d1030e 0x30ca04ec8970103 0x2740c48775008a))) (q (q (w 0x1acc43d80810d66 0x18c38640818102 0x1bbc0bf86b302da 0x47e02d872c813b) (w 0x84396405580aa 0x59c022810084c7 0x9e405b84a684f3 0xa641f34279813a)) (q (w 0x2dc08f427d83ee 0x1140b38aab01f2 0x2ffa025c09d0096 0x2743bc804b08ee) (w 0xc3c09482628097 0x53c0ab80a50532 0x2040b3848911fa 0x94c5ff4081813a)))) (q (q (q (w 0x9e4077804b0102 0x23f413e808a8103 0x2ffc05283c7176a 0x59c3bc8aab0e5a) (w 0x12c04080ef013a 0x206010805904f2 0xf1c16281f70115 0x9e43bc805517fe)) (q (w 0x2dc06280ff0096 0x1140b3808101f2 0x18c5ff404b813a 0x16a402284ae80ab) (w 0x59c3bc808300aa 0x12e0258033013a 0x1de40c4803b0ee9 0x15602586b302ce))) (q (q (w 0x6243ba88650b51 0x1acc04e8779112e 0x1aca025c0550096 0x5cc36840558306) (w 0x63402a40818096 0x2743bc80810e1a 0x156022804b0da2 0x1b4402a81870ee9)) (q (w 0x66c593404b8096 0x4a02ac779008a 0x1b44012856d12ca 0xee425a818f0ee6) (w 0x123c2d4847b0f06 0x200c02287810ef2 0x9842b688128103 0x200c0c7877d0e1a))))))) (q (q (q (q (q (q (w 0x1acc02584b1129e 0x664040804500aa 0x15602287790c52 0xc52040c5370b09) (w 0x25c10082b90052 0x16c416785f90c26 0x18429e408384ee 0x1860b384ab1036)) (q (w 0x14742a4822511b1 0x2622045ca7b0456 0x1fcc2c682b912d2 0x22c0418b450d2e) (w 0x137418282e90396 0x29ec115851d0a92 0x236404b40838026 0x156c3c3889c8117))) (q (q (w 0x2d144c48061077e 0x1e5c12f87910b1a 0xc1417481cb0106 0x29ec2e3822b0616) (w 0x72c53d85c706ca 0x20e136838280c3 0x3ec080801f006a 0x7e0e181c9058a)) (q (w 0x18e434686650f59 0x5e456685f71136 0x59c00f87331532 0x1245dd401f804a) (w 0x8b440d8597029a 0xd741aa826d0456 0xcbc0b3851d0396 0x2761858a9a8093)))) (q (q (q (w 0x7c19785710091 0x18b4030851d0392 0x28aa00fc1670396 0xcbc28e8a7b013a) (w 0x2a0a04ec0610093 0xce42cc881b0792 0x14740e581c90ae2 0x3161c1881a814b)) (q (w 0x101c2cb85990456 0x7c04e80a5080a 0x59c0e5862d0a3a 0x1664041881a803f) (w 0x59c0e5862d0a3a 0x18b4024801f0ab6 0x7e0b380610396 0x29ea024c30b14f5))) (q (q (w 0xce41b0854b0456 0x72c52a83fd049a 0x2d3440d40838a3a 0x20c2cb85c7077e) (w 0x72400f89350092 0xc144f3401f8a3a 0x18b406240838392 0x8942e3838b0c36)) (q (w 0x7c53d830b0456 0x147404181670396 0x122c19c401f8026 0x72c04980c4813b) (w 0x8ac18581670a3a 0x7e53d801f1246 0x25a049c06d012d 0xbbc1a140a584ca))))) (q (q (q (q (w 0x1bf43c8810d0d16 0x12843c540c58f8a 0x156c2c7844f045e 0x184440a86530aee) (w 0x1e5c12f83170c1a 0x1efa077c54909ba 0x24f425080f98dae 0x182430885fb0ca6)) (q (w 0x4343e540ff862e 0x16c449e89110572 0x3fc31984a10cae 0xe94077844f045e) (w 0x29ec174822b0b8e 0x7c03080490106 0x15da07fc1cb0a3a 0xefc2e3410193a2))) (q (q (w 0x14bc3df411f94f6 0x24f447c85ff0f96 0x155c1208248829f 0x226c2fd86a7059e) (w 0x1cc04b8b550c12 0xe0c012814f15b2 0x3fc4c4855b023e 0xe9426e80ef04ee)) (q (w 0xba411585c70a92 0x14740e58a7b0106 0x126024801f00c2 0x4a030c2b90201) (w 0x2c0c15340498092 0x1d8c45e40838552 0x10f42498033090a 0xce29e842b0c56)))) (q (q (q (w 0x123c2158063177d 0x2d2c0318be481df 0x5fc5bc40ef81de 0x10b444640ff95ca) (w 0x59c07f81c7013a 0x27640d848701de 0x2740e68167111d 0x223a04ec0ef1036)) (q (w 0x3bc0b3809d0396 0x5fc381409d9036 0x3a42e840ff8d8e 0x49c095872c8203) (w 0x1b4506873a823f 0x1574398406d80ce 0x233c483800c8257 0x55e4388944829f))) (q (q (w 0x1a9c18b82cd0ab1 0x195c32684ef0c26 0x16d44cd8927064e 0x1cea0bcc41b07b2) (w 0x2cfa0c6c0110312 0x1bfc3be820d105e 0xf6450841f78f26 0x8964e287d68403)) (q (w 0x2292116c46111a1 0x1cc38d422f88f2 0x1e3c40581170493 0x11b43e181ff06d2) (w 0x9450784fd09f6 0x4c04b87dd0ef2 0xcd4262852b0a52 0x14c40e681c70992)))))) (q (q (q (q (q (w 0x94c26887e084a7 0x134429487e084a7 0x11b417e42638fba 0x134457187e10f1e) (w 0x13ec27e836903fe 0x71c26281cd04c6 0x1644174833110a6 0x229422784c90996)) (q (w 0x8be129822f0f86 0x1fa45bb81790e69 0x1cf40e581c7039a 0x5e611787cf0f42) (w 0x1ac408b82491709 0x13ec27e836903fe 0xba40e384c5039a 0x113c26484cb0b22))) (q (q (w 0x9263e1878f114a 0x4c0bc80730879 0x9243ee822f168a 0x1e3c18684850f86) (w 0x132c2c881cb039a 0x5e6452844f0992 0xba43bc8b610f65 0x1bec0c088a5089e)) (q (w 0x13242658591060e 0x1fa40bc822f0f9e 0x14d422a87c282f3 0x4c3ee8ba50906) (w 0x1f3c26287e10a52 0x72c0e38751045e 0x209a124c7e9039a 0x7345d287ed16ee)))) (q (q (q (w 0x151c1d281c70396 0x1fa426484c70492 0x94e0bc822f0f9e 0x2ab40c4808715c9) (w 0x132426382490a8e 0x71c0bc822f0f9e 0x21e12981cd0396 0x14e20bcc47b14fd)) (q (w 0x3220e3c2b90836 0x2a4c39d40c9810e 0x103c457857a8397 0x203c08b89a0839b) (w 0xf040ce84ae845f 0x9264ab8318833b 0x39a129cb450ce5 0x2002073c0a90042))) (q (q (w 0x19ac20742639436 0x1974294867284cb 0x2a401080e484db 0xccc1b883e081cb) (w 0x2a41bb83e484f3 0x2a413c8a2084fb 0x94a13cc0e704fa 0x9f413c837900e6)) (q (w 0x39c05480e501c6 0x13ec5a28ad281cb 0x6fc0de81c1036a 0x2a4010807300d2) (w 0xce2072c0e501ce 0x21c44740e7810e 0x9e6043888c84a7 0x22da13ec0871121))))) (q (q (q (q (w 0x21c44c4287810e 0xa5604386a08523 0x186a007c087001d 0x21c23f4297810e) (w 0xa9e04384928533 0x17ba156c0870cf1 0x21c44542bd810e 0xb0e04385068583)) (q (w 0xe4a0d7c087035d 0x21c42d42c5810e 0x96e043825a858f 0x2c72169c08708ed) (w 0x21c56b430d810e 0xc9e0438a84861f 0x2f2a194c0871775 0x21c4b1432f810e))) (q (q (w 0xcce04385a88663 0x17219ac0870811 0x21c0f4405d810e 0x36604380d883d3) (w 0xc2060c0870181 0x21c1b14031810e 0xd0604388388673 0xffa1a4c08706c9)) (q (w 0x21c1e24351810e 0xd66043882086a7 0xa921aec0870849 0x21c59e42a5810e) (w 0xd96043891686c7 0xea042c0870109 0x21c347403b810e 0xdce043890c86d7)))) (q (q (q (w 0x572103c087040d 0x21c05a415d810e 0xbde04382f6816b 0x222028c08700a1) (w 0x21c0024089810e 0x21e0438628800b 0x28020a0c0d10281 0x15da1bdc16d01ba)) (q (w 0xba41c1c68d0a7e 0x2fc42a989b70d4e 0x15f40178071096e 0x14ac04b88db0aba) (w 0xe2e351860d0e3e 0x15f40dc82f10101 0xe2c38786a30c1a 0x1c4c38f855d07b2))) (q (q (w 0x2aba040c4610dce 0x20438a8377088e 0x14ac04b88db089e 0x1945e840818e3e) (w 0xe2e06e896c8373 0xc8c22c438d8f36 0x18e41c543938642 0xe4c03986810e22)) (q (w 0x75a1c5c7a90f36 0x6192800103ca 0x253c1df8c2f0111 0x15ec2e284150f3e) (w 0x17e43468ae90002 0x374596863b115a 0xe2c3d585230e22 0x14c43cd87a90572)))))))) (q (q (q (q (q (q (w 0x611c801309d2 0x7a42bf8aeb0da9 0x19f4379879f0aa6 0x18d423084550c26) (w 0x37459688410c76 0xc84191831f063a 0x60008b448113 0x19520ebc0730e21)) (q (w 0xadc57581a9059a 0x26f416683168353 0x1bcc0f4879f02f6 0x6a436a837b0caa) (w 0x6a415c87a88353 0x18ec30985cf0bf2 0xbda0d4c0dd165a 0xc6c473824f05d2))) (q (q (w 0xc8c49942cd8572 0x6a43cd43258642 0x1bcc0b7879e8353 0x1e6c14c833107f2) (w 0x112c1fb8329067e 0xc8418e83770bca 0x306a0b7c0010f46 0x5bc081879b01ba)) (q (w 0x1eaa0b7c321063a 0x3c1b380130112 0x2bc402f8607017a 0xf6c35b80590786) (w 0x43d1815f02ce 0x210422781a90f0a 0x1bcc31d85cf063a 0x18d4465843f020e)))) (q (q (q (w 0xc8418f80dd12da 0x3a044c16f0f3a 0x2243cd40bd95ce 0x1e7422787548113) (w 0x7a41b58bd90de6 0x1ea20b7c3210326 0x1b540b7879f0836 0x1034596841501a2)) (q (w 0x2243888321063a 0xc9434086430c72 0x28ca0b7c79b0026 0x1eac2888297049a) (w 0x103431a867d0726 0x1ea4190831d082a 0x6043cf41a98f36 0xcdc23c82cd0de6))) (q (q (w 0x91431d879d0c26 0xc8418f831d081a 0x1e14009879b0f52 0x113c00087a302de) (w 0x1e7c0c980b482df 0x606210841b0daa 0x22b4498868d1299 0xae40c0840d02de)) (q (w 0x1e6c3d48321063a 0x43d180890e22 0xdac21c879c82df 0x1e7c5ec8193089e) (w 0x18e4321840d0836 0xe4c09586810daa 0x1e6c0d4816f0f56 0xc8418f831d0f52))))) (q (q (q (q (w 0x1c4400980010f46 0x137451c40018112 0x14ac3ab4089874a 0x4a0b7c0010f4a) (w 0xe320c0c681064a 0x1c443ce879b07a6 0x40c18f812f0272 0x4c2ac8275119a)) (q (w 0x1e8c19083230d02 0x1e1400087a50a52 0x181a000c16f0302 0x5bc038800100d6) (w 0x5bc1c681d68003 0x12b2000c0010c72 0xbbc5cf406b80a2 0x606023832682df))) (q (q (w 0x1dba0d4c331129d 0x15840a140018002 0x4f20a1c57b0af2 0x1fca09ec44b088e) (w 0x5f434541d783c6 0x60e0c182c882fb 0x1df43fc87b50f25 0x37401241e38ff6)) (q (w 0x1df443b877d048b 0x18c38f424d8ed2 0xc7636f8bd502e6 0x298218fc46b1779) (w 0x1eea190c3030412 0x16bc30489bd11ce 0x20b40b786010bf6 0x4c438f8103041a)))) (q (q (q (w 0x1e4c13b81270dfe 0x1eda098c77d0272 0x4c40094323937a 0xc964f5820c8263) (w 0x184c3be81e316c2 0xca63fc85b50cae 0x9fa19bc7690af1 0x9fe38f86ff105a)) (q (w 0x11ec3e9817b0651 0x1124227879304fe 0x1edc3be871f01ba 0x25fc3b4823484ff) (w 0x1fec4f583250202 0x1cc38f80dd04fe 0x9d43be8beb012e 0x1edc05781310bca))) (q (q (w 0xc4407481a08203 0xe7c36f83390296 0x1df453081f100ca 0x2600480730e3e) (w 0x5e43e98bab13e5 0x113c00982190dfe 0x1f4a13fc2b91272 0x1c7c416817b02f2)) (q (w 0x1fec55f827e864b 0xb5c2c8827f8ff2 0x24e405082750012 0x179425f82810efa) (w 0x4c403983251306 0x404003800b10ce 0x13c413f4009815e 0x1cc1928009040a)))))) (w 0x23a405781010efa 0x2609880af0bca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1338782651207984607975840436797446),(2,8302021240795375575192),(4,9003092092289367040112),(6,111829881506892948957519927),(7,98967590600851),(8,657604719695413264),(9,114),(10,117269494288334069109948482),(12,1080949680865435676),(14,15975195640698585022471),(15,1139543208486166561),(17,123155503128600),(18,86),(20,6369444173129812637842476311650351),(23,9298240006267967332527),(24,139103321710745),(25,9335137991967364071457),(27,554634920996343333100349292573),(29,123709823385753),(30,2332739577330310856679650824142879),(31,12550791288),(33,1080947480969535511),(34,1777718),(35,16174891209),(36,139104395567159),(37,442401),(38,1053921485226065969),(39,8301958157414907936913),(40,1139539363686490320),(42,15100780598),(43,14161445043),(46,6973711529761297465501),(48,4464634540573118095392),(53,1139539363686449360),(54,1008902534469926945),(60,299616249518986732075724759071),(62,123708548259985),(64,8519206292509740666384859980562462),(65,93702597957880921314410536),(66,132506251894929),(67,123709554950301),(68,11807001632414106058784),(69,128104917188654),(71,103371201042077302919839766),(72,846818694760563543327973761079),(73,10671415342),(74,132506252083360),(75,1425454),(76,2028471242300489109506482273075206),(77,1523798),(78,1139532212229767201),(82,132503030833198),(85,8043627195683057156252),(86,9298240006267967348906),(89,132506251952217),(90,1139543212648308896),(92,3210003715042895462431),(94,1085466477786718353),(96,123706937647249),(98,4746623645332425819207001845456928),(99,3911155618682440335366),(100,139103321661585),(105,127558517047473),(108,1058466322378612893),(114,1728663),(115,14228750536),(116,1139534415481421978),(117,132506319184041),(118,104577839343832351218745375),(119,139103053217825),(120,34760233285634434651316255),(121,1085497817425354950),(124,8265123215508995792923),(127,85771571626017),(128,8855423545965573988464),(135,121509995192518),(137,102816082641016),(140,15704457329),(141,123314123386405015691821122),(143,986374640459890742),(149,37783396492984790827851801),(152,1080984317495238768),(158,66499000662538279307149450),(160,11437526309087280939033),(161,62476170258213150084138149229938180130),(162,8892389110398862721078),(163,129205167054968),(164,37783396492986989851140125),(167,284755831075917288663650066470),(169,1085491220019650705),(170,96217066455160),(171,2535600816705977789725482202652727),(174,72846082387277389140992030),(180,9335137998013805740176),(181,1058448728715903022),(183,1414162721943052317),(184,1008893188151312417),(186,1053965468711075873),(188,1013430326775996573),(190,1441184320109912089),(192,1085487920276807834),(193,1441182670238457873),(194,66498631741153310279942292),(198,8264798949741574537249),(206,1013430876934185105),(210,80273610948643),(212,1085491219953025224),(214,203417369329699),(215,810744701695393960),(216,94018043199622),(217,98416089710726),(218,124804368777350),(220,96217871908897),(221,72846488431799449416040480),(222,92918531571846),(223,95117554827398),(224,99515601338502),(227,4464621025927757226016),(229,8264852994036614610977),(230,36573843362474465589395478),(231,23757406307),(233,11437526291494759424041),(235,16108044408),(236,1324087979945549830),(237,86871620321313),(238,9335137998013403193519),(239,1080987066475348001),(241,11807051246234088898592),(243,12618117929805699014681),(244,132506251927705),(248,101716571013289),(250,1085496714558021798),(251,4868238865723365283773584480288794),(254,1139540460647653546),(256,103367400765086945107173401),(257,1621357445551554600),(259,123709756219537),(262,1080966175620202557),(263,1058448727440834699),(264,837765199746654346),(265,1053937981860438154),(266,1008893737772933153),(267,1008926171352244253),(268,37783396492987537794793501),(269,11585046203638290464813),(271,1139543212648169648),(272,9335151511563212128465),(273,129206173704365),(274,1135030266030391389),(275,37782326473739374294351901),(276,15237528551280588808214),(278,104576695600647841765367834),(279,27506087995559712257204246),(280,544755278406032920444406988938),(281,1135037413930401981),(282,2213861508018545573910),(283,11843327641718031310870),(285,9335137989766931775669),(286,10588701346725672255514),(290,3691241495),(291,1008926169338945623),(292,11806997166751857737760),(293,104580348240637964166250555),(294,1080925486374453279),(296,1085496714558021799),(297,139103321718937),(299,103371201069098900751310918),(301,123709823328401),(302,123705863954489),(303,12482723897),(305,138553498501209),(306,29319698144469983294644246),(310,1080992563228393606),(311,8855419042361449373723),(316,139103322177696),(317,37783396492985339040170016),(318,139103322218696),(321,12081062034),(322,132502896591017),(323,139103053766856),(324,12654984380961251581974),(325,921139219441970303187357958226),(327,14020966716625668972576),(328,15101231313),(329,102816753819818),(330,123709622419609),(331,1139543212648243404),(332,121510733349021),(333,1053944575439495198),(334,139102986379445),(335,544759813944144032382082695302),(336,9335156015711991300304),(338,9335137998013872963760),(339,139103053611165),(342,98968060395688),(345,123617129618052973334986786),(349,26106216547),(350,1139531116476686490),(351,14315123789751940145186),(352,123709890978001),(353,16174973137),(354,1139534415481012377),(355,9335137998562219237521),(356,1441182670238515217),(358,96723400707168341942788128),(361,123705595469969),(366,846779545692618803),(379,1139543212648005808),(382,1425521),(390,65893357062023359596052636),(391,98967590625448),(393,34712057819312087065533747433496526225899220492322),(398,131951596797985),(399,309521584070576445756839034909),(400,1058448728850276509),(401,86447051044034763559264282),(402,72543629796640771955097633),(403,986399382491603098),(405,14499591248083033849922),(407,1058466322378703002),(408,123709890977992),(409,123709890822301),(410,9335137998013873062076),(411,13873032473868390760536),(414,215509111463942),(416,14228791441),(417,11843327642267988451354),(420,1139543212648259793),(421,252227969559552026),(424,1103505618529640608),(425,1139539913442271385),(426,132506990485703),(428,1013430325232271517),(429,129207314882761),(430,1085466478256726191),(431,65289705903524282327285908),(433,123709823844564),(434,1013424278790725789),(435,1139543212648169641),(438,12765628834200420605963),(439,30239791243289),(441,129207314882764),(442,1085496717511073962),(445,3209999211993493659677),(448,32040223946949318993838090),(449,8357293687853022903863286398681144),(456,1085495068377850032),(459,1187953),(467,1139543212647850033),(469,139104395944141),(474,56826413324833400558870668),(485,9298244509318241820880),(487,132504641462417),(491,9335133493863080427692),(499,98967590600758),(500,129205167022126),(506,7859263322892843270280),(508,3210102802481504583711),(529,76170591763467142023053466),(533,123155906756641),(535,131956428505135),(536,1013424278790733976),(537,11585037204685372932122),(539,9298167939323516395550),(545,4612208486565456117789),(546,123709823385745),(547,120960977551507),(558,3624255518),(561,123315045737123898500644930),(568,2515266406971510306941989988876316),(569,309521584070576447957808676896),(570,16175161549),(574,563003285641232413),(576,15906595021),(577,1135039063265132763),(584,1085491220019675281),(587,1135028616763613340),(590,12987070831177367224400),(597,139104395993248),(604,1917155),(607,1080994218401956027),(608,277331515939561726010775109666),(623,132505111175217),(629,96768768688297),(632,139100771688618),(633,103366643761299),(647,252227419736555537),(651,139103993176234),(652,139103993028781),(657,1302574),(666,37783396492999085485949016),(668,4464621025927824343072),(669,1013431425616298014),(670,123155906789409),(683,13651113095329869389874),(689,32040224014487368405155874),(691,503638508511097502809284319162434658304034),(692,1621353595046060072),(694,10604445719),(709,5131994359914411246737366922297366),(717,14351864145614343323654),(718,11843201539279130345503),(719,14499438098204019736582),(720,85771571437601),(723,14942159955973048975366),(725,15089887040847405711394),(726,123709823778905),(727,3514655),(728,3547451),(729,13651153631026661179442),(730,12987052816778924843040),(731,3318025),(732,3481873),(738,13872496536165609562167),(742,130304208887976),(743,3547423),(746,217710819360814),(748,222108865871918),(749,720663362091032723),(752,3350823),(754,129207314825370),(755,3383599),(762,3449143),(764,3547447),(765,3383611),(766,3416379),(769,14020088512500852293692),(770,128657893761120),(777,3547457),(778,3187043),(779,132506722246832),(782,14942313105852063088706),(784,29319808829438021958082586),(786,15034163405),(789,123155906691105),(792,704545),(793,15033172025),(795,284755528881373903497283764246),(796,3514711),(798,3383643),(799,27808651527885493341773846),(801,3514715),(802,265738768374538257),(803,113652309244507547402698829),(804,1134993977985441822),(805,711649014735487006),(809,3514721),(810,11437373169657520209951),(812,3252579),(814,1080944184179867760),(817,36574286124867380379582496),(818,12618090910408166268950),(822,277331515939597768003812868140),(823,8892398125847408066731),(824,80273610948728),(825,1053922586415644778),(826,86869539233822),(829,4543650976843788991229304192106526),(830,3416435),(831,3449203),(836,1058470171944370350),(837,1441184320109936669),(841,1139543211977171160),(845,9298001285247925452954),(847,3416445),(851,3383667),(855,8633918497494601515146),(863,8892344039765488967711),(871,8634089656272955900056),(885,916141521358084541188770512926),(900,3394610782210772688922),(901,15101288653),(915,37783396492985339107278880),(916,284753715345052498618726211606),(918,80273610948662),(924,981864992377716826),(925,1008886590141939808),(928,225331384312115152915699851293),(930,132504708784326),(932,8670987648568281907338),(934,1053962173532438726),(936,1135006073687965820),(940,10603667486),(941,6973711486325084610614),(942,103370832332375810365915223),(943,34759975017706602023346201),(944,4612172457768638611488),(948,16107044921),(949,1135011021960085660),(963,123157785288762),(984,24832065637),(986,11806479223651947700256),(990,138550948626493),(992,916151799441246122774821748752),(1025,1245241),(1026,120410080493714),(1027,3383583),(1028,2629919),(1030,14315123807345938333762),(1031,10551947470165694996502),(1032,9731891246),(1034,3449209),(1035,3088705),(1037,123155772473377),(1038,86871619608606),(1039,8264979067335235330075),(1041,3247018815222586794006),(1043,36574286124865180886564896),(1044,1135011021960126620),(1045,3579064711049474465818),(1046,1080950782457413665),(1048,4464634531776756580384),(1049,36574286205931623916429337),(1050,129207382008018),(1053,1950108670390173727),(1054,1441280530732941344),(1055,8855419025868775497821),(1057,86441553801713007995387935),(1058,86441775180671684450902047),(1060,1288079525166710815),(1062,131957100331066),(1063,1396182408629731366),(1064,1441220604195176496),(1068,2629947),(1073,270242368069034006),(1075,98416425255046),(1076,132506252411040),(1077,1139513522008596634),(1078,80273610948694),(1081,2892097),(1083,2066283060075646148630),(1084,1292586425543950368),(1086,37783396492986987569217565),(1087,27808651527870649867649046),(1088,124528251687765581783891993),(1089,2580767),(1090,4612208486017445126173),(1091,8265136760946588352608),(1092,124806650757288),(1097,1008921221938946095),(1101,3383607),(1102,4464634531777025081376),(1103,203963433877536),(1104,2213861520664204410902),(1105,1139543212647899305),(1107,3449175),(1108,711652309981650974),(1110,3383639),(1112,26296202859679909463449626),(1113,86871821705350),(1116,15033114678),(1117,111829918476942290041921591),(1119,842261101920067731),(1120,1058448728581857446),(1122,12987070831177367224352),(1124,5866762749257175728218),(1125,3416411),(1127,11437499272096421175334),(1128,12765664863547799822362),(1131,16106569775),(1133,131957100101662),(1134,138548934582331),(1137,1135035759427665981),(1138,8265123215508995563547),(1139,1441218405239021600),(1140,16108044462),(1141,16108044342),(1142,128657893621807),(1143,128657894260832),(1144,1135030266030686301),(1145,554644893711891847116704972826),(1146,129206173802669),(1147,37783174879837282938126358),(1148,287236849089221411937397956634),(1149,3039553),(1151,833263249520951440),(1152,4612208495361817772064),(1153,4612208486565724749856),(1154,37783211917442817523449885),(1155,3039543),(1156,1135037413930401964),(1157,102816753819802),(1159,11879669806),(1160,10469449756),(1161,13872496542212319518776),(1162,1134993975368638494),(1165,455612715245090992391564951686),(1166,916151799441142539984130727986),(1167,128649974456375),(1169,10201014327),(1171,19109802615014329022975860717146882080),(1172,86871620124705),(1173,1080950781652107297),(1174,1139543212648317098),(1175,103674724075314193145200672),(1176,1139544862318485724),(1179,139100838338653),(1180,990912328639144083),(1181,139104060407989),(1182,11585073225236054728730),(1183,16443400338),(1184,132506990543049),(1185,98967590600824),(1186,916113412467674390415538610231),(1187,134706013634740),(1189,131953878057007),(1191,132506252443864),(1192,15703916591),(1194,124255954870343),(1196,12617969311018801094687),(1197,129207314342035),(1198,131953543487632),(1202,309521584070549423609117614102),(1203,113643639274792352479641625),(1205,132506252296390),(1207,76170997447705630625464474),(1208,139104059367485),(1209,1013412731167154326),(1210,12987016787981636984849),(1211,1013412731167121555),(1212,129207314809030),(1214,7342195999587650764831),(1215,8855274911783164182555),(1216,29319808829440772280672285),(1218,103670001262959567227519008),(1219,1288061931168718877),(1221,170976205856790),(1224,986391685037965471),(1225,132505110650929),(1226,931027632500442595834974175257),(1231,436943330768375441550184362326044099100704),(1233,16926990841650492131721238),(1234,26599578080272879938953242),(1236,9335137998015013798062),(1237,102816485294234),(1239,87421510402081),(1240,3209985700644520198175),(1241,124528251687765581851000857),(1242,129207314808967),(1243,1058449279075868826),(1246,10551929453568162258970),(1247,130307229155533),(1249,129207717552333),(1251,12987052816778589241376),(1252,6899875013319594303622),(1253,238046415151126),(1257,846779546095444138),(1260,1085470876840091821),(1262,810742502202261534),(1263,9335151511563212128460),(1264,15089999657227509891106),(1265,16443482292),(1269,1139531116342124698),(1270,72846488431799447536992288),(1273,36574286124867380446691360),(1274,8892389103803269775531),(1275,986399381686542483),(1281,8264857502583775559738),(1282,8265123232005697019962),(1283,1139543212647907497),(1284,284744042757759830836367278102),(1285,37783396492986987569192977),(1290,986391685037899935),(1291,10552235715936553009183),(1292,1135026963334570077),(1294,9335151511563211866284),(1295,4381495706021261461097490666356870),(1297,10551929440373620023313),(1299,12765709898993713274909),(1300,1139543212648267957),(1301,139104060408020),(1307,13652184952592550150194),(1309,1058470170803527855),(1311,542278793642921171429886263318),(1314,102815746965650),(1317,120960977633482),(1319,9298172442926029996188),(1320,1053958323832209555),(1321,1135039612953690313),(1324,1441220604195176480),(1325,1441220604195110944),(1326,8892141388779454971934),(1327,1139544860908806325),(1328,103366643843242),(1329,1139543211641249949),(1330,1139539913106366621),(1333,8633913992795529773222),(1334,1135039612953829577),(1335,1139544862318485692),(1336,128653464035358),(1339,1932097572362125344),(1341,139104395690157),(1343,990912328639144093),(1347,12619041168280206852168),(1348,93696068076206599713513494),(1349,131951998918686),(1350,1139543212648300761),(1351,13960298697),(1352,837753099548024890),(1354,10201276470),(1356,15033630809),(1358,120410617364573),(1359,1288077325875019807),(1360,124829265238709666251997271),(1371,8043492070650799120522),(1375,1135039055613829232),(1378,103367622207080622914215958),(1380,124826055505240290765250582),(1381,8080516174183870578843),(1382,11437499272096421175318),(1383,8375664084311025746090),(1384,1139513522210095258),(1385,1053941280395296874),(1386,846779546028318867),(1388,981871590654828571),(1389,83566574952471),(1390,1008905284121591904),(1391,9298240006262598221958),(1392,86445058993852977741291542),(1395,16174620817),(1396,11437373169657520111647),(1398,777516413555760094553181634604),(1399,16913440985),(1400,8892389092256384262289),(1401,1105966),(1402,32040223946949318993838107),(1407,102816485187731),(1408,123709554950289),(1412,1085491219751231641),(1414,131957100085276),(1415,129207382007955),(1423,132506923409578),(1428,15704457263),(1432,131957100593242),(1434,792727003308638254),(1437,309521584070576447957808668704),(1440,96768433111086),(1442,1425515),(1443,309519770017737215563647942678),(1447,9335061411529963667552),(1449,9664143376),(1450,1441231049622675488),(1451,9298140877039728304144),(1452,1135039057962598461),(1454,8855419025868774957083),(1455,72846488039968137544138784),(1456,36573585126071830688751648),(1459,119852807479319),(1462,132505111232681),(1463,8264983604474263158880),(1467,98967590600761),(1469,9298244509318241558704),(1470,9298212975316300472413),(1472,29319808829438023770046493),(1473,10551974491763392094230),(1476,1134992876058189917),(1477,1135039612953428137),(1478,8670987639219748421766),(1479,1053922586415644719),(1480,9298140883638609731611),(1484,1053925883809448025),(1485,1139534415481405600),(1489,1414224295265525810),(1491,194065950040086),(1492,129207313866835),(1493,131956428636249),(1499,6899793937529641377825),(1500,3357676757270472687647),(1503,123155504037921),(1504,6899798441129268748321),(1505,123157047656481),(1506,96217871425569),(1512,86871888756769),(1514,1080947483117223969),(1516,1013430876934234265),(1517,8855279415932480438384),(1519,1053965467771551777),(1520,1008926173902356513),(1521,981871590655082529),(1522,86871888822305),(1526,16108044335),(1527,175932061384736),(1529,1013413282802032797),(1530,842269349062525062),(1533,1080987066341130273),(1534,123155906494497),(1542,10671497262),(1544,123617277192007761631961122),(1546,1589833896957722674),(1550,215419400557778545337688121373),(1551,284752505349182113926925770781),(1552,284752505349182113926925770778),(1553,12765664862997775466522),(1555,132503030800430),(1557,11621840609843316252698),(1558,83570937487383),(1559,139104395993293),(1561,1139534415279677597),(1562,11806974655902626807840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522839 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7c13fc17b0e3d 0xe8c14883298fa6 0xf7c209833b0e3e 0x16bc098844d07aa) (w 0xce638f80dd0c72 0x256420a83631755 0x1edc1ea83df0882 0x5e44168a9e86c7)) (q (w 0x1c7c2d783290e3e 0x148c38f833906c6 0x18e43be87b70472 0xddc3f78b450653) (w 0x2414089e286d7 0x1edc1b583388013 0x12843e943398efa 0x2eaa1b5c3a50522))) (q (q (w 0xcec19f840d0662 0x5940b3836b0746 0xf5405483df089e 0x1edc098844d0896) (w 0xe2e19c86530c72 0x1aba1c6c07314a1 0xe3449c83290012 0x2c19c838b06ee)) (q (w 0x62436143298262 0xa441de836b0fa6 0x2e8a19cc33f12f2 0x1a0c28082f30b62) (w 0x156437f84810ff6 0x12dc19380e7050e 0x1e4c00587490672 0xf7c1ea844f0026)))) (q (q (q (w 0x3052179c1310882 0x1d241ea82f3096e 0x2c4748b0f0bca 0x4c3c982770262) (w 0xe8c1488baa85e7 0x172c19d88a706c6 0x24ac54f83f91046 0x1c7c032877d01ba)) (q (w 0x1edc1ef83d500e6 0x2c00380748673 0xca430843638672 0xba419c82490653) (w 0x2be05783631322 0x23a41b5c97d12f1 0xa540ce438b87aa 0xc743e9847b009e))) (q (q (w 0x1c7c1c5827f105a 0xf7c098834100c6 0x1df419c87b70146 0xd8c4d780ae809f) (w 0x13e0548131009e 0x1df4027833905e5 0x13c2f288e8809f 0x2b32054c0730262)) (q (w 0x17fc2fa80af8ed2 0x67606580130f26 0x4c3c985f3015d 0x2a742c440af8196) (w 0x27ac3fd82f109da 0x1a7c3c985e50fde 0x9dc0ce82cf015e 0x27ac3fd82f10026))))) (q (q (q (q (w 0x2be3c98131009e 0xadc066817311ed 0x2bc05880b70dbe 0x2a438f87930026) (w 0x13c4f587fb0202 0x16bc19140af8262 0x20b44bf816f0c02 0x2a438f80af0dfe)) (q (w 0x1df43c9801304ee 0x13c03983248153 0xca418b40af8152 0xba43b480af0152) (w 0x24054813105c2 0x23a402780a91272 0x26098804f0bca 0x13e5c1888302dd))) (q (q (w 0x7da054c2370d15 0x64c37f87d3021a 0x2be0b282cb0316 0x249a058c42d0665) (w 0x62c3e9883f1756 0x1d0c45f8977042a 0x243e387b701c2 0x2bc3c941018002)) (q (w 0x1f1c1ec852d0202 0x25c3db80e10012 0x1f4a057c0730026 0x118441f87fb0062) (w 0x47437f80090f8e 0xf641134101815e 0x243e3801304ee 0x94c3fd87b70f26)))) (q (q (q (w 0x1bfc0038bdb0326 0x4043be80af023a 0x8345b087f8821b 0x1edc3be800717b6) (w 0x4343e9811d17f6 0x60a057c0af0202 0x2b243fc4101856e 0x1cc04b81010c12)) (q (w 0x2bc36f877d0086 0x1b0c00487c70f6e 0x5f2039c01300c6 0x202454f40af856e) (w 0x2c401d410d91ce 0xcda01dc199010e 0x22b43468253157e 0x1edc3fc83d912b2))) (q (q (w 0x1c7c00487c7082a 0x664009877d00e6 0x12340c284ae8163 0x2b5402983b4823b) (w 0x143c481809705d2 0x1fe43b4892b157e 0x1fec36180730e3e 0x474118844f04a6)) (q (w 0xb4c00580b70162 0x1df406e8199024a 0x18fa029c0730e3e 0xf64169844f1256) (w 0x1df406e87c70026 0x1cc38f80530f26 0x2c40cc84b10012 0x4ac3fc40538f6e)))))) (q (q (q (q (q (w 0x1b7c3be848f0ff6 0x4c3db83d900a6 0x8c2058c0090f8e 0xecc1488103017e) (w 0x18ec2e784b31446 0x2c425884150cca 0x1f1c00586c30f6e 0x2b6c36f80130012)) (q (w 0x1df4039871f00a6 0x1f1c3af871e8163 0x1cc38f8173082a 0x2400980530dbe) (w 0x2c63db80b11602 0x16544db89bf097d 0x2fe2478125060e 0x4763c9826f1411))) (q (q (w 0x2b6c15b89650ff1 0x1cc38f80130efa 0x14c36f80090f8e 0x2fc3fd41318f6e) (w 0x1edc3af8131082a 0xadc2878097023a 0x2c40b3819b0d86 0x1df402986df15b6)) (q (w 0x1c7c00487c70026 0x13bc2ec405380e6 0x15cc61a89de8163 0xa2c2a987930ab6) (w 0x1d411c80b101e2 0x18741d986870782 0x117c20a8347095a 0x104c3fd844f08b6)))) (q (q (q (w 0x8b44688c230cca 0x1f7c005800707b2 0x19f446586ff0f8e 0x18242e588a70b92) (w 0x14c5ae815b100e 0x4039871f0012 0x1cc029882d0f6e 0x1c06e87b6800f)) (q (w 0x1df4003c0730e3e 0x42d340538026 0x2c6000847080eb 0x203205fc0010c39) (w 0x419540f18002 0x4c6000859a823b 0x249a0adc0010b3d 0x4336417d8002))) (q (q (w 0x61600084628307 0x46a0ccc0010625 0x4001411b8002 0x600080148007) (w 0x2eda00ac2cb0135 0x724190419d9782 0x7d612881f483ef 0x2f42048c0910f5d)) (q (w 0x1c8a106c62b0d7e 0x23aa11bc7590cf6 0x1fca128c8db01ba 0x1fd43bd87910f6a) (w 0xde400588048517 0x2a7c1d2887885a7 0x10416942f386d6 0xb4c5878b8c85a7))))) (q (q (q (q (w 0xc4e22382d3036a 0xc763ec817b0e49 0x15e2190c52b0ff5 0xb42191c2b91512) (w 0xc6201cc2cf0072 0x17f421942d18686 0x26a117c5c9045e 0x1e4c13b83259162)) (q (w 0xddc189426f84de 0x852195c9b50653 0x1a4037801101c2 0x126c0c380230c56) (w 0x1c3a008c0630312 0x2164473418982f6 0xa9c11d4215927a 0x6438242a78612))) (q (q (w 0x74c2b185548033 0x6260c4878a83a7 0x81e5f2820717a1 0x25a003c0070cb9) (w 0x9ac04b433380ca 0x30c17f814c84d7 0x2d4c0bb87588187 0x5d40318bde829b)) (q (w 0x26c219cc49b066f 0xd14251434184ee 0x119c0c2811b0822 0x164c17488e6830b) (w 0x195c2ad86130687 0x264a1a2c4a3104e 0x128c41e857b074a 0x226c32986090d1a)))) (q (q (q (w 0x1fbc56683638bee 0x25a1b5c3390a72 0xde60f082690ad2 0x1e4446781e50405) (w 0x153c1bc8ad314be 0x1fd405f80490cce 0x13741a683a5070a 0x244c251855b0aba)) (q (w 0x205432985790af6 0x182430686111136 0x14e43f7844f0fb6 0xce41b141e58672) (w 0xe94272854e8407 0x14e43f783450476 0x112a1b1c24f0672 0xe944f68909071e))) (q (q (w 0xa2c2ae812d104e 0xd8c3fa8b7d11c6 0x14e43f7844f0392 0x79441e88e705d2) (w 0x173416e41c98672 0x25c35389ed03a6 0x209c4ec868d074a 0x157417a812d0af2)) (q (w 0x1fd45be88e30516 0x1f6c39f8ad30092 0x20f4473821d05d2 0x14e43f7820303ca) (w 0x20f20e4c1c90672 0x1fd20e9c33909be 0xe94413855d068a 0x1fbc22781c903a6))))))) (q (q (q (q (q (q (w 0x72619c81e50a72 0x1bdc3e6847d0f7d 0x796102809683a7 0x5f2101c6650f95) (w 0xc8c207420588aa 0x87640a85f5114e 0xa2e30883a514ed 0xb763c48b470f31)) (q (w 0x1e2415b898b1599 0x33e067875f0ee6 0x25a16ec2dd0f15 0x207c3df42f59476) (w 0xd8e081882a8647 0x51216ec78705b9 0x1cac0be8205089e 0x51620d84e90ee6))) (q (q (w 0x80e453821d0405 0x45c3f3800110fd 0x106c20c80dd07b2 0x600a88b9048e) (w 0x277200ac1450f01 0x2432e41459452 0x1d6429c871e86f3 0x374394438b8e46)) (q (w 0x56e0ad833c871b 0x52410a80550ddd 0x157447c414985e2 0x1f2c15c837a867b) (w 0x1fd21bdc7730dee 0x8da1c7c7fb0a52 0xe4e38b82ef08ae 0x8521cac1a11235)))) (q (q (q (w 0x714138439985de 0xbdc53782c7128e 0x250a163c51114f6 0xc241858319074e) (w 0x222217bc2c705d2 0x24f2184ca631276 0xc2e3c0880105e2 0x2f8c0b981e90db1)) (q (w 0xe6e0ac8be102b2 0x281c2a9824f113d 0x1654184855b05d2 0x5f42278a051262) (w 0x13a4397878b0f0e 0x26c1ec84b70a22 0x1c244b8823c873f 0x25c28881171092))) (q (q (w 0xe94453875c847b 0x2ee441585cb06d2 0xe861ec81171092 0x2a441d3c1e915c1) (w 0x183410188070f0e 0x1db416680dd0c12 0x1bba1d4c09b0f2e 0x2e041f3844f14ca)) (q (w 0x1dd445c801502fa 0x73c01e81ab04ee 0x8e445185d50cb2 0x8f41ec84e90a62) (w 0x9f44a7401587b2 0xefc6178941052e 0x144404d83a9002a 0x7343068088802b))))) (q (q (q (q (w 0x1e2c3c3821d04ca 0x22604d80dd0f2e 0x33c2e583a70da5 0xefc0358415043a) (w 0x26c1ec80dd0112 0x543cb876d04be 0x9dc06e822e8113 0x1f5c3c087f3108a)) (q (w 0x23ca067c3d9022e 0x22e420d82770572 0xe341d087748357 0x73608b81590356) (w 0xe3402240cf819e 0x33c1df806b082a 0x5600a80890136 0x1b4c37881e905b9))) (q (q (w 0xf6441980dd110a 0x1db43cc855d0136 0x26a044c0150f2e 0xc2c30085af1086) (w 0x22c2067c1170f02 0x5243c182770572 0x26c1ec8117039a 0x5600a8089019e)) (q (w 0x2db2044c10f0e99 0x54009410f84d2 0x5260f486e4802b 0x137452d88170ae9) (w 0x15742a68547049e 0x296c4c98574839b 0x1a943518613102a 0xbc40e685050b0a)))) (q (q (q (w 0xd340a141cd8aba 0x1efc12385c5138e 0x50e3e582b90e6e 0xefc0f488810db1) (w 0x239c18d82ed0286 0x226c32986090d1a 0x26c1bd86550bee 0x9dc3e582b90a62)) (q (w 0x4c00a87890ee6 0x144418489a8802b 0x28a403288ee8287 0x12ac573803315ba) (w 0x5641068167003e 0x7e00a817b0096 0xc7419182f10679 0x18c40ac818917fa))) (q (q (w 0x113c03c422f82f6 0x21425989290da6 0x59c0b9801f045e 0x8341e1839b0c62) (w 0x4c00a804b02b2 0x7e20d809a802b 0x543be876904dd 0x97c29c878a80f3)) (q (w 0x1a0a117c7870f2e 0x8f613b85671076 0xbac11e82b50649 0x45c13082d105da) (w 0xaec000423d84ee 0x26c1ec838d007a 0x14a43c082770fae 0x603c822f0a56)))))) (q (q (q (q (q (w 0x18cc04d88b90741 0x26a01ec22f0572 0x1acc35e8265838e 0x3744ba877484df) (w 0x194c407809b0356 0xc6c3048611100e 0x56401e826f04c2 0x4032822f022e)) (q (w 0x603c852b012e 0x1f1c3df82650ee5 0x600a80010f96 0x1d2c3f385290479) (w 0x268a01ec7810f2e 0x1b1c064880315b6 0x45c13b857d007a 0xf63cb8781019e))) (q (q (w 0x104c00d841f02b5 0x2ba44ac81150222 0x26c1ec89bd01ba 0x1824403889b115a) (w 0x6e39782610636 0x25c00d80650d69 0xf43b6825f0a56 0x1bba00dc00100f2)) (q (w 0x154067c2610c8a 0xf601e82b916a6 0x308402a80cf0d65 0xe5c08b803d0136) (w 0x600080790036 0x182444d8b671599 0x1dcc3e382610636 0x6c03286ba8037)))) (q (q (q (w 0x1dcc15c852b012e 0x43c487cb0f8e 0xe5c3e94001802a 0x5ec00a81590c56) (w 0x164003401b8002 0x1ad201ec92b00be 0x241c3e04079872e 0x76c0a68253159a)) (q (w 0x12c13b863102ce 0x1e4295809700ca 0x56402580dd007a 0x40bb8631002a) (w 0x46a000c0130036 0x71c30240158b56 0x1e624784448037 0xc2a067c3a506c5))) (q (q (w 0xcac08183491856 0x13c3818299064e 0x1f5c13b809b01ba 0xddc02387970f02) (w 0x172c50b41118002 0x26c06e821d147e 0x45e1bb87870eda 0x46e1a482870655)) (q (w 0x9dc15c81031161 0xbc43de8783064e 0x11cc5b08782829b 0x5360a6815b8836) (w 0x113c19580cf0895 0x46c04d814d0836 0x41bb8047022e 0x37447b40cf8222))))) (q (q (q (q (w 0x26c08bc7d90223 0x1e2c3ba86330236 0x41bb8047019e 0x11341ea82f2819f) (w 0x3740278703024e 0x19c4189844f0136 0x1fe413b82fd00e2 0xddc3cb87810fae)) (q (w 0x37410e414d85a6 0x12144c386ee82ef 0x1db43be85350f06 0x195c32885cf02ee) (w 0x113c04d841b0b6a 0x71e295824c8357 0xc4c117c071012e 0x1be20d5c3770356))) (q (q (w 0x37460e88f7110e 0x25c03883130136 0x1dd431982770a56 0x5340d5878b0fa6) (w 0x4c0008377019e 0x24440888704819f 0x11c0d441118dde 0xcc41608a8e829b)) (q (w 0xc4c1df822e8353 0x33c1bb81a90656 0xa6419540cf8002 0x6ae1bb83c3008e) (w 0x8be19f83bd0745 0x394016c02d07e9 0xa6441a83131496 0x59c0008377045e)))) (q (q (q (w 0x33c315853d0856 0x1244106423d82b2 0xf2126c16702b2 0xc4c025807105fa) (w 0x81c23d824d06ee 0x4067823d02b2 0x16d43c540cf8026 0x34c2a742078f2e)) (q (w 0xb0c07382bd09ca 0x34e09389eb07be 0xb4c25c83ab02aa 0xe1c284801482ab) (w 0x1a9432b84a10b12 0x96403286c6802b 0x61400a849e847b 0x201c2e788a70c9a))) (q (q (w 0x8f42d5815f0b96 0x3743f9874b0fce 0xac415a880105e2 0xbc43c080b90f02) (w 0x55440088f71002 0x26c06e804f0e06 0x1fcc3c08b4504ee 0x406787970fae)) (q (w 0x15e41748936802b 0x194434b88e7040e 0x3740bb89cb0c1a 0x612027c7870136) (w 0x26c06e8ae91822 0x184c2fc86530636 0x27cc34b8695130a 0x1e642ae87270af2)))))))) (q (q (q (q (q (q (q (w 0x1e1c3b6825f009e 0x543c6872f0f16 0x34c038872c809f 0xb4c25c82ef0dde) (w 0x201c4c340b98756 0x8ea0aac3190c12 0x13945bb80e7053e 0x43c2a6854f0a3a)) (q (w 0x16d44e3844f074a 0x173c4c3410f85a6 0x554127810f0cae 0xb4c39680d30dde) (w 0x2d1405c80710572 0x18cc15c877b008a 0x12e400a804f0136 0x43e00083ab019e))) (q (q (w 0x1dec20d80dd06d5 0x154454341558fa2 0x2c408e816f0c46 0x16d44e3834d070a) (w 0x22b440a86530af6 0x1834308855f0bf6 0x2e418b889d0c12 0x106c2be84350eee)) (q (w 0x2c604d83410136 0x27ac304893f0685 0x40c44d848501a6 0x307c47986550df2) (w 0x2e60ac877504ee 0x55405c80b11689 0x13c04d83ab021e 0x33c25c80150002)))) (q (q (q (w 0x11241ea88228163 0xc7c377811f089e 0x9a45c540b98836 0x65c0e683bb006a) (w 0x2e406580fd01f6 0x114169872d016e 0xc7c37782f102b6 0x2d14038841b0f06)) (q (w 0x200c31982b90ef6 0x4027809b055e 0xd605880cf002a 0x106c13d83410f05) (w 0x2e408b87748173 0x13c04d80b1006a 0x14a41bc4015802a 0x1c40eb82b902aa))) (q (q (w 0x23ac42688e90136 0x416980cf002a 0x18ac0328b44802b 0x33c0ac803582ea) (w 0xeac0694015802a 0x5600a8012809f 0x2e6a032c0cf11d5 0x11e425583510442)) (q (w 0x93453683308163 0x272c34b89948173 0x1e5c36981770c1a 0x26c4018adb0682) (w 0x1a4c0228415052a 0x5400083bf0756 0x3ee067884d01a7 0x66c304804d1079))))) (q (q (q (q (w 0x1c586889b0a52 0xae40388c1f159a 0x23ac06e81d711d2 0x2c4069809b01f6) (w 0x54067800105a6 0x172c54f40078026 0x10543cb809b02ee 0x29b4198894f008a)) (q (w 0x540008007019e 0x200c56d88a0809b 0xcec08289a480e3 0xdc404d83a30222) (w 0xefc3de8071052a 0x1140268277082a 0x33c5368331129e 0x1c600a8001000e))) (q (q (w 0x226c40089b30dc9 0x200c56d82a911ee 0x13413b807103d2 0xcc44a78415008a) (w 0x33c00083bf14da 0x194026c007002a 0x33c026884c80cb 0x1da415c811880e3)) (q (w 0x34c47b838e81a7 0x26c03280dd00e2 0x4c0678007009a 0x1a7c3048382800f) (w 0x17cc44d855d05e2 0x4644268acd071e 0x3740ac80d3007a 0x2c405c804b0c62)))) (q (q (q (w 0x33c00a800702ce 0x11140ed40018002 0x4a003c1670076 0xae41a540018002) (w 0x13614a80fc802b 0x732032c47b0651 0xe9419540718b5a 0x2c62da89c7089e)) (q (w 0x2e60ac80850419 0x127a016c02d0395 0x1f2a069c8231752 0x3ee2aa87cd0aba) (w 0xd7a082c461044d 0x17944bc81710146 0x49c19f835b045e 0x256c1bb81670532))) (q (q (w 0x2d1419c88ee821f 0x37c063800c8223 0x14441aa8978818f 0x81208bc3490236) (w 0x1ce40d281198836 0xdf4402411b8ce2 0x3ea005c00b026a 0x5f207dc277001a)) (q (w 0x1f3208ec6f70dd2 0x4f208fc6e50402 0xddc0d4837705a6 0x4d611c8210824f) (w 0x9c209ec2390425 0x82c04b41558472 0x19e033809682b3 0x23fa0afc267012d)))))) (q (q (q (q (q (w 0x230404b416f8472 0x5d6275809682e3 0x25a0c2c9d3012d 0x7c404b419794ba) (w 0x6be0d78096834b 0x25a0e6cad5012d 0x2b2c04b41f1959e 0x81e11c86888403)) (q (w 0x25a105c2391351 0x8e435742119392 0x8861e780968427 0x25a113c9b7012d) (w 0x77404b405d80ba 0x8f6142809683bb 0x25a126c35d012d 0x7d404b40eb81d6))) (q (q (w 0x5a611c816883eb 0x25a017c02f012d 0x51c04b425992de 0xfe01f8096828f) (w 0x25a089c113012d 0x8e4124426597ea 0x1b603680968493 0x25a133ca6b012d)) (q (w 0x6e404b42699786 0x9be5e280968373 0xbda04bc8a3012d 0x8e408842718472) (w 0x50e11c81428223 0x22ea11cc239058d 0x1a5c2bc427d922a 0x12dc0068012850b)))) (q (q (q (w 0x240c0ab8630850f 0x1c941788715086e 0x106c5af89c6852f 0x16842ed806c853f) (w 0x59c0c38023181a 0x23c432980b08047 0x23743458b610c22 0x206a036c2b90e0a)) (q (w 0x24c606873b0bb6 0x30345df409382ce 0x12f42aa40938126 0x4541c041878986) (w 0x60c2fd821a8553 0x86e1748a6e8307 0xabe15b80d111ed 0xe2a15dc59d062d))) (q (q (w 0xaf639187170836 0xb0606780250a46 0x162a163caf300c9 0x123c01d88a90ada) (w 0x1ed2168c723004a 0xb44392827d11f6 0x94163871507b2 0xe6437342d18e46)) (q (w 0x1c3c168812715b2 0xb0406787230cea 0xa2456241278a46 0x43e0878b0e8513) (w 0xa5e3918915052d 0x202160c269024d 0x9f417881570cfe 0x1a040c7230e4a))))) (q (q (q (q (w 0xb1c38a8081091e 0x6e439186750c62 0x49c067870f0582 0x49e1a98c328103) (w 0xd4c064809d17b1 0x2062918080813b 0x940abc873053d 0x9ec3928511059a)) (q (w 0x1c3c3918675003e 0x55c166427d819e 0x106c13d87250a22 0x1c5c3918675004a) (w 0x124019814482af 0x1c5c13781568067 0x123c04b814482af 0xe240c140978092))) (q (q (w 0x240c30483ef0852 0x1ed4178827b1202 0x1b3404b8725122a 0x1c8c29884e903d2) (w 0x6dc576409784ee 0x1d42ef85e30106 0x226c2fd884f002e 0x854304810b0212)) (q (w 0x1b9c177868b0152 0x1c1c39184e9012e 0x884218408384ee 0x25e0b381db07a2) (w 0x25c0f4815d17a1 0x1c3c0ab808302ce 0x20406787230cea 0xe9419587888103)))) (q (q (q (w 0x20e413844f08aa 0x202084c99f04f5 0x8c04940818a46 0x344144402380ce) (w 0x1b22033c1490f9a 0x202049c70502fe 0x7444aa41459296 0x213c20682870b8a)) (q (w 0x226c45686a7102a 0x53a0a4c6090c1a 0xafc30a81cf047e 0x524473831b05d6) (w 0xae413b84e907b2 0x2c037865c8293 0x945d581490f8e 0x1d0c3ef80730fa6))) (q (q (w 0x33c0408a8b0a56 0x14ac3fc400b828a 0x2e040800b02af 0x10c4978ac50f8d) (w 0x49c20a80050dbe 0x10a002c48f1866 0x1437f80a90062 0x78a002c52b0572)) (q (w 0x9400287fb0212 0x20454582b90a56 0x2c0a28277019e 0x272002c08102ae) (w 0x44217400b824e 0x1406780811516 0x2f5407784448087 0x2012005c1670016))))))) (q (q (q (q (q (q (w 0xa4428409d86ee 0xbc430985f90b62 0x42625b82068053 0x1a0c2ab85550f8e) (w 0x2c3fd8abf0052 0x10c0a282770a56 0x33c0408a8b0572 0x2040ab80050c62)) (q (w 0xddc0918180800b 0xddc1b9814c8017 0xe7c3c440439386 0x27ca093c20b022e) (w 0x49c3cc855d0106 0x1e5c12f878b0f0e 0x156c10d82ce8107 0x1a9c42785550482))) (q (q (w 0xb34304889b0bf6 0x9c4125412784ee 0x1a0c34086130c86 0x943e583d9001a) (w 0x82c25b8127022e 0x3604080050106 0x516067827d0e2d 0x1b40a4800b0f99)) (q (w 0x1f643a787eb04c6 0x1a0c2d9400b804a 0x9ec47b80290816 0x9dc15c80250016) (w 0xc9a005c081028a 0x88c09a406d8246 0x108c26783750722 0x1bc18988c9065e)))) (q (q (q (w 0xddc103804700da 0x31a036c43505a6 0x35c34185fb0072 0x296447b80290c12) (w 0x1d82063c2f104ee 0x2fc2d582bf0a1a 0x2fe32f86610c2a 0x296c06bc1990941)) (q (w 0x1a9c30986530d3a 0x73c07d86830d02 0x31c15a82b1017e 0x8940be84170832) (w 0x2004012806d0f96 0x2c3a587e70fae 0x13a4041800d028a 0x5a2005c081000a))) (q (q (w 0x361df84ab032a 0x1b4c28982951611 0x1e642ae812b0376 0x943c483d9001a) (w 0x33c38783bf0086 0xae4002800b0102 0x82c25b812680db 0x1ef45c882148107)) (q (w 0x240a05fc2b900ce 0x15741788071089e 0xefc0218025017e 0x20415c806d0106) (w 0x1c0a036c00b000a 0xabc08286e303d2 0x943e5880107b2 0x1c8c13b8043001a))))) (q (q (q (q (w 0x33c005806d0f2e 0x1e2a005c0050102 0xca036c1890022 0x3e2019c62b15ce) (w 0xc5416a82e90472 0x9dc0a7823f0482 0x16c431981170f7e 0x1efc14386830c26)) (q (w 0x12dc0198011022e 0x1b431880810416 0xce06780050016 0x18ac29e81ab052d) (w 0x155408487be8107 0x15740148683128a 0xae404180110fb2 0x1b401982770c62))) (q (q (w 0x33c0058081000a 0x1c8c00887d68067 0x4600580cf0066 0x15e4019caa10d19) (w 0x1054227855d00db 0x21a425987890f32 0x1c3c1df8043001a 0x204067879704be)) (q (w 0x44005863102ce 0x1a0c3754083800a 0x19d439280290086 0x18c04940bf84ee) (w 0x19e15c863100ce 0xa434b80b30af1 0xae402180670aba 0x59c05a8631017e)))) (q (q (q (w 0x7a440188508053 0x18c55080ff0c12 0x1f2c1278415089e 0x10c04a88690966) (w 0xa43918801077e 0x18c40088083016a 0x33c002800b02ce 0x35c18c40058102)) (q (w 0x2e304864d0d3a 0x77a002c0050025 0x2bc37e40118a56 0x66c03c40298dba) (w 0x429188da80cf 0x148c13f4079800a 0x20619b85290fa6 0x5441fd80b707c5))) (q (q (w 0x1e2041c48513d6 0xcda03cc00517da 0x5fc37e40938a52 0x148c38740af8d82) (w 0xd3407840b38002 0x20541a281310af6 0x113c23483f10216 0x85444e860d01be)) (q (w 0xbbc34580a916c2 0x192c046804f0dce 0x1d6403c82d315e6 0x9400f87190e0e) (w 0x439180050972 0xeec153404f8166 0x3ac26a89dd0a9e 0x1e4024800504ce)))))) (q (q (q (q (q (w 0x2a600080050972 0xcec1d2851b0e99 0x194c12b84a3053e 0xc6c3048611115a) (w 0xe4c37380a9049e 0xccc315804f0e2a 0x1d64391801f004a 0x1403c80010e2e)) (q (w 0x26ca027c5230166 0xa54366856d0452 0x1ac20a89ed0a36 0x2cc0028079077e) (w 0x43918759009e 0x2a40b384aa8153 0x4c291804f00f2 0x40028a70809f))) (q (q (w 0x48c04140a9809e 0x1b7417487c50316 0x940688b6102fa 0x4c39f836b0392) (w 0x4a059c7f3123e 0x1844329849f0392 0x7c05986fd0d16 0x23b43c8891f0fe6)) (q (w 0x2a402780050a5a 0x2ce02780050222 0x940688acd0025 0x1b7401486091136) (w 0x1e442558031031e 0x2a402782b90a5a 0x2ca403c80050166 0x148a014c005009e)))) (q (q (q (w 0x43c8870f0a5a 0x148c3924031800a 0xe2420f8098809f 0x180c13d85b31202) (w 0x61c0d3829b0aba 0x233c49e82cf0072 0x226c2fd86a70d3e 0x23dc304860b01be)) (q (w 0x9dc000800514b2 0x148c3ac403985e2 0xa402780250072 0x9ea01cc0310002) (w 0x1fd43f9891f003e 0xc401c852d11da 0xd2018c029000a 0x1401881110046))) (q (q (w 0xe400940238026 0x31419880708063 0x1fd43c8807914da 0xd940098029000a) (w 0x1c743f9891f077e 0x29b400080310a5a 0x1e400280290046 0x25c0f481b88063)) (q (w 0x8c03c85230073 0x304057404f8062 0xefc04a83650862 0x59c027852d0e3a) (w 0x40118a6d0062 0x1603c8029000a 0x422e40238e1a 0x2ec07e4029800a))))) (q (q (q (q (w 0x600080228063 0x94c0ed806717c9 0x14ac014402382ce 0x2cea027c0050efa) (w 0x45c1898783089e 0x43b6806f06ee 0x19e0028781003e 0xba42a988fb16a9)) (q (w 0x8e425b855b15ce 0x1bbc10589310286 0xf6422b8783089e 0x19c3b9820502fa) (w 0x1cac27480290136 0x4c0028781003e 0x7e02780050eea 0x143bd852d0051))) (q (q (w 0x2a5413d401f803e 0x34584825d0f06 0x114295877d10d2 0x7c3b680010052) (w 0x144a88013000a 0x12c00287810052 0x14ec12d4001800a 0xb2c000400580fa)) (q (w 0xa61408000803f 0x2027c3010001 0x824000406785fe 0x1e61f4800080e3) (w 0x203ec13b0001 0x4b400040958272 0x26609b8000812f 0x204dc1330001)))) (q (q (q (w 0x4a400040a985b6 0x2ce0908000815f 0x205ac12f0001 0xb7c00040b7824a) (w 0x3161718000817f 0x2063c2e50001 0xc1c00040cf85c2 0x37e173800081af)) (q (w 0x2078c1e50001 0xb5c00040f982b2 0x3fe182800081f7 0x2082c3030001) (w 0x22fc000410985b2 0x4864bb80008217 0x2091c75b0001 0x13cc000412582e2))) (q (q (w 0x4a650a8000824f 0x2096c01f1405 0x1464000412f830a 0x4ce53f80008263) (w 0x209ac90b0001 0x27dc00041378526 0x4ee56880008273 0x20a1c1cd0001)) (q (w 0x2bfc000414583e2 0x53610080008293 0x20a7cb4f0001 0x2dbc000415195e2) (w 0x5665db800082af 0x20aec2110001 0x1a6c000417197e6 0x6065ed800082ff))))))))) (q (q (q (q (q (q (q (q (w 0x20c1c2130001 0x29840004185861a 0x6261138000830f 0x20b5c16b0001) (w 0x174000419583fa 0x36606c800080bb 0x20ccc1dd0001 0x12fc000419b841e)) (q (w 0x6ae5228000834f 0x20dbc2f50001 0xd6400041cd89e2 0x2ae055800083a3) (w 0x2001c01f0005 0x964000401f805e 0x51e0a38000805f 0x20eec9ab0001))) (q (q (w 0x44c000403f807e 0x6760ce80008227 0x20efc2650001 0x25cc000417982f2) (w 0x7960fb800083c7 0x20f8c86b0001 0x2bcc0d840018186 0x65c00a83e68187)) (q (w 0x30a00acc27049e 0xd9a061c09505a6 0x6640ca8889073a 0x65603c892d0a22) (w 0x65e05780b70381 0x10e400184ef0ab1 0x35406d828f06da 0x184c31e86a70d3e)))) (q (q (q (w 0x195c326864f174e 0x3fc0a1400387b2 0x67409640d5801e 0x7e40f98b4081b7) (w 0x50e4ae831081ff 0x1b3a0cccaf303bd 0x1c043803b094a 0x125c50f400782ce)) (q (w 0x614256809f026e 0xa540428ab7027e 0x28aa042c3bf0076 0x21e23c80e907be) (w 0x17602e810504e5 0x75a074c7c10d71 0x5ac01288eb0036 0x24e0b580090126))) (q (q (w 0x2c3422a81f1071d 0x1f4c5d589810c6e 0x75c1288b310036 0x5ac01282bd11d6) (w 0x2060b580930102 0x1574480853300c1 0x23ac0eb838f0572 0x1c2c17481a7010e)) (q (w 0x21e029816b019e 0x2c3417481070469 0x1b72049c1f1019e 0x22144b280190076) (w 0xf64049838f0aba 0x94459885290572 0x21c47581d711b6 0x204029816b004a))))) (q (q (q (q (w 0x59c0e881b8810f 0x28c19982308127 0x1c2c0dc847b02f2 0x1c0dc413782ce) (w 0x3e40b58137000f 0x4c0cc8081010e 0x3ec1eb408181be 0x2040cc802900f2)) (q (w 0x272c142408781e2 0x6c15c855d1756 0x23ac0eb8251071e 0x3ee03c8025057a) (w 0x27843418661146d 0x1cfc3ed82bb1396 0xe3c29482b90aba 0x23ac0eb88db04a2))) (q (q (w 0x78404380fb00a6 0x6640128029061e 0x1e404080f104ea 0x1e0498006810f) (w 0x9a2049c0f703b5 0x4c0438079000e 0x3ee2b68862810f 0x9415e81a101ee)) (q (w 0x80c30688e681ef 0x15b413c8415008a 0x9407b804d033e 0x93c0af85e50a2e) (w 0x3540ba81a501fe 0x624174814701ae 0x29c05081dd00ae 0x35604080870356)))) (q (q (q (w 0x37409bc2030b95 0x3f420a8045153e 0x9cc0a280ff01f6 0x1364092824f0456) (w 0x9400f82e9057a 0x1acc130887c803f 0x110a07dc7830ee6 0x1c54392891508c2)) (q (w 0x6407d810d0eb2 0x1baa02ec2e900ba 0x43439288e711f6 0x1740e1802f00aa) (w 0x1794012801f00a6 0xba40a382750666 0x2840ee80570312 0x20406a81ab014e))) (q (q (w 0x434475401f810e 0x314174802f91b6 0x7c04380250226 0x7340ee82ac803f) (w 0xccc0828bd080a7 0x3140ee81ab001e 0x24a02bc087003e 0xa0c0af80a1014e)) (q (w 0x7140ba81a501fe 0x20400f816700ae 0x18200fc013010e 0x137401f810d122a) (w 0xfe03c82e916f6 0x1e043c180370ddd 0xc3c0a4803f006f 0x3c403c84b901d6)))))) (q (q (q (q (q (w 0x8d201fc02505d2 0x23c40ad82b911ca 0x243c01f405781ba 0x134c0798232807f) (w 0x1761df86170a9a 0x77c067803f121e 0x3ac187813b15e6 0x3c400f80790972)) (q (w 0x18612381d2807f 0x2bcc0ef8029007d 0x3c400f80eb061e 0x9a201fc0790972) (w 0xfe00f803f0072 0xab2029c05301bd 0x8f40b581dd03ea 0xda040c03f003e))) (q (q (w 0x1b9a02bc02500ae 0x1c543928915120a 0xfc06f40878eb2 0x9340458b7a8127) (w 0x8f402980c503ba 0x231422a800280a7 0x1cac01288b90eea 0x7c02980928007)) (q (w 0x7e0098081007e 0x172c0bb801b1755 0x6e01288eb137a 0x11406e81371379) (w 0xa44035803f882a 0x9400d8a1d0ad6 0x3c4081801b91b6 0x2bcc0ef80950212)))) (q (q (q (w 0x8b2029c01f00f2 0x17241c78b311196 0x6446d88eb137a 0x2dc04a805300d7) (w 0x940eb8af303be 0x14e00f810300f2 0x2dc02983d700d5 0x9457981df012a)) (q (w 0x7c08480f10206 0x8c29e405380f2 0x640b688da8047 0x2bcc0ef80b70046) (w 0x6600f805300f2 0xa72029c0c3003d 0xe541ec843b089e 0x80c4658a99048e))) (q (q (w 0x26f406e85c90b96 0x1dd41ec86208103 0x2043b986ef1172 0x11c11d4081804a) (w 0x30bc1df837f00a2 0xf6420d862080a3 0x1c8c38a86e70e2e 0x3e408180510102)) (q (w 0x3ac18783330212 0x14c01288b301e2 0x2bcc0ef809f016e 0x7c00c80790972) (w 0x232c468824680a3 0x3742e485cb0406 0xc3b94081937a 0x23c4040877b0f06))))) (q (q (q (q (w 0x134c1e54003804a 0x3d415140818112 0x253c2598aef033e 0x8da044c3bf0102) (w 0x22447880030c92 0x9405b809f00a2 0x3ac579830f03be 0x42407881030666)) (q (w 0x1e425c801f0152 0x77a001c0530032 0x14f431580b71022 0x7c00c80030072) (w 0x6d40db40038026 0x661bb809500fa 0x70456f80d7030d 0x3da028c0b7015e))) (q (q (w 0x3fc0de824f013e 0x1041998175034a 0x64174804f030a 0x7c45981cd00a2) (w 0x112029c00315e6 0x9e430684150406 0x1342b6819f17de 0x93c04f802500a6)) (q (w 0x69407f81bd156e 0x614020833302ea 0x2ac0e68517009e 0x7c579801900a2) (w 0x8ac0a1404d8006 0x2b426c8b410666 0x144055804d00a7 0xc00f8af30032)))) (q (q (q (w 0x1e6579826c809b 0x13400f809500fa 0x9401781128113 0x2bc03c402f85d2) (w 0x6c1eb4079816e 0x2240178113039a 0x7c0818003009a 0x40c012807900d6)) (q (w 0x6e044804d003e 0x52017c1cd0329 0x2dc057815d0382 0x136579810303ca) (w 0x2140cf8a4f0861 0x8f41df81f50082 0x2bcc00c8b1f0666 0x21a035c01f0006))) (q (q (w 0x2ac174806b00ae 0x44c00c802f009a 0xc00d801f15e6 0x18447888d0805f) (w 0x7040df8014809b 0x40c04a807d029a 0x13c0d7406195e6 0x1040d9406b825e)) (q (w 0x5402780bf024e 0x8f408181cd00d6 0x17402b404195e6 0xbc09782e9010e) (w 0x6c089804100c2 0x7c0018af302ba 0x20401f84ac80bb 0xba40438057077e))))))) (q (q (q (q (q (q (w 0x65c05580250206 0x10402e80a5002a 0x40c579811300c2 0xbc001801b003e) (w 0x8c02980aa802b 0x66579801900a2 0x6e40ac800702ad 0xc00f8af30032)) (q (w 0xe43154007802a 0x9ac05b8b348033 0x1c01c80190a7a 0x4c001801f002a) (w 0x35c04140038a46 0x560568186800f 0xadc1b7823f0555 0x91443b4019819a))) (q (q (w 0xc00dc52d123e 0xc4a8800314e2 0x27b406088a8803f 0x1c5c1df821f02d2) (w 0x14440018713053e 0x1d6416686110ca6 0xc545801f0e46 0xa9402789428047)) (q (w 0x5a2017ca07043e 0xa01cc3bf0192 0x85a01fc023038e 0xcec43f836912d6) (w 0x1c0c1fc81070e82 0xb343e5827107b2 0x37454f88070c12 0x8c012803f022e)))) (q (q (q (w 0xf9a011c01f0006 0x281c10f82a5009e 0x1062958002807f 0x22e453783bf0541) (w 0x94431882305d2 0x113c091859480a3 0x1cac3ba88b902fa 0x1442b68039004a)) (q (w 0x1dcc01f83d9049e 0x1df428881170262 0x7c27480030082 0x8c02280250e1a) (w 0x8e1908002803f 0x25c5ac805f0491 0x120c004809d036a 0xaa4250400985a6))) (q (q (w 0x115420b887f0872 0xe401d87d28073 0x289c1fc86ff068e 0x243e383d90cca) (w 0x182432680190dbe 0x201c46585f5114e 0x37454f85c90b96 0x13a429587df004a)) (q (w 0xc5f680230006 0x8744004009803e 0x105c005401984c6 0x34c5c482f90832) (w 0x18cc488874b0fce 0x36400c88770572 0xc1bb8043008e 0x201c32685cb01ba))))) (q (q (q (q (w 0x21da005c025153e 0xfe41a380390c66 0x232c00c824707b2 0x19f43d888070c9a) (w 0x172c06e82030b92 0x21da00cc025153e 0x3b2011c8010572 0x248c3e5803b07b2)) (q (w 0x6401188770572 0x2a7c2e488cb0016 0x13a4001802501ba 0xc00d801f0012) (w 0x2454580028013 0x130433486468017 0xa3417d81ed0566 0x11cc4f985830aea))) (q (q (w 0x1944235869f102a 0x106c05886e70c9e 0x1c5c48a872301b2 0xddc02180470e26) (w 0x7c39287190e0e 0x2c29884e90012 0x1c5c08c87228033 0x13a400f87250e0e)) (q (w 0x2400c87150e26 0x141417c89008037 0x1b9c39187590376 0x1c8c41986cd03d2) (w 0x1c4c00d83bf122a 0x1c9400580190e2a 0x245388009003e 0x235c00140098006)))) (q (q (q (w 0xbe401b400b8012 0xddc02380d90dde 0x4643c040198f06 0x1cac3ba80190ee6) (w 0x6627480250f06 0x113c08383d90e11 0x10c4a786ef0ee6 0x114012801900aa)) (q (w 0x24386800b12a2 0x1a004c003003e 0x7445f24007812e 0x2e0048167058a) (w 0x2c29e80070855 0xc9a003c00902ce 0xb2005c097045e 0x39c09983df01ca))) (q (q (w 0x18ac16981670532 0x27200cc42b0a7a 0x6e04b8009021e 0x4600480110005) (w 0xc025852b0079 0x62008c0110012 0x2c00d837114a6 0x4410683c3000e)) (q (w 0x8e2003c0090a7a 0xd3c24e400b81ae 0x7ac319802b0836 0x1d40ea801d15d2) (w 0x154c0e7865f0b6e 0x17e433e864d035a 0x104c31d8635115a 0x157429680dd07b2)))))) (q (q (q (q (q (w 0x31c03f89f48033 0x2b7403380010052 0xe8c05b815115ce 0x60b3817b0786) (w 0x173c0b081150031 0x419d84130c76 0x72c046800b063a 0x12c06e811100b2)) (q (w 0x17c0b980770006 0x83429e842b17fa 0x44003839b07b2 0x112000c0090c62) (w 0x10e432088a712b2 0xe6c4b583d906d2 0x1054227847b06ae 0x21a42598be50862))) (q (q (w 0x8341e180010172 0x44004863102ce 0x14f400d80348003 0x10dc03640078012) (w 0x1c54088800b122a 0x106c1e18759000e 0x18ac29e80030e46 0x1c5c00486310022)) (q (w 0x145e840078002 0x20744b3400597ca 0x1c9401987230d9a 0xf440a9844f01de) (w 0x7a438a81db1152 0x1c008800503a2 0x4004863102ce 0x160d881aa8003)))) (q (q (q (w 0x6c2003c52b0301 0x40d5819b00de 0x2403781808013 0xc295807317da) (w 0x66c00240098002 0x4d450f40058002 0xc441968625038a 0x52c0d181170932)) (q (w 0xf7c051816511ea 0xddc587813900c6 0xb0a008c5e512b6 0x5540b781f90062) (w 0x42c0c8802f02d2 0xc54c841b01c2 0x6600480010262 0x2b9c1b3828b16a9))) (q (q (w 0x28a42ca800f05d2 0x2f45aa400f8a22 0x29bc30982e9009e 0x125424f84030cae) (w 0x4c400c800f089e 0x24001800b08ea 0x281c0b780fc8017 0x1ec05d814f004e)) (q (w 0xeec16183351126 0x6440b486bd074a 0x4c400180e10216 0x242007c0090002) (w 0x22b42dc800f1532 0x1f5c16686090c1e 0x94546800b0eea 0x2bd4250400b8012))))) (q (q (q (q (w 0x18f4329804d0872 0x9545aa86090c22 0x1c0c36383d905f2 0x98c08581910fce) (w 0x2a6420d8417048e 0x3e50c80250832 0xbe43a7817d0f99 0x195c309806316aa)) (q (w 0x2864007849f023a 0x62c085400f804a 0x22b408f87828033 0xb2441886090aba) (w 0x6e1128b5704aa 0x1acc36381410d51 0x17e45f782c9047e 0x6c24f86570c26))) (q (q (w 0x18c00c8a991006 0x3e012852d001e 0x6447882190df1 0x1f641ec812b0db6) (w 0x3c3ba87bf0fae 0x9400180010016 0x2400080050022 0x1fd4024813c8017)) (q (w 0x1f142ae812905a6 0x2d840be866305d2 0x247c3f9841b0392 0x2c476877b0e7e) (w 0x14b40048001004a 0x2e000806f0006 0x24b43a8811b10d9 0x6f40e081bf0ce6)))) (q (q (q (w 0x26c09681b50362 0x1bc00080b50132 0x4001852d0016 0x640c640098012) (w 0x84031881b177e 0x2e0b3806902ca 0x2cc40d805b01b5 0x2600080090016)) (q (w 0x13f400a85150ed5 0x2e0ee80df030e 0x241bb81a9161d 0x5a4001400f800a) (w 0x185a008c009077e 0x61c0058829099a 0x19ba005c1dd01be 0xefc30b854d09a6))) (q (q (w 0x1b6450586ca802b 0x17840ec81e70dca 0x30b448e81cf0cc2 0xcec121808f002e) (w 0x1a9c13a84db01d2 0x5fc27b85e7115a 0x7840f785470c12 0x5540fd8bef038a)) (q (w 0x7fc0388015049e 0xefc008800f0016 0xc012852b00e6 0x4004806309d2) (w 0x1054101400b800a 0x2d54039860d10d2 0xba406580250a56 0x5c40f1806500aa)))))))) (q (q (q (w 0xc002800b031e 0x2e000800900c6 0x1fcc3068b990439 0x1b043bd80d10202) (w 0xc012852d0dba 0x2e00080630016 0x2e005806f0001 0x38c0028069171d)) (q (w 0x2c090819302ca 0x1600480010006 0x2f52005c0630001 0x13e42a3400f8a56) (w 0x10c41ab83610e8a 0x42c00783bf10d2 0x1a443380df0362 0x59401080090006))) (q (q (w 0x2c000800502ce 0x1a443381828017 0x59c0b280210016 0x160008003000a) (w 0x6c40e08311017d 0x2cc04d81b3037e 0x2e0008005016a 0xc006806f000d)) (q (w 0x1e0008009000a 0x1400481630955 0x1c0018bed0002 0x4037800a8007) (w 0x130006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h55 h59 h61 h71 h95 h96 h97 h103 h115 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2522839 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4167 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1038,(R u98 Z2158 98),Z3595⟩,⟨(R u71 Z383 71),Z1267,Z2363,Z3840⟩,⟨Z617,Z1533,(R (R Z2750 u119 119) u125 125),(R Z3958 u121 121)⟩,⟨(R u32 Z793 32),(R u34 Z1906 34),Z3197,(R (R Z4048 u91 91) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u18 Z1094 18),Z2233,Z3642⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),Z2800,(R Z3978 u121 121)⟩,⟨(R Z827 u96 96),(R u103 (R u71 Z1997 71) 103),Z3321,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u55 Z1142 55),Z2307,Z3737⟩,⟨Z495,(R u32 Z1411 32),(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨Z671,(R u115 (R u103 Z1791 103) 115),Z2897,Z4008⟩,⟨(R u82 Z903 82),(R u103 Z2046 103),Z3434,Z4125⟩⟩,⟨⟨(R u71 Z334 71),(R u32 Z1202 32),Z2339,Z3774⟩,⟨Z539,(R (R Z1496 u95 95) u125 125),Z2665,(R Z3937 u121 121)⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u98 Z1839 98),Z2969,Z4027⟩,⟨Z970,(R (R Z2112 u97 97) u107 107),Z3506,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1058,Z2166,Z3614⟩,⟨Z396,(R u18 Z1293 18),Z2368,Z3849⟩,⟨Z624,Z1545,Z2762,Z3962⟩,⟨(R u32 Z797 32),(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),Z4055⟩⟩,⟨⟨Z158,(R u82 Z1109 82),Z2243,Z3666⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),Z2476,Z3895⟩,⟨Z652,(R u34 Z1720 34),(R u63 (R u55 Z2808 55) 63),Z3982⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,Z3327,(R Z4099 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),(R u71 Z1161 71),(R (R Z2325 u111 111) u125 125),Z3746⟩,⟨(R Z510 u66 66),(R (R (R Z1445 u91 91) u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z3917⟩,⟨Z706,(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128),(R Z4012 u121 121)⟩,⟨(R u82 Z910 82),Z2053,Z3462,(R Z4130 u121 121)⟩⟩,⟨⟨(R u103 (R u71 Z341 71) 103),Z1215,Z2344,Z3800⟩,⟨Z588,Z1500,Z2700,Z3941⟩,⟨Z778,Z1852,Z2991,(R Z4032 u124 124)⟩,⟨(R u18 Z983 18),(R u34 Z2119 34),Z3547,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1070,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),Z2374,Z3860⟩,⟨Z631,(R Z1552 u96 96),Z2781,Z3967⟩,⟨Z808,(R u98 Z1942 98),(R (R Z3225 u125 125) u128 128),Z4060⟩⟩,⟨⟨Z184,(R u82 Z1119 82),(R (R Z2273 u107 107) u124 124),Z3706⟩,⟨Z455,(R u32 Z1395 32),(R (R Z2484 u111 111) u128 128),Z3900⟩,⟨Z657,(R u98 Z1737 98),Z2859,Z3991⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2034 u39 39),Z3339,(R Z4116 u107 107)⟩⟩,⟨⟨(R Z295 u66 66),(R u32 Z1184 32),Z2330,Z3760⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),(R u115 Z2624 115),(R Z3923 u91 91)⟩,⟨Z720,(R u34 Z1813 34),Z2922,Z4016⟩,⟨Z917,Z2057,Z3488,Z4136⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),(R Z1229 u96 96),Z2354,Z3821⟩,⟨Z596,(R u32 Z1504 32),(R u55 Z2713 55),Z3945⟩,⟨Z782,(R u103 Z1880 103),(R (R Z3015 u121 121) u124 124),(R (R Z4039 u91 91) u107 107)⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3572,(R Z4159 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1081 18),Z2228,Z3633⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),Z2381,Z3866⟩,⟨Z639,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2788,Z3973⟩,⟨Z816,Z1955,(R Z3229 u128 128),Z4064⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R (R Z2297 u47 47) u61 61),Z3722⟩,⟨Z488,(R u32 Z1401 32),(R Z2511 u51 51),(R Z3907 u107 107)⟩,⟨Z663,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2865 55),Z3998⟩,⟨(R u18 Z891 18),(R u103 Z2042 103),Z3395,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),(R u32 Z1196 32),Z2335,Z3765⟩,⟨Z529,Z1481,(R u123 (R u115 Z2635 115) 123),Z3930⟩,⟨Z724,(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),(R Z4023 u107 107)⟩,⟨(R Z941 u51 51),Z2076,Z3495,Z4140⟩⟩,⟨⟨(R Z377 u7 7),Z1251,Z2358,Z3830⟩,⟨Z613,(R u32 Z1516 32),Z2736,Z3952⟩,⟨Z786,(R u103 Z1893 103),(R (R Z3094 u59 59) u64 64),(R Z4043 u91 91)⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3579,(R Z4163 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1046,(R u98 Z2160 98),Z3596⟩,⟨(R u71 Z386 71),(R (R Z1285 u91 91) u121 121),Z2364,Z3841⟩,⟨Z618,Z1534,(R (R Z2752 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u32 Z794 32),(R u34 Z1910 34),(R (R Z3198 u61 61) u64 64),(R Z4049 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u82 Z1103 82),Z2235,Z3644⟩,⟨(R u65 Z441 65),Z1337,(R (R Z2460 u47 47) u64 64),Z3876⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),Z2802,(R Z3979 u124 124)⟩,⟨(R Z829 u96 96),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3323,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z1150 u7 7) u31 31),Z2311,Z3739⟩,⟨Z497,(R u32 Z1413 32),(R u34 (R u18 Z2561 18) 34),Z3914⟩,⟨Z702,Z1799,Z2898,Z4009⟩,⟨(R u82 Z906 82),(R u103 Z2047 103),Z3439,Z4126⟩⟩,⟨⟨(R u103 (R u71 Z335 71) 103),Z1205,Z2341,Z3793⟩,⟨Z543,(R (R Z1497 u95 95) u125 125),(R Z2670 u51 51),(R Z3938 u124 124)⟩,⟨(R u71 Z752 71),(R u98 Z1840 98),Z2971,Z4029⟩,⟨(R u18 Z971 18),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3524,(R Z4147 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1063,Z2174,Z3615⟩,⟨Z405,(R u18 Z1297 18),Z2369,Z3854⟩,⟨Z626,Z1546,Z2767,Z3963⟩,⟨Z804,(R u98 Z1932 98),Z3220,Z4056⟩⟩,⟨⟨(R Z167 u2 2),(R u82 Z1113 82),Z2262,Z3670⟩,⟨(R u65 Z449 65),(R (R Z1366 u31 31) u59 59),Z2479,Z3896⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2815 55) 63),(R Z3983 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,Z3328,Z4101⟩⟩,⟨⟨Z275,(R u71 Z1167 71),(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z512,Z1447,(R u98 (R u82 Z2587 82) 98),Z3918⟩,⟨Z713,(R u34 Z1810 34),(R Z2908 u119 119),(R Z4013 u124 124)⟩,⟨(R u82 Z912 82),Z2054,Z3463,(R Z4131 u124 124)⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),Z1218,Z2345,Z3813⟩,⟨Z590,(R u32 Z1501 32),(R u55 Z2701 55),Z3942⟩,⟨Z779,Z1860,Z3010,Z4033⟩,⟨(R u18 Z984 18),(R u34 Z2122 34),Z3553,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1072,(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2375,Z3861⟩,⟨Z632,(R u32 Z1617 32),Z2782,(R Z3970 u107 107)⟩,⟨Z810,(R u98 Z1943 98),(R (R Z3226 u125 125) u128 128),Z4061⟩⟩,⟨⟨Z185,(R u82 Z1120 82),(R (R Z2274 u107 107) u124 124),Z3716⟩,⟨Z459,Z1398,(R (R Z2485 u111 111) u128 128),(R Z3901 u91 91)⟩,⟨Z658,(R u98 Z1739 98),(R u55 Z2860 55),(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z2039 103),Z3341,(R Z4117 u107 107)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1187 32),Z2331,Z3762⟩,⟨Z524,(R (R Z1471 u31 31) u61 61),(R u123 (R u115 Z2628 115) 123),Z3924⟩,⟨Z721,(R u34 Z1815 34),(R (R Z2933 u59 59) u61 61),(R Z4017 u91 91)⟩,⟨Z922,Z2063,Z3489,Z4137⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),(R Z1234 u96 96),Z2355,Z3823⟩,⟨Z598,Z1510,(R u55 Z2716 55),Z3947⟩,⟨(R u32 Z783 32),(R u103 Z1881 103),Z3087,(R Z4040 u91 91)⟩,⟨(R u82 Z999 82),(R u34 Z2135 34),Z3574,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1083 18),Z2229,Z3635⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),Z2435,Z3868⟩,⟨Z643,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2793,Z3974⟩,⟨Z818,(R u103 Z1985 103),Z3317,(R Z4081 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1130,(R (R Z2299 u47 47) u61 61),Z3724⟩,⟨Z489,Z1403,(R (R Z2539 u97 97) u121 121),Z3908⟩,⟨Z664,Z1746,(R u55 Z2866 55),Z4000⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z2043 103),Z3399,(R (R Z4122 u107 107) u124 124)⟩⟩,⟨⟨(R u71 Z331 71),(R u32 Z1197 32),Z2336,Z3767⟩,⟨Z530,Z1490,(R (R u115 Z2643 115) u119 119),Z3931⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1836 98),Z2965,Z4024⟩,⟨(R u115 Z950 115),Z2086,Z3496,Z4143⟩⟩,⟨⟨(R Z378 u7 7),Z1256,Z2359,Z3833⟩,⟨Z614,Z1520,(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨(R u32 Z787 32),(R u103 Z1894 103),(R (R Z3096 u59 59) u64 64),(R Z4045 u91 91)⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3589,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1051,(R u98 Z2161 98),Z3602⟩,⟨(R u71 Z387 71),Z1288,Z2365,Z3842⟩,⟨Z621,Z1535,Z2753,Z3960⟩,⟨Z795,(R u34 Z1916 34),(R (R Z3199 u61 61) u64 64),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u82 Z1107 82),Z2240,Z3651⟩,⟨(R u65 Z443 65),Z1344,Z2472,Z3879⟩,⟨Z650,(R u34 Z1714 34),Z2804,Z3980⟩,⟨Z830,Z2011,Z3324,Z4095⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1156,Z2320,Z3741⟩,⟨Z498,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u98 (R u82 Z2577 82) 98),(R Z3915 u121 121)⟩,⟨Z703,(R u34 Z1800 34),Z2901,Z4010⟩,⟨(R u82 Z907 82),Z2051,Z3445,Z4128⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z1212,Z2342,Z3794⟩,⟨(R (R Z562 u91 91) u107 107),(R Z1498 u125 125),(R u115 Z2679 115),Z3939⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1841 98),Z2977,Z4030⟩,⟨(R u18 Z974 18),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3525,(R Z4148 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1064,(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨Z406,(R u18 Z1299 18),Z2370,Z3858⟩,⟨Z628,(R Z1547 u96 96),Z2773,(R Z3964 u91 91)⟩,⟨Z805,(R u98 Z1936 98),Z3223,Z4057⟩⟩,⟨⟨Z172,(R u82 Z1114 82),Z2267,Z3690⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),(R (R Z2482 u111 111) u128 128),Z3897⟩,⟨Z654,(R u98 Z1735 98),(R u63 (R u55 Z2821 55) 63),(R Z3984 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2029,Z3333,(R Z4114 u107 107)⟩⟩,⟨⟨Z287,(R (R Z1177 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z518,Z1453,(R u123 (R u115 Z2622 115) 123),Z3919⟩,⟨Z718,(R u34 Z1811 34),(R (R Z2909 u119 119) u128 128),(R Z4014 u124 124)⟩,⟨(R u82 Z914 82),Z2055,Z3465,Z4132⟩⟩,⟨⟨(R u71 Z343 71),Z1224,Z2348,Z3816⟩,⟨Z591,(R u32 Z1502 32),(R u55 Z2704 55),Z3943⟩,⟨(R u32 Z780 32),Z1872,(R (R Z3012 u121 121) u124 124),(R Z4034 u91 91)⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),Z3559,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1074,Z2223,Z3620⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),Z2377,Z3863⟩,⟨Z633,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2783,Z3971⟩,⟨Z812,(R u98 Z1944 98),(R (R Z3227 u125 125) u128 128),(R Z4062 u121 121)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1121 82),Z2276,Z3718⟩,⟨(R Z484 u2 2),(R u32 Z1399 32),(R (R Z2486 u111 111) u128 128),Z3902⟩,⟨Z659,(R u98 Z1740 98),(R u55 Z2862 55),(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z2040 103),Z3349,(R Z4119 u107 107)⟩⟩,⟨⟨(R u71 Z328 71),(R u32 Z1190 32),Z2332,Z3763⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),(R u123 (R u115 Z2629 115) 123),Z3926⟩,⟨Z722,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4018⟩,⟨Z934,Z2064,Z3491,(R Z4138 u121 121)⟩⟩,⟨⟨(R u71 Z347 71),Z1235,Z2356,Z3824⟩,⟨Z610,(R u32 Z1513 32),Z2732,(R Z3950 u107 107)⟩,⟨Z784,Z1886,(R (R Z3092 u59 59) u64 64),(R Z4041 u91 91)⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3575,Z4161⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),(R u18 Z1087 18),Z2230,Z3639⟩,⟨(R u65 Z434 65),(R u82 Z1329 82),(R (R Z2456 u47 47) u64 64),Z3873⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z2794,Z3976⟩,⟨Z821,(R u103 (R u71 Z1988 71) 103),Z3318,Z4083⟩⟩,⟨⟨(R u1 Z213 1),(R u55 Z1133 55),(R (R Z2300 u47 47) u61 61),Z3733⟩,⟨Z491,Z1404,(R u34 (R u18 Z2551 18) 34),Z3909⟩,⟨Z665,(R (R Z1769 u39 39) u51 51),(R u55 Z2869 55),Z4002⟩,⟨(R u82 Z901 82),(R u103 Z2044 103),Z3417,(R Z4123 u107 107)⟩⟩,⟨⟨(R u71 Z332 71),(R u32 Z1199 32),Z2337,Z3769⟩,⟨Z531,(R Z1494 u95 95),Z2647,Z3935⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R u98 Z1837 98),Z2966,Z4025⟩,⟨(R u115 Z962 115),Z2089,Z3498,Z4144⟩⟩,⟨⟨(R u71 Z380 71),Z1259,Z2361,Z3835⟩,⟨Z615,Z1525,(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u32 Z789 32),Z1898,Z3177,(R Z4046 u91 91)⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3591,(R (R Z4165 u121 121) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1053,(R u98 Z2163 98),Z3613⟩,⟨(R u71 Z389 71),(R u18 Z1290 18),Z2367,Z3848⟩,⟨Z622,Z1536,Z2761,Z3961⟩,⟨(R u32 Z796 32),(R u34 Z1917 34),(R (R Z3200 u61 61) u64 64),(R Z4054 u107 107)⟩⟩,⟨⟨Z141,(R u82 Z1108 82),Z2242,Z3661⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),Z2474,Z3881⟩,⟨Z651,(R u34 Z1719 34),Z2805,Z3981⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,Z3325,(R Z4097 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R u71 Z1158 71),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨(R Z509 u66 66),(R (R (R Z1443 u91 91) u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),(R Z3916 u124 124)⟩,⟨Z704,(R u34 Z1801 34),(R (R Z2906 u119 119) u128 128),(R Z4011 u121 121)⟩,⟨(R u82 Z909 82),Z2052,Z3460,Z4129⟩⟩,⟨⟨(R u71 Z340 71),Z1214,Z2343,Z3799⟩,⟨(R (R Z564 u91 91) u107 107),(R (R Z1499 u95 95) u125 125),(R u115 Z2680 115),Z3940⟩,⟨Z777,Z1850,Z2990,(R Z4031 u121 121)⟩,⟨(R u18 Z981 18),Z2117,Z3536,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1069,(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨(R u1 Z408 1),(R u18 Z1303 18),Z2371,Z3859⟩,⟨Z630,(R Z1548 u96 96),Z2776,Z3965⟩,⟨Z807,(R u98 Z1937 98),(R (R Z3224 u125 125) u128 128),Z4058⟩⟩,⟨⟨Z175,(R u82 Z1115 82),(R (R Z2270 u107 107) u124 124),Z3697⟩,⟨(R u65 Z452 65),Z1394,(R Z2483 u111 111),Z3899⟩,⟨Z656,(R u98 Z1736 98),(R u55 (R (R Z2829 u39 39) u51 51) 55),Z3985⟩,⟨(R u82 (R u65 Z859 65) 82),Z2031,Z3337,(R Z4115 u107 107)⟩⟩,⟨⟨Z288,Z1182,Z2329,Z3759⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),(R u115 Z2623 115),Z3922⟩,⟨Z719,(R u34 Z1812 34),(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨(R u82 (R Z916 u66 66) 82),Z2056,Z3467,Z4134⟩⟩,⟨⟨(R u103 (R u71 Z344 71) 103),Z1227,Z2349,Z3820⟩,⟨Z594,(R u32 Z1503 32),(R u55 Z2712 55),(R Z3944 u91 91)⟩,⟨Z781,(R Z1875 u39 39),(R (R Z3013 u121 121) u124 124),(R Z4036 u91 91)⟩,⟨(R u82 Z997 82),(R u34 Z2128 34),Z3561,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1077 18),Z2224,Z3632⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2380,Z3864⟩,⟨Z634,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2787,Z3972⟩,⟨Z814,(R u98 Z1948 98),(R Z3228 u125 125),(R Z4063 u124 124)⟩⟩,⟨⟨(R u1 Z199 1),Z1126,Z2283,Z3719⟩,⟨Z486,(R u32 Z1400 32),Z2488,Z3904⟩,⟨Z660,(R u98 Z1742 98),(R u55 Z2863 55),Z3997⟩,⟨(R u18 Z890 18),(R u103 Z2041 103),Z3357,(R Z4120 u107 107)⟩⟩,⟨⟨(R u71 Z329 71),(R u32 Z1191 32),Z2333,Z3764⟩,⟨Z528,Z1478,(R u123 (R u115 Z2634 115) 123),(R Z3929 u107 107)⟩,⟨Z723,(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z4020⟩,⟨(R Z940 u51 51),Z2067,Z3493,(R Z4139 u124 124)⟩⟩,⟨⟨Z353,Z1248,Z2357,Z3825⟩,⟨Z612,(R u32 Z1515 32),Z2733,Z3951⟩,⟨(R u32 Z785 32),(R u103 Z1892 103),(R (R Z3093 u59 59) u64 64),(R Z4042 u91 91)⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3578,(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1089 18),Z2231,Z3641⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),Z2799,Z3977⟩,⟨(R Z824 u96 96),(R u103 (R u71 Z1991 71) 103),Z3319,Z4085⟩⟩,⟨⟨(R u65 Z225 65),(R u55 Z1136 55),(R (R Z2302 u47 47) u61 61),Z3735⟩,⟨Z492,(R u32 Z1407 32),(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨Z666,(R u115 (R u103 Z1778 103) 115),Z2872,Z4007⟩,⟨(R u82 Z902 82),(R u103 Z2045 103),Z3420,Z4124⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),(R u32 Z1200 32),Z2338,Z3773⟩,⟨Z532,(R (R Z1495 u95 95) u125 125),Z2664,Z3936⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R u98 Z1838 98),Z2968,Z4026⟩,⟨(R Z964 u91 91),Z2097,Z3505,Z4145⟩⟩,⟨⟨(R u71 Z382 71),Z1260,Z2362,Z3837⟩,⟨Z616,Z1532,(R Z2749 u119 119),Z3957⟩,⟨(R u32 Z791 32),(R Z1903 u97 97),Z3196,(R (R Z4047 u91 91) u121 121)⟩,⟨Z1023,(R u98 Z2157 98),Z3593,(R Z4166 u121 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

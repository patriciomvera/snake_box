import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2545612 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 1827023) (lf 17314234374) (lf 17314234374)) (node (lf 1400875) (lf 16376463576) (lf 1400875) (lf 1400875)) (node (lf 12685058227) (lf 3187075) (lf 12685058227) (lf 12685058227)) (lf 14698537163)) (node (node (lf 43433863553039) (lf 1071986469458690250) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685025453) (lf 3350935) (lf 12685025453) (lf 12685025453)) (node (lf 1414163272303001642) (lf 113260167282716) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 8191291231262545068174)) (node (node (lf 50031738724379) (lf 1135039063399170220) (lf 50031738724379) (lf 50031738724379)) (node (lf 1071953480082833550) (lf 3408175) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 139100906021037) (lf 113262583201856) (lf 139100906021037) (lf 139100906021037)) (lf 16443416787)) (node (node (lf 1573020) (lf 1085498367919587504) (lf 1573020) (lf 1573020)) (node (lf 132504104607919) (lf 3359055) (lf 132504104607919) (lf 132504104607919)) (node (lf 14228750536) (lf 1966192) (lf 14228750536) (lf 14228750536)) (lf 1558295504352788506))) (node (node (node (lf 1400975) (lf 581671) (lf 1400975) (lf 1400975)) (node (lf 102816082665643) (lf 68726792364093) (lf 102816082665643) (lf 102816082665643)) (node (lf 1515699) (lf 3539325) (lf 1515699) (lf 1515699)) (lf 14027432139)) (node (node (lf 13892968591) (lf 1071985919098699946) (lf 13892968591) (lf 13892968591)) (node (lf 8707709976289488486540) (lf 3383707) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103366643826842) (lf 131951865233436) (lf 103366643826842) (lf 103366643826842)) (lf 62127843434569)) (node (node (lf 14698373275) (lf 16040943823) (lf 14698373275) (lf 14698373275)) (node (lf 62126769446959) (lf 3162419) (lf 62126769446959) (lf 62126769446959)) (node (lf 9298023808194401697964) (lf 131954281152576) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14967054547)) (node (node (lf 1482921) (lf 16443531475) (lf 1482921) (lf 1482921)) (node (lf 132503030833297) (lf 3473755) (lf 132503030833297) (lf 132503030833297)) (node (lf 13826064583) (lf 138554572243056) (lf 13826064583) (lf 13826064583)) (lf 1810525))) (node (node (node (lf 1663147) (lf 16175145129) (lf 1663147) (lf 1663147)) (node (lf 15772000427) (lf 1711436585126035516) (lf 15772000427) (lf 15772000427)) (node (lf 1515577) (lf 113259361976336) (lf 1515577) (lf 1515577)) (lf 14832771277)) (node (node (lf 5570453523) (lf 132507057873101) (lf 5570453523) (lf 5570453523)) (node (lf 1360113478899417102) (lf 3473695) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 35738222026805) (lf 1425454) (lf 35738222026805) (lf 35738222026805)) (lf 132505178595473)) (node (node (lf 14832345243) (lf 1657386792527921232) (lf 14832345243) (lf 14832345243)) (node (lf 62126769446953) (lf 3522875) (lf 62126769446953) (lf 62126769446953)) (node (lf 175926223011896) (lf 128656685744206) (lf 175926223011896) (lf 175926223011896)) (lf 1728711)) (node (node (lf 11745435815) (lf 16376414386) (lf 11745435815) (lf 11745435815)) (node (lf 8855234388183685070992) (lf 3359083) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15638077641) (lf 139103053717661))) (node (node (node (lf 95118293082253) (lf 1925227) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772115115) (lf 139104060407996) (lf 15772115115) (lf 15772115115)) (node (lf 1581241) (lf 131951059927056) (lf 1581241) (lf 1581241)) (lf 1695823)) (node (node (lf 3825377289) (lf 139104396091597) (lf 3825377289) (lf 3825377289)) (node (lf 131403384971431) (lf 3227941) (lf 131403384971431) (lf 131403384971431)) (node (lf 68723839311901) (lf 119859250413626) (lf 68723839311901) (lf 68723839311901)) (lf 1728595)) (node (node (lf 19193348110) (lf 132507192074449) (lf 19193348110) (lf 19193348110)) (node (lf 97318524526737) (lf 3522881) (lf 97318524526737) (lf 97318524526737)) (node (lf 178126521466952) (lf 128657491050586) (lf 178126521466952) (lf 178126521466952)) (lf 1777865)) (node (node (lf 15637749927) (lf 2072821) (lf 15637749927) (lf 15637749927)) (node (lf 12550840499) (lf 3457393) (lf 12550840499) (lf 12550840499)) (lf 1663051) (lf 1135028616763703452)))) (node (node (node (node (lf 13423149193) (lf 1859683) (lf 13423149193) (lf 13423149193)) (node (lf 58827831877675) (lf 16376463544) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443154611) (lf 3375485) (lf 16443154611) (lf 16443154611)) (lf 15772278987)) (node (node (lf 5301985295) (lf 1071986469458690218) (lf 5301985295) (lf 5301985295)) (node (lf 15906250925) (lf 3482023) (lf 15906250925) (lf 15906250925)) (node (lf 1414163272303001626) (lf 119857237147676) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 8781587041621250719886)) (node (node (lf 6107389979) (lf 16175194347) (lf 6107389979) (lf 6107389979)) (node (lf 1071952929991475342) (lf 3457327) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 139101174472885) (lf 119859653066816) (lf 139101174472885) (lf 139101174472885)) (lf 14832836821)) (node (node (lf 1573008) (lf 1085498367919390896) (lf 1573008) (lf 1573008)) (node (lf 132503030849681) (lf 3457359) (lf 132503030849681) (lf 132503030849681)) (node (lf 1630279) (lf 2064508) (lf 1630279) (lf 1630279)) (lf 999920078253867210))) (node (node (node (lf 1663119) (lf 1908841) (lf 1663119) (lf 1663119)) (node (lf 11745468587) (lf 1711436585663037532) (lf 11745468587) (lf 11745468587)) (node (lf 1515687) (lf 3383707) (lf 1515687) (lf 1515687)) (lf 14832738507)) (node (node (lf 14026940559) (lf 1941613) (lf 14026940559) (lf 14026940559)) (node (lf 1433647) (lf 3375389) (lf 1433647) (lf 1433647)) (node (lf 103366643761306) (lf 138548935098396) (lf 103366643761306) (lf 103366643761306)) (lf 62127843434513)) (node (node (lf 119859250954395) (lf 16040943791) (lf 119859250954395) (lf 119859250954395)) (node (lf 62125695688721) (lf 3359035) (lf 62125695688721) (lf 62125695688721)) (node (lf 9298010295745849426076) (lf 138551351017536) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1777875)) (node (node (lf 1482925) (lf 16443531443) (lf 1482925) (lf 1482925)) (node (lf 106114751733905) (lf 3490139) (lf 106114751733905) (lf 106114751733905)) (lf 99135754527527676485877768) (lf 68725718605853))) (node (node (node (lf 909820593553129612) (lf 132506789159081) (lf 909820593553129612) (lf 909820593553129612)) (node (lf 12550791339) (lf 139104597410012) (lf 12550791339) (lf 12550791339)) (node (lf 4362543157) (lf 119856431841296) (lf 4362543157) (lf 4362543157)) (lf 15906513101)) (node (node (lf 3557007381) (lf 132507057873069) (lf 3557007381) (lf 3557007381)) (node (lf 1360113478899384334) (lf 3490079) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 35738222026781) (lf 131953073193006) (lf 35738222026781) (lf 35738222026781)) (lf 132505178579089)) (node (node (lf 14832607389) (lf 1657386792527921200) (lf 14832607389) (lf 14832607389)) (node (lf 62125695639569) (lf 3375425) (lf 62125695639569) (lf 62125695639569)) (node (lf 175926223011888) (lf 131955220676686) (lf 175926223011888) (lf 175926223011888)) (lf 122060287918278)) (node (node (lf 11678318759) (lf 16376283314) (lf 11678318759) (lf 11678318759)) (node (lf 1466419) (lf 3391851) (lf 1466419) (lf 1466419)) (lf 15638143177) (lf 139103053652125))) (node (node (node (lf 1171471) (lf 1630362445917274154) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 1958111) (lf 1417261) (lf 1417261)) (node (lf 1515689) (lf 138548129792016) (lf 1515689) (lf 1515689)) (lf 1504246261309063182)) (node (node (lf 1269787) (lf 132507057627309) (lf 1269787) (lf 1269787)) (node (lf 792729753094504590) (lf 3326245) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 106115557187765) (lf 1523770) (lf 106115557187765) (lf 106115557187765)) (lf 1745107)) (node (node (lf 2342926) (lf 132507057856689) (lf 2342926) (lf 2342926)) (node (lf 132503030849709) (lf 3547567) (lf 132503030849709) (lf 132503030849709)) (node (lf 1679561) (lf 131956025983066) (lf 1679561) (lf 1679561)) (lf 1558296054712647754)) (node (node (lf 15637815465) (lf 2007253) (lf 15637815465) (lf 15637815465)) (node (lf 1482931) (lf 3482023) (lf 1482931) (lf 1482931)) (lf 58829979639883) (lf 1135028616763637916)))) (node (node (node (node (lf 1663117) (lf 1917155) (lf 1663117) (lf 1663117)) (node (lf 58827831894059) (lf 16376332472) (lf 58827831894059) (lf 58827831894059)) (node (lf 12685090997) (lf 3391869) (lf 12685090997) (lf 12685090997)) (lf 15772377291)) (node (node (lf 11745239183) (lf 1071986469458493610) (lf 11745239183) (lf 11745239183)) (node (lf 12684992653) (lf 3514795) (lf 12684992653) (lf 12684992653)) (node (lf 1414163272302936090) (lf 1277980) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8781650092566125265038)) (node (node (lf 12550643867) (lf 16175194319) (lf 12550643867) (lf 12550643867)) (node (lf 1450033) (lf 3506479) (lf 1450033) (lf 1450033)) (node (lf 106115557073053) (lf 1572928) (lf 106115557073053) (lf 106115557073053)) (lf 16443449557)) (node (node (lf 160532187676712) (lf 1085498367650955440) (lf 160532187676712) (lf 160532187676712)) (node (lf 106114751766673) (lf 3359067) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302198343) (lf 131957099724906) (lf 5302198343) (lf 5302198343)) (lf 999920078253867162))) (node (node (node (lf 1400987) (lf 7584161865) (lf 1400987) (lf 1400987)) (node (lf 129204361732267) (lf 1711436585663037500) (lf 129204361732267) (lf 129204361732267)) (node (lf 1466535) (lf 95667175669776) (lf 1466535) (lf 1466535)) (lf 15906480331)) (node (node (lf 7674638247921714299016) (lf 68727060930667) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26941189349391) (lf 3359007) (lf 26941189349391) (lf 26941189349391)) (node (lf 102816283967642) (lf 105564793733166) (lf 102816283967642) (lf 102816283967642)) (lf 114912858316945)) (node (node (lf 10478164998020038606868) (lf 16040714415) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 62126769446957) (lf 3391803) (lf 62126769446957) (lf 62126769446957)) (node (lf 9298023808193998979228) (lf 119860592590926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1827033)) (node (node (lf 12081004712) (lf 16443400371) (lf 12081004712) (lf 12081004712)) (node (lf 132504104607913) (lf 3539291) (lf 132504104607913) (lf 132504104607913)) (lf 15638012103) (lf 139103053766869))) (node (node (node (lf 10537279629) (lf 15638012073) (lf 10537279629) (lf 10537279629)) (node (lf 129205167055019) (lf 139104597409980) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953526453) (lf 1179664) (lf 12953526453) (lf 12953526453)) (lf 15906611405)) (node (node (lf 5704491029) (lf 139104127639757) (lf 5704491029) (lf 5704491029)) (node (lf 1360112928808026126) (lf 3522847) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 68723839311931) (lf 105565599039546) (lf 68723839311931) (lf 68723839311931)) (lf 132505178546321)) (node (node (lf 8117414155484147122316) (lf 1657386792527724592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 62126769446929) (lf 3408193) (lf 62126769446929) (lf 62126769446929)) (node (lf 175926222979120) (lf 138552290541646) (lf 175926222979120) (lf 175926222979120)) (lf 1777753)) (node (node (lf 3825606697) (lf 15168323762) (lf 3825606697) (lf 3825606697)) (node (lf 32439150206995) (lf 3457387) (lf 32439150206995) (lf 32439150206995)) (lf 14564270217) (lf 1135028616763703500))) (node (node (node (lf 3154255887) (lf 1630361895557480490) (lf 3154255887) (lf 3154255887)) (node (lf 11879686315) (lf 1949918) (lf 11879686315) (lf 11879686315)) (node (lf 12953526453) (lf 102265050841116) (lf 12953526453) (lf 12953526453)) (lf 1504246261309030414)) (node (node (lf 3959660571) (lf 1135039063399416012) (lf 3959660571) (lf 3959660571)) (node (lf 1071953480082866342) (lf 3244331) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 106115557187757) (lf 128655343566906) (lf 106115557187757) (lf 106115557187757)) (lf 1794259)) (node (node (lf 12953297041) (lf 132506789224625) (lf 12953297041) (lf 12953297041)) (node (lf 106114751783081) (lf 3342661) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745097) (lf 138553095848026) (lf 1745097) (lf 1745097)) (lf 1558296054712647706)) (node (node (lf 15637881001) (lf 2007221) (lf 15637881001) (lf 15637881001)) (node (lf 1532083) (lf 3539313) (lf 1532083) (lf 1532083)) (lf 13893214411) (lf 1135028616360984732)))) (node (node (node (node (lf 1269903) (lf 860231) (lf 1269903) (lf 1269903)) (node (lf 1342130966160048171) (lf 15571026104) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 16443220149) (lf 3416479) (lf 16443220149) (lf 16443220149)) (lf 1679437)) (node (node (lf 13892722831) (lf 1062978719843958954) (lf 13892722831) (lf 13892722831)) (node (lf 15906349229) (lf 3547567) (lf 15906349229) (lf 15906349229)) (node (lf 103366643826858) (lf 128653330300956) (lf 103366643826858) (lf 103366643826858)) (lf 8781650092016033906830)) (node (node (lf 14698127515) (lf 16175194287) (lf 14698127515) (lf 14698127515)) (node (lf 35737416622097) (lf 3522863) (lf 35737416622097) (lf 35737416622097)) (node (lf 139101174472877) (lf 128655746220096) (lf 139101174472877) (lf 139101174472877)) (lf 16443482325)) (node (node (lf 1417385) (lf 1085497268139327664) (lf 1417385) (lf 1417385)) (node (lf 132504104607917) (lf 3391835) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302181895) (lf 138554169589866) (lf 5302181895) (lf 5302181895)) (lf 999919527894007962))) (node (node (node (lf 1663131) (lf 16175145161) (lf 1663131) (lf 1663131)) (node (lf 129205167038635) (lf 1711436585662906428) (lf 129205167038635) (lf 129205167038635)) (node (lf 12349489318) (lf 105562780467216) (lf 12349489318) (lf 12349489318)) (lf 13758980237)) (node (node (lf 3422773267) (lf 139104396091627) (lf 3422773267) (lf 3422773267)) (node (lf 1360113478899417126) (lf 3408159) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1548349) (lf 113261375242286) (lf 1548349) (lf 1548349)) (lf 114912858284177)) (node (node (lf 12684861595) (lf 1080995317913600174) (lf 12684861595) (lf 12684861595)) (node (lf 62125695672337) (lf 3506491) (lf 62125695672337) (lf 62125695672337)) (node (lf 1581121) (lf 1687630) (lf 1581121) (lf 1581121)) (lf 1827027)) (node (node (lf 1368103) (lf 16376414418) (lf 1368103) (lf 1368103)) (node (lf 132503030800529) (lf 3514795) (lf 132503030800529) (lf 132503030800529)) (lf 14564335817) (lf 139103053766861))) (node (node (node (lf 11611021453) (lf 131957033337000) (lf 11611021453) (lf 11611021453)) (node (lf 15772016811) (lf 139104597278908) (lf 15772016811) (lf 15772016811)) (node (lf 1515701) (lf 128652524994576) (lf 1515701) (lf 1515701)) (lf 15906480269)) (node (node (lf 14228553877) (lf 139104127639725) (lf 14228553877) (lf 14228553877)) (node (lf 97318524510375) (lf 3178789) (lf 97318524510375) (lf 97318524510375)) (node (lf 68723570860061) (lf 113262180548666) (lf 68723570860061) (lf 68723570860061)) (lf 941365585509941392)) (node (node (lf 2342938) (lf 1657386792259289136) (lf 2342938) (lf 2342938)) (node (lf 106114751783085) (lf 3506497) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115490054320) (lf 1785946) (lf 106115490054320) (lf 106115490054320)) (lf 1777877)) (node (node (lf 11879653543) (lf 2007157) (lf 11879653543) (lf 11879653543)) (node (lf 168228769128466) (lf 3375473) (lf 168228769128466) (lf 168228769128466)) (lf 15638012041) (lf 995415378645057692))) (node (node (node (lf 5301739535) (lf 131407546245347) (lf 5301739535) (lf 5301739535)) (node (lf 12684992683) (lf 3227907) (lf 12684992683) (lf 12684992683)) (node (lf 12953526441) (lf 105563585773596) (lf 12953526441) (lf 12953526441)) (lf 1504245711217672206)) (node (node (lf 6107144219) (lf 1135037413930401964) (lf 6107144219) (lf 6107144219)) (node (lf 1071953480082866318) (lf 3359023) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 103916399599773) (lf 138550948364346) (lf 103916399599773) (lf 103916399599773)) (lf 14832804051)) (node (node (lf 1278096) (lf 1085498367919587536) (lf 1278096) (lf 1278096)) (node (lf 106114751783057) (lf 3375433) (lf 106114751783057) (lf 106114751783057)) (node (lf 1745101) (lf 1917034) (lf 1745101) (lf 1745101)) (lf 1558296054712582170)) (node (node (lf 15637749897) (lf 16443580601) (lf 15637749897) (lf 15637749897)) (node (lf 3825639475) (lf 3252619) (lf 3825639475) (lf 3825639475)) (lf 15772262603) (lf 1827035)))))
set_option maxRecDepth 65536 in
private def p2545612 : Prog := (q (q (q (q (q (q (q (q (w 0xcc21b5c1bd03a5 0xcb21b6c3150196 0xc3a196c0cb01aa 0xc36196830d0192) (w 0xab2196c16f02c1 0xdbe16982ad8616 0xc2c169437180ae 0xdd61b7815286e7)) (q (w 0xb621bbc04300ad 0x10c19d42d9854e 0xdee18582be86f3 0xafa165c30b0595) (w 0x6f40f142bf86e6 0x6260c4832c86e7 0x6b60d681af02c1 0xbda1bec2a70569))) (q (q (w 0xbec158437b86f6 0x10c02c437f8586 0xadc18082c88703 0x89207bc06501ee) (w 0x36c11980bf0016 0xb2c16942b7811a 0x8be117825e8593 0xac415182c30165)) (q (w 0x9e4139430180b6 0x54c1b7805a8707 0xb8e17d82e2870b 0xe1e182830705a9) (w 0xb3a1c4c30b05c9 0xc1c166438b854a 0xbaa1c7c2af071b 0xe24181438b8716)))) (q (q (q (w 0xb0e15182c28723 0xb1a1c9c0f30245 0x22c05f42c7854e 0xe5e0f78160872b) (w 0xaca182c3070609 0x1e403642a5854a 0x19415082ba8567 0xaee13c82848543)) (q (w 0x4f40ab809d024d 0xa1c13e82b28733 0x3840ab42b3850a 0xe6e13c827081c3) (w 0xb9a170c30b05c1 0xb8c158439d860e 0x4a1cfc19d05c7 0x4cc19540138096))) (q (q (w 0x24c05f404b826a 0x3e409340298052 0x5cc132432b8276 0xa8c17c416f82de) (w 0xd8c0f583568547 0x29c11242f9864a 0xc2c17843a1813e 0x2c415f815285e3)) (q (w 0xb3418382c08617 0xb3616481248583 0xc0a153c2a705a1 0x3c11442d18596) (w 0x7b41cb43a3801a 0xe5e00e831483db 0x2fa17ac2fb05e9 0x86a17dc09f0142))))) (q (q (q (q (w 0xc1c17943a5810a 0xdee1bd80b085e7 0xcce19980c70631 0xcca1d3c0ab0192) (w 0x8b41484333861a 0xeae0de81e68753 0x58212ac22d04a9 0x1f410b43ad8386)) (q (w 0xa421d7c281050a 0x812154c2a90606 0x3f409643b18496 0xed6039810e8767) (w 0xcba1dbc069022a 0xccc1228311018e 0x7e40af81fa865f 0x7ee0e3826e83f3))) (q (q (w 0x1f6140807d0509 0x792199c0df017d 0x9d21dcc1e70316 0xc1c15743bb81fa) (w 0xef61c78058860f 0x8fa1c7c38f0249 0xaa417243bf832a 0xc1c17342a983b6)) (q (w 0x5ec01f81de85cb 0x97c05183be85cf 0xf402b425f84ca 0xefe07e8270860f) (w 0x1ca1e0c0990765 0xb740ac43c380ee 0xb761c3829082b3 0x9c20b4c16903a5)))) (q (q (q (w 0xa4a1c3c27d01f6 0x92414e43c584f2 0xf2603c8216878f 0x9ca1e5c277051d) (w 0x77a1e6c27d01f6 0x90c14e43cf8086 0xb6c15a805a87a3 0xb6e0ff829c856b)) (q (w 0x162175c2ef05d5 0xe7c02c42ef803e 0x464142439f803e 0xeae0ff83aa87a7) (w 0xcba014c24d0051 0x91c15b414f829e 0x614f8000856f 0x5aa032c2b900c9))) (q (q (w 0xbfc000416b85be 0x19617f80648003 0xa7e09182d10519 0x7ea15cc19504c5) (w 0x70413a41fb837e 0xb8c02c42d184e2 0xbfe17281e085bf 0x9d2197c1eb05cd)) (q (w 0xef409242038406 0xf560dc8272877b 0xb7c0cd43d781e6 0x66a16fc01f0337) (w 0x80a0cdc01f0356 0x43a101c0f30372 0x5ec15443d980ee 0xdbc0a842a9845a)))))) (q (q (q (q (q (w 0x3c0f243db80ae 0x7cc0b043dd83c6 0x90c11741f183e2 0x8be02383aa83e7) (w 0x43a1efc0450255 0xaf404343e181fa 0x4640ab406580ca 0x8e611c829287c7)) (q (w 0x582149c20f02c1 0xcb21f2c1d903ae 0x542196c1c30322 0x4d40a943e7826a) (w 0xfae08b828487d3 0x7821f6c11b050d 0x9f41f541e18372 0x3f4047812687d7))) (q (q (w 0x7b60f683c487df 0x78a1f8c1cb0775 0xf120f1c195031a 0x78c1f241ef83de) (w 0x5a20f1c1bd03fe 0x3f409443f382da 0xf940f181ee87eb 0x7be09e815683c7)) (q (w 0x85a1fbc0fd0769 0x84403943f980f6 0x8de11b829487f7 0xa8606680d10541) (w 0x94a1fec0ff01ed 0xa0c0ab820b018a 0xeb60c583ac87ff 0x10060dd827b04dd)))) (q (q (q (w 0x9c2201c2450539 0x80414e440581e6 0x102602081dc880f 0xfa216ec2dd07d1) (w 0x542166c135059a 0x3da089c1310226 0xfc02c40318062 0x954042837a81ef)) (q (w 0x956086812c8263 0x2fa1bdc1bd04e9 0xf1c1af440b848e 0x103e0ca8240881b) (w 0x7da160c2c10241 0x104614b8295032a 0x89a057c2bf015d 0x29c1204227832a))) (q (q (w 0xb0616080b4857f 0x8a21dfc279077d 0xc420c6c223031a 0x95a209c023003a) (w 0x72c13742578356 0x4e609c8324882b 0x9ba20bc1bd04dd 0xafc09544198392)) (q (w 0x1b2095c18d0446 0x2fa15fc0dd01ae 0x91c05e441b800e 0x9940c9823e883b) (w 0x27c094419384c2 0xec4138423f825a 0x10861218204883f 0xf52005c00b0755))))) (q (q (q (q (w 0x5cc1e443d584ee 0x108e14182850793 0x77a0afc15f036d 0x6d40b041b782f6) (w 0x68414d81a2836b 0x68e12282648343 0xa1a0efc11903dd 0x97420544258232)) (q (w 0xd9a12ec171042e 0x40c087440b82f6 0x74e1f981d28207 0xfce06b814702ad) (w 0xa72213c0090179 0xbac20444298496 0x109c060442b8372 0x1ec03c80c0884f))) (q (q (w 0xdae0ff836a8183 0x10b611080110445 0xd3a217c11502ad 0x902218c3150356) (w 0xa0c6c223031a 0x6c402f417782ee 0x10d607381de8867 0x4ec195800d0251)) (q (w 0xfdc03b83e08657 0x10e607c806c886f 0x55a0f7c0d703dd 0x49a21dc11f01ba) (w 0x10e41da443d81fa 0x7741ea828e887f 0x110608d806c87ab 0x441d54443822e)))) (q (q (q (w 0x81c12b4445801a 0x10c158839f0546 0x81e00f81ab0702 0x96e14a825b0505) (w 0xe0414ac03d0645 0x96c0ab444780b2 0x51c036425b84f2 0xa0a12dc25b0286)) (q (w 0x5ec1ab444984f2 0x8240ce444b869e 0x8260218294833b 0x46412d82110891) (w 0xa56123833084b7 0xe0201fc03f0639 0x21400e80b106fe 0x68e0d881a2889b))) (q (q (w 0x5b60b6817306d5 0x5b41d6818103a5 0x6f40ff81e50756 0xc54063815282db) (w 0x67e011819e8363 0x43a1d6c0c902a5 0x8c1a7444f8232 0x114e011830088a3)) (q (w 0xd2222ac02300b5 0x9ca186c3a7061a 0x9dc20243a781fa 0xcce0408332880b) (w 0xf56182839d07a9 0x115e13e811d0509 0x48c16782a500ad 0xb9a22cc137007a))))))) (q (q (q (q (q (q (w 0xab402c42e785ca 0x117601e812288b7 0x58214bc279052d 0x5be131816f032a) (w 0x5ba22fc24304c5 0xdfc058416f8386 0x27405182248163 0x99411d829288c3)) (q (w 0x6cc0da423b84c6 0x4820dac23b0367 0x3ec1da423b810a 0x48401783fc8527) (w 0xab41bb402f824a 0xff60a9812185a6 0xaec224817307f1 0x404082810e87f3))) (q (q (w 0x1196011838088c7 0xc20f5c1eb07a9 0x5ec1d2403181fe 0xf7e04983de874b) (w 0x4a4096809f0299 0x16c1bf80b488cf 0x11a600e830086ff 0x11ae063801d0709)) (q (w 0x14602980510251 0x4a606380210615 0x3da185c1850449 0xec22d40f785ce) (w 0x2b409242e785a6 0x2b616b82cf02a6 0xa0a054c12f0151 0xf402c42d784fa)))) (q (q (q (w 0x1a403580f0807b 0x11b6011833681e3 0xbe2160c0850581 0x7fc1ab446f83fe) (w 0x11ce1b6820688e3 0x98a23ac0e702ad 0x7341e944338866 0x16417281b688ef)) (q (w 0x1086210827488f3 0x11ee19f804306b9 0x9d223ec19103e9 0x109223fc2050396) (w 0x2141b343f187e2 0x10d421f433f867e 0x3e4195443f8232 0xcae0a3847481f3))) (q (q (w 0xd32160c0230581 0x15c011846d0086 0x105415d446d80b6 0x11d6102841584f2) (w 0x108a0a3c147046d 0x1dc0ab423784f2 0x48a03bc10f076a 0x41c1f144818086)) (q (w 0x67405940f181e2 0xbf417b82c705c2 0xf8a0cec0cb04ae 0xddc19142c78296) (w 0xe9419042e1860e 0x5da17bc323064e 0x2ac186407f80fe 0xc3614d842682ef))))) (q (q (q (q (w 0x10ca191c11b0575 0x3a40da4327848a 0x57e0ae815e836b 0xd7a1d2c22d062d) (w 0x17418a4433845a 0x4c60d581308907 0x1022046c08d017d 0xb2c1c4812307ae)) (q (w 0x51406b81568813 0x32e0658130890b 0xa72098c13708b9 0xf641da4137848e) (w 0x11760a1842e87b3 0x10e408780b7024d 0x109e0388426816f 0x111405f841b0015))) (q (q (w 0xb400a80608017 0x2be05781528837 0x4b20d3c245034d 0xe5403644398126) (w 0x3241294395857e 0xc840988336890f 0x32e01080ca8913 0xd9c1aa81b706b9)) (q (w 0xd64232835086cf 0xb341698085055a 0x10c0ee448b82a6 0xddc246c2e503bb) (w 0x57e0af847c891f 0xd441a6844d0621 0xf3c1c883a888fb 0xd5c1af844b026a)))) (q (q (q (w 0xcc21c8c34506c2 0x119410d801b0666 0xdf417a83150702 0x10c17682e90336) (w 0xd7c225822d079e 0xa720cdc36106ae 0x4d4094421b852a 0xd641a18313010a)) (q (w 0x2140a782cc8253 0xd341a883410086 0xf3a0a7c33106aa 0xa560bd838105ca) (w 0x10c09a80c70915 0x104c14a8347062e 0xe4c1ea41298252 0x56c0ae81f4852b))) (q (q (w 0x87410181da82b7 0xb2c0bd80850476 0xcc2101c2f10712 0x53e123814f0252) (w 0xd0418880c708f9 0xfac03641298252 0x98c03d80db043b 0x8140fd81f5032a)) (q (w 0xcc40af814f04be 0x87206dc1e90252 0x65413180ef01d2 0x8140fd81f50322) (w 0x2b41c040db81b6 0x77417682eb06fa 0x5a419881b90086 0x7a406d829b048e)))))) (q (q (q (q (q (w 0xd141ab813502b6 0xa9c1c98272815b 0x7d418481bf038e 0x7a411581950522) (w 0xb54165829481b7 0x3141f480e985a6 0x57c02180db04c6 0x1192077c13503d2)) (q (w 0xfa419882d3055a 0x38e1a780c501c6 0x44409182c907cd 0x71c139828501e6) (w 0x98c0c881f5037e 0x3bc02180db01c6 0xd1409a80ad0486 0x36e0c882b8815b))) (q (q (w 0x120a056c0ad06ad 0x6dc176837d05de 0x10c0f4834f06be 0x3be246846481c7) (w 0x4a605680e303f1 0x1b40c5846101b5 0x10940e3821103ea 0x2b412183d307d6)) (q (w 0xfb2056c3570252 0x2b41b140db8422 0x4a60e383d2815b 0x53e0918405051d) (w 0x57e0f481b903b9 0x89404080430249 0xe240af81690536 0xc0c0ca818b054e)))) (q (q (q (w 0x71c14781f50612 0x2b41c8815b04ee 0x2b40ad83af03d2 0x57c09a834482bf) (w 0x66e0cd834e82bf 0xbbc14583a50631 0xbb41c4837d0606 0x1741a7804303ba)) (q (w 0xcc4077834e837f 0x9a40df82210496 0xebc13b81690372 0x66e14d819a81df) (w 0x113c03b84850565 0x88413580530232 0x62c077829b0336 0xebc0948161032a))) (q (q (w 0x2b40f481f902b6 0xad2029c35702be 0x14c1b140ad803e 0x3be219836080a7) (w 0x3cc0ed838b0475 0x9dc13782710372 0x5ec1018303051e 0x86c1a2835f026a)) (q (w 0xe441ab81e9069e 0x5ba094c1e9040a 0x10a4198415b8486 0x3140ad83610192) (w 0x4d402180e907d2 0x6440f48357068a 0x14c09481c303ea 0x7e4071835681d3))))) (q (q (q (q (w 0x11cc18a40e381d2 0xf441b0842900ba 0x7e40718357069e 0x11941ab40e381d2) (w 0x14c0e680e281d3 0x123c1ab405386c6 0xa040f481d30372 0xe0a071c05304f2)) (q (w 0xaec07181cf0212 0x8141cd40e380a6 0xbb4153812301e6 0xd7c1928041036e) (w 0x70c208812f069e 0x7a402980e304f2 0x76402981f106ae 0x10ac167412981c6))) (q (q (w 0x204080812504e6 0x84411283a100da 0x4bc13c81f30486 0x8340b541018082) (w 0xe40ac81a902ca 0xd840a981510542 0x13401980350202 0x10420482d30556)) (q (w 0x7541a78325068a 0x772019c12f04f2 0xe341ce848107ae 0xd3c19880e9055e) (w 0x20400d83bc806b 0xd412582250182 0x1b4020811f0892 0x50c13c8147064a)))) (q (q (q (w 0x62c1ab812f0066 0x10440c38191032a 0x9e40e181e903ee 0x7c409480e300a6) (w 0xce02980e303b2 0xd62128211087d 0xe621e800d07e9 0xd8a020c0330675)) (q (w 0x3f4028404d81de 0xce01981f90676 0xd4c02b836f0759 0x5041f740518682) (w 0x110c0e582ba80a7 0xefc1d3820500a6 0xce019804104f2 0x1b2020c27904dd))) (q (q (w 0xe74197405381f6 0xcf407b831c8183 0xfa071c339066e 0xc0201fc05706ee) (w 0xdbc1f340f780de 0x40c14241018702 0x2b417e4103822e 0x15403040ad84ae)) (q (w 0xae015805e822f 0x24c02482550175 0x2c6058805a80bf 0x914203411f803a) (w 0xe0ba80028253 0x50e18a844d06bd 0xce20a3c1d30501 0xed201fc2e1007e)))))))) (q (q (q (q (q (q (q (w 0x2dc0ab415984fe 0x2de09d81ef0876 0x2ea08ec11d05ad 0xec1ed415b800e) (w 0x444093812d025e 0xd2422180890212 0x5961f0815f8232 0x5ae04980070765)) (q (w 0x15c1b480c1055d 0x41c194806d0282 0xd9401d804506b6 0xd4c096805f0846) (w 0x57c05f80290496 0x594038810d0126 0xec1b8402982d6 0xa4062812d02a6))) (q (q (w 0x5940868093025e 0xa6049843d0692 0x7bc211827d00d9 0x57c0b280710052) (w 0x17e08a80b68053 0x2de03f825d0059 0x121a060c1ab0339 0x57e1a28361009a)) (q (w 0x8c1af847906ad 0xda4064834a82cb 0x1154171819e82d7 0x4e609c834482df) (w 0x5d6024804505f1 0xa6c04c83a30255 0x17c038806c8133 0xfb2095c07300bf)))) (q (q (q (w 0xe640958079039a 0x4ae08c80fd089e 0xa6c16d84070065 0x374038830c82f7) (w 0x11bc1e5842281bb 0xabc182802b04c6 0xd8c192801b007a 0xc3409780a705f6)) (q (w 0x4641f183f3090a 0x4ac19d80d70536 0x1b408384768057 0xd3a06bc02b01ba) (w 0x11c410381878402 0xc5406283610317 0x35c070842f01be 0xac06e806d022a))) (q (q (w 0xc52015c12b0676 0xd8402e836d0316 0x1ec0ab814b0676 0xac0e683ed01b6) (w 0x35e095811900da 0x35c03681cd0645 0x376232818681af 0x10c09182cf054a)) (q (w 0xcc419d81ff06ae 0xffa070c12b0056 0x113c1b1826b0512 0x2cc0f4806f0532) (w 0xe7415182c3079e 0x88c15782b102f2 0xa6c0a180dd08c2 0x7404e80a3018a))))) (q (q (q (q (w 0xcc419d83610232 0x39418a812b0056 0x11c406b812f07c6 0xc541b68468813b) (w 0xac03383b48147 0x35c04e80e101e6 0xa9401e409d8232 0x4c41a782cf0046)) (q (w 0xc941da80f3064e 0x55c1b18145014e 0xcec04e80e70656 0x464015812b0662) (w 0xa4a01ec0d700ce 0xac01e811500d2 0x934015829c813b 0x376213806c81af))) (q (q (w 0x52a06bc0d7069d 0x386033805d046e 0x38419880a306c1 0x4641db8077076a) (w 0xc0203bc10d00de 0x1032051c36106da 0x38619d812f0476 0xf8c07580e500a5)) (q (w 0xc1c157838d01c2 0x3cc02e833b064a 0x21408f40e1889e 0xc541b0836d06be) (w 0x1dc07083c70676 0x1de06b834f0662 0x115c08e83c9089d 0x100c03b40d781f6)))) (q (q (q (w 0xf8a03bc187069e 0xfc2070c119086e 0x1b407e810f00f2 0x3e410280e1027a) (w 0xd3c09583c70232 0x17c08740e580ee 0x394075c1ef01fa 0x3aa03bc0770232)) (q (w 0x9141a740e58232 0x116c16940eb853a 0x1640f582ae81f3 0x54418f83430696) (w 0x1241a640f981f2 0xd5402b82af03d6 0x119c01d812f0642 0x1ac0a080fd027e))) (q (q (w 0x6b41cb40fb80ee 0x1c0e880f90342 0xb440888049001e 0xcc410283b50776) (w 0x4bc07d824d0492 0x4fc233803b00ce 0x1dc035814101fa 0x118c20f807281f3)) (q (w 0x14207dc069020e 0xec41028331078e 0x1dc022814d077e 0x3ec07580f9025e) (w 0x11601d80fd053a 0x2bc037811b07c1 0x14408f830e80a3 0x7440d081ad02ee)))))) (q (q (q (q (q (w 0x93c1dd82d100da 0xf0404982050662 0xecc04080090022 0x3e40978077008a) (w 0x3f414e80fb01d6 0x8540ac40098072 0x1460ff8372808b 0x2fa010c0210181)) (q (w 0x16204ac0950496 0x7600e80c706ea 0xcc205fc0490871 0x23600d8023011a) (w 0x11d2060c0f7021d 0xca063c1190852 0x105410f83c503da 0x112414e8173049e))) (q (q (w 0x46403b81990576 0xaf407a800081d7 0x494091808700ca 0x33c11683e3025e) (w 0x95c12880c501a6 0xac40b3838d0546 0x6ac177839f055e 0x1b2000c0770042)) (q (w 0x860ef83e30276 0x3aa043c11907f1 0xf4063845d007a 0x89a043c08708ba) (w 0x30422283e504d6 0xa0c212818500a2 0x2b4103820b06ae 0x464214833106da)))) (q (q (q (w 0x1dc18a801f06c2 0x10c0b68356803f 0xd8c10580010076 0xb7a000c361010e) (w 0x6641ab844b0086 0x43415f815a815b 0x6f4222837b0772 0x421283e5015a)) (q (w 0x8141af80cb0662 0xcec21880d7003e 0x21c1b08363062a 0x11da000c0770332) (w 0x401e802b01e2 0xcc420980a28003 0xf8403780770332 0x17a00fc1190002))) (q (q (w 0x41f0801f03de 0x7ac1ab40018232 0x115401d8049055e 0x3f414e824f0782) (w 0x3840978363064a 0x21c03b81990662 0x7e000805d0256 0x7c03880df0041)) (q (w 0x7e000811907c2 0xcb40c480510025 0x2dc2128003005a 0x1b413d80b9002e) (w 0x108c0388107072a 0x1741f18025003e 0xe000811901be 0x118c05d808b0295))))) (q (q (q (q (w 0x941f1805d0006 0x7c000808701be 0x17422c83248007 0x4e19d844f01e6) (w 0x1a4033805d058d 0xd8c00980730786 0x21c000801f0006 0x31421081928003)) (q (w 0xd41fd81cb08a6 0x2741e880770156 0x10d407e83e100de 0xcc408c800104b6) (w 0xf44000400381ca 0xfec23f84248027 0xb0419d40178002 0x1dc00b80f306be))) (q (q (w 0x1bc1f1812f0156 0x4e04e80130006 0x2ac029811907b1 0x4c00080e701da) (w 0x39c07680528027 0xa9422a40178002 0xf8c097823b059e 0xcec22780f3002e)) (q (w 0xe03b80130006 0x27400183d106bd 0x404e821b0002 0x6cc001c0630003) (w 0x29c050826304f6 0x8940eb81888027 0x6c200bc419040a 0xd7a00fc2cb05a6)))) (q (q (q (w 0x7e00f833b0476 0x98c04f80170539 0x4c14280a70142 0x104c03f802c8027) (w 0x5e05280a10036 0x8ec16782a500b5 0xfdc19880170676 0x3cc009824504b2)) (q (w 0xd7c0978067076a 0xd12009c0130486 0x409781b3003e 0xa1c0e2826701e6) (w 0x29c05082610486 0xfdc1da82830662 0x9d2009c0670026 0x4dc00bc1cf021a))) (q (q (w 0x27c20e82b7040a 0xd7a009c0a10026 0xabc1c68125010a 0x424139401f80b2) (w 0x12c104801e8043 0xd140ff82f901c6 0x7e10080010662 0x5440e681110575)) (q (w 0xbda015c001068a 0x4bc09982990456 0xab417982d30056 0x80419d8447055e) (w 0x41a2817b03fe 0xa5a00fc331003e 0x81413a402b825e 0xac09180f3039e))))))) (q (q (q (q (q (q (w 0x8140a7402b82f6 0xac17c804b06ce 0xe341ce8305068a 0xcec1048447055e) (w 0xae0ff80010402 0x10b2016c0010689 0x8c421640358482 0x12623d8366807b)) (q (w 0x12e1988023003d 0xa6c0cb818f0441 0x1441d1811680a3 0x5ec14d80350292) (w 0x100404c80370002 0x29c08b40358122 0x8a411183a3000a 0xa6c01b8035031a))) (q (q (w 0xd6000840102f6 0x58410983e507d9 0x10b4119806d0802 0xd614d8035007a) (w 0x57a01ec1cd01b5 0x82c23682b10546 0x3740e68331050e 0x7fc100829b07c2)) (q (w 0xd401e80670002 0x15400a806280a3 0xb1415280590076 0x7c1b080c90166) (w 0x5ec100814908a2 0x560008331068a 0x5400fc1cf0775 0x19c0378071006e)))) (q (q (q (w 0x562008035007a 0x424143807b00a1 0x540e681cf04ea 0xcfc1448252802b) (w 0xe1405881650546 0xd8423680c90562 0xcc41a783450046 0x1c03180c3036a)) (q (w 0xa6c02a803b001a 0x64031400d8002 0xe1406483608033 0xc20d83450036) (w 0x85c05e81710662 0x4bc00980a1013e 0x80414d8019001a 0x40ff803502f6))) (q (q (w 0x540368037003e 0x424143807f0416 0x10040e781cd04ea 0x6c04580c2801b) (w 0x124244804b0056 0xfc157838d073a 0x1b4079800d05f2 0xa6c00f81cf04ea)) (q (w 0x540ff80350402 0x102c1ae400d802e 0xf14053806c8027 0x72403e4015852e) (w 0x5ec13c8041002a 0x3c1d0400d801a 0x8fc14d808f024e 0x34102806d01fa))))) (q (q (q (q (w 0xa5c05383c4802b 0xc5200cc17b002f 0x3a4177833101b2 0xd8c1f482d3055a) (w 0x6e1a280c50086 0x3cc1da80ab00c9 0x494091811100ea 0xd8c09a83e90202)) (q (w 0xe3416983450226 0x2341c082af055a 0x81410c809b0036 0x10c14d81ff0032) (w 0xd5c19d8201069e 0x1b400a800103fe 0x73403e4015801a 0x43c0e682b28033))) (q (q (w 0x34221801904d6 0xf32006c01500ce 0xb72006c00d039e 0x6141174015826a) (w 0xc8c082806c8033 0x5e00b82970576 0xf1a00dc12107cd 0x314054401f8402)) (q (w 0xa12015c15502a2 0x860dd827b0042 0x5740eb81bb02d1 0x840b04035801a) (w 0x4d4091402187ca 0x7041d7403d8086 0x69c0d081ad035e 0xc0e580270402)))) (q (q (q (w 0xddc02182fe8093 0x4bc077828c8097 0xfc23d81f500aa 0xb54156830500ae) (w 0x8f413b802b05a6 0x6ec1cd8271006e 0x444081811b00da 0xae102812d048a)) (q (w 0xac1a1804b0669 0x5e409680010372 0x140c1818102fa 0x6ec0d64005801e) (w 0x804002800f834a 0x9c084810b0396 0x12400880490006 0x9c100800e800b))) (q (q (w 0x9b402240038006 0x6ec0b08285050e 0x72c0be8003049a 0xe0e880050092) (w 0x9e400b823907c9 0x13c21e40058066 0x461c78056801f 0x4bc1b183df0271)) (q (w 0xae0218010804f 0x54c0a88075005d 0xeca017c2d9054e 0x6041d5400f801e) (w 0x11c0008060806f 0x7418a4037806e 0x4441ed401d868a 0xec000834b07ee)))))) (q (q (q (q (q (w 0x1ac033813f08ce 0xfe097800101fa 0xd52022c1050881 0xdfc0b580230346) (w 0xc6c0078081015e 0x1a403c846b029a 0xf8403780730786 0xd2c097803f008a)) (q (w 0xfe01c83310002 0x22022c00d0011 0x9d2004c3550402 0x254102801303c2) (w 0xe741698153018a 0x1c15782ad06ba 0xecc01d8057017e 0x3f401c8093025e))) (q (q (w 0x2401f80010696 0x2604b830a800f 0xf12009c17f08c1 0x224198403f846a) (w 0x1261bc8356808f 0x13e02482cd06c5 0x2ea028c00d026d 0x34403240538102)) (q (w 0xfa41d680ff019a 0xab41c682d3007a 0x6c1bb8011055e 0xa72021c043026a) (w 0x2140154055801a 0x83c010402b8662 0x90c22f82650462 0xcc400684288043)))) (q (q (q (w 0xfc1f2801680af 0x5c0e58040807f 0x3140d98020802f 0xd8c09a83e9003a) (w 0xab41698035000a 0xcec214833101d2 0x16e0068049069e 0xcc01f804306c5)) (q (w 0xcec10c805b06c2 0x144015404386ae 0xcec0028363026a 0xc2002c35f06ae) (w 0xe341fe803d01a2 0x4402582af0106 0xd8c09a83770036 0x112c1ab8033002e))) (q (q (w 0x8141af800506c2 0x1619d80490086 0x3cc13b803b053d 0x3413a826f03ca) (w 0x9e40f181468023 0xdaa00bc00d037a 0x5e41f2816f02c6 0x340de81e70772)) (q (w 0x314010835e8037 0xb4c09283e9010a 0xabc15681b3071a 0x6c01d8059003a) (w 0x4d4228834f006a 0x144198801706c6 0x103a00ec33b000a 0x241ee81fd0026))))) (q (q (q (q (w 0x6f412580190016 0x940294009801a 0x33418a802f021a 0x5418480c501aa) (w 0x4413b81e9051a 0x814026841706f6 0xd40de83610012 0xcec00b8363026a)) (q (w 0x6c17383ac8013 0x4d4004833108a2 0xd3c19d801706c6 0x16002801d06c2) (w 0xcc2004c0710661 0x2ac1fb400b849a 0x460288330801b 0xcc2009c0290661))) (q (q (w 0x9c1984015817e 0xfc00b80328033 0x2e0058054802f 0x7c10280030081) (w 0xd7c042804e8007 0xcec00580c90006 0xd8400f8037005a 0x1401640038252)) (q (w 0x3f4001c0030002 0x2e0238002800b 0xa00dc3bb0005 0xefc001400d801a) (w 0x7e1f08002803b 0xa010c0390005 0x4c00140258766 0x9e02280028027)))) (q (q (q (w 0xa00ac0150005 0x3c001402982ea 0x6600c8002801f 0x7a001c0070005) (w 0x52003c11b0012 0xa41544009800a 0x6e40058019004a 0xe6c00d806d0006)) (q (w 0x15c102835f070e 0x1c000800906ae 0x440098027000a 0x1601384550007) (w 0x53405a8081001d 0x84034806700de 0x1e001800d003e 0x4440a8812f0041))) (q (w 0xab416182d3000e 0x9c01180050562 0x5c001c3450006 0x14102801c800b) (w 0x66401340038006 0x10006 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2545612 : (runProg 5 (evenMask 217) (s2545612,get4 s2545612 0) p2545612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h48 h59 h75 h80 h95 h107 h112 h115 h124 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u51 := (R (R (R Z4135 u48 48) u112 112) u115 115)
  have u57 := (R u63 (R u59 (R u51 Z3029 51) 59) 63)
  have u27 := (R u63 (R u59 (R u51 Z3036 51) 59) 63)
  have u91 := (R (R (R Z4041 u27 27) u48 48) u112 112)
  have u121 := (R (R (R Z4138 u48 48) u57 57) u112 112)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s2545612 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u127 (R u107 Z2425 107) 127),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z1023,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z1023,Z1023⟩,⟨(R u82 Z1319 82),Z3866,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u69 Z1893 69)⟩,⟨⟨Z310,(R Z2747 u125 125),Z310,Z310⟩,⟨(R u82 Z1113 82),Z3328,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3949,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2006⟩,⟨⟨Z628,(R Z2805 u114 114),Z628,Z628⟩,⟨(R Z1180 u95 95),Z3538,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1535,Z4067,Z1535,Z1535⟩,(R u98 Z2151 98)⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u79 79) 80) u112 112),(R Z2907 u128 128),(R (R u80 (R (R Z826 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z826 u76 76) u79 79) 80) u112 112)⟩,⟨Z1217,Z3680,Z1217,Z1217⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z4137 u48 48) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u59 (R u51 Z2614 51) 59),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,⟨Z1051,Z3197,Z1051,Z1051⟩,⟨(R u91 (R u75 Z1370 75) 91),Z3879,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,(R u98 Z1932 98)⟩,⟨⟨(R u69 Z342 69),(R Z2752 u125 125),(R u69 Z342 69),(R u69 Z342 69)⟩,⟨Z1126,Z3341,Z1126,Z1126⟩,⟨(R (R Z1496 u95 95) u125 125),Z3957,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2017⟩,⟨⟨(R u69 Z664 69),(R u127 Z2846 127),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1191,Z3553,Z1191,Z1191⟩,⟨Z1548,Z4075,Z1548,Z1548⟩,(R u107 Z2197 107)⟩,⟨⟨(R u82 Z907 82),(R u121 Z2946 121),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1224,Z3738,Z1224,Z1224⟩,⟨(R (R (R Z1795 u67 67) u97 97) u115 115),Z4164,(R (R (R Z1795 u67 67) u97 97) u115 115),(R (R (R Z1795 u67 67) u97 97) u115 115)⟩,Z2329⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u124 Z2691 124),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u69 Z1059 69),(R (R Z3201 u61 61) u64 64),(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨Z1394,Z3906,Z1394,Z1394⟩,(R u98 Z1942 98)⟩,⟨⟨(R u1 Z426 1),Z2782,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3464,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1501,(R (R Z4025 u48 48) u112 112),Z1501,Z1501⟩,Z2047⟩,⟨⟨(R u80 Z701 80),(R (R Z2880 u55 55) u64 64),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1200,Z3596,Z1200,Z1200⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z4109,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R u107 (R u75 Z2211 75) 107)⟩,⟨⟨(R u91 Z948 91),(R (R (R u121 Z2960 121) u123 123) u125 125),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1231,Z3801,Z1231,Z1231⟩,(R u98 Z1837 98),Z2374⟩⟩,⟨⟨⟨Z287,Z2700,Z287,Z287⟩,⟨(R u69 Z1069 69),(R (R Z3227 u125 125) u128 128),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨(R u124 (R u91 Z1427 91) 124),Z3914,(R u124 (R u91 Z1427 91) 124),(R u124 (R u91 Z1427 91) 124)⟩,Z1958⟩,⟨⟨(R u12 Z579 12),Z2793,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1168,Z3491,Z1168,Z1168⟩,⟨Z1516,Z4055,Z1516,Z1516⟩,Z2064⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2891,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1211,Z3619,Z1211,Z1211⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4128,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u124 (R u107 Z2257 107) 124)⟩,⟨⟨(R u82 Z1000 82),(R u124 (R u121 Z2992 121) 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u91 Z1262 91),Z3829,(R u91 Z1262 91),(R u91 Z1262 91)⟩,Z1852,(R Z2378 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z2488,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z1032,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z1032,Z1032⟩,⟨(R u82 Z1323 82),Z3873,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u69 Z1894 69)⟩,⟨⟨(R u15 Z320 15),(R Z2748 u125 125),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u82 Z1115 82),Z3335,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3951,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2007⟩,⟨⟨(R u15 Z634 15),(R u127 Z2834 127),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1181 u95 95),Z3540,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1539,Z4069,Z1539,Z1539⟩,(R u98 Z2154 98)⟩,⟨⟨(R (R u80 (R (R Z828 u76 76) u79 79) 80) u112 112),(R Z2909 u128 128),(R (R u80 (R (R Z828 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z828 u76 76) u79 79) 80) u112 112)⟩,⟨Z1218,Z3684,Z1218,Z1218⟩,⟨Z1746,(R (R Z4140 u48 48) u112 112),Z1746,Z1746⟩,(R Z2323 u125 125)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z2647,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u69 Z1052 69),(R (R Z3198 u61 61) u64 64),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z3881,(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,(R u98 Z1936 98)⟩,⟨⟨(R u80 Z388 80),Z2753,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1129,Z3451,Z1129,Z1129⟩,⟨(R (R Z1497 u95 95) u125 125),Z3960,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2021⟩,⟨⟨(R (R Z667 u73 73) u79 79),(R u127 Z2847 127),(R (R Z667 u73 73) u79 79),(R (R Z667 u73 73) u79 79)⟩,⟨Z1192,Z3589,Z1192,Z1192⟩,⟨Z1551,Z4078,Z1551,Z1551⟩,(R u107 (R u75 Z2200 75) 107)⟩,⟨⟨(R u82 Z910 82),(R u121 Z2947 121),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1225,Z3739,Z1225,Z1225⟩,Z1824,Z2339⟩⟩,⟨⟨⟨(R u69 Z244 69),Z2692,(R u69 Z244 69),(R u69 Z244 69)⟩,⟨(R u69 Z1063 69),(R (R Z3224 u125 125) u128 128),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u12 Z1406 12),Z3908,(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R u98 Z1943 98)⟩,⟨⟨(R u12 Z471 12),Z2783,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3465,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1503,Z4030,Z1503,Z1503⟩,Z2053⟩,⟨⟨(R u80 Z713 80),(R (R Z2881 u55 55) u64 64),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1201,Z3614,Z1201,Z1201⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z4110,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u115 115),(R (R (R u121 Z2961 121) u123 123) u125 125),(R (R (R Z966 u67 67) u81 81) u115 115),(R (R (R Z966 u67 67) u81 81) u115 115)⟩,⟨Z1235,Z3803,Z1235,Z1235⟩,(R u98 Z1839 98),Z2375⟩⟩,⟨⟨⟨Z300,(R (R Z2724 u55 55) u61 61),Z300,Z300⟩,⟨Z1076,(R u127 Z3260 127),Z1076,Z1076⟩,⟨(R u124 (R u91 Z1429 91) 124),Z3917,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,(R (R Z1982 u47 47) u55 55)⟩,⟨⟨Z618,Z2795,Z618,Z618⟩,⟨(R Z1176 u95 95),Z3496,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1527,(R (R Z4056 u48 48) u112 112),Z1527,Z1527⟩,(R u121 (R u107 Z2093 107) 121)⟩,⟨⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),Z2898,(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1212,Z3620,Z1212,Z1212⟩,⟨(R u98 Z1735 98),Z4129,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u82 Z1009 82),(R u124 (R u121 Z2994 121) 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z3830,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z1866,(R Z2379 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨Z1038,(R (R u124 (R Z3120 u123 123) 124) u128 128),Z1038,Z1038⟩,⟨(R u82 Z1325 82),Z3874,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R u69 Z1898 69)⟩,⟨⟨(R u69 Z329 69),(R Z2750 u125 125),(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u82 Z1119 82),Z3337,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3952 u48 48) u112 112),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2009⟩,⟨⟨(R u69 Z652 69),(R u127 Z2840 127),(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1182,Z3542,Z1182,Z1182⟩,⟨Z1540,(R (R Z4070 u48 48) u112 112),Z1540,Z1540⟩,(R u98 Z2157 98)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2910 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1222,Z3733,Z1222,Z1222⟩,⟨(R u51 Z1752 51),Z4158,(R u51 Z1752 51),(R u51 Z1752 51)⟩,(R Z2325 u125 125)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u51 Z2653 51),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,⟨Z1053,(R (R Z3199 u61 61) u64 64),Z1053,Z1053⟩,⟨(R u91 (R u75 Z1381 75) 91),Z3900,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,(R u98 Z1937 98)⟩,⟨⟨Z402,Z2755,Z402,Z402⟩,⟨Z1132,Z3460,Z1132,Z1132⟩,⟨(R (R Z1499 u95 95) u125 125),Z4019,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2041⟩,⟨⟨(R Z694 u16 16),(R u127 Z2852 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1197,Z3591,Z1197,Z1197⟩,⟨Z1552,Z4104,Z1552,Z1552⟩,(R u107 (R u75 Z2203 75) 107)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u121 Z2948 121),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1226,Z3741,Z1226,Z1226⟩,(R u98 Z1828 98),Z2361⟩⟩,⟨⟨⟨(R u69 Z275 69),(R u124 Z2693 124),(R u69 Z275 69),(R u69 Z275 69)⟩,⟨Z1064,(R (R Z3225 u125 125) u128 128),Z1064,Z1064⟩,⟨(R u91 Z1421 91),(R (R Z3909 u48 48) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u98 Z1948 98)⟩,⟨⟨(R u12 Z472 12),Z2787,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1155 u31 31) u55 55),Z3467,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1504,Z4050,Z1504,Z1504⟩,Z2056⟩,⟨⟨Z722,(R (R Z2883 u55 55) u64 64),Z722,Z722⟩,⟨Z1202,Z3615,Z1202,Z1202⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z4113,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,Z2223⟩,⟨⟨(R u18 Z981 18),(R (R (R u121 Z2964 121) u123 123) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1241,Z3806,Z1241,Z1241⟩,(R u98 Z1840 98),(R Z2376 u112 112)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z2726 u55 55) u61 61),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u82 Z1103 82),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u124 Z1433 124),Z3945,(R u124 Z1433 124),(R u124 Z1433 124)⟩,(R (R Z1983 u47 47) u55 55)⟩,⟨⟨(R u15 Z621 15),(R Z2800 u114 114),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1177 u95 95),Z3521,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1528,Z4060,Z1528,Z1528⟩,(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨(R u80 Z817 80),Z2904,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1213,Z3641,Z1213,Z1213⟩,⟨(R u98 Z1736 98),Z4132,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u82 Z1011 82),(R u124 (R u121 Z2995 121) 124),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3832,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u69 Z1882 69),(R Z2381 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u59 (R u51 Z2602 51) 59),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R u124 (R Z3122 u123 123) 124) u128 128),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R u82 Z1332 82),Z3875,(R u82 Z1332 82),(R u82 Z1332 82)⟩,Z1905⟩,⟨⟨(R u69 Z330 69),(R Z2751 u125 125),(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u82 Z1120 82),Z3339,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3956,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,Z2010⟩,⟨⟨(R u69 Z653 69),(R u127 Z2841 127),(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1190,Z3543,Z1190,Z1190⟩,⟨Z1541,Z4074,Z1541,Z1541⟩,(R u98 Z2160 98)⟩,⟨⟨(R u82 Z906 82),(R Z2911 u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1223,Z3735,Z1223,Z1223⟩,⟨(R u51 Z1765 51),Z4161,(R u51 Z1765 51),(R u51 Z1765 51)⟩,(R Z2328 u125 125)⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u124 Z2690 124),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z1058,(R (R Z3200 u61 61) u64 64),Z1058,Z1058⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z3903,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,(R u98 Z1938 98)⟩,⟨⟨(R u1 Z423 1),Z2781,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3462,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1500,Z4022,Z1500,Z1500⟩,Z2044⟩,⟨⟨(R u80 Z700 80),(R Z2855 u115 115),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1198,Z3595,Z1198,Z1198⟩,⟨Z1606,(R (R Z4105 u48 48) u112 112),Z1606,Z1606⟩,(R u107 (R u75 Z2209 75) 107)⟩,⟨⟨Z917,(R (R (R u121 Z2959 121) u123 123) u125 125),Z917,Z917⟩,⟨Z1227,Z3763,Z1227,Z1227⟩,(R u98 Z1836 98),Z2363⟩⟩,⟨⟨⟨(R u69 Z276 69),(R (R Z2696 u114 114) u115 115),(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u69 Z1065 69),(R (R Z3226 u125 125) u128 128),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z3913,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,(R u98 Z1950 98)⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z2788,(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨Z1156,Z3488,Z1156,Z1156⟩,⟨Z1510,Z4053,Z1510,Z1510⟩,(R Z2059 u112 112)⟩,⟨⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R (R Z2884 u55 55) u64 64),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1210,Z3618,Z1210,Z1210⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z4124 u48 48) u112 112),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u124 (R u107 Z2252 107) 124)⟩,⟨⟨(R u82 Z997 82),Z2965,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),Z3826,(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩,(R u98 Z1841 98),(R Z2377 u112 112)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z2727,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u82 Z1107 82),Z3321,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u124 Z1438 124),Z3946,(R u124 Z1438 124),(R u124 Z1438 124)⟩,(R (R Z1984 u47 47) u55 55)⟩,⟨⟨(R u15 Z622 15),(R Z2804 u114 114),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1179 u95 95),Z3536,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1534,Z4064,Z1534,Z1534⟩,(R u98 Z2148 98)⟩,⟨⟨(R (R u80 (R (R Z825 u76 76) u79 79) 80) u112 112),(R Z2906 u128 128),(R (R u80 (R (R Z825 u76 76) u79 79) 80) u112 112),(R (R u80 (R (R Z825 u76 76) u79 79) 80) u112 112)⟩,⟨Z1216,Z3652,Z1216,Z1216⟩,⟨(R u98 Z1739 98),(R (R Z4136 u48 48) u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R u82 Z1012 82),(R u124 Z3112 124),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1290 18),Z3854,(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u69 Z1888 69),(R u127 (R u107 Z2420 107) 127)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2545612 ok2545612)

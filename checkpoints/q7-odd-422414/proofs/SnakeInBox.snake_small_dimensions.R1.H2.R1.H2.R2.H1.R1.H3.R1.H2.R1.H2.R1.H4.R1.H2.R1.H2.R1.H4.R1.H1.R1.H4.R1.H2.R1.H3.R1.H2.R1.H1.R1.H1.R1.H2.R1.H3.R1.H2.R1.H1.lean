import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2522864 : Store4 := (node (node (node (node (node (lf 548871) (lf 106114751766673) (lf 123709890928797) (lf 3441021)) (node (lf 30238650327047) (lf 35737953542169) (lf 7584161873) (lf 15369224222)) (node (lf 35736342749213) (lf 9298010295745849426076) (lf 16980599003) (lf 136351925076026)) (node (lf 7046832169) (lf 7852433491) (lf 3440955) (lf 7046832169))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 123709823844512) (lf 9664544784)) (node (lf 32437539397643) (lf 1116998273120764072) (lf 9224480056519836844210) (lf 14631067738)) (node (lf 53330676293657) (lf 106115221553312) (lf 139104664527037) (lf 16107044931)) (node (lf 102816082665643) (lf 188022394642454) (lf 3211601) (lf 102816082665643))) (node (node (lf 792721505079361672) (lf 3825639475) (lf 2023657) (lf 868376)) (node (lf 120409073885339) (lf 846779546229620890) (lf 139104664576213) (lf 11677646894)) (node (lf 417827) (lf 14631403658) (lf 3547567) (lf 14630600794)) (node (lf 1433647) (lf 1794139) (lf 3408225) (lf 1433647))) (node (node (lf 14161240211) (lf 1396146674501828630) (lf 68727060930667) (lf 10469851164)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 2023607) (lf 12214640694)) (node (lf 1026919682631073954) (lf 50033618231379) (lf 3178789) (lf 16643981413)) (node (lf 35737416622125) (lf 68725718605853) (lf 3539315) (lf 35737416622125)))) (node (node (node (lf 1335443) (lf 132504104607913) (lf 139103053717661) (lf 9663873040)) (node (lf 100615985488019) (lf 66524816023577) (lf 16175169768) (lf 136350046027806)) (node (lf 53328528793625) (lf 1441187618913452064) (lf 16846119099) (lf 119859653066816)) (node (lf 12416524455) (lf 7852433429) (lf 3375425) (lf 12416524455))) (node (node (lf 1269899) (lf 102816485367955) (lf 1859683) (lf 10469212184)) (node (lf 32437673615371) (lf 32439015923739) (lf 2007157) (lf 1335402)) (node (lf 123705863954589) (lf 11953940565911115726914) (lf 1139548160517701820) (lf 14630469718)) (node (lf 3020251149) (lf 48934106603545) (lf 3408215) (lf 3020251149))) (node (node (lf 3422724115) (lf 12416622771) (lf 2023591) (lf 16912449560)) (node (lf 120407194820747) (lf 9224218816401005428890) (lf 136905641074869) (lf 15369355310)) (node (lf 1466531) (lf 7315496973) (lf 3277077) (lf 138553095848026)) (node (lf 3288719375) (lf 190221619183642) (lf 3539297) (lf 3288719375))) (node (node (lf 10182981059645284720658) (lf 135802102669463) (lf 139104396091565) (lf 138548935098396)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 10846892702916925472774) (lf 102157552558725185994768402) (lf 3326245) (lf 16107044970)) (node (lf 35737416572945) (lf 68725987057693) (lf 3252619) (lf 35737416572945)))) (node (node (node (lf 1543626759) (lf 8855234388183685070992) (lf 9298167940976811278492) (lf 95667175669776)) (node (lf 100066162565266) (lf 136902151184567) (lf 1990771) (lf 12214255651)) (node (lf 18143888220177) (lf 106115557171377) (lf 1711436585663037532) (lf 131954281152576)) (node (lf 12416524425) (lf 14832836821) (lf 3522881) (lf 12416524425))) (node (node (lf 918828892453707914) (lf 133602945163411) (lf 860261) (lf 12214255640)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 68727597867093) (lf 16643981347)) (node (lf 106113677893777) (lf 15302557900) (lf 3162371) (lf 868438)) (node (lf 12684992683) (lf 66526426882121) (lf 3359067) (lf 12684992683))) (node (node (lf 5570256915) (lf 12685090997) (lf 16712081641) (lf 100066027552796)) (node (lf 8043618171440365453450) (lf 35738222026797) (lf 9150688575524852891828) (lf 136351119769646)) (node (lf 1417379) (lf 15906611405) (lf 3522841) (lf 133055940280416)) (node (lf 97318524510375) (lf 1126020867820241050) (lf 3211625) (lf 97318524510375))) (node (node (lf 116560313360530) (lf 1107986675685179542) (lf 1135037413527748780) (lf 100066161770526)) (node (lf 1288047087694561294) (lf 106115557138589) (lf 136905775456441) (lf 12482797626)) (node (lf 12282355879) (lf 133605361344659) (lf 3309875) (lf 133057014022256)) (node (lf 97318524526737) (lf 139103322218715) (lf 3449251) (lf 97318524526737)))) (node (node (node (lf 40133852274697) (lf 32439284424723) (lf 1585320401323098144) (lf 9664380944)) (node (lf 84628054252200188107210760) (lf 864792845495992488) (lf 1666395641519685682) (lf 12886237248)) (node (lf 53328528777233) (lf 869298094524989600) (lf 139105067245805) (lf 704579)) (node (lf 58827831877675) (lf 16443416725) (lf 3227973) (lf 58827831877675))) (node (node (lf 25840603750407) (lf 8929043885775664726162) (lf 1908965) (lf 704536)) (node (lf 120407194837147) (lf 138001394393243) (lf 112434676557187076642734132) (lf 100067235512366)) (node (lf 864779649745649808) (lf 7047028745) (lf 3326211) (lf 16912449622)) (node (lf 11879686285) (lf 136904298930389) (lf 3539291) (lf 11879686285))) (node (node (lf 10403111059) (lf 16443220149) (lf 1117024664621449384) (lf 10469687324)) (node (lf 51131384569877) (lf 68723839311925) (lf 2040055) (lf 12214362166)) (node (lf 1876137) (lf 53331750363153) (lf 3408159) (lf 1876074)) (node (lf 11812593834) (lf 68725987057755) (lf 3359091) (lf 11812593834))) (node (node (lf 47830836387863) (lf 35737953558553) (lf 1974385) (lf 10603905054)) (node (lf 10671571094) (lf 139101174472861) (lf 1121531563521802424) (lf 12483076154)) (node (lf 3825541159) (lf 133055538421906) (lf 3506487) (lf 138554706460786)) (node (lf 132503030849705) (lf 139103053766861) (lf 3219847) (lf 132503030849705))))) (node (node (node (node (lf 9518817198302440800262) (lf 132504104607917) (lf 139103322218701) (lf 3506557)) (node (lf 47830836371463) (lf 66524816023605) (lf 7584161841) (lf 10604068894)) (node (lf 53328528793629) (lf 1581121) (lf 16980598971) (lf 138550948364346)) (node (lf 7046897705) (lf 5973385237) (lf 3506491) (lf 7046897705))) (node (node (lf 10403029131) (lf 102816619602099) (lf 15101296800) (lf 131951059927056)) (node (lf 50031738724379) (lf 1531963) (lf 9224480056519836713138) (lf 15033720928)) (node (lf 53330676293649) (lf 680003) (lf 1139548161054703836) (lf 16241279043)) (node (lf 102816082649227) (lf 188022327492630) (lf 3162451) (lf 102816082649227))) (node (node (lf 96767761850508) (lf 7852171315) (lf 16577798311) (lf 16107044888)) (node (lf 102815008776339) (lf 1126003273486450858) (lf 139104664576181) (lf 119858445107246)) (node (lf 811043) (lf 1679437) (lf 3244303) (lf 131956025983066)) (node (lf 3288719403) (lf 190221686366290) (lf 3440993) (lf 3288719403))) (node (node (lf 14161436819) (lf 1396146674501730326) (lf 68726792478797) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 2039929) (lf 15369420854)) (node (lf 1368103) (lf 63227757764691) (lf 3195173) (lf 16644874360)) (node (lf 35737416622121) (lf 68725987057749) (lf 3178869) (lf 35737416622121)))) (node (node (node (lf 10872832138) (lf 132503030800529) (lf 139103053652125) (lf 85771570872336)) (node (lf 10604437650) (lf 106115288719541) (lf 132506990739632) (lf 138549069316126)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 1135045111048782010) (lf 123158187999296)) (node (lf 15637749927) (lf 14564368595) (lf 3408193) (lf 15637749927))) (node (node (lf 1400971) (lf 133603213615283) (lf 13060772240729089523746) (lf 10603446296)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 68727597867123) (lf 16107044899)) (node (lf 106113677910161) (lf 1745101) (lf 1139544861982818492) (lf 15033172054)) (node (lf 4094042157) (lf 53332287348809) (lf 3424599) (lf 4094042157))) (node (node (lf 5570207763) (lf 12685058227) (lf 135255501324454) (lf 86871887822876)) (node (lf 120409073901723) (lf 1126002723126591642) (lf 139104664330421) (lf 11677810734)) (node (lf 1859747) (lf 1810637) (lf 3375385) (lf 15369764960)) (node (lf 3154468903) (lf 121510733439131) (lf 3162467) (lf 3154468903))) (node (node (lf 10182981059645553156114) (lf 100617327796375) (lf 132507057627309) (lf 10603487262)) (node (lf 1302559) (lf 103916399599773) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 100617059377319) (lf 102158438002440724053245970) (lf 3162407) (lf 16241279082)) (node (lf 62126769446953) (lf 105181121517887267174711324) (lf 3375481) (lf 62126769446953)))) (node (node (node (lf 2617368583) (lf 8855301943827363070096) (lf 9298154428528259072156) (lf 100065222246416)) (node (lf 48932092846101) (lf 136901614297257) (lf 64329148424243) (lf 12215148598)) (node (lf 35736342732825) (lf 106115557171361) (lf 1711436585663037500) (lf 133053792796736)) (node (lf 15637881001) (lf 16443449557) (lf 3547567) (lf 15637881001))) (node (node (lf 17043571204107) (lf 133603213598867) (lf 893029) (lf 12482723864)) (node (lf 87421711769747) (lf 103916399648939) (lf 68727597867061) (lf 16644333688)) (node (lf 123705863938193) (lf 7047094345) (lf 3187075) (lf 16107044950)) (node (lf 11611234445) (lf 48934106505241) (lf 3391835) (lf 11611234445))) (node (node (lf 10134659219) (lf 12416622741) (lf 16175145129) (lf 102265050841116)) (node (lf 1286173) (lf 35738222026781) (lf 9298262528114529304756) (lf 138550143057966)) (node (lf 1482915) (lf 14832738445) (lf 3244315) (lf 136354475212896)) (node (lf 96768768688294) (lf 1810525) (lf 3309929) (lf 96768768688294))) (node (node (lf 1237015) (lf 1107986125593821334) (lf 925803) (lf 102265185058846)) (node (lf 87971601793174) (lf 139101174472885) (lf 136905641238745) (lf 12482953274)) (node (lf 819750800968704162) (lf 133055538430163) (lf 3359031) (lf 136355548954736)) (node (lf 132503030849709) (lf 123709890977949) (lf 3506553) (lf 132503030849709)))) (node (node (node (lf 1138699) (lf 63225878470707) (lf 1585320401323032608) (lf 119856431841296)) (node (lf 1269787) (lf 1116998273120780468) (lf 1666395090623021106) (lf 704547)) (node (lf 53330676293661) (lf 106115490054320) (lf 139105067180253) (lf 14630469699)) (node (lf 32438747488267) (lf 9003002018649834406036) (lf 3260741) (lf 32438747488267))) (node (node (lf 9961448974183116652550) (lf 8929061900174174208146) (lf 1941733) (lf 14630469656)) (node (lf 102814874558611) (lf 102816351084699) (lf 139104933028083) (lf 102266258800686)) (node (lf 1008894837821505680) (lf 1794253) (lf 3350935) (lf 123159932829786)) (node (lf 15906250925) (lf 136354476007636) (lf 3244381) (lf 15906250925))) (node (node (lf 12013723795) (lf 9002857885867424759956) (lf 7315742763) (lf 119857237147676)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 16712130743) (lf 12214517814)) (node (lf 1482925) (lf 62128917192721) (lf 3440927) (lf 16107044965)) (node (lf 11812593830) (lf 53332555816989) (lf 3391859) (lf 11812593830))) (node (node (lf 47830433718279) (lf 66524816023607) (lf 7584194665) (lf 119857371365406)) (node (lf 1318945) (lf 139100905971869) (lf 1121531562716496056) (lf 12483117114)) (node (lf 7046766631) (lf 1744981) (lf 3522871) (lf 138555109113976)) (node (lf 106114751783057) (lf 121510733389981) (lf 3375485) (lf 106114751783057))))) (node (node (node (node (lf 1204363) (lf 132503030833297) (lf 123709890863261) (lf 3539325)) (node (lf 47832447049751) (lf 35737953443865) (lf 7583965233) (lf 131951999451166)) (node (lf 18144022437905) (lf 11806208974138999439392) (lf 16846315739) (lf 12885450816)) (node (lf 7046766601) (lf 7852499029) (lf 3522875) (lf 7046766601))) (node (node (lf 1155211) (lf 100617462112403) (lf 15101264032) (lf 133050571571216)) (node (lf 32437673615379) (lf 33539064487963) (lf 9076897096180008894642) (lf 1876131)) (node (lf 88521357631633) (lf 811075) (lf 1139548161054703804) (lf 16643981379)) (node (lf 783720904639398026) (lf 1777753) (lf 3342675) (lf 783720904639398026))) (node (node (lf 1204243) (lf 3825639445) (lf 1908903) (lf 16241279000)) (node (lf 120407194820755) (lf 1126003273486450842) (lf 139104933028053) (lf 123156980039726)) (node (lf 1368227) (lf 6241787981) (lf 3522833) (lf 133055537627226)) (node (lf 26941189316623) (lf 1558296054712647706) (lf 3490145) (lf 26941189316623))) (node (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 110016382146554406048989228) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 66528305946681) (lf 12214681654)) (node (lf 30239724216359) (lf 63228026216531) (lf 3260709) (lf 16912449637)) (node (lf 35737416622097) (lf 68725987057741) (lf 3309941) (lf 35737416622097)))) (node (node (node (lf 1006706695) (lf 132504104607889) (lf 8265136760400524181660) (lf 86871082516496)) (node (lf 12215050386) (lf 136901614297269) (lf 16175169712) (lf 11677319203)) (node (lf 53328528793617) (lf 1441187618644951072) (lf 2072701) (lf 15369502784)) (node (lf 12416589993) (lf 14832804051) (lf 3440961) (lf 12416589993))) (node (node (lf 112710479126669) (lf 102816619585683) (lf 133056209641634) (lf 1335320)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 66528306159701) (lf 16107462768)) (node (lf 123705863954577) (lf 1876173) (lf 2056439) (lf 827478)) (node (lf 3288702989) (lf 66526963769431) (lf 3490135) (lf 3288702989))) (node (node (lf 5570224147) (lf 12148170901) (lf 1908841) (lf 10940022812)) (node (lf 120409073868947) (lf 1548349) (lf 9298276040563618513108) (lf 131953073193006)) (node (lf 10773348927599370633250) (lf 1941709) (lf 3424537) (lf 15033253984)) (node (lf 3154468879) (lf 16846135515) (lf 3342691) (lf 3154468879))) (node (node (lf 99516339626131) (lf 1107986675685277862) (lf 1135039063399366860) (lf 10940039198)) (node (lf 1288047087694594070) (lf 139100906021037) (lf 1693419987324829752) (lf 138550679928886)) (node (lf 11745435815) (lf 102158438020455122562727954) (lf 3309863) (lf 16643981418)) (node (lf 62126769446929) (lf 123709890978005) (lf 3408249) (lf 62126769446929)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 1843297) (lf 102264245534736)) (node (lf 84628054144109948558278664) (lf 136902151184565) (lf 1666395641519816786) (lf 12482723875)) (node (lf 53328528777241) (lf 106115557105825) (lf 1711436585662906428) (lf 136352327729216)) (node (lf 1400875) (lf 14564368533) (lf 3178821) (lf 1400875))) (node (node (lf 17043571204103) (lf 6863008549520194945170) (lf 958565) (lf 12885426200)) (node (lf 87421711769739) (lf 138001394393267) (lf 112434528969722038816768052) (lf 16912449571)) (node (lf 123708011454621) (lf 5436416009) (lf 3227907) (lf 16241279062)) (node (lf 15906218155) (lf 66526426882073) (lf 3440987) (lf 15906218155))) (node (node (lf 12013707411) (lf 16443187381) (lf 16712016041) (lf 105563585773596)) (node (lf 33537319477275) (lf 68723839311931) (lf 9298276040562678857908) (lf 102266795671606)) (node (lf 1417385) (lf 15906480269) (lf 3522845) (lf 138553498501216)) (node (lf 96768768688294) (lf 53332555817045) (lf 3309933) (lf 96768768688294))) (node (node (lf 17044108140563) (lf 1515577) (lf 925743) (lf 105563719991326)) (node (lf 10738720922) (lf 106115557073053) (lf 1121531563521933528) (lf 119859250413626)) (node (lf 1384489) (lf 119860996235410) (lf 3408183) (lf 138554572243056)) (node (lf 106114751783081) (lf 139103053766869) (lf 3539321) (lf 106114751783081)))) (node (node (node (lf 1812062219) (lf 63225610002451) (lf 1585320401054597152) (lf 123154966773776)) (node (lf 32437673631771) (lf 1116994424628740264) (lf 138005152948451) (lf 1335382)) (node (lf 35736342700049) (lf 106115490054304) (lf 139105067180221) (lf 15033172035)) (node (lf 58827831894059) (lf 188022394642514) (lf 3293509) (lf 58827831894059))) (node (node (lf 44533509398537) (lf 8929061901273685835922) (lf 2007269) (lf 15033171992)) (node (lf 120407060603027) (lf 138001260109995) (lf 136905641320661) (lf 105564793733166)) (node (lf 1008911880453062800) (lf 1679499) (lf 3449251) (lf 14630559834)) (node (lf 12684992653) (lf 15034163412) (lf 3318163) (lf 12684992653))) (node (node (lf 14161207443) (lf 1499191) (lf 7181459499) (lf 123155772080156)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 2023667) (lf 119858981978166)) (node (lf 1876141) (lf 12396716473473078755400) (lf 3490079) (lf 16108003440)) (node (lf 11745444006) (lf 68725718605909) (lf 3424627) (lf 11745444006))) (node (node (lf 47832447000599) (lf 66524279136297) (lf 7584194641) (lf 123155906297886)) (node (lf 18144022470681) (lf 139100905906333) (lf 1121530463204868280) (lf 131953878499386)) (node (lf 3825606697) (lf 5973385299) (lf 3359035) (lf 3825606697)) (node (lf 132504104607919) (lf 139103053766813) (lf 3391869) (lf 132504104607919))))) (node (node (node (node (lf 1335435) (lf 106114751733905) (lf 139103322218653) (lf 3383707)) (node (lf 47832446984199) (lf 66524816023593) (lf 132507057856689) (lf 133051511095326)) (node (lf 35736342749209) (lf 1441187618913452080) (lf 16846315707) (lf 12885606464)) (node (lf 11879653543) (lf 6241820693) (lf 3350935) (lf 11879653543))) (node (node (lf 11476885643) (lf 133602945179827) (lf 123709823844512) (lf 136349106503696)) (node (lf 50029859659795) (lf 33539064422427) (lf 9224480055968940048562) (lf 868387)) (node (lf 106113677910173) (lf 598083) (lf 1139548161054572732) (lf 16912449603)) (node (lf 837764100167843978) (lf 53332287348821) (lf 3359063) (lf 837764100167843978))) (node (node (lf 1812111379) (lf 4094074901) (lf 1859751) (lf 16643981336)) (node (lf 102815008776331) (lf 1126003273486385306) (lf 139104933028021) (lf 11677769774)) (node (lf 1400995) (lf 7315628109) (lf 3178773) (lf 136354072559706)) (node (lf 3288719399) (lf 190221686366234) (lf 3514795) (lf 3288719399))) (node (node (lf 1220629) (lf 101717107859607) (lf 139104396091597) (lf 136349911810076)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 30239724199943) (lf 50033618214931) (lf 3309861) (lf 16913309820)) (node (lf 35737416605713) (lf 53332555702301) (lf 3342709) (lf 35737416605713)))) (node (node (node (lf 2617319431) (lf 7084346957107568115856) (lf 9298167940976811344028) (lf 10939924496)) (node (lf 12215107735) (lf 106115288719529) (lf 16175136944) (lf 11678277678)) (node (lf 53330676293663) (lf 11806208974138999439392) (lf 68727329235005) (lf 12885770304)) (node (lf 15637815465) (lf 16443416787) (lf 3506497) (lf 15637815465))) (node (node (lf 918828891648401546) (lf 133603213631667) (lf 827491) (lf 11677319192)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 68727329415253) (lf 16241680498)) (node (lf 123708011454623) (lf 1876181) (lf 2048246) (lf 1876054)) (node (lf 11879686315) (lf 53332287348761) (lf 3539287) (lf 11879686315))) (node (node (lf 3422773267) (lf 16443154611) (lf 13282160193960214593576) (lf 95667980976156)) (node (lf 120409073868939) (lf 35738222026805) (lf 9298276040563618513076) (lf 133052584837166)) (node (lf 1384611) (lf 1679501) (lf 3490073) (lf 131956428636256)) (node (lf 3154436111) (lf 14832853147) (lf 3178857) (lf 3154436111))) (node (node (lf 117108525670547) (lf 1107986675685277846) (lf 1080994217999302828) (lf 95668115193886)) (node (lf 1288047087694594062) (lf 139100906021021) (lf 136905775554745) (lf 105565599039546)) (node (lf 12282306727) (lf 120410819158163) (lf 3162419) (lf 16912449642)) (node (lf 106114751783085) (lf 123709890977997) (lf 3424633) (lf 106114751783085)))) (node (node (node (lf 13745036271623) (lf 32439284441139) (lf 53332555800657) (lf 105562780467216)) (node (lf 84628054252200188107210772) (lf 136902151184553) (lf 1666395641519816754) (lf 12483584058)) (node (lf 35736342732817) (lf 106115288670369) (lf 1711436585126035516) (lf 138551351017536)) (node (lf 32438747504683) (lf 16443482325) (lf 3195205) (lf 32438747504683))) (node (node (lf 25840603766799) (lf 8929061901273753084066) (lf 1876195) (lf 548888)) (node (lf 102815008792731) (lf 138001394393259) (lf 112434676543674628493180980) (lf 16912769148)) (node (lf 123708011454609) (lf 7047159881) (lf 3293443) (lf 16643981398)) (node (lf 12685025453) (lf 66526963769369) (lf 3490139) (lf 12685025453))) (node (node (lf 14161191059) (lf 12685058197) (lf 136905372803241) (lf 10469531676)) (node (lf 51129237069845) (lf 68723570860061) (lf 16712130803) (lf 105565330604086)) (node (lf 1482921) (lf 62128917192777) (lf 3359007) (lf 868453)) (node (lf 96768768688294) (lf 53332555817037) (lf 3285391) (lf 96768768688294))) (node (node (lf 30238650343447) (lf 35737953558569) (lf 876591) (lf 10603749406)) (node (lf 10738720918) (lf 139101174472877) (lf 1121531563521933496) (lf 123157785346106)) (node (lf 3288670247) (lf 133055135768722) (lf 3424567) (lf 136355683172466)) (node (lf 97318524493969) (lf 121510733455517) (lf 3187075) (lf 97318524493969)))) (node (node (node (lf 2885804043) (lf 92487031301390908245950482) (lf 15101296856) (lf 15369109520)) (node (lf 50029859676187) (lf 1116998273120780456) (lf 138005018599603) (lf 14630469667)) (node (lf 53328528744465) (lf 106115489988768) (lf 139104664527069) (lf 868419)) (node (lf 58827831861259) (lf 1540279456911474710) (lf 3342661) (lf 58827831861259))) (node (node (lf 82209907429036952849072136) (lf 1482805) (lf 1908963) (lf 1875992)) (node (lf 102814874558603) (lf 138001260044443) (lf 136905641320629) (lf 11677491246)) (node (lf 319523) (lf 1794187) (lf 3514795) (lf 15369715802)) (node (lf 15906349229) (lf 16644776148) (lf 3375457) (lf 15906349229))) (node (node (lf 12013756563) (lf 1396146674501828646) (lf 1941613) (lf 15369207836)) (node (lf 121508719763613) (lf 106115557187765) (lf 16577880247) (lf 123157516910646)) (node (lf 1876149) (lf 1728595) (lf 3522847) (lf 16242221170)) (node (lf 1450033) (lf 68725718605901) (lf 3506547) (lf 1450033))) (node (node (lf 30238650327059) (lf 66524279136281) (lf 7584194609) (lf 10604027934)) (node (lf 18144022470673) (lf 7084401006900703232156) (lf 16980599027) (lf 133053390143546)) (node (lf 3288670217) (lf 6241820755) (lf 3391803) (lf 3288670217)) (node (lf 132503030849681) (lf 139103322218709) (lf 3416479) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16242abc6070aad 0x16223bfc0ed0efb 0x1df418547818c0e 0x1d3c1db86428f07) (w 0x2b407647858ee6 0x16462a085908f0f 0x14fc2c74789861a 0x17ba3c5c55d061a)) (q (w 0x1e3e2c6878d8be2 0x1bda3c8c30d09d2 0x17c42e14793815a 0x10743cbc5ef0f2b) (w 0x155c2df479989d6 0x1e7630385ea8f37 0x15f23cfc28909d5 0x1e742b9457d8c0e))) (q (q (w 0x1e861db86388f3b 0x1902137c27504dd 0x14fc2f947a38512 0x157e2a0855e8f4b) (w 0x198a3d3c3b50c79 0x1e1a3d4c74307b6 0x1eb608787ab810a 0x10723d7c2d30cc5)) (q (w 0x3ba3d8c35b023e 0x42c30e47b3815a 0x11cc37e47b5821e 0x1ee609680f68f6f) (w 0x15842b7c5f70add 0x97a10fc14d043e 0xb5418347bb84f6 0x1efe12a84d48f7b)))) (q (q (q (w 0x1f06084807701e1 0x1f0e0d881b50a49 0x3da3e2c57d0b11 0x156c07847c7825e) (w 0x1c2c1f887168f93 0x5c422547cb8e12 0x1b5c26d84510f9b 0x1f3e38a87110d7a)) (q (w 0x1f46185877d01e1 0x1f4e2fe85ff0b81 0x1f5617785030589 0x17123ebc69d0015) (w 0x1f6e2c787d98b8e 0x82419047dd8836 0x1f8629e85768fbf 0x17fc2c547e384c6))) (q (q (w 0x1f9e18587e58bfa 0x16fc2d8c6070b61 0x1fae29f85828fd3 0x15642bfc5ff0afd) (w 0x1fae3f585b68fdb 0x17ea350c6a10015 0x1f7418547ef8b62 0x1fc635b800a8fbb)) (q (w 0x2a34cc6990015 0x1a5c00546a38d46 0x15242eb85648d2f 0xcc2034c069029a) (w 0xc2a2b2c40307fe 0x1a9400547f38fb6 0x181c2b946a58662 0x1e963d284ea8ae7))))) (q (q (q (q (w 0x16223fac78f09d5 0x1fe613187f78ae6 0x98c3fdc53f0af1 0x17c42d547fd8aba) (w 0xe84400c55b0fff 0x201630385a69007 0x1f842ad48078bd6 0x1a4e349800a9013)) (q (w 0xc7a3d2c7a50b59 0x9ec39b480b83de 0x9ca406c7070db6 0xfe4198480f82e2) (w 0x1b6c1d686ea9023 0x20142df48138dbe 0x17f62ff85fc902b 0x169a29fc53f0ab9))) (q (q (w 0x1d4a2aec30b0f02 0x1e0636f870b04f6 0x58240bc1ef02c1 0xca234ec72f0d3a) (w 0x10f429248198b2a 0x1adc0b0481b8876 0x11d422746b78ece 0x53429d8568903b)) (q (w 0x15a60d181dc8a77 0xe8240fc4df0a5d 0x1741e845a78b4e 0x208e281852e9043) (w 0xb1240bc1f5102d 0x31c07c482585ca 0x20a60fe831a904f 0x20ae32084770c5d)))) (q (q (q (w 0x994156857f0ae9 0x20be280852e905b 0x16a4418c5ff0b65 0x1cca41ac3c51067) (w 0x17c43e4483788a2 0x80c18f45778aee 0x9b241cc2f70f93 0x9b241dc1450292)) (q (w 0x200c078483d8496 0x5c441e8816907f 0x11cc34148179076 0x5c40ee483b8d0a) (w 0x19a2420c02b107b 0x1bfa421c2d505a6 0x1c4a422c66505a6 0x1424283870906ca))) (q (q (w 0x193c16e86d2908f 0x198416e876e9093 0x1e2e3c580f09097 0x1cea347c68f0015) (w 0x762426c65d013e 0x10f427b484f8346 0x11dc36648518872 0x11cc36548538ed2)) (q (w 0x1b42429c85308ea 0x1d3242ac6c1075a 0x2166362885788ee 0x19743aa83e10e75) (w 0xb5c0ce82ae90b7 0xa7c0ab829a90bb 0x5540ad829c8537 0x217e0f2830c853f)))))) (q (q (q (q (q (w 0x17622eec5f10bb9 0x1f9418445d98c0e 0x1452431c51510c3 0x17fc2ba48658fca) (w 0x21a6128830090cf 0x17bc28a853d0c01 0x17be21d84708a7b 0xb12435c4dd0e69)) (q (w 0xab2436c24904a2 0x18e2437c3090f8a 0x17dc29848718242 0x534001856110e7) (w 0x21de25684ea90eb 0x1a2243cc3b709d5 0x17fc2ed487b8956 0x21f626c87368bb7))) (q (q (w 0x21fe43587390956 0x22063a9827f0c79 0x220e3b6827b0e1d 0x18e243dc87b0d15) (w 0x135c39a488584f2 0x14cc2988002910f 0x31441080f88a63 0x12ac24c45338a5a)) (q (w 0x22263ce84ec9043 0x6bc0d3488b84c6 0x223e0ee81db111b 0x223c0a2814703b9) (w 0x9e413d8646911f 0x224e3e282ae9123 0x676380819d0da1 0x225635c827b0d79)))) (q (q (q (w 0x161244bc0cb07a1 0x12ac28a45418a82 0x21e613f88788b0b 0x77244cc27b0619) (w 0x149a44dc163032a 0x18e244ec4a9059a 0x9ec33a489f84fe 0x228e26d86da9143)) (q (w 0x1342408c3f51021 0x1fdc13048a58726 0x149a454c309114f 0xf42455c3d30952) (w 0x6dc0ec48ad819a 0x61c0ec48af8362 0x223c01381dc9163 0x22d610d82ac9167))) (q (q (w 0x122245bc38f06ed 0x77c24748b988be 0x22f61cb85289177 0x149a2d1c5f70b45) (w 0x58c13148bf85ca 0x230e13f87149183 0x19521f7c3ef0661 0xe4419848c585ae)) (q (w 0x23260948422918f 0xa82433c8670b65 0x95426948cb82aa 0xfba466c4f509f6) (w 0x142429743ef87da 0x23461da84ea919f 0x18b400548d38956 0xc84128831e8c5b))))) (q (q (q (q (w 0xc439859491ab 0x86443a45958652 0x53c0054217842e 0xc740c6829c829f) (w 0xefc2124219863e 0x1643e348738656 0xa3c18e48d781ea 0x236e1c9852291b3)) (q (w 0x237639480a30cb1 0x106246fc12d01e9 0xcac20847f38fe6 0xd6c20e440f881e) (w 0x8bc26f82728823 0x238e1f8852691c3 0x239635c80370c25 0xf42473c79b0831))) (q (q (w 0x1e407648e98696 0x17fe2ff855891d7 0x86c1e2886704c1 0x1fb4157486786ca) (w 0x23be04e88eb11db 0xc222bbc57704c1 0x1fd418448f185ba 0x11c61a884708feb)) (q (w 0x122a479c0cb0589 0x114424748f58412 0xe8440a841c91ef 0x16ce2ff85b291f3) (w 0x17fe05683c70f0e 0x123a47dc4d909ed 0x23fe0ef88fd889a 0xa24186890189da)))) (q (q (q (w 0x24161dc83309207 0x123c24481bb08e1 0x241e235833088e3 0x242612782590585) (w 0x3b2485c79b0839 0xebc401490d813a 0x14ba487c8eb00f2 0x3fc31449118a0e)) (q (w 0x13fc29149138c12 0x245e1ec83c6922b 0x1062458c8b103b9 0x177a3f4c3c50fd2) (w 0x24662db84950b8e 0x16b248dc0b901e9 0x247613087fb8ff6 0x3b4404c80904c1))) (q (q (w 0x248603e862e923f 0x16ae2d587950831 0xe7c3cac80101e1 0x242e48580ec9247) (w 0x2496042880301d9 0x249e0b784530895 0x24a6308811f0c5d 0x169a495c2f90639)) (q (w 0x1e431745a78c0e 0x167e2cf83288c0f 0x24b635e81210c5d 0x18ba497c3b50c5d) (w 0x1f9428b493190f2 0x1ae413f862e8fcb 0x24d61d7862e9267 0x23c22d6c5c70b59))))))) (q (q (q (q (q (q (w 0x15ea49bc5c90b22 0xb5c156457b8b26 0x171c30185169273 0x82418d45c58b8a) (w 0x24f61d2841e9277 0x26c06a80e50c9d 0x3b206ac0fb059a 0xd4420f493f810a)) (q (w 0x250e497839c9283 0x12dc2ce85bd0bc9 0x1ffc1cf44b78652 0x112c0c484fa928b) (w 0x5bc225494788aa 0xca24a5c4551293 0x114427a45998b32 0x245625d8914929b))) (q (q (w 0x139a2cec59d0651 0x2254184494f8f2e 0x254618586bc912b 0x9822dbc5c70b6d) (w 0x225435e4953810a 0x24de49b8418912b 0x106448b80d50a29 0xf642e185b50c02)) (q (w 0x245e3c7830881ab 0xb3418d495589da 0x108c1c8842492af 0x256e17182c492b3) (w 0x139a490c9210d71 0x1374297495d889a 0x2586228848892bf 0x5ca11dc1490475)))) (q (q (q (w 0x10f42664173828a 0x134621e84d0899b 0x10b2269c43d09a5 0x52411c442d8296) (w 0x69e0a381a68473 0x8f20d2c1470349 0x10f4267423d8292 0x8de0a48236899f)) (q (w 0x1efa11ac1490469 0x10f426a47bf887a 0x11be21d846e89ab 0x11b222cc43908b1) (w 0x10f4452446d8876 0x22360a3888c914b 0x113a4a6c4d91299 0x10d425c444f8862))) (q (q (w 0x12d621a84b48973 0x1192110c1410441 0xc8c1b644338866 0xda6191836886db) (w 0x5a21b5c32306d5 0x50c2154169827e 0x1196218881c8857 0x252a40ec50111c5)) (q (w 0x137c48848e389b6 0x227e44f87369223 0x87a4a3c4d9128d 0xc4440b421f8282) (w 0x14de29b8002902f 0xa29cc5390005 0x15840a640038a6a 0x15862b1814c8a6b))))) (q (q (q (q (w 0xca20a6c5670299 0x166c19445638b2e 0x15362f8854c8653 0x15122a7c5c70a9d) (w 0x164c2a845458b26 0x15562c985548aa3 0x15aa2b3c5f70b95 0x17e42b0456b8bee)) (q (w 0x158e2fc85628ac3 0x1662001c5e90005 0x175c19445938bd2 0x14de2de85368653) (w 0x14e22cbc5bd0b39 0x51400545398b0e 0x54e0a9800a828b 0x2a0a5c14b0015))) (q (q (w 0x5240054147828e 0x5460a8800a8293 0x2a2c3c66d0015 0x1ab400545998d5e) (w 0x1676326800a8b37 0x2a2dec6b30015 0x183c00545c78d52 0x1e00381608017)) (q (w 0x10aa004c00902c1 0x10b20b0c42f064a 0x138440b442b886e 0x172e07e88ee885b) (w 0xab22ebc109121d 0x28c49c45e98afe 0x17de27f852e8be3 0x5222fcc5050a5d)))) (q (q (q (w 0x2b4475460f800e 0x3ec094862f0cde 0x19b616983088c9b 0x692354c0270349) (w 0x1ab616582c50362 0x15c2357c5910615 0x201c1cf45718a6e 0x17a42ac46b389d6)) (q (w 0x205e04f893e8bd3 0x129e250838f094d 0x122424781bb0bdd 0x149c0df846e91df) (w 0x24e605b82c4921f 0xf1a16dc2db0a75 0xf8405185170fde 0x1e42ff494b85ae))) (q (q (w 0x193c337862f07c2 0x258e07d8135025e 0x25424b2c2f5063d 0x123407d896303be) (w 0x16e43668591084a 0x252c1e3845f08c2 0x193c16b80a30d82 0x1b4c36583d30802)) (q (w 0xa244aa4967883e 0x11344b186bd05aa 0x214c21188ef01f6 0x2414360862f0da2) (w 0xcc44b383a50722 0x1aec27f86d30d92 0x257c28286c30a0e 0x259e3f2830a92ab)))))) (q (q (q (q (q (w 0x108a4b4c32b077d 0x25b6202896b8266 0x25be186878f09d9 0x123424481df089a) (w 0x1c004868e92e3 0x193c04f88ea92e7 0x25d607d81350c5e 0x15044bbc45b055d)) (q (w 0xf4c4a583c70b72 0x101432782d70146 0x13fc36986cb12aa 0x25e64af85070d76) (w 0x12342dc81df0d5d 0xefc20f46af88be 0x2554195897912f7 0x25e6228847092ab))) (q (q (w 0x1b24211897d90a6 0x9be10a826e92ff 0x123c22f81df12cd 0x1b324b3c4510912) (w 0xf844a5896708c2 0xa1410f498185aa 0x6641b382790502 0xabc15683c90612)) (q (w 0x2b42bf88310b12 0x193433785590aae 0xb544c0864f0252 0x1b0431789630d7a) (w 0x1aec4aa897f01f6 0x257c27f85070da6 0xd9e36584910d8e 0x25162ad83b51289)))) (q (q (q (w 0x255a4aac2e50a51 0x14144af495784ea 0xd9e1b386c312c7 0xe7a4bfc7ef0789) (w 0xed403c83c51066 0x1f4359498186ca 0x260e26c852e8d67 0x1b2414a829712e5)) (q (w 0x261e2d983c4930b 0x19bc317809f11d6 0x14524c4c0fb025e 0x25fe16b80a312fe) (w 0x14442fd88051285 0x12ac1b286cb08c2 0x1b341b386cf0da2 0xfb436183d30d82))) (q (q (w 0x1b2419883ff0da6 0x17ac2d883c28d9b 0x250c49784e69287 0x1b041b288ef089a) (w 0x12ac1f686c307a6 0x1b4c1b386cf0da2 0x1b34364833107fe 0xfb44a6885287db)) (q (w 0x1b241988391072e 0xffe3be830887db 0x247a1c7c38f0a4d 0x1f9c28a46cd8436) (w 0x1f9e25583e105ba 0x1f9a497c2ef0a4d 0x1e44a24943822e 0x19bc1b28975128b))))) (q (q (q (q (w 0xe7a4bac62f025e 0xfb420f498b80fa 0x1ace13f86b2931b 0xcc24c7c4e10d71) (w 0x13aa4c8c6c912b2 0x12ac1f082dd0a7a 0x19bc03c839e8a7b 0x22742754993900a)) (q (w 0x20142c885eb0612 0x1384297489d8b5e 0x10cc2cb85d4932b 0x15842e8844e8867) (w 0x23c41f088648ac3 0x1acc4c7852e8bab 0x22741ce48658956 0x1af414488650da6))) (q (q (w 0x1b04317836512ea 0x264407d898d074a 0xd9c36786d107da 0x98424984ea90cb) (w 0x24ce35c8933113b 0xe7a4c7c10511d5 0x1ffc3c689951266 0x1e4475855b0fc2)) (q (w 0x24ce07d812f0cde 0x155c3c685891205 0x31434749978ab6 0x265c475866f1333) (w 0x108c07d89330d7a 0x18bc04d802910a6 0xe941c586c107a2 0xcc443286c3131a)))) (q (q (q (w 0x1b3c36883ed0d92 0xf844bf43ed86ce 0xc740db821090cb 0x3244cc42118642) (w 0x17ac09489929267 0x12ac29e84eb0c9e 0xf2229ec28906ca 0x28c18485890b62)) (q (w 0x265c326864f05a6 0x1b4c28186bb10a6 0x25d435e82890a7a 0x144a29ec0fb06ca) (w 0x3b422d85590bfa 0xb5c03c809d0b96 0x4d4097864f0cde 0xb543fa464d81f6))) (q (q (w 0x12ac32686bd0512 0x140436586bb0da6 0x3ec29e86c30a12 0xe94360862f1322) (w 0xd9c36786d1131a 0xb8418f43ed87da 0x243c291453d8406 0xee44c6464d898a)) (q (w 0xee61f686c90662 0xfb604f83e10789 0xf0a487c25909a1 0x113424449199232) (w 0x148c487852892eb 0x25ce3648972921f 0x25ca4bfc11b0fe5 0x58c225498d836e)))))))) (q (q (q (q (q (q (q (w 0x60c2274991889a 0x102420583308307 0x243c1c888da8817 0x1186230851091b7) (w 0x139c288844d1171 0x265e106831e9327 0x1af4308864f05f2 0x3ec090811f022a)) (q (w 0x266e0b084969333 0x123a4cec1df0619 0x2664317499f841a 0x18bc03c866e9333) (w 0xdb24d0c31d024e 0x1361ce83a1009a 0x60e273818309d5 0x60a4d1c131063d))) (q (q (w 0xfaa0c1c5630ba2 0xc821f5c5930b76 0x10622c9c131041a 0x10622ddc5150fa6) (w 0x11822e8c3090fb6 0x15b40b444618956 0x25fe169897e934b 0xb1c4d3c24b0471)) (q (w 0x2fc16349a98596 0x26b603c83a09357 0x264a4d7c35f0931 0x9b24c9c5fd0f1a) (w 0xcc24d8c4df045e 0x106a1fdc3fb07ee 0x5cc22545c58b8a 0x25341cb88cc9367)))) (q (q (q (w 0xc22466c45109b2 0x2f41e849b585aa 0x26e616a830a936f 0x26ee263828d09ed) (w 0x131c4dec2e90a4d 0xb1c02f8238937f 0x1e447c49c18586 0x8b413949c38212)) (q (w 0x271e19583b8938b 0x272617d82fd12e5 0x25ca4e5c2d50fe5 0x251c4d949cd851a) (w 0x274616a8966939f 0x193a25ec4bd0779 0xf4c1ed85271392 0x2756235897293a7))) (q (q (w 0x14424ebc07701d9 0x14461ec85fb1172 0xc6a45cc4690a49 0x49407a49d985c2) (w 0x28c337864f13b7 0xe724eec09b015a 0x114442949df900a 0x19bc48d864e93c3)) (q (w 0x18bc07d8109022a 0x27961a688ee93c7 0x278442989e78912 0x10644cc885293d3) (w 0xd941d289df0b7e 0x27a436786c50d82 0x27ac41786c293d7 0x262a4f4c4d913d2))))) (q (q (q (q (w 0x6ec4e6498b875e 0x122424784fb139e 0x251e4a3885313c2 0x251a326c64d0661) (w 0xb124e6c9e90856 0x13644e649cf80b6 0x27a61b2839c939b 0x170a288c95d0a21)) (q (w 0x14424aec5c11326 0x120c18645118bd6 0x1ffc1ce448389da 0x27ae1e189938b6a) (w 0x10624f6c6c306ca 0x1b4c255895d13c6 0x27b4429852f0a02 0x1b1442a86cf0d82))) (q (q (w 0x10624f6c9cd0da2 0x124c13047978f2e 0x1f413f898b13df 0x16fc40285c90af6) (w 0x27ce04280f093e3 0x10624f8c9f10c5d 0x12ac4ae49f59332 0xd944ef851093ef)) (q (w 0x27dc20c89e30d86 0x1b0442986d30956 0x1e3449845118d9e 0x24c627086b90b86) (w 0x24c24fbc45d0935 0x27d427086b913e2 0x1b4436788530a22 0x273442a86c113da)))) (q (q (q (w 0x90410f45118d8a 0x24c6148831c8483 0x12d62cb85e50969 0xe822f2c34b118d) (w 0xcac47749cd80fa 0x214c22889ed877a 0x12fc0c689d493e3 0x13ec244848f11de)) (q (w 0x14444f88451129a 0x17224eac6d110a6 0x63424747898f12 0x14442fb89d493e3) (w 0x27d619583ba93ab 0xaaa4fcc02901e9 0x27ee16a851708b6 0x129422382731241))) (q (q (w 0x8c449049fd80e6 0xe8434789fd1243 0xbc44d049fd867a 0x9c432786bd046a) (w 0x248403985f113f6 0x12941d08275042a 0x113421f844509da 0x1e3425489fd11de)) (q (w 0x25742a088050bfa 0x17242df85c10b86 0x1aec36986cb0832 0x8d628286c30a0e) (w 0x13543df82590639 0x1efe4cf89288be3 0xc74190824b1319 0x11ac101848c9243)))))) (q (q (q (q (q (w 0x1294490824912e6 0x17c43df8453087e 0x138c496832b01f6 0x139c3c680d488d7) (w 0x35625483970732 0x80c24681bf063d 0xe66490824912e6 0x43c33789f90681)) (q (w 0x35425283990d7a 0x23bc2268453087e 0x8d407d846b0662 0x138c42a86c10d92) (w 0x35628286c30da6 0x1b0c06a835f13d5 0x138c42a86c10a0a 0x49c18f40d58a5e))) (q (q (w 0x144406a86c4846b 0x14442fb89d510a6 0x225206ac51109ba 0x27a21ccc2cd05ca) (w 0x10fe20c85bf100a 0x1072235c2150935 0xcec4774511875a 0x17aa3dfc9e10be3)) (q (w 0x11342f848958b4e 0x12ac303889509ce 0x1b0c42987bf0da2 0x1b4c36280d507b2) (w 0x1b0449a86cf0d82 0xccc0c145f18d8a 0x16fc2f5841d09ce 0xb5410d88a88307)))) (q (q (q (w 0x1efe03980f88c0f 0x27b44a348958742 0x214c215852d08a2 0x60c40288949153) (w 0x1b1c45486d10956 0x2e442984790d7e 0x193c2f8866f0d82 0xf9436786c307d2)) (q (w 0x1b4c06a83d907c6 0x1b1436089350d8a 0x20143df839e912b 0x260c36884ab0306) (w 0x214c23c86bf0d8e 0x22541e8835f0d82 0x19bc36183d30172 0xfa432786cf0be2))) (q (q (w 0x3541ec83e307ca 0x21522f8c6c50da6 0x1b1444a85f11306 0x14141b889b68be3) (w 0x1b0c4b185f086e3 0x35436286d307b2 0x1efe4a7841c8be3 0x225616682f912a1)) (q (w 0x5ca454c5ad0bbd 0x61c0dd89731376 0x1144225848f0912 0x277c2df417389b2) (w 0x24a64ee83c89243 0x122429584531391 0x1ec00b8094925b 0x2bc29c80670c5e))))) (q (q (q (q (w 0x941e4801b01ce 0x119c28e83410052 0x18441ac859f125a 0x20c40c184a91252) (w 0x16bc2d488050aa2 0x1aec490841d073a 0x1a3435f86c70a06 0x11e41ed864f07a6)) (q (w 0xf5442981730da2 0xd9421580d507ae 0x17c436086cf0d86 0x119c48740178d8a) (w 0x114c45d401b8656 0x149c4e9889500cf 0x20142c881830952 0x1b1c00b839d0b5e))) (q (q (w 0xf6c32783d30d7e 0x214c0b986d108f2 0x10ac06a83d707aa 0x1b0436786c306ca) (w 0x1b0449a86c50be2 0x20bc2f840178d8a 0xab435d407b802e 0x124c29382cd0732)) (q (w 0x11cc1a281830952 0x15fc2c485bf083a 0x1afc36385590aae 0x1b041b186cb0d8a) (w 0xd7c1e8809b0d9e 0x5c28080d507a6 0x136436884e10be2 0x24cc337409580f6)))) (q (q (q (w 0x138435c8095127e 0xf4404d86c100f6 0x140406a83d306be 0xaaa03dc5f1002e) (w 0xe6435d821b13ee 0x149c4ca86b9059a 0xcc41bd81830952 0xd140b986d10036)) (q (w 0x170c20e885308e6 0x20142c885410bb6 0xe742d785a90ffe 0x1b1435f86c70d92) (w 0x5c28080d507a6 0x1b2c21586c10be2 0x20ba03dc07b0d9e 0x1ec42a809589b2))) (q (q (w 0x5e00b85f10d8a 0x23ea03dc5f10bee 0x1ea057c4550526 0x11ba00bc01709ba) (w 0x13742fb407b8656 0xf644f186c282e7 0x1b1406a80170da6 0x60e1b2839e81ab)) (q (w 0x214c00b899901a9 0x12ac3fa40178d8a 0x5c4e383be81ab 0x214c4f0848886c7) (w 0x5c1dc834d06c6 0x1e41b2892286c7 0x5c1b1841e8733 0x17de04480f28be3))))))) (q (q (q (q (q (q (w 0x18461e188330745 0x17c420283b9002d 0x25f443945f1802e 0x5c4e384230826) (w 0x214a317c5f10d92 0x145c0ef845f091a 0x16242fd88490616 0xd944c489df0d7a)) (q (w 0xf8400b83a50d82 0x17c432786d30d86 0x1f9a337c62f01f6 0x233424686d103be) (w 0xd944c486bd10a6 0x107c20989410d82 0xf8431780fb0cde 0x1b2400b89c70d86))) (q (q (w 0x1b4c24885f10c9e 0x5c19d83b88be3 0xd9c36743b98be2 0x107a1b3c0170772) (w 0xd9c36483630aca 0x15942114017802e 0xd9e03b857686c7 0x219a1dcc4c30a4d)) (q (w 0x18c1bb45f180fa 0x18be1f8841e86ef 0x134a279c4f30911 0x16ea327c4f70726) (w 0xf122ddc3e90232 0x136c27d466f8146 0x40407a86708d1b 0xf644e546bb81f6)))) (q (q (q (w 0x91402580688d8b 0x5f40d680930706 0xc2c06e80db078a 0x16442aa85b10612) (w 0x12e16985c90b7e 0x24da034c0b30d25 0xfa43f9409387d2 0xed431840db85ba)) (q (w 0x4a4079417d8dd6 0x91614486ea835b 0x18c21c1c1150c61 0xb7437646c78226) (w 0x1b2e0fd81da8d93 0x1a2368c19503b1 0x1f944dc4069816a 0xedc14485d08da7))) (q (q (w 0x29405485388ba3 0x7840f185348fcb 0xb5444989b88fcf 0x29c05585369067) (w 0x10142008330814f 0x257a424c41f0803 0xa0418448558a0e 0x92c1654867859e)) (q (w 0x1c3494895858e 0x1942466c6e30012 0x12ac24a46c98d92 0x1b9c23986e49243) (w 0x24a616b85ba9247 0x1fa2496c1fd03a9 0x110c0ea493387b6 0x24de03c8630926b))))) (q (q (q (q (w 0x1ae24a3c1ff03b1 0x7cc0ec494f88ea 0x25762eb863092a3 0x14ba4bec24b0a4d) (w 0xac0ee89898892 0x1aec169855c931b 0x1b54374865113d2 0x147428184ff01ce)) (q (w 0x111436b848911de 0x7640ee81df03fa 0x11cc37386db131a 0xcc43728391072a) (w 0xa401580250dba 0xe94371833f067a 0xe5623b86e4804b 0x18c2012c0250d72))) (q (q (w 0x15761d286db135a 0x19c42ae880111d5 0xf4407d809b018a 0xe441c586310846) (w 0x1a4c36d86e30662 0x144a2aec33b004a 0x111444746bb88b6 0x142419d898d91de)) (q (w 0x1ae4012855d0a02 0x1b9423986e708ee 0x2636280898c8abb 0x26c062895d0ce1) (w 0x11dc35c898d07a2 0x1a4c36d84730dce 0x157436f80250dca 0x1b8c19d83310716)))) (q (q (q (w 0x22b628488ac92bb 0xcec198838b12ba 0x257601286930dc6 0xe4440889790775) (w 0x1b9c371855d12ba 0xd021ddc6e508e6 0x25a4012c3bb004a 0x258423380248777)) (q (w 0x1b9423986e70776 0x157603c883e804b 0x11444b0802513c9 0x1b9423986e70776) (w 0xeee0ff81da804b 0x3d241fc16d0895 0x264c1e4495d8252 0x25e61c983be92d3))) (q (q (w 0x263606380c30d25 0x1b9a4b2c20112c9 0x26660fd8993929e 0x204a119c2330589) (w 0xbc418e49a189b2 0xebc45186ea935b 0xbc446649b7876e 0x5b40ea49c785ea)) (q (w 0xb8416f88cc9393 0xb1c02f82c29397 0x27560db848c93a7 0x21724eec0050119) (w 0xcec198485d8146 0x278e08c864a93c3 0x2796280881107a1 0x125a4f5c2dd0c95)))))) (q (q (q (q (q (w 0x93c11c49ed8436 0x224e449830a93ef 0x5223fcc7f90619 0x7f409e49fb80b6) (w 0x27fe0d189a893fb 0x772500c17104e1 0x1fe2501c147028a 0x45c18547f984f2)) (q (w 0x15f41564a0585a6 0x126610d8498940f 0x97a504c8510ec5 0x10bc43a4a0b8436) (w 0x80c4ec4a0d864a 0x283e28482c693b3 0x2846062805d01f1 0x27923cfc3b50f3d))) (q (q (w 0x112a1c7c3f5071e 0x179421143f588a2 0x158c2d0835c9427 0x158e1a5834086bb) (w 0xe7a2d0c0b501e9 0x43430b4a15810a 0x262a50bc70b0cea 0x274331491d923a)) (q (w 0x106250cc6fd0d0a 0x2142bb4a1b87d2 0x255628189548aef 0x28763af80070b31) (w 0x287e06585090595 0x1c0a3814503a9 0xb0428382389443 0x245104a23858e)))) (q (q (q (w 0x28960d081d89443 0x2434080070b0d 0x2434c4a278d02 0x28a638681a10346) (w 0x13aa432c4ab10c9 0x31c34c47978f2e 0x9441614a2b8186 0x6340c481d4945b)) (q (w 0x28c617689c0945f 0xb1a45ec8bd09a1 0x28b2519c1a1115e 0x22f42674a2d8492) (w 0xf641ed8668899f 0x1bdc1ed86528cd3 0x28d62558796917b 0x283a51bc44509e9))) (q (q (w 0x141c11940cb8196 0x196c1f487488467 0x16c51146698cd2 0x16ac0c14a0f8582) (w 0x173e2b585ce8b57 0xc7251cc1110c25 0xd442374a3b85be 0x28fe2938525147b)) (q (w 0xadc5174a4184aa 0x3941a9802e945f 0x19a442d402f81c2 0xd4e14b832081c3) (w 0x149a42dc4dd0945 0x290418e4a3d947a 0x112a520c2df0a06 0x290e29685070856))))) (q (q (q (q (w 0x76a522c171002d 0x29260c68a478312 0x122a525c2e50635 0xba42924a4d88a2) (w 0x2532527c503098e 0x10541e0840d0722 0x1aa4436440d81a6 0x10342b2867c94a3)) (q (w 0x2044205867b0c96 0x26fc1a884c70d02 0x1062206ca4f0a06 0x18ac33a81210f12) (w 0x13dc1d28275052a 0xf4c26384d909ea 0x26fe22b89f08f13 0x26fc27b851f0911))) (q (q (w 0x18aa28fc4d908ae 0xa5c52549bf8242 0x115c4f884f6949f 0x119c340833093e3) (w 0x13644f884c50912 0x10344f8ca2708ae 0x10ac0c4844a881b 0x136425d845709f6)) (q (w 0x131c4a64189929a 0x1e22529c189144e 0x241433e848f03be 0x1e26244868108ce) (w 0x294c3c4851f144d 0x11dc341451f88a2 0x14b412884f68f13 0x148e26385230a56)))) (q (q (q (w 0xd9403e821b1239 0x1a1c33d867104ea 0x13fc28089bb09ee 0x247626386730a5a) (w 0x2474293825111f5 0x241433c862b0cfa 0x27c4263852308ce 0x103452984510a3e)) (q (w 0x14241e8440d8d02 0x454315451f8182 0x115422545238c96 0x1a061da86b288ab) (w 0xbf429546b38c56 0xa44136491d8816 0x294e1b2861093e3 0x295638083b50c65))) (q (q (w 0x1e9a346c2910d19 0xebc3a947a7875a 0x1caa3d3c7a70c8e 0x3240a247a18f42) (w 0x1e8439b4a57818a 0x93c13647a18f4e 0x1d341d7864094b3 0x19141d7875094b7)) (q (w 0x297e003814494bb 0x9c4136805b0475 0xbd41788a268477 0xa5c14a8a2694c3) (w 0x299603e862a94c7 0x14b411d82b504d9 0x60c454849a856b 0x62c0ed48a986ca))))))))) (q (q (q (q (q (q (q (q (w 0x115c247418b831e 0x29a607e89d694cf 0xcbc21c83bd09e9 0x68c4fd4a6b887a) (w 0x382536c2c5058e 0x19f2537c3d307a2 0x1ed63da860d0246 0x29c610082071199)) (q (w 0x1b6a539c3f30845 0x132c1984937926e 0xb4c08d87dc8997 0x26ee26d89ba8fbb) (w 0x26823dac7b5142d 0x2430749a189c2 0x50e0a18a0c8c1f 0x270a25ac4350969))) (q (q (w 0xcbc1c749c3875e 0x28360ad8a40871f 0x247206dc11b01b5 0x144ff491d82ba) (w 0xe3e280838e93ff 0x12a2e8c1210ba1 0x6d4237404b8146 0xc2a1803a942f)) (q (w 0xa41e783408077 0x129c26a84a08a87 0x129e16e88628943 0x13564f484ab0f49) (w 0xbc403680b3005d 0xf4c1e8402f800a 0xac0da81a68f4b 0x29d60b181da9483)))) (q (q (q (w 0x29de147828b12e5 0x29e621c843b0915 0x1296254835f0949 0x9ca53dc0b30bed) (w 0x195253ec0890462 0x9c0ec4a7f822a 0x116622c844a9503 0x2a0e16b84ab0b75)) (q (w 0x1492495c1271255 0x49c4d64a858622 0x2a1e0448a02935b 0x18aa544c25909ed) (w 0x13845004a8b823e 0x2a36530831c9403 0x2a3e00380091405 0x16f2548c1ef03ea))) (q (q (w 0x2a4e3b180070012 0x1caa54ac08901f1 0x2a5e3a8873b0306 0x1ce254cc42b08b1) (w 0x145254dc7350956 0x76a3f7c3ed0fde 0xb7c5104a9d888a 0x133c45c4a9f85c2)) (q (w 0x12ac3b348b988d2 0x28723b3c7630ebe 0x242de87f10956 0x52a3b3c767000e) (w 0x1fc621b80070012 0x512550c2230c1d 0x1dc2551c0070012 0x1baa552c7750956))))) (q (q (q (q (w 0x2aa63748aa78956 0x13f2555c17d0db5 0x140c2924aad8316 0x60a267c4cf155f) (w 0x28f45574ab1876a 0x1ec2684a3d8a06 0x1ee51e8503099e 0x1346270817104d9)) (q (w 0x16123d2c35f0f49 0x1a323e9c4190fa6 0x7d44e4464f8c9e 0x114e229848e9567) (w 0x289c41d8ab58412 0x222a55bc2e105be 0x222e13f83b500fa 0x20f455cc02b111d))) (q (q (w 0x98255ec1711577 0xba41624abf8436 0x243164ac18a06 0x149a31fc63f000e) (w 0x1c2e34ac38a02 0x51a562c7590012 0x11dc2e34ac78012 0x9b2347c68f1593)) (q (w 0x27432d4225844a 0x2b3622884f69597 0x2b12567c5250a5a 0x231c2934ad188ee) (w 0x121c27b84fd0a5a 0xc6c567843b08ce 0x231e28182c289fb 0x25ca567c4511365)))) (q (q (q (w 0x13f42638ad395a2 0xc6c101893b1052 0x11dc496897289fb 0x1c0a28147158a) (w 0xbdc2718a090012 0x24ee26c84fd05e6 0x23d256ac5dd0ab5 0x115c26c84f70a42)) (q (w 0x1bea22bc93b09fa 0x2b456544fd88ee 0x24b423b89848a43 0x245628145028e) (w 0xa5421d8469000e 0x122a496c457052e 0x13c4277892d150a 0x231a277c4570a5a))) (q (q (w 0x70456744f185ca 0xa5c3f884ef0522 0x2882277c457052a 0x13bc4b981fd14f2) (w 0x13be22b8297052a 0x7560b1819503a9 0x24b427782031499 0x21403b863889df)) (q (w 0x80c12a8ad2918f 0x23d4245852b03fa 0x24ee21589b2925b 0x24ec4b9c28b15a1) (w 0x11dc3a0493b802e 0x1c00486a2930b 0x46408a8608950b 0x6340fe893a8233)))))) (q (q (q (q (q (w 0x275e05689d69277 0x2b2e05180ad0c95 0x29da49bc8c7126d 0x123a53bc28b15a2) (w 0x14b449684691276 0x1474245492d89fe 0x187249dc3110a3b 0x2a569c1050212)) (q (w 0x1d2c542400b800e 0x7f447a8a768e97 0x24b428d848b0406 0x122c0fe89b31276) (w 0x24ec496851b11ea 0x146e27f842b0a5a 0x147628d851d0635 0x23d63b6827f0c81))) (q (q (w 0x1daa496c0091439 0x11dc3b6493b88ee 0x287604282629367 0xc7a53bc09d14d1) (w 0x41c31e4a858256 0x9e4083830895af 0x1d34239874e95b3 0x2b7656b870a95b7)) (q (w 0x2b7e0f280370f15 0xc7a24cc3650931 0xf843f74ae183f6 0x80418f47ef85ba) (w 0x232e0ad88ca95c7 0x2b9636d89370d99 0x1cc4573c4730e65 0x3d2575c46915d3)))) (q (q (q (w 0xdc33c4aed825e 0xb6e16c82da95df 0xf8e1f283e30b3d 0xb12578c4910475) (w 0x540b44af38452 0x2bde49b867895eb 0x18e257cc0bb0fad 0x6541584afb820e)) (q (w 0x1cd454d89ec95fb 0x21c6438872a93db 0x14d457fc56b02d1 0x232c0d34b01802a) (w 0x2c0e2e886389197 0x23ea582c0a90a61 0x5b422a4b0788a2 0x2c2641b848e88ab))) (q (q (w 0x7cc34e4b0b8e66 0x15ec5054b0d83f2 0x2c46435852e961f 0x284c2124b138922) (w 0x169425783689427 0x2b43f284970936 0xab403f808108ba 0x15f42ec8abf0556)) (q (w 0xb5418485890ae6 0x2bec44283698436 0x1cd4383869b0e32 0x1bcc3988b130db6) (w 0xf741b544af8cf2 0x14e41e383c90b4a 0xabc03f8081003e 0x15f42d887870f66))))) (q (q (q (q (w 0x2c221b5c0ad0aae 0xc24185880d03be 0x1ccc57d836b0b12 0x1b6c34d871908e6) (w 0x1cc4248870705aa 0xdae33c85050e52 0x1a6c38c83690e61 0x19e457d86db0e6a)) (q (w 0x12bc1b588850e0e 0xda637987070db6 0xdae04d895d11b9 0xf76039809b01f1) (w 0x15cc2be8abf055a 0x173c22744af8436 0xcdc00a853982d2 0x13ac55f8a0b02ee))) (q (q (w 0x17b42ba87bd09d2 0x11744f640158b16 0x542bf85db0556 0x21f443f821b04f6) (w 0x11cc297895f10d6 0x14340e086db0e62 0x18e200ac70705aa 0x9c3eb4337823a)) (q (w 0x17b608986388b9f 0x77c58547bd8cb2 0x18e413c8abe90ff 0x26c15685810fc2) (w 0x160607b80f500e6 0x76200ac0150de5 0x1e822e7c0590b9e 0x1cac1ec841912ce)))) (q (q (q (w 0x11cc399872905aa 0x12924f6c58f0fb2 0x7741e48513088e 0xdac157819508b6) (w 0x15f42d885fd13da 0x1ca416a85890b16 0xc2c43f880c888f 0xb5423984470612)) (q (w 0x141429687310e0e 0x18640ff8ae6888f 0x3dc07a85cf066e 0x1c1c398844701f6) (w 0x5600a83690de6 0x111e18484af0b11 0x221439a845b85aa 0x1602252c6db0e0e))) (q (q (w 0x1cd410d84a501f6 0x1c1c16a8369002a 0xaba00ac6f30db6 0x2a7424744a58da2) (w 0x1ccc43fc1fd0b03 0x1cc2442c73108e6 0x7f457449ed88e6 0x2c2e08286389613)) (q (w 0x20b200acb090029 0x1cca416c16300e6 0x5458ac9ed0b02 0x9e44538ad8802b) (w 0x229e36d8639126e 0x17e258bc1630f75 0x1cda58cc49110d6 0xf6431c85d112ce))))))) (q (q (q (q (q (q (w 0x27b4399870705aa 0x237258dcb190e52 0xab4039809b035a 0x16242b9857d04c2) (w 0x1cac31c82790612 0xb5410a86db1636 0x173a0d6cb190e0e 0x3d407b861903fe)) (q (w 0x1ccc0d680fb066e 0x1c1c00a86f313da 0x17c07c41ad86d2 0x540d6823d00b6) (w 0x20a200ac88506d2 0x2ba20d6c24b0492 0xbf434e423d83f2 0x102c29442fb85f6))) (q (q (w 0x13fc3978ae908d2 0x22160b681da86d3 0x1ce458cc23d05f5 0x12ec43c87369637) (w 0x2c6e58d85270952 0x1e343c3872907fa 0xc342c4858d0aae 0x9e439c84ff0e56)) (q (w 0x8f434e4b1d83be 0x14a429381bb0986 0x2c742038b19163f 0x2c6636d873909fe) (w 0xc142c4855714d1 0x2c6432c82d3013a 0x1b6c13c867903be 0x2c6644282fa860b)))) (q (q (q (w 0x149a58ec0150e72 0xda434e84c30816 0x2c7427f872f110a 0x24dc18280150e72) (w 0x5438386390cf2 0x162456c4b1d8de6 0xb4c04e8a690aae 0x1bcc31c8b1d0cb2)) (q (w 0x2c7633c87070db6 0x13fc17d83b90d39 0x2c861ed866e85f7 0x1eec1c0c3810971) (w 0x58c24b849b0bc6 0x112c00f845d0a62 0xac403f8081090e 0x2b43c387b30e66))) (q (q (w 0x1cc4215872908e6 0x149c295852d0a02 0x86c39c869b0e32 0x155c16782cd0e6a) (w 0x12e62ec857d0ae6 0x1eec55f817b1601 0x1cb439b880d09d2 0x1b6c39a821b0d36)) (q (w 0x178e38382cf05a2 0x21f422589ed106d 0x10a6271842902c6 0x2a4158801f01dd) (w 0x1fe03f80810286 0x10a4505826504ee 0x12e425484970bc6 0x15cc2be85d90f1a))))) (q (q (q (q (w 0x86c2c4858d0aae 0xb3c16886db0e6a 0x121c57340818e0e 0x14ac29684f70e62) (w 0x1fc13241438a4e 0x15f42ec84970852 0x1cd410d85570ae6 0x18641d2841080ff)) (q (w 0x63c0fb873309f6 0x2ba2214c72b03f2 0x21f421444b983e6 0x1fc2df84b90d3a) (w 0x9dc0a184a9098e 0xc3413a880d04f6 0x1ce40e086db0102 0xb3c16882cd03be))) (q (q (w 0x132c34e407f8e0e 0x206397888508ce 0x1ccc5268519160d 0xbea0a1c73108e6) (w 0xbea11ec4b9047a 0x1cd21b4c369110a 0x1b6c379821b163a 0x12e645386788853)) (q (w 0x20741e884a9135d 0x2b42ed87290a02 0x2afc57285750136 0x1ce4182873500fe) (w 0x18e413c8679126e 0x1c1c25c82cd0db6 0xd34040846e80ff 0x14a400a873915d6)))) (q (q (q (w 0x1e1c39485010a4e 0x1cd455f85790a7e 0x12e4166807f163a 0x1bcc31c893704f2) (w 0x1c1c00a87390db6 0x102a03fc4290cf2 0x17a453b40818e5e 0x20432c82d3013a)) (q (w 0x1bcc214807f0c72 0x1c1c00a87390db6 0x7dc17d407f8cf2 0x2c641b442fb83e2) (w 0x19e457d807e860b 0x2c6c395407f8e0e 0x1cd21b4c73909fe 0x1ce411e8429888e))) (q (q (w 0x18e413c807f002a 0x8f637987070db6 0xc1600a83050e71 0x18e413c823d0852) (w 0x1fc38386db0de6 0x16241b58a06847b 0x9e409083070e56 0xbec39a821b0c72)) (q (w 0xcdc30c891b03be 0x173c07a42fb81f6 0x48439587b906d7 0xcdc30c80fb0c72) (w 0x1c1c03f823d05f6 0x1bcc36d80150e72 0x13044398330847b 0xda429381290976)))))) (q (q (q (q (q (w 0x1e3439c872f09fe 0x9e40ef830d0b1a 0x26c57e42fb8c72 0x1cc0b180f903ba) (w 0x1cd410d8abf1416 0x16242b9857d05f6 0x18e413c81df061a 0x1ec4481873285f7)) (q (w 0x15cc3ec85890bd6 0x76c0b18a0b0af2 0x18e413c87370f42 0x2bac0d343698e56) (w 0x3e439989dd149a 0xac4186809b03da 0x15d42b9857f0b12 0x76c0ca81631416))) (q (q (w 0x18641b4821b03b2 0xc1439a8129024a 0xb3417d863904f2 0x1ce4383807f047a) (w 0xc1637986db002a 0xbec182836b01ed 0x8f416686f3002a 0x8f636d807f0e0e)) (q (w 0x18e409084230e55 0x8f6383823d01f6 0x203422381730e69 0x84c38386db160e) (w 0xbfc0ab825904a2 0x1fc00a8739036e 0x1bcc11e865905a6 0x13fc58f42fb8e0e)))) (q (q (q (w 0xbec0ff8ae885ff 0x196438386390226 0xbfc21442fb847a 0x1fc00a873905f6) (w 0x18e408986db04f2 0x1bcc11e865905a6 0x13fc58942fb8e0e 0xaaa17fc0150e72)) (q (w 0x86c0eaca0b03aa 0x15cc2be82ff0e6a 0x18e413c83090b12 0x8f432c82d30db6) (w 0xbee17d87070de6 0xbfe27f84bb0a4d 0x196438385ed05f5 0x2774068423d847a))) (q (q (w 0x4b43dc80f500b2 0x8f400a873907e2 0x2c0c39b40d180fe 0x2c3c43542fb8e0e) (w 0x8f2182c4190b92 0x20600a87390102 0x22d21b4c4af110d 0x13fc280873511ba)) (q (w 0xdac1b4852e86d7 0x15f431c87a104f2 0x46c4bf830b0b12 0x5439c86db0e56) (w 0xb4c11e83d300fe 0x1c1c37980810cb2 0x22d4588436983be 0x28142c4857d06d6))))) (q (q (q (q (w 0xfc406888dd0c32 0x1ce436d81df06d2 0x1964169823d002a 0xda638386f30102) (w 0x8f41e982fb0e55 0x1bcc040865905a6 0x15f425242fb8e0e 0x186408b83090b12)) (q (w 0xbec1f880d111ba 0x8f400a8739101a 0x1bcc040865905a6 0x14ba068c3690e0e) (w 0x34427182fb90fa 0x111c13a814286d7 0x46c16984ff0e6a 0x1b6c1b586590e56))) (q (q (w 0x20403f80150e72 0x3441b487070de6 0x5439c872f0aca 0x15f445a407f847a) (w 0x2b9439a40818b12 0x1fa068c52709fe 0x95406841439612 0x346179831b04ea)) (q (w 0x8f617b88850d39 0x58c22688891415 0x13fc0ed851d0e6a 0x27b43d085270e66) (w 0xbcc18d889f04aa 0x8f41b4c7370de6 0x1b6c00a873900fe 0x292414e436b8286)))) (q (q (q (w 0xda41b5831b0853 0x1fc00a87390db6 0x29d413143698286 0x274534855b0fc2) (w 0xbe432c89370de6 0x5439c863904fe 0x1b6c39b807f0286 0x344214436b8cf2)) (q (w 0x3ec18d80150e72 0xc7c09a8659013a 0xda403f814306d6 0x1a72068c6f30cf2) (w 0xc8418f82f7148e 0xda4068812f11aa 0x50c03f80150e72 0x8f6179823c81a3))) (q (q (w 0x14bc0ed81630609 0x113457486f30a36 0x10642e1878d09da 0xc6c07d889f0f42) (w 0x1b6c395823d063e 0x1cdc03f80150e72 0x50e06883d30286 0x1ce40a1872f0ac9)) (q (w 0x2ba2068c0d1002a 0x1ce403f80d109de 0x15fc45a4015802a 0x34623b873080ff) (w 0x5600a81438d82 0x8f624683510661 0x9f613e816504bd 0x2412182c0a51609)))))))) (q (q (q (q (q (q (q (w 0x85a1a8c42512da 0x65c0cd816702ca 0x59e14f886882cb 0x65e20289050849) (w 0x159c0b0419b8846 0x126a1b4c535042f 0x179c0b084970702 0x58629a853b0ace)) (q (w 0x149a1b5c4750d81 0x4b421143818982 0x111e09b84228853 0x108211ec3910479) (w 0x241c24644a58aca 0xaac0278240895f 0x2af400a4241855e 0x5c40ed44b98d82))) (q (q (w 0x12e606884b88983 0x252228cc40b05fd 0x249a28dc4e10326 0x944136451d89c2) (w 0xfcc4b5453b8496 0x173e27f881e8acf 0x19e22f1c5011329 0xcdc38345e795f6)) (q (w 0x15c62b88220866f 0x17a63bd83d90e8d 0x17ac184850f09d5 0x1b060d189aa8d37) (w 0xe00185530161 0x5a058c3230745 0x58c0e2855383b6 0x13c2b841c583be)))) (q (q (q (w 0x7a4186404f8282 0x214404893e8ae3 0x1ec61d287f28e5b 0x5a3f9c4770edd) (w 0x6dc526481f9466 0x11cc3a14837837e 0xfb61b283ec90d7 0x16aa43ec4770c81)) (q (w 0x7c40ec488787b2 0x91431848898342 0x230c31a42459122 0x24dc532489f9122) (w 0x230e41e8016914f 0x2aba46ec007158d 0x239a483c43d0876 0x1c3a473c81707b6))) (q (q (w 0xf6c21f492788ee 0x25fe3b586611293 0x8e400281a513a5 0x24b63af892c8473) (w 0x1dd24d5c14504d9 0x1d0a4d7c66305ba 0xac2502c663013e 0xc2a0e5c2650396)) (q (w 0x15fc2c482af0386 0x8ea503c5590aae 0x7344194a4782de 0x2b450387b30392) (w 0x114427d47b385aa 0x1ca404286dc9067 0x2b1e3fb8a1c94cb 0x2b9e0878ae5861a))))) (q (q (q (q (w 0x1f8e2ad81c70fc5 0x25fa574c0bf15f1 0x25fe3b68741075a 0x2a1f1c2db07c5) (w 0x93c307400b8012 0x2be605686d495d7 0x26aa016c02d01c5 0x200c3c340e38292)) (q (w 0x6743b649ab875a 0x26762c4899c833b 0x1a8a105c20b08a5 0x13b2229c0bf0176) (w 0xb12351c27b075a 0xb9c5134afb8456 0xb9c34e4afd85d6 0x233413d8a929603))) (q (q (w 0x1c004859c919b 0x1c004859a8b3b 0x1dbc1ec87409607 0x2c2625f84f6960b) (w 0x27a2587c1030ca9 0x119c4b04b11874a 0x2c6e0df848a9633 0x237258ec0bf0d31)) (q (w 0xbdc45c4b1f835e 0x2c9604e80ee9647 0x182a593c2030fe1 0x28fa594c103021a) (w 0x1d1a595c15b05e6 0x1db43bd866710ba 0x278c306485d8e02 0x40c48649e39652)))) (q (q (q (w 0x15fc3f081ca9653 0x239a0e5c5590ab6 0x11d42cd48e78206 0x2b8e1708ae2965b) (w 0xc6a4bfc97f0e61 0x4843884b2f8406 0x42431a4b318c86 0x43c4df4b33821e)) (q (w 0x2400386a0937f 0x42408186288d43 0x70442945238a46 0x2c0e3ae8b02966b) (w 0x2cde3a380ad0e01 0x2a12350c73f0d41 0x2374278473f8402 0x2e30f800a89e3))) (q (q (w 0x464314811f0c15 0x187e17b873e8233 0x1a3239fc03701e1 0x834581468d88a2) (w 0x11dc4bf4b398402 0x81c098835292ff 0x63c4d8864e9677 0x2cf61478157030e)) (q (w 0x1822545c10d1515 0x2cfe545860d0212 0x198a3efc28f0fbd 0x268a5a0c643022a) (w 0x282430749a385ea 0x4c410083189413 0xc6601b855c8403 0x2d1623b8b438c42)))))) (q (q (q (q (q (w 0x11dc3304b478b26 0x214c1f48789168e 0x268c5624b478382 0x2d1410689a38cc2) (w 0xa2c1f48b3508ee 0x289a5a3c789168e 0x1834546828b12ca 0x3ec2918a8b0212)) (q (w 0x169c2df4965968e 0x259403c84190b4f 0x265c41d49658f12 0x2a2c0848a610c1a) (w 0x1fcc4b280fb0a46 0x2986098899692cb 0x214a4b2c3af12c9 0x704148896508ae))) (q (q (w 0x2a2e0ad8b2288af 0x2a360c188010f0d 0x1d043b689ab0df5 0x178c03c810908ee) (w 0x115e22b89651357 0x14244ca49659222 0x16aa5a3c4571647 0x11dc3a0876b160a)) (q (w 0x4244b28b471693 0x26524b2c079075e 0x115c4b28b478a06 0xc040988b4488af) (w 0x42410483210636 0xa3c0aa8157075e 0x115e0e0885308ae 0x214c22b84ef1355)))) (q (q (q (w 0x259648884578382 0x4244b28b231691 0x259622b8079075e 0x147c162838f06ed) (w 0xdde28180c107fa 0x115e22b8b4712c9 0x297a100c2f50401 0x804098831d05e2)) (q (w 0x115e22b80d092cb 0x291a4d5c4730ed9 0x2652523c15709c2 0xc6c0ab816f056a) (w 0x1dca15ac28f0412 0xbdc5974a5f88ea 0x22f645e86f485ef 0x1e22072c13101c9))) (q (q (w 0xbd4562413188ae 0x2c8e239864288af 0x1db43108a830cc1 0x11dc3f986fb0ed6) (w 0x4c6098887c9507 0x5bc597c18f0895 0x197c2ce416f89c2 0x1a3425e8b068b3b)) (q (w 0xc7423b8456897b 0x4c422bc127135a 0xd6401f465f956a 0x10cc0e681c30032) (w 0xd8415781a90692 0x19bc05180dd0a2e 0x15042d885fd05ae 0x18843a085450aaa))))) (q (q (q (q (w 0x1dbc38f87570cc2 0x16fc2e086410df6 0x106423b80d10b92 0x11e432f811901c2) (w 0x12f43d089950a0a 0xe4c1de4019882a 0x2a0a01fc68d160e 0xad422b80dd8f42)) (q (w 0x105400c803f0262 0x190c1d787328033 0xd2652d87308353 0x660e0801910a5) (w 0x198c55289290c45 0x297c23a87750dfa 0xc841068b348727 0x6609880190256))) (q (q (w 0x4c40938a7b1591 0xef409385a0877b 0x23f427643bd8262 0x170c2a0878d10ba) (w 0x141407084190b92 0xc5c08c8275132a 0xa4420a87a1077a 0xc7a219cb350032)) (q (w 0x2b4422bc2031636 0x1e3442e84ed089a 0x10642e485c30a82 0x141420a80e10f42) (w 0xa441458275132a 0x641de8119051e 0x268a1decb350866 0x10ce10680d308ee)))) (q (q (q (w 0x21a425ec1bf0919 0xa2c10689970866 0xef40958019051e 0x3721decb350262) (w 0x4c409380dd882a 0x10ce00c8291077a 0x1a822a2c2f50f91 0x1e8448d869d09aa)) (q (w 0x1adc549892d04ea 0xa3c148828b0a8a 0xa441de80dc8aab 0x6420a85550032) (w 0x3760988433077a 0xe4c53d85a11659 0x4c420a87a101ba 0x10cc1de80190522))) (q (q (w 0x21a40de804281bb 0xef400c84150aaa 0x834098812b132e 0x22407b41bd81ba) (w 0xe4e09880dd0256 0x8c02184751671 0x4ac1c98b2d01ea 0xa2c14780dd037a)) (q (w 0xfa00cc0190262 0x3ec4bf40238522 0x265428489110046 0x4c409384150032) (w 0x3761a58542807f 0x229a0dec4db13e1 0x13bc545439384ba 0x10ce09285a0877b))))))) (q (q (q (q (q (q (w 0x22e2017c15b005d 0x140c267454382b6 0x155626c8ace899f 0x2b7a0a0c14102c9) (w 0x57425741658216 0x193e148864e895f 0x246a1bbc2ef06ed 0x4bc46b465f824e)) (q (w 0x1f2627087cc8cdf 0x8f2017c127005d 0x814257423d94f2 0x24e08d8092895f) (w 0x16aa3e6c4db1679 0x24b4350869d00e6 0xb7c079811901c2 0x142420a82b905c6))) (q (q (w 0x14f415a89728573 0x83415c46a19222 0x1e84350831d0642 0x244415a89950046) (w 0xfc29e84150262 0x2240a340198032 0x70400c88528047 0xfe4f487188033)) (q (w 0x13c215ac1b511b9 0x28c49942b98c1e 0x642f1897e89e3 0x4c6098812701f6) (w 0xc84179820915a1 0x2b4229ec31d05ee 0x14f4147828b1072 0x64098853d966a)))) (q (q (q (w 0x4c427788528263 0x692098c1c10032 0x173c09841af835e 0x17f423040198032) (w 0x118600c88568263 0x2d0c32046a1825e 0x11dc341885d88ee 0x229c1da887c914f)) (q (w 0x118409b89b301a2 0x256a068c6a101f6 0xed430446a18182 0x1e448646278c4e) (w 0x21741d2868c914f 0x70442986830e62 0x34409b80fb08ee 0xefa068c461025e))) (q (q (w 0x1bca230c42512b2 0x41431d468d94aa 0x22e633d885d8c36 0x18aa46bc1050c15) (w 0x3f433148fd9226 0xb7c49649138d0a 0x3f446b492985c2 0x118442b48d791fa)) (q (w 0x6f24acc0d10032 0x28240038009028a 0x214427182df0f9a 0x1f360db829109b6) (w 0x136c0ab818f0c9d 0x8ec004896492b7 0x111427b43018602 0x84418082590a76))))) (q (q (q (q (w 0x6dc26d88510382 0xc844ad89310f9a 0x8464ac80d10522 0xa4426d82591599) (w 0xc04228864e8603 0x256426d89310422 0x846068853d01a2 0x2b42180c0d111b1)) (q (w 0xc7418f828b0406 0xc060688301166a 0x190227bc0b10e31 0x2b1229ec731076a) (w 0x11c40db84450a76 0x1d642128423047a 0x2cd43ef847710ae 0x137c06880190602))) (q (q (w 0xfc421140198422 0x8442e7801881a3 0x8460fa80168033 0x8ec13682b303a5) (w 0xc6c0ab801702d6 0x138414780190422 0x74e116814882d7 0x116211dc9ab0ee5)) (q (w 0x10ac147c4e102e2 0x5ae00c801702d6 0xc0637983ad0ded 0x198a327c28f002d) (w 0x1bce3218685114e 0x76a3e6c4c1002d 0x5c0b887df83fa 0x5ae0b588a78032)))) (q (q (q (w 0x1fc4216828b0639 0x7bc0fa828f086e 0x5c424f826c8517 0xc5c0fa895f051e) (w 0x640b5801709be 0x1ccc37986fc82d7 0x1d541d68738885b 0x127e1ec8418886f)) (q (w 0x6400b816b0981 0x1bce17a880a82d7 0x5c0b5828b0981 0x188200cc8a70032) (w 0x244c321416b806e 0x202e07e865c8517 0xb5c46cc09d0559 0x24c607e86469227))) (q (q (w 0x23f432581110c19 0xc0438048d791ae 0x2b2c290867a91fb 0x436086841092b3) (w 0x256e045805914d9 0x190a4b2c1a111b9 0x6cc021497380f2 0x26fc33a404383b2)) (q (w 0x47c30b41b39666 0x1bbc090863292ff 0x26b61ed85aa9347 0x40c32a80bb1639) (w 0x51a4f8ca2b0cea 0x282616382c5045a 0x19d24bfc97f0c69 0x1e342414a2b961e)))))) (q (q (q (q (q (w 0x120e2e485c30b22 0x1074242848112dd 0x54c15044818906 0x192a241c0e3029e) (w 0x25be515811b021e 0x2822515c3fd07a1 0x161a504c50305de 0x25bc4f880bb021e)) (q (w 0x30c06385bc93e3 0x15c6143857094ab 0x25f252fc5d10c89 0x484304497d849e) (w 0x2fc4f841238246 0x140451549f192de 0xc2413782ac9457 0x2412137c58f0b06))) (q (q (w 0x17942124a838676 0x2b2609b84471517 0x76c0ee818d12c9 0x2b3e280801a959b) (w 0x2072568c0c901f1 0x236c0ad81bf114a 0x122240ec3f10a02 0x120a46dc4390876)) (q (w 0x146c523448389c2 0x21864308512948f 0x2bda56fc0770c81 0x11dc35c43938726) (w 0x5140a784588d73 0xb742558862829f 0x2bde1da897090c7 0x57c0ac829910a1)))) (q (q (q (w 0x2c3e224888e90a3 0x1144225818714cd 0x4bc21041878aaa 0x30c063859a9637) (w 0xc840b3831e963b 0x2cb63ae833082cf 0x1d0202bc05700e1 0x11cc581407190d6)) (q (w 0x2ce644f86d690d7 0x2cf638784730e21 0x2d0e13c8b230c81 0x2d1608581010c15) (w 0x19f25a4c4730eb1 0x2b4e59f863d15a6 0x5a59fc4730e99 0x42431d4b4b88ee))) (q (q (w 0x3f433a4b4d8cf6 0x18a25a7c6550c6a 0x4843204b51820e 0x1dc3bf4b538e1e) (w 0x47430e4b5595b2 0xd4a091c1230c7a 0x1504120461d8412 0x271c53086128483)) (q (w 0x2d66083860896af 0x1c42598cb310e9d 0x4d40cd4b5b85aa 0x2d460808b5096bb) (w 0x1d325afc1f506a5 0x40433e4b5396a6 0x25be4b7870b0cba 0x6cc3858ad70cf9))))) (q (q (q (q (w 0x1ff63fe80ec8367 0x25fa56bc2830a69 0xffc486497f8246 0x2b8456943ff85a6) (w 0x1ebc3884b6181f6 0x2d8e122830c8f5f 0x192a3dbc7b70df5 0x1a2a5b2c62b0226)) (q (w 0x2d445b249eb93d6 0x27c5344b4f969e 0x268e4d186f696cb 0x18ca5b3c1a3028d) (w 0x45c3064b698212 0x77c3fc41178c96 0x45e5a2811696d7 0x98c0ef816303ad))) (q (q (w 0x75e2c8857b061a 0x9cc13a821510dd 0x1912437c1711402 0x76400b4b4580f2) (w 0x24dc1c9867096db 0x24de0fe80168727 0x2882400c8010745 0x18625b7c297052a)) (q (w 0xa544e04aef95de 0x2dc6525850305ca 0x2dc414a881b12c9 0x206e52582e5149e) (w 0xa624b2c5031461 0x16244dc429984aa 0xa3452c8b069463 0x22e002808a9497)))) (q (q (q (w 0x1461bf80510b29 0xdfe1c380470b29 0x25321c3c46913a9 0x6ec47b4595898a) (w 0x140c29441bb92c2 0x25c02380ec93ab 0x47c322404780ea 0x1d62cc84330c4a)) (q (w 0x189403a805913b5 0x191203ac645023e 0x1d603a8665022a 0x1d434381090c89) (w 0x42407b868680eb 0x1d607d80750c8a 0x108a219c4010841 0x10042114a4f847a))) (q (q (w 0x1d4407d875f14b3 0x82411e4b7180ea 0x1d443af8ac8847b 0x1994088862500ea) (w 0x1002312c64516e2 0x199403a87510ebe 0x189438986450226 0x2b2620384228c4b)) (q (w 0x1d43a886250845 0x5dc16d407581f6 0xf0e1ec83c28c4b 0x23425b8c1830e11) (w 0x2ac655884ab100e 0x2dce10d809d0e59 0x27a25bac7fb0741 0xd941e44b778b5a)))))))))) (q (q (q (q (q (w 0x1036206868896f3 0x190a2d9c5b30791 0x28b44e04b7b84f2 0x27c2d9881696fb) (w 0x269e02d89a6902f 0x6925bfc1dd002d 0x1f436b4b818056 0x91459c4b838c6a)) (q (w 0x6e201801a9673 0x2e1620381330841 0x12925c3c21b04c9 0x13142574b89825a) (w 0x1a92257c469123a 0x2584004800708ce 0x62421e84c70376 0xf12003c94d0b2a))) (q (q (w 0x204456144c586ca 0x54c1b7839a8b2b 0x21345aa46a584ae 0x213638586df0c7a) (w 0x464091c1230e15 0x28960f98a2492c3 0x2b0e03b81070ff1 0xf225aac10716a9)) (q (w 0x2b424d85df0b6e 0x2e3608388ea9717 0xfa41d2841f0e55 0x2e3e25387f507a6) (w 0x2bca5c8c1110c71 0x10925c9c7d715d2 0x1cac33c8429047a 0x196431c811501fa)))) (q (q (q (w 0x265c46a82e30d3a 0x12e407d820d15c6 0x3ec3978a58847b 0x1ef411e870710e2) (w 0xdaa11ec23d0e0e 0x8f439988d503f6 0x2bb433c423d81f6 0x196408a872b01fa)) (q (w 0x81c31c831f05c6 0x12e4571823d0d3a 0xc4020436b81f6 0x19e4439836b018e) (w 0x18e408a80fd0e56 0xc8417181910cb2 0x1a741038353063e 0x3ec25c8ae3047a))) (q (q (w 0xc42f687068063 0x1044ed86588083 0xb6202802c8323 0xc438381910bcd) (w 0x64405b85e68323 0x196401887070972 0x16843eb40318082 0x18e4088865914f6)) (q (w 0x10607d80310c32 0x18640208b0b0cf1 0x2e4432c40418062 0x2dc50780f28323) (w 0x44408286590cf2 0x1cbc14a8639163e 0x10400a80310c32 0x3ec18f831d031a))))) (q (q (q (w 0x3ec0208218847b 0xbc046423d847a 0x414574867901e6 0x8f45c886390cb2) (w 0x54018861901f6 0xb8c0c8402f8082 0x18640208015005e 0xc430c83370062)) (q (w 0xc61758b00805f 0x762020c2511511 0x2c22079c1a103de 0xa6427d4191852a) (w 0x2cbc4e4423d89ea 0x6d4267429982da 0x28fa19bc50316fa 0x22121a9c15b098e))) (q (w 0xd021b5c69d161a 0x141148ac1019a 0x1016234836b08ce 0x1f5c10a81a30585) (w 0x1f5a214c1630f76 0x101421481dd0346 0x140c234836b05d2 0x80b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(3,139104932995288),(4,1026919682631073939),(5,810742502202146832),(10,12483739734),(11,1425454),(12,16644579511),(13,76473782579687914745897165),(17,824252750724522122),(18,14564114486),(22,68009641239055374371422353),(23,704545),(24,851283145185796182),(29,163421989087055435124835434502),(31,1540294300586934339),(32,1121531562716274869),(33,792729753295782033),(35,708186330525489717430808944659),(37,58654213782778251633642296189116481565),(38,103375628089504463544049748),(39,282270278373146871828672757766),(40,16617236416925606785221221818539524102),(43,116562393989269),(51,16174620721),(52,819742553893199926),(56,16107913306),(58,16241279009),(61,626472622208523625060424384684),(63,15385102504420222361626),(64,11843327642267988451354),(69,10604437643),(73,4612122915974116999197),(74,16980582619),(83,122407096840658888262115334),(87,136905573720233),(88,188022327369750),(101,986391685037899935),(104,139103322202272),(106,309521584070535900715876286496),(109,4612122915974116933661),(110,1810587),(112,1135030266030686301),(113,1107986675685015690),(114,66498041368780108440174737),(121,106115422871725),(134,12987016787981636984849),(139,711654512695713825),(140,85771571437601),(145,1008911879311720481),(152,126035128925842303265628252),(160,247607957310063223079140941863),(161,1425494),(162,11208376458),(163,11476811914),(164,12013682826),(165,15234908298),(166,14905419600110310195234),(167,9150693078024833876106),(168,11611029642),(169,12147900554),(176,503638508511097502809284319162434658304034),(178,2398328957001978265617),(179,623996740321928747607938826396),(180,1324083581899038726),(181,648576623611994127),(183,124257096310953),(185,2072819),(190,1116992769119412278),(193,12618090910408166268950),(195,9187586566722009088174),(196,1139547611097399465),(197,15637799081),(200,9187586567821923459253),(203,9187505493132287672477),(205,1121521666641625245),(206,1116994973847191595),(210,95669055742090),(211,102266125508746),(212,131948912320601),(214,1085473625216540847),(215,97318457401482),(217,123158188507169),(221,16712081581),(222,1121502422369714342),(226,3288653839),(229,86742604520875811462660118),(233,102816619585674),(234,52178486817342868605389232924977979442),(235,1072108970797933207916078432278),(256,869295894763380881),(261,16174620817),(264,106114751733806),(267,26106216547),(268,9150454358654328406176),(271,282280554095039643588122443794),(272,11289920815357093109778),(274,9076626847213997572243),(281,1094478076094660755),(282,869298093987979421),(283,1089973376620331187),(284,5071201620718345153965102822965420),(285,16644964472),(286,75264709114048804917002408),(288,71946777714159531832689697108019986472),(290,136351656190009),(311,8681480432176133911903036615426074),(318,11437526291494759424041),(325,1080950782457413665),(327,9150666048727602815144),(332,1108009764892524713),(333,136352328261814),(335,136351858475181),(346,1067478468093370536),(348,76472970675220451356410024),(365,123617277192009961460531234),(379,1139543209829400749),(381,16778199126),(383,1139547611231649980),(384,1008908579233275962),(386,117570471193471488694116358),(396,26599577976677444058554385),(404,14794739153262386675778),(411,5132063721130307070606631761248429),(420,15033253977),(424,9187505493128194007185),(425,9335178538109181067445),(430,277328795487568756363026300994),(433,139103523578016),(435,16926990841650492131713038),(436,32040224014487368405155874),(437,1085466477988249686),(438,12470512453668838203410),(440,1094495670428213395),(443,1139543761330069661),(447,16617236399593237087901235419493253126),(448,9335178534809304211644),(449,819708462119526429),(451,139104395698349),(455,1139531116543705242),(457,12215107607),(458,12214255663),(460,284753715345052483775252078606),(476,9335178534809304006837),(477,132502896558225),(478,9335178534260957520045),(481,1558314197057232978),(494,10670530583),(497,20771215915288153484462613428554760226),(501,2515266406971510306941989988876316),(502,104576695600647841765384221),(503,125359426871515),(506,1121531563320557734),(509,125359158419613),(511,19647221536757595215470614),(512,125359426871453),(514,51512716883053948637875721548805447735),(517,139103523545245),(518,9335137963375833579550),(519,1135030266232520860),(520,12987016787981636993041),(533,1982691),(534,86447051377357769155674144),(537,1026944424595423389),(539,1135030259722166361),(543,34760196396652087829258272),(547,123709823656081),(551,1621357445551554600),(553,1008909131405549664),(554,1121531562313506985),(555,1085495066498539680),(556,9150693078024834056358),(557,393702715667657787947958591520),(560,16644841632),(562,1621353595046060072),(565,1666430276136091730),(566,138554573168844),(567,131957301805228),(568,1135039612819636445),(576,36574175444400737622622240),(577,1116998272986267786),(588,111829918476942290041921591),(591,12987070831177367224352),(592,623997346814250652546679341234),(594,1139536065151565984),(595,37783211921949165929889821),(599,9335174030107010637969),(602,297140974714950986839901093940),(603,2515308503280075497729613917339700),(604,1523798),(606,132503836164269),(608,12282364079),(610,12765664863547799822362),(613,1139545411201630389),(614,1135043461982863572),(615,76473708765686720051503284),(616,101167352135855),(617,1135041812513849524),(618,37783396492986990254022712),(631,139104932995265),(632,29319808829438023770046493),(633,1121531013564825817),(635,22951780374),(638,12482723887),(648,12987052816778589241376),(652,9335174031210213507229),(653,124257230577833),(654,132506319249577),(655,990912328639144093),(656,981870484633411611),(657,86871888371745),(664,14351864145614343323654),(665,1112510068937711763),(666,14315123789751604543522),(667,14942159955973048975366),(668,33853797089749560520400902),(669,1107989424464371878),(670,8121040985),(671,3514655),(672,3547451),(673,76473782579687914745594029),(674,1085473624679514269),(678,3449113),(679,3514649),(680,3547417),(681,11812519982),(682,9187564040474582171816),(683,3383583),(686,3247018787734728941582),(687,3547423),(688,277330306792363168098576302114),(689,14832844938),(690,139103523578077),(691,123709756252305),(692,102816082608267),(693,3186983),(695,3186995),(696,11806461178465904492561),(697,3383607),(699,26296202859679909463449614),(701,3547447),(702,3383611),(703,3416379),(704,16174678191),(706,14020088512500852293692),(707,86871217618974),(712,3547457),(713,1085473625417687185),(714,1139544861445939388),(715,14942313105852063088706),(716,133050705985650),(717,131951194357872),(718,810742502202245148),(719,15052993570294320398402),(720,87971601817739),(721,3187027),(723,194069708595222),(725,284755528881373903497283764246),(726,3514711),(728,3383643),(729,157786026164250),(731,3514715),(733,37783211944479808718872593),(734,136349240868984),(738,37782916796576829731733536),(739,9799024746),(741,26296350451642499535708185),(743,16980533431),(744,4464548965583463874585),(746,309520072027714081350872203293),(747,436896994691334169),(748,3383667),(749,3416435),(750,3449203),(753,16980336823),(754,15302631641),(756,9298276025712023183453),(759,138554371571884),(760,2332704912893443004169322554933273),(763,824246703410593939),(764,16510771419),(766,3416445),(767,3394610769566388969494),(771,309519768837001462063827255318),(775,1026919683100868776),(776,414381199336292374),(782,1121528811319795872),(783,1139516820207952017),(786,1012672734756945604285275889698),(787,1116971878398484496),(790,9799024664),(791,139103322202328),(799,98967590600728),(806,76473782584190413989183692),(807,9150666048727602757678),(815,120409476554909),(820,1135026963334570077),(822,11806208973589243494429),(823,123708011438227),(832,4464634531228745654297),(838,136351924822074),(839,11678138506),(841,100065357152310),(843,102264380407866),(844,105562915291200),(845,8357145076113027251948350610014240),(848,9224358431288592842909),(849,113643491624268673533354039),(850,604181238171991177670350512266),(852,95669055742107),(854,9224214307853307166858),(855,12803125814592371392544),(857,47757034509309081146548254),(859,1135006073687965820),(860,100067235946550),(861,14020088509751536091179),(864,9224218816400803995787),(866,309514329630174497402702397472),(867,819690869933482013),(868,9297978754048064987190),(869,106114617491601),(870,284744042757759830836367278102),(872,11812593707),(873,309517654212968340240143351840),(889,869290946961080477),(918,26296202859679909463449626),(927,10551749296938616537105),(933,1008905284121591904),(947,76171477310752275358351477),(958,2629919),(959,1445673074652561430),(960,9150593972441799458873),(961,1292568831210160160),(962,1117024664016519257),(963,10551947470165694996502),(964,10603585566),(965,19647110820264355939139598),(966,3449209),(967,3088705),(968,36574286156377732283760672),(969,8264979067335235330075),(970,1544752266454679566),(971,36574286124867380446691360),(972,36574286124865180886564896),(973,2892063),(974,3088695),(975,13872496542762008059929),(976,16644833369),(977,66527567552569),(978,1126020313701392467),(979,136354474958935),(980,8855419025868775497821),(981,86441553801713007995387935),(982,708131022280062442320593084447),(983,8855301932278463569979),(984,65587804796810836253736992),(985,37782289463144991374442527),(986,1008911880251637793),(987,16107651130),(988,123705729663121),(989,11437526296992653131814),(991,36574286156395326617550880),(992,10551974489564368805902),(993,1139548161054187691),(994,2629947),(995,123708011438230),(996,127558516924591),(997,8154325639884241059904),(998,12282363950),(999,68311392898444385069744174),(1000,19647258394216945615552526),(1001,309521584070576447957808676896),(1002,1139513522008596634),(1004,3514721),(1005,2892097),(1006,29319845686888028321480733),(1007,132504104591526),(1008,3449143),(1009,10588683330128273858582),(1010,123615100291544634567647238),(1011,117269494144196338226946082),(1012,29319845736440270149648410),(1013,2842939),(1014,2580767),(1015,37783211917454912755327005),(1016,124806650757288),(1017,16912449583),(1018,36574286084320138514333728),(1019,2629943),(1020,19647073926779507122053142),(1021,2810167),(1022,16926990787607296603275286),(1023,3449175),(1024,157785757728790),(1025,157785824878614),(1026,3383639),(1027,3088727),(1028,1292563883072307222),(1029,8264843959342521901081),(1030,1116998272918667321),(1031,1107986125593895062),(1032,139103523545307),(1033,1117015865104736310),(1034,2892119),(1035,27506272499027047348428829),(1036,14315123807345938333762),(1037,5132068675008076671835990320873647),(1038,76473708765680674818171053),(1039,1126002722790916142),(1040,13651153631026661179442),(1041,16980558011),(1042,9335178507319298637978),(1043,102815008735371),(1044,1085473625686343855),(1045,1425432),(1046,50478224155869445255217178),(1047,16980558043),(1048,3416411),(1049,1121531563320475832),(1050,1544785255830536218),(1051,136905372442797),(1052,1139543209829310624),(1053,16107421726),(1054,12282355882),(1055,1108013066850001065),(1056,12282355851),(1057,1134992872366907451),(1058,8929061886975671803965),(1059,9261130318940826394688),(1060,125359426830493),(1061,1134992875118403645),(1062,4543799551110257259723393423638559),(1063,102816149790859),(1064,1121531562514972854),(1065,1966254),(1066,1990843),(1067,15033172015),(1068,15033811040),(1069,1126034063570387122),(1070,981863889644036127),(1071,11806208971939372072977),(1072,37783211994006760236449824),(1073,309521584070553915114117136413),(1074,37783396492986989851140125),(1075,11806208973589042167833),(1076,9298010295746184970396),(1077,1080962878159519851),(1078,1126002723596443802),(1079,4989925901448728297600741242306586),(1082,2028404384168011861222355525255174),(1083,13872496542212319518776),(1084,13872496542762679066649),(1085,9298275992726473170974),(1086,385048),(1087,16174817455),(1088,1117015859333111863),(1089,1116998267818156087),(1090,11812593833),(1091,309519770017737215563647942678),(1092,102816082665617),(1093,4464580488031405129753),(1094,102266461053066),(1095,102266326794378),(1096,136343804387383),(1097,19647258443765338347929626),(1098,1126002723327918234),(1099,9224362949183414952095),(1100,11806461178466844147744),(1101,11744403495),(1102,7626953570371634206016490371997718),(1103,136352327213111),(1104,7084261359569871495198),(1105,136905774252086),(1106,1117027414004408500),(1107,16174817463),(1108,34760233285634986286137366),(1109,1139548157295632477),(1110,990912328639144083),(1111,12685009069),(1112,11745444009),(1113,102266326794395),(1114,11585073225236054728730),(1115,134706416476306),(1116,981871589849776161),(1117,16175136817),(1118,8265123232005697019962),(1119,9335178535359059861691),(1120,1396207697464320022),(1121,12282314798),(1122,7084252354570109820987),(1123,3691241495),(1124,123709823377565),(1125,9150449853955390660746),(1126,74960116241692341310070841),(1127,16510574779),(1128,13872496542762007986201),(1129,113643639274792352479641625),(1130,106115020226720),(1131,86871888756769),(1132,11584825526706189361181),(1133,1974501),(1134,1026919682631098536),(1135,123705729695889),(1136,1094477526070509718),(1137,136904365760681),(1138,6715398548333900587023),(1139,29319808829440772280672285),(1140,1126020317460406426),(1141,10551929440923711389721),(1142,1292566082363932698),(1143,138554640236748),(1144,11806479192865420607517),(1145,9224358428539813773471),(1146,136346555850807),(1147,16712081584),(1148,3579064714900986396694),(1149,136905574121656),(1150,1117015865373171770),(1151,16174096433),(1152,13873036977466138624049),(1153,931027632500050764523907579929),(1154,1121521666642092236),(1155,139103590383803),(1156,1126034609567867050),(1157,29319698112917294823981078),(1158,10551803340134145040406),(1159,76473782579687914410311892),(1160,16308986039),(1161,11585118260681968443421),(1162,1139547611231781084),(1163,1697892797673570336),(1164,4280162592940008104018),(1165,120407261962397),(1166,1139544861982433437),(1167,16926990841650492131721238),(1168,13651153631026661310546),(1169,16107618358),(1170,3247018800379179819034),(1171,12885426223),(1172,8929093430319905046642),(1173,1139516820946149533),(1174,1089970077414260850),(1175,9335178535359059812509),(1176,1116958680500396061),(1177,29319808829438021958082586),(1178,1112517212877742250),(1179,132504104607790),(1180,9224218816401005338781),(1181,16241279023),(1182,15101296729),(1183,10551929453568162258970),(1184,130307229155533),(1185,309521584070549411513952870417),(1186,10588976081698453446681),(1187,132502896590993),(1188,34760196392146838866886685),(1189,563009333156601885),(1190,136905574195416),(1191,100067235995702),(1192,132502896615594),(1193,11437373169657520209951),(1194,1139540462862344379),(1195,106114683740217),(1196,981871590654828571),(1197,9224218816400804003991),(1198,123705729720474),(1199,2048243),(1200,1008911880117420065),(1201,1990875),(1202,76473487157030168680571050),(1203,75264524164654729448095776),(1204,409875950441480218),(1205,123709823361169),(1206,123708816728209),(1207,1008911880251736097),(1208,72846488039968136470396960),(1209,1080925489058799639),(1210,16175169641),(1211,11585046229476880900122),(1212,16645005529),(1213,136354543141076),(1214,1139548159443640499),(1215,1008911879311728673),(1216,299616249518986732073845473305),(1217,2048249),(1218,14630469679),(1219,1292583676697788442),(1220,2048167),(1221,12618009843415447429145),(1222,842273196547989558),(1223,10551929440373620023313),(1224,135255097679911),(1225,131953610571830),(1226,2048183),(1227,1085473625686147217),(1228,8855306450176104865846),(1229,13652184952592550150194),(1230,1855580357618237472),(1231,132506721984657),(1232,135804719145014),(1233,1008911882129981473),(1234,1819479540909793286),(1235,1089975025887764631),(1236,75566792792319196128297106),(1237,16643981425),(1238,284755528844466903997535723542),(1239,9298239962829606625341),(1240,1094477526137757862),(1241,16643981359),(1242,11806479192865622130720),(1243,9113511280876987007001),(1244,11806479192865622065184),(1245,1139547610493149365),(1246,9335178535359059812533),(1247,86867928686625),(1248,75566792796825545340256426),(1249,436896997979709465),(1250,9076640358011872919699),(1251,7121294492848293650486),(1252,96768768688297),(1253,7121294495598012334134),(1254,1540279456911253529),(1255,9224218816399394660499),(1256,75264524164654729448087584),(1257,1126003273486385299),(1258,1139540462862303419),(1259,86441553675610017862246425),(1260,1085473625619234989),(1261,87421711761553),(1262,12215050379),(1263,227055057428562),(1264,15302615252),(1265,711654512695975969),(1266,1139536064748863642),(1267,16913408232),(1268,1540294300586934359),(1269,9297870667657008095262),(1270,925782),(1271,93696068076206599713513494),(1272,7084391984306607366177),(1273,10551929453568162258958),(1274,136354476007629),(1275,1103514961828012178),(1276,10738720907),(1277,12013723786),(1278,72846045570359781772984464),(1279,75566792792319196463841419),(1280,101167352111254),(1281,11745247370),(1282,8855419025868774957083),(1283,86742825904327641916506138),(1284,9334894775043202695306),(1285,11437499272096421175334),(1286,9335133471323024957600),(1287,56826413423925238221193367),(1288,120410684514451),(1289,15302664352),(1290,12617969311018801094687),(1291,131957301805227),(1292,8855274911783164182555),(1293,12987070831177165439005),(1294,11437373169657520111647),(1295,986391134678106271),(1296,8412526042313250930856),(1297,56826413423925238221193362),(1298,132503701938349),(1299,810742502202261534),(1300,58035339234529919429312576),(1301,1139531116342124698),(1302,1126002723596443818),(1303,9261116808148521705641),(1304,15200680102428179562528),(1305,1126002722925289626),(1306,309521584070576447957808644128),(1307,1121531563521802407),(1308,6715263390865646919705),(1309,869297544769216672),(1310,9335151511560124850348),(1311,9335178535360401997996),(1312,15906324651),(1313,138004280074406),(1314,12282290222),(1315,1089995367121346729),(1316,12416573609),(1317,9187586566719123398822),(1318,136905372827824),(1319,1085491219818479776),(1320,75564763641463339335647403),(1321,517964540790104086),(1322,1116995522596659320),(1323,120407731724443),(1325,123152416579671),(1326,1089994262777110615),(1327,73144476712214592789946428),(1328,1085473625686122641),(1329,9187347845151808798750),(1330,981884780364947479),(1331,136905372336297),(1332,10551785325185745502233),(1333,136905708314848),(1334,9224218816400803971223),(1335,76171551016680268504449117),(1336,7121262966551994310710),(1337,123709756276893),(1338,11812593703),(1339,10551803352778528759833),(1340,16175112368),(1341,824246703410618515),(1342,9076892559591005741203),(1343,7084252339176946802713),(1344,96768768565387),(1345,1121521666642108633),(1346,869298093987979409),(1347,824254949747777674),(1349,125359426871456),(1350,284753715345052498618726211606),(1351,1026919682832433320),(1352,1026926829993599151),(1353,1116991675178483832),(1354,100615985512595),(1355,103372086810108639601950742),(1356,9150693079125285208230),(1357,1135040155125456982),(1358,15637807279),(1359,68915893012529460567990440),(1360,8412557571359201657000),(1361,1026919682631073959),(1362,9298249016208954138736),(1363,9150404784419448447030),(1364,9150675031733708955702),(1365,136351656386614),(1366,9187577545776040370345),(1367,1139544861982556347),(1368,309521584070549423609117614102),(1369,106114617524393),(1370,16174817449),(1371,869298644481982494),(1372,102266326835366),(1373,102266863739046),(1374,12483748015),(1375,11437499272096421175318),(1376,1139513522210095258),(1377,2398324453952576544793),(1378,98967590600810),(1379,11843201539279130247199),(1380,139103321718941),(1381,711654509138894875),(1382,8412557572458780418214),(1383,76473708765689470978318541),(1384,120407194779787),(1385,123155906691105),(1386,3039519),(1387,960678044181140015910979174434),(1388,11806208974138932191257),(1389,16107962464),(1390,1008911876089978911),(1391,58277807513623),(1392,869298093920878737),(1394,215421213946507966182341214239),(1395,240186664156269352916145717279),(1396,102814874558550),(1397,1103507265045233832),(1398,123708011438234),(1399,711647911733485583),(1400,74355800923858063028699251),(1401,9224218816401206624403),(1402,1324083581899038743),(1403,596758430023414470365864525849),(1404,6863008500583537827867),(1405,9224466514930870689946),(1406,6973711525362110013470),(1407,1751925546499235846),(1409,1080962878159519856),(1410,1135026959979126877),(1411,136905574195384),(1414,1085466478122491990),(1415,135802169712778),(1416,1540350377290588247),(1417,16779206742),(1418,11812593750),(1419,11437733493362508881970),(1420,139104932995277),(1421,1013430876934512799),(1422,1080966725577695344),(1423,1026919682966642856),(1424,12765583798204147130397),(1425,16107003928),(1426,10551803340134145040398),(1427,8892353066758370107560),(1428,10551974491763392094230),(1429,9335178535360402038965),(1430,131955624083568),(1432,1080987068757049377),(1433,105559626096671),(1434,1966127),(1435,9150566947541339070491),(1436,136352328237113),(1437,1121502421430018193),(1438,16107700288),(1439,15033311328),(1440,1080949679992872993),(1441,131945757876279),(1442,1089933787825168407),(1443,16980074679),(1444,1876081),(1445,1425515),(1446,981871586695659553),(1447,105563720744993),(1448,85766269313055),(1449,123158188081185),(1450,2398346975798534291481),(1451,72844901894741361357668368),(1452,648554082684100624),(1453,8855301915236033339451),(1454,1121521666641895581),(1455,1121502421832769696),(1456,8265010643115799986209),(1457,11807033199941621514272),(1458,10551947467966604615705),(1459,102816082649234),(1460,837722860897443871),(1461,53497365842395795596451862),(1462,11812552750),(1463,75264044855604722401665196),(1464,846816880412436791966988501014),(1465,284752505349182113926925770781),(1466,170979964411926),(1467,1932107468168167511),(1468,1558308699096408090),(1469,1080925487582617655),(1471,11409866798),(1472,11678351531),(1473,864791189852258327),(1474,1139534415279661201),(1475,11437499272096353927190),(1476,9335079445721628532881),(1477,34760233285631685872205855),(1478,10551929459065653248025),(1479,2535600817007987766591820994445341),(1481,75564800543958684868362326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522864,get4 s2522864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2abc254897509d1 0x1e340d0836b05d2 0x16242b984050b1a 0x10a6017827b061a) (w 0x140c1748909155d 0x13d44b2836a89eb 0x27b439984050852 0xc342c48573002a)) (q (w 0x101636d802f04f6 0x21b412a80dd117d 0xb9418d836b0853 0x101438383bd03fa) (w 0x544f687330a06 0x76c221848e86d7 0x544f687331046 0x15821b5c36b03be))) (q (q (w 0xdac17d41818302 0x279c17dc0150a06 0x27b4399873708a2 0xc43608b9286d7) (w 0x196416e8b8e877b 0x1c1c40683bd877a 0xbc58681f903fa 0x138c00a89ed0e66)) (q (w 0x2c5a202c73903b2 0x11341608a43042a 0x15cc3c684e915d2 0x19642c4858d0062) (w 0x1c1c4068943061a 0x7fc0fc81fd0c32 0x142439481d903be 0x1ccc36d802f080a)))) (q (q (q (w 0x1ce4271801513da 0x113452183bc8063 0xc342c6878d09d2 0x7f40e88707101a) (w 0x540ef8b0d03f2 0x138c4f68733005e 0xdac54d8031162a 0xc617d87390e6a)) (q (w 0x12240ef844d0f21 0xc40a142fb891a 0x140c5288a2c8063 0xbde14f82f68287) (w 0x141c589436b89de 0xb0a00ac0150062 0xdd2018c2c50d52 0xdd61c683cb00c2))) (q (q (w 0x1b7c40983e90fa5 0x194437486ed0dd6 0x2afc2728498877b 0x16e42bd8085142a) (w 0xd942da85dd0ffe 0xe9c1d5859e8797 0x16242f58902874f 0x174426c86ea880b)) (q (w 0x2ab41de44438dae 0x110c17283131396 0x12a416282cd01be 0xf3c07d86df07a6) (w 0x2aa2189c3cd0a5e 0x69c3e186ed09b2 0x27ec18943bd8952 0x14bc31885e5077a))))) (q (q (q (q (w 0xf3c1e686e301f2 0xc4e37286b90056 0x16a437681310dcd 0x11041d0881113ce) (w 0x137437483d30dc6 0x1b9400a84d90dd6 0xf3c07c80731556 0x4c61e6852f09b2)) (q (w 0xc7c18e818d163d 0xf3e02d808c877b 0x225a221c2e5058a 0xe7c36e835f0626) (w 0x145437588a30b56 0xf3c16282cd0fa6 0x16fc40283e900e6 0x26dc50d85c10bfa))) (q (q (w 0x4bc36f80fb0c62 0x1bb437481270ca2 0x269c16343138886 0xc4e26e83130596) (w 0xf3e29684dd13fd 0x2ac436f85650dd9 0x194409886dd135a 0x3d407d86e301be)) (q (w 0xc3a098c4d90dd6 0x16bc0ed859103be 0x225c36e81830892 0x13645558b390262) (w 0x18c402e84dd0dd2 0x5434982cd0dae 0xf3c53680fb0626 0x263407c80f500e6)))) (q (q (q (w 0x20540c141318a5a 0x772187c3af083a 0xac58743138892 0x4c609883138626) (w 0x21d21e7c0250841 0x5fc00681ab048e 0x2641868047012e 0x7a456b417f81e2)) (q (w 0x79e185830903ce 0x15a20f4c4e1101d 0x1d74566424782e2 0x5c450082230887) (w 0x5fc184422383d2 0x88c133844282ff 0x256c2838a988887 0x88c1338269150e))) (q (q (w 0x55c11182670ad2 0x2c0a111c44304a2 0x88e111828d0526 0x110a133c77f0611) (w 0x190a111c22302b6 0x5c44d84269820e 0x9b40b78aa08887 0x6843ae81db09c2)) (q (w 0x20f411184430856 0xd944a2422382e2 0x1dbc1f086608887 0xe84532867a8893) (w 0x9ec37744f593d2 0x294c38444fb8e02 0x1d0c05686fc8ac3 0x16d6599870a8b3f)))))) (q (q (q (q (q (w 0xc6a2dcc4d91065 0x1aec15545d1853a 0x244a2eec57f0bfa 0x86c53b85e78fda) (w 0x18660fc89c88bdb 0xe8431cc7fb157d 0xed433cc07d0cb3 0xe8c1be836c8d3b)) (q (w 0x9e4322436d8742 0x1aa6042873486fb 0x273a35cc4730ed5 0x21b41de46bb80b2) (w 0xbbc16381271256 0xbbc49c43bd816e 0x1b6e0f9860e8d83 0x1c1a395c79b093d))) (q (q (w 0x10ac1fa472f96e2 0x8be135822f09b6 0x214a39cc1a90e9d 0x74c1358569045e) (w 0x9ae2d58742845f 0xd423bfc8291075 0x12fc58343518266 0x7ec19044bf851a)) (q (w 0xebc4e64791826e 0x3d402c80f68f7b 0x1f4e45782c08f87 0x4ac0fd8a8101e9) (w 0x25541a68a168faf 0x2a4412782c501ba 0xb940798a3f03b6 0xa4450040dd8a06)))) (q (q (q (w 0xac0a342918032 0x5c40de805b03ba 0x1a1200cc2910032 0x1d3c37e890d025e) (w 0x24320a3c0fb0cc6 0x4ac07b41bd8bce 0x6600c88528523 0x2bba2f3c45113cd)) (q (w 0xd8a313c0370c4e 0x229c00c480d91b6 0x8be11782708033 0x2592407cb3315b9) (w 0x285c237882982b6 0x21c61d684189067 0x8be26d822f04d9 0x1902136c4d908a9))) (q (q (w 0x1aec07c445584f2 0xad621d82b490e7 0x22fa21dca2b12dd 0x140c36048758a06) (w 0x225e28488f28d83 0x23221fcc3f9159d 0x140c1de48a3880e 0xb6099802c877b)) (q (w 0x11c2453c4db1495 0xa2c216447191b6 0x6062188180885b 0x1a720a1c15b0285) (w 0x3ac313469d84fe 0x11b6419846c8c4f 0x1a920c3c4d9030d 0xc8c02846a584b2))))) (q (q (q (q (w 0x10ce092843280a3 0x64219bc2ed066d 0x140c40d419189ae 0x10e0f880429037) (w 0x21ba19bc15b066d 0x1e0c077483389c2 0x216a0f2c03703ca 0xb94162887506ea)) (q (w 0x1e0e1d6879686eb 0x21c242dc8a10ce1 0x19f4184886f8fb6 0x4c02748a18cea) (w 0x77c0ed48bf803a 0x244e254887491e7 0xee249cc0a30cb9 0x22bc18f42f385e6))) (q (q (w 0x241c15c41ef83de 0x202c31e42b985ca 0x25f430743b98a46 0x250e44480169017) (w 0x1b5242dc85b0d11 0x9ec3b944fb89f6 0x24524a2c6e70e22 0x26d20dfc2ff037e)) (q (w 0xb545aa42ff84f6 0x194c16e8702922b 0x7e436d48439086 0x1b4e16a86d28db7) (w 0x1a624aac3af110d 0x1c4a064c0c9018a 0x223c2828163170e 0xfdc28f83d10dde)))) (q (q (q (w 0x205450d40b98172 0x1c5c38383af0f7a 0x205607d870d13ca 0x15e42d687bd0e0d) (w 0x205403986550172 0x1c2c31a80c901f2 0x2e41b786988173 0x1b5c38689e10173)) (q (w 0x32407a8699152a 0x1c3444788ad07de 0x14244c448158d32 0xc4c297495b902a) (w 0x1c54541841e8627 0x15d42ee84ab07de 0x1c5c10d82d704ca 0xc4c28285010e26))) (q (q (w 0x3d438681290caa 0x32438780f900e6 0x992189c6ef0dae 0x1c4c10d85dd96ea) (w 0x259607c80730a0a 0xebc4b288e90661 0x1bbc189870b0172 0x1c1c40a816312b6)) (q (w 0x3d454a86350dae 0x2e638680c90d32 0xcfc05c8a110d31 0x9943fd83a28173) (w 0xcc423385288193 0x7dc51343138816 0xb41a041f183e2 0x1453982c500aa))))))) (q (q (q (q (q (q (w 0x3ec5708b4f0176 0x14244b68340805b 0x145708b4f005a 0xc7c0d9402d81f6) (w 0x6cc1718522902b 0x123c41d45238cfa 0x7ec3c88a270326 0x2bf23c8c2df05c2)) (q (w 0xb9c0f881db02da 0x7c62918791169e 0x213c2c3802d1029 0x20ea016c1f101f6) (w 0x22d2016c02d03fe 0xd9435941f18fd6 0x1ace1b286808a47 0x1c3c37288990ed9))) (q (q (w 0xbee13d82fa8f23 0x1bd404f8acb0ca5 0x3fc33045218a42 0x261c07647eb8c42) (w 0x256e1da8404902b 0x15fc55f89571169 0x255e2ad87e10ab2 0x18ea4b2caf90db9)) (q (w 0x1ca438487470f3e 0x1a1408086628e53 0x25f604780648f3f 0xe7a4c3c2951475) (w 0x2626402857313de 0xe0627f84090701 0x18d2204cab5164d 0x46e314863d0236)))) (q (q (q (w 0x19f24c6c1130cb9 0xdfa4d3c6df0e5a 0x100446449b7866a 0x272601480f89193) (w 0x12624e5c2df15f5 0x11cc38749cf8956 0x2b41e449e58032 0x1a624f6c36513d3)) (q (w 0x64c55049ef8032 0x9c621c827104e6 0x1a142cf8b8d0c85 0x26d43be878684e7) (w 0x285e5a8864a942b 0x1a6a50dc3b50c51 0x1a6e2d788050b22 0x171251dc4730cc1))) (q (q (w 0x26d223fc47f090a 0x7b438745c58fb6 0x1fc41fa41ed8c42 0x91c54347db9546) (w 0x1fc618a8a9e848f 0x19bc3e380190119 0x28fe44586328f8f 0x1dca368c6d10339)) (q (w 0x1b440fe8a4388e6 0x992368c19d0eda 0x3ec039830b0fee 0x77407a80f902c6) (w 0x292c41e86ea9497 0x1c540ec868903be 0x26c0ce81950da2 0x67638082a70552))))) (q (q (q (q (w 0x2092153c0c30b31 0x9fc40442a98a06 0x2982368c07714d2 0x1424350480985c6) (w 0x16fc40287bc8d43 0x292e1ec8871104b 0x109201ec03d0131 0x24ec3674a4f949e)) (q (w 0x1d142d3849e8d9f 0x22b406f88969277 0x166206fc59900b6 0x1b0206fc0df1422) (w 0x37c49d877913f6 0x2dc07a807300ea 0x76c1dd89fc81bf 0x225c49d87788d83))) (q (q (w 0x24b249dc9290552 0x24c44487791582 0x24ec389813d04f2 0x19943b886c102da) (w 0x1cc03a80df08e6 0x1ba44fd876b0c8a 0x105439a8a5d0112 0x166406186cf01ea)) (q (w 0x1b3c12389dc8113 0x20f404840898112 0x1b3c0d180050d9e 0xc2c38940898112) (w 0x37e52f87768123 0x1d1438983d912ce 0x142416689290ef2 0x16416582c10a06)))) (q (q (q (w 0x1dc42cc89fb0c32 0x91e3b586cf08e6 0x9645838a6f01bd 0x10544368ac105ce) (w 0x166402e805913f6 0x76a06fc2cd0112 0x1c4a332c16d03f2 0x24b415b892901be)) (q (w 0x21c206fc6cf0342 0x123a2d3c3ad0b4e 0x222622883f503a2 0xf6439a85a70eee) (w 0x29b429685090e8a 0x24b456080df0ef2 0x1cc23987710cca 0x91c0d0876b0856))) (q (q (w 0x1644fd86cf00ea 0x2772044c0890b32 0x37e36781a3107a 0x774123c44513cd) (w 0xb2c28184730ee2 0x1644fd876b0d9e 0x25ea2d3c0df0b32 0x279c195834b08a2)) (q (w 0x1d4423987710682 0x140c06f876b0112 0x22fc07640898a12 0x279a391c72301e2) (w 0x24b456087458882 0x11cc3b8852f0cca 0x1642d381a10112 0x1b3c06f859913f6)))))) (q (q (q (q (q (w 0x9fc13140898ed6 0x19940f9892c81bf 0x1b3c3b584730ee2 0x22fe35c87708b4f) (w 0x2904246492983fa 0x259e12387709277 0x259c4fecab903b9 0x7f404849678d9e)) (q (w 0x20c41e3409183be 0x1ae635c89669423 0x3b24b3c3b51399 0x24a436746a98d52) (w 0x143415186b89253 0x27362c086ce8d73 0x762048c0910d9d 0x15f42c480911276))) (q (q (w 0x24636782a3055e 0x1ba249dc07d0e69 0x93c268877705f6 0x14ac2548255098e) (w 0x1c4c3af840b0d9e 0x7e40f9892d03fa 0x1ef4322475f8d9e 0x1aa434388a30ea2)) (q (w 0xc342c48557100a 0x1f24374873506fa 0x21143af84870856 0x27340ef81fd0e26) (w 0xa8c3678091059a 0x24645f86b90ef2 0x2b9a1bec72304c1 0x9240f446a984f6)))) (q (q (q (w 0x5c427089c48d73 0x1c4c49d87f88e47 0x20f40fe81630dd2 0x1dac239877103ba) (w 0x19140ef80750d9e 0x1d404881950ea3 0x209c15380f88123 0x2af44ee40898112)) (q (w 0x1bfc048809b01f2 0x2462cc86cf0112 0x244002888d0ea1 0x16043b840898112) (w 0x246367876b08e6 0x28bc14e40898112 0xc7c46a832102ce 0x24a404841678032))) (q (q (w 0x155c2b9837c854f 0x2b0c13c830d0b12 0x77c03a82a30c8a 0x2d1411f82a70e26) (w 0x1a1c39a80910b4e 0x58c4fe437d8112 0x1b3c1be86451586 0x244153871303be)) (q (w 0x1912044c0890d0e 0x1664112827515ee 0x229c24387771082 0x1ba427081710f92) (w 0x11cc2d387710112 0x10ac39a86cf00ea 0xa9c38980910ed6 0x22626a870880eb))))) (q (q (q (q (w 0x97427184730f9d 0x24600c842b0e1e 0x6435e81711571 0xaec5368270854f) (w 0xa9c0d082bd0566 0x10ac3e4817109c2 0x1c5a153c0190d7a 0x2b0428483b50112)) (q (w 0x16453687150c6a 0x54c29d828d0e0e 0x9d400c81a31452 0xac00c88ca8113) (w 0x7a4268851b0112 0x5c403a842b054e 0x24400c84e10d7a 0x22600c86bd107a))) (q (q (w 0x134426082270db5 0x21b402c89ee8123 0x26c428388e1159a 0xac00c870d111e) (w 0x1af441e81710112 0x1abc1e342278032 0xb541f0894b0146 0xaee2c88b62854f)) (q (w 0x190215ec21509a1 0x101c210437d88e6 0x752260c0fb169e 0x75610d857b0a82) (w 0x3d407b80590c59 0xf5c40c451b8b42 0x146c08d459987aa 0x3ec31e89bf0606)))) (q (q (q (w 0xa74332807a8237 0x140c4af4337866e 0x7f41728a3c8a37 0xb9448380dc8b4f) (w 0xae42d3890903a2 0x37628181fd03ea 0x206c2818429066d 0x146c06e831b0032)) (q (w 0x68441440dd85ca 0x37600c851b01ba 0xa7c4ec433790a6 0x10a600c833709de) (w 0x112a19bc4ef066d 0x854018451b89b2 0xc740a182188b4f 0xdd2316c2e50032))) (q (q (w 0x8ae28184c30456 0xdd60658ad10349 0x130e321807d0dcd 0xc6c0c981430571) (w 0x1916172820d133e 0x32a343c3d31225 0x26b436e86af9702 0xef4328817300ea)) (q (w 0x10a406e82e5120e 0xcdc00c801502fa 0x2ad440580308d7b 0x104420c86e707a6) (w 0x239407885570b7e 0x184c08f86bd0ce2 0x37417289070a06 0x18c400a817d0852)))))))) (q (q (q (q (q (q (q (w 0x28f2208c3370032 0x140c018807b049e 0x104432289928d7b 0x104600c80dd0852) (w 0x3ec10c880d1419 0x264a322c01905ca 0x23942ae46cf8032 0x1b3c406812f0ce2)) (q (w 0x18c400a817d01ba 0x6420886df0c8a 0x942124645866e 0x104436f8645026e) (w 0x252436f44118032 0x184c088862d025e 0x19440b980750522 0xe4c1ba83bd0dba))) (q (q (w 0xb94483841100e6 0x5419b817d0852 0xa4600c863101ba 0xc410a8b7504c1) (w 0xdd618d82750a06 0x16fa103c2e5040e 0xb9435e44119312 0xe4c10382b90456)) (q (w 0xa4409b812b0f42 0x6400a80dd066e 0x50c18d462d8852 0x81c15c862d041a) (w 0x4dc09587a10726 0x10a406e82e5002a 0x50e1488019066e 0x81e35986870b55)))) (q (q (q (w 0x18ac206867d0cf6 0xe6423b816a881b 0x18b418c861a8c5b 0x60c01b87948633) (w 0x103418c863b0c12 0x5409d801706ee 0xa4400c842901ba 0xcdc3d0814301f6)) (q (w 0x81c32d413b80ea 0x26b44c241438cce 0xef40a189ad0d86 0x18ea0a1c2e5120e) (w 0xef40a18629135a 0x9820a1c2e5120e 0x2a5c2d7857b0b4e 0x140c00a81431102))) (q (q (w 0x6421480dd05ca 0xcdc3d080fb0522 0x1abc115813b00ea 0x374172822b0276) (w 0x8241ba413b8852 0xb9400a813b0572 0xa4400c842901ba 0x20aa09dc3370f42)) (q (w 0x37400a813b00fa 0x1d1a09dc2910032 0xe8c1b2863b076a 0x159440541438742) (w 0xc409d890702ae 0x140c17280dd0852 0x644af80310472 0x10a406e82e50a06))))) (q (q (q (q (w 0x9aa018c0dd10a6 0x4ee3a784c30f52 0x28b44368027035d 0xc418e831f0432) (w 0xb942818019066e 0x15cc2a5402781ba 0x37628380748063 0x2baa0d7c85500e9)) (q (w 0xfc41e84207887a 0x61c0c8842a8413 0xbda115c01908a2 0x3b211cc4ef0032) (w 0x5cc03a426b92ae 0x3261b280c882e7 0xa461d281830029 0x2b1215cc365102d))) (q (q (w 0xcbc20942e588e6 0xbde5098447065a 0x6ba18cc9310ccd 0x24fc2ac883116f2) (w 0xc640f487370dd6 0x2ec06686890e8e 0x26c02c805f0186 0xc6401485bc8633)) (q (w 0xb1c4578a928633 0xc6618c88b1112a 0x77422289e71485 0xc6618c85030eda) (w 0x3ec2da86f30771 0x46c5c1433781d6 0x46c31a437580fa 0xdde1d2839e8237)))) (q (q (q (w 0x1832139c2730e21 0x42c315440d96b2 0x5a085c40d023a 0xd943f7440d82ca) (w 0x2b416a82ac8827 0x137e26f80748853 0x1d2282c50500e9 0x128c03a44d789ae)) (q (w 0x133624884cc8947 0x10aa269c49109a5 0x127403a442b8922 0x13fe27f8074893b) (w 0xdca25dc4bb00e9 0x12441bc43738922 0x141e248850a86f3 0x8da26ec4dd00e9))) (q (q (w 0x8c403a42378922 0x142e24888b68463 0x1d22d3c4911149 0x124448745b59222) (w 0x18364af80748c13 0x27fa1b8c37100e9 0x8cc03a46298922 0x128625080748467)) (q (w 0x150a2fcc5f900e9 0x124455245438922 0x1a1e24887668c8b 0x1ea267c491099d) (w 0x173c03a407b8922 0x146628c80748b9f 0x20721fcc49107f1 0x124452346af8922)))))) (q (q (q (q (q (w 0x6e248801a8d7b 0x27da367c4911381 0x64403a46e98922 0x1bfe4b180748323) (w 0x1d2236c49108d9 0x12444d444bf897e 0x1c3624888288e0f 0x1d20dfc1bf00e9)) (q (w 0xe0403a42f385e6 0x1c4e4e580748703 0x22239aca7d00e9 0x24403a40898922) (w 0x2463d786fc80eb 0xb1a248c1fd11ed 0x8ce06e823316ce 0xf1a3a8c27b10c5))) (q (q (w 0x3e23afc0a307c2 0x15cc55f40b5816a 0x132a3b5c5890ecf 0x57c294852708ce) (w 0x1cec1d6874682bf 0x132e03680e688cf 0x112a3b8c52d1111 0x121e29681db090e)) (q (w 0x6d41a6c34d0bdd 0x13c4025841a8bdf 0x1d4c38a866707b6 0x12e38087610d62) (w 0x17bc281802b034d 0xc404b41b5836a 0x1d343208263076e 0x1c2018c76d0dca)))) (q (q (q (w 0x110c475441b8a02 0x100e20189f48887 0x1b5a2f7ca390c61 0x4bc59c46c78d8e) (w 0x13ce279852a8eef 0x1b5c59d89c71509 0x1de608481210ce2 0x1e560b681f703b5)) (q (w 0x159432881150dbd 0x1f3e31886e30816 0x19c436f80251711 0x1b8c32880fd022a) (w 0xd54237480b8c62 0x954129852b01d2 0x24ac542899714e2 0x2e12074c2f90c3e))) (q (q (w 0x1b5c09086df004a 0x18c43e780fb01d2 0x108c36f40e99016 0x3a4338810904a7) (w 0x3a63e780fb0c62 0x3ec318811f04a5 0x3a607486130f9e 0xf3a129c3830dbd)) (q (w 0x18c408a86df01f6 0x94c32843558ca2 0x1b8c1f782f684a7 0x94c1aa80e901f6) (w 0x194436386510bde 0x94e07d842481d3 0x1e544a742f7804a 0x29c43bc8219138e))))) (q (q (q (q (w 0x1b5c07d811f0c26 0x18c417b86df0242 0x267c373435581d2 0xc844e3819306aa) (w 0x184c53887790432 0x1b7c090811f0dae 0x18c407480fb05ee 0x19c417882348327)) (q (w 0x3a409081090dae 0x184a10cc1930c62 0x41c08e86710866 0x1b7c01288d50dae) (w 0x3a407d86e30432 0x10ca10cc1930c62 0x19c430986df004a 0x1b8c083811d0242))) (q (q (w 0x266211ac63101d2 0x1b7c08f861316ae 0x86411a86d705ee 0x64c0ab863101d2) (w 0x55e099842481d3 0x64e01286e31091 0x12340f9856510b1 0xbec3874219887a)) (q (w 0x102c4b084770eda 0x81410181f3002e 0x12ec21e84a9091a 0x2042101c219082a) (w 0xe1c294421982ba 0x86623485010432 0x1ca211ac3870a85 0x15cc2d685eb0306)))) (q (q (q (w 0x1e841ba8abf0af2 0x86412e80151346 0x3ec0ae84a51072 0x2584102848c85ef) (w 0x20e4234891d040b 0x12a407d815d094a 0x11a448e42f785ee 0xcc21aac15b0b4e)) (q (w 0xdd60ae83910806 0x169c1ba83870a55 0xbde234815b05ee 0xbb60ad82ed099d) (w 0xbde0b9846905ee 0xbdc07d8839113d 0xd8e07d836285ef 0x11a417b84ef0409))) (q (q (w 0x814257897e840b 0x12bc09182f709de 0xd8c17b84ef040a 0x11a4279412382ba) (w 0x29340f98554840b 0x814003415582aa 0x8160ae840b05fa 0x57420542f786aa)) (q (w 0xeb44ba84e686ab 0x18f21b1c5d90bd6 0x18cc24c8363083e 0x12a417b82ed0d66) (w 0xbf41aa852b040a 0xbec38442ed88d2 0x8e410c812305da 0xbf41aa852b0952))))))) (q (q (q (q (q (q (w 0x8e612e801508d2 0x2d2c0f98a9d0915 0x81423482390eda 0xe040ae8312840b) (w 0x57617e820509fe 0x1bdc18088e70ce5 0x97400a86530dea 0x8e612e836a840b)) (q (w 0xbb650e8a0b0ce5 0x28c33682d30101 0x1d04330870f0df6 0xbee0f98b4a85ef) (w 0x864387845505ed 0x140c11c815d0246 0x11a4246412389fe 0x48e09182fb02bb))) (q (q (w 0x556234842b02a9 0x1d1a11cc9390e75 0x245c27442f78146 0x9740aa823485f7) (w 0x9ec17d41558246 0xbde17b8666846b 0x14a429281550405 0x48c234815d036e)) (q (w 0x98457a825e8247 0x5765b0801682ab 0x1c2a0dbc1211319 0x6de08d81b714fe) (w 0x80e1b288350305 0x2a3a12fc2090875 0xe2c1b9418b8316 0x92e125823685f7)))) (q (q (q (w 0x1a0217ec1a90275 0xe341b943018956 0xd5606386288627 0xd8e37e84f10cc5) (w 0x16e44a682550fb5 0x8f20f9c1f903e6 0x17a43a941898312 0xdae061887284ab)) (q (w 0x74453c84731659 0x3e2196c32f065a 0x2b1419682cb13f6 0x30c1b582e91546) (w 0x5b42818355028a 0x9ec184432d968e 0xe8c15d85ae865f 0x3e4039874706ca))) (q (q (w 0x204429942bb94aa 0x3d407d82bb06d7 0x13643b1871514aa 0x1b04435437396ce) (w 0xdac10481590eb2 0x140c43982ef05d2 0x30c07c805d0f86 0x28a4332871080bb)) (q (w 0x1644197879108e6 0x1cc02e81430b5e 0x3e416682e901f6 0xdcc06188730f86) (w 0x7740ed81df16ce 0x208c26c8131065a 0x9c00b8b47002a 0xd94180405d8a06))))) (q (q (q (q (w 0xcbc38486350e2e 0x5660a185af0b22 0x19241da898911a1 0x16342fe878d0b0a) (w 0xf4c18485890b16 0x1cc0ac80b90a66 0x3e459c82cd01f6 0x4c406188730f86)) (q (w 0xd5426c8a030a5a 0x14ca196c52d09c2 0x1b040ef82bb07de 0x2a4c0b182e703b6) (w 0x1dcc2b9866504c6 0x2ce418484730b12 0x4c45018a6d059a 0x1cc3b687150ec6))) (q (q (w 0x295407a80fb01f2 0x14b4270835509b2 0xd562708015065a 0xdae1a484730e71) (w 0xc2c2c488050742 0x212c23989ae86e7 0x3842b0437386e6 0x4b44ed83730172)) (q (w 0x4b607d81df0426 0x1c5429785090575 0x3ec039812d08a2 0x63c06187c301f2) (w 0x76c2258a0303be 0x4b61aa842b0ad2 0x50c18482cd112d 0x15e42b985ad0b12)))) (q (q (q (w 0x1cc07d8b3904c6 0x2d9c07c80f50452 0xc6438a8a551526 0x2d0c131418f8dd6) (w 0x941d085af0af6 0x74447b823d074a 0x2a8a109c16d02c6 0x8f6160804110a2)) (q (w 0x74410988f71679 0x3e403989fb047a 0x5b41aa80050186 0x27744134213888a) (w 0x84c15dca03047b 0x4b40b68163031e 0x8c3918b66825b 0x8e0b8883d0ad2))) (q (q (w 0xd0412d832b0999 0x62c2978509056e 0x62e215844b0872 0x16bc2bd82631245) (w 0x6d454e848b0286 0x7440c7c52f0a12 0x2ce414d818b02c6 0x144fd807309c6)) (q (w 0x62e06180f900a6 0x1b743768aab09a9 0xb0450f82cd02b2 0x3ec03989fb0316) (w 0x30c3e180f91672 0x4b42718355000a 0x8c15d8023002a 0x16742dd874a825b)))))) (q (q (q (q (q (w 0x5b434386b70016 0xb3416f831503b6 0x14b426c88730f42 0x1f0c09581270cde) (w 0x4b411e8a030186 0x29ac5b7400b8046 0xc6c0b18275031e 0x1d32095c01503b6)) (q (w 0x4ec03884730b56 0xadc09581fd06d6 0x3e403980fb002a 0x14bc28480e10186) (w 0x19bc3e181270016 0x4b4011823d1406 0x76418a82c08017 0x1f0c07c89fb0016))) (q (q (w 0x4b411e8a030186 0x2c0a005c05d0046 0x2c00b402385ca 0x210c46287168017) (w 0x4b61f084c48257 0x1d720acc86f065d 0xfcc28f418b9692 0x7461d284e6831f)) (q (w 0x84e13d83ad0901 0x13b20c5c8db0315 0xaee1cf823d900e 0xb963c380ad0b65) (w 0x5ae00b8b4b02d5 0xd56341873f0c41 0x1bba1b5c4370ef5 0x19ca095c12b1086)))) (q (q (q (w 0xb9436a437396d2 0x137c2fc43758dba 0xe0e0b18b7e8703 0x1a3a1c3c4d70bf1) (w 0x12ac1b5438d9406 0xcc21c8c4e909da 0x62c2b243318316 0x100e0c58904879f)) (q (w 0x1932004c18b0011 0x62c1fd44338316 0x102e0c5840a87f7 0x278221bc18b0c1d) (w 0x62c51044398316 0x10f60c58a908877 0x1462237c18b1541 0x62c0cb44a58316))) (q (q (w 0x66e0c5819a832f 0xfba257c18b11b9 0x62c54143ef8316 0x10060c58400899b) (w 0x2a3a267c18b0b29 0x62c1de44d58316 0x13a60c585e4877b 0xd42279c18b163d)) (q (w 0x62c55143518316 0x147e0c586da8a33 0x1f6a294c18b1515 0x62c3f845338316) (w 0x15560c588c88a87 0x2d7203ac18b00e9 0x62c0f945618316 0x37e03e80de8317))))) (q (q (q (q (w 0x23541908a490875 0x159643f8ada83e7 0xffe080808507fd 0xd1404b89b70131) (w 0x3cc531877e8ad3 0x45a2cac673156e 0x21427b4117805a 0xc8c192892089ef)) (q (w 0x7ce37981f28b3b 0x2d2a1d7c3af0c6d 0x16b427b45a790fe 0x167419685df0cee) (w 0x136439287190a1a 0x40bd8538865b 0xf3c20f4001864e 0x1a8c1d2871d064f))) (q (q (w 0x17ac50e800109da 0x2c42d788050af6 0x48c02e8677010a 0x1c9413d832d0e4e) (w 0x11e429784d90e32 0x7040d785a70e0a 0x143c56c86368003 0x16a42c885db092a)) (q (w 0x21405886110b5e 0x2a02ec323064a 0x1c1402e8677144a 0x1c9c0e081af0b4e) (w 0x4284871b0a06 0x1f431b40018e32 0x60008b4a80bb 0x22cc1e48a570e35)))) (q (q (q (w 0x2302196c3230136 0x277431b888f04f2 0x15ec418832d01f2 0x17405885af0b52) (w 0x2d2c2d3870504ba 0xa944a9405d8002 0x18dc13c8ad9171a 0x16bc2c8855f0af6)) (q (w 0x17433b80850162 0x437885a70e0a 0x27a2000c71f0e32 0xe9401f405d8646) (w 0x2c619183c2807f 0x77c0fe830d0e09 0x17ac276844d091e 0xe742d788050b22))) (q (q (w 0x256a152c323075a 0x1c7a196c967100a 0x257432b43c388e6 0xf2433b809b0146) (w 0x1c821e4c32300ba 0x600083c38786 0x1c8227bcb4b0e3d 0x137c297453988e6)) (q (w 0x141426fc0010db2 0xebe1d7839c8b67 0x1c7432b85550ced 0x16c4058875f00ba) (w 0x9d40ef83070b12 0x13dc0b8807503b6 0x137c06e86f105aa 0x436c80190e0a))))))))) (q (q (q (q (q (q (q (q (w 0x5cc2d9871b0e4e 0xac543405d8786 0x1b6427b81e9107a 0xebc38c402b8002) (w 0x177c2d680758646 0xc9401582150936 0xae38e805d0646 0x13da058c2d311b1)) (q (w 0x11ac26843078382 0xa942d482750bb6 0x1144392871900ea 0x10ac3e484730e42) (w 0x43c02e8323064a 0x64382802b0cee 0x1b6418386bf0e3a 0x23cc186402b8002))) (q (q (w 0xac38f40758b22 0xa961f7841e8057 0xf4c2d6803f083d 0x12ac2ce89190bbe) (w 0x233c411871b0e4e 0x1c940158323064a 0x436c84e100ba 0x11340e8841e807f)) (q (w 0x14541e9842b0f92 0xb542ec85eb0bf6 0x6438284ab0b3a 0x1b6427b805d0056) (w 0x16dc1e441d18002 0xac280871b0bbe 0x134429d82a0860f 0x126c25482150a56)))) (q (q (q (w 0xa3c2438307092a 0x1c9c21586bd079e 0xfc378852f03a2 0xc9439284e102e2) (w 0xac02e80190646 0xae00086d909ee 0x1c7c21583f50a71 0x13dc0b884db00ba)) (q (w 0x601580010db2 0x372015c2e715e5 0x1e143cb403f8856 0x74647680ec80bb) (w 0x19d2150c9850d85 0x42c31a8617020a 0x1dd4239876e8217 0xf5c1ea84b6860f))) (q (q (w 0x44c33643238002 0x47608e885e8227 0xc9607887e30f15 0x2bc21d7c4a50ee9) (w 0x2445aa4225844a 0x2543b943c38e22 0x1a142f686d10eea 0x25637e821b0cc6)) (q (w 0x2f4062809b0c86 0x224a1e4c6e7019a 0x2c940e481cd839a 0x1bf4342809b140e) (w 0x1e7c06680910cc6 0x5c05e80c50e22 0x121e26e882e88d7 0x1dd416b89770a25))))) (q (q (q (q (w 0x15642bf85fd090e 0x1ccc25486e7127e 0x1da442984a303d2 0x16404d850509ba) (w 0x314342806100be 0x2f433180cd0dfa 0x1640f483c880c3 0x72c49f42d780be)) (q (w 0x1b9c399821b010a 0xb5c00b846b0032 0x1bf406286850136 0x2f41458061019a) (w 0x88c3564061818a 0x1dcc02e874e8397 0xb5e3cd887080bb 0xf264a9879d09d5))) (q (q (w 0x11ae331828b0379 0x121e5158b2b0121 0xfec235c46b0d09 0x1a1404283d10dfa) (w 0xfee39989950dce 0x2864388894504cd 0xd4c595848704be 0x2141fd87751456)) (q (w 0x92c11b80f90d0a 0x27ec10a89950dce 0x1bfc0318061000a 0x5c4447425f8e66) (w 0x5c1fdc00506a7 0x190a243c76908ee 0x7640b181df1586 0x8dc0ad81a7111e)))) (q (q (q (w 0x3e434284870dce 0x1bfc3888477002e 0x1843b4800513f6 0x15e42d687bc890f) (w 0x2140ee816304ca 0x11ac09a86430e9e 0x18407c8685010a 0xf0420d87750e66)) (q (w 0x2d2c18e80190dce 0x8dc0ad8249034e 0x97c24380190496 0x85437f86fd0ed2) (w 0x2212125c00513f6 0x3cc58181f583ea 0x97e125822910a6 0x172235c8b11605))) (q (q (w 0x1bfc3a88663031e 0x9ec27188ad07a6 0x43c0c7874e80bb 0x1720c7c6850516) (w 0x1763ba86ff0c8a 0x149402e826d0ee5 0x1b9c581846b0566 0x8b4236842b0452)) (q (w 0x63c37f850911d2 0x144fd806101f2 0x18c125825f0e22 0x18412585091466) (w 0xdbc198405d90a6 0x1ce212fc33b00c7 0x97c45683a107de 0x6840058685010a)))))) (q (q (q (q (q (w 0x1bfc03081c10596 0x14242d686e70e66 0xe5c02e86ad00ba 0x142403080050662) (w 0xcc2235c8ad0676 0x11aa1cbc05d072e 0x72a031c33b00c6 0x96a0e5c005045a)) (q (w 0x1c4418a843d062e 0x125c0ef84a90616 0xaac0ca845d03b2 0x1ef40a3422d81f6) (w 0x51e39980730122 0x28ac0938b5b0ee9 0x176c2c4822d028e 0x15cc29f85ad0afe))) (q (q (w 0x58c13285790aea 0x14c02d888f0c86 0x1407a80f900e6 0x214c030825f0ed2) (w 0x14e37f86fd0436 0x51e03b81070c0d 0x1bfc125824f046d 0x51e13c8146845b)) (q (w 0x8b4032806f0871 0x23c030825f04ba 0x252037c05304ba 0x14c03786431432) (w 0xfec37340538dfe 0x1a82029c85300a6 0xac38884d300ba 0xa2c0c78a2b07ee)))) (q (q (q (w 0x1bfc03080fb0f86 0x14c12f88ad0a12 0x1740fa820680df 0x1dca02ec05301e6) (w 0x18c13686030b0a 0xf4c0e586ff0856 0x1dd4166825f115a 0xb1416f8b030552)) (q (w 0x1424079806100ba 0x18c2c7405d80a6 0x14c28481cb0612 0x174388806f00c2) (w 0x1b9c16282cd16f6 0x14c03085090396 0x22b41cb805d0e22 0x97c029850911d2))) (q (q (w 0x2c2029c85300c2 0x19b202ecb290fda 0x5c439a40618ed6 0x1ccc0d488f880c7) (w 0xea423184b480df 0x259c28b82430766 0x20142fe82610742 0x129c2c4858b0ae6)) (q (w 0xf844d7827911e2 0x4bc33187750e22 0x1bc3a7812902e6 0x1f0c07d87330986) (w 0x190c02987430ed2 0x426e80630dce 0x127c0b9877480df 0x6a43de88050b7e))))) (q (q (q (q (w 0x1d0c3e180fb0e66 0x18c373864300a6 0xecc1d0409589ba 0xd842c4835d100a) (w 0xf8413c861111e2 0x198c38883430986 0x4a409783410e66 0x5cc3ba87c301f6)) (q (w 0x1b9c03780950e9e 0x1d6c00284dd00c6 0x432180530e86 0x1ea45a0841880c7) (w 0x47c4ed862280df 0x18e0318852812b 0xc3204ac0950c85 0x9e42c88551007a))) (q (q (w 0x60c18787110b5e 0x3d403986e7024e 0x14c3a180f9152a 0x6a431180b30c86) (w 0x18c05980950e66 0x47201ec0b313b6 0x4a43e1409584f2 0x1ee201ec03d0e9e)) (q (w 0x3e2059c8df00b2 0x16ac1b180730186 0x1d3c39c87a91682 0x18c39983650166) (w 0x2ce01e80530e86 0x30c00c813d0bed 0x1d3c39c83630276 0x14c3a1873306ca)))) (q (q (q (w 0x198c32186230222 0x476111885281e7 0x108209dc27900c1 0x15e41e985ad06ee) (w 0x4f61b28abf0be2 0xa441e283d31635 0x22d42c185ad0b6e 0x4f413a831d059a)) (q (w 0x28c09d8711025e 0xd9437386230222 0x2c0d087d28223 0x214c0e080f900b6) (w 0x2a5426181110dfa 0x14c3a187330c86 0xf405980f30cc6 0x1f4088405b80c6))) (q (q (w 0x7a4429411184ba 0x2c7437e81110dce 0x3cc02d805900be 0x1ccc01e86630166) (w 0x18c32180530e86 0x16e13c8112807b 0x17e0b9875f0ee9 0x18e3a7873900dd)) (q (w 0x1be197877d13e5 0x155c2c481c50619 0x1bf42cf89d70ffa 0x190c13c88c70e86) (w 0x37c0c887728167 0x7cc0b18445087a 0x1f84079c733111e 0x2cc4eb87110ab6))))))) (q (q (q (q (q (q (w 0x1bf44298743000a 0x1a143218053035e 0x13a422340b3807a 0x414388862302ae) (w 0x140794111820e 0x275c2ad87e110a6 0x6bc37e86430222 0xf434280530e86)) (q (w 0x1ff40ef8a7481e7 0x3cc38882790f16 0x190c46381110166 0x1a140d7859f10a6) (w 0x99a059c053007a 0x1ccc16a828900f2 0x101c0cb87750ee6 0x6438881070846))) (q (q (w 0x1b9c2da859f0dfa 0x14c01e86850166 0x3ce03c87328167 0x446321803d0d0a) (w 0x99a059c0b30c85 0xf434282d501e6 0x1dd420381be81e7 0x2c0c37e859f01e6)) (q (w 0x14c14682930b6a 0x190c07d803d0d0a 0x9d405981350e22 0x167c1668b548227) (w 0x101c25d892f0a4e 0x4d4388864309fe 0x1bf42cf8914827b 0x63e06e852e82af)))) (q (q (q (w 0x1b9c09e877502ae 0x1a1402984d70226 0x4d43888643007a 0x44420641138166) (w 0x44601e86850446 0x3ce07985cf0ee9 0xa6c08886fd0b3e 0x1a1402982750226)) (q (w 0x1c4432180fb007a 0x2cc0998623026a 0x1dcc14480f28223 0x1a142cf86fd0c86) (w 0xeba079c053007a 0x5a089c2cd05aa 0x44c0f2813d89a2 0x14c37e859f01e6))) (q (q (w 0x1c4407d803d0d0a 0x2cc0998623026a 0x3ce2da82310222 0x29c2b6816904c5) (w 0x155c2b980f1006a 0x2b64581858902ea 0xac16682eb16aa 0x1aac05d80dd0466)) (q (w 0x5c07d80530e86 0x1c44321827902ca 0x231c0998623026a 0x1a1405980f30dce) (w 0x13aa015c001007a 0x1dcc29384a9127a 0x44c27f84070f1a 0x2d543ba855b059a))))) (q (q (q (q (w 0x1bf42cf815713ae 0x3cc37382790056 0x3ec09a86430e22 0x1a1402987430166) (w 0x141c297402b807a 0x9bc29f8272814f 0x14c01e86850b3e 0x6438886fd05aa)) (q (w 0x1dcc22186428167 0x1ccc01580b309b6 0x1d0c01e86850b3e 0x1cc17240b380a6) (w 0xac39983650166 0x1d0c37e803d0d0a 0x2822059c11d00a6 0xb92079c0050176))) (q (q (w 0x1a143a1836500f2 0x14c39986430dfa 0x1dd4079802b007a 0x6438882690166) (w 0x1262059c03d0d0a 0x65c3b940f38bb6 0x1b9c20387750602 0x1ccc1b286430166)) (q (w 0x108c02987430056 0x27544a0846c8223 0x1b32089c40705de 0x5fa08ec6fd0b3e) (w 0xcc2c8855f0aa2 0x40c183990b5e 0x20641ef8a528067 0x27cc05580350a62)))) (q (q (q (w 0x1d6c3558045131e 0xf434280530e86 0xea41b288010002 0x188c13c80330766) (w 0x3ec09a87110266 0x2cc37388c70222 0x1d0c01e86850056 0x190c355875b00a6)) (q (w 0x44c3ba41658e66 0x1ccc0198165074a 0x1c443118279023a 0x44407d81350266) (w 0x2cc3738643118e 0x1d0c3ad86ab0056 0xae01e868500a6 0x15644188b790e85))) (q (q (w 0x14c0158a0501da 0xa2c399803d0d0a 0x1a14463803d0056 0x25cc40a4033807a) (w 0x64388879f0d0a 0x25cc34240b386ca 0x24f40c14111807a 0x444076855b0ffe)) (q (w 0x28143a180b307a6 0x1c443cf80530d0a 0xac01986e70032 0x1562059c733007a) (w 0x21413341119422 0x17c06e86fc8227 0x2d942ac88310c1a 0x190c3a180190dce)))))) (q (q (q (q (q (w 0x1b9c0c783c280bf 0x2c208ec4dd140a 0x15fc1428281043e 0x172c2ac82670332) (w 0x244399842d00f2 0x47412e85b50dfa 0xa2c02f87110ed2 0x198c3ad80450c86)) (q (w 0xf4342802b140a 0x44a015c0b300a6 0x17e38886e7128a 0x1b9c388810f1249) (w 0x90c19983228167 0x13ac2768419093e 0x156c2ab878d0b7e 0x44e076890b123e))) (q (q (w 0xfaa08ec0010a6d 0x419441658002 0x6a60008596831f 0x14c20dfc0011031) (w 0x43f241c58002 0x79600083048397 0xa0a0c0010281 0x402740038002)) (q (w 0x7a6000837e809f 0xe9a0bfc00102fd 0x401d41f58002 0x81e00083e28077) (w 0x15a210fc0010b31 0xa8c25c40018002 0x8b607583b88447 0x1482118c4d907e9)))) (q (q (q (w 0x374389423381d6 0x826280820881bb 0x14ca11bc4ff05e5 0x13640c5424b89b2) (w 0x93e00c84828317 0x24fa12dc22d1099 0x1a22137c0851002 0x248a139c85b1142)) (q (w 0x1db2140c83b010a 0x1b9438786fb05fe 0x9fc00042858ede 0x8740e281be8517) (w 0x5a10ec26110ee 0x9ec44e4291911e 0xa6e0b883ba8527 0x8615580210559))) (q (q (w 0x1062040c0810615 0x20143ec839f0f4a 0xa154c5890b1e 0x7404c8047001a) (w 0x341eb81e8855b 0x25c20c841d066a 0x15e42a787d90132 0xd9c130891f003a)) (q (w 0x20f4c0770212 0x106420e800d0156 0x1f6404c80ed0f82 0x1dc084854f0a7e) (w 0xf5c24987e8801b 0x7140c782210156 0x1ac2a385490ade 0xce400780490712))))) (q (q (q (q (w 0x90c0848099012e 0xccc10e804e8093 0x1074055801307ae 0x172407687c10832) (w 0x1242a585510aae 0x21e427682630486 0x7a400685f30af2 0x361db810900ee)) (q (w 0x280a024c8d50875 0x464027c7c30b42 0x1f5c501418f81f6 0x45407d86550f86) (w 0x3ec0c7804f0242 0x5b40218048809f 0x6cc56986cb03f6 0x10e20a80fb009e))) (q (q (w 0x13e00c820b0539 0x235402782970495 0x214c10685450b26 0x2d2c08a80fb0cc2) (w 0x10c5a58b530086 0x10c5a58621082a 0x13e3208043823e 0x1f0c50141159696)) (q (w 0x3ec2d08115023f 0x45608c841515a6 0x10e20a80430235 0x466345810f0e2d) (w 0x17ac06f899109d9 0xe842d788050af6 0x5413f807d0856 0x1dc48f411b8032)))) (q (q (q (w 0x1ae4500412184fe 0x1eec44d82b0831f 0x87610d81208417 0x88645a87c5065d) (w 0x90e38480ad0ddd 0x8020fbc1f715a5 0x198a100c019053e 0xda424b429d9476)) (q (w 0x524250427d84fa 0x634279429f8296 0x1d520c6c1db03ba 0xcc2cd41198232) (w 0xac64a3801683bb 0xa7a177c1ff002d 0x8dc562429f82a6 0x8de00c86e50246))) (q (q (w 0x1962179c4170cb1 0x7d41d04305810a 0x4c13241f587ca 0x2142ab857313e6) (w 0xc5e20a8348862b 0xc8e0fe877103b1 0x6c418d82750cb1 0xcfc18b81d9034e)) (q (w 0x1bec320873100fa 0x64372852f0a12 0x18841ad88f88363 0xc8c3b481b103f6) (w 0x1f418b804f0a5e 0x6437286410e62 0x6c626c83870856 0x31437d821d0d05)))))))) (q (q (q (q (q (q (w 0x3161e888ad0136 0x21d42bd8abf0df5 0xc0425485af0ede 0x1f413f86811316) (w 0xc6e00c86e50c82 0xc6c1af80c50b8d 0x14b4398833f009e 0x6c43b686ff0236)) (q (w 0x643728641062e 0x10642088782818b 0x13c37f80c507a6 0x6c43b6827f062e) (w 0x1b94320873100fa 0xad40ec40c58032 0x11442d581910916 0x7f42778a67160a))) (q (q (w 0x1f40628741009e 0x1db400c86e50c82 0x13c412849e8237 0x1d0432080190dca) (w 0x87a0d8c731018a 0x16ac1ab88a9042e 0x14bc27f830f0436 0x6c43b780270df6)) (q (w 0x1db408d876909b2 0x3143a0804f0eae 0x1b94320873100fa 0x2bfc10f411b8032) (w 0x13b419a800f030a 0x17ac04c80df10e2 0x20142a8857b0b7e 0x1f44b388f90b5e)))) (q (q (q (w 0x13c3ab811b04fe 0x1cc406287410382 0xd2400c86e50c82 0x102447b40c5882a) (w 0x31442981870456 0x2ad4562411b8032 0x31409388530a8a 0x2b410d81128363)) (q (w 0x1a0c03b800d03d2 0x13c3ab86a70362 0xedc00c86e504fe 0x1984320811b0eda) (w 0xd1428781648227 0x13b420c83850666 0x7443c685bf10f2 0x3b40a0855b0aae))) (q (q (w 0x9fc485891f0ffa 0xd520a0c077076e 0x2ad42af8ac50402 0x13c43c88530bea) (w 0x46c3b680c5002e 0x64372868300ee 0x73c01841b18c82 0xe40f2854700d6)) (q (w 0x5c02784150d4e 0x46c3b6827f018a 0x190400c86e500ee 0x3c0004031814a) (w 0x264131841d0832 0x155c2a687e10b7e 0x61db827f0ab6 0x6c425984b10061))))) (q (q (q (q (w 0x407886610ede 0x5c08981410152 0x1d5c08d876d018a 0x1b9434180770d4e) (w 0xc602786410032 0xff41c7805701c9 0xd5401882f91456 0x50404d80a90002)) (q (w 0x5c02787570d4e 0x198408d876d018a 0x1a0c03b81130e82 0x632080190dca) (w 0x153c29f80470005 0xd9c2bc801d0072 0x1a8410a812104c2 0x1a0c03b80010df6))) (q (q (w 0x31400b804f0d4e 0xedc00c86e504fe 0x1984320811b0eda 0x1832000c1130e82) (w 0x1412001c573157e 0xe2b98003157e 0x44c3a0865f0001 0x174c23240018cc2)) (q (w 0xe1400ec1850352 0x21e42768335068a 0x17ac04c841d0832 0xedc13f854b0b7e) (w 0x5c02787570006 0x46c3b6827f018a 0xe00c86e50c82 0x5cc3b78a4b0e61)))) (q (q (q (w 0x9fc0278573157e 0x1b94320811b0eda 0xc600187410032 0xce41a283d50039) (w 0x26420e841909da 0xc42a585bf0bd6 0x13c3ab80030e82 0x1b9413f80c5002e)) (q (w 0x46c3b683b70032 0x28d406e40038c82 0xef405b876f160a 0x1a9c3a0800d0d06) (w 0x1b9413f804f0eae 0x46c3b683b70032 0x1bec00086610c82 0xb1c19f81a4803b))) (q (q (w 0x1bec00e85090182 0xbc40ad80c50006 0x1cc2000c6610002 0x1b94000800380fa) (w 0x1902000c6410032 0xe00c86e50006 0x41ed86ff0e81 0x20144b38730803b)) (q (w 0xedc00e84190b7e 0x1b94320811b0eda 0x1cc200ec04f0032 0x10643cb85bf1312) (w 0x1db400183b704fe 0x6437286410236 0x22d2018c01d009e 0x15fc04b80d701b2)))))) (q (q (q (q (q (w 0x2afc2bc85750a9e 0xe401386fa8073 0x7401883e90ede 0x9fc1db80010006) (w 0x1b94320811b0eda 0xcba000c04f0032 0x1644001c527059a 0x10743cc85c90952)) (q (w 0x17ac4808790803b 0x2afc2b980318b12 0x12043b484e304ba 0xe6000870f009e) (w 0x138c000804f0061 0x7e423280168063 0x140c4de404782ea 0x282c0bd844e80af))) (q (q (w 0x11c56280570df6 0x6a409185d3091e 0x113419983450ede 0x21dc20e84a90956) (w 0x1e343ec84eb09da 0x16242c6858f0ae6 0x12043b483d30eae 0x11e000870f009e)) (q (w 0x552018c5730061 0x71c0bb85350ad6 0x1d5c353821b1416 0x13c24087690062) (w 0x8fc12e80010e1e 0x1bec281815e80af 0x13c240876900ae 0x25c202bc0010e1e)))) (q (q (q (w 0xf4c0ad8057069a 0x6ac16684810ed2 0x11c3c8870f065e 0x402784e304ba) (w 0xad410a82c880af 0x5c2ec897104fa 0x14242758a250bd6 0xa1425582d90182)) (q (w 0x48c3b78b051096 0xb343ab86a7158a 0x11c3c8832f0356 0x12043b4803109c6) (w 0x974000870f009e 0x19c3c8403180ae 0x402784e304ba 0x11c24087690062))) (q (q (w 0xc6000870f009e 0x1c243a480db0e75 0x68400b40478cb6 0x19e2b2885880af) (w 0x1ae3d58ad5139d 0x35203bc1830e8d 0x90c22140c185aa 0x1a5400640c58e12)) (q (w 0xaec056843106ea 0x3661b289ad0886 0x36436e83050de9 0x36e31c818281b3) (w 0x37649f82ad13e5 0x32072c5c5093d 0x1be4102867301a6 0x175a006c6d50d2a))))) (q (q (q (q (w 0x1b7436a8671015a 0x3c145411384fe 0x16fc04c82630832 0x201405485510af6) (w 0x1ef449289c30b5e 0x5064028404801f 0x25c15680d70831 0x20142af85510b7e)) (q (w 0x24942ae800f0b5e 0x19d2007c27f0f7a 0x25642214097818a 0x64c36e86710daa) (w 0x1d2204bc0970032 0x16bc2fa818311a6 0x35e1ec843e818b 0x1f843ff8293073d))) (q (q (w 0x2ac0bf41558f1a 0x157c2a8827911d6 0x1bbc34a86f90b22 0x60c54685af0daa) (w 0x16240bf40ab80f2 0x15cc054854f0a7e 0x86c55f891f0af2 0x1c2436e86f504f2)) (q (w 0x1e4055869f0e7a 0x1342d181be80f3 0x19c454686d4809b 0x46e08d874c8157) (w 0x15b20bbc951002d 0x1cea0b4c169023a 0x27c40a417b8f26 0x1ffc0aa807682ff)))) (q (q (w 0x26aa03bc7ff0e5e 0xa3a0c2c785075a 0x87c40a41a18d7a 0x2141b280ad0ec2) (w 0x204c23383ad0756 0x84c3a141a98446 0x6c60428b868357 0x1a120e3c0530b35)) (q (w 0x19d4344885b0902 0x7660428a8c83a3 0x1b9438787ad0df5 0x1eac38141e98e82) (w 0x109a0fcc7490dda 0x2018802 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12952879201),(1,6490997546395279665962955886223392),(3,139104932995288),(4,98967590600851),(5,842267698989522990),(6,304929225997024846431265278018394616430617),(7,1349331213576586159108472994733549093354938390),(10,1491030),(11,1425454),(12,1581239),(13,76473782579687363916177523),(14,344407298161287727258536014921942505545760),(16,1414163272303001611),(17,131953476337832),(18,14564114486),(19,16980123835),(21,131956496031856),(22,6899870500373311791134),(23,704545),(24,299616250035522591037837475895),(25,8855450546118566215735),(28,2454456320291001043248023547076630),(29,13903901385238838151036934),(30,131952066846832),(31,16846184635),(32,1121531562716274869),(33,12885696545),(35,623989487689375270816709279792),(36,7121235942205115662496),(37,41210611604508805926315721856813498400),(38,6936866365004294652356235629264968),(39,7114334241),(40,2028471242300489109506482273075206),(41,131956093378672),(43,102815948431406),(45,11806208973589176360985),(46,29318849468124207614500886),(47,41210936123061253803760776063729524762),(48,284745856257174233466464870422),(49,12987588814962026578032),(51,15033966688),(52,819742553893199926),(53,2535600816705940878207542775513119),(55,299607786041985620508739362830),(56,16107913306),(58,15975668589031089176608),(59,8539508527290380033782078744485910),(60,36225357568351563639451569706118668313),(61,626472622134502461034737270899),(63,15385102504420222361626),(64,284745856294081232413839851546),(68,100613031985198),(69,10604437643),(72,8855301948774091194429),(73,4612122915974116999197),(74,11806208971389616201745),(75,306290355464649167980447840779882201350169),(83,1135042360658837619),(85,30908242691770971038228546022875070486),(87,136905573720233),(88,11584848044704326213661),(89,4868253728861743787808588166324250),(90,87421711728779),(92,986393883255758912),(96,309521584070535900715809177632),(98,71783423479384008735369059903935291414),(100,34759975013185411417948182),(101,986391685037899935),(104,139103322202272),(106,309521584070535900715876286496),(107,37783175050993312446734368),(108,19915034025682685633074108308614576469651168108566),(109,284753715345052498620337020950),(110,214036185039945394703035726201010019436605648744423446),(111,11437526309087280939033),(112,1135030266030686301),(113,1107986675685015690),(114,309514329630174497402702463008),(116,12214255649),(121,126034796857414182844719159),(133,105563720646689),(134,12987016787981636984849),(136,157786093346842),(137,4422025862302632822464569986719769),(138,9664471073),(139,56523739139064219654430750),(140,9298167925029865488417),(141,136904231624810),(142,1823976541990764550),(143,96218006151306),(144,36572035410388216220696601),(145,139104395567159),(149,1135012671697158205),(150,104576695600647841765367834),(152,1112489175263993910),(157,284745856257169717222252421142),(158,101167352135726),(160,103674280907581917520723993),(161,12618689958979406848022),(162,11208376458),(163,37783174906860529969782809),(164,12013682826),(165,15234908298),(166,14905419600110310195234),(167,9150693078024833876106),(168,11611029642),(169,12147900554),(170,1042382087327481035551121268758),(171,4868318102953192130084776423186457),(172,299610809352780439751368302624),(174,8265010643114658218017),(175,9335178533709792379061),(176,503638508511097502809284319162434658304034),(178,307039356319764441765379637276),(179,623997649045466828586660135068),(180,13904122840753210646413318),(181,95667175546895),(183,124257096310953),(185,2072690),(187,132502762373166),(189,8265123232001669980187),(190,1116992769119412278),(191,27808651527870649867673622),(192,33853797089752859659304994),(193,12618090910408166268950),(194,9150666047622319120471),(195,1121528813534494894),(196,626472924587557009098223911094),(197,1121528812863365295),(198,101716906598566),(199,100617462079638),(200,1121523863517569138),(201,123707273224246),(203,1121520017105748125),(205,136904298463389),(206,9150422796064212107291),(208,74962256271178172066029683),(210,95669055742090),(211,102266125508746),(212,528159444072965375772687990017689989152799),(213,4868318083307114444611828096360480),(214,1085473625216540847),(215,1532018),(216,93695994163116321102151711),(217,123158188507169),(218,16846266539),(219,123158188490785),(221,16712081581),(222,37781108803955435071840278),(223,1747451636638908488),(226,1751918947952836614),(227,131956093304944),(229,15089702383366206349318),(230,160950341171325654495018565647),(232,5030631850959625915637973905571870),(233,102816619585674),(234,1072109273214080734491128037431),(235,1072108970797933207916078432278),(236,284753715345052498620269723679),(238,8855450541170763890743),(242,14351832620417824284678),(243,7870367244415686452791706793541649),(244,5801308946536808517059803033034783),(246,864770300876505137),(247,106114617548960),(248,12802558334100885135386),(249,869291496851112093),(250,1010262439826583786834803482646),(251,8264938578374533824545),(252,5801393134317497750423480742182943),(256,123709554950301),(257,34760011924706101771321366),(259,2535548817784198423395765091368994),(260,1139534415481421978),(261,6369444191265950461862153529212954),(264,106114751733806),(265,36574175444400187866800160),(267,26106216547),(268,139104395944109),(270,299616248301339463385859964953),(272,299616248522722925113529073690),(274,74355800923858062089019507),(275,12281446446),(278,123155771564063),(279,1121499123901980838),(280,136905372745894),(281,981886983817388059),(282,36574286156377732552253472),(283,76473450412166855472857194),(284,8265123215508995792923),(285,16644964472),(286,1544801199621603384),(288,71946777714159531832689697108019986472),(289,8043645209524696244251),(290,136351656190009),(291,16913408167),(293,1121528810447405224),(295,136351723962506),(297,15101263905),(298,9298276029017134923869),(301,554663031141388825649828298783),(303,14698569875),(307,19647258430245742634549270),(308,1080925487582421023),(309,3914940843157395123115444261830678),(310,136904365695145),(311,3210102794233623863322),(312,74357534931311790071791766),(313,41210611604507597074156980532410581022),(320,1080963976730959895),(322,792357796619728951528634794016),(328,102265722585134),(332,1108009764892524713),(333,132503433502865),(334,16107405340),(335,76171551124786450099421298),(336,14631157850),(338,15101288664),(339,72842392727663139342254109),(340,6511272518986199554197715287277590),(344,132502560841774),(348,34759975013185410209931293),(349,36573843362474465589395478),(350,101167352111155),(363,10588976087196683132960),(365,123617277192009961460531234),(370,3357676749022323531798),(374,767579045237236939775961128998),(375,132503030603822),(377,2332717292898298866860227270467606),(379,9150566931048664883227),(381,119861331779699),(382,39881383673095563170409568009854836768),(383,96718677800160054364004384),(384,37783396492984790827851801),(387,16913399932),(393,121510666330227),(394,124824800856404757194203143),(396,1116995523670524024),(401,9261387053815729496239),(402,160949132097927575430135726094),(403,16980386008),(406,72842245135696150887923737),(407,11806461178467179749408),(408,1736908),(411,8264929570068720001055),(420,15033253977),(424,136904298438801),(425,102266863739018),(433,4868238865723254535751849076211744),(437,1135043460572610649),(438,103375628089504463476408338),(440,990912325082046578),(441,837756398619541537),(444,119860928594035),(446,925720),(448,14698340466),(449,11408883751),(451,16711901298),(454,1196170),(456,931007081019835621766788350008),(457,12215107607),(458,12214255663),(484,299616551602849651702133833759),(485,859166961513258265664530341919),(487,16980386013),(494,10670530583),(502,104576695600647841765384221),(503,15101305051),(508,9335169526510470668403),(511,26296534919090934823247901),(512,15101304989),(513,136904298930380),(514,124528251295934270784405529),(517,16980353181),(519,1135030266232520860),(521,309520072913274905323253260317),(525,139105067204698),(532,94905288935630121780789279),(533,1859699),(537,9335178538109181329612),(539,98968060395688),(541,810744701695393960),(543,34760196396652087829258272),(545,299616249482075199291347124249),(547,123709823656081),(548,1134992875118633051),(553,1008909131405549664),(554,58278478815287),(555,1085495066498539680),(556,9150693078024834056358),(557,393702715667657787947958591520),(560,16644841632),(563,9150593986729276547159),(566,8855504620655008465011),(567,842273747646120104),(568,138554640236765),(575,37783101264017565484982304),(576,36574175444400737622622240),(584,136905372475567),(590,138005152817266),(591,12987070831177367224352),(599,98967590625448),(604,1523798),(606,132503836164269),(607,1121528810648805490),(608,9335065929973333475361),(609,1080963973643952151),(610,12765664863547799822362),(613,66497856869814173953056908),(614,136904298946777),(615,139104597270716),(618,98967791960232),(619,16712130674),(622,2023538),(632,29319808829438023770046493),(634,103371201177208933120147543),(637,9150449853955188408377),(638,12482723887),(639,16980598898),(642,16846119026),(643,1135045109437907059),(645,134704335569011),(648,12987052816778589241376),(652,98967590600871),(653,136904768766118),(654,132506319249577),(655,1085466478256726191),(657,391225626700386098492039684126),(660,15101304992),(669,1107989424464371878),(670,8121040985),(671,3514655),(672,3547451),(673,7121294495597542572193),(679,3514649),(680,3547417),(681,11812519982),(682,15100797085),(683,3383583),(687,3547423),(688,136904298733725),(689,14832844938),(690,123158255755360),(691,123709756252305),(696,11806461178465904492561),(697,3383607),(699,26296202859679909463449614),(701,3547447),(702,3383611),(703,3416379),(704,16174678191),(706,14020088512500852293692),(707,86871217618974),(712,3547457),(714,9187347839653310316574),(717,131951194357872),(720,87971601817739),(723,16174817387),(725,284755528881373903497283764246),(726,3514711),(728,3383643),(732,136905372663992),(734,136349240868984),(739,9799024746),(743,16980041842),(744,74960522106096258303525032),(746,309520072027714081350872203293),(748,3383667),(749,3416435),(750,3247018800380387835926),(753,16980336823),(755,16913473777),(764,16510574706),(766,3416445),(767,3394610769566388969494),(771,309519768837001462063827255318),(772,76473782579684614801621107),(776,414381199336292374),(780,132502896591017),(782,1121528811319795872),(786,1012672734756945604285275889698),(787,9150233627837700759567),(790,2920951736641185593540425841631257),(791,139103322202328),(799,98967590600728),(807,9150666048727602757678),(812,34759864332723168586686486),(818,16174669993),(820,1135026963334570077),(822,11806208973589243494429),(828,34759864332723168586686489),(838,136351924822074),(841,100065357152310),(843,102264380407866),(844,105562915291200),(845,849264650346164774728439889952),(846,4464630027627574779929),(850,66499000725603519577890954),(852,299610809168213914324107051039),(854,9224214307853307166858),(855,76473708689116182483411059),(857,36574286205931623916429337),(861,1126003273486229651),(866,309514329630174497402702397472),(868,9297978754048064987190),(869,106114617491601),(871,75564800543959236167942259),(873,37782916774043986778521632),(884,1103481976277581939),(895,1794162),(899,75564763627946491797192819),(902,9334894774494520754291),(917,10588994101595125514272),(918,26296202859679909463449626),(924,131956428636249),(930,16913457393),(943,1558314196654317597),(947,15237528551280588808214),(955,9150598470542459920441),(960,9150593972441799458873),(961,36574286124867380379582496),(962,1117024664016519257),(963,10551947470165694996502),(964,10603585566),(966,3449209),(967,3088705),(968,96723216019022085041291296),(970,11745435793),(971,36574286124867380446691360),(976,16644833369),(977,66527567552569),(979,136354474958935),(980,8855419025868775497821),(981,86441553801713007995387935),(983,8855301932278463569979),(984,65587804796810836253736992),(985,37782289463144991374442527),(986,1008911880251637793),(987,16107651130),(990,1540284404713578521),(991,36574286156395326617550880),(995,15101075615),(996,127558516924591),(997,8154325639884241059904),(998,12282363950),(1000,19647258394216945615552526),(1002,1139513522008596634),(1004,3514721),(1006,29319845686888028321480733),(1007,132504104591526),(1008,3449143),(1011,117269494144196338226946082),(1013,702640713820807199),(1014,2580767),(1015,37783211917454912755327005),(1017,16912449583),(1018,36574286084320138514333728),(1019,2629943),(1020,19647073926779507122053142),(1021,2810167),(1023,3449175),(1025,157785824878614),(1026,3383639),(1028,1085473625619013777),(1030,139104395993248),(1031,123158187483167),(1033,1117015865104736310),(1034,27808651527870649867649046),(1035,27506272499027047348428829),(1039,1126002722790916142),(1040,13651153631026661179442),(1041,16980558011),(1045,1425432),(1046,50478224155869445255217178),(1047,16980558043),(1048,3416411),(1049,453138950417373309717425946650),(1051,136905372442797),(1053,16107421726),(1055,1108013066850001065),(1059,9261130318940826394688),(1063,102816149790859),(1065,1966254),(1067,15033172015),(1068,15033811040),(1069,9150449851754554531870),(1070,981863889644036127),(1072,37783211994006760236449824),(1074,37783396492986989851140125),(1075,11806208973589042167833),(1076,9298010295746184970396),(1080,12987052816778924843040),(1085,9298275992726473170974),(1086,385048),(1087,16174817455),(1089,1116998267818156087),(1091,309519770017737215563647942678),(1093,4464580488031405129753),(1095,102266326794378),(1096,136343804387383),(1097,19647258443765338347929626),(1098,1126002723327918234),(1100,11806461178466844147744),(1109,1139548157295632477),(1111,12685009069),(1112,11745444009),(1113,102266326794395),(1114,11585073225236054728730),(1116,981871589849776161),(1117,16175136817),(1118,8265123232005697019962),(1120,1396207697464320022),(1121,12282314798),(1123,3691241495),(1126,74960116241692341310070841),(1130,106115020226720),(1131,86871888756769),(1135,123705729695889),(1137,136904365760681),(1139,29319808829440772280672285),(1143,138554640236748),(1146,136346555850807),(1147,16712081584),(1149,136905574121656),(1150,1117015865373171770),(1151,16174096433),(1153,931027632500050764523907579929),(1158,10551803340134145040406),(1165,120407261962397),(1169,16107618358),(1170,3247018800379179819034),(1171,12885426223),(1177,29319808829438021958082586),(1178,1112517212877742250),(1179,132504104607790),(1182,15101296729),(1183,10551929453568162258970),(1185,102815948218414),(1186,9150666030035837517881),(1190,136905574195416),(1193,11437373169657520209951),(1194,309519770017737215010201083926),(1197,124528251295933721028591641),(1200,1008911880117420065),(1202,8043618185727237677083),(1203,1540297598853111833),(1204,409875950441480218),(1205,123709823361169),(1206,123708816728209),(1207,1008911880251736097),(1212,16645005529),(1213,136354543141076),(1214,63475320946338467375382675),(1216,299616249518986732073845473305),(1217,2048249),(1219,1121502422638174368),(1229,13652184952592550150194),(1230,1855580357618237472),(1232,135804719145014),(1233,1008911882129981473),(1234,1819479540909793286),(1235,4543710409148386094868209466605594),(1237,16643981425),(1241,16643981359),(1242,11806479192865622130720),(1244,11806479192865622065184),(1245,1139547610493149365),(1252,10671538315),(1256,75264524164654729448087584),(1257,1126003273486385299),(1262,12215050379),(1263,227055057428562),(1265,711654512695975969),(1266,12281847872),(1267,16913408232),(1269,9297870667657008095262),(1270,12765664862997775343647),(1272,7084391984306607366177),(1273,10551929453568162258958),(1276,10738720907),(1280,101167352111254),(1281,11745247370),(1285,11437499272096421175334),(1287,56826413423925238221193367),(1288,229254349152282),(1290,309512515282083774287235506198),(1291,711654507393851420),(1293,702628068296679452),(1294,11437373169657520111647),(1297,56826413423925238221193362),(1299,810742502202261534),(1301,1139531116342124698),(1304,15200680102428179562528),(1307,1121531563521802407),(1311,56219515192568288230432806),(1314,12282290222),(1316,12416573609),(1318,136905372827824),(1319,132506252083360),(1321,517964540790104086),(1323,120407731724443),(1325,123152416579671),(1330,981884780364947479),(1337,123709756276893),(1341,824246703410618515),(1350,284753715345052498618726211606),(1354,100615985512595),(1363,9150404784419448447030),(1368,309521584070549423609117614102),(1369,106114617524393),(1370,16174817449),(1373,102266863739046),(1374,12483748015),(1375,11437499272096421175318),(1376,1139513522210095258),(1377,2398324453952576544793),(1378,98967590600810),(1379,11843201539279130247199),(1380,139103321718941),(1385,123155906691105),(1388,11806208974138932191257),(1389,16107962464),(1391,58277807513623),(1394,215421213946507966182341214239),(1395,240186664156269352916145717279),(1398,123708011438234),(1410,1135026959979126877),(1411,136905574195384),(1416,1540350377290588247),(1420,139104932995277),(1424,12765583798204147130397),(1425,16107003928),(1426,10551803340134145040398),(1428,10551974491763392094230),(1432,1080987068757049377),(1434,1966127),(1435,9150566947541339070491),(1436,136352328237113),(1438,16107700288),(1439,15033311328),(1441,131945757876279),(1443,16980074679),(1445,1425515),(1446,981871586695659553),(1447,105563720744993),(1450,2398346975798534291481),(1455,1121502421832769696),(1456,8265010643115799986209),(1457,11807033199941621514272),(1459,102816082649234),(1461,53497365842395795596451862),(1462,11812552750),(1465,284752505349182113926925770781),(1466,170979964411926),(1467,1932107468168167511),(1468,1558308699096408090),(1471,11409866798),(1473,864791189852258327),(1477,34760233285631685872205855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522864 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219411081930ca1 0x634500420585aa 0xf6416b87aa843f 0x79e0e281e68447) (w 0x63e0b8818f043d 0x22d210fc2d30441 0x1c54375877b05aa 0x8fe03988328457)) (q (w 0x285421482750579 0x8fc3c385590afe 0x18d211fc0ad05aa 0x190210ec6d7043a) (w 0x1db425c80ad0886 0x9f655e8b4b0df6 0x163422688bb0619 0x1c0447e81550576))) (q (q (w 0x18ca145c4b9010a 0xa2c19383a500f2 0x1b5427d84b906ca 0xb9203cc27d0dde) (w 0xa2e1b286eb010a 0xeb410d827b134d 0x2b407589691026 0xeb40ec428f86ca)) (q (w 0xa3c36b870b0527 0x764012428b8516 0x12e41458327074a 0x29c03cc27d00f2) (w 0x8fc00b40a789c2 0x1c3c3b7823f8f66 0x12e4359863284fb 0x1c0436a87030956)))) (q (q (q (w 0x12e2145c0a700f2 0x8ac2c1853f0f56 0x1cb2115c0ad0dd6 0x814376821b04f6) (w 0x8161b280ad051e 0x81436b806b0e2d 0x29c145822b0972 0x2d2a035c17300f2)) (q (w 0x9f203cc6fb157a 0x1ac03c8abd1696 0x29e402896680f3 0x1c0436a832d0c65) (w 0x81603c84b90dde 0x8ae1b589250dd9 0x1bac12a81110f55 0x28442e04111815a))) (q (q (w 0x1b7c1ec849f04fb 0x2852145c0ad1026 0x444145827b010a 0x1c2a088c0ad0456) (w 0x1b5c38b87150446 0x256c32441118222 0x7e63bd81f90aae 0x88e0c982a70ca1)) (q (w 0x88c04282451429 0x259c31a41f983f2 0x1c543d5855b0ffe 0x1ac08881f90dae) (w 0x1ae10280790972 0xa8203cc95b0c75 0x139a088c06b157a 0x77c22689b90f1e))))) (q (q (q (q (w 0x7e6255848d0912 0x1e344dc88ff09cd 0x144c30286010b22 0x12ac16a81f908be) (w 0x254c2b9807883f3 0x1c243a3827b0972 0x1bd408886dd0436 0x8160b9807980d6)) (q (w 0x72e0e585a506d9 0x24fc50e80a50026 0x201425c8a6500de 0xbfc2c485570ae6) (w 0x1e4102874905aa 0x1d1c08886dd04f6 0x1ac34f86f50e12 0x3ec23081b280d7))) (q (q (w 0x1602035c06b01d6 0x4cc564406f83fe 0x44621581a080f3 0x214a0ffc06b0f6d) (w 0xeb425c41118222 0x4460358110840b 0x7645c582170351 0x86c3a984b906ca)) (q (w 0x9ec49141a98dd6 0x25a4137817c842f 0x7fc05684b906ca 0x5f603580710222) (w 0xe94100422b901e 0x285c31980ad12d2 0xbc07d80eb06ca 0x8ac0be81070202)))) (q (q (q (w 0x5f60be81070c76 0x1bbc12189e50439 0x156427280f28403 0x12e40ec87ab0e5a) (w 0x3a41e58b7881e7 0x1c44100802f0222 0x1c2412186ef0e2a 0x223a088c06b02fa)) (q (w 0xc1a045c18f0116 0x1ac3db823f02e6 0x5f603580710222 0x63e36f88130901) (w 0x1d3c25c87850165 0x7fc056817d00d6 0x8061098b3e8167 0x26ac25c8217031e))) (q (q (w 0x2ce0be806b0166 0x101c19389790a4d 0x1ebc16a877509fe 0x1ac25c805f059a) (w 0x7fc056817d0222 0x7b4186405f8166 0xa743b7858900f2 0xffc2398a150aae)) (q (w 0x85c49180850f56 0x2cc02f89ab0972 0x1c40be806b03fe 0x17e0358b3d00d6) (w 0x9a203cc1710115 0x17c035810706fa 0x181a02fc06b167a 0x552035c755010a)))))) (q (q (q (q (q (w 0x26c1e8408b810a 0x1f2c0de86548167 0x41e20a83c107e6 0x1bda088c0fb0845) (w 0x81a0bec70110e2 0x17d41ac85910ae2 0x139c3df80d50f06 0x1c0c11284ab04ea)) (q (w 0x5c44178615089a 0x1a5c5a5829b0f92 0x1c0437b86fb11fa 0x138419f86f90d2a) (w 0xd4c5a5418f8856 0x38a0ffc33f0eda 0x38e2708171044a 0xf040b2837b0661))) (q (q (w 0x73459241718a1a 0x27418585890aae 0x3c404181e4839b 0x3be3f381c901de) (w 0x9d414480e31055 0xcfc1a940f1867e 0x77c16981cc83cb 0x1134199848f02e2)) (q (w 0x21c428884ed068a 0x5c61d685c90bea 0xc2418682cf01dd 0xfe40b885910abe) (w 0x79400b8b4b0ede 0xeb40c780f10182 0x302077c1ff0972 0x38c3b280f184ea)))) (q (q (q (w 0x13843ab8b4b105e 0x38c07886b482e3 0x3bc3538b4b105e 0x138419f83ad02e2) (w 0x38e0ff84b9031e 0xcfc071835310b1 0x38c0d0885281c7 0x97c51540e38856)) (q (w 0xcfc2de80bd817a 0x4744d281b081df 0x16240548573062a 0x3c610d830b0102) (w 0x3c20b8c1df0b01 0x9dc0b88081014a 0x1dec16a86eb0d62 0x199c077877b0c0e))) (q (q (w 0x86c25c808500ba 0x1db437584771696 0x17c07187010ea6 0x13ac16688aa81df) (w 0x170c2fa832f02fa 0x21404581d70b1a 0x140410c81a70972 0x7d2078c8fd067e)) (q (w 0x12e40428a1d0c4a 0x1a6c2c8857b061a 0x35427587970bea 0x2d2c07887030956) (w 0x1bec47e86d509f6 0x38c37c86950dee 0x1a4a078c0ef00be 0xcfc1698651017a))))) (q (q (q (q (w 0x2ca40088b2482e3 0x67c2ab814d023a 0xc2c44985890332 0x1a940af4011813a) (w 0x123423488cd0662 0xcfc43883d30cca 0x79c01d411d8a02 0x2c941578083003e)) (q (w 0x16442af85411652 0x440ef811d0b92 0x11405e8651013a 0xa0c143833f0d26) (w 0x5c413d86910dc2 0x1b9401284771696 0x3c425c878104f6 0x17c1fc80ef01c6))) (q (q (w 0xeb404280388023 0xe7200fc74d0dca 0xd140b280b10926 0x13b443885110666) (w 0x15f4402878d0fb2 0x16242c6858f095a 0x1b840b883090fea 0x12e41d6850d0782)) (q (w 0x21c417985108107 0x2c6042808b0b86 0x20e25c83ad0106 0x28ac2c4850b0005) (w 0x26c2b983fd017a 0x2dcc4d389530cba 0x140407586df0436 0x3c425c80110106)))) (q (q (q (w 0xe077805f01c6 0x4602f80e30489 0xeb406080b10dd9 0x20c03586de8107) (w 0x3c425c80030022 0xe02f80e301de 0x7c008c473038d 0x1edc25c823b04f6)) (q (w 0xcfc07180031246 0xe07581b300be 0x7e38784770111 0x1ae1d6809d1249) (w 0x1c5c2558b390791 0xeb40358655017a 0x1b5c10d86990972 0x1bbc02f833f003e))) (q (q (w 0x6cc001870b0e2a 0x1bfc02f400381d6 0x11dc11340038006 0xfbc088401f8e1e) (w 0x20e2b3866080d7 0x302044c5e300bd 0x1bec3b6876f0512 0x2af400b847710fa)) (q (w 0x2241f7841f074a 0x1ac00f800300be 0x17c1c0805f0006 0x75c2fa8902803f) (w 0x18cc0458b4b0b1a 0x231c32c87010df6 0x1abc25c81a71672 0xcfc3178025074a))))))) (q (q (q (q (q (q (w 0x22600f800300be 0x7b43c840b18f6e 0x15cc23981330b12 0x2dcc55f81dd053a) (w 0x248c042823b04f6 0x34404484b90162 0xc00f805f067e 0x154406e408982e6)) (q (w 0x2142fa855b0c66 0x12e416e84eb0116 0x13ec38180d50956 0xe941e086950e02) (w 0x2241f7841f004a 0x2c600f800300be 0x15cc3bd84050c91 0x2ce446382610c0e))) (q (q (w 0xe9401280b10436 0xc02f83ef083e 0x248a068c01f0112 0x26aa06ac0d1003e) (w 0xc1a06ec94504f6 0x21405880dd0c0e 0x7c06884b901aa 0x22602f86ff0112)) (q (w 0x99c3db809d0539 0x2ce432c40b18256 0x41c042841f074a 0xc10d84b9010a) (w 0x22436b86ef00be 0x7e02f86ff003e 0x3ac5a783f30221 0xe02f8003003e)))) (q (q (q (w 0x7e2b9857d0415 0x7e202fc45f10c1 0xf642ff4089927a 0x35624e852e81a3) (w 0x37613b81eb0619 0x9d4254805f1499 0x16e44a6818b05aa 0x1a9a02fc0250dda)) (q (w 0x4fc0b440e388e6 0xfbc21040ef82f2 0x159400b40f1826e 0x2940778264820f) (w 0x39a077c21b157e 0x3c4313411d869e 0x21fc02940f1874a 0x45a584731406))) (q (q (w 0x94152412b867e 0x7720a6c0190dbe 0x23d45a584730fbe 0x6c40afc163067e) (w 0x27cc2bb855b0fc2 0x19c25c814d0436 0x20c0b541658256 0x2dd40d840839696)) (q (w 0x2434041888f02c6 0x19c0a68085067e 0x6c40af8abe8107 0x214041855b0fc2) (w 0x4ac03384b9029a 0x286c333408382ca 0x6c42bc853f121a 0x5c09a888f02c6))))) (q (q (q (q (w 0x20c1d280f1084a 0x21419f806702ca 0x1bfc25c812b029a 0x11340b18a3e8107) (w 0x2d2c0fe848f03b6 0x6436a86fb0f6e 0x20e04187010972 0x3c6042880313e5)) (q (w 0xec2bc87d90219 0xee05280a901de 0x2a32009c0130bb9 0x6440986dd0726) (w 0x1dca054c41501d6 0x24fa077c7430526 0x4c34f88030076 0x86c04280f103b2))) (q (q (w 0x119c1d681a88027 0x3bc23984750026 0x105400c84b90152 0x248a009c7b70106) (w 0x1cac3d5403b8032 0x10540388307030a 0x1cf4007863a8153 0x21459b80ad0d3e)) (q (w 0xec0b980a8801f 0x1edc00980830972 0x1b741c980aa8027 0x105407580191026) (w 0x9fc06c403b8972 0x2cdc05683ad0c76 0x21400c81fd04d6 0x2a45a580008153)))) (q (q (q (w 0x12e404180130076 0xec2d386fa8077 0xe4c07640138026 0x1bb424f85c90abe) (w 0x204c36e896502e6 0x105404180eb0032 0x3c49240138026 0x105400987a70106)) (q (w 0x44c006400f8972 0x3c38086f50c66 0x20c07580190972 0x2604318400d882a) (w 0x259420f84b907a6 0x9437586df0dba 0x48443e400f8032 0x1db43a0821b015a))) (q (q (w 0x3c5a580170df6 0x1182007c00d0106 0x11242ff4013826a 0x2ad41e782368077) (w 0x4c042803a8153 0x2a43a086fb0972 0x3c372885310b2 0x64041800d1696)) (q (w 0x12e404b8630801f 0x6418186eb0dbe 0x2b410d80f28077 0x25e03887b70476) (w 0x9fc55f857b0189 0x2a6042863b076a 0x20c00680970075 0x2034054409781d6)))))) (q (q (q (q (q (w 0x8cc0bd80ad026a 0x12e4042826b166e 0x3ac041800d0076 0xee007809703fa) (w 0x18cc11984430971 0x1bd437b8a4f026a 0x25c0fe803b0e02 0xee007800d0106)) (q (w 0x17fa006c00d00cd 0x25e038829d07c2 0x3404283070026 0x20c49181730972) (w 0x21fc3db803b0032 0x4408d400d801e 0x6f2007c33f001a 0x86c2b0829d118e))) (q (q (w 0x20bc3db8923060e 0x3426c8019001e 0x2b41b2826e801f 0x3c00c80711246) (w 0x14ba007c7b70972 0x6421581870646 0x34007801189b2 0xee0688564801f)) (q (w 0xa0401d8561012d 0x1edc37f807101d6 0x214c0b983070032 0xee25c800f001a) (w 0x2d2c55a81bb1589 0x3c24884510322 0x1bda006c00d0076 0x7ec569400f86e6)))) (q (q (q (w 0x280a01dc0fb0642 0x1594027847300a6 0x20e429800d067e 0x29cc14e80fd0c81) (w 0x3a407d81dd08e6 0x34041833f0032 0x25e5a6873a8107 0x1e844a987fb0305)) (q (w 0x3ac04b803b04ea 0x3a410d802f010a 0x34075800f0032 0x10ea04bc08310a6) (w 0xa545b083370622 0xc0c04b803b052e 0x25e429800d01d6 0x27b2054c529088d))) (q (q (w 0xe940c185a91062 0x94c074802f010a 0x41431940ab8032 0x2ac42e40c58c2a) (w 0x3ec05480c50106 0x2162041c00d012e 0x3404bcb4b009e 0x11341c886668157)) (q (w 0x48c22b883705ea 0x2740ca8ab30876 0x17d42bf88b50556 0xb3455f81d50aea) (w 0xec18f88d504ea 0x3ac10d80ab03fa 0x64074808501f6 0x3c041800d005e))))) (q (q (q (q (w 0x80a007c00d01d6 0x8341e988b9015a 0x10945278423074a 0xbc04280fb01d6) (w 0x34035801901d2 0x293a035c00f0106 0x3ec062809d841a 0x34041800f00d6)) (q (w 0x13e027874c801f 0x159402781091645 0x21a2035c00d10a6 0x5cc18f81f3115e) (w 0x1ac05581fd0076 0x3c00680fb01d6 0x20e239862280d7 0x2ae14e87eb01fe))) (q (q (w 0x2ac056c56108c1 0x1ac00680fb0152 0x10045a587ea8157 0x3ec5278423041a) (w 0x1ae03580ab001a 0x7cc247845102cd 0x1ac297817303fa 0x3c26e800d01f6)) (q (w 0x43a6400d8156 0xa5419b863e8003 0x3ac01d8303052e 0x9fc11e8966801f) (w 0x12e438086330d1a 0x1ae0b180de8077 0x2055c1350159 0x35a056c11f1696)))) (q (q (q (w 0x12f451340c5875a 0xc8446a831f1492 0x441d8b4b03fa 0x27e405640d1801a) (w 0x199402440ad81a2 0xc72024c1fd03de 0x115c12582950082 0x34626c861d08a2)) (q (w 0x12e206cc00d1075 0xf42cd833f05fa 0x49c000801908e6 0x3ae03380ad01b2) (w 0xa74051827d0831 0x5cc33480710f0a 0x20ec3db86ff024e 0x3ac056800d08e6))) (q (q (w 0x170403140ed8002 0x1ea414e80a31422 0x1edc1c3812700e2 0x3407684731076) (w 0x19c00080eb015a 0x18c2d3800080c7 0x1db44b3864080c7 0x2b60fd801680cf)) (q (w 0x692075c14b029d 0x70410740ed8382 0x3c60d1801681df 0x5a079c16d002d) (w 0x22bc00b40fd909e 0x4364588016820b 0x5a089c935002d 0x7040c3411b835a)))))))) (q (q (q (q (q (q (q (w 0x49e13680168243 0x5a095c1c10d59 0x4c400b413589aa 0x52e30c80168263) (w 0x5a0a6c83f002d 0xb400b414f83de 0x2e605c8016805b 0x5a0afc51f002d)) (q (w 0x199400b41658532 0x5a62a1801682cf 0x5a0b5c319002d 0x2d9c00b416d8b02) (w 0x5e63ca801682e3 0x5a0bdc8b3002d 0x45c00b417d8b2a 0x1d603a8016822f))) (q (q (w 0x5a0c1c29b002d 0x7dc00b4187831a 0x12602480168317 0x5a04bc1c1012d) (w 0x1b2c00b418d9576 0x47e08f8016831f 0x5a007c00f002d 0x1bc00b405f80be)) (q (w 0x1e603c801680df 0x5a00fc01f002d 0x53c28c401796be 0x5e4056818f11aa) (w 0x53e2fa84ea815b 0x41c07d80ad0229 0x18e031809700c6 0x2b607a8029023d)))) (q (q (q (w 0x11440dd81910495 0x18c3e380d8822b 0x326064807081b3 0x1a0a0bcc07302c6) (w 0x3606c800d0b4e 0x18c006812f08c1 0x2ad40088114801b 0x7a006c0d9001a)) (q (w 0x132008cabf07ba 0x1fd42c48385100a 0x7e13d832f02b2 0x3ec026c5290845) (w 0x10d4217849680c7 0x42c4b68b4e81b3 0x268a08ac4c10806 0x65c088412f801a))) (q (q (w 0x4a40cd411181f6 0x190c13c80e4831f 0x4445a741918e72 0x1eac3f684288223) (w 0xc243fb8952832f 0x66e04d82a88333 0x74205cc0b90ce9 0x67e344867d075a)) (q (w 0x2d20d0c1ab0e8d 0x68439d40b593ba 0xb4c24280808343 0x1e1433382f70096) (w 0x6841b2800d040a 0x199a025c25d002a 0x12c1b184f10426 0x97400a81a106ca))))) (q (q (q (q (w 0x197411c821e8097 0x1c2a025c04b0ea6 0x1fec13140438086 0x37606e81608103) (w 0x25520b0c3d913a1 0x19820d0c6351706 0x19020d1c64100b6 0x3459e41a580fa)) (q (w 0x6ae19d84328353 0x6b600a8b11064d 0x166c19f80b50095 0x8ec3db8201007a) (w 0x5400680031076 0x4a448d404b84ba 0x4ec06d829d00e2 0x9ec320853d00fa))) (q (q (w 0xa720d8c25d002a 0x130c2cd813b016a 0x6c423980330c86 0x8ec41d80150096) (w 0x6a412e800d0006 0x162406e40338f6e 0x15cc16782d10bb6 0x86c4a981990aea)) (q (w 0x11cc3ab86a708aa 0xcc00a84e30a1a 0x20ec12e81a90f6e 0x37628081aa8097) (w 0x374038873903b1 0x1d3c02e829d0816 0x5441d82810096 0x6a43db821b0066)))) (q (q (q (w 0x28c0f8405d84ba 0x9e403e80da81bb 0x97400a86410692 0x24406e8b2081b7) (w 0x2d43db800d053a 0x11cc3a7803d0b36 0x14bc20d836501b6 0xcc00a84d900ba)) (q (w 0xf612e81a90f6e 0xcfc038893d03b1 0x20ec02581dd079e 0xf412e87b7002a) (w 0x160c2d681ac8097 0xa7416980a3116a 0x12c297818f0836 0x1edc01984d9007a))) (q (q (w 0x2b6a019c1a904ba 0x20ec001810f022a 0xcfc0bc403d801a 0x3d408f80f702f6) (w 0xbc3db821b007a 0xbe0d4803301f6 0xdf4019c33f038d 0x51c00a819700e2)) (q (w 0xbc183825d1076 0x3459e87b70436 0x116c13c837c807b 0xf422d82790c86) (w 0x3459e802f060e 0x11cc598403d8f6e 0x444001404b809e 0x176006804b1076)))))) (q (q (q (q (q (w 0x3dc04d882d02f5 0xb5410d805d01ea 0x3ec18387b7167a 0x2cd4006802f007a) (w 0x1cc460817a805f 0x2460178172807b 0x3d2027c473009d 0xf607d80f7007a)) (q (w 0xc1a06dc00d0095 0x66c13340dd8122 0x28c2087c2d5136a 0x7a4582855708fe) (w 0x11cc16a825d001a 0x190413c810e822b 0x21408a85050692 0x37423980150122))) (q (q (w 0x97401787b70352 0x1b4c23e87dc821f 0x45616a83e908fe 0x58c09281ed0ff1) (w 0x1904148811f00fa 0x1a0c08a829d016a 0x342398015021e 0x3740d487b704ba)) (q (w 0xcc0c88070821f 0x6a43db80dd021e 0x36e06d8b3515b6 0x47a06ec4cd083d) (w 0x52087c1290b42 0x1c2033c25d00ce 0x19c239875f0066 0x20142d8810f053a)))) (q (q (q (w 0xc1c11d82ff0b12 0x1edc00680031076 0xce04881a901b6 0x29401a88050395) (w 0x2d543e88a150b12 0x7b4310827915b2 0xb5423980e30c82 0x3740ab4035860e)) (q (w 0xd4420080350c86 0x541408307001a 0x244019883b04ba 0xbc3db80db0352) (w 0xd45a180b0806b 0x3441d80150502 0xd604881a904ba 0x68c2c485b1078d))) (q (q (w 0x162c02d40a58146 0x2942398a110c86 0x1c414e80a307c2 0xd418385f9021e) (w 0x135c04881a90f6e 0x2cd406d8033005e 0x2b2019c05d005f 0x2cd4019802f01f6)) (q (w 0xce0bd80f8805f 0x97431a869d0029 0x5cc00687150dde 0x58c5b58b6c806b) (w 0x22f202dc291034e 0x16c20c80b5067e 0x5403e81550b86 0x1bdc09788fd0c66))))) (q (q (q (q (w 0xd4017812304ba 0x3400186730e02 0x54053840480bb 0x203407d86330d1a) (w 0xd412e870100ba 0xccc0df405d805e 0x1e3400e81c509da 0xf4c1f383850142)) (q (w 0x8843fa858d010e 0xb4c336806102b2 0x161c02280bd0c96 0x19ac42d8501067e) (w 0xd400a82050cfe 0x17400680030d12 0xb440c0401d84ba 0x15e42d684f4808b))) (q (q (w 0x216c2a9816305da 0x9743448015040a 0x2460068003003a 0xc342c4880509e9) (w 0x1ed400e809103be 0x1a24102801500de 0xc12e867d10b6 0x760178035001a)) (q (w 0x9ec10d85730021 0xc340ef816c8023 0x9ec01780110b12 0x7402e80350123) (w 0x16c05a86668143 0x2ce4323807d00c2 0x97400680a1002a 0x17401a802f0246)))) (q (q (q (w 0x164046405b803a 0x16c07d80f701ea 0x101200ec25d003a 0xe9431583930ece) (w 0x1740178035064e 0x1a2412e885b003a 0x203202dc00d0006 0x74017805b01f6)) (q (w 0xd402e809100b7 0x541d2867880c3 0x20343bb83270c8e 0x174017825d00c2) (w 0x74031805b003a 0xc3c4401d82e6 0x5202dc01d001a 0x5cc12e8039034a))) (q (q (w 0x1db4102876d1106 0x3423b88570df6 0x20140334039803a 0x4a40d1805d8b12) (w 0xd423b86fb101a 0xbc01c805b003a 0x282c13a8b06803b 0x146c1258163098e)) (q (w 0x1144091842b024e 0x1f404087bc806b 0x18ea01cc6f70c66 0xd433c857916ee) (w 0x9d426780150072 0x1044a68b07074a 0x5340b1824b098e 0x974215851b0242))))))) (q (q (q (q (q (q (w 0x7422884d90246 0x62201ac173005e 0x13642288b190806 0xbc12e800d006a) (w 0x224401e401d803a 0xf61778a4e806b 0x2e438481a10029 0x1c3c38b870b08ee)) (q (w 0x34001801d04ba 0x18cc34d89668083 0x23f42558797002a 0x1c0c38084fb0dee) (w 0x104006801d04ba 0x192403e82f280b7 0x542df851110e2 0x1dec345827b0022))) (q (q (w 0x142008c25d0eaa 0x208443083470762 0x67425585850182 0xaac01080d9027e) (w 0x17642fe8a0b116a 0x162c04385730afa 0xc4da86070b12 0x224416a821b001a)) (q (w 0x7412e8011002a 0x16c020800d0006 0x220c10280c08023 0x11dc42b876f0eda) (w 0x34020805b0022 0x2b408c4011803a 0x25c07d801d001a 0x10603787b48043)))) (q (q (q (w 0x26c03f4051812e 0x14401a80f50aea 0x4bc021802105aa 0xbc00880fb012e) (w 0x1ac1484011801a 0x1d7c32a80b50c6a 0x17242df857b0b62 0x2e43848015093e)) (q (w 0x1c5433a870b040a 0x7412e86ef0e2e 0xe202dc00d0006 0x5405a829102c6) (w 0x19cc47e80930ca6 0x97438184fb0dee 0x16c0068003003a 0x219c19a80448073))) (q (q (w 0x162404c8511065e 0x15e42b9854f0fb2 0x9ec06f888b0ff2 0x2774148404580fa) (w 0x1140b180618066 0x1a2c10280150c92 0x97435a87550ef6 0xc017801d08f2)) (q (w 0x11601c805b001a 0x541a28333003d 0x1f64276841d0832 0x16342c780e50f1a) (w 0x19fc33e89b5040a 0xc12e885b0d12 0x11416a8011001a 0x3e200fc05b0072))))) (q (q (q (q (w 0x1cc31d803314ae 0x162440283a10f7a 0x2ce43d089b501ca 0x16c01c8045002a) (w 0x7e00f825d001a 0x162440289670c79 0x7c3c08753136a 0x16c01c8045002a)) (q (w 0xa7a00fc25d001a 0xf4c282833f06e2 0x24c20c87410cc2 0x163c10287d901ca) (w 0x1dbc142876d1106 0x11dc42b870f0df6 0x3400e825d003e 0x2582008c01109ba))) (q (q (w 0x5140ca85a10562 0x26c0bd8059055e 0x15d407a80f70afe 0x4bc02182d5006a) (w 0x3ec04b802100a2 0x46006802f0022 0x744f3844d0075 0x259c315401f805e)) (q (w 0x26d42c48805002a 0x216c34486750d16 0x34001801d04ba 0x1114030401f803e) (w 0xbc00e825d13ce 0x174142401f803e 0x3412e801f08ee 0x3ec230401f803a)))) (q (q (q (w 0x179c008801f0043 0x248c008c02f003a 0x7e522818c803b 0x1e4074401d803a) (w 0x5ec07a402f8022 0x3ec0748a45005e 0x94003805e805f 0x1cc0a083a2800f)) (q (w 0x1944034863101f2 0xce36e836509e2 0x20bc3768b390181 0x12e436f88130066) (w 0xc33881310dd6 0x7436b86d5000e 0x141a019c011001a 0xcc20f8327079a))) (q (q (w 0xc33881310a5e 0x1b5c00e8025000e 0x1e00886d5001a 0x1b7c1028b3901c9) (w 0x1bb436a800d0dae 0x1b7c0b080110dd6 0x5cc36e86ed0446 0x1b5400384dd0bf2)) (q (w 0x74008800d0dae 0x4440d94007803e 0x440178006803b 0x340018789000f) (w 0x1b9423b80068007 0x2cd4003401f8022 0x1c0068926805f 0x1dbc3d180c08067)))))) (q (q (q (q (q (w 0x20bc01984770df6 0x7c2708007040a 0x101201ac0071366 0xe61b2864113be) (w 0xcc01782050972 0x1c23b80350e82 0x1c42b80071366 0x7c27085f9006b)) (q (w 0x78c0e182408077 0x1b1407285c903c2 0x2c143b7841905aa 0x443ab86fb0e82) (w 0x340038205124e 0x272403983a08087 0x173c23b8042808b 0xec01a801f000e))) (q (q (w 0xd600388571366 0x1fca01dc4fd000d 0x1c41783ef0112 0xbc01d803309c2) (w 0x1d0201dc035003e 0xe9425c84770072 0xcc01d8507064e 0xd4003802f0a5e)) (q (w 0x1dba019c01f09c2 0x11dc3a08661054e 0xe042aa84fd124e 0x7c01985cf005e) (w 0xd40018007001a 0x93a003c0071366 0x3ec0db8a7b0b42 0x1c07d80e9009a)))) (q (q (q (w 0xe008800d0006 0x1462003c33d0661 0x10ac11888e30376 0x11444f384511376) (w 0x360178003003e 0x92c28e80d5015d 0x136c00681bb097e 0xe0178003003e)) (q (w 0xa006c03d0215 0x40c01640118546 0x3a00fc00313c6 0x8a4001400f8212) (w 0xbe16f8002805b 0xa019c2e90005 0x33c001403585ce 0xee06680028073))) (q (q (w 0xa01ec0c70005 0x2dc0014043817e 0x16615f800280a3 0xa02dc0c30005) (w 0x2ec001405d85c6 0x186161800280bf 0xa031c2c50005 0xb2c00140678a06)) (q (w 0x1ae160800280d3 0xa03cc5090005 0x15c001407f856e 0x206078800280af) (w 0xa043c2e10005 0xbac00140898566 0x24607e8002811b 0xa049c8470005))))) (q (q (q (q (w 0x6bc00140979046 0x2864e980028133 0xa051c0cb0005 0x288c00140a5941e) (w 0x2b640f8002814f 0xa057c46f0005 0x2b04001407b80f6 0x2d64a180028163)) (q (w 0xa05bc4530005 0x4ac00140b993e2 0x2f65a380028177 0xa05fc6cf0005) (w 0x11b400140c18d76 0x31e11780028187 0xa065c7070005 0x202400140cd8e1a))) (q (q (w 0x3560b48002819f 0xa06cc2710005 0x225400140db930e 0x37e0b5800281bb) (w 0xa071c1710005 0x440be400b8016 0x39608b80028023 0xa013c0270005)) (q (w 0xfc00140e983a6 0xe3ea8002807f 0x2b4078c10d0269 0x34e069801e815b) (w 0x1ed4008800f020d 0x10c02f8152801f 0x3de26d80968023 0x1ea056c0dd0159)))) (q (q (q (w 0x14b405f407b8112 0x2fe05488d68113 0x12ba006c0fb0019 0x5e02b80db002e) (w 0x182207ec9eb0ce9 0x1e41f8820906de 0x11cc0008b3c8207 0x54491823b0402)) (q (w 0x221a027c053009e 0xa040388307030a 0x14e00a8027020e 0xa741ec8003060d) (w 0x1d3c3c288e70b56 0xa040388b3d0402 0x14c0cf89230476 0x1740ae4053802a))) (q (q (w 0x12c08380d3053a 0x154a025c04f00a6 0x13e25780f30422 0x15c03c8063005e) (w 0xd94180864080a7 0x8ec0388473060e 0x5401380531246 0x8d2029c04b0056)) (q (w 0x9ec255886108f6 0x248c59e823b060e 0xcec16680c30206 0x30e015807900c6) (w 0xa74166809f04cd 0xe033800300c6 0xc1838ab10c81 0x1c459e847304f6))))))))) (q (q (q (q (q (q (q (w 0x248c11d883b0502 0xac00a80530186 0x38c02580210096 0x21c28c40038132) (w 0x287441d404b805e 0x9ec00a85890ae6 0x11640b180df065e 0xd428c405382ca)) (q (w 0x4040724035811a 0x2cf40298035053a 0x59449184590096 0x1ac296803f059a) (w 0x13a001c00300d2 0x15c00180e3005a 0x38c016807a8097 0x53a027c0570006))) (q (q (w 0x9ec255878500ea 0x8ec59e83070402 0x266a029c0151246 0x1d416d85e10b9a) (w 0x12ac35387570332 0x2cf4183847304f6 0xac491823b1076 0x5d4079804f00a6)) (q (w 0x38c00a802d095e 0x12c0018057042a 0x840c585528057 0x38c01684af01e6) (w 0x264001802b00ae 0x12e03b855a8057 0x85449182810191 0x59422c8163002a)))) (q (q (q (w 0xc056852d00f2 0x10da001c42b0056 0xae03380cd01ba 0x1232001c0030131) (w 0x35408d8063036a 0x2ad40248937095e 0xc22027c0570006 0x1d142974053958e)) (q (w 0xc0b384af0162 0x119c023406380ae 0x1d41c98a5280eb 0x132c4bd801501c2) (w 0xd041a7832b0696 0x1e403f816d03be 0x13c04080b100c6 0x38c02b8167095e))) (q (q (w 0x12bc071802d0006 0x13e02b800302ce 0x3ec024800d0081 0x19c01580688083) (w 0x18e06a80488057 0x5fa01ac03516fd 0x1954384809307c2 0x14a03ac0790e2e)) (q (w 0x21403a827b0706 0x1944553841280a7 0x14c36b86ed0dba 0x1754325405380f2) (w 0x216c33d868b10f6 0x14c06f407b8cea 0x18c00a803500f6 0x1a40358079059a))))) (q (q (q (q (w 0x13c001814b0056 0x18c08d85d080d3 0x13c001814b126e 0x21e03c80ac80c7) (w 0x57c2978113091d 0x35c36f408d81ba 0x5dc21b40ad9026 0x24c41040c38296)) (q (w 0x176c2c488990e2e 0x21413285750ae6 0x2b605680148127 0x24c37686dd0326) (w 0x2dfc048816303be 0x854061802d02a6 0x148a049c0df002a 0x24c338867b10f6))) (q (q (w 0x1d2049c0df002a 0x2db203ac6d7010a 0x9ec1308573133a 0x14c03a86c9010a) (w 0x192c16e807a80a7 0x24c02986750d16 0x23400a821501be 0xac0348063010e)) (q (w 0x10402780030296 0x1e12001c0990006 0x156c59e808b0402 0xae00a8923127e) (w 0x94042804b127d 0x540158327074a 0xec04d802b9076 0x106013800301c6)))) (q (q (q (w 0x1c41b283e11029 0x12e00a8393060e 0xc1c03888310259 0x20ea027c93f0ab2) (w 0x104025c29d0096 0x8ec071805f0076 0x248a020c0030136 0x14e14e883b009e)) (q (w 0x2cf407d80bf020d 0xa7400f883b0202 0xc02080e300be 0xc01d80e28083) (w 0x156c3d0807680c7 0x24ca034c93f010a 0x19444d086df06ca 0x1a600a80690dba))) (q (q (w 0x24ca00dc01b0681 0x192c33e8365075a 0x6c03486890cf6 0x20404d8027012e) (w 0x17c031801500b2 0x6e001804101c6 0x24dc2978441091d 0x20c4262846680d3)) (q (w 0x2142ac855b00ee 0x2b436e4077927e 0x5407080770dda 0x1ee220847080ef) (w 0x14bc03d81390845 0x1dc07e827280f7 0x6c034807b01c2 0x1bc071801500be)))))) (q (q (q (q (q (w 0x10400180590136 0x17c071401b80c6 0x3ec024800d12de 0x26400180410036) (w 0x171c239859a8037 0xc01d80390083 0x17c02180408073 0x37c013802a8083)) (q (w 0xc04d801b0072 0x26c00a804100a6 0x3aa015c0390006 0x52201cc05f0086) (w 0xcc03080a10052 0xa603380cd01e2 0xc014824716fd 0x222014c01b0056))) (q (q (w 0x4601c801100ba 0x3fc05480830fd5 0xa7400f883b020e 0xa400d80fb0022) (w 0x8405b40118006 0xc0088b4f0172 0x343da40038052 0xc02482b1001b)) (q (w 0x26400d802901f6 0x193c0b787cc8007 0x4401f852e8023 0x1cda008c00309c2) (w 0x50c1df841f0722 0x20143c6832b0696 0xc342c4858d0682 0x1e4006816d03be)))) (q (q (q (w 0x1cc06082750306 0x36429d8153027a 0x112c25780af089a 0x15c040842b0a3a) (w 0x25c52282270032 0x230c00184e10022 0x25f2001c0990006 0x4741a0400d85f6)) (q (w 0x1b404780650626 0x4603f8079005a 0xa7400dc09f009d 0x544918071003f) (w 0x20ec26c852f00f2 0xa7400d883a8053 0xa200dc92300e2 0x2c4040852f0022))) (q (q (w 0x49c25780e3005a 0xc21584d900ae 0xa603389828023 0x3ec00b801d0005) (w 0x260a008c0030022 0x46001801100b2 0xc00bc0791305 0x29c08280228057)) (q (w 0xfc00184d902ca 0x23ea011c0110196 0x1ba41248033888a 0x13640b2803500d6) (w 0xe65bf80cb007e 0xa5403586e90065 0xe6a017cb7f005e 0xb3412b825b0f62))))) (q (q (q (q (w 0x9400f80468067 0x1ac126839b074a 0x38441d80750066 0x7e2648015081e) (w 0x132400f8403146d 0xe401780070656 0x54c04881df16fe 0x136406583790046)) (q (w 0xac00880030052 0x6e42b180e6800f 0x10ac0b2803516da 0xd4035805509b2) (w 0x136421581650012 0x1401580110006 0x6c00a4005800e 0xac00280030052))) (q (q (w 0x96400684f8800b 0xb4035825704a2 0xc26c8007000a 0x104002c02b0022) (w 0xc01480170096 0x3c2002c0050136 0x158446b4007816a 0xc003800f0222)) (q (w 0x72003c011000a 0x1c00180fb01b6 0xa42f38099000a 0xa340c340058006) (w 0xc0028a45018e 0x3e408280a48007 0x16c01e8150800b 0x56c02b80050006)))) (q (q (q (w 0x1604c80030016 0xc00580571185 0x132001c099000a 0x2b0c3204005826e) (w 0x11dc0e781c90e1e 0xa003c0270006 0x2b7c1924009966a 0x9c23b870f1106)) (q (w 0xc00380090242 0xe5400187890856 0x1fdc5b140078006 0x22440e781c904c6) (w 0x1d54354877a8017 0x31438a400d8e2e 0x1d1a007c7090e16 0x2b92008c73b0d52))) (q (q (w 0xd94308825504f6 0x214006800f0022 0x205c0998654801b 0x2c384861706ca) (w 0x220c192400b809a 0x2b9a007c4770e1e 0x72442b870f1106 0x2140078477039e)) (q (w 0xc2158121002a 0xe2c05989248023 0xfbc198841f074a 0x5403c80110676) (w 0x73c0e4800c8023 0xdc008800b002a 0x1c0048121001e 0xc2158015010a))))))) (q (q (q (q (w 0x623b80008017 0x14bc19d844111dd 0x36004800700f2 0x1dbc3a083ed0cc1) (w 0x27cc2ac84771062 0x182c15c861a801f 0x2ac0078037000a 0x54005800d0002)) (q (w 0xc3c480070006 0x22002c003072a 0x1e00280f70bce 0x1e419f80e90175) (w 0xec2e3400b8006 0x18b2006c33f0016 0x1004320853d12d6 0x3143f788570cc2))) (q (q (w 0x12ac006874106ca 0x1c3c39880bd0ede 0xc00384770eda 0xc3c480050032) (w 0x8b40678ad2800b 0x360d98004800f 0x1400681110041 0x3ec0688012801b)) (q (w 0x34003809d11ae 0x1e2400280fb0012 0x1440db40058006 0x360908002800f) (w 0xcfc3b7812301d9 0xb343a084ab0146 0xc40ac843f0f06 0x34441876d075a)))) (q (q (q (w 0x10ac42b86e50e1e 0x11dc0048005002a 0x296c21f40098006 0x1cc43a080bd160a) (w 0x11dc00488570016 0xf42e340098006 0x11dc004800500b6 0x3ec07a40098006)) (q (w 0x1400480070017 0x1c0008002800f 0x163429e81548003 0x48403e80950eda) (w 0x1c3c32086210dca 0xc00a8477166a 0x1400088df0856 0x6ec28e80ee800f))) (q (q (w 0x10ac0018b3511ee 0x26002800111be 0x14f44ad88050089 0x1904398876d0b8e) (w 0x2a5423b8b350e1e 0x1400180070012 0x457680048007 0x400580028003)) (w 0xf41c64001800a 0x264002800100b6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  intro h55 h59 h61 h71 h76 h95 h97 h103 h104 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u2 := Z3893
  have u66 := Z3894
  have u101 := (R (R (R (R u103 (R Z2008 u71 71) 103) u104 104) u111 111) u119 119)
  have u99 := (R (R (R (R u103 (R Z2009 u71 71) 103) u104 104) u111 111) u119 119)
  have u35 := (R u99 Z1746 99)
  have u100 := (R u115 (R u103 (R u99 Z1778 99) 103) 115)
  have u107 := (R u115 (R u103 (R u99 Z1789 99) 103) 115)
  have u67 := (R u115 (R u103 (R u99 Z1791 99) 103) 115)
  have u37 := (R u101 Z1852 101)
  have good : Claims4 f s2522864 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1222,Z2368,Z3876⟩,⟨Z529,Z1406,(R u55 Z2865 55),Z3974⟩,⟨Z780,Z1551,(R u127 Z3153 127),Z4063⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3593,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1260,(R (R Z2484 u111 111) u128 128),(R Z3913 u117 117)⟩,⟨Z626,(R Z1446 u76 76),Z2960,Z3998⟩,⟨Z796,(R (R Z1657 u95 95) u128 128),Z3221,Z4095⟩,⟨Z1051,(R (R (R Z2195 u35 35) u47 47) u59 59),Z3690,Z1051⟩⟩,⟨⟨(R Z400 u71 71),(R u18 Z1290 18),(R u115 (R u99 Z2628 99) 115),(R (R Z3935 u76 76) u117 117)⟩,⟨Z654,(R Z1494 u95 95),Z2997,(R Z4023 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u101 (R Z1903 u97 97) 101) u117 117),Z3339,(R Z4128 u117 117)⟩,⟨Z1129,Z2276,Z3759,Z1129⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),Z2755,(R Z3956 u117 117)⟩,⟨Z718,Z1528,(R u127 (R u115 Z3062 115) 127),Z4042⟩,⟨(R u82 (R Z916 u66 66) 82),Z2065,Z3488,Z4149⟩,⟨Z1184,Z2339,Z3841,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1226,Z2374,(R Z3895 u76 76)⟩,⟨Z550,Z1413,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3979⟩,⟨Z784,(R (R Z1629 u31 31) u64 64),(R u127 Z3166 127),Z4069⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3614,(R u82 Z998 82)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z1267,Z2488,(R Z3918 u76 76)⟩,⟨Z632,Z1464,Z2965,(R Z4008 u117 117)⟩,⟨Z807,(R u34 (R Z1729 u2 2) 34),(R Z3227 u128 128),(R Z4114 u107 107)⟩,⟨(R u18 Z1082 18),Z2227,Z3718,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1316 82),(R u115 (R u99 Z2640 99) 115),(R Z3939 u76 76)⟩,⟨Z659,Z1498,Z3007,Z4027⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1924 34),Z3417,Z4132⟩,⟨(R u55 Z1139 55),(R (R (R Z2302 u37 37) u47 47) u61 61),Z3764,(R u55 Z1139 55)⟩⟩,⟨⟨(R Z483 u2 2),Z1377,Z2794,Z3960⟩,⟨Z723,Z1533,(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨(R Z940 u51 51),Z2086,Z3496,(R Z4158 u117 117)⟩,⟨Z1199,Z2345,Z3854,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1231,Z2379,Z3900⟩,⟨(R (R Z564 u67 67) u107 107),Z1427,Z2912,Z3983⟩,⟨Z788,Z1643,(R (R Z3198 u61 61) u64 64),Z4075⟩,⟨(R u82 Z1010 82),(R u98 Z2154 98),Z3619,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1277,(R u34 (R u18 Z2557 18) 34),(R Z3923 u76 76)⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),Z2977,Z4013⟩,⟨Z817,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100),Z3317,(R (R Z4119 u107 107) u117 117)⟩,⟨(R u82 Z1107 82),Z2231,Z3733,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1325 82),(R u115 Z2678 115),Z3944⟩,⟨Z669,Z1502,Z3015,Z4032⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z3439,Z4138⟩,⟨Z1156,(R Z2325 u111 111),Z3794,Z1156⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z1392 u95 95),(R Z2804 u117 117),Z3964⟩,⟨(R (R Z749 u31 31) u47 47),Z1538,Z3106,Z4051⟩,⟨(R u115 Z961 115),Z2109,Z3560,Z4162⟩,⟨Z1211,Z2358,Z3861,Z1211⟩⟩⟩,⟨⟨⟨Z159,Z1247,(R (R Z2458 u47 47) u64 64),(R Z3907 u107 107)⟩,⟨Z590,(R Z1441 u76 76),(R (R Z2935 u59 59) u61 61),Z3988⟩,⟨Z792,(R Z1653 u95 95),Z3208,(R Z4081 u107 107)⟩,⟨Z1032,(R u98 Z2163 98),Z3635,Z1032⟩⟩,⟨⟨Z317,Z1285,(R u98 (R u82 Z2583 82) 98),(R (R Z3929 u76 76) u107 107)⟩,⟨Z648,Z1483,Z2991,Z4017⟩,⟨(R Z824 u76 76),(R u34 Z1815 34),Z3327,(R Z4123 u107 107)⟩,⟨(R u82 Z1114 82),Z2261,Z3741,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u82 Z1332 82),(R Z2699 u100 100),(R Z3950 u107 107)⟩,⟨Z690,Z1513,(R u127 (R u115 Z3049 115) 127),Z4036⟩,⟨(R u82 Z909 82),Z2029,Z3462,(R Z4144 u117 117)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2332,Z3833,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z519,Z1400,Z2859,(R Z3970 u107 107)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1542,(R Z3120 u128 128),Z4057⟩,⟨(R u18 Z972 18),(R (R Z2116 u97 97) u107 107),Z3578,Z4166⟩,⟨Z1215,Z2363,Z3868,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1223,Z2369,Z3878⟩,⟨Z530,Z1407,(R u55 Z2866 55),(R Z3976 u117 117)⟩,⟨Z781,Z1606,(R u127 Z3154 127),Z4064⟩,⟨(R u18 Z985 18),(R u34 Z2132 34),Z3595,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1262,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3914⟩,⟨Z628,Z1447,Z2961,Z4000⟩,⟨Z797,(R u34 (R u1 Z1668 1) 34),(R Z3224 u128 128),Z4097⟩,⟨Z1063,(R (R (R Z2196 u35 35) u47 47) u59 59),Z3697,Z1063⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R u18 Z1297 18),(R u115 Z2629 115),(R Z3936 u76 76)⟩,⟨Z656,(R Z1495 u95 95),Z2998,Z4024⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z3385,Z4129⟩,⟨(R u55 Z1133 55),(R (R (R Z2297 u37 37) u47 47) u61 61),Z3760,(R u55 Z1133 55)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),Z2761,Z3957⟩,⟨Z719,Z1529,Z3071,Z4043⟩,⟨Z917,Z2067,Z3489,Z4150⟩,⟨Z1187,Z2341,Z3842,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z1227,Z2375,Z3896⟩,⟨(R (R (R Z560 u67 67) u76 76) u107 107),Z1421,(R (R Z2907 u119 119) u128 128),Z3980⟩,⟨Z785,(R (R Z1630 u31 31) u64 64),(R Z3175 u117 117),Z4070⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3615,(R u82 Z1000 82)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z1268,(R Z2511 u51 51),(R Z3919 u76 76)⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),Z2966,Z4009⟩,⟨Z811,(R u98 Z1739 98),(R Z3229 u128 128),(R Z4115 u107 107)⟩,⟨(R u18 Z1087 18),Z2228,Z3719,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z415 1),(R u82 Z1319 82),(R (R u115 Z2642 115) u119 119),Z3940⟩,⟨Z660,(R Z1499 u95 95),Z3010,(R Z4029 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u101 (R u98 Z1936 98) 101),Z3432,Z4134⟩,⟨(R u55 Z1142 55),Z2309,Z3765,(R u55 Z1142 55)⟩⟩,⟨⟨(R Z484 u2 2),Z1381,Z2795,Z3961⟩,⟨Z724,Z1534,(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨Z948,Z2088,Z3498,(R Z4159 u117 117)⟩,⟨Z1200,Z2354,Z3858,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1234,Z2380,Z3901⟩,⟨Z581,Z1429,Z2922,Z3984⟩,⟨Z789,Z1644,(R (R Z3199 u61 61) u64 64),Z4076⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3620,(R u82 Z1011 82)⟩⟩,⟨⟨Z302,Z1280,(R u34 (R u18 Z2560 18) 34),(R Z3924 u76 76)⟩,⟨Z645,Z1478,Z2978,Z4014⟩,⟨Z818,(R u34 Z1811 34),Z3318,(R Z4120 u107 107)⟩,⟨(R u82 Z1108 82),Z2232,Z3735,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u82 Z1328 82),(R u115 Z2680 115),Z3945⟩,⟨Z671,Z1503,Z3016,Z4033⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),Z3445,Z4139⟩,⟨(R (R Z1176 u71 71) u95 95),Z2329,Z3799,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z512,(R Z1393 u95 95),(R u63 (R u55 Z2808 55) 63),Z3965⟩,⟨(R (R Z773 u95 95) u111 111),Z1539,Z3111,(R Z4054 u107 107)⟩,⟨(R Z964 u67 67),(R (R Z2111 u97 97) u107 107),Z3572,Z4163⟩,⟨Z1212,Z2359,Z3863,Z1212⟩⟩⟩,⟨⟨⟨Z194,Z1248,(R (R Z2459 u47 47) u64 64),Z3908⟩,⟨Z618,(R Z1443 u76 76),(R (R Z2938 u59 59) u61 61),(R Z3995 u107 107)⟩,⟨Z793,(R (R Z1654 u95 95) u128 128),Z3211,Z4083⟩,⟨Z1037,Z2166,Z3637,Z1037⟩⟩,⟨⟨(R Z323 u39 39),Z1286,(R u98 (R u82 Z2586 82) 98),(R Z3930 u76 76)⟩,⟨Z650,Z1490,Z2992,Z4018⟩,⟨(R Z825 u76 76),(R u103 (R u101 Z1880 101) 103),Z3328,Z4124⟩,⟨(R u82 Z1115 82),(R (R Z2270 u100 100) u107 107),Z3745,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1337,(R u55 Z2704 55),Z3951⟩,⟨Z694,Z1515,(R u127 Z3051 127),(R Z4039 u107 107)⟩,⟨(R u82 Z910 82),Z2031,Z3463,Z4145⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2333,Z3835,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z521,Z1401,(R u55 Z2860 55),Z3971⟩,⟨Z777,Z1545,(R Z3122 u128 128),(R Z4060 u117 117)⟩,⟨(R u18 Z974 18),Z2117,Z3579,Z4167⟩,⟨Z1216,Z2364,Z3873,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1224,Z2370,Z3879⟩,⟨Z531,Z1411,(R u55 Z2869 55),Z3977⟩,⟨Z782,(R Z1627 u31 31),(R u127 Z3162 127),Z4065⟩,⟨(R u18 Z986 18),(R u34 Z2134 34),Z3596,(R u18 Z986 18)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z1264,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3915⟩,⟨Z630,Z1453,Z2962,Z4004⟩,⟨Z805,(R u34 (R u1 Z1669 1) 34),(R Z3225 u128 128),Z4099⟩,⟨(R Z1072 u117 117),Z2223,Z3706,(R Z1072 u117 117)⟩⟩,⟨⟨Z406,(R u18 Z1302 18),(R u115 (R u99 Z2630 99) 115),(R Z3937 u76 76)⟩,⟨Z657,(R Z1496 u95 95),Z3003,Z4025⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z3399,Z4130⟩,⟨Z1135,(R (R Z2299 u47 47) u61 61),Z3762,Z1135⟩⟩,⟨⟨Z455,(R (R Z1367 u31 31) u59 59),Z2776,Z3958⟩,⟨Z720,Z1530,Z3087,(R Z4045 u117 117)⟩,⟨Z922,Z2076,Z3493,Z4151⟩,⟨Z1190,Z2343,Z3848,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1228,Z2377,Z3897⟩,⟨(R (R (R Z562 u67 67) u76 76) u107 107),Z1424,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3981⟩,⟨Z786,(R (R Z1631 u31 31) u64 64),Z3177,Z4072⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3616,(R u82 Z1007 82)⟩⟩,⟨⟨Z288,Z1273,(R (R Z2539 u97 97) u117 117),(R Z3921 u76 76)⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),Z2968,Z4010⟩,⟨Z812,(R u98 Z1740 98),(R u127 Z3253 127),(R Z4116 u107 107)⟩,⟨(R u18 Z1088 18),Z2229,Z3722,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1322 82),Z2647,Z3942⟩,⟨Z663,Z1500,Z3012,Z4030⟩,⟨(R u18 (R Z900 u2 2) 18),(R u101 (R u98 Z1937 98) 101),Z3434,(R Z4136 u117 117)⟩,⟨(R u55 Z1145 55),(R u101 Z2310 101),Z3774,(R u55 Z1145 55)⟩⟩,⟨⟨Z491,(R Z1389 u95 95),(R Z2800 u117 117),Z3962⟩,⟨(R (R Z747 u31 31) u47 47),Z1535,(R (R Z3096 u59 59) u64 64),Z4049⟩,⟨(R u115 Z950 115),Z2089,Z3505,(R Z4160 u117 117)⟩,⟨Z1202,Z2356,Z3859,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,Z2435,Z3902⟩,⟨Z587,Z1433,(R (R Z2933 u59 59) u61 61),Z3985⟩,⟨Z790,Z1646,(R (R Z3200 u61 61) u64 64),Z4077⟩,⟨Z1023,(R u98 Z2158 98),Z3632,Z1023⟩⟩,⟨⟨Z305,Z1282,(R u34 (R u18 Z2561 18) 34),(R Z3925 u76 76)⟩,⟨Z646,Z1480,Z2989,Z4015⟩,⟨Z819,(R u34 Z1812 34),Z3321,(R Z4121 u107 107)⟩,⟨(R u82 Z1109 82),Z2233,Z3737,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u82 Z1329 82),(R u115 Z2682 115),Z3946⟩,⟨Z674,Z1504,Z3017,Z4034⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3458,Z4140⟩,⟨(R (R Z1177 u95 95) u119 119),Z2330,Z3816,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z513,Z1394,(R u63 (R u55 Z2815 55) 63),Z3966⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1540,(R Z3118 u128 128),Z4055⟩,⟨Z970,(R (R Z2112 u97 97) u107 107),Z3574,Z4164⟩,⟨Z1213,Z2361,Z3864,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1251,(R (R Z2460 u47 47) u64 64),Z3909⟩,⟨Z621,(R Z1444 u76 76),Z2943,(R Z3996 u107 107)⟩,⟨Z794,(R (R Z1655 u95 95) u128 128),Z3212,Z4085⟩,⟨Z1038,(R (R (R Z2191 u35 35) u47 47) u59 59),Z3639,Z1038⟩⟩,⟨⟨Z372,Z1287,(R u98 (R u82 Z2587 82) 98),(R Z3931 u76 76)⟩,⟨Z651,Z1491,Z2994,Z4019⟩,⟨(R Z829 u76 76),(R u103 (R u101 Z1882 101) 103),Z3333,Z4125⟩,⟨(R u82 Z1119 82),(R (R (R Z2271 u76 76) u100 100) u107 107),Z3756,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1341,(R u55 Z2713 55),Z3952⟩,⟨Z695,Z1516,(R u127 (R u115 Z3055 115) 127),Z4040⟩,⟨(R u82 Z912 82),(R Z2032 u39 39),Z3465,Z4146⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2335,Z3837,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z522,Z1403,(R u55 Z2862 55),Z3972⟩,⟨Z778,Z1546,(R Z3123 u128 128),Z4061⟩,⟨(R u18 Z981 18),(R u34 Z2119 34),Z3589,(R u18 Z981 18)⟩,⟨Z1217,Z2365,Z3874,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1225,Z2371,Z3881⟩,⟨Z532,Z1412,Z2898,Z3978⟩,⟨Z783,(R (R Z1628 u31 31) u64 64),(R u127 Z3163 127),(R Z4068 u107 107)⟩,⟨(R u82 Z997 82),(R u34 Z2135 34),Z3613,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1265,(R (R Z2487 u104 104) u128 128),Z3916⟩,⟨Z631,Z1455,Z2964,(R Z4007 u117 117)⟩,⟨Z806,(R u34 Z1714 34),(R Z3226 u128 128),Z4101⟩,⟨(R Z1074 u117 117),Z2224,Z3716,(R Z1074 u117 117)⟩⟩,⟨⟨(R u1 Z411 1),(R u18 Z1305 18),(R u115 (R u99 Z2636 99) 115),(R Z3938 u76 76)⟩,⟨Z658,(R Z1497 u95 95),Z3004,Z4026⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3412,Z4131⟩,⟨(R u55 Z1136 55),(R (R (R Z2300 u37 37) u47 47) u61 61),Z3763,(R u55 Z1136 55)⟩⟩,⟨⟨Z459,Z1375,Z2793,Z3959⟩,⟨Z722,Z1532,(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨Z934,Z2077,Z3495,Z4152⟩,⟨Z1196,Z2344,Z3849,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1229,Z2378,Z3899⟩,⟨(R (R (R Z563 u67 67) u76 76) u107 107),Z1425,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3982⟩,⟨Z787,(R Z1632 u64 64),Z3196,(R Z4074 u117 117)⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3618,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1274,(R u34 (R u18 Z2551 18) 34),(R Z3922 u76 76)⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),Z2971,Z4012⟩,⟨Z813,(R u98 Z1742 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R Z4117 u107 107)⟩,⟨(R u82 Z1103 82),Z2230,Z3724,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1323 82),(R Z2670 u51 51),Z3943⟩,⟨Z664,Z1501,Z3013,Z4031⟩,⟨(R u82 Z901 82),(R u101 (R u98 Z1938 98) 101),Z3437,Z4137⟩,⟨(R u55 Z1148 55),(R u101 Z2311 101),Z3793,(R u55 Z1148 55)⟩⟩,⟨⟨Z492,(R Z1390 u95 95),(R Z2802 u117 117),Z3963⟩,⟨(R (R Z748 u31 31) u47 47),Z1536,Z3101,Z4050⟩,⟨(R u115 Z952 115),Z2097,Z3553,(R Z4161 u117 117)⟩,⟨Z1210,Z2357,Z3860,Z1210⟩⟩⟩,⟨⟨⟨Z146,Z1236,Z2446,Z3903⟩,⟨Z588,Z1438,(R (R Z2934 u59 59) u61 61),Z3986⟩,⟨Z791,Z1649,(R (R Z3201 u61 61) u64 64),Z4078⟩,⟨Z1025,(R u98 Z2160 98),Z3633,Z1025⟩⟩,⟨⟨Z308,Z1283,(R u98 (R u82 Z2577 82) 98),(R Z3926 u76 76)⟩,⟨Z647,Z1482,Z2990,Z4016⟩,⟨Z823,(R u34 Z1813 34),Z3325,(R Z4122 u107 107)⟩,⟨(R u82 Z1113 82),Z2242,Z3739,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z441 65),(R u82 Z1331 82),Z2691,Z3947⟩,⟨Z678,Z1510,(R u127 Z3045 127),Z4035⟩,⟨(R u82 Z907 82),Z2028,Z3460,(R Z4143 u117 117)⟩,⟨(R (R Z1178 u71 71) u119 119),Z2331,Z3823,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨Z518,Z1399,(R u63 (R u55 Z2821 55) 63),Z3967⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1541,(R Z3119 u128 128),Z4056⟩,⟨(R u18 Z971 18),(R (R Z2114 u97 97) u107 107),Z3575,Z4165⟩,⟨Z1214,Z2362,Z3866,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1259,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3911⟩,⟨Z622,(R Z1445 u76 76),Z2956,Z3997⟩,⟨Z795,(R (R Z1656 u95 95) u128 128),Z3220,(R Z4093 u117 117)⟩,⟨Z1043,(R (R Z2193 u47 47) u59 59),Z3641,Z1043⟩⟩,⟨⟨Z378,Z1288,(R u115 (R u99 Z2623 99) 115),(R Z3933 u76 76)⟩,⟨Z652,Z1493,Z2995,Z4020⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 (R u101 Z1893 101) 103),Z3337,Z4126⟩,⟨(R u82 Z1120 82),(R (R (R Z2273 u76 76) u100 100) u107 107),Z3758,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),Z2753,Z3954⟩,⟨Z713,Z1527,(R u127 Z3057 127),Z4041⟩,⟨(R u82 Z914 82),Z2064,Z3467,Z4148⟩,⟨Z1182,Z2337,Z3840,Z1182⟩⟩,⟨⟨Z524,Z1404,(R u55 Z2863 55),Z3973⟩,⟨Z779,Z1547,(R u127 Z3151 127),Z4062⟩,⟨(R u18 Z982 18),(R u34 Z2122 34),Z3591,(R u18 Z982 18)⟩,⟨Z1218,Z2367,Z3875,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

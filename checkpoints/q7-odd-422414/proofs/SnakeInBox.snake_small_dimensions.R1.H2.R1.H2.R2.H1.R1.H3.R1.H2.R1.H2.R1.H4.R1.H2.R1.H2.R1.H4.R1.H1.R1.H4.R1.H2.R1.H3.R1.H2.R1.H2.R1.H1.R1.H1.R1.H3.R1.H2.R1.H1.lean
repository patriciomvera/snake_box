import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 25841409253391) (lf 14832836821) (lf 3490127)) (node (lf 113811198713999) (lf 31339772698647) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 32437673615379) (lf 14228750536) (lf 132506990739664) (lf 1966192)) (node (lf 56628003266567) (lf 15906611405) (lf 3383707) (lf 56628003266567))) (node (node (lf 13355835527) (lf 7583703087) (lf 118211594469526) (lf 3359079)) (node (lf 3422740499) (lf 466997) (lf 66527500754985) (lf 102265185058846)) (node (lf 120409073868947) (lf 963883583378350214) (lf 134156727894194) (lf 120409073868947)) (node (lf 7046832169) (lf 114363102445710) (lf 3309861) (lf 7046832169))) (node (node (lf 10403045515) (lf 63225878470707) (lf 990912328639266970) (lf 3408241)) (node (lf 98966516703378) (lf 846779546229620890) (lf 1630362445917274154) (lf 126456051843126)) (node (lf 10551960965571011592206) (lf 15638012041) (lf 2039929) (lf 10551960965571011592206)) (node (lf 58827831894059) (lf 941365585509941392) (lf 3359031) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 4094074931) (lf 6376054863) (lf 3219847)) (node (lf 47832446984199) (lf 1499311) (lf 13429734148749316948012) (lf 131955220676686)) (node (lf 270365) (lf 129207314768011) (lf 208914994659388) (lf 270365)) (node (lf 4094009387) (lf 133605361344659) (lf 3473729) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 1360112928808026126) (lf 14832803989) (lf 3359063)) (node (lf 113811198697607) (lf 1396146674501730326) (lf 128108608643271) (lf 128652524994576)) (node (lf 50031738740763) (lf 56630687883271) (lf 132506722107568) (lf 131956831289446)) (node (lf 127005875314855) (lf 44535523139655) (lf 3522841) (lf 127005875314855))) (node (node (lf 7305658333200028598407) (lf 7583703057) (lf 136903762043093) (lf 3539303)) (node (lf 5570453523) (lf 8120639529) (lf 136905372803303) (lf 126454441230366)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 2007157) (lf 8117288054694580748428)) (node (lf 12416524455) (lf 62127843434569) (lf 3162411) (lf 12416524455))) (node (node (lf 13624369291) (lf 11289920813158069854226) (lf 1810525) (lf 3359091)) (node (lf 3691175955) (lf 4094124061) (lf 129758144512202) (lf 113262180548666)) (node (lf 87421577519247) (lf 12175256455500821782538) (lf 1693419987324829752) (lf 87421577519247)) (node (lf 10994736881380184383498) (lf 63227757748243) (lf 3506487) (lf 10994736881380184383498))) (node (node (lf 43433863536651) (lf 7852236853) (lf 63229100089443) (lf 3539325)) (node (lf 118209782210711) (lf 4094107681) (lf 132507057627309) (lf 126458199326806)) (node (lf 368681) (lf 1053962173263995018) (lf 3187075) (lf 368681)) (node (lf 11879686315) (lf 1089990970954113170) (lf 3178821) (lf 11879686315)))) (node (node (node (lf 4764852231) (lf 11745452199) (lf 12617996333166656798742) (lf 3359067)) (node (lf 6493974569610265067656) (lf 12282388631) (lf 127558852821158) (lf 100066027552796)) (node (lf 87421711769747) (lf 127007486189767) (lf 63228563054643) (lf 136355548954736)) (node (lf 1035927981531660455) (lf 12322848423588720590862) (lf 3440927) (lf 1035927981531660455))) (node (node (lf 1138699) (lf 132503030800529) (lf 1794139) (lf 3359083)) (node (lf 12013723795) (lf 33539064487963) (lf 136905372803273) (lf 100067235512366)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 7852679253) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 132505178595533) (lf 3408175) (lf 15637815465))) (node (node (lf 95117487743115) (lf 133602810945683) (lf 121510733389981) (lf 3539315)) (node (lf 3691175943) (lf 4094124061) (lf 129207784521898) (lf 126456320278586)) (node (lf 720663361889681550) (lf 129206509478091) (lf 136905574121656) (lf 720663361889681550)) (node (lf 129205167055019) (lf 133605092925651) (lf 3440955) (lf 129205167055019))) (node (node (lf 43433863667727) (lf 12416622741) (lf 133606435250403) (lf 3441023)) (node (lf 963870386419851410) (lf 175925887434784) (lf 62129722695729) (lf 136353804124246)) (node (lf 1482925) (lf 6241787981) (lf 3285391) (lf 1482925)) (node (lf 11879686285) (lf 7852433491) (lf 3162439) (lf 11879686285)))) (node (node (node (lf 11208302727) (lf 62125695688749) (lf 118211661586583) (lf 3318163)) (node (lf 7674638256168252850312) (lf 3825655849) (lf 66528037642343) (lf 128653330300956)) (node (lf 120407060603019) (lf 127008023109831) (lf 1666395090623021106) (lf 120407060603019)) (node (lf 3288670247) (lf 113813078204559) (lf 3178789) (lf 3288670247))) (node (node (lf 2885902347) (lf 32439284441139) (lf 12765570287405265141786) (lf 3539307)) (node (lf 14161436819) (lf 1414163272303001626) (lf 1117024664621220008) (lf 113261912113206)) (node (lf 17044242358287) (lf 15638077641) (lf 136905641320661) (lf 17044242358287)) (node (lf 32438747504683) (lf 132505178595473) (lf 3211569) (lf 32438747504683))) (node (node (lf 1171471) (lf 1089973376620331187) (lf 121510263619740) (lf 3375481)) (node (lf 47832446984211) (lf 103916332548268) (lf 62129722712109) (lf 119860592590926)) (node (lf 2214846493) (lf 129206375243915) (lf 7852630077) (lf 2214846493)) (node (lf 1053944579064430763) (lf 133604958691475) (lf 3350935) (lf 1053944579064430763))) (node (node (lf 113809185431691) (lf 16443154581) (lf 1892455) (lf 85771570872336)) (node (lf 1269787) (lf 178126521466952) (lf 1657386792259289136) (lf 131956025983066)) (node (lf 56628003282983) (lf 15906480331) (lf 3449251) (lf 56628003282983)) (node (lf 1433647) (lf 14564368595) (lf 3244363) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 1360113478899417126) (lf 16443449557) (lf 3162451)) (node (lf 113810124955787) (lf 30239992635415) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 50029859659795) (lf 1630279) (lf 132506990739632) (lf 1982578)) (node (lf 56628540137479) (lf 15906480269) (lf 3211535) (lf 56628540137479))) (node (node (lf 11208417415) (lf 62125695688721) (lf 1777753) (lf 3408231)) (node (lf 5570224147) (lf 8120639541) (lf 13282160193960348811304) (lf 113260301500446)) (node (lf 120409073868939) (lf 1035941177416278150) (lf 134156727763122) (lf 120409073868939)) (node (lf 7046897705) (lf 113813011087502) (lf 3326245) (lf 7046897705))) (node (node (lf 11476787339) (lf 63225610002451) (lf 120960977617050) (lf 3457393)) (node (lf 116560313360530) (lf 1548349) (lf 1630361895557480490) (lf 128655075131446)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 1693419988130267224) (lf 10805829787)) (node (lf 58827026554891) (lf 1080978823225868432) (lf 3408183) (lf 58827026554891))) (node (node (lf 43433863553039) (lf 7852171315) (lf 6376054815) (lf 3375485)) (node (lf 118208171532435) (lf 1499295) (lf 132507057873101) (lf 136353267253326)) (node (lf 2214830097) (lf 1053962173398221003) (lf 208914457788476) (lf 2214830097)) (node (lf 7315234859) (lf 981902380739747986) (lf 3506497) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 11879702699) (lf 9003002018649834406036) (lf 3424599)) (node (lf 6420178585566483398790) (lf 1396146124410372118) (lf 128108608413863) (lf 131951059927056)) (node (lf 50031738707987) (lf 12027664488512367419398) (lf 1990771) (lf 136354877866086)) (node (lf 127005338427527) (lf 52232238784527) (lf 3244315) (lf 127005338427527))) (node (node (lf 2751602697) (lf 91882494582086001678942224) (lf 136903762043081) (lf 3178857)) (node (lf 10403094675) (lf 101717040857256) (lf 132506789404873) (lf 128653464518686)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 8121131123) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 62127843434513) (lf 3244331) (lf 15637749927))) (node (node (lf 13624500363) (lf 11289920815357093109778) (lf 6241869901) (lf 3391859)) (node (lf 2080563207) (lf 499771) (lf 129758144512170) (lf 117660227125306)) (node (lf 10671579287) (lf 12175328513094859710474) (lf 136905641238745) (lf 10671579287)) (node (lf 129204361732267) (lf 12470404365078758055954) (lf 3522871) (lf 129204361732267))) (node (node (lf 25840603750407) (lf 12416622771) (lf 194620672491619) (lf 3359103)) (node (lf 118209782145159) (lf 4094042145) (lf 130307833036972) (lf 128657222615126)) (node (lf 160532187676712) (lf 1679437) (lf 3195139) (lf 160532187676712)) (node (lf 12684992683) (lf 1744981) (lf 3227973) (lf 12684992683)))) (node (node (node (lf 2617434119) (lf 792729753094504590) (lf 12617996332616565440534) (lf 3391835)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 127558852591782) (lf 102265050841116)) (node (lf 87421711769739) (lf 113812943986823) (lf 1666395641519816786) (lf 87421711769739)) (node (lf 1035923583082487942) (lf 12322848423038629232654) (lf 3473695) (lf 1035923583082487942))) (node (node (lf 1812062219) (lf 797232803100295312) (lf 12765570287955625001034) (lf 3391851)) (node (lf 14161207443) (lf 33539064422427) (lf 136905372803241) (lf 1425454)) (node (lf 1302559) (lf 15638012103) (lf 8121131093) (lf 1302559)) (node (lf 15637881001) (lf 114912858316945) (lf 3440943) (lf 15637881001))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 121510666338508) (lf 3309941)) (node (lf 5838921751) (lf 499765) (lf 1941613) (lf 128655343566906)) (node (lf 1318945) (lf 113813212455051) (lf 136905573990584) (lf 1318945)) (node (lf 129204361715851) (lf 118211795902611) (lf 3473723) (lf 129204361715851))) (node (node (lf 81605370651179753903570950) (lf 16443187381) (lf 15705358563) (lf 3473791)) (node (lf 963870385950048390) (lf 175925887369248) (lf 1657386792527921232) (lf 1785946)) (node (lf 12081004712) (lf 7315628109) (lf 3293443) (lf 12081004712)) (node (lf 15906250925) (lf 6241853525) (lf 3211591) (lf 15906250925)))) (node (node (node (lf 13355786375) (lf 3288719401) (lf 118761685926086) (lf 3514795)) (node (lf 1204243) (lf 466999) (lf 62129454243913) (lf 131951865233436)) (node (lf 120407194820755) (lf 118211393151111) (lf 134706483716307) (lf 120407194820755)) (node (lf 3825541159) (lf 114363102478534) (lf 3195173) (lf 3825541159))) (node (node (lf 5033385995) (lf 63225610018867) (lf 121510733439179) (lf 3244397)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 1925227) (lf 117659958689846)) (node (lf 10551960966121102983190) (lf 14027399305) (lf 136905641320629) (lf 10551960966121102983190)) (node (lf 58827026571307) (lf 132505178579089) (lf 3162419) (lf 58827026571307))) (node (node (lf 17043571204107) (lf 1089971177462849682) (lf 6376087639) (lf 3424633)) (node (lf 30238650327047) (lf 1532087) (lf 7315742765) (lf 1687630)) (node (lf 2214846481) (lf 129207314800843) (lf 7852499005) (lf 2214846481)) (node (lf 1053944578930204810) (lf 133605361377491) (lf 3375425) (lf 1053944578930204810))) (node (node (lf 87420906365063) (lf 1499191) (lf 57731273482279) (lf 86871082516496)) (node (lf 32437673631771) (lf 1679561) (lf 132507057856689) (lf 136354072559706)) (node (lf 56628540153895) (lf 14832771277) (lf 3482023) (lf 56628540153895)) (node (lf 26941189349415) (lf 14832804051) (lf 3293515) (lf 26941189349415))))) (node (node (node (node (lf 1204359) (lf 1360113478899417102) (lf 14564368533) (lf 3293523)) (node (lf 113811198697611) (lf 1396146674501828646) (lf 1612345848116068390) (lf 1179664)) (node (lf 32437673615371) (lf 56630151028807) (lf 1085497268139327664) (lf 2031736)) (node (lf 10847144907794660253702) (lf 8707854109071898132620) (lf 3244303) (lf 10847144907794660253702))) (node (node (lf 13355901063) (lf 7583703085) (lf 66526426882133) (lf 3424615)) (node (lf 3422773267) (lf 8120639529) (lf 13282196222757367775272) (lf 117658348077086)) (node (lf 6862900449933387776138) (lf 1035945575462789254) (lf 1099011914909499570) (lf 6862900449933387776138)) (node (lf 89464347826477860678582280) (lf 1712209) (lf 3162407) (lf 89464347826477860678582280))) (node (node (lf 13624270987) (lf 63225878437907) (lf 120960977551514) (lf 3482023)) (node (lf 1237015) (lf 4094124085) (lf 130307900334283) (lf 131953610063926)) (node (lf 10805829783) (lf 1663051) (lf 1693419988130267192) (lf 10805829783)) (node (lf 10994520702001000833034) (lf 1728595) (lf 3424567) (lf 10994520702001000833034))) (node (node (lf 25840603750411) (lf 4094107701) (lf 6375989279) (lf 3391869)) (node (lf 118209782145171) (lf 1433759) (lf 132507057873069) (lf 119861129461846)) (node (lf 270353) (lf 981897982156300426) (lf 3129438) (lf 270353)) (node (lf 4094042157) (lf 1089988771796639890) (lf 3522881) (lf 4094042157)))) (node (node (node (lf 1543626759) (lf 97318524510351) (lf 1761367) (lf 3490135)) (node (lf 7600842263877932630150) (lf 101717107957911) (lf 127008828350631) (lf 136349106503696)) (node (lf 50031738707979) (lf 12027736546106405347334) (lf 64329148555315) (lf 131957099724906)) (node (lf 127005875298439) (lf 43435743043599) (lf 3359007) (lf 127005875298439))) (node (node (lf 92918464454791) (lf 132503030849681) (lf 119311374647496) (lf 3309929)) (node (lf 12013707411) (lf 1531963) (lf 136904835915977) (lf 131951999451166)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 66528306159701) (lf 8117414157133615939724)) (node (lf 12416589993) (lf 62127843418129) (lf 3309867) (lf 12416589993))) (node (node (lf 7453250302387237781643) (lf 133602945179827) (lf 12839352759550854397980) (lf 3424627)) (node (lf 3691241495) (lf 33539064504349) (lf 1062978719843958954) (lf 119859250413626)) (node (lf 10671579279) (lf 12175328519691929477130) (lf 136905641238713) (lf 10671579279)) (node (lf 129205167038635) (lf 12470512453668838203410) (lf 3359035) (lf 129205167038635))) (node (node (lf 43432789794823) (lf 12685058227) (lf 194621209362531) (lf 3383707)) (node (lf 819742003734659206) (lf 3825606689) (lf 131957301805228) (lf 131955757547606)) (node (lf 1417385) (lf 5436448843) (lf 3227907) (lf 1417385)) (node (lf 15906218155) (lf 5973385299) (lf 3293509) (lf 15906218155)))) (node (node (node (lf 4764917767) (lf 1450033) (lf 119311441748167) (lf 3490139)) (node (lf 7674638247921714299016) (lf 1515577) (lf 127008761233574) (lf 119857237147676)) (node (lf 120407194837147) (lf 127008023060679) (lf 1666395641519816754) (lf 120407194837147)) (node (lf 1035927981128999046) (lf 114912858300615) (lf 3490079) (lf 1035927981128999046))) (node (node (lf 2885804043) (lf 1080961229026328744) (lf 12765570287955625000986) (lf 3441003)) (node (lf 12013756563) (lf 32439015923739) (lf 1080992019110232232) (lf 131953073193006)) (node (lf 18144022454287) (lf 13490512009) (lf 8121131061) (lf 18144022454287)) (node (lf 15637749897) (lf 132505178595529) (lf 3457327) (lf 15637749897))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 121510666338460) (lf 3342709)) (node (lf 30238650327059) (lf 499757) (lf 7584194667) (lf 131953878499386)) (node (lf 2214846493) (lf 129207314784459) (lf 1121530463204868280) (lf 2214846493)) (node (lf 129205167022219) (lf 133605361361107) (lf 3506491) (lf 129205167022219))) (node (node (lf 81605370723237347941498886) (lf 12685058197) (lf 16242229475) (lf 3506559)) (node (lf 963870386419851398) (lf 175925618933792) (lf 1657386792527921200) (lf 126458467762266)) (node (lf 1368103) (lf 14027432139) (lf 3326211) (lf 1368103)) (node (lf 15906349229) (lf 7852499029) (lf 3293511) (lf 15906349229)))) (node (node (node (lf 10134610055) (lf 62125695688745) (lf 118761685926038) (lf 3162467)) (node (lf 3422724115) (lf 8120639543) (lf 62129454243881) (lf 95668115193886)) (node (lf 120407194820747) (lf 127007486173319) (lf 133605898215603) (lf 120407194820747)) (node (lf 7046766631) (lf 936862535504150670) (lf 3227941) (lf 7046766631))) (node (node (lf 11476770955) (lf 63225878454323) (lf 120410684874907) (lf 3285391)) (node (lf 10182981059645553156114) (lf 1414162721943142426) (lf 1630362445917470794) (lf 119858981978166)) (node (lf 10551960966121102983182) (lf 15638143177) (lf 134706416484532) (lf 10551960966121102983182)) (node (lf 58827831877675) (lf 132505178546321) (lf 3277107) (lf 58827831877675))) (node (node (lf 17043571204103) (lf 1482805) (lf 6376087631) (lf 3449251)) (node (lf 47830836371463) (lf 1532079) (lf 7584194637) (lf 126457662455886)) (node (lf 270367) (lf 120410416439435) (lf 208914994790492) (lf 270367)) (node (lf 1417261) (lf 120410953375891) (lf 3408193) (lf 1417261))) (node (node (lf 113809185431687) (lf 31339772796967) (lf 57731273252903) (lf 100065222246416)) (node (lf 50029859676187) (lf 1745097) (lf 132507057660081) (lf 1884262)) (node (lf 30239724199943) (lf 15906513101) (lf 3514795) (lf 30239724199943)) (node (lf 26941189349391) (lf 16443416787) (lf 3342667) (lf 26941189349391))))) (node (node (node (node (lf 1204363) (lf 1360113478899384334) (lf 16443482325) (lf 3342675)) (node (lf 113810124955783) (lf 1396146674501828630) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 50029859659787) (lf 56630687948871) (lf 132506990543024) (lf 128658296356966)) (node (lf 127005338443943) (lf 1695823) (lf 3277077) (lf 127005338443943))) (node (node (lf 13356032135) (lf 7583703081) (lf 8120901719) (lf 3457383)) (node (lf 5570256915) (lf 991289) (lf 13282196226605859799080) (lf 1294366)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 133605831098546) (lf 6936696433977169445004)) (node (lf 11879653543) (lf 62127843434573) (lf 3457321) (lf 11879653543))) (node (node (lf 11476885643) (lf 11289668611578937106450) (lf 120410617757850) (lf 3539313)) (node (lf 2080563219) (lf 4094124077) (lf 130307900137643) (lf 136351656640566)) (node (lf 10805829775) (lf 58829979639883) (lf 1693419988130136120) (lf 10805829775)) (node (lf 10994736874783114616842) (lf 63228026216531) (lf 3473719) (lf 10994736874783114616842))) (node (node (lf 43432789794827) (lf 7852204085) (lf 1859683) (lf 3416479)) (node (lf 118208171532423) (lf 102266796621982) (lf 130307900154029) (lf 1753174)) (node (lf 88521357631633) (lf 1053955576194228362) (lf 3162371) (lf 88521357631633)) (node (lf 7315365933) (lf 1089990970819895442) (lf 3547567) (lf 7315365933)))) (node (node (node (lf 2617368583) (lf 11879702695) (lf 12617996333166656897046) (lf 3539287)) (node (lf 1187857) (lf 12416639143) (lf 127558852821190) (lf 86871887822876)) (node (lf 85232590957988797898440714) (lf 118211393167559) (lf 64329148424243) (lf 136355146301546)) (node (lf 819750800968704134) (lf 12322848423588720623686) (lf 3408159) (lf 819750800968704134))) (node (node (lf 109962438189190) (lf 132503030833297) (lf 136354006204616) (lf 3342697)) (node (lf 10403111059) (lf 33539064487979) (lf 136904835915945) (lf 136350046027806)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 66528306159669) (lf 8117414155484147122316)) (node (lf 11879653513) (lf 62127843385361) (lf 3359023) (lf 11879653513))) (node (node (lf 86321394720907) (lf 133603213615283) (lf 121510733455517) (lf 3473779)) (node (lf 5838725143) (lf 4094124085) (lf 129758144315562) (lf 1523770)) (node (lf 10671546511) (lf 120410416455883) (lf 136905574121688) (lf 10671546511)) (node (lf 129204227498123) (lf 120410953392339) (lf 3391803) (lf 129204227498123))) (node (node (lf 43433863536647) (lf 16443154611) (lf 194621209395299) (lf 3408255)) (node (lf 963857191810515078) (lf 175925887434800) (lf 1974385) (lf 133055269191766)) (node (lf 1482921) (lf 6241755211) (lf 3260675) (lf 1482921)) (node (lf 12685025453) (lf 6241820755) (lf 3342661) (lf 12685025453)))) (node (node (node (lf 4765048839) (lf 3288719405) (lf 119311441748119) (lf 3244381)) (node (lf 7674638256168252850316) (lf 3825655861) (lf 1908841) (lf 1277980)) (node (lf 120407060603027) (lf 118210990497927) (lf 1666395641519685682) (lf 120407060603027)) (node (lf 1384489) (lf 114912858267791) (lf 3522847) (lf 1384489))) (node (node (lf 5033287691) (lf 1466419) (lf 12765570287955624935450) (lf 3457387)) (node (lf 14161240211) (lf 1414163272303001642) (lf 1117020816129196200) (lf 102266795671606)) (node (lf 18144022421519) (lf 14564335817) (lf 13724918087124272185396) (lf 18144022421519)) (node (lf 1400875) (lf 114912858284177) (lf 3522863) (lf 1400875))) (node (node (lf 918828892453707914) (lf 837769598330101906) (lf 121510666272924) (lf 3252619)) (node (lf 47830836371475) (lf 499741) (lf 62129722712141) (lf 136351925076026)) (node (lf 18144022470673) (lf 120410282221707) (lf 136904768684216) (lf 18144022470673)) (node (lf 837765199746654346) (lf 120410819158163) (lf 3522875) (lf 837765199746654346))) (node (node (lf 87420906365067) (lf 16443220149) (lf 16242262243) (lf 3539327)) (node (lf 10330573028833030750228) (lf 630857) (lf 1657386792527724592) (lf 128657491050586)) (node (lf 30239724216359) (lf 14832738507) (lf 3350935) (lf 30239724216359)) (node (lf 15906218125) (lf 7852433429) (lf 3342663) (lf 15906218125)))) (node (node (node (lf 11208351879) (lf 3288719377) (lf 118761685827734) (lf 3342691)) (node (lf 1812127763) (lf 8120639543) (lf 66527500755017) (lf 100066161770526)) (node (lf 120409073901723) (lf 127008023044231) (lf 134156727894226) (lf 120409073901723)) (node (lf 3825606697) (lf 114363102478478) (lf 3260709) (lf 3825606697))) (node (node (lf 13624254603) (lf 32439284424723) (lf 120960977617098) (lf 3375473)) (node (lf 117108525670547) (lf 12550824107) (lf 1630362445917470762) (lf 1490998)) (node (lf 10551960966121102950414) (lf 14564270217) (lf 136355885252788) (lf 10551960966121102950414)) (node (lf 32438747488267) (lf 1080978823360118984) (lf 3309875) (lf 32438747488267))) (node (node (lf 25839664226311) (lf 3825639475) (lf 6376087583) (lf 3187075)) (node (lf 47832447049751) (lf 1532063) (lf 7584194605) (lf 128656685744206)) (node (lf 2214846481) (lf 129206509461643) (lf 208914994790460) (lf 2214846481)) (node (lf 3288703019) (lf 133605092909203) (lf 3440961) (lf 3288703019))) (node (node (lf 113810124972175) (lf 31339772796951) (lf 56631493189671) (lf 102264245534736)) (node (lf 50031738724379) (lf 1745101) (lf 132506789224625) (lf 1917034)) (node (lf 56628540203047) (lf 14027432077) (lf 3547567) (lf 56628540203047)) (node (lf 26941189316623) (lf 14295916693) (lf 3457359) (lf 26941189316623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca389c3db0835 0xc0238ac6850446 0xcbc1cf4717866e 0x19b431047198746) (w 0x1636336858c8e37 0x1c7e09d871d8bb6 0x18942d9c65d0b65 0x1bf424c87048e43)) (q (w 0x1c9633685da8e47 0x22a393c1090275 0xecc1cf47298086 0x17962bf85e48e57) (w 0x165417a857d0bc5 0x196e32e865a8bc7 0x42436745df8bbe 0x1cbe238848e8e5b))) (q (q (w 0x150a398c66d0b5d 0x42436847338932 0x19ac2b247358dea 0x19b432c47378b02) (w 0x1cee336866a8e73 0x189a2e6c66d0b99 0x1cfe243873d8af6 0x159439dc73b0cb1)) (q (w 0x16be39285ae8e83 0x1ce42e0474385ea 0x1d161ad843e8e73 0xe823a3c1ab0971) (w 0xdd438b4749803a 0x18fa3a6c3a10e97 0xedc180474f8cda 0xd4c18047518766)))) (q (q (q (w 0x1d4e2bf859686a7 0x18fa3aac17f0405 0x88417a47578e62 0x19d633a85648eb3) (w 0x165c2b2857f0ced 0x16d432285928b2f 0x1d0e3a182028eb7 0xe823aec2c90d35)) (q (w 0x116c379475f8606 0x42409e47618dce 0x1d363a683a28ec7 0x1a9a3b2c0410889) (w 0x8123b3c6f308be 0x1a7435087698382 0x1dae0af86848d3b 0x16642ddc65f0b75))) (q (q (w 0xa12124c16b0492 0xb2c177476d853a 0xcbc19b841e8edf 0x18863a786208ee3) (w 0xec418044f389e6 0x1dd619783230ee7 0x95a3bbc75b0279 0x17342ed477984d6)) (q (w 0x1df61fc874a8ef7 0xbe430b86570bd5 0x1604331444d889a 0x17ae32285fe8b03) (w 0x17122ffc61b0c01 0x199c2ee45798af2 0x19b430846018cca 0x17562be85d48c23))))) (q (q (q (q (w 0x163c30bc6670b9d 0x17562ea86148eff 0x17ba3c0c6110cc5 0x1e0e2d182f90aee) (w 0x15923c2c3190735 0x15ec2da46718ce2 0x1e262f082070f0f 0x1e2e00480830db5)) (q (w 0x198a3c6c4610dcd 0xa54144478f8e62 0x170633685c08f23 0x151a3c9c7390511) (w 0x17042ed47958bbe 0xae23ccc2890f2f 0x15f42e4479b846e 0x1e762ca82890b93))) (q (q (w 0x1644305c65d0c15 0x18223d0c4110f3f 0x1642304c6590cda 0x15fc32347a38af2) (w 0x172414547a589f2 0x191433945c98b2a 0x81c2dac5650b6a 0x1ea62bf85b68f4f)) (q (w 0x1992378c29d0de1 0x15f42ca47ab8cce 0x165614e87048afb 0x15c42de47ad8d7e) (w 0xbe22b8c59f0496 0x15dc2d147af8bd2 0xd74222457782d6 0x1ec605984428b47)))) (q (q (q (w 0x133a3d9c4630d4d 0x185c2e141d183a2 0x1ede33386128f6b 0x1ba22c9c5eb0b25) (w 0x17122f5c6ed0952 0x1e8409f45b38b66 0x1ba61ae843e8b8b 0x159417987250cd5)) (q (w 0x1212376c2d70cd7 0x178c09f47258932 0x188631084f88bc7 0x1aaa3dcc7b30dcd) (w 0x11a437f47bb88d2 0x4fa3dfc7030f7b 0x13323e0c2070eb6 0x72e1a881cb09ce))) (q (q (w 0x13360d381ab0a11 0x1422273c597027d 0xf0a3e1c337067a 0xe841d1833706ea) (w 0x1f1e2bd86428f8b 0xdf427647c989f2 0x1f3633686308f97 0xaea3e7c31d0741)) (q (w 0xbd23e8c2d10382 0x1e2417a47d3843e 0x19743264789843e 0x1f561ba83688c9b) (w 0x18c23ebc3a10746 0x19b432446318e9e 0x158430082f08cdb 0x1af40bf86f48e9f)))))) (q (q (q (q (q (w 0x1f6e0bf87888fb3 0x12f43eec7cd0cc5 0x1f861e783008fbf 0x16062b085810c91) (w 0x1926178877b0571 0x1f8e36d845d0de5 0x16643f2c65f0acd 0x70c3f3c16b0002)) (q (w 0x14ac35747e98376 0x192e333864a8fd7 0x1c023f6c66d0cb1 0x70410447ef8a0e) (w 0x1fce14e870e8fe3 0x16be10285af05e5 0x23fac21f0596 0xc922b3c5690ace))) (q (q (w 0x941d04569865e 0x1fe608d80088fef 0x1ce614487390a91 0x15a61d18569073d) (w 0x173c3fdc6670b61 0x1ff614d82f08b9f 0x175a3ffc3b50601 0x134c2b1457f8afe)) (q (w 0x20060bf84868baf 0x171a401c5cd0cc5 0xd6c1d148058af6 0x10c02284d0900f) (w 0x1d841ad86da9013 0x15ec2f0480b8f1a 0x1b6c23286a68af7 0x203e3b3835b101b)))) (q (q (q (w 0x190a324c2c90c91 0x1ed4142457b8af6 0x192612086488f6b 0x1b6a408c2410a31) (w 0x1e5c143478d8f1a 0x197c2cc481385e2 0x110a40ac16b0c06 0x191431b48178242)) (q (w 0x189a40cc5d30c6f 0x121c1428627900a 0x206e12082b8900b 0xaea40ec1c10981) (w 0x199c319481f9032 0xaec40c84be9043 0x208e1fe83e49033 0xada412c3b50741))) (q (q (w 0x1d5c10248278afe 0x8143fd86328eaf 0x21c3c546338986 0xa123fdc7e3070e) (w 0x134c280482982fe 0x180e32f86029057 0x1522416c35b088d 0x87c345482f892e)) (q (w 0x7e411086b58d6a 0x1ad638a86b49063 0x158a419c4d50ac5 0xcc419147dd8fba) (w 0x20de210841d106b 0x13da41cc3db088d 0x1974312483b89aa 0x80c39084848c4b))))) (q (q (q (q (w 0x1c8618c83a28cbb 0x108241ec041073d 0xc0241fc023004e 0xc3c1cd48418802) (w 0x2116198841c9087 0x107a423c3770885 0x6c425b477d8efa 0x108225bc5010a0e)) (q (w 0x100422148498636 0x16cc101484b8602 0xfec18045b38512 0x155c139853c909b) (w 0x160428b484f8a9e 0xaaa2c0c24105a2 0x6cc25a485184d6 0x158a429c54f0aa6))) (q (q (w 0x1d5c27b47df8fbe 0x8143c785628eaf 0x16da3c7c1c109aa 0x1f942f445b78f4a) (w 0x1f9a2f4c2f90002 0x120a3d2c239047e 0x188624c817f0c42 0x206213bc2770a7d)) (q (w 0x1e0c0b547e58382 0x206605980f28f07 0x115622a82ff08ad 0x20c0a880490745) (w 0x2156203851e88af 0xe6a42bc3d50886 0x6cc2a9485986b6 0x2114210485b8a9e)))) (q (q (q (w 0xa1c3cb82f4908b 0x2176030867c8f2f 0x15c40b546b18d62 0x211e42384468ae3) (w 0x217e23180cf0275 0x163a246c48d08e9 0x1cec2a348618cce 0x218e295873b8aca)) (q (w 0x10cc432c7b70cdd 0xcbc24948678aca 0x1241b348698672 0xbc21b3c443087e) (w 0x1e54178486b85ae 0x21b61c084ea8f2b 0xba437c4d50979 0x1422438c01b066a))) (q (q (w 0x218430948738952 0x42421b87270c27 0x19ce339856490c3 0x125c28448758c8a) (w 0xa9c17a8549042a 0x14040f9886c90ef 0x3ec09d486d8a12 0xc041e7836490f3)) (q (w 0x21f618c842090f7 0xe8241ec0491079 0x1e8c143487f80fe 0x37c3d0813a9103) (w 0x220e2cb87268f43 0x19ba442c66f0ac9 0x19962b286650cce 0x17bc17c455d8aba))))))) (q (q (q (q (q (q (w 0x199e331855e8bdf 0x158a2cbc5970275 0x13cc240466f8c02 0x190e43a864289e7) (w 0x19da306c61b0c19 0x159415e88758afe 0xae44018562857b 0x179c2e5488785a2)) (q (w 0x159414386770b97 0x106c012841c9113 0xe7c010839a9117 0xc6c00e83a2911b) (w 0x172c145488f9092 0x222c191841a9123 0xe6c44683248647 0x22561fe88529127))) (q (q (w 0x155a44bc0df0275 0x6a625784910352 0x226625781890921 0x226e29d824d0a41) (w 0x125244ec31d0929 0x153a3a3c48f0e8e 0x7c1d0489f8952 0x224e1a888929143)) (q (w 0x10da451c5290ac1 0x17b417c48a58212 0x17b6233851e85f3 0x147c293826f0a7d) (w 0x1d063a08548914f 0x129a454c57b05e5 0x6762408487033a 0x111a30ac61b0c29)))) (q (q (q (w 0x21d42b2461b8246 0x12c1b248758572 0x10d2455c4cb0992 0x106a432c56510ca) (w 0x12a428048ad8632 0x22c614d82f4915f 0x1c9a3fdc7fb0ecd 0x15cc000472788be)) (q (w 0x15d62ba80008ae7 0x22b5c56b0001 0x15bc000456d8ada 0x15be2cc816a8003) (w 0x5aa2ccc59b02d5 0x167c0b5459b8b3a 0x5ae2d0816a8b3b 0x15920d2c5a70349))) (q (q (w 0x19140d245658cee 0x16262f38588834b 0x17c22cfc65f0c39 0x197c2d245a18cbe) (w 0x169e32f85a88b4b 0x16622b5c6610ad5 0x195c2b645998cc2 0x166e32b859a8adb)) (q (w 0x1672000c63d0001 0x18642fa459d8c7a 0x179e30c85fa8b53 0x15ca2f8c6190c09) (w 0x186417c45738c32 0x15d62ec857485f3 0x21822ecc463112d 0xa343bc45f588be))))) (q (q (q (q (w 0x17ee16482f0851b 0x18161f180b90a41 0x176a30cc3810a0d 0x190c27b461d8e6e) (w 0x16fe2b985be8c7b 0x190e2a38609081d 0x149a322c3fb10a9 0xda232bc52107fa)) (q (w 0xe841cd865f808a 0x14240f984ea8cc3 0xb542bb46778a02 0x218629c889e90ab) (w 0x17b244bc2cb1151 0x187417a45ed878a 0x22ce33782f29153 0x149a45ac0b307c5))) (q (q (w 0x15d430f48b788ce 0xbd42ef85489173 0x181e2ba86069177 0x54245ec3c50a45) (w 0xf1445b48bf818a 0x6f43c148b7846e 0x200e40182ba9183 0x22ca436c4a910d9)) (q (w 0x140428484d3042a 0x135431e48b38952 0x190e06986428c7b 0x141a461c61d05e1) (w 0x231610a856309a6 0x1344463c1ed09d9 0x190a465c4c91193 0x14ac2a34643853e)))) (q (q (q (w 0x1e562958794919b 0x1e0e26f84dd0f05 0x154a467c35b1195 0x2ac06148d18a52) (w 0x219a469c131025a 0xbfc2174867868e 0x106c05983e691ab 0x18ec27048d7883e)) (q (w 0xc54255848e89c3 0xbf418a88d68c77 0x236e18a848e91b3 0x229a46ec4710c75) (w 0x11c426448a788e2 0x144c05483ca91bf 0xd5426448e18a2a 0xdc1a648e389c6))) (q (q (w 0x10ba1c7c391071e 0x15dc31748e58662 0x23a608c883891cf 0x23ae24a83330921) (w 0x11c446f83771155 0x23be18f841e91db 0xbd246ac2fb11a9 0x2dc1f248f18bb6)) (q (w 0xa943b748f3888a 0xb2c33548f5844e 0xbba47cc21511ef 0x14cc3c182a5044e) (w 0x23ee2b185610a6a 0x23f617d84ab0ced 0x23fe228844f0601 0x13242688381118d)))))) (q (q (q (q (q (w 0x166c2d581c6918f 0x123c013818e9203 0xff442749038922 0x240a482c4a9113e) (w 0x12440d48557051e 0xf2406b8412851f 0x242627184c8920f 0xc02485c4b10601)) (q (w 0x123a486c42b0852 0x12b446d490f895a 0x2446203884e91b7 0x1c5a489c4a9113e) (w 0x213a38bc40106f6 0x10fa48ac2fd0962 0xb2c17848f391e6 0x246616582f2922f))) (q (q (w 0x246e338864d0a25 0x153c48ec4970909 0x225e44b84f8923f 0xa3a490c3e10a4d) (w 0xcdc47e428f88e2 0xe041bc843e91fb 0x24961bd83009247 0x236a302c6050a3d)) (q (w 0xc07648db88e2 0x24a62718300924f 0x1d12495c319091d 0x7b40eb492d87f2) (w 0x8ac2cc85b8925f 0xc6c3a4841e8457 0x16e603c83a28b33 0x1d2620383fd0e89)))) (q (q (q (w 0xe7a498c8ff0889 0xd7c26889338086 0x24b6200892c926b 0x1582484c3511211) (w 0x89c2bb49378a56 0x5ec2414939844a 0x37c09f417b8942 0x92612f82489277)) (q (w 0x14da49ec3030901 0xe7a17cc2f90ca6 0x14e428f465386be 0x1cae1a8872a927f) (w 0x1e144a0c3790a01 0xe6a4a1c3b10952 0xec43ff494586a2 0x210e1da88428fff))) (q (q (w 0xa3a4a3c3df0839 0xbec449428f8952 0x25260d685089127 0xc643c2865f0741) (w 0x252e06f87268cbf 0x19da330c30f0cc1 0xd141d149419282 0x253e1bb884c929b)) (q (w 0x19da2dec5bd048d 0xc0c1a78481092e 0xe8a4a8c3a1073e 0x9044094953863a) (w 0x63418e849292ab 0xf9e1fc83e692af 0xc6420f80b31159 0x2dc057887c92b3))))) (q (q (q (q (w 0x123c19e874692b7 0x243e188890e92bb 0x103a4afc37d0601 0x4440a84961878e) (w 0x2456285891492c7 0xaea2fac0cd0be9 0xe0428049658afe 0x100c29e49678602)) (q (w 0x14d4299878292d3 0x1e0e05980088a67 0xc6c20f496b8046 0x15bc2d381c892db) (w 0x25c623884d092df 0xda24b9c61d0edd 0x1d324bac3a30766 0xc6c20f897787f2))) (q (q (w 0x19bc48c48499092 0x15ee2bd883a8cdf 0x25e608081050ae9 0x25ee15182d305e1) (w 0xb4c17882670ac1 0x85c10d856e92fb 0x40c083857292ff 0xb1415082f09303)) (q (w 0x85c10d816a9307 0x100c1fc851e930b 0x25324c4c471130f 0x2141d1494d80b2) (w 0x26361fc83e29317 0x231a246c50b0919 0x2dc21f498f91c6 0x33c2e24991888a)))) (q (q (q (w 0x22d61fc88b48b8b 0x24c04b81af10e1 0x88424c88ba835f 0x4b405581309177) (w 0x4c60d581948157 0x232646f84711191 0x14824c9c33d0601 0x21ba127c24f0a76)) (q (w 0x1c07945ed8bda 0x265e1888300932b 0xc040db8381099d 0x100c15d8745101e) (w 0x149c29185cd08e6 0x192417887030bb6 0x10744ad80b501f2 0xf740578421061e))) (q (q (w 0x1a9c0ac87b9101a 0x1b3c08b86970592 0x1afc14d87670242 0x15840db88028c93) (w 0x200e2398529099e 0x2164264877112bd 0x266e16d86be9333 0x2bc004499d82fe)) (q (w 0x1f924d0c441133f 0x125c28247e585a2 0x1efc1028481042a 0x174c29387870e7a) (w 0x12ec0e087d108e6 0x1f41d045058dfa 0x3ac00449a38636 0x1aca4d2c7b901ca)))))))) (q (q (q (q (q (q (q (w 0x223c4d049a785c2 0x223e3b3880d0f72 0xe8c38b80410881 0x223a4d0c35d0736) (w 0x24442a7488f8e2e 0x21404480089223 0x26ae1da839a9353 0x24d22aac5290aa9)) (q (w 0xc3c004830106fa 0x203426487b90636 0x210c18049ad901e 0x26b442c837d0f96) (w 0x11d426484d103da 0x1ee41ee83db079e 0x26be4078767101a 0x1d1442c87170835))) (q (q (w 0x26ce2cd85f89363 0x13641a4c34904c6 0x144c28c817909ae 0x19b410184bf0986) (w 0x191c31f87a90f9a 0x26d626984f689af 0x18c6261863109f1 0x1cc4267863f1369)) (q (w 0x106c4b5841e936b 0x26d64da8206936f 0x125424b81750e71 0x19644174739891e) (w 0xa1c41f85c10926 0x148c11b80b10012 0x1c1414f873908ee 0x3144d884030852)))) (q (q (q (w 0x26844d286bf0846 0x21f43b38319115a 0x1e4a39cc80d0f72 0x124c14f854702ea) (w 0xc04486833d0e0a 0x20e4291834f0a52 0x269435f8423018a 0x7400480b112b6)) (q (w 0x22b44d087390e9a 0x1ee443e87670632 0x223c3c24793901a 0x123c19e8301069e) (w 0x268439c879308ee 0xc6443e88ad1362 0x1ce63b3880d0f72 0x2684210888f0735))) (q (q (w 0x20343b387b90836 0x1acc16e86ce8f27 0xa24143817f0482 0xa7c06287390dfa) (w 0x269435f890d0e0a 0x1e4c1a784211342 0x1ee420d8767101a 0x170432c88cc905f)) (q (w 0x1c1414f882f0846 0x26844d286bf121a 0x106c3c9834f0842 0x1ee440687670e06) (w 0x20be00e80088f27 0x261c293874d0162 0x108423989a10f26 0x20343dc89b10836))))) (q (q (q (q (w 0x200a3c9c7390ece 0x1b3c293852305a2 0x1a5c0048121016a 0x11241bd88ff107a) (w 0x211c491843f01f2 0xc3c18d8739069e 0x1d9c3dc880d0f26 0x1b3c26988869007)) (q (w 0x240238123099e 0x3e434b80af046e 0x1124227841d0a46 0x1d1449687491072) (w 0xc043b3831b101e 0x20343c9830f1006 0x1ba4004483f8f72 0x195c322841d0162))) (q (q (w 0xc0441f8473130e 0xc6c39c87671006 0x1ee44068793061e 0x1cf44a887009007) (w 0xae43ef85d309aa 0x1b3c07d824105a2 0x1bfc3818767101a 0x1afc35386fd0f7e)) (q (w 0xa2431384868fbf 0xb74359817f0536 0x1afc37e87bf0fbe 0x111c1a28399072a) (w 0x1a5c06280af134a 0x1124200844f083a 0x2439c88030606 0x1d9c40687930636)))) (q (q (q (w 0x207c26146278f72 0xb8435981c10592 0x3e432481170d2e 0x205c22183450d9e) (w 0x1bfc3b38627087e 0x1ce437e88030f7e 0x1ee43c9831b0012 0xb4434b4627901a)) (q (w 0x112422785610fbf 0x203431386e9102f 0x120431187ab0ece 0xc0c40187bf092e) (w 0x234439c86fd0f26 0x207e3dc84290aae 0x1acc10982e10329 0x1a5a41fc1b70382))) (q (q (w 0x3e407d8441089e 0x12fc2ac82ba910f 0x188c41086290afe 0xe7c27f883e8ab3) (w 0x15640e086b3010a 0x125c0d9848110a6 0x20343b3835d0dfa 0x244437441b38a52)) (q (w 0x1ee440684291006 0x30227fc6270ece 0x1104205811904e2 0x120431187ab102e) (w 0x13fc24b854d0366 0xc6c181881f110e 0x1bf440187bf0dfe 0x189c1ae80070e72)))))) (q (q (q (q (q (w 0x1d9c4068793061e 0x3063dc84290d4e 0x6f411e84a11029 0xaec15c848111c2) (w 0xb442bf871b0cda 0x205c34b86690cc6 0x1d9c21887b3089e 0x1c14374852b07d6)) (q (w 0x186c36788870182 0x1bfc3df862706ba 0xc0c39c86fd0ece 0x200c381880d0f26) (w 0x11c4cf40c18d4e 0x24b42688447083a 0xc6c3b380c1101e 0x11d440687b90f26))) (q (q (w 0x1d12060c7391006 0x269a0d9c34f131e 0x6cc37f83030a0a 0x248c39c880308ea) (w 0x16447f869701f2 0x1b3c32480b5073e 0xdec41e80090242 0xd3c223831b087e)) (q (w 0x1e4c18780c10602 0x9c63dc8767101a 0x1c0426a87e5134d 0x48432486cf04e2) (w 0x23fc41e86970012 0x111c21f80f906f6 0x6cc3df86ff0636 0xc3c0608301069e)))) (q (q (q (w 0x1d9c23a87b90f26 0x1ce437e8803101a 0x48603c80088183 0x6ce39987ed0a25) (w 0x5e40e181bb0691 0x81443785190a26 0x1ea43e6866d040e 0x1efc41d86470c7e)) (q (w 0x11e423a89990dfe 0x1c0c1e28431070e 0xe9402c841707b6 0xe6c19b830106d6) (w 0x1f438a86b3087a 0xf7402080090112 0x10543b383cf0e9a 0x9c640680c10f72))) (q (q (w 0x191c0db87a90409 0x125c23b84f9099e 0x9c437e8493092a 0x1f41be86b30e2a) (w 0x241808089003e 0x16402083a5066e 0x203421e874d0736 0x1d9c1e783db07ba)) (q (w 0x9c606087b9082a 0xd263b3880f0889 0x7e438a85b7040d 0xfac04286b287d7) (w 0xd3c1cd83b3074a 0x5d400f890d0012 0x123c24a895d092e 0xf74406874d00b2))))) (q (q (q (q (w 0x1ee420a8767079e 0x1d321f5c4ef0182 0xf3c1ee880d1352 0x3043dc84150ece) (w 0x1d9c2d1880c8817 0x1d2c22244a184e2 0x1ee43b380c1079e 0x18844cd44ff84e2)) (q (w 0x24340e087050d9e 0xe6c1a2834f0c66 0x1acc20a880d09fe 0xfac37e87bf0dfe) (w 0x1d9c06083db08ee 0x1c5413883490f72 0xaa445d44ff8816 0x14b429785ef0aee))) (q (q (w 0x6ec382815b0366 0xd141a78633121a 0xe941d683af0736 0x1f4342871509fe) (w 0xf1440684a10012 0x1054211870307ba 0x1efc37f840b0d66 0x1a9c23b83eb0dfa)) (q (w 0x1ee43b380c107b6 0x1d3402c82710692 0x10543b383cf101a 0x12f20d9c0c10f72) (w 0x196c43b42719056 0x108c31c86350bca 0x1a140ad890d0e0a 0xd74004874b1346)))) (q (q (q (w 0xf3c406834f07ba 0x30435381b30e02 0x1efc13887b90ece 0xc0431d833d0dfa) (w 0xd3c3a586ff08ee 0x1c041ed8345101e 0x20343b383cf0366 0x1dca138c0c10f72)) (q (w 0x1c04138839b1086 0xf3c40684150366 0x6ce3b387b90182 0x74138c7650011) (w 0xf74154c41f0746 0x6cc3dc87670182 0x213c3914349901a 0xf3c26a84f3092e))) (q (q (w 0x1ee43b380c107b6 0x26b437f87bf0dfa 0xc0c18c86fd08ea 0xe941d887010692) (w 0x6cc1ed83dd101a 0x1ee406083cf0602 0x9c41cf43498ece 0xf7440683490b32)) (q (w 0x6cc3dc87670182 0x9c418782a884e3 0x1ee406083dd101a 0x1f6a138c1b30ece) (w 0xb7435980610536 0x1bf420f89a50d7e 0x56c0d989b710d2 0xc3c1ae83b70d0a))))))) (q (q (q (q (q (q (w 0xd3c06083cf0602 0x1ee43b3880d04e2 0x155c382415b8d4e 0x172c1438295053e) (w 0x1b3c12085190ca2 0x31438183c502b6 0xce420f89a50d7e 0x26dc43486fd0f7e)) (q (w 0xf3c1a78301061e 0xf6c0d9880d06ba 0x203c3dc87670182 0xd74004859904e2) (w 0xf7440681b304e2 0x56e3dc87670182 0x81c10a87150fdd 0x5fc24386290f52))) (q (q (w 0x1e418086b30702 0xc0c1878059010a 0x22341cd839f0012 0x1e1437e83cf07ba) (w 0x3040ad843b101a 0x4820d9c7b90ece 0x3041ee880d00fa 0x1fd2138c7b90ece)) (q (w 0xb6c36781c102be 0x1bfc02c82710d0a 0x26bc3df81b30d7e 0x20343c286fd07b6) (w 0x1d9c060815b0876 0xe7c35986a70f72 0x3040ad843b101a 0x6cc35f82e10ece)))) (q (q (q (w 0x1bf41ed89af0f7e 0x56c21d880d0f0a 0x6ce3dc87670182 0x21a423b81751369) (w 0x9c619c83a5091e 0x704103899d0d9d 0xe1c32384d70f52 0xc438183c50862)) (q (w 0x1efc37f83dd0012 0x1ca413886fd135e 0x1a140308771003a 0x1c0435983b70e2a) (w 0xc04406830f076a 0x10ec0d983cf06f6 0x1d9c06083db02b6 0x1bfc41d86a70f72))) (q (q (w 0x743948271135e 0xc3c1d2843b07b6 0xed438087150ee2 0xedc34286b300c2) (w 0xf3c0ad837b0602 0x6cc3b387b90182 0x10ec1d186a7101a 0x56c1bd8301061e)) (q (w 0x1d9c3dc80c1079e 0xe8a138c80d0366 0xc0418782711352 0x56c21d81b306f6) (w 0x1d9c06083dd079e 0x1f7a060c7b9101a 0x204a0adc7e311fe 0xa6c3cb41b38536))))) (q (q (q (q (w 0xaa63cc82f484e3 0x221a4c0e70011 0xfec49243ad8162 0x95a1d7c447088a) (w 0x149c28f83eb84de 0x10ee3ea83a08817 0x149a250c77d0741 0x90426bc70307b6)) (q (w 0x9bc29344f3846e 0x1f9a137c3db0a3e 0x95c29344ff83c2 0x1fe2137c3db04de) (w 0x1f8c0608505823a 0x14be423884a8a5b 0x1536114857b1231 0x302154c29b0551))) (q (q (w 0x6ac0c7455985ca 0x11ba247c48f092a 0x284120857b9172 0x121c0e081bf001a) (w 0x80c1038289050a 0x176c39885c10e36 0x80a2d1c17f05ea 0x173c15d45b78382)) (q (w 0x142438045cf8406 0x58c17945ef892e 0xa6c35f46238592 0x189c0b287888c4f) (w 0x1fc342805905c6 0x156435980c10fc6 0x1c043e4864e8c67 0x25141d88519074a)))) (q (q (q (w 0x1c0c23b83010482 0xf141ef8497067a 0x21f424983f908ce 0x1bf418c8959091e) (w 0x87c319817502fe 0x1acc3f1807f0d0a 0x1b3c17186bf0ab2 0x304071800505be)) (q (w 0x5842d146338ec2 0xc0c2ac86b30c6b 0xde40fb80568c8f 0xee4283839f012e) (w 0x88410f87010d0a 0x10843138647042a 0x44405b86fd0d2e 0x38c319815112b6))) (q (q (w 0x1acc3b087e3000e 0x1b3c17186bf0ab2 0x2202bc0c105be 0x1a141dc89a3107a) (w 0x18ce110821f0e02 0xc0c34b86270c69 0xb7c36784570226 0x15c3fd81510c66)) (q (w 0x156435987610fc6 0x18ce06082e30d7e 0x115c31983190df9 0x1f8c06088490012) (w 0x115e02b87fb0ec2 0x18ce38082210edd 0xa6c10f81650b45 0xe7c01f81ae8c6b)))))) (q (q (q (q (q (w 0x18cc31a86850772 0x5fc14485c10bb6 0x1f8c18183190dfa 0xb7c36785590d66) (w 0x39c00480c50ff6 0x1d8422b829b00ae 0x18ce06082e30d7e 0x1c0431ac3b90d09)) (q (w 0x18d2323c221043e 0x13e417a870102ca 0x18e441086410bca 0x124c23384970986) (w 0x5d40bf86fd091e 0x1bfc0e086470b66 0xe8c1d2834506be 0x2414d86330742))) (q (q (w 0x1fec22b80c501ce 0xb7c35f86cf00ae 0x1f8c3b086b305c6 0x18c202bc5590182) (w 0xee41d18701068a 0x115e1d280c100fe 0x1f34102894d0985 0x59417a85db0e62)) (q (w 0x119c24b84570d0a 0x1acc32384950926 0x2bc1d744578ab2 0xc7418c839501e6) (w 0xebc0a483a2872b 0xe5422b86ff06b6 0x52643480570182 0x46c004808712a5)))) (q (q (q (w 0x3041ad83af023a 0xe5c2828150872b 0x3040a48457063a 0x15c43483950dfe) (w 0x9ec0bf86fd0536 0x5262ac86b302ea 0x1b3a22bc2e30181 0x1bfc0e085b385be)) (q (w 0x3040a48869072a 0x5fc37e817500ae 0x156435984570d7e 0xe041eb83008293) (w 0x133c22284470622 0x70437f835b10b2 0xb2c15b43d7836e 0xf8438182410c63))) (q (q (w 0x119c261463380ae 0xd6c1cc86ff092a 0x20843198447068a 0xf5c10285b10c2e) (w 0x1e2c10f82df0d9e 0x16403f80870d0a 0x5d41c380570182 0x115c35f817f0dfa)) (q (w 0xe660a485590d66 0x58438182410365 0x101c34b82cb0a46 0x2c4059844311fe) (w 0xd7436780090602 0x31418e8311069e 0x5441d0839f05be 0x1bf402b80c10732))))) (q (q (q (q (w 0x1acc22b86bf02fe 0x1f3a1ccc1490ab2 0x5241cc8505010e 0x15c060817f0dfa) (w 0x115c35f85590d66 0x85411085ee8293 0x1e1c39e8203090a 0x1bfc0e082bb0ba6)) (q (w 0x22341d0835b0606 0x3e40a485590d66 0x1b3c08a86970592 0x21c3e786fd023e) (w 0xe6606080570a0a 0xa6418185a30df9 0x13440b583a308e2 0x1bfc2b9870306b6))) (q (q (w 0x6fc11f82390482 0xae40db81c10372 0x176c39885cd0406 0xf5e2ac86b305e6) (w 0x1bf442986210e09 0xe54496874908ce 0x70437f835b09a2 0xe942ac86b3036e)) (q (w 0xedc18085cf0e02 0x58c34283b90766 0xb241cc864707ae 0x1b3c34b800b010e) (w 0x3e408f81150a0a 0x156435980570182 0x47e0a484570d7e 0x22fa0b1c4570c4d)))) (q (q (q (w 0x1704103828900b2 0x176c3b743958e62 0x191c1cac163072a 0x1afc2ac86b30182) (w 0xe6608f814908ae 0x156435983950181 0x47c0a484570d7e 0x6d443883a0823f)) (q (w 0x1a14284807f0132 0x854110821f0e02 0x1acc0608399023e 0x30416f86cf0ab2) (w 0x1074422852e823f 0x241cac3dd0293 0x53c3c6807b00ee 0x119c40843998182))) (q (q (w 0x111c2688703078a 0x21ea22bc78d1072 0x23bc2108493067a 0x1141aa808d0042) (w 0x6dc0e086ff08ae 0x1bf4398866d040a 0xbd43ed81750bb6 0x1e3414d81650f12)) (q (w 0xb7c36782e30d7e 0x87c060814f00b2 0x156435983990d0a 0x115c0e086fe811b) (w 0x47c04680568733 0x115c0db8630811b 0x1bf423486ff06c2 0x192c28c8467091e))))))))) (q (q (q (q (q (q (q (q (w 0x90414385c30c2e 0xf141ed84190e06 0x31416f86cf0ab2 0xa6c07380e30012) (w 0x30417186bf0f1a 0x1bf418a848e88af 0x130c15b846902b6 0x171c2e186370c2e)) (q (w 0x1c0c23b8241050e 0x70417186bf0f1a 0x1b3c2ac86b30dfe 0xbba297c0c105be) (w 0x15cc4c2816b058e 0x5dc0be823f0472 0x17942e58289050e 0x9bc23384c30c72))) (q (q (w 0xd8437f81c10a5e 0x115c2238443068a 0x38c004829b0062 0x2340a880c501ce) (w 0x1e342ac86b300ae 0x1b3c08f82e30d7e 0x15ca046c0c105be 0xbbc15d8985037e)) (q (w 0x8fc11c85e50afe 0x5fc24388050c52 0x13cc3da82b888af 0x1bf40bf845708ce) (w 0x1084181831f0c4e 0x1afc3c685590d66 0xc7c24a44578016 0x13ce0ba817f0dfa)))) (q (q (q (w 0x119c27986270509 0x17442bc864d0a32 0xf6c38182410572 0x1a5c1648457078a) (w 0x3e408a852d0296 0xb7c35f86cf011a 0x1acc02b80c105c6 0x15e08f878d0ab2)) (q (w 0x236268892f0991 0x125208fc21f04e1 0xcbc1d742718632 0x6ca22bc3a3073e) (w 0xc5418041b38596 0x6ce12081b28a5b 0x1aca297c319091d 0x1f9a2d1c5590442))) (q (q (w 0x3020bcc18102f2 0x15ba2d8c057028a 0x88415445c38b4e 0x171e0a280568553) (w 0x173e06082e30d7d 0x80a28bc64b0a2d 0x90414245d18f52 0x127401581a48bdf)) (q (w 0x8e42c1856f00e6 0x1b3c2b585670372 0x80c1038285006a 0x176c2f087310b82) (w 0xaa417a80c901a2 0x15c0a981330536 0x8840bf82df070e 0x156435985cf0182))))) (q (q (q (q (w 0x34611088b08057 0x21f20d2c5590d65 0x1c841d085b10efa 0xae01586fd0632) (w 0xc6439084a110f9 0xfe420a874c8553 0x70410a87428943 0xde437f85070536)) (q (w 0xc043ba839f06a2 0xac380805702a6 0x5fc16f86cf1092 0xb8c35f82a90dfa) (w 0x12844228421034a 0x149438145b18182 0x121c11b824108ce 0x5fc2e0871b050a))) (q (q (w 0x176c48b4525834a 0x16c4201829b0a4a 0x54c25084210606 0x1b3c17186bf00ae) (w 0x30415486fd05be 0xb7c16586ce8943 0x54c3fe45258182 0x90438145b180ae)) (q (w 0x125c2a78595050a 0x176c2e0871b090a 0xf441fe85250b62 0x5fc06082df0d9e) (w 0x125c32e4595834a 0x141c28081c1042a 0xe7c1a883790dfe 0xc3c2ca83010eea)))) (q (q (q (w 0x128420e841f0606 0x1b3c15486fd02fe 0xb8c35f82df1092 0xac38081a50182) (w 0xae0608057028a 0x107a250c771075d 0x1bfa2cac33d0666 0x5fc47187310b6e)) (q (w 0x246437e84750bb6 0x14ac38282151166 0x1a5c1c085810a0e 0x54c0ad88ff0602) (w 0x156435987e300ae 0x112438182e30d7e 0x16de06082df0d9e 0x19b410181b70731))) (q (q (w 0x156435987e30e62 0xb8c35f80570286 0xb8c31343998182 0x119c24886fc8b9f) (w 0x188628c817502fe 0xbd42ed866d0732 0x1654284821502c6 0x1c0436782410b6e)) (q (w 0x1c0c1e283cf0942 0x54c41c8445088e 0xb7c2ac86b30fc6 0xb8c35f80570286) (w 0xa12250c0c10056 0x176c2e0866d0c42 0x15c0a9816305ea 0x1b3c12085590d66)))))) (q (q (q (q (q (w 0x30417186bf05be 0x1cc42ed891882c7 0x1bfc27981c10406 0xd5c1aa800908ee) (w 0x54c0b185950602 0xf3c1e285590d66 0xf6c38182df0d9e 0x1f8c02b81430292)) (q (w 0x13ce06082e30d7e 0xa142dbc1fb056d 0xbc42ed85c10b9a 0x59c34b829b0592) (w 0x904279821f0d0a 0x156435981530d9e 0x1c0c17186bf05be 0x15c0a1814907b6))) (q (q (w 0x1284279c7e30182 0x5fc23544a18056 0xe643c7859f0a32 0xe2c1d487af0cda) (w 0x225c2c085310bb6 0xc04179869706d6 0x1654224815b11fe 0x58c1208445092e)) (q (w 0x88436786db09e6 0xf6c1e787030942 0x50c35f8149078a 0x54c06082e305be) (w 0x156435987e300ae 0x46c1ca415b8056 0x1f8c060815b0237 0xae06085c70056)))) (q (q (q (w 0x108420e80211069 0x7c010849482b7 0x862958544803f 0x10720b1c315083d) (w 0x198218ac3d30802 0x24621b5c2fb0ee2 0x51c015438b843e 0x2652015c0570182)) (q (w 0xfec22243958006 0x115a1ccc61b07ca 0xac3b0878d1016 0x8e426c87e68943) (w 0xf5a26cc033014a 0x128407c85050016 0x81c0e080590dfe 0x1d843c680c10406))) (q (q (w 0x176c39881a50056 0x15c0a985a305e6 0x136426043d78596 0x1f3410282b70576) (w 0x5dc0e087310b9a 0xd1437f85db02fa 0x115c25082f307ae 0x30435f81470286)) (q (w 0x1d843c6805702a6 0xb2c2d181a50056 0xf921ebc0c105c6 0xf5c2d943e587f6) (w 0x136638083d78182 0x140a279c17f0df9 0x134c10a86f10bd6 0x130417982f108d2))))) (q (q (q (q (w 0x173431b85db0986 0x9040a982b70ba6 0x1aea298c6ef0596 0xac06082e30b62) (w 0xc4e18988248ab3 0x215c1f083010012 0x130c11b84670a4e 0x176c2e687cd056e)) (q (w 0x6940e085310ab2 0xd3c1ae84a10dd6 0x1aec0a38457068a 0x50c16f86cf05c6) (w 0x1d841eb84d90f1a 0xb2c06080570056 0xf5e06082df0d9e 0xed433b83330741))) (q (q (w 0x17943d682f08667 0x10042038639113e 0x119c23984430986 0xccc180885707aa) (w 0xd1417181530a4a 0x1e3426c8457069e 0x51c25086ff0382 0x6943b080570286)) (q (w 0xac06082df0d9e 0x85432385068667 0x176c26082f309a6 0xadc2e985cd0c6e) (w 0x136422b834502a6 0x128437f81c10f1a 0x1d8402b8143028e 0xccc3818241034a)))) (q (q (q (w 0x1afc01582df0d9e 0x47a015c0c105c6 0x1a5c0b3868501a6 0x1c0c120802b0592) (w 0x1b3c1eb86bf0666 0x54c06082e305be 0xada015c1a500ae 0x24a202bc239059e)) (q (w 0xcc419240c18f86 0x50e2588500823f 0x51e3bc89930aa1 0x5b40d6850909d9) (w 0x1d2c19e85510556 0x93c26584d10602 0x147c05c8147057e 0x13420a3c9870a42))) (q (q (w 0x10b20d2c4cb06f2 0x75c0c58495063e 0xafc12b81710012 0x105419041ad8172) (w 0xc0e98935091e 0xdf427184b5035a 0xafc12b816f05f6 0x12d20d6c0b9034a)) (q (w 0x82c1088507092a 0xdd430281d7082a 0x6b4264835506b2 0x1de40b781710aa2) (w 0xbec0d282bf04ae 0x148428f80b9028e 0x1c433d4147930e 0x18434041ad80c6))))))) (q (q (q (q (q (q (w 0x139a0d6c1ad0d46 0x13cc35f420b80e2 0xafe06f840e849f 0x1a5a192c8290d65) (w 0x3342f1433381f6 0x128627284ca87af 0x51c42d88510aa5 0x88427a41478a42)) (q (w 0x13064138564896b 0x15cc2d644d98596 0x13aa0e2c1c509e7 0x140c284852586fa) (w 0x156623884948a63 0x20da2c0c4710921 0x11a4360459587be 0x16c63d585d68b47))) (q (q (w 0x1aaa2e0c5291179 0x7b40b945c789aa 0xf0617f83c08ba7 0x9ae139826b0a41) (w 0x140a139c49909e9 0x12409245d78952 0x186e25989488bd7 0xc0221bc347086d)) (q (w 0x24344c64621877a 0x18c60e084be8c53 0x1cba319c1650cf5 0x124219ec33d0662) (w 0x109c32144af895e 0x148412681468c73 0x190e1ad839e8c83 0x1926234873f0ce5)))) (q (q (q (w 0x12e2325c4270dad 0x109c38243398672 0xd2a327c6e7084f 0xa441f546519366) (w 0xf4420e851f0162 0x3021f5c657130e 0x155c29885510806 0x14c625985308183)) (q (w 0x197616d82e30d41 0x1ae2319c76b0c65 0x33c35d466180e2 0x1a0620b88b48cdb) (w 0x50a35dc45f1149 0x118c15f46eb876a 0x116e22d8960857f 0x241a22fc45f0ec5))) (q (q (w 0x118c49d46ef88c6 0x14c60b685308de3 0x3d22e2c4630b89 0x219a078c0f1000a) (w 0xb2433540f588ba 0x15b42c280748e37 0x195c29f852080eb 0x161623484828a7f)) (q (w 0x4c2391c35b08ad 0xd92098c0270916 0x23ac25c448b86ea 0x12c0eb47298922) (w 0x1292398c4cb0992 0xeac36d473391ce 0x69427643ab8d0a 0x126438747398996))))) (q (q (q (q (w 0xd7c2b4473f8e0e 0xd0401747438006 0x1d2601280ee8683 0x1b1a29ec3fd0a79) (w 0x12642a2474b8a56 0x22604489528ec3 0x21023b1c3db0a3d 0x1d9620e84210662)) (q (w 0x1582332c665126d 0x198c21ac4350b82 0x170633a87370c2a 0x155a3b3c3070d45) (w 0x12c41c477392d2 0x5fc35c4775808e 0x3ec34a47798dba 0x1df609e845f0d2b))) (q (q (w 0x1bca3c4c4a91205 0x1a523c6c6db068e 0x213444546958212 0x3fc084868e8f1f) (w 0x19b6066866c81ff 0x5fc2e8c5d10ac9 0x1b1c0bf870a8f27 0x1e661dc85088f2f)) (q (w 0x1c4a0a4c3db0291 0xa223d9c32f066e 0xd427f47b581be 0x10723dcc2070406) (w 0x88417947bf875a 0xa6c0ae82f08f93 0x1f6e11f828a8fab 0x1b6a1c1c38309d9)))) (q (q (q (w 0x5fc38347df80e2 0x1f8e10387690d86 0x1aa23f2c00704ad 0xa7445447ed82ba) (w 0xe4618383908fdf 0x1fd60fb81f3012d 0x19a633485e51231 0x7223fcc2d310a9)) (q (w 0x1fee1018207006a 0x6120c5c18b1139 0x19b435241858026 0x1ff602781268d4b) (w 0x12fa3e7c07d0f9d 0xd6c4c848038c6e 0x202e1ae896a900b 0xe7a406c35b1119))) (q (q (w 0x159a407c07906ba 0x12a42a84811820a 0x11c40c384ae9027 0x12be2cd84e0830f) (w 0x1592270c4c7073d 0xd44267459b92ca 0x195c1f1481589c6 0x1edc21a48178a4e)) (q (w 0x36c2b344358f56 0x16962d2856e903f 0x120c2438329094d 0x1f0c1c08300890f) (w 0x4e414547c38a0e 0x40440848258412 0x207a413c56f1023 0x704260481f81aa)))))) (q (q (q (q (q (w 0x1ac03285728983 0x20ae0dc82029053 0x13dc27a832b0949 0x1f0a0f3c1e503ce) (w 0x11c22b44a58802 0x2343e1c4d11012 0xac47c483586b6 0x7a40f984ce906f)) (q (w 0x210611088f6907f 0x141c28484e91215 0xeee1dd862089d3 0x70415b44e989d2) (w 0xadc05282488c43 0x14c04b42498576 0x212e01588f680a7 0xef625583bd0a11))) (q (q (w 0xe72426c2210cd5 0x18bc243484f868a 0x2612433c57710ab 0x94c49048719052) (w 0x20761a3881c90ef 0x92a060c0c10a05 0x162c087424b8b7e 0x15cc4c2410f8ada)) (q (w 0x92e052824a8a07 0x17622c5c3030739 0x4ba2dfc0df1102 0xc1c400487b807a) (w 0x221e14b856e9103 0x22360fa81ef0bad 0xee425982310a11 0x1986330869e8463)))) (q (q (q (w 0x4fa250c1cd0941 0x5fc3d3488f80e2 0x225e11087008f4f 0x18e10f80630b5d) (w 0x117a44ec23710e9 0x23dc2cd857d03fa 0x229608482cb0cea 0x155a159c2b30409)) (q (w 0x37c35e48a98952 0x8bc02946e58dca 0x22c6193830c80a7 0x262029c3b900a5) (w 0xcac17c48b3834e 0x22e611087ee916b 0x1b8a45dc24110e9 0x15ca45ec6b9053a))) (q (q (w 0xe72085c10b021a 0x7a40b948bf80b2 0x5fc2c248cd8362 0x1b5c0e0870e91a3) (w 0x239e0c7872891c3 0x23de36a81c10e19 0x1d5a2d8c5b10a0d 0x1a5a3abc1b709a6)) (q (w 0x1474463415782ae 0x107a28ec445088e 0xdec22948f992ba 0x1a0c084867e920f) (w 0x242e09f813b00c2 0x23e2220c1190881 0xd7c2dc48f98632 0x236440587848b73))))) (q (q (q (q (w 0x25743a38339115a 0xce639483191256 0x13423a3c319083d 0x2394210480b83aa) (w 0xc643a648d9883a 0x1a4c07e86cc8e9b 0x9e013819291cb 0x1242490c4d50ab9)) (q (w 0x8120d8c1890362 0xcec01747778eee 0xd02017c091012e 0x7dc1c1433b836a) (w 0xe0e23083908683 0x79a1c8c4630f41 0x1194105416982d2 0x82e22e843683cf))) (q (q (w 0xf0221bc22f09d1 0x1d9c35443c185fa 0x118632586ca88bb 0x118e35681550d35) (w 0x16f2232c1f50e71 0x55c35340018002 0x17dc18541578d0a 0x133c106839e89d3)) (q (w 0x16f61e88322841b 0x9c447c81ab0671 0xf6c21f41ab9256 0xb4407d82b88673) (w 0x1a7634e86aa8c97 0x148a101c2210405 0x46449846cb880e 0x194e03c86528ecf)))) (q (q (q (w 0x24ca30ec61d0fa5 0x1ffc1cd47a18096 0x23e617286b28fa7 0x248e02480410ad1) (w 0x2de05a80b70a4d 0xe82492c64508a5 0xee440749298772 0x23418e8474901f)) (q (w 0x24ae001835b100e 0x149a497c0450741 0xe62129c25307be 0x10fa1ccc0070246) (w 0xe621abc36706ae 0x34c352439986ba 0x83c00c818e8d4b 0x14242498343099a))) (q (q (w 0x8ec3b640198956 0xbfc1ea8366841f 0xd9e07189468687 0x1482255c52d0e25) (w 0x13362a9885b10a2 0x1b0c34887d10d6d 0x12440d385308a5b 0x25520d3c7890952)) (q (w 0x153435b44918596 0x102a298c6c30cfa 0x13222a6c32308e2 0x1fbc382469186fa) (w 0x214601587898d7e 0xbc410a85b10bb9 0x16c616587ad10a2 0x1a9a1e0c3c1120d)))))))) (q (q (q (q (q (q (q (w 0x1afc37f878d0bea 0x216e03887a68beb 0xb2c35d87811065 0x1bcc37f878d0d4e) (w 0x22742e046bb8e02 0x33438f45c18056 0x10d238fc02b0faa 0x1dc00444358f36)) (q (w 0xe04275878f0fea 0xbf422944eb8a0e 0x854334478185f6 0xe0429485070ac2) (w 0xfec2398453099a 0x5142d8841d10da 0xf04165844905c6 0x18a0a2c45502ce))) (q (q (w 0x133637b86830382 0x1a2426987dd1039 0x212c10a821f0a0e 0x11241e084cd0596) (w 0x22dc21944cd8596 0xd1c0e086210986 0xac3e686110b9a 0x95c13687fc8b63)) (q (w 0x107429180090296 0x1e3c1fd8409080e 0x1154275837b08a6 0x52e17183670f02) (w 0x1acc36d84cd106e 0x5160a282ad05ca 0xa5429485530f59 0x176c33182ef0ac2)))) (q (q (q (w 0x16c433188c50813 0xb2c22483c10dfe 0x10242d886fe8783 0xb8c1e0814b042a) (w 0xb9435986db0892 0x5140a982cb055a 0x85439b8408828b 0x5160a286f28297)) (q (w 0x1a121e0c53b113d 0xd9c2a6440982ca 0xe040a5850688ab 0x11541fd845306f6) (w 0x1e04156844905c6 0x51601582cb028a 0x17020a5c6130415 0x16d4104420b8212))) (q (q (w 0x249222ac02b02fe 0x133647684710702 0x176c2ee85cd0869 0x112410586a6886b) (w 0x18620a2c2cb028a 0x514379420b86f6 0x21b44308906828b 0x1bfc26a870089d7)) (q (w 0x1eac16585630a9b 0x514224802b110a 0x10d601584348b6b 0x42c35f81830e49) (w 0x1bf4299816b060a 0xc8c1e284330ca2 0x137c29a810d05c6 0x424353802b09ba))))) (q (q (q (q (w 0x158c2b0870111ea 0x1edc2b285e50b82 0x19c431288850f56 0x133438282cb0056) (w 0x12ec0a284490f02 0xc141c7410b8b6a 0x23b40b586f50bce 0xea426984df0a6a)) (q (w 0x23ec2b1856105ee 0x17943d585ff11ea 0x11242b288850cea 0xac16586d90976) (w 0x5142da86fb0df2 0x13342da410b8216 0x15842948852821b 0xb2c01588850f56))) (q (q (w 0x42c08687810892 0x16c4331410b828a 0x2c4146410d9066 0x153c244851e828b) (w 0xa362e386ac8307 0x10ba17bc221134d 0xc1608584010f02 0xb2c380810d0dfd)) (q (w 0x1b6c35d86f311f2 0x1124266830510da 0x42c200845306f6 0x10cc2ea8620821b) (w 0x147c29083c5046e 0x16c433185610a52 0xac37f82cb068e 0xb943598473060b)))) (q (q (q (w 0x1bcc224810d0db6 0x1acc17085f4871f 0x1b6c353830502ba 0x11cc1c786f30892) (w 0x1e4c35f4305821a 0xb8c35981b7042a 0xac17284cf094a 0x8842e78972871f)) (q (w 0xe3c38082e50d66 0x434182802b0dfa 0x114c1bd838106ee 0x1c02086c10b0802) (w 0x246410a84a505ee 0x57438f84350d7e 0x1bcc35382cb0212 0x1004229837b0892))) (q (q (w 0x1cda085c10b021a 0x564353410d8056 0x2c429342f78d2e 0x1a9a182c41d0816) (w 0x1e7409d438f82ba 0x88417744338056 0x12963d682f4886b 0x85426fc02b0cd5)) (q (w 0x230a29ac20b0a67 0x14a42f645618056 0x221449080f51042 0x1f221a3c02b068e) (w 0xac44245b18c02 0x1a1c0bf867c8b6b 0x171e1fd86ca8b83 0xb742e7c10b0d9d)))))) (q (q (q (q (q (w 0xac0a5813c8bab 0x21b438b84ea8297 0x41c4be850289d7 0x1eac2ed80a701b6) (w 0x1cdc07a81e70296 0x1afc03887ef110a 0x1b6c37f87050d4e 0x173c16f86b30056)) (q (w 0x173c16d84490baa 0xe3a083c6f309d6 0x42c367814b85be 0x3d437f4107820e) (w 0x189c11b832481eb 0xf1433885270af2 0x11cc37e86bf01ea 0x1a9a07ac6db0056))) (q (q (w 0xac37e86bf10b6 0x41c22480f48217 0x1bcc2e782db0baa 0x1bfc1a3870081eb) (w 0x3d607a84490db6 0xf5a083c5b11065 0x189c353822100e2 0x57401586bf0e02)) (q (w 0x3d437943258d4e 0xe041bb81d081eb 0xac110878883a3 0xfec2008322868f) (w 0x5fc06686a887af 0x19c42bc8889050a 0x42c36d44eb8056 0x1acc105821505be)))) (q (q (q (w 0x1742085c45303a2 0xac37087790442 0x1c240bf86c48a07 0xc9619285028b63) (w 0x1acc16f84cf036e 0x7441bb83810216 0x13341eb84530b9e 0x173a07ac0f50f02)) (q (w 0x1fba07ac0f505b6 0x58434b410b8056 0x746015886482c3 0x4fa09dc02b0275) (w 0xac09e413f8056 0x5060158140827b 0x104a1bbc02b0821 0xac20743d78056))) (q (q (w 0x10460158438881f 0x139a1c9c02b0725 0xac3e044138056 0x114e01585e28873) (w 0x218a266c02b0dd9 0xac43c44e78056 0x173e01588888a07 0x15922eac02b0e75)) (q (w 0xac33845658056 0x179e01586748bc7 0x18e22f6c02b0ce5 0xac15e45f58056) (w 0x165e0158596857b 0x192226cc02b09b1 0xac48d46018056 0x1866015871a8c23))))) (q (q (q (q (w 0x1df22aec02b0ab9 0xac33246398056 0x194601588748c93 0x18f2260c02b0981) (w 0xac420463d8056 0x174601585d08ccb 0x166a334c02b0f4d 0xac452459b8056)) (q (w 0x19c601588b88cd7 0x22ea339c02b1099 0xac3bb46758056 0x1b2e015890a8d77) (w 0x1872376c02b0e81 0xac441461d8056 0xae015888e8def 0x1c6e40984a90ee5))) (q (q (w 0x1a7a392c60d06ed 0x5ca336c66d0d4a 0x141a302c6050a76 0xf5a272c4e5107e) (w 0x1f244d346a58f3e 0x1cee38e813c8e6f 0x25b2311c0fb0c46 0x3ec09e474181d6)) (q (w 0xfbc05385e88ee7 0x4c0cd84fe87df 0x81c102809f0072 0x1d4c3d4813f027a) (w 0x12c428444ff84ca 0x22bc0f988728bd3 0x1cce0d1873283e7 0x179417a84ff05e5)))) (q (q (q (w 0xa5c16282ee89ff 0x6e40df857302d6 0x81c102817702fa 0x15923bbc5e50f52) (w 0x1eac2da477d8ea6 0x13c08981288f03 0x12e60b784b88f13 0x21623c7c1c10579)) (q (w 0x742198c3370662 0xf1c20841d1878e 0x1e6e234870e8f27 0x1712309c6130821) (w 0x224a2e2c30300b2 0x1bac3ff8301115e 0x1e7602c884e8dd7 0x13230dc61b0aad))) (q (q (w 0xd7441e87a1010a 0x1e9e08688f08f3f 0x1ada3e0c0610279 0x1f363f186d10cd2) (w 0x17ee36785fb0d2d 0x22aa0b2c1650c39 0x1c7a3eac4c906ea 0x1f1c2f6471f82ba)) (q (w 0x1f8e30683d68fbb 0x50228bc5170b69 0xee428347ef80e2 0x1ff610f84de8feb) (w 0x8d240ec2dd0d65 0x17b241bc16f02e2 0x43433348418c6e 0xa6c3d3466789aa))))))) (q (q (q (q (q (q (w 0x216e0ff8288909b 0x265a431c2210f4d 0x1d441cf83a1069e 0x15c6050857090cb) (w 0x21b6121829b0509 0x158a43ac6250bc5 0x6f43f345638f02 0x4f415d8035001a)) (q (w 0x185c2f3857d0b2e 0xf6c12d47818b6a 0x1c942f343dd87ba 0xb2c2b14725860e) (w 0x10fc2f584428ac7 0x210642084c28bd7 0x1b5243cc29d0dad 0x12ba441c6f90212))) (q (q (w 0x22442b244af86e6 0x222612082bc910b 0xf0a447c77f0c95 0x131c0ed4337866e) (w 0x76e10987a103da 0xddc1eb83ed0799 0x179414d891683db 0x138c37543778aca)) (q (w 0x157c1fa85368787 0x43433182cb0ac6 0xe8409881da898f 0x2043cc87f5073e) (w 0x76e1dc82e1045a 0x4f2116c77d08bd 0xa5c14c82c7104e 0x1e9c26f875301b6)))) (q (q (q (w 0x15ba22fc5650826 0x4e440f82b9058a 0x173c40888868a6f 0x15fc3d285370b2e) (w 0x74c26845378aca 0x1df409e46eb86be 0x19c0368536910f 0x117c16382991123)) (q (w 0x4342ed82f305ea 0x224e18889aa88bf 0x1f0a39dc73b05e5 0x2bc3d847c386b6) (w 0x1ec606686f6815f 0x227614d80cd08a5 0x10e2452c0710725 0xa6c144443980c2))) (q (q (w 0x1ef63de86fc915f 0x22de35381e70db5 0x3ba41dc2211075 0x88437048b9921a) (w 0xac2c988a49177 0x164e03886a88057 0x1a9a1d5c3ab0e01 0x14401748c38b2e)) (q (w 0x18cc21c402f8006 0x14609986850e2a 0x10dc29c82ab1025 0x1cca155c16d02e2) (w 0x2d400444378656 0x1c5600189228873 0xdd61d183750741 0x2282399c88f0a05))))) (q (q (q (q (w 0x23da013c193004e 0x59c3c4488f8442 0xd5e37483568f13 0xba374c15d1139) (w 0x564311402f82da 0x1c6e0b8871a8c47 0x1cee030821f0e75 0x175c43982ab0a49)) (q (w 0x149614f869e8557 0x26da44ec7511345 0x7c18c80030e9a 0xe7a3a6c52f04e2) (w 0x106a450c71912be 0x1141d748c58a36 0x51429140458082 0x60e29c8182828b))) (q (q (w 0x1402455c4ed1155 0x138c3ea8507119a 0xa9c36b47d5834a 0x23b614f85d4919b) (w 0x1a8c36c81090d91 0x1afc3d886ce91e3 0x75a3d8c6a70de6 0x239409e47e58fca)) (q (w 0x95429346398c72 0x97c125425587be 0x54c09682f68497 0x23d629286ae91cb) (w 0x1c4243cc8790d6d 0x1aba47dc6c5053a 0x1aea3b0c6a90ec2 0x245a35dc1ad1062)))) (q (q (q (w 0x8a433d4907853a 0x8a426f490b8d5a 0x1f7e3ef86a69237 0x248635680710dc1) (w 0xb5e16582d70d25 0xf9622283e5088d 0x1152337c2cb0cdd 0x174c268492380b2)) (q (w 0xd743b349258992 0x24ce17186328ecf 0x1aa249dc64f081d 0x259a4a2c6c101be) (w 0x23a2200c4010e2e 0x6a449248e986c2 0x14ec32041a988e2 0x10744cf84428c83))) (q (q (w 0xce41ed888b06c2 0xe40ef8900928f 0x210a480c2b9056e 0x24be18787ff125e) (w 0x137a4a4c3730899 0x1004489490b9216 0x3fc34944018952 0x3f634a86cd01fa)) (q (w 0x3d207fc1c10b35 0x142ca46959072 0x25fc415856e8b2b 0x1152415c2970532) (w 0x1f6a489c1bf00d2 0x66c24147db81b2 0xdf4439419b8346 0xbfc1e1494d8bae)))))) (q (q (q (q (q (w 0xc043ff85e88787 0x25463be87728bd3 0x1efa4a9c471016d 0x195e1e88657130e) (w 0x1dba3dfc8e30fa9 0x13042e885db04fa 0x1f5616581c1021a 0x255636984690da1)) (q (w 0xc022d1c5a30d85 0x129a198c92d0662 0x16b40e444a78c5e 0x1df63be81408b5b) (w 0x1326264875709a1 0xc02268c35f1315 0x4b219ec989067a 0x1c02780c304ea))) (q (q (w 0x4b624b893c8187 0x13fa27cc7dd09f1 0x1d823abc21f00c2 0x1ad43d347618fd6) (w 0x24f61a8808c8fbb 0x1c023abc7570ac9 0x1b3a4acc6cf0cca 0x209c42f495b85b6)) (q (w 0x1ab410d82171306 0x15942f2867309be 0x2c4ad82e30596 0x1acc2f3857d0dce) (w 0x12a44ab485f85c2 0xa5448b86ce92af 0x257e16d85650bca 0x256a4b0c60d081d)))) (q (q (q (w 0xe3a4adc5e51232 0x256c2b2496585c6 0xe3c17086b30442 0x255e4ab870105c6) (w 0x1c7648b871d0e4d 0x1bd23fbc01d0fed 0x257a4adc6a90cd6 0x2044328495f92ca)) (q (w 0x1a9c13382370ade 0x134c013855f0526 0x85c28485070966 0x158433182150436) (w 0x1b3c165810d09be 0x2594171895f0fee 0x2c16d82e10d66 0x1874342402792ae))) (q (q (w 0x1ff616587fc84cf 0x259436786471095 0x9c16d82e10d66 0x255e14a87dc804f) (w 0x1f603e80eb1091 0x1d0418d80270f89 0x1d5c353431b80fa 0x1f4342831b010e)) (q (w 0x9c42f82e10d66 0x1e84267402792ca 0x1194265407d86be 0x44c03b81508637) (w 0xcbc462863a88cb 0xc0446d86770602 0x25344868861113e 0x5142a9463b8952))))) (q (q (q (w 0x5161e88539083a 0x8340eb45538602 0xd4427184e50a0e 0x186a106c3b1102a) (w 0x10a42de43518966 0x59c23244b385fa 0x106c244830488cb 0x12240588420860b)) (q (w 0x952272c51f0a46 0x152c20d83050912 0x1954263430589ca 0x136449c850d0913) (w 0x18dc26a8057097e 0x199c2b2857f0bda 0x24e424444c78596 0x143445a84f48913))) (q (q (w 0x15c25f84d9098e 0x15fc2f686370f8e 0xb2c33383f50aca 0x131e26a856306e2) (w 0xdc4263832b1181 0x1dbc31e84f50532 0x15942f285ed0f8e 0x158c165866707ea)) (w 0x174408432b89aa 0x2ec13f0276 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(12,72846304000435343800713398),(15,127008760782983),(16,1693419988063158328),(19,136903090692231),(21,23879015370789649801011222),(23,6494033124651959435403),(34,986403230782185611),(40,52593586324462196417093654),(41,72845418363038630533013646),(43,1414162722278776874),(46,117578587760862821385158673),(49,2914855805465093472273),(58,23575750664013640577925126),(62,1062978718636040331),(68,1040445326933483655),(70,8670987639222433071242),(85,8117414157133615882380),(87,120960977133715),(91,133605830647955),(96,9187564043773251289260),(97,544757696257672149702823518347),(104,1441214006856900640),(120,117659959279767),(122,1094496220117393614),(126,8043618172539943247899),(127,481918149437284378),(131,4169446096400049102880),(133,66524144861216),(134,413),(135,27202970889757340920266758),(141,986406526565662867),(143,1035947225669755014),(144,932325396946477190),(150,1612416773058781282),(152,128106460790951),(157,1288047087694594070),(158,1288047087694594062),(159,1288047087694561294),(160,1288046537603203086),(161,1121528814205796553),(162,9187573042178493685946),(163,9187577560622870315190),(164,1094495120403939478),(165,1531937),(171,86871888756769),(173,8486470663288824971407),(176,1277985),(177,1040450275608436886),(178,3758481425),(180,111234457600773039487164461),(181,222104838832168),(188,31131758528153741401669642),(189,13208413748962376736809),(193,75264598429080764441837767),(194,10847144907794660253719),(195,9187573052624927580329),(197,1040455772629491847),(205,1612345298024603689),(206,891425031574052344718489616454),(210,129207784546474),(211,75264524655623515695136942),(212,75264598447103409489789108),(213,74962330121229603585056975),(214,927828394320977935),(215,7674741838959682371724),(216,1040455771018895529),(217,517946396431876118),(226,17531121683048928624328710),(229,8670987641972487217325),(232,517964540790104090),(237,1085481322133446801),(243,355810211233259542),(246,846853145309220564801958363154),(249,1121528813870252205),(257,1360149213027319846),(261,132505983885488),(262,8892389103253648261258),(263,11437526324480443850790),(277,33851841631294956146851856),(278,409860003831472142),(280,1121528812259319953),(292,6368958884011645846577117779017768),(293,34456525938062699905761286),(295,126456051392551),(297,1094498968694874259),(298,1094498968694907027),(307,79168595681312),(309,133605830893749),(311,73450582456316567458594962),(312,1040455773166624934),(313,13577348635934797389872),(315,136355885252797),(326,1080992564033462302),(327,75264598474127207284015278),(340,1040449725315334286),(341,616567590700045578468744102033),(345,91276150149420264703877134),(350,32438948806682),(351,12617969311018801094687),(363,12483526717),(379,10604478497),(380,36272091640008665385730100),(386,616567590404884153696295239827),(393,1085481323139809415),(394,995413729444282515),(397,1080993118353334442),(401,8486475169637500305608),(402,72544035606993246276149290),(405,36271944034517133012926512),(408,1058466323519627468),(409,85765866643483),(411,1080983221607956624),(412,1094495670428688586),(413,15637487750),(414,1094503917571219660),(416,16108069005),(417,8966171583096624423118),(419,1116992770729697312),(420,968361341193699466),(424,1121528812863619241),(425,954876934080757899),(427,1053963273782313099),(435,1094493471136538771),(437,8634058129426230091926),(442,113813212414094),(443,3959873568),(449,12322888959833724805134),(453,1441184319505956881),(455,1294369),(456,26599578080272879938953242),(457,1504245711217672206),(458,117659959222411),(460,8929210537655454359691),(469,131955220938833),(470,98416425255046),(471,986403230916870298),(477,132505379938449),(478,1085494517279621265),(480,9187573055923462799541),(481,9187564045424532250829),(491,1540278906820018198),(494,8080642294215360282803),(498,8929210537655118545042),(499,1089990971155439762),(501,1094498968695120058),(503,28110587807869520008265734),(512,9187568552323835470024),(516,1179681),(517,8966135548799832473746),(519,1540279456911474710),(520,1558295504352788506),(521,17594266599438),(531,16643727447),(537,16926990787607296603275286),(538,1441214007192518703),(539,36271648864106050285371436),(540,98416693690502),(541,70730204160228680669446282),(544,8117553796212875042955),(550,3431499767861029175324),(553,2066251526631850164238),(554,463901001343385614),(555,986402131404865678),(557,12618090910408166268950),(558,8486430102296889712670),(559,2914851306263915266079),(560,1117010367815032890),(561,1080950782457413665),(562,716158662482206859),(579,891425031574052344718489354278),(580,36271980955053816499568689),(581,981899631557959818),(582,124807925784691),(583,8523413684433464967302),(584,4243016880121228558358),(592,1085496717980688557),(594,1441288232414609440),(595,15053083657681976754216),(597,73450766923757856256327884),(599,33853944816850376856010792),(601,9187573049875075080398),(602,1657386792527921199),(603,9150670557827942711496),(604,1117024664621220021),(608,481918149437308975),(612,581900130225930512271197724686),(614,3221487645),(616,1058459725174530187),(619,1017933926738837618),(620,3959832618),(623,4026925088),(624,8744815151213861757070),(627,66528171720760),(628,15052930516600733884422),(629,8486213873437535256623),(633,164378196393990),(636,62129386946608),(639,15975096566455256473614),(641,10551803340134145040406),(642,120407194820742),(651,63779392602162),(654,73451099037210425460940954),(658,819742001720664094),(662,777497073694674804761036185626),(663,69823804979453883109982342),(664,579412160151433472213808234528),(665,11878760480),(666,1085489019988967456),(667,1196798353319429846262175928238086),(670,134706416476340),(671,1117026313418735794),(678,16108044397),(681,75264598361526219671404730),(682,1121523865061097589),(684,1094503917571063974),(686,7785513052),(688,4026990624),(689,7248511035),(690,432),(691,213856219643910),(692,8486466158039661658246),(693,216055242899462),(694,218254266155014),(695,213308745809960),(696,34456525915544702910005271),(697,222652312666118),(698,224851335921670),(699,224853617901608),(700,3449143),(701,4206335084793312657414),(702,3514655),(703,3547451),(704,1094503917638443174),(706,13208386729564038815782),(708,3547417),(709,936862535503691847),(710,3383583),(713,8486213898727913283599),(714,8966153565948462940307),(715,17594266632214),(716,972895730972352647),(717,32989308600346),(718,220455571390504),(719,3187043),(720,3187015),(721,8634112154473641828406),(722,162181455118376),(723,3186987),(724,3318087),(726,14905446625006609326090),(727,2213825487468602064910),(728,8855473083357954695207),(729,1302586),(730,416),(731,94902890714777104454901799),(732,1058459725174284427),(733,3186995),(735,26296202859679909463449626),(736,8486322008206566809616),(737,164380478373928),(738,7342448204467465879583),(739,133605495578802),(740,1292563332980850710),(741,3547447),(742,3383611),(743,30790016974870),(744,26391433527334),(745,130304208887976),(746,66528238829624),(747,1121528814205984944),(748,10551929453568162258970),(751,3088705),(753,420),(754,3547457),(755,428),(756,9187564032779678744752),(757,66499000698567076326113426),(758,424),(759,11437499272096421175334),(760,3318099),(762,544999332425383991),(765,1441254145809383456),(767,3514703),(768,517972787932479526),(769,3187027),(770,616567590146571189319584022696),(771,186368428949510),(772,3088727),(773,3449175),(774,3514711),(776,63779392733266),(777,1292583126337929242),(778,3514715),(779,3416379),(780,32438814507037),(782,30789479956497),(784,11585037196439035723823),(785,2176931990524217401358),(786,3449191),(787,1491001),(788,9187460452737296728210),(792,13355929156955920621615),(793,10604380193),(794,132505178595344),(795,3481963),(796,86446239720617418101612558),(797,9187573055923462791344),(800,1121529913650462901),(801,1058466322915647630),(802,133605831188693),(803,114912857038895),(804,66528171753532),(805,1414162721943052317),(806,3449203),(807,16644751449),(808,32989308665882),(809,1058460275534078091),(811,8966135551550423122054),(813,3449209),(814,12281397278),(815,70730683825120790760251596),(816,7600878300365559554063),(818,62126366777376),(820,463901001410535438),(821,409860004838113311),(822,117659959279639),(823,486439341250707488),(824,544997681010171936),(825,62126433886240),(826,517946946456313882),(832,119861331779735),(840,1058470171273437386),(842,8966113033551817031834),(846,747786512751789650465547075598),(850,1292580927314640918),(856,6715398548333900587023),(858,131953073455153),(861,4868288383930469227183953877917722),(869,708167595791243854139286085654),(882,8043744286519219970071),(884,30239791243278),(885,1058470171138973835),(886,66527433523256),(887,12618090908207934595091),(888,10551929453568162258958),(891,409860003831472150),(905,1094495120471548102),(906,1035945575932190859),(907,14832836817),(908,113813011112078),(909,9187568552323835166893),(910,3357573164581626568726),(911,32989040074778),(912,1040449725315760270),(913,1058466322848104590),(914,463919145969901590),(915,10551947470165694996502),(916,9150666051479267508390),(917,1058459725644046478),(918,102260688543771),(919,1094503917638443206),(920,8707921672960638042284),(921,2176940998273362272278),(922,8486484160886587252763),(923,1441252493656293408),(924,1080993118353195178),(925,2213820975621899239441),(926,3481959),(927,9150639029324163661929),(928,972895730905047175),(929,8671005660219421343883),(930,1058466873409683663),(931,1040450275608486038),(932,963879732268687506),(933,1116992770998689846),(934,69823804979456633566838958),(935,522468138336845856),(936,116562259992721),(937,3547423),(938,11142297321521979711530),(939,25840670990353),(940,1441214006924009504),(941,2482463),(942,1080949679992578107),(943,114363101986887),(944,931005871429635979609993838622),(945,1099011914909573335),(946,995413729243398294),(947,986402131270672523),(948,11142315338119512449038),(949,9663946783),(950,1396182408629731366),(951,175925820325936),(952,118211527385238),(953,10551803340134145040398),(954,1094495120404078731),(955,130868396936808676827742222),(956,8486430115490425069607),(957,2629947),(958,17044175241230),(959,2580767),(960,2170366398229017461856369264246802),(961,116008611299462),(962,1040449725382910154),(963,3481903),(964,8117283551094550700171),(965,716152614698401870),(966,119860592730187),(967,481917599077490714),(968,1396217593001721878),(969,12765664862997775466522),(970,4464630028177397710880),(971,9150620988537844391975),(972,1085495067438088337),(973,9150638968851158327395),(974,936862535234707471),(975,8080610766818475344011),(977,2547999),(978,17833685210871661313736710),(979,3758489632),(980,3547439),(981,3416445),(982,16644489273),(983,213310893555784),(984,981886985563258912),(985,1094495120404390089),(986,11437373169657520111647),(987,3416411),(988,6125438744705404038538038238920710),(989,8633787858466026315806),(990,128658296430691),(991,8892389113699075989684),(992,10551749296938616569873),(993,1058470171944542347),(995,3481969),(996,1441214007192444960),(997,131957301846188),(998,747786514375157185341655736334),(999,1040445877024596103),(1000,11585037195888474431514),(1001,1085484072322023622),(1002,481917599413043247),(1003,8634058125027579117706),(1004,8486484158686758821927),(1005,11437373171306787553299),(1006,1080959577744670752),(1007,113260301246479),(1008,986406530055766216),(1009,1932092074401251350),(1010,56221766037669437796352171),(1011,1918659564040838266886),(1012,32340684347767820887670790),(1013,1116979576859156510),(1014,126454441230369),(1015,10551893420373029634070),(1016,11142315338119445266446),(1017,1117021357562339383),(1018,1085497266461343889),(1019,114363102060679),(1020,27448025128),(1021,747805852612901954708832616486),(1022,32438747398161),(1023,132505379938511),(1024,13208332681418425950255),(1025,1914089222441812010),(1026,1058466873409659027),(1027,1058466322848465038),(1028,129207784038539),(1029,1058470170803527819),(1030,1058466322915647623),(1031,1085487920612253835),(1032,1751932692720738310),(1033,1121530463808970936),(1035,8966135553199758000274),(1036,963886330949066886),(1037,11585073225236054728730),(1038,1531950),(1039,1751930493697449994),(1040,3416427),(1041,1103514963975757970),(1042,6288294709540321106910483858055195),(1043,17833574498879822037737478),(1044,1823983689688825871),(1045,117276946601783268303298598),(1046,1058466323049865370),(1047,83022926962826),(1048,131951059410991),(1049,1711429987989159996),(1050,8670987648569691291822),(1051,131953543487662),(1052,1094495120404332698),(1053,1657386792460615727),(1054,114363102093451),(1055,129206173704365),(1056,58830449360938),(1057,1085485721589465289),(1058,118211594494102),(1059,120410617782426),(1060,968387729405624455),(1061,3959816224),(1062,3691380768),(1063,936862535235256395),(1064,136351656050720),(1065,9187577558973267247304),(1066,1010267275345448851108805279782),(1067,1094498968963555482),(1068,1058466322915647686),(1069,93693817303194937204064271),(1070,6715263390866586460175),(1073,62126165450784),(1074,8523382166934332252302),(1075,7261399777570449922909246547361830),(1076,127007620407462),(1077,175925618802717),(1078,1396179110094749715),(1079,1630365194696540234),(1080,1918682085888138297359),(1081,1121528813870252208),(1082,359),(1083,1094498968963309715),(1084,1116994974383554617),(1085,66497856824778177679360139),(1086,1040449725517127830),(1087,936862535235395729),(1088,108202661326189092844003375),(1089,8855419042361449373723),(1090,30239925518358),(1091,17594266632206),(1092,517946396431958042),(1093,118761685926023),(1094,1121528813870096557),(1095,8855491099951259574315),(1096,195612359892269427698423816207),(1097,1085494517682487497),(1098,75264487744112722557165768),(1099,16106528815),(1100,1121523315976364201),(1101,1121529913046130869),(1102,968390482009923719),(1104,1067469673812541582),(1105,208923651702844),(1106,12322780866295170981919),(1107,9150679564477508780242),(1108,1121528813870317752),(1109,72544220164525770350887084),(1110,1040450275608510671),(1111,170427993604118),(1112,12027736552154121953286),(1113,62870378371646739346210952),(1115,927828387811295254),(1116,75263639076759851607670918),(1117,1080977165501472815),(1118,1117005969499996217),(1119,936862535504150543),(1121,86863566290966),(1123,1080993118353596618),(1124,8966198612941531087050),(1125,1080993118353457354),(1126,136351924568121),(1127,8855495625552529318092),(1128,108203104088588605979025455),(1129,66498742345067554189582476),(1130,16644776141),(1131,8929206035155875692742),(1132,1117010919316668566),(1134,8966203116541158547657),(1135,1094504467595583690),(1136,9150639005135377129515),(1137,1085496717980950733),(1138,8117414156033902870561),(1139,614090803558139169737283010694),(1140,8966176086146227085451),(1141,127008761258150),(1142,66528238829623),(1143,1040450275608019079),(1144,8043708259925788049435),(1145,8929215044004330766538),(1146,1116992773749678110),(1147,8855491099955487432747),(1148,1302574),(1149,1117024661197946937),(1150,1085496168560664777),(1151,121510733349021),(1152,6368939076971017257972522568499240),(1153,8560329705972183711912),(1154,9187568552323835429075),(1155,1441218405171912736),(1156,1085496717980852429),(1157,8855148803290573307934),(1158,136903762043084),(1159,1121523315976560841),(1160,1121529363693281496),(1161,3800385095994014294027),(1162,1121528812863561843),(1163,175925820325920),(1164,175925820260384),(1165,62126433763345),(1166,1612416766616059942),(1167,108208048433055081739894822),(1168,8855364983772758269967),(1169,644071375254183978),(1170,1058470170803470504),(1171,819742003734659211),(1172,1085481322938507406),(1173,599234011486632664189098901639),(1174,1058466323519676623),(1175,8892299034010014261387),(1176,986399382491603098),(1177,12282101793),(1178,1058470171206344843),(1179,1711434386572542012),(1181,12618689956778504503318),(1182,71032730763038616022532234),(1183,1121529913046376658),(1184,1085496168627699915),(1185,9187564043225576104141),(1186,8486322015906839584791),(1187,8966176086696251818199),(1188,4021809092317688692764),(1189,86441553801713007995387935),(1191,121510196502728),(1192,265729972281516046),(1193,1094503917570711699),(1194,8634112156672665083962),(1195,1080965627072610336),(1196,131953877966880),(1197,69521278119882135087472672),(1198,9150666051479267909830),(1200,1932092624492707862),(1201,5903674262249538740366),(1205,116009685147786),(1207,32038674276311596202786826),(1208,1094503917571096746),(1210,579421832554398342737652990090),(1211,977397131509285006),(1212,1842004685268148230),(1213,175929981050912),(1215,213308745850927),(1216,1824007878944710662),(1217,175925820301344),(1218,222104838873135),(1219,133605831155925),(1221,932356186829086859),(1224,120960977551507),(1232,8080651300866537078923),(1233,968388282986668167),(1235,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd21b8c983104d 0x28c20844c789a6 0x179c30a81030b2e 0x13963bf87728207) (w 0x165c2b082b10b9d 0x143644682d88563 0x24ba28fc7ad0ac1 0x57c42545bd85fa)) (q (w 0x1564381461b8452 0x166c17585d08ab3 0x195606187888c7b 0x44c3c484050185) (w 0x101648685528187 0xdd42a9c055035d 0xc3c43f43b38766 0x17ba333c7510602))) (q (q (w 0x251a2dbc2410b6e 0xe443534677867a 0x2e605c84428723 0x1c0a3bfc303109d) (w 0x1e9415b45278a4e 0x119c28885268f13 0x8f415c47a1878a 0x165438142cd859a)) (q (w 0x1d7423184de8b2b 0xf040b947c58daa 0x1c444341f383e6 0x1b6433586c88783) (w 0x7bc46946d98782 0x1cfc38641f183e2 0x112c26e855c8e7f 0x90414b89008897)))) (q (q (q (w 0x23fc22044dd833e 0x804442444186ba 0x19022aec8890482 0xf6c381481588e2) (w 0x936126870287b7 0x1c0a128c2510e05 0x1484381453b8a76 0x148e29187028a43)) (q (w 0x11da238c4710e05 0x146c38144778a16 0x96e285825a8a37 0x1c0a1e8c3d10e05) (w 0xf6438143d587aa 0xfa628583e887b3 0x1c0a1f0c3e10e05 0x142c12c43df87be))) (q (q (w 0x14e629c870284b3 0x208a413c8390e05 0x142c23a48238a16 0x20e642b870288eb) (w 0x235a427c8a70e05 0x237438148578a16 0x1cbe397870290bf 0x1c0a322c6450e05)) (q (w 0x237c381428f851e 0x1c4e389870290c3 0x1c0a43fc50b11e5 0x9bc3814887930e) (w 0x51e0a3870284df 0x2442446c8c90e05 0x9ac381489f8a16 0x14fe29f870284d7))))) (q (q (q (q (w 0x1c0a3b1c7630e05 0x102c38143eb87d6 0x1dd63ba87028817 0x1c0a3d9c7b30e05) (w 0x226c38141498292 0x205e40b87029137 0x1c0a453c9710e05 0x142c0d54187830e)) (q (w 0x147628e87028357 0x1c0a129c2530e05 0x142c495487790ee 0xe662858398916b) (w 0x1c0a05bc0b70e05 0xd0c38140f581ea 0xce619c87028687 0x1c0a255c4ab0e05))) (q (q (w 0x142c482436786ce 0x1c6e285871a9183 0x14f2302c6050e05 0x1604381453d8a16) (w 0xaae15587028b03 0x1c0a1f3c50b07cd 0x24fc38141838306 0xf9628583e4918b)) (q (w 0x1c0a34ac6950e05 0x190438141a98352 0x232647487028c83 0x100212ac2550e05) (w 0x254c38144018a16 0xcf619e87028a17 0x1c0a0a2c1450e05 0x18ec38146578cae)))) (q (q (q (w 0x12ce25987028c77 0x1c0a182c3050e05 0x101438145c78b8e 0x19de33b8702880b) (w 0x1c0a0f9c1f30e05 0x1d7436a4703902a 0x105419f80288ebb 0x1582014c8d9085e)) (q (w 0x11c43d48158536 0x17b4234880290f7 0x1b4c30086d09007 0x17262e4814091af) (w 0x13d224cc4990b09 0x1ada21bc4f7086e 0x13d636986d111a2 0xa6c27bc2410b9d))) (q (q (w 0x2366120878e8d6f 0x21fe21f83f910fd 0x14ac49b89490abd 0x237630585e291b7) (w 0x8dc291445b88b6 0x23a602c841291bf 0x19ba479c2cb0ac1 0x1512482c21509a6)) (q (w 0x18433449118a52 0x24be43a84829257 0xbc249bc21b10cd 0x177e14e85450bbe) (w 0x61614381850509 0xd222aec55d0ef9 0xbac2db434981c6 0x5dc10e82069273)))))) (q (q (q (q (q (w 0x24fe09b881f0ade 0x135c05b80b10291 0x14a446f40b184de 0x9661368258816f) (w 0xbba136c29d05e1 0x1af2137c5650bca 0x156c28b42ef915e 0x9041e3867503a2)) (q (w 0x22be26a88028ab7 0x24aa46fc665134d 0x48431942238446 0x237646e840e8243) (w 0x152620786090a91 0xd4e2de83530fa5 0x16f603c87510739 0x1a9c062838f11d1))) (q (q (w 0x42430946098746 0x1a0c33f86cb0c27 0xd14004835d05b6 0x1b2c03084128d97) (w 0x1d043048633078a 0x31405986a7082e 0x184e30987268c13 0x1b52304c609134d)) (q (w 0x256435946cb90c6 0xee41c782db05c2 0x2430480790742 0x182605984170e82) (w 0x182e2f1860b1275 0x31407780270dce 0x3be30480b3078a 0x11dc43483d50601)))) (q (q (q (w 0x125440387f706ea 0x1240944609803a 0x184c367403f807e 0x1f8c2f340498de6) (w 0x3bc20c87488c27 0x234434440ef8166 0x3c2393c67d0d0e 0x227407640f181de)) (q (w 0x3c41e880ef0166 0x1c0412780508e83 0x1d0435980c50d4e 0x10643ff80230ab2) (w 0x3bc076859907a2 0x14607884170166 0xb743a086330f61 0x1a82028c0ef00a2))) (q (q (w 0xb74024869f0366 0xd1431983c5018a 0x18410f84528367 0x1a9c35f86850536) (w 0x741d181b30d66 0x3bc06280ed0c66 0x3c420c80510166 0xb0409780fc8367)) (q (w 0x5c412d859701f2 0x132c39c831b0682 0x31402440fd88ea 0x172c3ec82ee825f) (w 0x8ec0b542ef8aca 0x2604412821d0432 0x1afc380824f0eaa 0x165c3d485cb05de))))) (q (q (q (q (w 0x4bc16e86b30aca 0x6dc37e800b018a 0xfec1ff80c501fa 0x268c1dc841710ae) (w 0x741d183450366 0x3bc07686a70832 0xf1407880510166 0x1acc32384f880a3)) (q (w 0x314380804905ba 0x1442498497074a 0xee44b583c50d4e 0xe8c1a281b31346) (w 0x2cc07780ed003a 0x1042024c0f10832 0x122028c5e70c2a 0x10640d985b9071e))) (q (q (w 0x5b43e5404981e2 0x11d42678869031e 0x1f0c2688043008a 0x2442c880706b6) (w 0x201c1ad801d0fa6 0x2cc02483db079e 0x126078841901de 0xe8c07ec0b3105d)) (q (w 0x1a32097c0f10832 0x126424b86110aaa 0x88c344872708d2 0x1e440bf85e30c4a) (w 0x1afc2b285cb02fe 0x1a9c0d9c7010dfa 0x16f44c586b30a5e 0x3143e9812f0006)))) (q (q (q (w 0x106420b80ef078a 0x3c41ed8477079e 0x6cc359412f8092 0x6ce20b83c5018a) (w 0x130c25e81e30389 0x90c12086ff03f2 0x20842f1864d0a32 0x165c01987bd0b6a)) (q (w 0x31400586330826 0x1afc004847704e2 0xd1405983c50366 0x4bc1ae896b04e2) (w 0xf6c077804908ee 0x1fdc004400b81e2 0xf3c059800b0ffe 0x2e078812f06ba))) (q (q (w 0x2c3a880fd0741 0x4bc1ae83cf0832 0xa3425e400b81e2 0x743dd88210626) (w 0x1aac00486a90b6a 0xc044b582710016 0x4bc1a2834f06ba 0x2cc1ed83cf08ee)) (q (w 0x1f5a005c04901e2 0x10640598009003a 0x249c02480f10016 0x1fda005c0b301de) (w 0x23d4431401d8ffe 0x11f41eb40498d5a 0x179c2e884f90c1a 0x1b3c37e82210382))))))) (q (q (q (q (q (q (w 0x2252078c7010dfe 0x2cc34083e305fa 0x4be13386b281fb 0x2f20d9c2e30015) (w 0x2742ce858710d6 0x6840f2826907ee 0x129413680f7050e 0x183c2f285890b96)) (q (w 0x1c1420785f50a92 0xa6c1e280c5084e 0x218c47c409d8d7e 0xf5424885b2817b) (w 0x31405e8701003a 0x760d986bf0016 0x3de17283b9025d 0xda42ac87f701fa))) (q (q (w 0x741f483e305fe 0xe540118025013a 0x2c059840d01e6 0x760d986bf0536) (w 0x2f438080f70741 0x1b9c07384190f16 0xe1c35f829b003a 0x760d9800b0166)) (q (w 0x6cc01284191031 0x8c0a783a28047 0xda200ec00b003a 0x182424a83e908e2) (w 0xe8c073896b0166 0x1e0c043802506ea 0x214c30540238016 0xf8c17e84090772)))) (q (q (q (w 0x11d4239851b100e 0x193a04ec977078a 0x2c07381b3028e 0xf1406288dd07fa) (w 0x39c1f183e90dce 0x2f61b480b30016 0xb7c20483b901e1 0x10f439182e50d66)) (q (w 0xe94011809d017a 0x1fdc1d183750dce 0x1e0c043802501ce 0x2c05983c5018a) (w 0xffc01f4023803a 0x5841db8667129e 0xe8c1d083750812 0x54c0d983950832))) (q (q (w 0x2c0118083003a 0x7648487be8017 0xfb405386070799 0x1b418387250c26) (w 0x8e20985970066 0x1e9a012c415023d 0x2c3a3403f8502 0x2764868087915a)) (q (w 0x137448c40a79286 0xcf2059c2cb122e 0x1f4a05ec4711212 0x101c33b40f1925a) (w 0x217c47187630602 0xc6407840f388e2 0x2442078c35b010e 0x7844b740f7892e))))) (q (q (q (q (w 0x21c443874c81fb 0xf84416411f88e2 0x1c5c3c2412f8a16 0xf6446241b3810e) (w 0x5bc1268902838b 0x62412b41e388e2 0x11c42c081e3124a 0x8a40af87a68313)) (q (w 0xd6c348880c83c7 0x26440924223919e 0x164c3bc4125888a 0x99e48685568453) (w 0x92a134c7e10ec9 0x1bc414587b50066 0x92e3a985cb0bb2 0x173a146c5390859))) (q (q (w 0x3dc29042ef81a6 0xc0419e816281ef 0x1eb4376870482c7 0x51a189c72f092e) (w 0x15640c683130a96 0x23bc18f84230e5e 0x195c427431388e2 0xd3e238800707be)) (q (w 0xda612b84b90311 0xda429f816f11cd 0xbec0d2837903a6 0x11c420583d102c6) (w 0xda6189834f0012 0xcf40b183d10839 0xde4405836882c7 0x58c23884e30012)))) (q (q (q (w 0x220a1b4c313069e 0x20c435d81ad0992 0x6d447280950756 0x5cc16c81890362) (w 0x1acc23888090a7e 0x1d6c31c41898d4e 0x21ec36d80710412 0x5d413b827911ca)) (q (w 0x5bc12687290a42 0xda417186a70312 0xf434a86b309c6 0x754430837d126a) (w 0x11c02581d3039e 0xbfc189834f0012 0x11c40b181a5036e 0x226444d8172807b))) (q (q (w 0x19040d4404b88e2 0x12c247840b082a 0xd640e981cf03aa 0x58c0d28313000e) (w 0x1f92025c03d08e2 0x944108818f02da 0x94c18285270b02 0x12c00483df04aa)) (q (w 0x58c0d28313007a 0x10e426b403d88e2 0x69401e87750292 0xf6238831302c6) (w 0x176c3e488fb0ac1 0x22f4431404b821a 0x1c427f41638dc2 0x1a42b341898aca)))))) (q (q (q (q (q (w 0xe440f406980de 0xb7c356406f8782 0x82415786d500de 0x284130897f00d2) (w 0x23ec14482850216 0xd1c36285b10e22 0x1e1c2f1857902c6 0x104a037c04b0bda)) (q (w 0x63e3628163819a 0xa1440f82610add 0x63c0ff80650512 0x42c2bc82170436) (w 0x1c4436285e30096 0x314154418f91f6 0x258a0d4c6e7034b 0x7fc125416782ce))) (q (q (w 0x104c2b287a700d6 0xc9c2a141ad81be 0x14820d8c49f0902 0x17ea0dac2370a52) (w 0x1e8c09d41cf854e 0x1d4432941d3850e 0x106c03c833683ab 0x1c82108c3a30736)) (q (w 0xc644ae424b8876 0x15f40fe8772849b 0x1ab42f387c50b36 0x118c3ae869b0daa) (w 0xbc40cf824884a3 0x9262f2857f05e6 0x8dc3d588a30a45 0x37c28187330b1e)))) (q (q (q (w 0x18bc251425385a2 0x9de06f841284ab 0x1e1c3f888710ba1 0x79c4d342798bda) (w 0xabe234870c850f 0x1ddc168c2ed1271 0x54417280590d66 0x38c01e42d982a6)) (q (w 0xc4e33589a6860b 0x176c07c858d0279 0x3b600380ec866f 0x2de2ea80b70b9d) (w 0x7c20edc2dd03b5 0x46412841f182e2 0xb6c1ae844701f2 0x1d4441e434785c6))) (q (q (w 0x1ab43ae873b0d16 0xd3e17086b301f2 0xbdc1a782d70ce5 0xb6c17183d50232) (w 0xe7a1a7c2e10d66 0xd74020834f0ffe 0x1d5c33c434f87aa 0xda63ab867e86b3)) (q (w 0x18621acc35912a2 0x19ec350868f043e 0xd6635982f706b2 0x1acc33d87fd0d41) (w 0xace15982f286f3 0x4f2179c21f0d09 0x15f42f287a90566 0xda41cac5e70aca))))) (q (q (q (q (w 0x1acc16d837905e6 0x115c02c80850242 0xb8c0038003101e 0x7a40ec412186ba) (w 0xcd4026879f012a 0x1d440ea85bd009e 0x115a0eac35d00f2 0x19bc36742f386ba)) (q (w 0xcd635a82db0a9a 0x5b40c989570525 0x133c446851d09da 0xbcc0218085066a) (w 0x3bc16d800303aa 0xf541c781210892 0xb8c1ae8445088e 0x2141ac40ef85f6))) (q (q (w 0xbcc03c82db00b2 0x1bfa077c2e301de 0x1ad42d788f7020e 0x1114224805900f2) (w 0x1f422b86b306ba 0xc0417082d70702 0xb6c07783af0ece 0x111c1ea838f0242)) (q (w 0x3be171835d088a 0x3bc020835d0e31 0x1b5408386d28243 0x17ac1bd883c820f) (w 0xb6c1a782e3000e 0x1d920eac0ef0232 0x171c23987430522 0x1040ea83010c8a)))) (q (q (q (w 0x1c08c85eb0242 0xb8c16d80ef069e 0x17342ed873683ab 0x3e41a381070572) (w 0x229c16b844905ee 0x8dc02382e10d66 0xdec18084070a46 0xd7402081d5073e)) (q (w 0x1c08c85eb0242 0x3bc1a782e305b6 0x1aac39d8688820f 0xa443c786ce8523) (w 0x148c11b8107101e 0x1acc1bd8301080e 0x75445382e1073e 0x17ac17b812105ae))) (q (q (w 0x11c08c8041069e 0xb6c17180ef01f2 0x1972077c35d000e 0x1d5c32e410782be) (w 0x203c33f81070d66 0x24cc3fe410785c2 0x41c17086b3101e 0x11041e286128243)) (q (w 0x19e400b80130dce 0x3ec2b9827111d6 0x1fc433d898502ea 0xc402c80830ed2) (w 0x115c2b287a9101e 0x3fc11e824501f2 0x48434482cb0982 0x11dc17086b3101e)))))))) (q (q (q (q (q (q (q (w 0x5e083835d01de 0x21c1a983f91341 0xe6400b41078632 0xf9200bc0ef020e) (w 0xd74003840d0e2a 0x87c34e412181de 0x9a20afc6b30cf6 0x1d9c22282d70a6a)) (q (w 0x57c3b5813f018a 0x179c2b2857d0f52 0x1640208083010a 0x4843738843101e) (w 0x1c120afc35d002e 0x1b3a0e7c90d039e 0x3a435388c30666 0x17940e7841d018a))) (q (q (w 0x110420483cf0aca 0xe7c3ff83b1079e 0x4843738843101e 0xb6c0af835d002e) (w 0x1a1439d86a6802f 0xb5c0ab86b301d3 0xf9407c811905c2 0xb8c23a81070732)) (q (w 0x1c40780170f86 0x1ab200bc0ef06ba 0x19cc12841078ce6 0x1acc08e80f9002e) (w 0x47417b82d705c2 0x57e17182f68243 0x1a2a083c2d7020d 0x19cc36a869b0c46)))) (q (q (q (w 0x2143598831020e 0x5c02c80790106 0x166a083c2d702be 0x41c179415f81f6) (w 0xc3c10841078242 0x4861ae844105f6 0x1d9c18787710735 0xf941ae81210016)) (q (w 0x464077835d000e 0x5e16d8017020e 0x5d446b86750d7d 0x14cc10940ef8606) (w 0x11d43e180ef020f 0xb7416b80f91316 0x1c8400b804705ee 0x46408e808506ba))) (q (q (w 0x13b427e821281df 0x95c0b78171032a 0x11cc22c84cf0b8e 0x3bc19c80b106f6) (w 0x1c00180470232 0xd7439082dd073e 0xd7422b8017010a 0x4c408340ef810a)) (q (w 0x208c1fc854f020f 0x1c5c083889e8243 0x11c003812106ae 0x41e091811905ae) (w 0xf541ab87170305 0x1b12083c1070243 0x1a942ec41318a62 0xf14485813101be))))) (q (q (q (q (w 0xc043a8837b087e 0x262c1818719020e 0x5c373839f074a 0xc04280ef0ad2) (w 0x47417b80f906ba 0x41e091811905ae 0x100421f887f1181 0x262c08387ff0242)) (q (w 0x3bc2b4839f0e32 0x41e1ae8003010a 0xc0c21383910d7d 0xbdc07c835d1316) (w 0x3bc3738107023a 0x13b2083c119002e 0xdf410984fd107e 0x1f0c26788a7091a))) (q (q (w 0x15a41cf898b020e 0xc023835d010a 0xd74042845701de 0x3be31387dc810b) (w 0xbcc04180790c65 0xe6c3b88044820f 0x116179835d0016 0x41c179807901dd)) (q (w 0x82a077c017010a 0x15943d487cd042a 0x7bc1ee82c08243 0x82c1a8823302e2) (w 0xe040778121096e 0xe5c18780250602 0x6cc23a87c3008a 0x1acc00b8003088a)))) (q (q (q (w 0x10c03c8059010a 0xf3c1ae882705e6 0x1afa012c35d088e 0x41c179805904ee) (w 0x1a9c00b80250dce 0x1722012c2f30106 0x1a9c342824f00c2 0x3140b887cb101e)) (q (w 0x171c3b2823704ae 0xdf435f833907b6 0x190c3a184751142 0xd7400387c3099e) (w 0x3e404286b3002e 0x4740918041008e 0x18043434043804a 0x1a9c3e086890b82))) (q (q (w 0xc0c05885e70afa 0x203c1d181570ad2 0x3e400b835d0006 0x47409180410232) (w 0x1acc0218473004a 0x1ac409e4045810a 0x1c5203cc57d01be 0x48c02184730162)) (q (w 0x14b2041c017004a 0x15942bf811901f2 0x10c00b80250246 0x1802077c0850d66) (w 0x5fc2ba849b09d2 0x236436a86d109ea 0x165c06680ee820f 0x7b2077c02501f2)))))) (q (q (q (q (q (w 0x1e943018309001a 0x183410e86e70ade 0x2c4130823f03ca 0x3fc2f384550ba2) (w 0x7040bf88d9057a 0x1aac35486a10d5a 0x48623984310d3e 0x37c2ae81550d25)) (q (w 0x48407786bf0dce 0x5c04286b301f2 0x464022811d0062 0x9409180430106) (w 0x556121828a8263 0x1b4c035817f020e 0x172c2ae877d0da2 0x55e2f186250aca))) (q (q (w 0x1a6410c82cd127d 0x4dc08387cd0da6 0x10340ab80d501b6 0x1ea42bf86250262) (w 0x118c04185650bc6 0x11409080ef0d7e 0x5c01883870086 0x46407c80850d66)) (q (w 0xc6012811d0246 0x9408e811905ed 0x9408e86a68087 0x179c03c8596808b) (w 0x1b9c07c808510ca 0x1041ae80310e42 0x1140218017004a 0x1b0c129869880f3)))) (q (q (q (w 0x148c11b86cf0f1e 0xf541ab8449080e 0x3e404286b300f2 0x1c8437381230232) (w 0x11402180170082 0x94023835d114e 0x90439940478062 0x46406f86970d9e)) (q (w 0x11c02280430246 0x1041ae87210dce 0x5c35f8031004a 0x5c4028008802f) (w 0xc61ed8442804b 0x832020c8750b09 0x10e1d884e300fa 0x173c2f3850f12c1))) (q (q (w 0x11614f80d311da 0x1e9c16a82a50add 0x4342ed897b09be 0xadc01c82b8808f) (w 0x194413f859680f3 0x20e406802480fb 0x302042c4710815 0x9b2060c4a90e36)) (q (w 0x512069c81b0ef6 0x6fc3d240ef8852 0x15fc15c859b0372 0x93c44241078aca) (w 0x48623889028233 0x1742091c56b0be5 0xf9c2104131849e 0xdfc0484137883e))))) (q (q (q (q (w 0x4540b040918132 0x102204cc15302a2 0x4dc04c814580f6 0x26600280e7063e) (w 0x1bfc379878d00a1 0x3e40a6884900a3 0x10841ed803d078a 0x26604c80e7063e)) (q (w 0x54c04c814502a1 0x236437f409981ce 0xb7c17186bf0d9e 0xb94359815101f2) (w 0x5360a980e7028a 0x4dc245855306c9 0x2342048161022a 0xb9416f8849029a))) (q (q (w 0x54c23a814502a2 0x26407380050006 0xf1420886f2826f 0xd9402a81af0842) (w 0x3e400183450916 0x58408a85e70c2a 0x39c03d884902a2 0x9ac2a8414582a6)) (q (w 0x14ec27184fb08e6 0xb40f88173046a 0x23540498097070a 0x22cc0c8402d80aa) (w 0x18a41808029067e 0xb8c04c8005005a 0x58408a80f505ca 0x1ec0a9884902a2)))) (q (q (q (w 0x107c21083f9028a 0x234a014c0e7026e 0x133c0eb81eb02e2 0xefc02a837d00a2) (w 0xfe401483bb0ee2 0xc20f8421078a 0x45407a80f905ca 0x21240a882df02c2)) (q (w 0x4dc073807b02a6 0x3fc37f4029828a 0x75c46984cf0586 0xdf404881f1106e) (w 0x54c1df82ff00aa 0xb636781610d66 0x8040fd80c90eed 0x8dc15e82850b9e))) (q (q (w 0x222c3d684030a46 0x172c35983d101de 0xeec01640518aca 0x14418080550126) (w 0x514014801b062e 0x584367811501ea 0x54435f884901f2 0x1ec17182e505be)) (q (w 0x4dc073800302a6 0x46a00dc38f0812 0x6c004402981c6 0x1ada014c38f0052) (w 0xb62048465018a 0x1ecc255833f0125 0x113c22888ff08e6 0xb401880b11192))))))) (q (q (q (q (q (q (w 0xb8c03b804f0d7e 0x54c01484090d9e 0xe3c2828161071e 0x59c00440298036) (w 0x18f2018c349005b 0x13439081b7049e 0xc4089804f06be 0x1b3c171801b00fe)) (q (w 0x1460b082e50d66 0xf4406184710645 0xa6c27b80f507d6 0xb8c35f8465018a) (w 0x1ee0a986cf05fa 0x4ac05d82590609 0xf4c05f831502b6 0xd2400480310222))) (q (q (w 0x54c171801b00f6 0x191c0db813080f7 0xd7c329804d0e42 0x14401880f9009e) (w 0xa400d807b00fe 0x58417286b305c6 0x2dc211808680a3 0x3bc1f5870508e6)) (q (w 0x314005829b09ee 0x6c03f803108ca 0x14436782e30d7e 0x7a4017403182c2) (w 0x1dc027804d03b2 0x8dc260402f8226 0xc5409580bb0586 0x2408883d3017e)))) (q (q (q (w 0xc41b1802f0692 0xb9435980510dfe 0xa400d81530d9e 0xb2017c2ff02c2) (w 0xb603f801b08ca 0xb62018c1130ca9 0x1362b285cb0afe 0x444180884507be)) (q (w 0x1b3c17186bf0136 0x6c2328009005e 0x225c3ea404f82c2 0x9d437f850d00a3) (w 0x2ac09488d5007a 0x13407a83670b2a 0x26c088804f00aa 0x6c232802d0012))) (q (q (w 0x1b3c17186bf0052 0x54c0b082e50d66 0xb627b80f48037 0xa6c01683b30ccd) (w 0x3141a4814f0062 0x1afc01786cf0036 0x584014815305c6 0x89c2b7401b8812)) (q (w 0x6e00d838e8053 0x6a016c25b0581 0x176c068401b8296 0x13fc2b2402f821a) (w 0xc744ba40318442 0xada001c0030f9e 0x15bc41581b904fa 0xa5c174877700d2))))) (q (q (q (q (w 0x1363d482ed0532 0x13e2b685f90699 0x1563d785a10619 0x180203bc06d12f1) (w 0x2102007c00f0022 0x1e8203dc0390076 0x5fc440828b046e 0x24e39686f28123)) (q (w 0x185c08685db0165 0x26633280978b6a 0x15f435f80930bb1 0xc82055c6e70bce) (w 0x122419540b185f6 0x2ee2d281848167 0x25fa05fc2170491 0x223c10340c392f6))) (q (q (w 0xf0435940c98412 0x241c35f40e385c2 0x15942f286cf0e0a 0x24c1e040e785c2) (w 0x24e0ae80e70d66 0x1b9a073c2cb01a5 0x3d606280df007a 0xe7a088c0590349)) (q (w 0x1b9c3c983450c6a 0x31402c80610552 0x16d437b822d0f6e 0x1b6435941138212) (w 0x24c09988f105c2 0x1acc08986ce822b 0x1ae2089c11505c2 0x45636486e3120e)))) (q (q (q (w 0x46e36b887909cd 0x44637b81110459 0x2ac04384230236 0x44c2b285e5022a) (w 0x1c7c35c41138126 0x1b2447882cb0626 0x1b3a049c0930266 0x235432f41158626)) (q (w 0x31438e411b810e 0x1ffc1e887ad10fa 0x1b3c04380bd0236 0x24e08a80930226) (w 0x1afc14e80df0e39 0x1b3c08a86e70e0a 0x37c37b40938126 0x57404986f28227))) (q (q (w 0x4561a581028127 0x1bcc08480e30db5 0x89c29b411b8d9e 0x36c116810b00ce) (w 0x90406981d3058e 0x1afc3d687050e02 0x24c36781090db6 0x269a069c6f30236)) (q (w 0x38c14381390062 0x1acc466886281c7 0x4a604986d505c2 0x237c37c412b8626) (w 0x4a604981290256 0x34c05581110d9d 0x152055c6f30252 0x5041938011084a)))))) (q (q (q (q (q (w 0x1d4c3f7861308b6 0x1854208836f0aca 0x1560e883c70bce 0x1c02055c15d0155) (w 0xb1401440d38126 0x15843d3881f058e 0x1bdc03387ad0d7e 0x34c08d86cf045a)) (q (w 0x23cc36640298db6 0xa437d86bd053a 0x93404340298236 0xaa4076824a8223) (w 0x1eb2001c0810006 0x3d437b40ed8252 0x1b3c05581290d8e 0x160432d80f68257))) (q (q (w 0x16fc0ba8591046e 0x1afc07a84331296 0x3b4373810908e2 0x11c4367812b0222) (w 0x4a401480ab0126 0xc0f186848157 0xc643d688630d66 0x44c35f40038266)) (q (w 0xa406980030dce 0xe36780ab0252 0x1b9434180810551 0xac40f186b3018a) (w 0x1be435e829d0ce2 0x4a400186cd0df6 0xe0ae80930052 0x212a014c1fd0b35)))) (q (q (q (w 0x20603588110186 0x25ec32484af0abd 0x86c10b82cb0a56 0x1ea42f280810566) (w 0x20608686630aca 0x4f416580291095 0x1c1417086b30102 0x12ec2b287530d9e)) (q (w 0x13cc0e3402989de 0xcb43d588da8103 0x1d3c07d85dd07e6 0x39c48387950bbe) (w 0x1afc3d682cb0a56 0x10c401486cf0e0a 0x38c38040298006 0xb1411380ba8127))) (q (q (w 0x19c4136845f058e 0x24c35f87ad0482 0x4342b285db0b96 0x1b3c38087050db6) (w 0x2242055c4790052 0x117c2098225044e 0x2044151897e8187 0xf041ca856101ba)) (q (w 0x147a069c07103ce 0xb2c06986b305c2 0x2ac00180f30dce 0xc2069c7050d9e) (w 0x3d406140e380e2 0x34c38080930d7e 0x2ae36d80ab0d9e 0x1c8c1f280050115))))) (q (q (q (q (w 0x4cc346873b01f2 0x22e359801706b6 0x190c1cd864f0b89 0xd6c170808b0772) (w 0x1b5c16580f10dce 0x49422486488117 0x34e36782cb0266 0x20c07c83b901d1)) (q (w 0x1acc06988ff1262 0x224c36782cb05c2 0x5c1ad81330116 0x22041c0ab0006) (w 0x115c45a8697022e 0xc433980590592 0xb8435986cf0e02 0x2ac00b835b0106))) (q (q (w 0x37c24840838006 0x22401281b30dce 0x1afc3d686710d66 0xa438286cf0e02) (w 0xc055835b0106 0x62c09780088053 0x5c0148471106a 0x212001c0030156)) (q (w 0x11c441c83d50a16 0x4cc1c780028053 0x4e00984128007 0x1acc3ef84e50fa1) (w 0x4cc34b80fb05c2 0x22606d813e8107 0x2da045c1c10491 0x108c14e887d018a)))) (q (q (q (w 0x2ae04386bf07b6 0x6618883b50031 0x1de20980770b2d 0x25fa05bc2b50515) (w 0x34e09e82b31022 0x1582073c2c902bd 0x1b3c38282cb054e 0x6f426d84be81db)) (q (w 0x15cc02d813c81e7 0x17406580c706e2 0x16e0b5856f0456 0xd400682450101) (w 0x1dcc32581fd03be 0x179c2be80e70a06 0x16a02ec5650afe 0x1e0202dc19f0542))) (q (q (w 0x165c32880a1047a 0x31e3ff83a08103 0x19c11382250a6d 0xb5426f406788be) (w 0x159c4c280468197 0x176c4bd80651052 0xec0274047821a 0x13e1c1839306da)) (q (w 0x39e07c80590e45 0x1aca076c15d01d9 0xd440f940f783b6 0x19e036806681f7) (w 0x44614c822705e9 0x1012036c06d0111 0x141c28484e30962 0x41408081788113))))))))) (q (q (q (q (q (q (q (q (w 0x39607285948203 0x44e099811b0f61 0x245c10a82950181 0x30608685db1232) (w 0x60a08dc8c70889 0x1564475830107aa 0xd8419e8009031a 0x21dc44d892506aa)) (q (w 0xc8a092c4711132 0x2452094c3cf0852 0x8f4080412b8856 0xc0c38941018fe2) (w 0x31407588b90056 0x111c0a48847068a 0x1422015c3db0266 0x23fc2588143120a))) (q (q (w 0x30404940eb8892 0x4be36d86cf01da 0x13bc36781f900b5 0x1f7c080862080b7) (w 0x204079805b0d66 0xc0447186ff0f7a 0x212c48b8129033e 0x11d4099812b0596)) (q (w 0x15f4367810d0bb6 0x15942bf87a90bce 0x1b6c08980930dfa 0x3b409785b51042) (w 0x13c11e862080b7 0x22dc1e080dd01a6 0xb2c17086b30fbe 0x4342ed84310266)))) (q (q (q (w 0x1ea42ff857d0d9e 0x183437785650afe 0x1b6c37383070bce 0x44c097805b0dfa) (w 0xeec47f834280b7 0x8543428873077a 0x1f7c0e085af00c6 0xb8435982cb0106)) (q (w 0x49437f86db0266 0x1134131864a80c7 0xfd41d483a705f2 0xb8441d86b28103) (w 0x1f1c419855f0102 0x17742f085cd0f56 0x153416587370bb6 0x49437f80630e02))) (q (q (w 0x1b6c36784310a82 0x85404486fe80c7 0x176c15d89190382 0x163c2c683bb0c2e) (w 0xac07c813d01d2 0x1f7c36d80e50966 0xb8435982cb0266 0x3b4089805b00c6)) (q (w 0x22c02740818d9e 0x17fc06b80dd042e 0x1594011884b0782 0x20437383070bce) (w 0xb8435987df0596 0x1b3c13d84310266 0x16c03186fd0db6 0x1f22027c0ed0226))))) (q (q (q (q (w 0x1acc3ef802b066e 0x4cc07282cb05c2 0x1c0403186db0d9e 0x1b9c06780228057) (w 0x18c37e804f0056 0x10c407686db00b6 0x70426c40238226 0x2c1d685268057)) (q (w 0xcc446087448017 0x3c444983c30802 0xfc41e5404f86b6 0x115202dc5190a2a) (w 0x37c09a817f016e 0x1302031c01b0dce 0xc2a040c23d059e 0x37c06d80d50246))) (q (q (w 0x90c11d87e88107 0x15e4209828b00d6 0x15cc2d640898bc6 0x1154334803903be) (w 0x22e06a80db0272 0x1ce039856b0b05 0x2443094093801a 0x244c3ed857b01c2)) (q (w 0x12ec0bf83071102 0x178c31285650b96 0x2de23585188123 0x1b9c23080450dad) (w 0x34e0fc82e6808b 0x1aca06bc1f90325 0x7e414740dd8396 0x2360fc808c81cb)))) (q (q (q (w 0x14ba074c1f9091d 0x7e439840f183f2 0x4060c386b281e7 0x69a089c1f91069) (w 0x1bac359412383f2 0x4a60fc893c824b 0x47a095c18b0d65 0x7e4090411f83f2)) (q (w 0x4be00d86e68243 0xd9200cc8fd0031 0x2c604680e90162 0x132074c0ed0d4d) (w 0x11bc400404d8fb6 0xa7447986ce8263 0xad44918150826f 0x384083c10701f2))) (q (q (w 0x5fc3b68289018a 0x9bc10d85650b96 0x1bf416588f9053a 0x4dc0a9812f0d9e) (w 0x86c083414181d2 0x9bc14280c501c2 0x41e2b285cb0512 0xa120a0c1410e09)) (q (w 0xd407e4143836a 0x3f636886690eaa 0x7840e480a109e5 0xa141448035001a) (w 0x5fc33487550bde 0x5160bf892e801b 0x36110800d0869 0x3f2026c04d0bdd)))))) (q (q (q (q (q (w 0x8843398111052e 0x4342ed86d50d96 0x155207ec5650f52 0xf142428517092e) (w 0x31420f841d0606 0x18942b285cb0516 0x12ec04b41498bc6 0x231c01240978d9e)) (q (w 0x3f2012c35b0446 0x25c25d80fd86ee 0x156c08486a68297 0x2392084c12f0de6) (w 0x134c1a085630892 0x6dc07c84cb0636 0x90416584d90cea 0x5360a584750d9e))) (q (q (w 0x36416c414f91f2 0x15fc2e5812f018a 0x187c1e480b682a3 0x2de2bb856f0ace) (w 0xa6414b817f02fa 0x3e40a885cf0516 0x136433a80790372 0x53436782410596)) (q (w 0x178c2e5857f0c9a 0x52c097814f0aca 0x3e40a8414b8976 0x38403c8566829b) (w 0x53e415828b0fb6 0x1a9c03e80e70825 0x67c14b890104fe 0x12ec165884b122e)))) (q (q (q (w 0x15942bf810d0bb6 0x546008848481cf 0x246c244807509e2 0x1f401988830e6a) (w 0x212c2f186250826 0x176c48b82970596 0x9fc11f86a7021a 0x67c14b890104fa)) (q (w 0x39c165884b122e 0x52c2a084bb070e 0x15fc08685db0d9e 0x1b72073c1410aca) (w 0x30c03a84f102a2 0x178c312861b0912 0x41420982971096 0x4342ed891700fa))) (q (q (w 0x15ec42a40758596 0x1c24370806d00ee 0x1d4c03e810500ea 0x9fc13e85e30c4a) (w 0x15fc14b8901047e 0x245c425819f0aca 0x1a9c165810d0bb6 0x5042a080e70976)) (q (w 0x1be2036c6cf0296 0x1b203ac6650cd6 0x3f447c406d92b2 0xe3c036c4bb00da) (w 0x4c203ec8f900ef 0x20ac039859f0022 0xbb43aa8669037e 0x54c0bf87db020e))))) (q (q (q (q (w 0x15942e587a9025e 0x4609985e30c4a 0x20ac02f81bf0acd 0x10d43ed8203040e) (w 0x1c0412780110442 0xe1c36782cb0dfa 0x4bc0a5827b0976 0x1ea408685db00da)) (q (w 0x1dc03e85650b96 0x1bf404886da8023 0x1f4008805f8d9e 0x46036812f0296) (w 0x9ec3678627122d 0x1022036c10d0bb6 0x424367407381ee 0x15940a6811880ef))) (q (q (w 0x1b3c12082cb0cea 0x1cc23a811300ee 0x1de13d801100da 0x140424b81450df9) (w 0x5cc3208467098a 0x8c403f8053073e 0x34c20481610772 0x1b40a9807300ee)) (q (w 0x460a0801104f6 0x14e47c838f012d 0x1ce47c838f00d9 0x1b3c36d824f0099) (w 0x172c13d806d025e 0x4403985650afe 0x1b402f812e809b 0x460088073009a)))) (q (q (q (w 0xb1c16281990175 0x172c2b087a70bde 0x1a9a026c2410aca 0xe47c80110006) (w 0x222417582010eed 0x17bc16c80f90ca2 0x172c2bf80c501b2 0x90409785650b9e)) (q (w 0x11600d804480bf 0x172c2bf85b70edd 0x1c1203bc2cb0bca 0x5f4145407d826e) (w 0x6e405b407f81c2 0x116022807c8123 0xa6c04bc0770ac9 0x50a001c0450006))) (q (q (w 0x1162b285d50b96 0x1bb40ba84970b01 0xa743278471008a 0xc008807d0036) (w 0xbc36a40038e0a 0xadc03c8090808b 0x25c17482970532 0x172c2bf864d00fe)) (q (w 0x90409785650bc6 0x19ac37940798d9e 0x1e4029407f8d4e 0x1b400884790976) (w 0x181406e830080a7 0x24005803d038a 0x94080812b024a 0x1d4005c471121e))))))) (q (q (q (q (q (q (w 0xc23880250d9e 0xf600880530d4e 0x104c38080670db5 0x1a9c01e86cf01ea) (w 0x256447c801100a6 0x7140948300807b 0x13b40794067800e 0xf8c0b882ff00eb)) (q (w 0x19c042881704ae 0x11c4012890f0016 0x23e41c7803c8017 0xd8408e811a80cf) (w 0x4840b6807480f3 0x2341aa8301095a 0xa6238802900f2 0x95c17f81711155))) (q (q (w 0x11c4042881707c6 0x1400380b080eb 0x34a003c47100ea 0x2c03380070052) (w 0x44001803d0036 0x3ea003c05304f6 0x14e419e8301065e 0x1c0c0a3872f003a)) (q (w 0x14c23880070952 0xe13d80110006 0x1c32003c2af0e11 0x1cc08685db01a2) (w 0xe74364400b8006 0xd141c683a500b2 0x21bc41d80c90606 0x1b4c36a817f1002)))) (q (q (q (w 0x43431f86d112aa 0x178c31285650f52 0x1cc00185b51042 0xa6120802a8023) (w 0xb2c0bf814f025d 0xa4383800b00ee 0x15fc03980110482 0xc2b287a90b96)) (q (w 0x11e414d804c8017 0x23e41c7800b0d9e 0x135416a84368017 0xa6022800a8023) (w 0x90401580990e19 0xa6001800b0052 0x4342ed829b0edd 0xa436782d10d9e))) (q (q (w 0x2c2b285cb0afe 0xc641ba809c8017 0x3b447c86a68053 0x1b3c37f80510057) (w 0x8e4177403d8006 0x1c042a680b3052e 0xa22022c12f0dfe 0x1504022404d82fa)) (q (w 0xc00586cf007a 0x384026400b80da 0x90417484c0807b 0x85c3aa404580be) (w 0xb4c49b404d8376 0x4342ed82f10f4e 0x219a028c5e30c4a 0x86c2b840538532))))) (q (q (q (q (w 0x1e9c142828905a6 0x172c08685db05e2 0x24744a0405f8aca 0x1ffc063839f0606) (w 0x54c0bf810680cf 0x1a40494075825e 0x25fc03180330512 0x115407f82ed047e)) (q (w 0x1f5426c805702fe 0x18cc3f6808f0596 0x7042b2857f0b96 0xbb403a86fc8067) (w 0x1cc01982cb0faa 0x1b400186ff0d9e 0x18e3fc82548067 0x11b403d803d0f11))) (q (q (w 0x3fc2bb861f007b 0xb2c02b82170436 0x1b3c0e080970faa 0x172c0198479053a) (w 0xac09785650afe 0x1b603e80030dfe 0x86c07f859f0079 0x1144bf82ed042e)) (q (w 0x23843ea82cb00ae 0x1bfc03686d70d5e 0x172c076803308f2 0x4bc00185650afe) (w 0x1f52015c02b00fa 0x18c426985d7042a 0x1bfc2da88210d9e 0x9ec039812308ce)))) (q (q (q (w 0xac01980030016 0x2e067813e8007 0x269c015c0030d7d 0xf61d2877e8067) (w 0x3a4022c2e30055 0x1b6069803280af 0x1ce1c789590065 0xca008c2650021)) (q (w 0x44c03ac6cf00fe 0xa4a03bc4750066 0x3ac08b80af0172 0xee4118869901ae) (w 0x245c344805d052a 0x9c00487571096 0x176c00b807300da 0x17602b8033021a))) (q (q (w 0x3fc41480131021 0xb2c4c2827912fe 0x2404d80811096 0x9c367805d0382) (w 0xcc03b805700da 0x131c3414009802e 0x19ac1c58803042a 0x1bfc0e0895b1096)) (q (w 0x1cc08685db0d9e 0x2601980770012 0x8541cf805909fd 0x19fc1dc87991282) (w 0x30401985650eae 0x2402780570952 0x2603a805700e6 0x3bc0fe800b0dcd)))))) (q (q (q (q (q (w 0x85410b85e90492 0x15942be82cb1096 0x1cc01980030bce 0x1cc02186cf00ae) (w 0x2fc425400b8012 0x159437f81c10596 0xcc004800b0006 0x2f407240038d9e)) (q (w 0x2e4a0839e8013 0xe1c780030d4d 0x4e454828d1025 0x1a9a001c0450005) (w 0xe01580030046 0x5e05a80ad024d 0xe022838f0005 0x22bc3854023855a))) (q (q (w 0x1cfc3f98020804f 0x43432c86c30e1e 0x9e01387108043 0xa015c1cd0005) (w 0x8c0e440338582 0x11601182468087 0xa027c2db0005 0xb7c0014057903a)) (q (w 0x1b601187fa80bb 0xa039c023021d 0x8c00040758942 0x1de01181ac8003) (w 0x22a001c02d0005 0x8c02f402d8046 0x28c2d185188047 0x144a02fc0d50142)))) (q (q (q (w 0x1c2a03cc5a30e96 0x22bc360407d8f36 0x206085869e80ff 0x207c041862b0339) (w 0x2c09683a0810b 0x22bc355408b88d2 0x1fc362408d8d52 0x234356407f8d86)) (q (w 0x16c447d87b4811b 0x1d54114408f8d5a 0x2461108203040a 0x15c23a80250649) (w 0x20a422581148127 0x5ac032852b0bfa 0x8143cb87d90aee 0x88410182d505a6))) (q (q (w 0x63c2f687870096 0x1be024806f070e 0x1aa44a2813500a9 0x8143aa87970fb2) (w 0x17b43c382210406 0x23c02b86bf025e 0x15e4037812f0d7e 0x5cc0cb80930bc6)) (q (w 0x6dc02b84bb0056 0x1fc338818e8057 0x9e0108027011a 0x8438088af0fd9) (w 0x6dc0158057004e 0x104c016813c8057 0x1560d184b4805b 0x1ce40ee84d302d6))))) (q (q (q (q (w 0x1543f4406f8996 0x1bc010802709aa 0xc035809b1052 0x884161826509fe) (w 0x12431f804b10c6 0x15c23a810d0aca 0x15c024818f0056 0x12e18d80328093)) (q (w 0xd0400180170065 0xca00bc4cb0636 0x1a5a02ac2c3046e 0x54c23a8159002e) (w 0x1be47a8760802f 0x88437e82730e09 0x43431f805709aa 0x23c03780170042))) (q (q (w 0x15e4024812f0d7e 0xac08685e30cb2 0x26c3dc401780ae 0xae0db82010006) (w 0x784024c5c300d9 0x2363dc84de80df 0x23e37a898102d5 0xfc012859705aa)) (q (w 0x19cc2e887550122 0x218c14b85db0222 0x434110803100d6 0xac048c5ed0f0e) (w 0xb0c14b803100d6 0x88433988630222 0x1e1c08685db08ea 0x10a015c6bf0bda)))) (q (q (q (w 0x15bc01a80938b4e 0x80c10382d505a6 0x5fc11086730222 0x1e1c01586a90d3e) (w 0x12ec08685ed0bb6 0x4600887068057 0x1ee40db809b0005 0x1ac008817f0eaa)) (q (w 0x44427f82c3052e 0x1594110867310c6 0x1e1c086863f0bb6 0xf433040358bda) (w 0x21bc100860100b2 0x1fc36180311076 0x208401a86c10b46 0xd6086863f0b6a))) (q (q (w 0x81c1a288bf0d45 0x21bc18183a50712 0x1eec300883b0442 0x1aa434f86ab02fe) (w 0x208431f8787006a 0xac2da810d0bda 0xa5c142402b8a82 0xb5403640358476)) (q (w 0x20a42d5898509be 0x232c1a281030ada 0x194012872b0df2 0xb402c892100d6) (w 0x1ab43ab868b0976 0x142012c5ed0f0e 0x1c386804d00a6 0x15e401a8025000f)))))))) (q (q (q (q (q (q (w 0x178c2be87870e7a 0x1c242d885e70bda 0x15c23a802b0d8a 0x12a00bc0170a82) (w 0x93c02b402b836e 0x80c11b802a807b 0x11d406f803d0516 0x17b43c386bf025e)) (q (w 0xae02b85e30af2 0xac354829b0019 0x176c38086bf0976 0x15e42f68787021a) (w 0x1bfa006c0570bc6 0xa64121806b0fd2 0xd4101828b040e 0x37c110803d0f6a))) (q (q (w 0x1e1c35f812f00ae 0xae2f185790bda 0xc0c22e83a50f39 0x20ec110886f040e) (w 0x1aac3dd817f0c02 0x1e1c006802b0d52 0x4342f688210c7e 0x1afc09780570b6a)) (q (w 0x1fa2006c0170e02 0xb402f80db0436 0x179c2be84130cd2 0x178c2bc80350c9a) (w 0x8040fd84fe802f 0x179c2be802c8057 0x1ac06a8046805b 0x12ec01687ad0512)))) (q (q (q (w 0x15c2f1857902fe 0x1f9c4c280ca807b 0xe7c1a281031052 0x65c39183b90df6) (w 0x5cc371868d006a 0x1c40328061007a 0x5fc016805900d6 0x11d403a84bb00ae)) (q (w 0xd62f18579001a 0x151401ec32d00c5 0xa74136819709ce 0xd438581730a56) (w 0x13bc08685db0cb2 0xd623a800d00ea 0x9b42a2803d0a8d 0xf614e85db0cb2))) (q (q (w 0x11543cc80690d45 0x8dc1218033036e 0x15bc2a2876d092e 0xb0c16986590af2) (w 0x178c10a82170cf6 0x18742b08197021a 0x14940b9817f0102 0xd435487eb0d5e)) (q (w 0x11d4006807500ae 0x229441688bc8067 0x260401d85450d7a 0x6040bc847b08fe) (w 0xe402140358d8e 0x14541e280350412 0x169c2dd80450a2e 0x27c10b898512fe))))) (q (q (q (q (w 0x12ec209813d09fe 0x179c2ff857d0aca 0x17b43c3810d0cb2 0x40a01ac5e30c9a) (w 0xee435e839f068a 0x1ac33080470e46 0x19f44bd803500b2 0x1d2c08687570bb6)) (q (w 0xcc360869f0d8e 0x5aa019c00d00ae 0x6ec234857302f6 0xb402f80db0386) (w 0x17b439e841308aa 0x15e40bf820f0c9a 0x15d442a40358bc6 0x17c06d81a10386))) (q (q (w 0x1934209866908aa 0x1cf40bf84830bc6 0x17c023403b8bda 0xd403585e30c9a) (w 0x1161dc875e806b 0x15e414e80350511 0x1b8a01ac17f0bc6 0xc0c02c80711252)) (q (w 0x1d5c400803b0d1a 0x13bc01a807d0e1e 0xf201ac5ed0e7a 0x1c2c295810b0436) (w 0x15c08684ef006a 0x136c01b87e6806b 0x11544018841001e 0xd601a86a6806f)))) (q (q (q (w 0x19242af837307dd 0x6054800104c2 0x40c080150c01 0x15f4209813d00f6) (w 0x193428a86630bce 0x17b439e81b10bc6 0x1afa000c10d0cb2 0xce0068033006a)) (q (w 0x37c373890d0291 0x5fc142828b052a 0xf602b85e30af2 0xca418581a30f69) (w 0x5fc4008483090e 0x14f4181891e808f 0x1b9c486841d083e 0x15c0bf80c501be))) (q (q (w 0x125c13386e68097 0x17b439e84850c26 0x16431a83a0809b 0xa644bf808c80a3) (w 0x1e1c032806b0ace 0x8ec12184bb005a 0x1cf40258289007a 0x5fc2f185790bda)) (q (w 0x8c4343405380ae 0x18e03880610dba 0x15c029817302c6 0x34019801d00ea) (w 0xea00ec6a708ea 0x13201dc02d08d2 0x11a42888689008a 0x15d431685f7008e)))))) (q (q (q (q (w 0xa2412182951052 0x19c17f804b007a 0x17b439e854109de 0x1640bf85e30af2) (w 0x184032807100d6 0x1fa401b403d80ae 0xa2c052825f0336 0xca404285970512)) (q (w 0x1b7c23488d10c02 0x1ac0388065007a 0x1504277817f0076 0x178c2bc85ed0e7a) (w 0x1419d403780ae 0x174c0fb8003012a 0x8bc005850703ea 0x1b7434381730772))) (q (q (w 0x164038806100c6 0x1a9c02b803702c6 0xe0068033003a 0xca40d08575094d) (w 0x18040208207002a 0x21741dc808a800b 0x1afa005c0590cc2 0x1ce2001c38f0006)) (q (w 0x11d4048400d82e2 0x15f40bf8024802b 0x6dc00a87090bce 0xc12e8475001a) (w 0x24c2b7401580ae 0xa640378202803b 0x5fc11086730eb2 0x97400a86a90d5a)))) (q (q (w 0x1e1c08685db0006 0x5625d80570bda 0xd14101810302f1 0x3446582d5036e) (w 0x2174391872b0d7a 0xc402c80650cc2 0x1b0434f86c50ce6 0xc12e8475002a)) (w 0x3602b85ed0f0e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1349352994639176927790984200812294559313944590),(1,8486322028005226135667),(2,3367575879624170479068430520152726309609521162),(3,267914992636017768424495537763701548862214583921983520),(4,75264524660127114046881839),(5,3992161461622303993494139129940355529388056591),(6,594282251735206907325923090464),(7,517972787932028935),(8,7464506159599862629362946181374000),(9,75264524642103369219375218),(11,2609500278247919807189593950194716464145227790),(12,8892384612848294764726),(13,1761313),(14,3910943954999190028298),(15,127008760782983),(16,74962256307231158273204330),(17,34456452142077007930638368),(19,41210936227062726796432050835809452064),(20,1121523315238363278),(21,15975092060657075617823),(22,32040334496790677473714190),(23,62126098341920),(24,508932598563856398),(26,5030634339535196587903134128857120),(29,2609500278248021248965402410414855662520754190),(31,247724370401951767),(33,1342130966025822218),(36,747747822181267056001584267302),(39,183),(40,1085481322937450511),(42,93468823625779),(43,46),(45,916177787546131378791088799762),(46,159),(47,916146359717950851494646571027),(52,1751943688910684175),(57,3320540048901900681222),(59,34457595844717575797997599),(60,916150591106109664907825397814),(61,58830448975883),(63,72544183289032224123830314),(65,23576710133417695275835402),(67,127008090284239),(68,19109822793423367188100046196108943382),(71,4665493981526539683044809479774214),(83,1121528813870309583),(85,69823546725036851175825522),(113,508950191756541983),(120,69823804979453883109654575),(134,413),(136,1441214006856851488),(143,71032915266509249379713071),(157,1288047087694594070),(158,1288047087694594062),(170,11437499269896189689875),(177,30238717501454),(178,3758481425),(180,111234457600773039487164461),(181,222104838832168),(188,31131758528153741401669642),(196,355810761995714591),(199,74962256072979097403523103),(212,1040445322906222615),(213,74962256293718162583183475),(243,355810211233259542),(257,1360149213027319846),(295,126456051392551),(315,391843406298734606),(340,1040449725315334286),(341,616566985978867816384903127154),(351,12617969311018801094687),(437,8634058129426230091926),(455,1294369),(488,118211795902578),(491,1540278906820018198),(521,17594266599438),(554,463901001343385614),(571,15705333875),(614,3221487645),(623,4026925088),(624,8744815151213861757070),(629,8486213873437535256623),(633,164378196393990),(690,432),(691,213856219643910),(700,3449143),(702,3514655),(709,936862535503691847),(715,17594266632214),(719,3187043),(721,8634112154473641828406),(724,3318087),(741,3547447),(744,26391433527334),(748,10551929453568162258970),(753,420),(754,3547457),(755,428),(758,424),(760,3318099),(768,517972787932479526),(774,3514711),(782,30789479956497),(795,3481963),(797,9187564043225575850098),(806,3449203),(816,7600878300365559554063),(820,463901001410535438),(822,117659959279639),(824,544997681010171936),(825,62126433886240),(884,30239791243278),(887,12618090908207934595091),(888,10551929453568162258958),(913,1058466322848104590),(926,3481959),(933,1116992770998689846),(937,3547423),(940,1441214006924009504),(956,8486430115490425069607),(963,3481903),(972,1085495067438088337),(979,3758489632),(980,3547439),(982,16644489273),(988,6125438744705404038538038238920710),(989,8633787858466026315806),(1007,113260301246479),(1011,1918659564040838266886),(1012,32340684347767820887670790),(1018,1085497266461343889),(1034,4026982432),(1039,1751930493697449994),(1044,1823983689688825871),(1053,1657386792460615727),(1062,3691380768),(1064,136351656050720),(1069,93693817303194937204064271),(1070,6715263390866586460175),(1073,62126165450784),(1075,7261399777570449922909246547361830),(1077,175925618802717),(1078,1396179110094749715),(1079,1630365194696540234),(1080,1918682085888138297359),(1086,1040449725517127830),(1112,12027736552154121953286),(1117,1080977165501472815),(1128,108203104088588605979025455),(1215,213308745850927),(1216,1824007878944710662),(1218,222104838873135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x127407180830111 0x1cf446883290386 0x560bf86010bda 0x860108027031e) (w 0x78400a80650039 0x1d6414c8203002e 0x1e1c08685db0ce6 0x1504003817f0bda)) (q (w 0x1e1c12e817f0042 0x42003c5ed0e7a 0x8843398759053a 0x18fc2ed80070e12) (w 0x28c28c4007821a 0x3c3f482430516 0x127411082030cd2 0x1aac3dd817f11a2))) (q (q (w 0x97400386a90d5a 0x15e42f6873d0f0e 0x1802003c5e30c9a 0xac1d283450b16) (w 0x198403f883b10de 0x168c361803100b2 0x1c360869f0d8a 0x159431f8637001a)) (q (w 0xc02b810d0bda 0x17b43c38204800f 0x4ec391808e801b 0xfc02c82d50dba) (w 0x6242be817d02ee 0x179c2e8800d09be 0x1aa4001825d00ae 0xa0c4c0805a801f)))) (q (q (q (w 0x104c378813d01aa 0x15f42f8817d03fe 0x462f1864d0bce 0x194414881f02a9) (w 0x1e1c2bc80110412 0x167c23585ed0bc6 0x15c007898512fe 0x1aa425d800304ba)) (q (w 0x21340fe8412801f 0x1aa402b800f019a 0xe42798042801f 0xa6416a80488023) (w 0x1e1c0bf87a709be 0x5602b84bb0bda 0x1f9c00bc0d502a9 0x19400a821b042e))) (q (q (w 0xc12e802d00d6 0x178c2bc817f0976 0x13aa00ac057001e 0x15c14d881500aa) (w 0x1fd41dc84e0803b 0x1a8c43680688043 0x6dc22a80590042 0x87c4bf867b003a)) (q (w 0xc12e884d042a 0x178c2bc817f000e 0x1afc00a8057001e 0x7fc00b8828801f) (w 0x974426898502c6 0x15c2f185790006 0x21c401d40158d52 0x15e4277825d002e))))) (q (q (q (q (w 0x219a00bc17f0bc6 0x5c3dd821b042e 0x97401a8541109a 0x1cf400384ef0006) (w 0x540bf800f0bda 0x17c0bc401580ae 0x81c20981c30376 0x19342f68787001a)) (q (w 0x1cf4005400d8bc6 0x2e361869f0bda 0x1504002821702f1 0x2002c4ef04ba) (w 0x1436380790e96 0x4f4006805f00f6 0x15f412e800b0826 0x19342f687870bce))) (q (q (w 0x168c34f86c10bc6 0x1c00780150d86 0x61c7800300ae 0x407c80cd0b2d) (w 0x1ee2000c6bf0d4e 0x19cc08882970502 0xaa437088bb0eb2 0x176406280d50dce)) (q (w 0x1c403580590b2e 0x1ea43a9810d0bb6 0xa40d540038aca 0x18b40b4816a800b) (w 0x165c2ec81a8800f 0x3c2005c5650ea6 0x1602b8005003e 0xafa006c2770dcd)))) (q (q (q (w 0x20a41e486ef1162 0x183431f80070b52 0x179c0868299052e 0x19c403588630ce6) (w 0x21442e5885a800f 0x15a007c29b0aca 0x77c008401583ce 0x1a9a008c2070412)) (q (w 0x1f7c02b401782c6 0xa5c4354017802e 0xa0c008401d92fe 0x21f423383c50a32) (w 0x36c09e86e7000a 0x193406280d501be 0x178c209857d0f52 0x12ec02b85e70aca))) (q (q (w 0x11dc002800c8023 0xa400740058022 0x164000801700ae 0x15c1c38006801b) (w 0x4e400686e70e02 0x1423c80570006 0x1332001c001002e 0xf1c0398567003a)) (q (w 0xc0c37386ef07ae 0x179409c8051001a 0x179c2b2800b0c1a 0x16400080170006) (w 0x58c030806b00ca 0x13c35f86a700ae 0x1ae2000c05d071e 0x33435f40038536)))))) (q (q (q (q (w 0x1ae40018076800b 0x62402b4007802a 0x140f3400b8db6 0x7fc209400580ae) (w 0x1435c80cd0046 0x85c380863b0f5a 0x400582150442 0x1a005c38f00ae)) (q (w 0x1b9c33680570002 0x8a003c38f0016 0xc005c81505aa 0x400286b90ef2) (w 0x1a9c003838f00ae 0x1e9a001c05d009e 0x1602b82210036 0x1afc127829b0015))) (q (q (w 0x1c02003c00100ae 0x1602787ad000a 0x29c02780ab0e09 0x1dc02b400b8002) (w 0x164374400d8002 0x1a9c02786bf0052 0xc02b87010442 0x414d8076801f)) (q (w 0x13c35f86e700ae 0x1a7c01786ac8023 0x15c027800f0022 0x8543cc885c801f) (w 0x15c3d3841300ee 0x4c14a8001009e 0x405386e70952 0x15c004804f0032)))) (q (q (q (w 0x85415540118002 0xa6c0b287a70cf6 0x29c33680110d3e 0x13c02b800f0012) (w 0x13c00380010006 0x2400580048013 0x3435f40058006 0x243d680050dce)) (q (w 0xf442174005809e 0x104c062887d06d6 0x218c30e870100a2 0x15c08f80870632) (w 0x1afa005c001009e 0x1400586e700ee 0x13c00487ad00ae 0x635380010006))) (w 0xe3c000804f000d 0xba 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h48 h55 h59 h61 h62 h76 h95 h96 h97 h112 h114 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1141,(R u98 Z2154 98),Z3686⟩,⟨Z336,Z1349,(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨Z630,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128),(R (R Z4137 u48 48) u112 112)⟩,⟨Z936,(R u98 Z1948 98),Z3341,Z936⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1191 32),(R (R Z2222 u111 111) u123 123),Z3784⟩,⟨(R u1 Z420 1),(R u32 (R u12 Z1406 12) 32),Z2656,Z3965⟩,⟨Z663,(R Z1794 u97 97),(R (R Z2960 u123 123) u125 125),Z663⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3495,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1248,(R Z2324 u111 111),Z3827⟩,⟨(R (R Z506 u66 66) u76 76),(R Z1498 u125 125),(R (R Z2724 u55 55) u61 61),Z4044⟩,⟨(R Z750 u31 31),(R u98 Z1841 98),Z3071,(R Z750 u31 31)⟩,⟨Z1038,(R Z2059 u112 112),Z3572,Z1038⟩⟩,⟨⟨Z308,(R u18 Z1293 18),(R u63 Z2399 63),Z3868⟩,⟨Z532,(R u127 (R u95 Z1597 95) 127),(R Z2776 u50 50),Z4110⟩,⟨(R u32 (R u12 Z789 12) 32),Z1898,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u32 (R u12 Z789 12) 32)⟩,⟨(R u18 Z1081 18),Z2109,Z3617,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3716⟩,⟨Z345,(R (R Z1366 u31 31) u59 59),Z2623,Z3913⟩,⟨Z634,Z1766,(R (R Z2910 u119 119) u128 128),Z4154⟩,⟨Z952,Z1959,Z3439,Z952⟩⟩,⟨⟨Z139,(R u32 Z1202 32),Z2252,Z3792⟩,⟨(R u1 Z426 1),(R u12 Z1414 12),Z2678,Z3975⟩,⟨Z719,(R u34 Z1802 34),Z2965,Z719⟩,⟨(R u82 Z998 82),Z2017,Z3517,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1259 u17 17),Z2329,Z3833⟩,⟨(R u12 Z515 12),(R u32 Z1503 32),(R (R Z2747 u119 119) u125 125),Z4053⟩,⟨Z761,(R Z1874 u33 33),(R (R Z3096 u59 59) u64 64),Z761⟩,⟨(R Z1048 u17 17),Z2080,Z3578,(R Z1048 u17 17)⟩⟩,⟨⟨Z316,(R u18 Z1306 18),Z2499,Z3879⟩,⟨Z557,(R u32 Z1618 32),Z2795,Z4118⟩,⟨(R u18 Z890 18),(R Z1903 u97 97),Z3318,(R u18 Z890 18)⟩,⟨(R u82 Z1103 82),(R Z2116 u97 97),Z3632,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u95 Z1166 95),(R Z2195 u59 59),Z3733⟩,⟨Z400,(R u95 Z1379 95),(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨Z645,Z1778,Z2932,Z4163⟩,⟨(R Z965 u81 81),(R Z1983 u55 55),Z3463,(R Z965 u81 81)⟩⟩,⟨⟨Z194,Z1227,Z2276,Z3801⟩,⟨(R u65 Z446 65),Z1453,Z2690,Z4017⟩,⟨Z723,(R u98 Z1827 98),(R u62 Z2971 62),Z723⟩,⟨(R u82 Z1009 82),Z2040,Z3538,(R u82 Z1009 82)⟩⟩,⟨⟨Z276,Z1271,Z2364,Z3841⟩,⟨(R u12 Z520 12),(R u62 Z1510 62),(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨(R Z772 u111 111),Z1881,(R (R Z3119 u123 123) u128 128),(R Z772 u111 111)⟩,⟨Z1064,Z2093,Z3593,Z1064⟩⟩,⟨⟨Z320,(R u82 Z1328 82),Z2525,Z3883⟩,⟨(R Z561 u76 76),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2872,Z4122⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),Z3324,(R u82 Z910 82)⟩,⟨(R u82 Z1114 82),(R u34 Z2125 34),Z3642,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1186,Z2211,Z3756⟩,⟨Z404,(R u32 Z1399 32),Z2652,Z3956⟩,⟨Z653,Z1789,(R (R Z2938 u59 59) u61 61),Z653⟩,⟨(R u18 Z971 18),Z1997,Z3488,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1236,(R Z2302 u61 61),Z3809⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R Z2699 u114 114),Z4038⟩,⟨Z735,(R u98 Z1837 98),Z2994,Z735⟩,⟨Z1025,Z2047,Z3546,Z1025⟩⟩,⟨⟨Z300,(R Z1283 u81 81),(R (R Z2381 u112 112) u126 126),Z3858⟩,⟨Z528,(R (R Z1548 u96 96) u126 126),Z2757,Z4104⟩,⟨(R u32 Z780 32),Z1888,(R u62 Z3195 62),(R u32 Z780 32)⟩,⟨(R Z1071 u81 81),Z2100,Z3613,(R Z1071 u81 81)⟩⟩,⟨⟨Z330,(R u82 Z1334 82),Z2594,Z3896⟩,⟨Z618,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2884 u55 55) u64 64),Z4129⟩,⟨Z924,(R u98 Z1937 98),Z3333,Z924⟩,⟨Z1129,(R u98 Z2145 98),Z3665,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3697⟩,⟨Z341,Z1355,(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨Z631,Z1746,(R (R Z2907 u119 119) u128 128),(R (R Z4138 u48 48) u112 112)⟩,⟨Z937,(R u98 Z1950 98),Z3384,Z937⟩⟩,⟨⟨(R u65 Z128 65),Z1192,Z2223,Z3786⟩,⟨(R u1 Z421 1),(R u32 Z1407 32),(R Z2670 u50 50),Z3969⟩,⟨Z664,(R Z1795 u97 97),(R (R Z2961 u123 123) u125 125),Z664⟩,⟨(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3496,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1251,(R (R Z2325 u111 111) u125 125),Z3829⟩,⟨(R (R Z509 u66 66) u76 76),Z1500,(R (R Z2726 u55 55) u61 61),Z4045⟩,⟨(R u95 Z753 95),Z1850,(R (R Z3092 u59 59) u64 64),(R u95 Z753 95)⟩,⟨Z1039,(R Z2063 u112 112),Z3574,Z1039⟩⟩,⟨⟨Z310,(R u18 Z1297 18),(R u63 Z2401 63),Z3873⟩,⟨Z551,(R u127 (R u95 Z1598 95) 127),Z2782,Z4112⟩,⟨(R u32 Z791 32),(R Z1899 u97 97),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u32 Z791 32)⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),Z3618,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,(R u95 Z1157 95),Z2166,Z3719⟩,⟨Z347,(R (R Z1367 u31 31) u59 59),Z2630,Z3914⟩,⟨Z637,(R Z1768 u33 33),Z2912,Z4156⟩,⟨Z962,Z1967,Z3445,Z962⟩⟩,⟨⟨(R u12 Z158 12),Z1205,Z2257,Z3793⟩,⟨(R u65 Z437 65),(R (R Z1441 u76 76) u96 96),Z2679,Z3976⟩,⟨Z720,(R u34 Z1811 34),(R u62 Z2966 62),Z720⟩,⟨(R u82 Z1000 82),Z2021,Z3521,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1260 u17 17),(R u62 Z2337 62),Z3835⟩,⟨(R u12 Z517 12),(R u62 (R u32 Z1504 32) 62),(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨(R u95 Z762 95),(R Z1875 u33 33),Z3111,(R u95 Z762 95)⟩,⟨Z1053,(R Z2086 u33 33),Z3579,Z1053⟩⟩,⟨⟨Z317,(R u82 Z1316 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3880⟩,⟨Z558,(R u32 Z1620 32),(R (R Z2804 u114 114) u126 126),Z4119⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1905,Z3319,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1107 82),Z2117,Z3635,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1178 u119 119),(R Z2196 u59 59),Z3735⟩,⟨Z401,(R Z1391 u123 123),(R (R Z2645 u119 119) u123 123),Z3945⟩,⟨Z646,Z1779,(R (R Z2933 u59 59) u61 61),Z646⟩,⟨(R Z966 u81 81),(R Z1984 u55 55),Z3464,(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1229 u96 96),(R Z2297 u61 61),Z3803⟩,⟨(R u65 Z447 65),Z1455,Z2691,(R (R Z4025 u48 48) u112 112)⟩,⟨Z724,(R u98 Z1828 98),(R u62 Z2977 62),Z724⟩,⟨(R u82 Z1011 82),Z2041,Z3539,(R u82 Z1011 82)⟩⟩,⟨⟨Z287,Z1277,(R (R Z2376 u112 112) u126 126),Z3848⟩,⟨(R u12 Z522 12),(R u62 (R u32 Z1513 32) 62),Z2753,Z4060⟩,⟨Z777,Z1882,(R (R Z3120 u123 123) u128 128),Z777⟩,⟨Z1065,Z2094,Z3594,Z1065⟩⟩,⟨⟨Z322,(R u82 Z1329 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3884⟩,⟨(R Z562 u76 76),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2880 u55 55) u64 64),(R (R Z4124 u48 48) u112 112)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),Z3325,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),Z3644,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1187 32),(R (R Z2217 u111 111) u123 123),Z3763⟩,⟨Z406,(R u32 (R u12 Z1400 12) 32),Z2653,Z3957⟩,⟨Z657,Z1790,Z2946,Z657⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),Z3489,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1239,Z2307,Z3813⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),Z2700,Z4039⟩,⟨(R Z747 u31 31),(R u98 Z1838 98),Z2995,(R Z747 u31 31)⟩,⟨Z1027,Z2053,Z3553,Z1027⟩⟩,⟨⟨Z302,(R Z1285 u81 81),(R u63 Z2394 63),Z3860⟩,⟨Z529,(R u127 (R u95 Z1592 95) 127),(R u62 Z2762 62),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u12 Z782 12),Z1892,(R u62 Z3196 62),(R u12 Z782 12)⟩,⟨(R Z1074 u81 81),Z2102,Z3614,(R Z1074 u81 81)⟩⟩,⟨⟨Z331,Z1341,Z2598,Z3897⟩,⟨Z621,(R u98 Z1735 98),Z2898,Z4131⟩,⟨Z926,(R u98 Z1942 98),Z3335,Z926⟩,⟨Z1130,(R u98 Z2148 98),Z3668,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3704⟩,⟨Z342,(R (R Z1363 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),(R (R Z3909 u48 48) u112 112)⟩,⟨Z632,Z1752,(R Z2908 u119 119),(R (R Z4139 u48 48) u112 112)⟩,⟨(R Z940 u17 17),Z1955,Z3385,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1197 32),Z2226,Z3787⟩,⟨(R u1 Z423 1),(R u32 Z1412 32),(R Z2671 u50 50),Z3970⟩,⟨Z665,(R Z1796 u97 97),(R Z2963 u125 125),Z665⟩,⟨Z995,Z2011,Z3498,Z995⟩⟩,⟨⟨(R u65 Z233 65),Z1254,(R (R Z2326 u111 111) u125 125),Z3830⟩,⟨Z512,(R u32 Z1501 32),Z2732,Z4046⟩,⟨(R u95 Z756 95),Z1852,(R (R Z3093 u59 59) u64 64),(R u95 Z756 95)⟩,⟨(R Z1044 u17 17),Z2064,Z3575,(R Z1044 u17 17)⟩⟩,⟨⟨Z314,(R u18 Z1299 18),(R u63 Z2402 63),Z3874⟩,⟨Z554,(R u127 (R u95 Z1599 95) 127),Z2783,Z4114⟩,⟨(R u32 (R u12 Z794 12) 32),(R Z1900 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u32 (R u12 Z794 12) 32)⟩,⟨(R u18 Z1087 18),(R Z2114 u97 97),Z3619,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1158,Z2170,Z3722⟩,⟨Z349,Z1370,Z2636,Z3916⟩,⟨Z638,(R Z1769 u33 33),Z2921,Z4158⟩,⟨Z963,Z1971,Z3460,Z963⟩⟩,⟨⟨Z173,Z1218,(R (R Z2271 u76 76) u112 112),Z3799⟩,⟨(R u65 Z440 65),Z1447,Z2681,Z3977⟩,⟨Z721,(R u34 Z1813 34),Z2968,Z721⟩,⟨(R u82 Z1007 82),Z2027,Z3524,(R u82 Z1007 82)⟩⟩,⟨⟨Z244,Z1265,(R Z2351 u48 48),Z3837⟩,⟨(R u12 Z518 12),Z1506,(R Z2749 u119 119),Z4055⟩,⟨(R u95 Z764 95),(R Z1877 u33 33),Z3112,(R u95 Z764 95)⟩,⟨Z1058,(R Z2089 u33 33),Z3589,Z1058⟩⟩,⟨⟨Z318,(R u82 Z1319 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3881⟩,⟨(R Z559 u76 76),(R u32 Z1623 32),(R (R Z2805 u114 114) u126 126),Z4120⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),Z3321,(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),(R u34 Z2119 34),Z3639,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1182,Z2198,Z3739⟩,⟨Z402,Z1394,(R (R Z2646 u119 119) u123 123),Z3951⟩,⟨Z648,Z1780,(R (R Z2934 u59 59) u61 61),Z648⟩,⟨(R Z967 u81 81),Z1985,Z3465,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1230 u96 96),(R Z2299 u61 61),Z3805⟩,⟨(R u65 Z449 65),Z1464,(R Z2696 u114 114),Z4030⟩,⟨Z726,(R u98 Z1829 98),(R u62 Z2978 62),Z726⟩,⟨(R u82 Z1012 82),Z2043,Z3540,(R u82 Z1012 82)⟩⟩,⟨⟨Z288,Z1280,(R (R Z2378 u112 112) u126 126),Z3849⟩,⟨Z524,(R u62 (R u32 Z1515 32) 62),(R u62 Z2755 62),Z4061⟩,⟨(R u12 Z778 12),Z1886,(R Z3121 u123 123),(R u12 Z778 12)⟩,⟨Z1069,Z2096,Z3595,Z1069⟩⟩,⟨⟨Z323,(R u82 Z1331 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3885⟩,⟨(R Z563 u76 76),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2881 u55 55) u64 64),Z4127⟩,⟨Z917,(R u98 Z1932 98),Z3327,Z917⟩,⟨(R u82 Z1120 82),(R u34 Z2134 34),Z3649,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1189,(R (R Z2219 u111 111) u123 123),Z3765⟩,⟨(R u1 Z414 1),(R u32 Z1401 32),Z2654,Z3963⟩,⟨Z659,Z1791,Z2958,Z659⟩,⟨(R u18 Z974 18),(R Z2006 u111 111),Z3491,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1242,Z2320,Z3823⟩,⟨(R Z484 u2 2),(R (R Z1473 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z4040⟩,⟨(R Z748 u31 31),(R u98 Z1839 98),(R (R Z3016 u114 114) u126 126),(R Z748 u31 31)⟩,⟨Z1032,Z2056,Z3559,Z1032⟩⟩,⟨⟨Z305,Z1288,(R u63 Z2396 63),Z3861⟩,⟨Z530,(R u127 (R u95 Z1594 95) 127),(R u62 Z2767 62),Z4108⟩,⟨(R u32 (R u12 Z783 12) 32),Z1893,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u32 (R u12 Z783 12) 32)⟩,⟨Z1076,Z2103,Z3615,Z1076⟩⟩,⟨⟨Z333,Z1343,Z2604,Z3901⟩,⟨Z622,(R u98 Z1736 98),Z2901,(R (R Z4135 u48 48) u112 112)⟩,⟨Z934,(R u98 Z1943 98),Z3337,Z934⟩,⟨Z1132,(R u98 Z2151 98),Z3670,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3706⟩,⟨Z344,(R (R Z1364 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨Z633,Z1763,(R (R Z2909 u119 119) u128 128),Z4153⟩,⟨Z950,Z1958,Z3417,Z950⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1200 32),(R u12 Z2233 12),Z3789⟩,⟨(R u1 Z424 1),(R u32 (R u12 Z1413 12) 32),(R Z2673 u50 50),(R (R Z3972 u48 48) u112 112)⟩,⟨Z718,(R u34 Z1801 34),(R (R Z2964 u123 123) u125 125),Z718⟩,⟨(R u82 Z997 82),Z2014,Z3512,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1256 u17 17),(R (R Z2328 u111 111) u125 125),Z3832⟩,⟨(R u12 Z513 12),(R u32 Z1502 32),Z2736,Z4048⟩,⟨(R u95 Z758 95),Z1866,(R (R Z3094 u59 59) u64 64),(R u95 Z758 95)⟩,⟨(R Z1046 u17 17),Z2076,Z3577,(R Z1046 u17 17)⟩⟩,⟨⟨Z315,(R u18 Z1303 18),Z2488,Z3875⟩,⟨Z556,(R (R u95 Z1600 95) u96 96),Z2789,(R (R Z4115 u48 48) u112 112)⟩,⟨Z805,(R Z1901 u97 97),Z3317,Z805⟩,⟨(R u18 Z1094 18),(R Z2115 u97 97),Z3620,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u95 Z1160 95),(R Z2193 u59 59),Z3724⟩,⟨Z353,(R u95 Z1372 95),(R (R Z2641 u119 119) u123 123),Z3940⟩,⟨Z643,Z1777,Z2922,Z4160⟩,⟨(R Z964 u81 81),(R Z1979 u55 55),Z3462,(R Z964 u81 81)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1224,(R (R Z2275 u76 76) u112 112),Z3800⟩,⟨(R u65 Z443 65),Z1452,Z2682,Z3979⟩,⟨Z722,(R u98 Z1826 98),Z2969,Z722⟩,⟨(R u82 Z1008 82),Z2030,Z3536,(R u82 Z1008 82)⟩⟩,⟨⟨Z275,Z1268,Z2362,Z3839⟩,⟨(R u12 Z519 12),(R u62 Z1507 62),(R (R Z2750 u119 119) u125 125),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u95 Z767 95),Z1880,(R (R Z3118 u123 123) u128 128),(R u95 Z767 95)⟩,⟨Z1059,Z2091,Z3591,Z1059⟩⟩,⟨⟨Z319,(R u82 Z1323 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3882⟩,⟨(R Z560 u76 76),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2859,Z4121⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z3323,(R u82 Z907 82)⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),Z3641,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1184 32),Z2200,Z3745⟩,⟨Z403,(R u32 Z1395 32),Z2647,(R (R Z3952 u48 48) u112 112)⟩,⟨Z651,Z1781,(R (R Z2935 u59 59) u61 61),Z651⟩,⟨Z970,Z1991,Z3467,Z970⟩⟩,⟨⟨(R u1 Z207 1),Z1235,(R Z2300 u61 61),Z3806⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),(R Z2697 u114 114),Z4034⟩,⟨Z729,(R u98 Z1836 98),(R Z2989 u50 50),Z729⟩,⟨Z1023,Z2044,Z3543,Z1023⟩⟩,⟨⟨(R Z298 u66 66),(R Z1282 u81 81),(R (R Z2379 u112 112) u126 126),Z3854⟩,⟨Z525,(R u62 (R u32 Z1516 32) 62),Z2756,Z4063⟩,⟨Z779,Z1887,(R (R Z3122 u123 123) u128 128),Z779⟩,⟨(R Z1070 u81 81),Z2097,Z3596,(R Z1070 u81 81)⟩⟩,⟨⟨Z328,(R u82 Z1332 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3886⟩,⟨(R u12 Z588 12),(R u34 Z1719 34),(R (R Z2883 u55 55) u64 64),Z4128⟩,⟨Z922,(R u98 Z1936 98),Z3328,Z922⟩,⟨(R u82 Z1121 82),(R u34 Z2137 34),Z3651,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1190 32),(R (R Z2221 u111 111) u123 123),Z3774⟩,⟨(R u1 Z417 1),(R u12 Z1404 12),Z2655,Z3964⟩,⟨Z660,Z1792,(R (R Z2959 u123 123) u125 125),Z660⟩,⟨(R u18 Z981 18),(R (R Z2008 u111 111) u119 119),Z3493,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1247,(R (R Z2323 u111 111) u125 125),Z3826⟩,⟨Z492,(R u95 Z1484 95),(R (R Z2722 u55 55) u61 61),(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z749 u31 31),(R u98 Z1840 98),(R (R Z3017 u114 114) u126 126),(R Z749 u31 31)⟩,⟨Z1037,(R Z2058 u112 112),Z3560,Z1037⟩⟩,⟨⟨Z306,(R u18 Z1290 18),(R u63 Z2398 63),Z3866⟩,⟨Z531,(R u127 (R u95 Z1595 95) 127),(R u62 Z2768 62),Z4109⟩,⟨(R u32 Z785 32),Z1894,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u32 Z785 32)⟩,⟨(R u18 Z1077 18),Z2106,Z3616,(R u18 Z1077 18)⟩⟩,⟨⟨Z335,Z1344,Z2610,Z3902⟩,⟨Z628,(R u98 Z1739 98),Z2904,(R (R Z4136 u48 48) u112 112)⟩,⟨Z935,(R u98 Z1944 98),Z3339,Z935⟩,⟨Z1135,(R u98 Z2152 98),Z3684,Z1135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

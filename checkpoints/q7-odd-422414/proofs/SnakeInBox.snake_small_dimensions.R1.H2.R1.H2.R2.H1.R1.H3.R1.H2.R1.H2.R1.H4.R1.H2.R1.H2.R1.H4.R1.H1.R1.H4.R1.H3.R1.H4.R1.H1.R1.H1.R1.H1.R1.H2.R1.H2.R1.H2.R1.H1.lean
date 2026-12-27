import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2456980 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 128658296356966) (lf 155659) (lf 155659)) (lf 15771984011) (lf 120410819158163) (lf 16577880295)) (node (lf 10403094675) (lf 1396146674501828646) (lf 120410684874907) (lf 3359007)) (node (lf 50029725442059) (lf 35738222026781) (lf 7047274567) (lf 3440993)) (node (lf 53328528793629) (lf 13490512009) (lf 1080994218401956012) (lf 136349643374616))) (node (node (lf 10134560903) (lf 11476983951) (lf 14564368595) (lf 136904835801273)) (node (lf 117108525703317) (lf 1515577) (lf 53332555702301) (lf 3162419)) (node (lf 120409073885339) (lf 103916399599773) (lf 1108013067185733798) (lf 3391859)) (node (lf 123708011454621) (lf 129207314768011) (lf 16175169768) (lf 105563719991326))) (node (node (lf 2885902347) (lf 133602945179827) (lf 6510288981) (lf 139104127525053)) (node (lf 87421443301511) (lf 106115288719529) (lf 123709890863261) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 136904835670185) (lf 3375485)) (node (lf 1324114368224616454) (lf 14027432077) (lf 135805995212979) (lf 136351656640566))) (node (node (lf 10671480971) (lf 3825639445) (lf 1117015867454554312) (lf 3449251)) (node (lf 119307817394327) (lf 1531963) (lf 1585320401323098144) (lf 3342667)) (node (lf 1288047087694561294) (lf 1468229558448218118) (lf 129758144512170) (lf 1917034)) (node (lf 7046897705) (lf 62128917192777) (lf 136905641320629) (lf 133053792796736)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 3288703019) (lf 119860996235410) (lf 2039929)) (node (lf 12013723795) (lf 101717107957911) (lf 999919527894007962) (lf 3522847)) (node (lf 32437673615371) (lf 68723570860077) (lf 6912794663) (lf 3162467)) (node (lf 35736342732825) (lf 15638143177) (lf 925799) (lf 102265050841116))) (node (node (lf 13355835527) (lf 1360014) (lf 14832836821) (lf 1121531562716496056)) (node (lf 30238650343447) (lf 66524816023607) (lf 123709890978005) (lf 3408183)) (node (lf 120407194820747) (lf 139101174472885) (lf 66527500755017) (lf 3277173)) (node (lf 1008911880453079196) (lf 6241755211) (lf 64329148555315) (lf 128653464518686))) (node (node (lf 13624254603) (lf 102816619585683) (lf 8120901705) (lf 139104060407996)) (node (lf 100615985488007) (lf 136901614297257) (lf 8265136760400524181660) (lf 3522881)) (node (lf 103914654638221) (lf 12953551032) (lf 1925227) (lf 3506557)) (node (lf 127005875314855) (lf 14966988999) (lf 9076897096180008894642) (lf 123157785346106))) (node (node (lf 1171591) (lf 7852171285) (lf 51133398278171) (lf 3244303)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 123709622460577) (lf 3490135)) (node (lf 88521357582479) (lf 126457260597382) (lf 1941613) (lf 2064508)) (node (lf 15637749927) (lf 16174948553) (lf 139104933028053) (lf 126458467762266)))) (node (node (node (node (lf 2617319431) (lf 138554169589866) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 6241820755) (lf 1693419988130136120)) (node (lf 14161436819) (lf 100617327796375) (lf 68725987057755) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 68723839311917) (lf 128108608413863) (lf 3309929)) (node (lf 88521357631641) (lf 58829979607051) (lf 7584194665) (lf 126454307012636))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 14832803989) (lf 1711436585663037532)) (node (lf 3691175955) (lf 35737953443865) (lf 139103053766869) (lf 3211577)) (node (lf 6862900449933387776138) (lf 139100905971869) (lf 136905372803303) (lf 3375481)) (node (lf 434221) (lf 5436448781) (lf 1666395641519685682) (lf 138549069316126))) (node (node (lf 11476885643) (lf 837769598330101906) (lf 66526426767385) (lf 3187075)) (node (lf 819742003801809030) (lf 136901614280857) (lf 1843423) (lf 3227973)) (node (lf 8117288054694580748428) (lf 630857) (lf 59930564976683) (lf 1277980)) (node (lf 127005875298439) (lf 14966907023) (lf 68727597867123) (lf 133053390143546))) (node (node (lf 1812111379) (lf 16443154611) (lf 1558296054712647706) (lf 3375385)) (node (lf 1269787) (lf 102816351084699) (lf 1013431976446263456) (lf 3440987)) (node (lf 720663361889681550) (lf 5973352521) (lf 132507057873101) (lf 102264782405656)) (node (lf 1400875) (lf 1080987069898653896) (lf 1135043461982863572) (lf 136354072559706)))) (node (node (node (node (lf 4764852231) (lf 138554706460786) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 5973385237) (lf 136905775456441)) (node (lf 10182981059645553156114) (lf 1107986675685277862) (lf 68725718605853) (lf 3326247)) (node (lf 102814874558611) (lf 106115557187741) (lf 135805189808295) (lf 3162479)) (node (lf 123705863954585) (lf 129207314784459) (lf 7584161841) (lf 136349911810076))) (node (node (lf 1006739467) (lf 11289920813158069854226) (lf 188022394601494) (lf 14020088509751603462204)) (node (lf 3691175943) (lf 94300641436780481642561560) (lf 139103053766813) (lf 3440955)) (node (lf 8043618171440365453450) (lf 9298010295745849426076) (lf 136904835915945) (lf 3506553)) (node (lf 1482925) (lf 14832738507) (lf 135806129692851) (lf 123157516910646))) (node (node (lf 112161729912970) (lf 3825639475) (lf 136904298930377) (lf 3285391)) (node (lf 48932092911641) (lf 136901614182553) (lf 1826975) (lf 3211591)) (node (lf 1302559) (lf 1745101) (lf 130307900334283) (lf 1572928)) (node (lf 3825541159) (lf 122059750949006) (lf 13724936101522781667380) (lf 123158187999296))) (node (node (lf 3422740499) (lf 12685058197) (lf 121510733439131) (lf 3244315)) (node (lf 50029859676187) (lf 102816283967642) (lf 15705358563) (lf 3277149)) (node (lf 999886538786652302) (lf 7047028745) (lf 130307900154029) (lf 126454038577176)) (node (lf 15772000427) (lf 63228026200147) (lf 1135043461982617780) (lf 131956428636256))))) (node (node (node (node (node (lf 141838208024582) (lf 131956831289446) (lf 141838208024582) (lf 141838208024582)) (lf 129205167022219) (lf 133604958691475) (lf 16577880247)) (node (lf 12013707411) (lf 1396146674501828630) (lf 999920078253867210) (lf 3408159)) (node (lf 50031738724379) (lf 68723839311931) (lf 7047274535) (lf 3490145)) (node (lf 35736342749209) (lf 14564335817) (lf 1135037413930401964) (lf 138548666662936))) (node (node (lf 11208302727) (lf 1392806) (lf 14832804051) (lf 1121531563521933528)) (node (lf 954862087519248530) (lf 35737953558581) (lf 68725987057693) (lf 3277107)) (node (lf 102815008776339) (lf 139100906021037) (lf 1108012517094375590) (lf 3424627)) (node (lf 123708011454617) (lf 1053962173263995018) (lf 16175169744) (lf 119857371365406))) (node (node (lf 5033385995) (lf 102816485367955) (lf 6510288969) (lf 139104597410012)) (node (lf 100615985504407) (lf 106115288719513) (lf 139103322218653) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 1080992019110232232) (lf 3391869)) (node (lf 12282306727) (lf 15906611405) (lf 1108019665061036242) (lf 138550679928886))) (node (node (lf 1171595) (lf 7852204085) (lf 1008925627771322520) (lf 3514795)) (node (lf 119309428072601) (lf 33539064487963) (lf 1585320401323032608) (lf 3359063)) (node (lf 1288046537603203086) (lf 15503794375) (lf 129758144315562) (lf 1966192)) (node (lf 7046766601) (lf 15101206733) (lf 139104664576213) (lf 136352327729216)))) (node (node (node (node (lf 9799024774) (lf 131957099724906) (lf 9799024774) (lf 9799024774)) (lf 4094009387) (lf 133055135768722) (lf 66528305946681)) (node (lf 14161207443) (lf 135802102669491) (lf 1810525) (lf 3178789)) (node (lf 50029859659787) (lf 68723570860061) (lf 128108608643239) (lf 3228003)) (node (lf 53328528777241) (lf 14564270217) (lf 876647) (lf 105563585773596))) (node (node (lf 11208417415) (lf 11409866894) (lf 16443449557) (lf 1121530463204868280)) (node (lf 2080579607) (lf 66524279136281) (lf 123709890977997) (lf 3424567)) (node (lf 120409073901723) (lf 106115557073053) (lf 66527500754985) (lf 3309941)) (node (lf 1008911880453079192) (lf 7315497035) (lf 64329148424243) (lf 131951999451166))) (node (node (lf 10403045515) (lf 133603213631667) (lf 8120901657) (lf 2023647)) (node (lf 711652314142883974) (lf 136901614297241) (lf 9298154428528259072156) (lf 3547567)) (node (lf 121508719763613) (lf 106115490054304) (lf 7315742795) (lf 3539325)) (node (lf 12282290311) (lf 14027382927) (lf 1099011914909499570) (lf 126456320278586))) (node (node (lf 1302671) (lf 12416622771) (lf 51133398212635) (lf 3178773)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 1013431976714764496) (lf 3539287)) (node (lf 122606352326807) (lf 1646665) (lf 68726792233005) (lf 85772107743256)) (node (lf 15637881001) (lf 16175079633) (lf 139104933028021) (lf 128657491050586)))) (node (node (node (node (lf 4764803079) (lf 133057014022256) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 7852433491) (lf 1693419987324829752)) (node (lf 7748434236364146507923) (lf 135801968418983) (lf 53332555816989) (lf 3326245)) (node (lf 87421711769747) (lf 68723839311901) (lf 135805190037703) (lf 3244397)) (node (lf 106113677910173) (lf 1486246156249423882) (lf 7584194641) (lf 128653330300956))) (node (node (lf 109961364447366) (lf 63225878470707) (lf 9003002018649834406036) (lf 1711436585663037500)) (node (lf 30238650327047) (lf 66524816023593) (lf 121510733455517) (lf 3277113)) (node (lf 8043492070650799079562) (lf 139100905906333) (lf 132506789404873) (lf 3408249)) (node (lf 160532187676712) (lf 7315628109) (lf 1666395090623021106) (lf 102266795671606))) (node (node (lf 13624369291) (lf 1089971177462849682) (lf 136904298930389) (lf 3195139)) (node (lf 819742003734659206) (lf 106115288604825) (lf 15101321375) (lf 3260741)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 7181459531) (lf 1294366)) (node (lf 1035927981128999046) (lf 122059750981830) (lf 66528306159701) (lf 136351925076026))) (node (node (lf 3422724115) (lf 12685090997) (lf 1558296054712582170) (lf 3424537)) (node (lf 17044376608787) (lf 103366643826858) (lf 1859683) (lf 3490139)) (node (lf 999887088878043286) (lf 7047094345) (lf 132507057873069) (lf 105563317338136)) (node (lf 1342130966025822218) (lf 1728595) (lf 1135043461982863540) (lf 138553095848026)))) (node (node (node (node (lf 2617434119) (lf 138555109113976) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 7852499029) (lf 136905641238745)) (node (lf 86321931657363) (lf 1107986675685277846) (lf 68725987057749) (lf 3244331)) (node (lf 120407060603027) (lf 139101174472891) (lf 1108013067185963206) (lf 3244399)) (node (lf 123708011454623) (lf 15772377291) (lf 7583965233) (lf 138548935098396))) (node (node (lf 1812062219) (lf 11289920815357093109778) (lf 188022394503190) (lf 139104664527069)) (node (lf 84022336846697872777953286) (lf 106115288719541) (lf 139103322218709) (lf 3506491)) (node (lf 8043618172539877081226) (lf 9298023808193998979228) (lf 136905372803273) (lf 3539321)) (node (lf 12081004712) (lf 15906480331) (lf 134706483716275) (lf 126456051843126))) (node (node (lf 1171471) (lf 4094074931) (lf 123709622395033) (lf 3293443)) (node (lf 84628054252200188107210772) (lf 7084382990303170461848) (lf 1843297) (lf 3293511)) (node (lf 10551681742394114621454) (lf 14228750536) (lf 130307900334251) (lf 1785946)) (node (lf 3825606697) (lf 122059348295822) (lf 13724936103172250435636) (lf 126456722931776))) (node (node (lf 3422773267) (lf 16443220149) (lf 121510733373595) (lf 3391773)) (node (lf 32437539397651) (lf 1548349) (lf 16242229475) (lf 3318163)) (node (lf 1318945) (lf 14027399367) (lf 139104396091597) (lf 128653061865496)) (node (lf 129205167038635) (lf 7718264915) (lf 16712130803) (lf 133055940280416))))) (node (node (node (node (node (lf 1138823) (lf 133056342933606) (lf 1138823) (lf 1138823)) (lf 1053944578930204810) (lf 133605361344659) (lf 16577781943)) (node (lf 14161191059) (lf 1396146674501730326) (lf 999920078253867162) (lf 3440927)) (node (lf 32437673615379) (lf 68723570860085) (lf 57731273252903) (lf 3514795)) (node (lf 53328528793625) (lf 15638077641) (lf 1135039063399170220) (lf 86871887822876))) (node (node (lf 10134610055) (lf 11409866894) (lf 16443416787) (lf 1121531563521933496)) (node (lf 1237015) (lf 35737953558569) (lf 105180088500219139439820828) (lf 3309875)) (node (lf 120407194820755) (lf 139100906021021) (lf 1908841) (lf 3506547)) (node (lf 864779649745649816) (lf 1679437) (lf 16175136976) (lf 123155906297886))) (node (node (lf 5033517067) (lf 133603213615283) (lf 8120967257) (lf 139104597409980)) (node (lf 100615582834823) (lf 136902151184567) (lf 139103053717661) (lf 3440961)) (node (lf 103914654638235) (lf 1441187618644951072) (lf 1117020816129196200) (lf 3416479)) (node (lf 11342766215) (lf 14966989003) (lf 1108019665061036210) (lf 105565599039546))) (node (node (lf 10671480967) (lf 4094074901) (lf 1117012018828214424) (lf 3547567)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 1585320401054597152) (lf 3408215)) (node (lf 88521357615255) (lf 13490512007) (lf 1062978719843958954) (lf 1982578)) (node (lf 12416524455) (lf 16174948557) (lf 139104664576181) (lf 138551351017536)))) (node (node (node (node (lf 1105927) (lf 133056611369066) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 133055538421906) (lf 1693419988130267224)) (node (lf 12013756563) (lf 101717107859607) (lf 53332555817045) (lf 3195173)) (node (lf 50031738740763) (lf 68723839311925) (lf 135805324288199) (lf 3342691)) (node (lf 53330676293661) (lf 15638012041) (lf 201218144944230) (lf 119857237147676))) (node (node (lf 13355901063) (lf 62126769446957) (lf 14564368533) (lf 2072701)) (node (lf 3691192343) (lf 35737953542169) (lf 139103322218715) (lf 3506487)) (node (lf 120409073868947) (lf 139101174472877) (lf 66528037642313) (lf 3342709)) (node (lf 1008911880453062808) (lf 6241787981) (lf 1666395641519816786) (lf 133051511095326))) (node (node (lf 11476787339) (lf 133602945163411) (lf 66526963769417) (lf 2015454)) (node (lf 819742003801809042) (lf 106115288703129) (lf 9298167940976408625308) (lf 3178821)) (node (lf 121508719730837) (lf 12953551008) (lf 7315742763) (lf 3383707)) (node (lf 15503646887) (lf 14966988943) (lf 1108019114164240562) (lf 128655343566906))) (node (node (lf 1204243) (lf 12685058227) (lf 1558296054712647754) (lf 3277077)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 1013431976714764448) (lf 3359067)) (node (lf 122606352326799) (lf 5436416071) (lf 13429734148749316948012) (lf 86871619387416)) (node (lf 15637749897) (lf 132506252353741) (lf 136905641074869) (lf 131956025983066)))) (node (node (node (node (lf 1543626759) (lf 136355548954736) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 6241853525) (lf 136905775554745)) (node (lf 1220629) (lf 135801968320663) (lf 68725718605909) (lf 3211559)) (node (lf 87421711769739) (lf 106115557187765) (lf 135805190037671) (lf 3309933)) (node (lf 123705863954589) (lf 14698520779) (lf 7584194609) (lf 131951865233436))) (node (node (lf 109962438189190) (lf 63225610002451) (lf 5973368855) (lf 1711436585662906428)) (node (lf 2080563207) (lf 66524816023577) (lf 139103053766861) (lf 3359035)) (node (lf 8043618172539944263826) (lf 7084401006900703232156) (lf 132506789404841) (lf 3424633)) (node (lf 1417385) (lf 7315496973) (lf 135806129692899) (lf 105565330604086))) (node (node (lf 13624500363) (lf 1089973376486105234) (lf 123709622493337) (lf 3227907)) (node (lf 1253401) (lf 136902151184553) (lf 1827035) (lf 3293509)) (node (lf 8117414155484147122316) (lf 1679561) (lf 7181459499) (lf 1490998)) (node (lf 1384489) (lf 114362766901390) (lf 68727597867061) (lf 138550948364346))) (node (node (lf 5570207763) (lf 12416622741) (lf 1558295504352788506) (lf 3490073)) (node (lf 17044376608779) (lf 103366643826842) (lf 194620672491619) (lf 3539291)) (node (lf 999887088878043278) (lf 5436416009) (lf 139104127639757) (lf 119856968712216)) (node (lf 12550774955) (lf 6107603027) (lf 1117027414004367540) (lf 126458870415456)))) (node (node (node (lf 4764917767) (lf 15906349229) (lf 6241820693) (lf 136905641238713)) (node (lf 99516071190675) (lf 1107986675685179542) (lf 53332555767837) (lf 3309867)) (node (lf 102814874558603) (lf 103916399665309) (lf 1108013067185963174) (lf 3285391)) (node (lf 106113677893785) (lf 14698504331) (lf 132507057856721) (lf 100066161770526))) (node (node (lf 2885804043) (lf 102816619602099) (lf 188021991850006) (lf 139104664527037)) (node (lf 87421443301523) (lf 101717107974297) (lf 123709890928797) (lf 3522875)) (node (lf 1286173) (lf 1581121) (lf 136905372803241) (lf 3187075)) (node (lf 1368103) (lf 14832771277) (lf 135805995344083) (lf 128655075131446))) (node (node (lf 148435076464646) (lf 7852171315) (lf 136904298930329) (lf 3326211)) (node (lf 84628054252200188107210760) (lf 9150418326558640242840) (lf 53332555800657) (lf 3342663)) (node (lf 1288047087694594070) (lf 1630279) (lf 130307900137643) (lf 1835104)) (node (lf 3288670217) (lf 1712209) (lf 139104933028083) (lf 128655746220096))) (node (node (lf 5570256915) (lf 9002857885867424759956) (lf 122610245066955) (lf 3490077)) (node (lf 50029725442067) (lf 35738222026805) (lf 16242262243) (lf 3375457)) (node (lf 18144022470681) (lf 14564270279) (lf 139104396091565) (lf 131951596797976)) (node (lf 12550758539) (lf 6107586579) (lf 16712130791) (lf 136354475212896))))) (node (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 133055538430163) (lf 1117028513516142774)) (node (lf 10403111059) (lf 1396146124410372118) (lf 999920078253801626) (lf 3490079)) (node (lf 50029859659795) (lf 33539064438813) (lf 6913024071) (lf 3539297)) (node (lf 53330676293663) (lf 14027399305) (lf 925803) (lf 100066027552796))) (node (node (lf 11208351879) (lf 1392782) (lf 14295916693) (lf 1121531563521802424)) (node (lf 17044108140563) (lf 35737953558553) (lf 105181121517887267174711324) (lf 3359031)) (node (lf 102815008776331) (lf 106115557138589) (lf 66528037642343) (lf 3539315)) (node (lf 1008894837821505688) (lf 5436448843) (lf 1990771) (lf 126454441230366))) (node (node (lf 10403029131) (lf 133602810945683) (lf 6510288921) (lf 139104597278908)) (node (lf 100615985488019) (lf 101717107875993) (lf 139103053652125) (lf 3506497)) (node (lf 121506840682651) (lf 106115557171361) (lf 1117024664621220008) (lf 3441021)) (node (lf 15503532199) (lf 14027415695) (lf 1108019665060905138) (lf 119859250413626))) (node (node (lf 10671480967) (lf 7852236853) (lf 1794139) (lf 3383707)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 123709890961569) (lf 3424599)) (node (lf 88521357615247) (lf 15503777927) (lf 129207784521898) (lf 2031736)) (node (lf 11342766217) (lf 15101206729) (lf 134706483601589) (lf 123159932829786)))) (node (node (node (node (lf 1006706695) (lf 136355146301546) (lf 1006706695) (lf 1006706695)) (lf 4094042157) (lf 1744981) (lf 1693419988130267192)) (node (lf 14161240211) (lf 135802102669479) (lf 53332555817037) (lf 3227941)) (node (lf 50031738707979) (lf 35738221912093) (lf 135805324288167) (lf 3211625)) (node (lf 53330676293657) (lf 1663051) (lf 1974385) (lf 123155772080156))) (node (node (lf 13356032135) (lf 62126769446953) (lf 16443482325) (lf 68727329235005)) (node (lf 2080563219) (lf 66524816023605) (lf 123709890977949) (lf 3522871)) (node (lf 120409073868939) (lf 139101174472861) (lf 13282160193960348811304) (lf 3252619)) (node (lf 368681) (lf 7315529805) (lf 1666395641519816754) (lf 136350046027806))) (node (node (lf 13624270987) (lf 133603213598867) (lf 66526963769369) (lf 3162371)) (node (lf 819738705199775878) (lf 136902151184565) (lf 15101321435) (lf 3195205)) (node (lf 6936696433977169445004) (lf 12953518240) (lf 59930565173323) (lf 1245208)) (node (lf 15503515783) (lf 14966939791) (lf 2007157) (lf 131953878499386))) (node (node (lf 1543675923) (lf 12148170901) (lf 12765561280206010400794) (lf 3211543)) (node (lf 7969822190145161560200) (lf 103916399583387) (lf 1013431976714698912) (lf 3391835)) (node (lf 87421577519247) (lf 5973286983) (lf 139104396091627) (lf 100065759117336)) (node (lf 1044936279962468488) (lf 132506252353737) (lf 139104664330421) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 138554572243056) (lf 2617368583) (lf 2617368583)) (lf 7315234829) (lf 7852466261) (lf 136905775456473)) (node (lf 10182981059645284720658) (lf 828762948696850582) (lf 68725718605901) (lf 3309863)) (node (lf 120407194837147) (lf 106115557187757) (lf 127008828350631) (lf 3342701)) (node (lf 106113677910169) (lf 15772262603) (lf 7584161873) (lf 133051376877596))) (node (node (lf 1138699) (lf 11289668611578937106450) (lf 188022394601542) (lf 1711436585126035516)) (node (lf 3691241495) (lf 66524279021593) (lf 121510733389981) (lf 3391803)) (node (lf 8043618172539944263818) (lf 9298023808194401697964) (lf 136904835915977) (lf 3449251)) (node (lf 1482921) (lf 14027432139) (lf 135806129692883) (lf 119858981978166))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 136903762026649) (lf 3260675)) (node (lf 48932092846101) (lf 136902151184537) (lf 14967070879) (lf 3342661)) (node (lf 8117414157133615890572) (lf 1745097) (lf 7181262891) (lf 1523770)) (node (lf 3288670247) (lf 122059750981774) (lf 13724918087124272185396) (lf 119859653066816))) (node (node (lf 1812127763) (lf 16443187381) (lf 122610379350227) (lf 3522841)) (node (lf 32437673631771) (lf 103366643761306) (lf 133606435250403) (lf 3244381)) (node (lf 999887088878010510) (lf 7047159881) (lf 139104127639725) (lf 123155503644696)) (node (lf 11611234443) (lf 7718215763) (lf 1135041812513849524) (lf 128657893703776)))) (node (node (node (lf 4765048839) (lf 15906218125) (lf 7852433429) (lf 136905641107641)) (node (lf 99516339658901) (lf 1107986125593821334) (lf 68725987057741) (lf 3326251)) (node (lf 120407060603019) (lf 139100906021045) (lf 1044962122311188646) (lf 3359091)) (node (lf 123705863938201) (lf 15772246155) (lf 132506990739664) (lf 102265185058846))) (node (node (lf 5033287691) (lf 100617462112403) (lf 1777753) (lf 139104664395965)) (node (lf 100615582834835) (lf 136901614297269) (lf 139103322218701) (lf 3350935)) (node (lf 51129237069845) (lf 35738222010417) (lf 132506789159081) (lf 3219847)) (node (lf 56628540137479) (lf 15906513101) (lf 135805995344051) (lf 131953610063926))) (node (node (lf 10671480971) (lf 4094107701) (lf 136903761928345) (lf 3350935)) (node (lf 101715631349911) (lf 9150449853405299277976) (lf 1585320401323098192) (lf 3162443)) (node (lf 1288047087694594062) (lf 6912794631) (lf 129758144512202) (lf 1884262)) (node (lf 7046832169) (lf 62128917192781) (lf 136905641320661) (lf 131954281152576))) (node (node (lf 10134659219) (lf 1499191) (lf 122610245066907) (lf 3522845)) (node (lf 32437539397643) (lf 35738222026797) (lf 1892455) (lf 3408225)) (node (lf 35736342749213) (lf 15638012103) (lf 139104127393965) (lf 133051108442136)) (node (lf 15772115115) (lf 133605361361107) (lf 16712130743) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd6a40ec5890ebd 0xdec1eb481f8706 0x1d34340482187b6 0x574412c6c11047) (w 0x1fe4227877c904f 0x4340ae4829902a 0x1ebc3e981871057 0x1994364482d8fe2)) (q (w 0xd1433186c68d93 0x3c417a482f8d0e 0x20ce39b87349063 0x4343e448358d8a) (w 0x20e627b851a906f 0x1cd441dc7370e01 0x20f630884e50e6b 0x1f2a41fc18709c9))) (q (q (w 0x2a420c7e9021a 0x208c37e4843804a 0x211e3a68730908b 0x1ad2424c74d0df9) (w 0x212e37e86b58e9a 0x120a423c8470d4d 0xa8414d484d8736 0x21461c28546909f)) (q (w 0xe8a429c3b7103d 0x1994344485586aa 0x215e0ff822a8d13 0x216606281cb0539) (w 0x216e3f684930f29 0x61c42ec0b71055 0x2186180879490bf 0x1e32431c35d07b1)))) (q (q (q (w 0x5da432c3410602 0x162c40148678182 0x4340af48698b0e 0x1d72436c18710d7) (w 0x1114272486f830e 0x21ce127800a90e3 0x1a2c350c73d0d41 0xa0243ac1b30472)) (q (w 0x14442a248778552 0x9dc2fc487986fe 0xdec1f2835a90f7 0x20c617d883090fb) (w 0x21fe0c280a902c1 0x1912440c26b04a1 0x1b02441c2190436 0x12b43f248858d6a))) (q (q (w 0x167a443c7d70fb2 0x108442948898ade 0x121c24284ed09de 0x1cbc3684853899e) (w 0x129625283530dee 0x157a445c5dd0b8d 0xb340dd488d8ade 0x224622d84f0911f)) (q (w 0x224e3a187450dfd 0xbd244ac3eb09e1 0x1ac0ba4897864a 0x226e02f800a9133) (w 0x1c0a44ec6670e81 0x227e36387038e0a 0xfbc27848a189c6 0x229619481ba9147))))) (q (q (q (q (w 0x1a02330c6610d55 0x21142714681913a 0x1b0a44ec15b0d57 0x2a453c7430e8a) (w 0x2a454c11b023e 0x1bb2455c119023a 0x22be37e88ad8e9a 0x1ada458c6630d75)) (q (w 0x22ce34186b78e8a 0x1f1a458c8b10de5 0x1d0245ac8ab1152 0x12e43ff48b7915a) (w 0x22ee08a800a9173 0x6cc336871d0d21 0x197c36b4097812e 0x22fe3498353117b))) (q (q (w 0x12ec460c3e706b5 0x13b427888c3897e 0x230625588c0918b 0xd6c25f83e309dd) (w 0x1344462845b08aa 0x12fc25d835a918f 0x223e169888e9193 0x232e25a8395090d)) (q (w 0x4d2466c1cd0445 0xd6a09ac1370012 0x4a4005413787c6 0x1d3435348cf824a) (w 0x234e41a861091a3 0xb9a46ac8d10d81 0x198c35648d78462 0x236e343828511b3)))) (q (q (q (w 0x1a1446ec7370dcd 0x1b8a470c43b11bf 0x238e39886e38e9a 0x34a472c6610d09) (w 0x73414f48e7810e 0x23ae25a835a91d3 0x23b63dc84450f81 0x1d0a477c6e30df9)) (q (w 0x198c34347438e8a 0x1a1e0f481ba8cc7 0x1ee43ec82a90ff9 0x1ac439f868c91e3) (w 0x1840ba46b18366 0x23d618b888e91e7 0x1a8a47bc06b044d 0x1966348823b0cb2))) (q (q (w 0x6ea348c6cd06a5 0xcb41a648f985a6 0x6cc32f869291f7 0xd4c13086d70cbf) (w 0x7f4031822a8d27 0x23fe301864c91fb 0x189a480c08b0909 0x178434349038bba)) (q (w 0xbd2343c6270c52 0x14417949058636 0x227c1a1490785ea 0x242e0fe800a9213) (w 0x5e2486c1ff0445 0x2446093890f80be 0x5e2489c1ff0ac5 0x1aa248ac06b09b2)))))) (q (q (q (q (q (w 0xe7400549178d6e 0x246e268864c9233 0x1bba48ec3ef1191 0x2486372891f8e8a) (w 0x14c440b492388e2 0x177431149259012 0x15ec2d149278bf6 0x71c29a85209253)) (q (w 0x24b647d81ba9257 0x9e4218814d0145 0x24be4708160829b 0x120a0a6c07f0299) (w 0x161c3d44931873a 0x73411549338f56 0x24de1fd87e8926b 0x24e618183010f35))) (q (q (w 0x24ee3e583010f21 0x2a49ec1fd0455 0x88a49fc79f11fa 0xfac2d189418436) (w 0x20be41781609287 0x1f9a4a2c26f0145 0x89a4a3c78f01f2 0x252e031894983fa)) (q (w 0x151243ec87d0b49 0x25362d185a1070a 0x202e2c585891015 0x1e424a7c1c30451) (w 0x25463e587a701ee 0x254e18a823d05e5 0x25561c183890b49 0x1e3c3ff84990fcd)))) (q (q (q (w 0x86410e856292af 0x256e1df858492b3 0x25761ab835907e1 0xb724afc02d0015) (w 0x94a4b0c1b50372 0x258e17982f7011a 0x1ae4391c7370e45 0xede1db83a292cb)) (q (w 0x1b0438fc74d0e3d 0x16841df85828e9b 0x25a60f589678b4a 0xefc4b5c5450b49) (w 0x25b64a6858306aa 0xd024b7c24905e9 0x1aa24b8c635114e 0x25d639089738e8a))) (q (q (w 0x184a44dc0671135 0xf741ec49778e62 0x9ac13982f492f3 0x25f63a1873292f7) (w 0x25fe1a0888505cd 0x1a2c4c0c73d0c9d 0x18424c1c1b30006 0x113c30849858ba6)) (q (w 0x26262e887ae930f 0x2a390c7450e41 0x2636034898b80c6 0xd24c7c42d0145) (w 0x26243d849918716 0x264e11882969313 0x193e328864f0005 0x2a328c37b06d1))))) (q (q (q (q (w 0x8124cac0c9018e 0xb41ec49978432 0x49448081789333 0x17442d849018c96) (w 0xa1442386129337 0xf6c32883d6933b 0x133621184cc8ca3 0x1e024cfc31d0375)) (q (w 0xba24d0c2a70552 0xce41a449a3910a 0x269e0da81b7134b 0x12124d4c2a70f65) (w 0x9b412949ab8256 0x26be1f4835a935b 0x18d2332c6650d79 0xaac4c346bd8ba2))) (q (q (w 0x26c635a8740930f 0x159a4d9c06702ed 0x1dda4dac05100a6 0x9fc47882ab032e) (w 0xe6c1ed49b78ffa 0x13402785669373 0x26f639a86129377 0x8aa4dfc56f0ac1)) (q (w 0x8a24e0c1bd03e2 0x7fc11349c3805e 0x271e18f81ba938b 0x27262e782fb0c8d) (w 0x1e824e5c56f0c85 0x17ec27d49cd8552 0x181427d49cf8bfa 0x12c447549d18c06)))) (q (q (q (w 0x17d24e9c48311d7 0x173c32349d58856 0x86411349d78916 0x276e028822a93b3) (w 0x1924321827b0be9 0x277e11982e693bb 0xd224f0c4250815 0xfa41ec49e38582)) (q (w 0x279e138825293cb 0x3044f4c0bd0015 0x27b6299859e93d7 0x1b7a4f7c42f0c91) (w 0x12a446046df8e7a 0x27c627684f11183 0xfac27549f38c96 0x219e033886693eb))) (q (q (w 0x7ba4fbc31b0c8d 0x17124fcc38106fe 0xaac3f149fb8bf2 0x27fe1b1851a93fb) (w 0x2806033802b02f1 0x1e2a501c4ab06b5 0x10a41ad4a058616 0x282603583d6940f)) (q (w 0x1bba505c45906b5 0x9dc2fb497392e6 0x280a506c6230c52 0x112c3084a038952) (w 0x189c0f58542941f 0x8041154a118c46 0x191c10e85809427 0xf9c09b4a158c86))))))) (q (q (q (q (q (q (w 0x285e03583da826f 0xd3250cc3eb07a5 0x18da50dc34f04e6 0x1b32333c6670e82) (w 0x26061a980031302 0x287631f827b0bf1 0xa7a1f7c3ef06b5 0xef42764a1f8496)) (q (w 0xd642328a2189e2 0x92c17c4a2386aa 0x22fe45f81b2944b 0x289e277838309d9) (w 0xda2514c42b0c85 0x242427049f993f2 0x28ae0f281ba9213 0x2a516c42f0b85))) (q (q (w 0x240a517c04b004e 0xe6c1e949038bf6 0x28ce25686469463 0x28d631181eb0c4d) (w 0x17e232cc6590365 0x21142704a378856 0x57251dc15d1473 0x92c2e64a3d8156)) (q (w 0x290628b84fa947f 0x1a0a11fc23f0535 0x25cc1414a438e8a 0x25ce1fd823308e2) (w 0x190a522c8b305d1 0x23940b04a47843a 0xc4c1a04a498506 0x234e46983409497)))) (q (q (q (w 0x199e23686670dd9 0x1692376c4d11431 0x23bc2724a198a62 0xd2a527c43b149b) (w 0x290c3774a51833a 0x434239882b0ddf 0x294e2fe86249487 0x295622d845506b5)) (q (w 0x184c52bc5250b49 0x282a52dc2b514b3 0xfb41f74a0b88a6 0x9c413d82f287df) (w 0x297e42284e494bb 0x2382530c0f702b9 0x298e51e80ab088e 0xf5a532c49108e5))) (q (q (w 0x1382533c0530096 0x29ae2388a69915e 0x1bcc2d687050e49 0x197435f86e094db) (w 0x157a537c0030726 0x29ce1cb8a718aea 0x1ba253ac24b0b89 0x239414148d991b2)) (q (w 0x29de16a81ba91cb 0x1b9e373883b09c1 0x10e441dc8df02c1 0x29ee52f815c94f3) (w 0x2dc470c8e102b9 0x29fe1018a2494fb 0x2942540c509050d 0x1b5c1a94a838632))))) (q (q (q (q (w 0x2a1616081ba8daf 0x18da353c8490d4d 0x68c4634849914e 0x2a262ce8622950f) (w 0x2a2e2c2821b0acd 0x7ba374c7050dd1 0x1b2452540338066 0x1b2c35741ef8e0e)) (q (w 0x2a361ee83d28d5f 0x2a3e1eb802907a5 0x2a3a548c30b05cd 0x68c1a54a9387d6) (w 0x2a5e3578286952b 0x2a661e98a8f06d1 0x57254dc36907a9 0xefc2754a9d816e))) (q (q (w 0x1cf43664a9f8786 0x6ea366c3530e12 0x1bec3954aa18592 0x2a8e1a985d90daa) (w 0x2a9638088dd0871 0x18a2553c08b0535 0x2aa629c851d03ca 0x1712555c1c90a39)) (q (w 0xd4a556c5e10482 0xd9c29146d18da2 0x2ac61768250955f 0x2a62559c5310c45) (w 0x17743214ab5871e 0x4dc1cb8a98956f 0x12ac2414ab986b6 0x7a42a14abb8732)))) (q (q (q (w 0x2afe2e78634957b 0x2b062f082410b8d 0x137a561c10d08e5 0xd4a562c43b11de) (w 0x9c42fc46d58daa 0x1a622fcc5c30b9a 0x183245ec353117a 0x1cac2eb4ac78e6a)) (q (w 0x1bce38286f29593 0xa0a565c12f0911 0x1640aa4acd816e 0x10ce0508432959f) (w 0x1382568c4b10c85 0x12ec32141ef83de 0xbec1a44ad38bc6 0x13bc21484f095ab))) (q (q (w 0x2b6629285a095af 0x2a4fac4d113e9 0xf742724adb8112 0x2b7e4d8863495bb) (w 0xa62570c5310b3d 0x189a571c29b0056 0x20c4a24ae5858a 0x232e26a88ca928b)) (q (w 0x285a504c4d91411 0x180c51f4a1789b2 0x28762178a1c947f 0x287a559c5fd1565) (w 0x13544984a1f8c06 0x280626c8a009263 0x2a4a509c05f1425 0x13544264a9389a2)))))) (q (q (q (q (q (w 0x231626888c4909b 0x2aa2343c5fb0d0d 0x196c0014aa98bfa 0x197632e80028cb7) (w 0xa329c6530005 0x195c00146558caa 0x195e34581b28007 0x6ca345c68d0365)) (q (w 0x1b3c1a941b38d1e 0xd4e36983528d1b 0x1632347c71b0b19 0x1d1433d458d8e32) (w 0x19ce39b86728cf7 0x19f233ac7050ce9 0x1b2c33b467d8e0a 0x19fe365867e8cef))) (q (q (w 0x1632365c73d0e11 0x1cfc329458d8e7a 0x1a2e39f868a8ca7 0x1c2a346c73f0d19) (w 0x1cbc32a46cf8e5e 0x6ce39781b28cab 0xa368c72f0da1 0x1c741a940038e3a)) (q (w 0x1b4e37d86da86a7 0x1b5232dc6fb0cb5 0x1afc34c46d58df6 0x1a7e35f869e8d33) (w 0x21e232ec6bf0cb9 0x61453146bf83d2 0x1bee1ae83d28db7 0x1c162c181b512d5)))) (q (q (q (w 0xd02384c1031521 0xf0c2d1470b8602 0x14a429588be8e33 0x1a9632d86a48a57) (w 0x1c6e30888e30871 0x184a38ec3951531 0x3e454e472f9066 0x1cf62118a2c8e6f)) (q (w 0x1cfe2e284250b99 0xe8a3a2c57d0375 0x21e61ec83d3009e 0x11ca4b5c3110cbd) (w 0x12640818637116e 0x2442044a2d8616 0x2a4641a861294c7 0xfcc2e34ae7868a))) (q (q (w 0x4e2575c23115d3 0x16c0af4aed800e 0x213e118884e95df 0x11c256ac2a115a9) (w 0x248421c4af1916e 0xfec22580ab08e2 0x1c6e056871a95e7 0x11c253bc2cf14ed)) (q (w 0x2bc431a4af58dde 0x18c2578c30b0206 0x1d0c23685ad0a9e 0x141b483d88a9f) (w 0x2be61d18af7809e 0x16ac2384afb9532 0xd0257ec6350e12 0x223c1a54aff904a))))) (q (q (q (q (w 0x2c0e063889a9603 0x191a582c4250c8d 0x86c2c24b07864a 0x2c2e545855e9613) (w 0x1c6a586c0ad0871 0x2724308471b8556 0x1b8c36487310682 0x18143264b0f8dd6)) (q (w 0x15b436a87149623 0x14ba58ac2151627 0x16b2387c68b0e1e 0x16c4314b178a0e) (w 0x299c547800a90c7 0xd407544818902 0x1a144198a5a9633 0x2bc624c8af09637))) (q (q (w 0xd3258ec3270375 0x9cc0dd4b1f862e 0x2c8e2f48a149643 0x190a592c0f1090d) (w 0xe6c5854b278bd2 0x2ca60788a9c9617 0x2bf624c810315f9 0x2cae07c849908e1)) (q (w 0x11b2596c27b0c91 0x7842974a6d94da 0x1314263835a83c3 0x23e647c834e965f) (w 0x2774514c4291451 0x2cce0c783409663 0x6ea389c7130ad9 0xdec2cf4b35858e)))) (q (q (q (w 0xe142d04b3786fe 0x13dc2fc4b398b46 0x13dc2af45f98c02 0x184c13185d89677) (w 0x17942e245d98c1a 0x18340f08610967b 0x1b4437b84a683c3 0x15c41cc855e8da3)) (q (w 0x2cfe44984e08def 0x227c2704b418c6a 0x9c40dd4b438682 0x29464478a50968b) (w 0x2d1e291837f0a39 0xbda552caa509c1 0x5724d6c2f9135a 0xe244444b498d56))) (q (q (w 0x47417b4b4b8706 0x121c047840a969b 0x12ac1cc8abb169f 0x13ba55dc4cf06b2) (w 0x18043264b5187de 0x20e6300883896a7 0x159c2af81fb0b09 0x3b40a680ee96ab)) (q (w 0x14cc2d2414d8696 0x2d661398a2a96af 0x2d6e18f83230375 0x12ce25b84b306b5) (w 0x157c2b383c31611 0x6cc34d81f2896f 0xd22584c2090d37 0x224c31b4b5d858a)))))))) (q (q (q (q (q (q (q (w 0xc2c5b0c4e316bf 0x9ac12a4b638946 0x189a5b2c29f053a 0x17f43264b67887e) (w 0x2dae2b8855e96d3 0xd6a5b6c5370a35 0xd3a5b7c45f08ae 0xef440f4b7185ae)) (q (w 0x2d3c241481f8852 0x2dce1818340969f 0xd0a5bac11b0909 0xafc3124b778606) (w 0xe645384b798bd6 0x15dc191864894e3 0x17ac18f864696f7 0x2dfe096800a96fb))) (q (q (w 0x2e060c280ab149d 0xa7a4b7c96f0015 0xafc3134b838492 0x2e1e13d85f6970b) (w 0x15dc5c4c3330c91 0x2e3629e85a09717 0x17ac0dd4b8f8ade 0x22261f788889723)) (q (w 0x24225c9c2490015 0x8f40dd4b958606 0x17ec2f08b84972f 0x2e66054815c970b) (w 0xd6a58ec32b1639 0x122c5924b9b877a 0x2e7612582f4964b 0x2e7e2f082450b8d)))) (q (q (q (w 0x17125d0c57d0c89 0xd22531c5c314c6 0xe3c37d4ba3862e 0x2bf61858afc8df7) (w 0x22b421b86fb08d9 0xd645a746fb8dc6 0xd6a5d2cb0b096e 0xdf454c4ba78ae2)) (q (w 0x10844264ba987a6 0x2eb640f86429757 0xd825d7c395169d 0x197453786dd06a2) (w 0x11c400e804300ee 0x10e21c843708da 0x1a441a8c6df0725 0x16cc12e85da8dbf))) (q (q (w 0x15dc3224bb18b5a 0x2ec627a8bb09767 0x2ed621784251099 0xd6a586c4471619) (w 0x2c9c1ad4b239646 0xf7c36f4b2791d6 0x2e961cd8ba487bf 0x9c45dbc27b05e9)) (q (w 0x2eee2e7862a9773 0xd825dec4b3090d 0x2efe21c8437003a 0x174430685910c61) (w 0x10e1fd80428b23 0x2eaa5e0c04d07ad 0xd8c1e94bab8852 0x1d0c41985909787))))) (q (q (q (q (w 0x164626f86ff0e02 0x166630985990689 0x12025b5c39716d5 0xe6c4268487011e) (w 0x1cd639a84e08903 0x197a5e2c32d1149 0x18325e3c22d045e 0x164c2cb863112fa)) (q (w 0xa0a2c8c5d10b22 0x2dc0b0497d8b56 0x1bee1fd86fa9793 0x2a5e5c25910e9) (w 0x2b225e6c12d025e 0xee45034ac98daa 0x99c20b8ac8979f 0x105e2ef85c284cf))) (q (q (w 0x99e31b82670c61 0x2f46202812d0911 0x16924d7c3e5135d 0xd6c1f48bd38a76) (w 0x2d2c514835a97ab 0xeec3824bd78ade 0x14cc4ff47058b46 0x2f6612782f893ff)) (q (w 0x10a43dc87b0535 0x138437e86e3115a 0x8de35182368087 0x17632a866900b9) (w 0x1caa334c5370c45 0xd744bc4bdb8daa 0x2f761b383da92f3 0x2dd25efc3730d21)))) (q (q (q (w 0x2b1c2724b75880a 0x2f8613b81ba958f 0x27725f1c6e90e49 0x18a25f2c3590af6) (w 0x2f9e2fe853905b2 0x16025b6c36316d9 0xfec21c4be986b2 0x2fb61fd843697d7)) (q (w 0xbd25f7c5d111a5 0xfec53c4bf190e6 0x22c41744bf38156 0x2fde055816097eb) (w 0x2fe650584ab169d 0xd541be8b4b10f1 0x2ff62f5862697f7 0x23225ffc5eb0c8d))) (q (q (w 0x116627884ef08b2 0x191a600c0a91491 0x17943224c038bca 0xd6c1e1859e980b) (w 0x25ce0568972980f 0x282a604c57d14ed 0xb543144c0b87c6 0x303e25689f4981b)) (q (w 0x189c1a5842f170d 0x304e18a81ba9823 0x189460ac42b0bed 0x30662518b40982f) (w 0x11c260dcb3f0c61 0x17fc3144c1d8206 0x1f0c1928786983f 0x2e52610c4910926)))))) (q (q (q (q (q (w 0x8042b14b958922 0x30960fe82f69847 0x10641308075012d 0x11c40ed821101ae) (w 0xd041a181430282 0x1bf4364867f115a 0x1a4a03ac3010e0e 0x76c10883b10832)) (q (w 0x7ba04bc1430282 0x128c48440d78946 0xad43e041ef8626 0x9860ff82f88423) (w 0x18da20cc4f70acd 0x21245bb46938616 0x113c15a8b429093 0x267e190899e984f))) (q (q (w 0x30a608281090cb9 0x30ae157830d0681 0xd04616c2630c69 0x268c5bb4c2f861a) (w 0x22bc23749a38606 0x12f41ad446f89c6 0xab41a04c318982 0x9b417c42ad85fa)) (q (w 0x124c5354c3385ee 0x30de2878222986b 0x30e621584210b85 0xbda61dc20100ad) (w 0x13dc61c4c3d83fe 0x49405e8178987f 0x310e28782289883 0x1022622c06307b5)))) (q (q (q (w 0x9b43234c478842 0x30fe3008c3e9893 0x6ea26fc49109bd 0x23bc41f4c4b838e) (w 0x313601f8a6e907f 0x120a627c5a71481 0x24ba241c487011e 0x71c28e492f8156)) (q (w 0x10a4210848498a3 0x1ac1ec4c538c96 0x181a62bc64b18ab 0x11b262cc4f90b96) (w 0x10da457c4e1115e 0x176262dc4751242 0xb4c1a745d997b6 0x3176166834a97b7))) (q (q (w 0x93c17a4c5f864e 0x318e2fe88ec98c3 0x192c286837f1531 0x319e28c81d298cb) (w 0x74a634c02d019d 0x13dc5454c6b83d2 0x17842e24a8b9676 0x71c1114c6d848a)) (q (w 0x304e18b8c1298df 0x31c617b808d05e5 0x17d2639c0f902bd 0x121263ac5b7084a) (w 0xc4c3c24c7791d6 0x31ee034800a98f3 0xa1263ec3e907a5 0x173c15085ad12ea))))) (q (q (q (q (w 0x267263fc6230c52 0x146c2918525037a 0x320e0da894c9903 0x2e6a642c2a70eed) (w 0x2e6e24484870846 0x89c0e981b50409 0xedc1ec4c878452 0x6ea644ca17076f)) (q (w 0x7f44d64c8b8436 0x323e0e6829c991b 0x1612648c21b0b41 0xe242904c938786) (w 0xf5c1bd8b9a992b 0xe6c2b3437b87b6 0x19141e184c8992f 0x8cc2d84c998c8e))) (q (q (w 0xe3c2b485629937 0x327e1de83f0993b 0x2e1a650c2330501 0x87c02b4b878c7e) (w 0xa429140578436 0x24e43ab4029804e 0x102c2118486843f 0x240674ca39596)) (q (w 0xd944f24ca5800a 0x16941bf83d893cb 0x2c1463b4ca787d2 0x1472258c3570962) (w 0xfa41b44b058a62 0x13c425e81369953 0x15fc3244cab89da 0x32b61b188c88aff)))) (q (q (q (w 0xda25d3c955174d 0x9b412a4caf86fe 0x32ce1be83689963 0x193265ac53b0b3d) (w 0x2ac42b24cb78bfe 0x190c32283b904da 0x11f43264ab18aea 0x193423b864688fb)) (q (w 0x220423e856705da 0xd6c1c48a630c4a 0x17142e180911562 0x2ac62fd8c390bba) (w 0x6ec2bb83230c89 0x189c51a888104d6 0x17142e180911562 0x159a558c5fb0bba))) (q (q (w 0x94265cc5610776 0xe242a181b703fe 0x17ec2e285c30122 0x32f605b84389977) (w 0xe241ad8cbb1971 0x193265dc5fb1872 0x33062fd8cbf899e 0x6ec2bc81fb0ac9)) (q (w 0xd541cc846305b2 0x11f45aa456584d6 0x30e45588cc10aca 0x24465d86251102) (w 0x298c2fd85c50b86 0x13822b2c5fb1872 0x13545314b558946 0x15942fd8c3916a6))))))) (q (q (q (q (q (q (w 0x1bdc4aa835a8acb 0x17ec61c856514c6 0x32ee2b985608acb 0x14c0058029044d) (w 0x158410e856705ee 0x6ec0fd8cbb1422 0x189c4408a3504d6 0x170c2b285c50122)) (q (w 0x21bc3ac40298bf6 0x330605b8a489423 0xd5c2e1847d14c5 0x22040fd85670052) (w 0x28d4313826b0376 0x17142e180910aca 0x51c26540298bf6 0x88a23ec4eb09e2))) (q (q (w 0x11145354565932e 0x89c5178222932f 0x330e1fd8a6a945f 0x6ea4d9c4d91365) (w 0x31c45174cc583ea 0x33260fa8cc785ee 0x1924322842f0be9 0x2f409181789997)) (q (w 0xfec2e88af0999b 0x1cd639a861095e3 0x333e17c821905e9 0xbca668c4f70a45) (w 0x7941114cd384e6 0x148a66bc1bb19ab 0xfec4cb4cd986ba 0x336e1918962932f)))) (q (q (q (w 0x17d266ec4230811 0x15f464149ef93de 0x33862bb856099bf 0x276417b4ce383f2) (w 0x339e0dd8ce583ea 0x17ca669c26b19a5 0x124c3cd49ef93de 0xaf40dd4ce98922)) (q (w 0xaec0dd4ceb858e 0x1e64227876a99db 0x1fc4227877499df 0x33ce1f785a499e3) (w 0x33d63e484930f11 0x5e267bc56f0b41 0x12443e14cf980ca 0x33f62488a6a99f7))) (q (q (w 0xbd267fc97b0375 0x33b2680c97b04a6 0x128c3f94ced8582 0x132a674cce90f1a) (w 0x1912510c4ed1442 0x1b9c5f54d038bba 0x3b44c780e48dcf 0x16061e18580931f)) (q (w 0x159a682c1e50451 0x180462c4d0783fe 0x2ba62e78ae898b3 0x28ae18a8a2b069d) (w 0x34261aa83570995 0x289a4abcce912ad 0x28ac1114a279a12 0x7fc66a4a2b862e))))) (q (q (q (q (w 0x343616a834e9a17 0x171c0ff860109f1 0x31840478c710b96 0x19142c086469a1f) (w 0x88c0ff89668b03 0x344e23c8cdc9a23 0x73c1144d158b96 0x346601582289a2f)) (q (w 0x347656d8d1b804a 0x347e325829d0532 0xef446488eb0991 0x3322690c42f165e) (w 0x7343d34d23843a 0x7e465d4d258b16 0x189c1c48abc9a4f 0x2af43144d298c4a))) (q (q (w 0x34a42fb842b06ae 0x8a402682048bef 0x7940da8cd5157b 0x34b618d83489a57) (w 0xd5c697c3ef16ad 0x15bc59689ca9a63 0x19146908648965b 0x34ce29885a09a43)) (q (w 0x34d62f5831f0c89 0x307a69bc3ef09d5 0x16743214d398592 0x34f60a381a69a77) (w 0x1e8a69fc3310c8d 0xdf441c4d418922 0x14e428e4d438712 0x1c6e225871a9a8b)))) (q (q (q (w 0x31aa6a3c48b0c91 0x3526003808b0536 0xf5a6a5c0530275 0x23244fa4d4d8736) (w 0x1f4c22587709a9f 0x354e58e834c9aa3 0x1dda60fc2c5183d 0x1ff26aac4450896)) (q (w 0x355e6aa8781088e 0xa626acc2c1069d 0xcb41a44d5b84e2 0x88a6afc1bb1abb) (w 0x22412a404d809a 0x6ea6b0c29d0532 0x11143f14d638386 0xe1c01a4d658bfe))) (q (q (w 0x13602682289acf 0x35a61aa8a551145 0x259c312842b174d 0x2f8c2d94ba78c52) (w 0x8a25f1c3fb17d6 0xe8c4104d6b83d2 0x14f44b34d6d86aa 0x2e660be8b989adf)) (q (w 0x13e24a4c05f1291 0x7f456d4d719896 0x1b826b9c2f505ee 0x21bc3a946e18d3e) (w 0x35d60ff8a5c90df 0x14ec2f6c5ed06b5 0x35e625788529aef 0x54c0ab804700b1)))))) (q (q (q (q (q (w 0x54e2f7835a808f 0x15141c4838d01dd 0xd541ac846282af 0x35f665283a31af7) (w 0x2de25c3c42f170d 0x17f45b64b798bfe 0x21be437875896db 0x319a62fc19d18bd)) (q (w 0x18146314c67805e 0x2b062ff8ac098c7 0x3102568c5e315a1 0x13543264c4189ae) (w 0x36061f48cb49aff 0x2fea572c5ff15c9 0x13542404bfb8706 0x2e062238b808903))) (q (q (w 0x35ba0f7c18d03dd 0x134455c4d6f836a 0x1c761aa871c9573 0xdea644c4d91911) (w 0x114c5fc437b89aa 0x33400380d097f3 0x34626a8a30819b 0x343a518c5fb18d9)) (q (w 0x246464c6d849e 0x1c7626a871c991b 0x2e92613c18f184d 0x1ac6444ba589aa) (w 0x2fe62678bf89913 0xe8a03ac10300e9 0x27ea687c05308f6 0x72c5b249fb8e7e)))) (q (q (q (w 0x14003813096cb 0x361601581769b07 0x6ea6c3c48b0909 0x40c6614d899ad6) (w 0x145764d8b8926 0x36361cd837a95db 0x31aa6c7c9610691 0xd226c8c02f0a22)) (q (w 0x365615d8d938652 0x1546cbc21b0409 0x1346cb4d998aba 0xaec1a44d978446) (w 0x34da6cec1bb1b37 0x32a450b4d9f9a12 0xcac6764ca99412 0x320a6d0c34f069a))) (q (q (w 0x368e10e8219119a 0x36960e681c31299 0xa7414b86031961 0x69a658c007004a) (w 0x2a82070cae501c2 0x7346944ae5857e 0x7e40dd4da78bfe 0x36ae02a86509b53)) (q (w 0xf5c1ae838f18b5 0x36be0288a2e9b5b 0x2d1e28e8b470a8d 0x288c2778a0709e1) (w 0x36c6249875a9447 0x12026d9c4d70c99 0x30c0b94db587ba 0x36e613d86249b6f))))) (q (q (q (q (w 0x323a4ccc0691331 0xc2c35e4c8f8c0a 0x158465c85849b77 0x72c06482969b7b) (w 0x141cf86509b7f 0x370e5f587e69b83 0xbb414b4dc58ff6 0x372604381329b8f)) (q (w 0x18d26e5c1f90445 0x121a45bcb2b116e 0xfac0d34dcd899e 0x374608c800a9b9f) (w 0x374e2d183c70abd 0x16826eac08705e9 0x27bc5d04dd78ab6 0x12645794dd98afa))) (q (q (w 0xd3418b8cec95e7 0x254c0dd4ced869e 0x205c2e8881292a7 0x1a44e183da9bb7) (w 0x37762e887c09387 0x4ca6efc2d50691 0x378663882f700a6 0x2ea26f1c0ab17d5)) (q (w 0x270a6f2c4d109d2 0x1a45ee49c38c96 0x379e0ff8cc697bb 0x19726f4c4d50911) (w 0x171a6f5c0f501e6 0x19bc05d4ded8c06 0x2afc31340bb8ca6 0x19be12582f28ca7)))) (q (q (q (w 0x2faa55fcbc70dad 0x2fa42fa4bc78896 0x9dc2fac5811996 0xbe402589d897d3) (w 0x37c60e5822a9bdf 0xa626f7cdef05e5 0xfcc6c34df3839a 0x11c457486349b0f)) (q (w 0x138444986bc95d3 0x37de0968a2e9beb 0x37e626a839b1531 0x14e45298c150c51) (w 0x31ba60ac2d50bfa 0x139c3154dfb83fe 0x2b44ce44e7970e 0x294a4cec2ab0896))) (q (q (w 0x8cc1414b8785aa 0x335e6698cd69bfb 0x29d26ffc31f05e9 0x291c3234bb7976e) (w 0x38060e1829c948f 0x31c2701c64b058e 0x3dc3c64e0583ea 0x38260af886b1c0f)) (q (w 0x382e3e6858b0f95 0x321a5e2cbc50691 0x1c67b81a700d6 0x18ac2748b6f0012) (w 0x16842d2863d0af6 0xcbc18d85ff0bfa 0x2f141a4853d1a1a 0x38363918684990f))))))))) (q (q (q (q (q (q (q (q (w 0x321c312863d0b41 0x321e5e283490a7a 0x383e2fd85dd0c49 0x168431e8b6f0c55) (w 0xcbc0d385a507ca 0x2f1429e83491a1a 0x5e463483da9c23 0x1364005813900ce)) (q (w 0x1403086509c27 0x5e2709c4d91c26 0xe8c02983c71afa 0x28ba6bec4d91c26) (w 0x35f44988485040a 0x18ac65b84630842 0x168431e8641170e 0x13642d283e507d2))) (q (q (w 0x33dc197832d0636 0x34347088197190e 0x24c65e283490a7a 0x18aa5c3c10d1c0d) (w 0x16842d2863d09d2 0x2f1429e8d0d1262 0x24c660484e98692 0x13a25e2c31b05e5)) (q (w 0xc6c3224c0994ee 0x35f60e9804c990f 0x381e0de81f10445 0x13a42d0861d1741) (w 0x13a64988c09065a 0x89a498c18b0e9d 0x140138c09840a 0x40c08687849c23)))) (q (q (q (w 0x385607c87889c27 0x385e3b880ab0f3d 0x386605b80ab0edd 0xa1270dc1850eb9) (w 0x91459e4e1d816e 0x33860fd8ce09c3f 0x2a720fdc1fb0cdd 0x60c1a04e21904a)) (q (w 0x1040f94e23854e 0x3032712c2e505ce 0x10ac2f84e278a72 0x17c61fd8c9a8857) (w 0x18d427085cf16cd 0x326e2608a5496cf 0x22de1898499116d 0x246a6f6c24b1bd9))) (q (q (w 0x6644484e298c02 0x2fd65fa84729123 0x25026a6c4d51a99 0x7141144941839a) (w 0x134c0cd81749c57 0x38be15a8b329c5b 0x5d24b5c30d12d5 0x8746634e319176)) (q (w 0x127c24d86d69c67 0x744062829c9c6b 0x38de2d38d6083a3 0xbd2557c1cf155d) (w 0x6c0e04e398486 0x14746b58b469c77 0x37be0fe8dee9c7b 0x38d271fc063044d))))) (q (q (q (q (w 0x1a41144e418cba 0x1a40e582289c87 0x2a3e1cd8a8e9c8b 0xf5a723cc2902bd) (w 0xe6c5494e49873a 0x392e2988a529527 0x13dc6a2c1c71a89 0x6ce0d987129c9b)) (q (w 0x1c4e699821b12cd 0x158a727c71d17a9 0x394e2b88e51872e 0x5c605e811302e1) (w 0x39562e6873f0811 0x11ca72bc1bd050d 0x6ea2a8c6370aa2 0x247c5744e599436))) (q (q (w 0x16c1144ae98e86 0x12bc0d088529cb7 0x2af655e8c6e90a7 0x27ca72ec3e30e39) (w 0x2eba4f9c1a314aa 0x12ae26783590956 0x2ebe17488b302c5 0x397e2f082cf0c4d)) (q (w 0x3906059844d1c81 0xd21f1c3e314a9 0xdc44c04e61871a 0xe420f806f002a) (w 0x138427186350762 0x50c0a0815f02ba 0x19f433187030e82 0x128c17386bb0d6a)))) (q (q (q (w 0x2d2201cc30b01ee 0xd22037c10d0922 0x33da731c26d04d6 0x2ce45974e658a6a) (w 0x148a733c57d0c92 0x1692734c22907a2 0x26421c3c38d070e 0x9e407480e50046)) (q (w 0xfbc2d14e6b84e6 0x39be59c88ea9cdb 0x13aa738c02718d5 0x124c60e4e73826e) (w 0x39de2aa85ae9ceb 0x89a2edc4130bb5 0x39ee4358e7980b6 0x121273ecb6f0c51))) (q (q (w 0x14ec6794e7f899e 0x2d4422984ec9d03 0x5c44338e3088a7 0x272a0b8c4d900d6) (w 0x177432348678b9e 0x1b0435a89de9c63 0x3a1631d86229d07 0x327e4108c9f07ad)) (q (w 0x277a54ac2cd1529 0x277a743c7070cca 0xf0c1ad4e898d6e 0x21aa745c5a312aa) (w 0x84c4c14e8d8d12 0x225626888949d1f 0x13c2748c4910c69 0x130409b8e939416)))))) (q (q (q (q (q (w 0x130450544bd897a 0x13d2260c4ef09e2 0x17a44d74e958d96 0x16bc2ed85b29d2f) (w 0x1b2c2edc72d09ea 0x2ac2396c6570cbe 0x2441284ab189ee 0x3a6e2f186469d33)) (q (w 0x168a2edc70d0bb5 0x10a4745470d8ade 0x3a7621f84ea9d17 0x34562e5808f1a29) (w 0x13b274fc3eb0b49 0x4345744ea19192 0x235e08688d70922 0x2ab2751c1f90ac5))) (q (q (w 0x13468e4aad8bfe 0x34760e68c8f0532 0x1912752c3cd0451 0x347a753c27704e6) (w 0x8141114d1f809a 0x2ce46904ea9809a 0x2fc0054eab8b46 0x18140f58aaa9d5b)) (q (w 0x9b413982989557 0x3ac610981b29d5f 0x3582759c53f06b5 0x2e9c2d04eb58386) (w 0x1e5c2e8879a974f 0x21a440588009d6f 0x3ae615487869017 0x8ea75dc3fb1335)))) (q (q (q (w 0x12443f846a58d4a 0x18bc3084ebd9036 0x259a317c7310682 0xfec2d84ebf83ea) (w 0x3b0e0e58d1e9d83 0x21625a6c1fd1699 0x1a411548598c96 0x195433c81109d8b)) (q (w 0x195628589668223 0x2d9a33cc58b101d 0x1bf434187430c96 0x6f41144b679046) (w 0x1ec3524ec780b6 0x1a9629e85a480f7 0x1d5268bc0691a2d 0x12443ad4ec9816e))) (q (q (w 0x3b360f680ea9d97 0x2dc472c8e51539 0x3b4605b87869d9f 0x2e9a2bcc5790ac5) (w 0x23c6234ed38a7a 0x3b5e3718cbc9dab 0x1fca76cc21d1a65 0x8f419d4edb89aa)) (q (w 0x395e3308e569dbb 0x2f2276fc5870fd9 0x11143b34ee180b6 0x1382772c4e11dc7) (w 0x3e451d4ee7888a 0x3ba63258ed29477 0x1d92775c5390a41 0xe242314eed848a))))) (q (q (q (q (w 0x3bbe31386250852 0x1dba778c4910dcd 0x1dca108c9a10422 0x1db24fec9a113fa) (w 0x1d3a779ce19015a 0x192c5714ef5888e 0x17ac168862695c7 0x298a77cc64b1def)) (q (w 0x15d47284efb8bba 0x394626c87528aeb 0x3bf639b84931471 0x192277fc5a30fd9) (w 0x3c06597835b0af6 0x1d9a1e2c3c50b45 0xd745f64f038552 0x192c675829a9e0b))) (q (q (w 0x28ee2498a3a99d7 0x1d9c783c2a90ea9 0x19e633c88069e13 0x1ec2765cecb0ed1) (w 0xc4c40b4d419a82 0x12c0994f0b8f2a 0x1e5407c87ec9e1b 0x128424e86d69e1f)) (q (w 0x3c463448c72893b 0x3582675cb9719d5 0x14c431441c98392 0x3c5605b87b69e27) (w 0x18c431a83af1629 0x18d654b86ea875f 0x2a5e00280070265 0x2c5600280070275)))) (q (q (q (w 0x1eca78bc10d0ead 0x14f43144f19821a 0xccc263857e9e37 0x15dc1998d02898f) (w 0x3c762b78d348aff 0x192c14d80bf1ca9 0x135426c87a29e3f 0x3c8e0c687509e43)) (q (w 0x3c6a792c0c51d59 0x189a78dc64b05b2 0x1d7a793c2d10bc2 0x11143094f298b16) (w 0x3ae43cc4f2b8552 0x2d0e2228b429d73 0x16ca796c57115c1 0x259a797c23307f6))) (q (q (w 0x1faa798c5a1043a 0x1d92799c8110922 0x2444404f359c1e 0x220632585c30b8a) (w 0x192c2e18e990b89 0x1ac635882b89d33 0x336279bc5e10c49 0x124c3c54cd9837a)) (q (w 0x2b862bd8ae09e73 0x115c5b789af1e59 0x42c1c884749e5b 0x3cee1968dd88723) (w 0x1bd247ac8f5069d 0x1aac6394f119e22 0x6043a84f3d8926 0x6e419485809e7f))))))) (q (q (q (q (q (q (w 0x9b413d85c49e83 0x3cfc3a94f438c96 0x1f5443587b09e7f 0x317618a8c5c9e8b) (w 0x298247ac8f50699 0x31740dd4f478302 0xa6c5718eac98bb 0xf942d14ae38c96)) (q (w 0x3bf60c08efc9e93 0x3d2e0dc85e50b01 0x4ca7a6cc5f0375 0x191a483c2f5120e) (w 0x3d462f58f4f9dde 0x3d4e3be818f0fbd 0x1daa7aac1850e9d 0x1e127abc1850302))) (q (q (w 0x3d5e7ab876d0316 0x3d663f8810d0fa5 0x2ff27adc44f0fa5 0x36c43a84f5d857e) (w 0x24c649887509b63 0x106620c821b1675 0x2cee3c1844f1035 0x1d4a7adcf5b0ee1)) (q (w 0x12443b44f559eaa 0x3d8622387829ebf 0x1d827b1cdcf0b45 0x15042314f299e52) (w 0x150670789031872 0x20aa707c1b91e75 0x3d965f58f3b91be 0x10a4ddc9bb1b81)))) (q (q (q (w 0x1fa440488050922 0x3d167a287f29ecf 0x3da63ea810d0fe5 0x3c5e0ae8f170eb5) (w 0x1e62288c5110b49 0x3dae3e9881b0072 0x3db640785871029 0x7260db86050391)) (q (w 0x34a25d9c32d1765 0x27bc5d94f6f8bba 0x1f1a4f7c32d0aee 0x14d44b34bb399ea) (w 0x3e43e34f71836a 0x2fc11f4f738f12 0x3dd61858df4847f 0x35862ff85f71ac1))) (q (q (w 0x3dae3cc81811ed5 0x3dde530882b0f19 0x23ca7bcc4470ef9 0x111c3b84f7b822a) (w 0x3dfe223876a9efb 0x1fc27c0c53708c5 0xcac1a64f8395fa 0x343e1dc8d0e9f0b)) (q (w 0x3bca713c5fd1c4d 0x13544dc4ef384fe 0x315626c8c549373 0x3932448c4d31121) (w 0x13a47074e4d8bfa 0x27be0dc89ee9c1f 0x3752658c0271961 0x6dc60a4dd58112))))) (q (q (q (q (w 0x2ede11e8bb6982b 0x3762735c1b71cd5 0xd5c7404dd98372 0x3dbe2fd8f6e9d03) (w 0x12f201cc1810071 0x13a477444bd89a2 0x13dc30085c29dd3 0x29d63018a749f0f)) (q (w 0x2eda5cfc5fb173d 0x181468e4bb78c06 0x35260488d489a3b 0x35a51dc1811475) (w 0x60479e40d7831a 0x399e1998e668303 0x1df440a8ddb141d 0xbcc145864c9bb7))) (q (q (w 0x3cf60818c348517 0x3e2626483bd0b45 0x19247c5c645085e 0x1bd433282e69f1b) (w 0x3e4610682e49f1f 0x153e48f87210a9d 0x1d3a7c9c44b0e9d 0x2bcc3bc4f958156)) (q (w 0x25443f488090f22 0x3e4e7c9876695e7 0x203a7cbc0ab14c1 0x40c3cd4f998b0e) (w 0x1eac0be87949f37 0x3e7e52a84f09f3b 0x3e863a7817d0ea1 0x2d46276845516a1)))) (q (q (q (w 0x1fa27d1c21d1b79 0x13ba7d2c7910206 0x18144054fa7895a 0x16244034fa98c9a) (w 0x24327d6c8151f57 0x7345a34faf8386 0x7fc4a94b478c0a 0x3d9e2c48f6692a7)) (q (w 0x205c3ca8dbb0f9d 0x1bfc3a18f671026 0x1fd27b3c95709c2 0x1f227d8c7f90b12) (w 0x11147b34fb3888a 0x2bc6578878e9ecf 0x1ffc3fd87e70f92 0xc11b4f679ece))) (q (q (w 0x3ed62258778846f 0x1e0a7dbc81d0ec5 0x1dfe3b5877f1b76 0x2e944028af30f4d) (w 0x32a579c4fb0b12 0x2c447db4fb98112 0x3d9e5d28f669f77 0x20227dec2c30691)) (q (w 0x1ea27dfc8110b16 0x3e540b04d259a4a 0x3e56308873b0d12 0x2016406858b1009) (w 0x20147df85d11f29 0x16c03586791a4a 0x86c2b98223044e 0xa8415d894d0376)))))) (q (q (q (q (q (w 0x355c4f1817b0692 0x20365888fbb1f7a 0x253c11181691b8d 0x69c1a38c130386) (w 0xa5a6e3c80d0632 0x88c02682ed1e4a 0x371c1a38c130386 0x15746544dc7901a)) (q (w 0x3ada6dfcdbf11ee 0x3e5631b86330946 0x398c4b68dbf034d 0x269c4a6821d0672) (w 0x3eec40683471b8e 0x16741f480329b7f 0x27e46e9855d07a6 0x88c0268cb1040a))) (q (q (w 0xcac0dd81c3129e 0x2c4427d8dbf064e 0x3eec40683471b8e 0xa5c6588eac8067) (w 0x19426dfc229009a 0x101a756c2270aba 0x1694049854506ae 0x159c1cd83c7026a)) (q (w 0x18c00584fb017e 0x36fc0e58ead0442 0x87419c827912da 0xd26dfcb11129a) (w 0x398c6df4387870e 0x269c4a6821d0672 0x2c440198197033a 0x3eec40683471b8e)))) (q (q (q (w 0x6ec0fa828a8067 0xa2e4f183491b36 0x27e43768dcf0e09 0x14fc17682971a36) (w 0x3ebc0e189670446 0xd1c18b8c131622 0x66c0d181a10516 0x250c147864c8517)) (q (w 0x278c1a48d9b0376 0x1692147cfbb0066 0x1bb46e7880d995e 0x88c114855d1962) (w 0xd5c4aa8d9e9287 0x169435f854501a2 0x8744b689431b9e 0xd1c58889a7129a))) (q (q (w 0x68c0cd828b051e 0xce7dd80330342 0x24c47b3428b99da 0x3eb42a484fb1f62) (w 0x3cfc3ae428f9016 0x864466828e868f 0xd341a783390586 0xcc1458da11436)) (q (w 0x23360318dc0851f 0x3ba4a1c5890ec5 0x2fca4fcc4f11ace 0x1ac3d587ed1f3a) (w 0x2e94409877d00b6 0x13ec405858913b2 0x3544225877e9027 0x20cc2c48dda8eff))))) (q (q (q (q (w 0x13b4245877f0e8e 0x2bca3bfc813087e 0x200c40589d900d6 0xcac7d683390efe) (w 0x286c145828f150a 0xd3c16182a1069a 0x3962145cb110066 0x368c1a6428f9ab2)) (q (w 0x23fc019828b051e 0x1e447cb87a68067 0x1ffa145c7cb0ef2 0x161c3b0428f888a) (w 0x204e24884e08eff 0x3aa22b2c04d0ac9 0x162c3c94af383d2 0x162c3f54ba58f22))) (q (q (w 0x5f43c74cb18fd2 0x89c0f882e899db 0x367e0db8eb49acf 0x2022195c32b0691) (w 0xb9a6d0c8170b12 0x36fe1858da381ee 0x254a6ddc4991b75 0xcc40589ef1f5e)) (q (w 0x278c66f8d9c92a7 0x367447f89529b3b 0x1d4a4a9c0330636 0x16243e54d9d9f42) (w 0x7c41724dc18f9e 0x70c7544dc785f6 0x3966245884c9bb7 0x11143fc4eb587e6)))) (q (q (q (w 0x3ecc3e94f67902a 0x3e7624987f09f2f 0x3e867098b870f45 0x253c6ed856f1ba5) (w 0x365447f81bb09f6 0xcc4a98fb719be 0x253e197834c8067 0x132019cb110065)) (q (w 0x140439749538386 0x1f7a6edc6850e5f 0x27ea7d7c7db0b12 0x180c53f84f9176e) (w 0x80471f4bb78496 0x3ef62c487a69f77 0x3a427e0c39b0905 0x120a59fc491167e))) (q (q (w 0x121a25bc39b096e 0x15453a8e550c7e 0x29fc17a82f909f2 0x29fe019875894eb) (w 0x29d27e1c4930dcd 0x29d600486030496 0x121c1f9848b1549 0x62c3b94aa58912)) (q (w 0x4540bb878b0186 0x1daa0c5c04b02f6 0x1b7a7e2c1150186 0x104e23984710826) (w 0x3f1e0ff824905f1 0x22b41ec86fd15b9 0x2b7662d847506ba 0x166262dc651071e)))))))) (q (q (q (q (q (q (q (w 0x1c1c38086c91066 0x166c2cb8ae68b33 0x1f5a2ccc59909ca 0x12e42424ae79e72) (w 0x1f6c0c387a69e73 0x3f2e192896e9f93 0x2646074899101c9 0x1b6a6b3c6651acd)) (q (w 0x24527e6ca3d1bb6 0x10142e640c7818e 0x2eda7e7c603049a 0x124c5d24a7594ea) (w 0x36de0c88db6976f 0x3b727e8c9490ea5 0x26fc17c82f71976 0x162c3ee42038406))) (q (q (w 0x3e44cb4cbb8fb6 0x80c4028ba50926 0x80e53a84fb0066 0x11b41ae838f1889) (w 0x1bf437188ad17da 0x2d324cbc3fb09c2 0x265c2488fbf064a 0x26ec53a8805088a)) (q (w 0x13ec7e88fb70406 0x26ec658420394ea 0x80e53a84fb0406 0x2f024ddc1a901cd) (w 0x3f1c0054a7580aa 0x16b428388009783 0x1b8c38f854f17da 0xfec27086fd0dfe)))) (q (q (q (w 0x3efc40284910ba2 0x38bc05d4801888a 0x3f400e896f05f6 0x29ac5f6810101f2) (w 0x1b9c1fd86c90dc6 0x20145d287070dfa 0x32ec5db827f09c2 0x3f2c01982031782)) (q (w 0x11141018bc11002 0x1dea05dc75b11fe 0x1de207ec7a91b6e 0x3f42c587a71b6e) (w 0x20ac27283dd14b6 0x1b8c34486fd0e62 0x3f62228beb0dd6 0x4340318a6f15b9))) (q (q (w 0x162c3d480b5015e 0x18c62d4037806e 0x243c01b87a7021a 0x123c5d280fd014a) (w 0x20144cb83fb0926 0xde2228e0b1976 0x29ec41983dd14b5 0x20ac08680fd8d0a)) (q (w 0x2ec01980368203 0xd6a01bcfbb1f6e 0x162c3bd42039252 0xde47f803695bb) (w 0x17445dbc303167d 0xeec2d14db79012 0xd7476ec87907a6 0x1bf427283dd17da))))) (q (q (q (q (w 0x21ac342882311ba 0x3f2e0868c5b00b6 0x3edc2c580c70f52 0xdc0058e0b088a) (w 0x1e9a7e8c0bb07f6 0xfec7e880c71f96 0xdc70588050016 0x3f2e05d84451f6e)) (q (w 0x20cc5f685010c19 0x138437e87010dc6 0x1f443ea85d10922 0x16b27e8c4450f96) (w 0x1bf4086871f1312 0x2a327e9c4e114d6 0x1bf423a84e5071e 0x21ac3418823123e))) (q (q (w 0x35040868c5b00b6 0xfec1ae85071fa6 0x43402d8c5a951b 0x13842488d411e8a) (w 0x1bac37186890dfa 0x2c0638a8d17da 0xfec01b8fd1088a 0x36dc3ed4f458176)) (q (w 0xcc7e884451e8a 0xeac6264db78176 0x2d44358ac30c6e 0x1a2445687431056) (w 0x1c1c37e86ff0f5a 0x124418184e1018e 0x3f446db87e11032 0x1524222800b00da)))) (q (q (q (w 0xcc05d80371f96 0x70c6e98228989b 0x3d1659681bb1b6f 0x1f441fd88af0916) (w 0x13ec2b7855f071e 0x3d162b78f449fa7 0x31c4568ac30f59 0x138445786fd07f6)) (q (w 0x2c7e98f450916 0x337c2b7855f071e 0x2ec2228fcb189a 0xde27d8fb7006e) (w 0xda05dc2b51f99 0x70c111403791fe 0x3d162b98c82989b 0x25ba01bc0370eb5))) (q (q (w 0xe84651496f984a 0xbe21d0cfc71782 0x1544a98ce5172e 0x2e5e0048ca3009e) (w 0x7d414b81c312d9 0x22c5f782f90542 0x121400588050492 0x25bc17d8fb714fe)) (q (w 0x17444024a7f806e 0xbec53f848b1682 0xdc5cb8fbf12de 0x3efa1d0c0370742) (w 0x2e5e4028a7f9bea 0x157a1d0c4450741 0x39ba612c56f0736 0x14fc2d24e6f8c82)))))) (q (q (q (q (q (w 0x2f94200835b135e 0x254c0058e6f090a 0x337c4b7831f0376 0xe867db80370742) (w 0x121c2b4848b1835 0x174465d839b0abe 0x35943264c1b8fca 0x306e27d87e11836)) (q (w 0x16941c6838901d5 0x1004042835b135e 0xe541ce800b0116 0x3f1e2c5877b1acb) (w 0x121c7e38d650ef1 0x122c15082b5090a 0x382c1818b9717de 0xf4a5cbcfbf100a))) (q (q (w 0x121c21189af101a 0x306c5cb839b0912 0x2a9e0488aa6972f 0x3edc01b83a1172d) (w 0x31225cbc4450066 0x2cb463a427184e2 0x391c36e4c1b9396 0x31261ec8bbf00b6)) (q (w 0x741ae87cb0f4e 0x31d61f98439086e 0x6ec19881a91cd5 0x8143238297189a) (w 0x173c11882a10ef6 0x16cc30980ab073a 0x141c28087a90b5a 0x359605283f30b16)))) (q (q (q (w 0xd6c4d7836b1891 0x1e9c1ce800b0802 0xd7400e89151aca 0x20cc21c8437014a) (w 0x1c0434486e30e3e 0xfcc24387070dfa 0x1b4200ece0b090a 0x106c344815f01ee)) (q (w 0xf642d6873b00b6 0x10dc1ae85071aca 0xfcc31684670872 0x31262c587a91c16) (w 0xe061be838101d5 0xe1e4aa838701d5 0x359615082b50ef6 0x3124280871f12ed))) (q (q (w 0xdac6b28b0f086e 0x2140638c4d06b6 0x2c102808b0802 0xfcc243858b073a) (w 0x7824bbccbb090a 0x1a3438888330836 0x31d436c86d30d0a 0x1de20f0c3f3177e)) (q (w 0x2c3c15082b5070e 0x31341ad836b03c2 0x22c2008085018e 0x25dc1ce800b040a) (w 0x138427283dd075a 0x136c65d8805003a 0x121c24284450b1e 0xcc2428be51836))))) (q (q (q (q (w 0x2e5c3268cdf0742 0x349200ec0371f6e 0x2540a080f7122a 0xa4c14a81bb04fa) (w 0x2ce431d8d970386 0xc041a082a111d6 0x32ec7058ba51cde 0x19fc36484b90c9a)) (q (w 0x309424584e10e0e 0x2e5c66f8445003a 0x3edc01984fb0742 0xf4a00ec8ff006e) (w 0x20046584037935e 0x1f94251878a810b 0x31e0048dae812b 0x2e942e889391831))) (q (q (w 0x20147df8e0b1976 0x2f34063800b0236 0x740198085088a 0x5061fd8cfc810b) (w 0xbec2398f950fe5 0x1584638838f0ad2 0x22b43a181ff0ace 0x33a427086fd0dfe)) (q (w 0x26d4078800b0232 0x74042844509f6 0x13ec00e89b516fe 0x26d400e41e1810a) (w 0x21d2149c08509f6 0x1c2434981db0426 0x1e5c5ca8c2b1496 0x19943a187e11032)))) (q (q (q (w 0x1c1c37f83fb0d92 0xe1e67484e114d6 0x5063f081410fc9 0xacc1d0c20910e9) (w 0x19941a082e705d2 0x37d42ea87070d92 0xc0c2488b3f09c2 0x3a34375467f972a)) (q (w 0x2a3462d843700b6 0x202440c87b107f6 0xe1c08981410cfe 0x50603680f11fa2) (w 0xe1e1108ead1b49 0xba430682090a55 0x1b24332883316ee 0x15a4319874b0e8e))) (q (q (w 0x126c14b83870ac2 0x2d0415082af093e 0x1f1c2e8830311a6 0x1f5c3f487ef0fe6) (w 0x13ec078827f0282 0x21c0468fb7010a 0xcc0f082930016 0x3dd20a0c445003a)) (q (w 0x1f843f2878b012a 0xc4c60c42938f8a 0x24e472c8b40870f 0xba21c3c3870f12) (w 0xe433288750412 0x1eb43e887070566 0xc4c5aa81ef01ae 0xe1c75b85d50ba2))))))) (q (q (q (q (q (q (w 0x138442582e88073 0x21342b3848b03e2 0xe43ea89390736 0x23c092811b0526) (w 0x26d4078800b00da 0x7840a0844509f6 0x74019827f010a 0x2e9424989968073)) (q (w 0x2c08e8cb1100a 0x26d40054085803a 0x21627d801d010a 0x2e940a0c4931985) (w 0x3e320f0ccb1100a 0x13ec2b789bf05de 0x136c042811903c2 0xe400e80f11f6e))) (q (q (w 0x21600e8bcd088a 0x21400e8daf0271 0x194209cc01d1176 0x352c09d81e18096) (w 0x4e6042801d0272 0x20147058d8b1749 0x4e422281131962 0x3b7209cc085003a)) (q (w 0x162c3d4413b901a 0x1a2443581ef8f4e 0x4ec1ee84e50e0e 0x382c1fd8c5b00b6) (w 0x11140788cb1100a 0x3edc00e80850272 0x15bc6db894c8273 0x3edc01c84fb0272)))) (q (q (q (w 0x4ee02981e08273 0x88c1138aef1a49 0x78627087070d12 0x1692149c38106d1) (w 0x55e15e81a902ae 0x2ee2c580bb0ef5 0x2ec3bc8b1b0515 0x6ec04084db02ae)) (q (w 0x3c40198cbb0236 0xe466f8205189a 0x4940f78fb7010a 0x4e400e813b0016) (w 0x2ec1e382268177 0x4940f0848b0906 0x337c09d800b040a 0x2147db801d01e2))) (q (q (w 0x2ee22280390272 0x2cb4324811b0669 0x157c641847b0016 0x4e405d856f136a) (w 0xcc27d8039010a 0x7647f801d1f6e 0xe6046808f0b99 0x30c042c18f0e9d)) (q (w 0x21bc0bd81730eb2 0x2ee00e84db0066 0x5dc0c6818f1f89 0x4e60bd804b0316) (w 0x44c0abcf230eb1 0x2ec43781390016 0x7600e84db0066 0x213c17340bb8ece))))) (q (q (q (q (w 0x4e636386bb0682 0x253a0c5c3951415 0x51451941e18342 0xcd60fe82f88517) (w 0xe06004812f1945 0x6e410e89d51465 0x7221c3c4ad1662 0x25944ef41c99556)) (q (w 0x126e07889de88f7 0x2a1c0c39d0701 0x211c6fe452b86ce 0x19fe6f085668bab) (w 0x1d42369ca0309d5 0x3044d947978312 0xc4c2e889708fa3 0x1fbe0cc84ec8fc3))) (q (q (w 0x1726211842f0b91 0x28a400cc590b8d 0x28e07380ed04ea 0x1faa13ac3bf0abd) (w 0x1e5c3a748479dbe 0x213e4fe87b48f2f 0x1dea45dcf9b0fe5 0x365c2d1494f8556)) (q (w 0x25de0bf875092cb 0x1bbc4cbc10d08e1 0xc0c61349b39056 0x1ddc70d87a4936b) (w 0x161c3ef49d59eaa 0x28ce3648b7693fb 0x2a363d1817f0f19 0x1e2c3b9817d0f41)))) (q (q (q (w 0x2aae0c1876a82fb 0x209e71180a9104d 0x1d72577c5e11565 0xa843294b31810a) (w 0x1c661de87188ca7 0x34e25bfc2d713a9 0x1adc46b4b978a7a 0x130260cc68311af)) (q (w 0x5fc5554c1b8342 0x309611882e49557 0x312662f8f8511f1 0x29a45614c59833a) (w 0xc045fa4a69830e 0x236c0ae4bf58206 0x316e2b78b3891b7 0x298263acb310eb1))) (q (q (w 0x168a651c30115fe 0x384c1734cc39a42 0x218643087de99fb 0x384c67e8aeb08e1) (w 0x1bf445687070cca 0x1f342c387ce95d7 0x1db40c487848f9b 0x31e663c87b08313)) (q (w 0x5f60be8aab0311 0x2e620c4c7970eb1 0x914662479781f2 0x2fc65a68bf09557) (w 0x2aae17b8aab05e9 0x19bc5ce80511ba1 0x2d346e88bf0998b 0x33f60e38eea97e3)))))) (q (q (q (q (q (w 0x331a69cc0a90e9d 0x1fe26a5c34105f6 0x330a6b2c795031a 0xc8c0fd4cc38ade) (w 0x36be4bb87529b2f 0x26c66dd89b10e11 0xa1402d81bd0449 0x89634486af02c2)) (q (w 0xa7c150823112fd 0x37c214fc1cd191e 0xeec57c4025804a 0x25fe1f585a31532) (w 0x30326dbc91f08e5 0x14f416a8c170a7a 0x1e72606c4e9036e 0x2ea260bce191de6))) (q (q (w 0x62e26783eb0316 0x10f25d4c5730b45 0x33043b74dbb91be 0xc2c3e5476f8eda) (w 0x17ec72f4dd18f22 0x9e01381d29be3 0x2bd270dc8b11839 0x89a723c3fb01f2)) (q (w 0x385272cc2231ce2 0x258a70ac15d1056 0x397e696831b059e 0x397c0fa8a771a59) (w 0x19fe0ff867e9a5b 0x2b8272fc27705b5 0x20945b943ed87da 0xa8468e4ae190d6)))) (q (q (q (w 0x197a746c3411ce3 0x356c31342b18562 0x3dc0af4ead857e 0xafc6ad8e4a9d6f) (w 0x1400480ca9ab7 0x104403e89809dbf 0x1074038898080fb 0x3bae2be85a2883b)) (q (w 0x34ca779c5e91565 0x1c40ae4f238ae6 0x6ea038c0a701b6 0x1a240b040a783d6) (w 0x3e3600c807c9eab 0x8a27cac05b02c1 0xdf40684f9b87a2 0x75c4b54fc58706))) (q (q (w 0x3f1e5f587d692d7 0x262a7e5c3f31bd9 0x21c17c4fcd9d8a 0xedc1ed4fd18492) (w 0x3f4e3028522876f 0x2f1c2e888e3141d 0x3f5e477843a9fab 0x3f2a1afc35f1301)) (q (w 0x7347e94fcb8b9e 0xa6c10c8b589fa7 0x92c50f8a25173a 0x17445074a258c06) (w 0x2e7615e829a96b3 0x336421e4fd98c96 0x192c33088dd050e 0x3f6e7a1876499b3))))) (q (q (q (q (w 0x8cc7eec0f71d9d 0x3f861198ece9fbf 0x3c6a7f1c8d90875 0x1ba45f64fe596de) (w 0x3fa61fd84749fcf 0x189a7f5c2730c8d 0x3a9e32585eb1d4e 0x11d223dc47b0be1)) (q (w 0x7e411346ef8dde 0x32441134fed8376 0x140318daa9923 0x17ec3114dab840a) (w 0x32b665688789fdf 0x34827f8ccd312c5 0x2bea7f9c62b0b3a 0x28642d2857b0a76))) (q (q (w 0x19a257dc70d0b46 0x22cc54e46698bfa 0x360429d8e849feb 0x6a40744e8591d6) (w 0x3fe62fd85c29fef 0x38527fdc37f10f1 0x20027fec7c70d12 0x20062e585c713a2)) (q (w 0x27463b980ad0f69 0x3ffe10a820d05d1 0x2f92427c211109d 0x17ec77d5001897e) (w 0x130c0ca84ec9df7 0x228e4518ea0a007 0x2e22682cd050375 0x2e3c27e4b898afa)))) (q (q (q (w 0x2e3e29e89271552 0x6ec2f58feb0c55 0x1bbc4354ea18b3a 0x34ec3155005821a) (w 0x3bcc4d78a189a77 0x15f43528b909de7 0x1d125c8c59f0c46 0x1d162d18b910a7a)) (q (w 0x2bec26c8a971a01 0xfec2384d01800e 0x2014658891f200f 0x3c402d81610d06) (w 0x8a43a98c1702fa 0x74c32684d905ea 0x326427c85c91a02 0x3a1459788c90ade))) (q (q (w 0x14ec5be8d350916 0x9ac77b8b910a7a 0x17ac31382bf04e6 0x15bc4b2417d8e8a) (w 0xafc29e81d302fa 0x2e443a285eb0c4e 0x32665c387568b93 0x189c15f8e591721)) (q (w 0x6e40be82050bd6 0x23ac323417d8e8a 0x189c1398afb1a03 0x2e4429d87450bd6) (w 0x1724002817c9723 0x1d145c88ea70ade 0x5f43258afa82fb 0x1a940dd45c99de6)))))))))) (q (q (q (q (q (q (q (w 0x2bee0308e488e8b 0x18aa5c8cd81164d 0x2df413982051cb2 0x1a94323856f0376) (w 0x23ac1ce857d0bd2 0x17fc3258a9906b6 0x2f4c0be871d1722 0x1d720becef30b92)) (q (w 0xd04363870309c6 0x1d6417d83eb07ba 0x122c2e4c3eb10de 0x2a241508d210c86) (w 0x192c4d785e90c4e 0x162c3fb4b9187d2 0x17240be4d358fea 0x15f43208ea08b93))) (q (q (w 0x189c2ff8e589c93 0x8644d785a10bd2 0x17241508e490376 0x1e3a2e4cef302fa) (w 0x39263ec87c90e16 0x6ec1f4857d1a41 0x2cbc2f486469d0b 0x3a12750c3e9135e)) (q (w 0x32c22e4c17d0b92 0x5844028ba51c8e 0x3a84680822900b6 0x1d4c1f5886f07d2) (w 0x305c67b81e5124e 0x17a429e862b05b2 0x3e52402cb97135e 0xd0436082291046)))) (q (q (q (w 0x201417d8e479976 0x79416c8cf7182e 0x26bc2f4862b0542 0x172429e8b970ea6) (w 0x3bcc0be83eb10de 0x20166d58e588b93 0x2e5e3e48a430fcd 0x3ff2742ce150f8d)) (q (w 0x138c5a48707170e 0xac7358c17172e 0x374c1c7822918d6 0x167459388050abe) (w 0x18ac0d484fb0bfe 0xcc418f89030c4e 0xf941f483dd04e6 0x17ac5c883eb10de))) (q (q (w 0x3a12593c1b90ea6 0x3c44bd8b919eee 0x138c38386891692 0x3c743e44b9787ba) (w 0x209c2c583010fee 0x1e3c3dc8777128e 0x305c5cb87d90fea 0x34047f982d1057e)) (q (w 0x17ac3a98b271d42 0xfac43783e90b92 0x209a2e4c17d1de6 0x1f643dc8777128e) (w 0xb6460b8e46964f 0x1d4c15081bb03ca 0x272c1f5886f148e 0x191c69d827305f6))))) (q (q (q (q (w 0x190a5cbc48b1d2e 0x3a5c5cb85ff1512 0x5f477985c90916 0x31ac5768a008b93) (w 0x13644028dd30452 0x19041f488eb09f6 0xcc418f89030c56 0x136465b81bb04e6)) (q (w 0x2016320863f171a 0x2016402821911ed 0x243c0ba80df1949 0x280626c80050276) (w 0xeda544c56f1a41 0x8a450081e518ce 0x1ac74b88eb1fe6 0x2a2426c8cb70c9a))) (q (q (w 0x191a402c80507d2 0x15f46824a019d2e 0x9cc32686150c86 0x13640358e971a76) (w 0x5f42e488051402 0x17fc7ae417d9de6 0x1c6410c86488c2b 0x189a402c57d137e)) (q (w 0x60c4134a0199a6 0x2e5e0e18d1e904f 0x2ac21c4c678592 0x1b840f94c6b8896) (w 0x82c02283a90726 0xbac173899708ea 0x1c9c39286650de6 0x2ba21c9c10d0b66)))) (q (q (q (w 0x60c51e46e18932 0x1a241a088310e4f 0x171a418c1830d92 0x3416325827b04da) (w 0x28ae0ff8a2b198d 0x37a2690c50b0445 0x30c45a84d3b8736 0xb4c5414dd39ad2)) (q (w 0x36e61398db89507 0x391e0fa8317198d 0x18a2735c2cf1e6d 0x332272fc6231cbe) (w 0x11fc2044e859db2 0xbd42e6873f011e 0x88a23fc2451e86 0x240a013c227004e))) (q (q (w 0x6644634e9796de 0x3fc410d8cca9d43 0x3bce0ff8d4a9d4f 0x147a762c1cf1d89) (w 0x3c7611485a50796 0x26fa79bcfcd0455 0xf242d24f5d83fe 0x12ec6974f958d7e)) (q (w 0x77c3874d2f9192 0x1684719896683bf 0x322435f82288e1f 0x67c6e94e3380d6) (w 0x2aac68988009ba7 0x344e63681b7048a 0x57c0b080b31bd5 0x11e404784088167)))))) (q (q (q (q (q (w 0x152c2394fcd8846 0x26f45aa4ff38c6e 0xbcc0ff84f89ffb 0x1c3e75f870ea013) (w 0x17c2805c2cd0691 0x2dc65e8dfd0c16 0x1c8c46e86f50d5e 0x3fea806c3fb0de2)) (q (w 0x2be27fdc64b06aa 0x2be63258a990772 0x1f5a1dcc3b907a5 0x7c42b1486590ca) (w 0x168c2ac8a98a01f 0x1b5a2acc64b09f2 0x296a808c4410886 0x111c27250138e62))) (q (q (w 0x13944778beaa02b 0x35ac42848ef888e 0x406659687c2a02f 0x260a80dce8b09dd) (w 0x774007820f04ca 0x3741a2807101b6 0x15bc48941dd82c2 0xf641be8bce841f)) (q (w 0x3c3c239498387ae 0x247c24584ad0fda 0x1814474501d8d06 0x347c7238a8491d3) (w 0x7760ee8340950b 0x1e8a546ca8d0fad 0x407e5f6843b1e2a 0x40863e982a90f89)))) (q (q (q (w 0x2192811c0f90f25 0x1f3a432c7c7151a 0x3c4a546c7ed021a 0x28742424f138bfa) (w 0x192c2dc85b705ea 0xc546cd45b78bf6 0x22cc6df4a1d8376 0x6dc0e18a849b37)) (q (w 0x37f250ece47143a 0x409621d8a8591b2 0x156c5e25027815a 0x16d42df84f9190e) (w 0x2f5c0be45b58c02 0x37f446a8b72978b 0x40a626c864c990f 0x40ae0288ca51229))) (q (q (w 0x40b61cf82010acd 0x26bc4758bb51395 0xe6c410502f87d2 0x40ce1d686d0a063) (w 0x40d63238a5d12c5 0x281a786c08d1e19 0xe2e07280e90716 0x2f22503c6e31619)) (q (w 0x122281bc0b71b76 0x3a2a266c487099a 0x3b0c5c94e8b903e 0x229c74842898512) (w 0x23bc3b648a78686 0xa2465b47ad8f5a 0x40e65f5875a8513 0xa2614888fd0511))))) (q (q (q (q (w 0x24f226bc4d71355 0x3de43fc48fd80c2 0x1f7c7858342927b 0x40ee6a087a49357) (w 0x1cd281ec1ff0ac1 0x40fe6af82a10b9e 0x355c81f817b1259 0x122c6ca8d5f0586)) (q (w 0x40fe4f186450c92 0x1cf42e1847714c5 0xb0468f44778c96 0xca4160c1bb0386) (w 0x347e81f873d865a 0x6ea81fc6e70fd9 0x1cf639e89e31b2a 0x25042be85771015))) (q (q (w 0x1cf63b38d1f0e7a 0x24c40bd82c3069d 0x5ec6ac8d5313c7 0x354e731829a9a3f) (w 0xaec325882b014a 0x394427087070d12 0x1d9c68f82c1088a 0x28743ab873d1ebe)) (q (w 0x3d7e50e87569ab3 0x2762820c197069d 0x410e1a7834902da 0x86c0fc8da51015) (w 0x41161148227039a 0xb0c4358d551471 0x25641a487530587 0x16c0e6880b079e)))) (q (q (q (w 0xd2416189329473 0x28e4111821903f2 0x25040f742c380b6 0x28e61e685a31752) (w 0x2ea641186fd1dcd 0xb0c02d8a3910d6 0x3b2c82284d90ece 0x35647af84670e7a)) (q (w 0xf3477f42c39a3e 0x88c0fc87eb0b0e 0x1cf64a081cd0452 0x32c23f5c5890fd9) (w 0x1fa42c487ed1e8a 0x3e144f1473d8e7a 0x135439e49e382f6 0x2d9c3b4473d8586))) (q (q (w 0xbec19584d512ae 0x2d741628d5d13c6 0x3adc3d84a398e7a 0x307a68fc7d50f36) (w 0xa4421f80eb1cc2 0x177c78f8b41128a 0x369c2fb84f90b9e 0x255c0d385a312b2)) (q (w 0x347c26a83cd079e 0x278c111805b039a 0xbec10c821d13b2 0xcac1a78ec32086) (w 0x192c1628b5d1aba 0x28e40da81b9143a 0x3c845fb8774858b 0xb1439e45f789aa))))))) (q (q (q (q (w 0x192c6a942c58eba 0x12444d9473d8576 0x11145aa494587f6 0x28e626a8f7693c7) (w 0x1bf45aa84d50f19 0x11147908a391046 0x13543e34a399db6 0x1d9c161817b1472)) (q (w 0xd24193875d143a 0xaec39e80a51b2a 0xc9c39e816b01c2 0xd3c15d834904f6) (w 0xb1416040e18576 0x79467f40e181c2 0x9ee056843a82d7 0x29dc1a442bb888e))) (q (q (w 0x89c60982c183ea 0x226404381768587 0x1562162c06b09b2 0xe5c1f280370a26) (w 0xd561aa835916d6 0x265446682011269 0x4ea289c06b09b2 0x17fc019413b800a)) (q (w 0x2982019c64d0c96 0x2fec46445599b36 0xfac4628fa709de 0x265c2d58e908e7b) (w 0x247c3a182e7143b 0x21ac08686830d6e 0x13440704a398922 0x1dfc3b140338066)))) (q (q (w 0xa26144829c81c3 0x2d767e882191ba9 0x1ec24bbc9770f55 0x57c3d187850dc2) (w 0x2fde36086c31046 0x1f940af86e10d05 0xd043d0878b0fae 0xd8c62b4bf797ee)) (w 0x6e466d4c1f87d2 0x336e7598cf298af 0x3402679c8331e55 0x67fc3570bd2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(14,74961887318280646809296993),(18,100616723685511),(19,126456052400296),(20,9187577560622870315190),(25,1581239),(27,1085489570215706822),(28,1108019114163789971),(33,284758249333429941684174258208),(35,66498447197157976790245524),(38,1360011),(43,8744666513181148037259),(46,9896611364870),(55,309514329630138465305336471574),(56,708186330525489717430808944659),(58,874013476387037888069861900317),(61,34456525915544701768908806),(62,28110587807869520008265734),(66,83569393803297),(74,9298023790046486437952),(75,386576056749472643801173466243810168381466),(81,534854175943384603354314457224),(83,128105521250476),(89,123623216840921568749264910),(93,9150621010532305518689),(99,1269899),(102,100066162573463),(104,129207314809030),(107,4612122915974116999197),(112,1966314),(126,390684202673022125654865013973965024206870),(128,328052308252839988871399135960322678136854),(136,27202970889757340920266758),(154,981886983952629915),(155,15101231313),(156,8681480432176133911903036615426074),(157,126458736631947),(160,34760196392146835175874586),(166,66801121396443998319747208),(169,1139545409590984885),(171,105563586043937),(181,842274846687944858),(184,87971601817753),(190,1139547611097399488),(192,3579078221848289452046),(196,105563586494497),(197,9187564042676491477209),(217,33853944816841031007174696),(228,8929264587446643253417),(232,9076838516946373910663),(238,435608955238943130092068502454892681674762),(239,33853797224871843798065196),(240,139103321989277),(247,128658296782878),(253,8966176069101918019757),(257,1139543211104665800),(263,1139543212648120507),(264,1116992773347090489),(271,1135009371148263485),(274,130872492118500487259742230),(283,17531416866987303042629638),(287,9076626847213997465747),(304,129205167079578),(307,7707625170669437038695704552898632),(312,139102986346675),(314,1058470171273437386),(317,1540279455770402841),(324,75264708911369228895281318),(325,76473561115163589048770715),(327,1135030259722166361),(329,69520577260728968090386566),(335,4990044746110351333336389907644442),(342,11806208973589042167833),(344,15089729417609763717145),(349,1540284403572727833),(352,1121502422705332395),(353,1121502422638067854),(354,10738720915),(405,106115221528733),(410,102816283836555),(419,123155906789409),(424,1751958534264283146),(425,220457719136328),(426,1112521614884061389),(431,31132939250394243316989962),(445,120410080493710),(448,1089993170312716427),(451,76473708765680674818171053),(453,66800678634040638034854036),(456,12765628834200420605963),(457,284758249185828961997027688479),(464,282266651374322594358569009170),(471,7707625169460437423097580949741640),(475,8634076145473402552458),(476,999920627271442630),(482,132506990665931),(495,279806488991762427003938603018),(497,123709622460569),(502,9335174030110903509197),(503,132506252378321),(521,7018003432872599576236663391862794),(523,9187586567821520969938),(524,1094503917571096749),(526,28110329535413350150782982),(533,1135043461982863577),(537,73752592536779443454320793),(553,9187564039927511089312),(556,9335174021314206367904),(567,240188176272891670371462545434),(571,1099011914909606109),(573,35063091929821754662772762),(574,5111724360241326109880550195560603),(575,9076892583234331173045),(576,129207382008016),(577,999920078253801619),(589,11585253399457786454071),(590,1837521980522823709),(594,29017651170518961222123548),(597,133056008249549),(600,9335052420825128337562),(601,121510733349021),(603,76171182131347190737232019),(606,1121520017105748125),(608,9187491980683265704093),(611,139101979648157),(614,623989487837070846992120512666),(619,990912328639144095),(623,12987070831177367224400),(627,616567288136508743590943850657),(628,139104932995265),(648,1085494517749571751),(649,129204898488471),(661,127006948868234),(672,5132066198221340778491744863199384),(679,1032479775976032704315389599826),(680,7708172341677700124820318760296474),(684,37781108803955435071840278),(690,128655545548966),(698,139103993176234),(700,1058458625931321514),(703,9335174031210683146397),(704,9335151511563211866284),(710,213862528663654),(712,37783396492999085485949016),(716,36574175444400737622622240),(730,9335165024010891698363),(731,9113795087926585417882),(740,9335174030109896605854),(746,13909362977973501091862),(748,7626493056676983223126425174900808),(749,8276139231400080858977336694308914),(758,1121531011081502901),(760,13651113095329869160503),(762,626472622208523650349258932396),(763,10552541996447690915854),(764,76171477315286115515269330),(778,1139547609419407541),(791,8357145076113027251948350610014240),(794,1544764912113598486),(807,213856219643910),(808,1035949973643051142),(809,940909694565930950099722534969),(810,76171219020334487643193511),(811,213308745809960),(812,34456525915544702910005266),(813,222652312666118),(814,224851335921670),(815,224853617901608),(816,3449143),(817,3514655),(818,3547451),(819,37782916774058281973399612),(820,1121530463137759433),(823,1094478076094898346),(825,3449113),(826,3514649),(827,3547417),(828,136355147202680),(829,3416349),(830,3514653),(831,71032730812568866141749404),(832,3121439),(835,9187573042176412975271),(836,3547423),(837,216057524879400),(838,216059672625224),(839,217710819360870),(840,213310893555784),(841,14020088505352482938909),(844,3350823),(845,3910943954999190028298),(847,3350827),(848,3186995),(850,136905372598441),(851,2892087),(853,1292586425543950368),(855,3547447),(856,36270136028414079079350296),(858,3383611),(859,3416379),(862,14020088512500852293692),(863,136355079839911),(868,3547457),(869,3187043),(870,195168951697480),(871,3252579),(872,37480131907821365445066780),(873,8302034752697594937544),(874,222656742391880),(875,224306009833544),(877,436887648842498073),(879,3911088087781599674378),(880,8458373944670886119360202346307610),(881,3383639),(883,34760196396652087828807702),(884,3514711),(886,132506252296390),(887,1292583126337929242),(889,3514715),(891,1085496717980950733),(893,124829782166391139915751512),(897,3514721),(898,623996742093032377856596467912),(900,11585118278274758623261),(901,11806208973589243494429),(902,139104396075216),(903,1135039612953886907),(905,76171514199766513991082155),(908,16175046861),(909,544999332089618457),(910,126458535739597),(911,3383667),(912,3416435),(913,3449203),(915,1288065229636452377),(918,61479310120983581885907971940762877992),(919,15532703502249109282872),(922,36574286124867380446691360),(923,10551947467966671740957),(926,1139543211977195680),(927,1108019114164265138),(929,3416445),(930,1121528812326518956),(934,3039553),(951,450657932477815625392456925198),(959,1917041),(971,10551947467966604615705),(982,4908734359078878646339859929874454),(998,131957100331066),(1000,87971601784967),(1008,309521584070553915114117136413),(1013,131956025909338),(1015,8302034753247350349977),(1024,9150684072475383972018),(1026,9335137998015013953709),(1029,16108044518),(1030,1085493967993757830),(1033,12987070831177367224352),(1038,1884273),(1039,14832836817),(1040,122059348320398),(1041,3383583),(1042,2629919),(1043,2398346975798534291481),(1044,9150666047626010296409),(1045,10551947470165694996502),(1046,5801383230797183359292692140400662),(1047,19647110820264355939139598),(1048,130873119857243647092449305),(1049,3449209),(1050,3088705),(1051,8264979067335235330075),(1052,1094503917638443206),(1053,1544752266454679566),(1054,36574286124865180886564896),(1055,12654903332112488210463),(1056,8486484160886587252763),(1057,83022926962826),(1058,2892063),(1059,131957100593242),(1060,309517654212968340240143351840),(1061,2892091),(1062,129207382008018),(1063,1116998272919207993),(1064,1117024664621293736),(1065,1013430325634900122),(1066,1053962173196869770),(1067,129205166981262),(1068,1004403884255551623),(1069,8855419025868775497821),(1070,10551947470167238508575),(1071,86441775180659589822996511),(1072,8855301932278463569979),(1073,122059749908495),(1074,792347518684199853932508037176),(1075,1139543212648267893),(1076,16108011627),(1077,10551947470165694996494),(1078,86441775180659589822799886),(1079,123158188507169),(1080,1585333595798110240),(1081,1094477525801844870),(1082,34456378341592113233592338),(1083,11437526296992653131814),(1084,8634076145474074149062),(1085,623996742277549348292310483094),(1086,132506722140359),(1087,10551974489564368805902),(1088,73753441132048326315155638),(1089,139104596893867),(1090,2629947),(1091,8154325639884241059904),(1092,9335137998015416770772),(1093,9335174032860487762098),(1094,1139543212648317130),(1095,106115288629401),(1096,1013424278857834649),(1097,3121505),(1098,132506252411040),(1099,1139513522008596634),(1100,122056529404058),(1101,10671505551),(1102,240188175866838093827227697166),(1103,2892097),(1104,1445708812874547232),(1105,9335137992517187469472),(1106,1139516821281800360),(1107,309520072249192106574746091552),(1108,120407060603014),(1109,102814874558598),(1110,3383643),(1111,29319845736440270149992480),(1112,2842939),(1113,2580767),(1114,707150362641645626),(1115,37783211917454912755327005),(1116,8265136760946588352608),(1117,9298140883638609731611),(1118,162183602864200),(1119,3099395317540793450536),(1120,123709890978001),(1121,139103322218705),(1122,139103322177696),(1123,139103321718937),(1124,139103322218696),(1125,139102919434394),(1126,129208053121163),(1127,120407194820742),(1128,3383607),(1129,36574286084320138514333728),(1130,2629943),(1131,8458373944668930638387599567708191),(1132,2810167),(1133,16926990787607296603275286),(1134,3449175),(1135,2810143),(1136,3246942226541063651350),(1137,3088727),(1138,16926990841650492131721238),(1139,819742004003135622),(1140,127005875388566),(1141,139103053766856),(1142,1117015865104736310),(1143,34760196392142437129330710),(1144,9150593972441799458873),(1145,999887088878043275),(1146,106115422748825),(1147,1392799),(1148,869293695673041049),(1149,139101174341792),(1150,102815478571147),(1151,16309272759),(1152,9113682484737734762638),(1153,1139547611231617208),(1154,1139516821147631770),(1155,65893393987040002270527634),(1156,29319845722916825407553568),(1157,102815814008966),(1158,15772115110),(1159,999886538786652299),(1160,999901932284985483),(1161,129758144315579),(1162,10671571094),(1163,2580791),(1164,120410147537030),(1165,2015457),(1166,1139543211977187537),(1167,3416411),(1168,2842967),(1169,1544785255830536218),(1170,9298280537558256320614),(1171,1139547611231748312),(1172,139104395854029),(1173,1108018014988058793),(1174,1139516820677787808),(1175,3246942226541063643150),(1176,85772108308513),(1177,131957100101662),(1178,127005875323022),(1179,1035947768780996691),(1180,1134992872366907451),(1181,8486340029205837258813),(1182,1080987066072694873),(1183,6125030681486037565470),(1184,130307631538349),(1185,1966183),(1186,309519770017737199617038344214),(1187,8265123215508995563547),(1188,12550660235),(1189,1532043),(1190,1117025214578606248),(1191,8633760840166997958711),(1192,8486340030308973068315),(1193,12282306699),(1194,16175014089),(1195,1135030266030686301),(1196,129206173802669),(1197,1135039063399211180),(1198,131956429463761),(1199,109411541598346),(1200,1116994424628682904),(1201,8929070911221921120426),(1202,1085496167016906918),(1203,1135039612953886892),(1204,9298244509315087302825),(1205,15089999637986056478759),(1206,76171477306278366437277864),(1207,846779546565034118),(1208,37783211921949166198521888),(1209,284754017687061764280986845209),(1210,3039543),(1211,8855148809891133005857),(1212,122055320805447),(1213,102816753819802),(1214,93696068076206599713513494),(1215,72846414743959528099496136),(1216,3099395317538511470598),(1217,999920627875446926),(1218,13872496542212319518776),(1219,13872496542762679066649),(1220,9298275992726473170974),(1221,9799065734),(1222,1196175),(1223,455616342022563348727372857480),(1224,55616786528941771532173446),(1225,828762947891413043),(1226,100615985488010),(1227,12765561280206010277919),(1228,122059750563975),(1229,13651153631026661179442),(1230,544992733207773209),(1231,103916399558813),(1232,1116976274834137143),(1233,37781330205425513064038426),(1234,76169447916704787735085212),(1235,9298028310144627318940),(1236,6863008486290155315225),(1237,792357796324581029851909455904),(1238,8929066404872709161106),(1239,16174973137),(1240,37783396492986988307562525),(1241,27808651527885493341773846),(1242,37783396411922745173434393),(1243,74961665682618988334882871),(1244,129207314727054),(1245,4543794599349214674518097890803848),(1246,1589837195895308344),(1247,1139543212648317098),(1248,9529810983),(1249,16577544327),(1250,15772115086),(1251,1139514622124327080),(1252,139102985822269),(1253,1139544862318485724),(1254,7084261359569871495198),(1255,16712130787),(1256,864791194214334487),(1257,9335052420824927125704),(1258,123155906756641),(1259,139100838338653),(1260,12684992654),(1261,91269868142731),(1262,9335169527061367455956),(1263,11585073225236054728730),(1264,134706416476306),(1265,12987070844371908952093),(1266,1085489569477017735),(1267,1103514961828012178),(1268,716156463526002822),(1269,87421443301514),(1270,1085497268072218825),(1271,9335169527061300125869),(1272,1013431976647655584),(1273,9113705002738891890841),(1274,132506252443864),(1275,1139544860908855483),(1276,4564091871487851971931995896971398),(1277,76171477328801312108085426),(1278,131954281111616),(1279,1108018014988288201),(1280,75264709168092000109895850),(1281,123709890977992),(1282,7084252354570109820987),(1283,1860039977921339417),(1284,13960298655),(1285,136904298930380),(1286,76171514222288910174322900),(1287,1693419988129873945),(1288,123158187483167),(1289,129203757637771),(1290,9335151511563212128460),(1291,13557612703),(1292,136905372786896),(1293,12953493664),(1294,517286689366230118061172669833153459150879),(1295,1094477526070509718),(1296,623989790068521253647527706780),(1297,74961702850853658038632600),(1298,1094477526070411414),(1299,76170628670473784838586524),(1300,139104060383445),(1301,129205569806496),(1302,4612172457219889520669),(1303,11409776786),(1304,1121529913046163637),(1305,15975443353523980730400),(1306,1121531563521802409),(1307,1135043461982658740),(1308,2535585955985303143781221217329166),(1309,3579078226246335963158),(1310,1288047087694594073),(1311,1094498968359362743),(1312,133056142303399),(1313,27808651491856696322809878),(1314,1292566082363932698),(1315,139104597278893),(1316,16926990841650492131688462),(1317,11806479192865420607517),(1318,1544788004408262688),(1319,3579064711052024610838),(1320,869298093719527577),(1321,1121530463204991160),(1322,123709622419609),(1323,16174940265),(1324,13873037025297109286968),(1325,113647919311233919278915609),(1326,134702725243050),(1327,1292586425275514912),(1328,10551803340134145040406),(1329,9076897096180008960212),(1330,12765709902292852490266),(1331,122059750596747),(1332,240188176272918688670088126495),(1333,29319845736440270149648410),(1334,35063091961364546388115530),(1335,3911052058430999183366),(1336,1139539913509396685),(1337,139103993348301),(1338,122059750727819),(1339,136902151184556),(1340,3246996269736592064526),(1341,29319698112917294823981078),(1342,3246942239185514520602),(1343,41875428520561096807855431742256545824),(1344,11437445235497895346198),(1345,869297543762387097),(1346,12654984380961251581974),(1347,139103321989273),(1348,9335137998013873062076),(1349,76171292834334579537576138),(1350,8855419042361449373723),(1351,1058467972921294983),(1352,1445722007819452472),(1353,1085496717913841799),(1354,1013416031648391321),(1355,981871590655615111),(1356,1035949974046195912),(1357,8486439133692984148102),(1358,1288059732145463322),(1359,1067476821644869837),(1360,1121498024323219628),(1361,37481017459623294560436276),(1362,549711573584510956456020017174),(1363,1108001519159402643),(1364,1121523315976634537),(1365,1094478076094775450),(1366,1121529913046130869),(1367,135255434215559),(1368,9335174031210683621558),(1369,1121530463808970968),(1370,1035949974046179403),(1371,1139547611231781084),(1372,1058472371370492104),(1373,1090000317541212365),(1374,8634116660276118233254),(1375,34155253799430815851380785),(1376,1121529911972389045),(1377,12765561280205473407007),(1378,3579082729849252003862),(1379,36574286156395326617550880),(1380,36272091640008665385730100),(1381,8191340772507713495179),(1382,1396146674501828639),(1383,544755279439118144216222564490),(1384,1139544312226996437),(1385,1139544312227045589),(1386,12952510521),(1387,1013431976244936864),(1388,16175169641),(1389,98416425255046),(1390,128653061840920),(1391,1418702609883824188),(1392,309512515282083774287235506190),(1393,8228076619823156764810),(1394,136901614297260),(1395,8043645193034236928064),(1396,8458373944670886119360754182750234),(1397,58657175390960098447485679849552969787),(1398,981886983818403975),(1399,9187573055923462799541),(1400,554644290319046350903282720827),(1401,1053970418392989865),(1402,1292583676697788442),(1403,8486502187386504020107),(1404,74659803473379272569782472),(1405,999919527759437963),(1406,940939013525403965817992208413),(1407,1292568831210225696),(1408,869298093719552153),(1409,100615985488015),(1410,9187586566722344992934),(1411,1139544860908806301),(1412,3910943957747969097738),(1413,9298240006267967594700),(1414,1540284404378034201),(1415,849303339624973870246088081440),(1416,15503966391),(1417,33853944816845430664527916),(1418,981886983952621703),(1419,13651113095330674655303),(1420,534850550051423518200377278598),(1421,86749319824808420141703193),(1422,106115557032093),(1423,106115422855328),(1424,103916265373864),(1425,76473745650166570851860680),(1426,999919527356243995),(1427,37222805922695227471906260298668179487),(1428,1288114709270364191),(1429,12765709898993713274909),(1430,1139543212648267957),(1431,139103053611165),(1432,123155503390753),(1433,11806353092076122865689),(1434,833266548458487961),(1435,132506990485703),(1436,16175169737),(1437,9298275989428407902297),(1438,9335160520411197120690),(1439,37783211944481459865616416),(1440,37783211944482009621430304),(1441,36573585126059736060854304),(1442,134702188298408),(1443,9150666051479267631272),(1444,29319845686869884500394006),(1445,1139543212648243401),(1446,103366643654795),(1447,8929224051753676865738),(1448,8892344075504718184601),(1449,16309346526),(1450,12987070831177165439005),(1451,132506654998729),(1452,13872514559911175585817),(1453,139100906021032),(1454,842273747243294867),(1455,1589839395187032124),(1456,37782916796576829731733536),(1457,37782916796570231252451357),(1458,74357866968201515739791495),(1459,5821668117791996939387748397580320),(1460,16711999710),(1461,132506923581645),(1462,136904701657289),(1463,136903761952921),(1464,136902150979737),(1465,11806479192865622130720),(1466,8966117539901095518355),(1467,11806479192865622065184),(1468,1139547610493149365),(1469,1139539913106481325),(1470,1139547609687875765),(1471,9187487461139176210465),(1472,436893149017923609),(1473,9076640358011872919699),(1474,1121529912375042229),(1475,981870484633411611),(1476,1139543211641249949),(1477,1139539913106366621),(1478,136905372827817),(1479,9335174030110903435433),(1480,86446239720617418101612566),(1481,842273747645841542),(1482,309514329630174497402702397472),(1483,122607896027305),(1484,10551785325185745502233),(1485,8191340771957957787802),(1486,9076622342514657140886),(1487,1121529911972421813),(1488,1139544862318100653),(1489,106115422945453),(1490,128658296766492),(1491,76171514222288360418246828),(1492,1292599620019126304),(1493,129207314882773),(1494,1139544861982793937),(1495,18136064199188363872485390),(1496,61816607172050968150277726847409750098),(1497,8265123232005697019962),(1498,134705946779861),(1499,309520072249192119219465445408),(1500,134702725243034),(1501,1121523865061097589),(1502,8191340768109532520602),(1503,12619041175976855355464),(1504,8670811988389457379462),(1505,1040453573673566409),(1506,9335174030111171772608),(1507,12618117945200270843926),(1508,1288059732145463310),(1509,34456489031063754745643026),(1510,120409073868934),(1511,121510599155912),(1512,8966117539350199099539),(1513,136905372598473),(1514,136905372631244),(1515,1139543212648243404),(1516,1094477525197996179),(1517,106114214789273),(1518,127008492830855),(1519,1747454385418018892),(1520,134702590951592),(1521,4243192539750364233750),(1522,9335169527061703000269),(1523,1121523315305160857),(1524,5132063722038993922395282962063532),(1525,1540294300586934294),(1526,1540294300586934342),(1527,309521584070535900715876286496),(1528,1094478076094685318),(1529,34759975017676365386424334),(1530,27808651491859996669722653),(1531,23021394110411826233055168765997586425469745709070),(1532,9187568543526937108682),(1533,9335137990867651600585),(1534,9335174032858675609781),(1535,1139547609687883957),(1536,16926990841650492131713038),(1537,1139544311153000629),(1538,1139544312226742453),(1539,8892375600151817486536),(1540,1053944578929967242),(1541,136904298930385),(1542,9187586567272771625129),(1543,1139543211977171160),(1544,5111783788617652192057254613549216),(1545,106115557187752),(1546,9298280542513239957673),(1547,100066162573335),(1548,5821660696194213483274456900526111),(1549,9187491980683265974429),(1550,12765561280206010277917),(1551,1112521614615453855),(1552,57128644878783260614418486),(1553,129758144315531),(1554,1414228693312036906),(1555,4464548965583463874585),(1556,1842004685268148230),(1557,11806479223652350337056),(1558,14020088496554242416693),(1559,114859759342597481028821024),(1560,123709890822301),(1561,102816485294234),(1562,29319808829438021958082586),(1563,135805324288170),(1564,1108019114164297941),(1565,8670879526440144044171),(1566,129205234262170),(1567,1094503917571219669),(1568,986375739837407374),(1569,135805324288142),(1570,122059348295819),(1571,119861331779730),(1572,106113610784921),(1573,127005674012839),(1574,12282314921),(1575,124807925784691),(1576,1108013067185963177),(1577,1112509519048122522),(1578,13960265887),(1579,9335142475223409205418),(1580,12953297049),(1581,139104396075209),(1582,7121285480151480795289),(1583,106115020071065),(1584,1094478076094660755),(1585,1112516116586635318),(1586,1112517215025447111),(1587,136904164434089),(1588,896316391606640786),(1589,1540297598517370905),(1590,1099011912359174291),(1591,15503540393),(1592,103366643761299),(1593,10551947455322220896270),(1594,123158188458017),(1595,9335052420824927109274),(1596,9297870667657008095262),(1597,9799065738),(1598,1085489569544609990),(1599,41377211416037469320923458104017076246),(1600,4990044759108075033841701747089430),(1601,1117025214578606253),(1602,8264825944946160115767),(1603,309519768837001462063827255318),(1604,1053962172860981386),(1605,130304208887976),(1606,1089973926375932043),(1607,127005942538390),(1608,132506721820814),(1609,1135039063399309484),(1610,9076838535089524097190),(1611,129207784661162),(1612,981886983817388059),(1613,1013431426757140633),(1614,129204025663563),(1615,8855446083757739163790),(1616,11437499272096421175334),(1617,19647221536757595215470614),(1618,100065759912075),(1619,132506050961550),(1620,1085493967590776966),(1621,1013431976445870237),(1622,5132029055486026292725939445563596),(1623,128108541304966),(1624,128658297274458),(1625,126458401448070),(1626,1121528814205796553),(1627,16711925943),(1628,129207784546474),(1629,128658297061440),(1630,1540279456575709215),(1631,16510623963),(1632,2066283061724913590286),(1633,1139543212648104124),(1634,8965964399369407144070),(1635,12617998506),(1636,12617998509),(1637,9335169527061367193780),(1638,8191196629278802469006),(1639,102816283992218),(1640,9076892588182670459046),(1641,102816753819818),(1642,12416532649),(1643,102816753746090),(1644,1042415336883305605417190965270),(1645,1085491219483164841),(1646,121510666330258),(1647,1139547061341700269),(1648,1139539913509134509),(1649,139103993348269),(1650,102815948292238),(1651,842272097640333454),(1652,1135026963334570077),(1653,67404514350052444946505878),(1654,8264843959342521901081),(1655,9150287705671201398812),(1656,9150566928848098377817),(1657,15532703502799469027383),(1658,8264979100320718872634),(1659,139104396075240),(1660,999886538786652295),(1661,9297978721614351261750),(1662,1121531562649239721),(1663,1139547609620979900),(1664,1139544860841803964),(1665,1139547611231781052),(1666,1094497319091937461),(1667,129207784521915),(1668,1135028616763613340),(1669,129205167136937),(1670,136902151053472),(1671,128657693171867),(1672,9298244508215709892774),(1673,614092012926716692373922341045),(1674,9003105606939358675099),(1675,1892487),(1676,10134601863),(1677,1237127),(1678,15503655095),(1680,128108608643242),(1681,15906332845),(1682,1053942929327112222),(1683,132506923581613),(1684,75264709168105197135134887),(1685,128655344214185),(1686,9335174030658108874934),(1687,1139543212379873501),(1688,132506655137993),(1689,136905372827879),(1690,128658297323616),(1691,8892344075504718643412),(1692,83566574952471),(1693,129207314825370),(1694,8265136729060818509976),(1695,1139544860908757149),(1696,9298140884736309698590),(1697,1094503917571219657),(1698,1121531562649469097),(1699,139104060145757),(1700,74357535124981968016826515),(1701,11806758473767282212896),(1702,129207314808974),(1703,1139543211977146568),(1704,1116994972370542650),(1707,136354475475033),(1709,75264709154589447296557222),(1710,139101174431917),(1711,1139516820946321576),(1712,5111783787408652625982233968566452),(1713,100617394946215),(1714,8855446047466539458593),(1715,1950136708004012058),(1716,8892344075503443116185),(1717,15637749902),(1718,8634076145473603879050),(1719,1135044011470176425),(1720,1053967119455453351),(1721,846779544618852486),(1722,134705946517685),(1723,9187582063122851659957),(1724,1013430323420307610),(1725,123159866613912),(1726,1035927981128769670),(1727,2015451),(1728,136905372827849),(1729,837756402579759239),(1730,8191106557836413485191),(1731,999919524135018579),(1732,128105185640590),(1733,34760196392146836987838493),(1734,129207314366606),(1735,9150454358654328348824),(1736,128106460790951),(1737,139101174431925),(1739,9335147005211651268781),(1740,130305752514731),(1742,86871888822305),(1743,9076888057641853968553),(1744,138554573111420),(1745,11584825526706189361181),(1746,1117025214578221223),(1748,129204697260200),(1749,8634112176468639711403),(1750,549708248927772505289469345818),(1751,86871888109601),(1752,119857237205085),(1753,16510574751),(1754,129207382007889),(1755,1878051628255887386),(1756,1121531562716274869),(1757,157785422086166),(1758,9298240006267967209642),(1759,11585118260681968443421),(1760,131956831895610),(1761,103371422700243763445039126),(1762,103372086810108639601950742),(1763,1414234198319259698),(1764,8043492070650799120522),(1765,15772000422),(1766,1013430877135913114),(1767,8892271984371414827160),(1768,8486340029207381065789),(1769,1085491220153868441),(1770,103366643605651),(1771,1085496718383669419),(1772,9335169527061702738093),(1773,10588976090494949449784),(1774,9150404784419448447030),(1775,136902151209129),(1776,65893947393870761792094364),(1777,12618090910408165810201),(1778,1035951623917617313),(1779,15772123323),(1780,120410617757850),(1781,1841989291971141638),(1782,1099011913835569335),(1783,102816283992203),(1784,1121529912375124149),(1785,1108012514275680434),(1786,309521584070576447957808676896),(1787,120409073991835),(1788,1058472370967806152),(1789,129208119943337),(1790,11437499272096421175318),(1791,1139513522210095258),(1792,1107986675685204118),(1793,1004403333560213654),(1794,103366643785875),(1795,352295),(1796,86446239585456102966550542),(1797,128658297012282),(1798,3039519),(1799,1139543762806513837),(1800,1053944578930172039),(1801,711654509138894875),(1802,86445058993852977741291542),(1803,837756402310529047),(1804,100065758928919),(1805,11621863147636018077725),(1806,1396146674501730335),(1807,9335160520411197169845),(1808,1445685719103430682),(1809,11806208974138932191257),(1810,94911671576630870917136428),(1811,1121523315305357481),(1812,16309346529),(1813,11342561415),(1814,1013416029702013070),(1815,11806461196059701379097),(1816,1139547611231649980),(1817,9150639030980477968522),(1818,1837537373954220104),(1819,74355800923858063028699251),(1820,846779546430816403),(1821,1324114368224616471),(1822,74962477695182193261068430),(1823,1392779),(1824,20771641845889830796681256536807456778),(1825,1360007),(1826,1499271),(1827,12953542829),(1828,792349332072929274772731658272),(1829,1121530463808970936),(1830,1121529913650503849),(1831,9187564042676088766672),(1832,1826846),(1833,132506923409578),(1834,9076892583233995554962),(1835,1896107256035295254),(1836,128108541165738),(1837,1359887),(1838,126458938482893),(1839,616568497062287809880083726488),(1841,12953493683),(1842,1139543212648358057),(1843,139104395567261),(1844,1108012517094580390),(1845,9187586567821923459253),(1846,132506990682324),(1847,1139543211708735677),(1848,15503646777),(1849,1013431976714764500),(1850,12765583798204147130397),(1851,13651113095330942828587),(1852,1392655),(1853,10552303272130255257631),(1854,9187586561772730384537),(1855,1013430877135978650),(1856,136905372737737),(1857,11843327642267988451354),(1858,1121528813870080173),(1859,13023919262985399754778),(1860,15385102504420222361626),(1861,16175046873),(1862,11806956639297712128032),(1863,32945147266580683985862662),(1864,14020088509750865256508),(1865,9187491980683266064544),(1866,213862125977699),(1867,9335174031208602861721),(1868,73753441132048326315131060),(1869,1139544311153205436),(1870,1013431976714698841),(1871,16175136993),(1872,139103321710745),(1873,129758144315565),(1874,14966988966),(1875,5132063721130307070606631761248429),(1876,128655344107686),(1877,139104396083388),(1878,9187586552975228051622),(1879,1107989424464371878),(1880,33853944816841031007215656),(1882,129207313866835),(1883,10551803340134145040398),(1884,9150404801458388541468),(1885,13651153631026661253170),(1886,9298276025712023183453),(1887,9298244509318241542315),(1888,1666395641519759410),(1890,15503540359),(1891,319503),(1892,12214067223),(1894,70427898814747242390536340),(1895,2066283061724913590298),(1896,819740896169000983),(1897,76171514222288357196923049),(1898,119861331779739),(1899,1860035030119014431),(1900,1121528813870096557),(1902,8892384607901230694598),(1903,86871620378763),(1904,1288108112200597535),(1905,16643792985),(1906,1585403414786572320),(1907,1585333595798208544),(1908,75264524606063026254479529),(1909,139104395853997),(1910,102816485367922),(1911,75264709168096400438132888),(1912,37783175050993312446283798),(1913,11806974655895244832800),(1914,10201342041),(1915,9335174032858675585177),(1916,9335174020214291865753),(1917,9335174031210079535316),(1918,3579078226247946592285),(1920,9335137985368885264541),(1921,136343804387383),(1922,1540340481685938264),(1923,100063678832697),(1924,136351656190009),(1925,9298239962829606625341),(1926,8043586647342552670351),(1927,8855419025868774957083),(1928,12802450232314786193422),(1929,1121528813870317752),(1930,981884780364947479),(1931,10552519497137359413270),(1932,6863008500583537827867),(1933,9187564038827596390553),(1934,1085495069049110694),(1935,601707171629732782909924196505),(1937,1121528814138876077),(1938,100615582834826),(1939,9187586567820849619097),(1940,1917158),(1941,13872496536165609381943),(1942,9187564045425673183385),(1943,13651108582384392953911),(1944,1135039612953886909),(1945,9298212975316300472413),(1946,1139547610493157490),(1947,11409866898),(1948,9335052420824926757018),(1949,12654876294568583880726),(1950,29319808829438023770046493),(1951,86871888371745),(1952,9335151511563211907253),(1953,1094498969231794357),(1955,10551974491763392094230),(1956,16175169741),(1957,9335147007963584495797),(1958,869289297358069913),(1959,626472924587570515497180397720),(1960,626472924587480423713155227800),(1961,8855301930079440609313),(1962,1950076232918024206),(1963,711654513232846881),(1964,9150566947541339070491),(1965,9150422813660022513722),(1966,1139543212648317115),(1968,1134990677303369817),(1969,8892393581561353830552),(1970,34759975017691208860557334),(1971,1117024664016519257),(1972,9298140900131283918875),(1973,623996740063539188497021026335),(1974,136355549888632),(1975,76473745663680668939780263),(1976,1135039612953878697),(1977,8043618171433854951451),(1978,2535600816706162261670368614023197),(1980,1080947480969617497),(1981,999887088878067851),(1982,837753100084912186),(1983,702645111263797276),(1984,75264229494203688565768344),(1985,63145348291007673556275872826944610333),(1986,106114483224733),(1987,1099011915513651410),(1988,72846488503912025881739420),(1989,626470506366906331124838400156),(1990,230281935322067132098109628426),(1991,1562782060006227994),(1992,11585046203638290464813),(1993,16644243545),(1994,1117025213705937063),(1995,1117015865373171770),(1996,136355146301553),(1997,14966907046),(1998,9150566911255912357917),(1999,8302034746649475285145),(2000,981871590654828571),(2001,76171182140359338062487722),(2002,8486484144393913065499),(2004,131957100626103),(2005,136354877866097),(2006,136355549855864),(2007,131956831944768),(2008,131956832206944),(2009,1008908579233275962),(2010,1035911485299933273),(2011,1966310),(2012,806231204919697542),(2013,1925259),(2014,126454441320478),(2015,138554170458236),(2016,1058467972988493971),(2017,34760196392146835175874582),(2018,129207314882761),(2019,103371201222221288081719318),(2020,8486367051903113371681),(2021,1094477526070108243),(2022,14832787611),(2023,1094498968963309715),(2025,127008761233591),(2026,37783396492986988106031126),(2027,194069708455958),(2028,8228072115124017766550),(2029,1017936124017287282),(2030,17833722122377505240506397),(2031,34758794281953104350142493),(2032,34758794281953104350142490),(2033,170979964272662),(2034,9187564038826791084185),(2035,1932107468168167494),(2036,1558308699096301594),(2037,1139544860908789941),(2038,129204697235598),(2039,1121530463943196888),(2040,8929070911222122463402),(2041,940939006552453628518105317402),(2042,1418664121339207706),(2043,4543794599350173914218779511013524),(2044,1121530463943147730),(2045,9113745542833059266761),(2046,309521583664748076135027572765),(2047,1414190210337841178),(2048,9335169527061703041229),(2049,9335065933273478979741),(2050,27506087995559712257204238),(2051,1558308699163549722),(2052,1035952721482965170),(2053,106115490029721),(2054,104878779481598907503796255),(2055,129758144315435),(2056,224306882355276),(2057,124528251687765581851271193),(2058,1585320400517333017),(2059,1117024664621293710),(2060,72846451592388036992663606),(2061,8892344075504517251232),(2062,5821678026451759021184166929186847),(2063,103371201177208933120147526),(2064,9150449853946866901047),(2065,8633778846318163386395),(2066,34759864256161974921388054),(2067,34759864256161974921388057),(2068,2015391),(2069,819749151097159819),(2070,15772434571),(2071,1139543212648259793),(2072,1058467972921237646),(2073,37480131907821365780611100),(2074,76473487305652255388516522),(2075,3025581310300999901198),(2076,1540350927046377494),(2077,9298167939323516395550),(2078,129758144512187),(2079,4868318081494279149040043334828054),(2080,106115221414041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456980,get4 s2456980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa262ff82890531 0x5e268fc5fd1a89 0xfcc76b4d459baa 0x35566d787589aa7) (w 0x3fe267ec5fd19f9 0x13a40be4d598bba 0x226626c88989b2b 0x8fa6cdc6051be5)) (q (w 0x12d45f2423f857a 0x369e26c890e97cb 0x3fea57dc4d515f5 0x136467c4385870a) (w 0xe0626a83809b5f 0x356a6f9c5ff1d59 0x192c23f4d5b8bfe 0x3986691903c88ff))) (q (q (w 0x2a6239ec4d10e79 0xb547744af795ee 0x2f162748bc49d5b 0x3a9a2a0c5fb0a81) (w 0xb46594ea78646 0x3b0e26990029d67 0x72735c5fb1cd5 0x6d4756401d8c12)) (q (w 0x12de26a84b69d5b 0x39a21aac64b06a9 0x6e47534e698c96 0xa7e302829e9d4f) (w 0x2f224bfc4d112fd 0x2e9a765c1110076 0x8742c14ed78a62 0x17342db85ca9db7)))) (q (q (q (w 0x17360348e2a8b6f 0x13e267cc0c119f1 0x2c3c21c4ee98a72 0x222e2fd888a9dff) (w 0x34547e685b50b8d 0x16d618d82f513ee 0xcd268ac4450e69 0xf0c681412f825e)) (q (w 0x14dc5ad835b0c8e 0x1e7219ac5dd0a72 0x227c77349cd939a 0x1e845a187a49e43) (w 0x22f645e81c09687 0xd827a2cb5b0c8d 0xaac39a43618a0a 0x3d7e0d084ec8a0b))) (q (q (w 0x26ca7bbc1030f1d 0xca46014fa787f6 0x3ef67de87aa9807 0x1e227e6c9d90699) (w 0x122c2518487116a 0x3b6476b48b588ce 0x3f461e6864c9daf 0x111c7b084910ee9)) (q (w 0x1dda7fcc4e509c6 0x6ea676cf5719da 0x26f44094f5784e2 0xc0c60c886c9ff7) (w 0x1dd405487b690db 0x1e0c4c387c29833 0x3e12801c7ff1036 0xc945f84f85833a))))) (q (q (q (q (w 0x2e1c5228e08a087 0x41160fc8026970f 0x38267048f7302bd 0x1eba7b9c0a911b5) (w 0x40843d95047939a 0x1f7c1548814a043 0x87455b50498f7e 0xaa45b94ab79c62)) (q (w 0x297e52f815ea097 0x168c2d2855b1cb1 0x263e0d4898ea09b 0x6d427c8d711579) (w 0x9cc6368906957b 0x34fa122c24504ee 0x404c40b4d3f8bca 0x317c1a34d718f06))) (q (q (w 0x142c2d2504f93aa 0x21261818848a0a3 0x2fc56d82011e6d 0x2b6e6478d9b039a) (w 0xbaa53ac3eb14e9 0xfec11984751162 0x8fc42c800aa0a7 0x206282ac64b057a)) (q (w 0xba417583030466 0x1eec05b87a69033 0x10a440f8c06a0af 0x55e0ab875c980f) (w 0x41660bd8bdb10dd 0x2ab62f08aad0051 0x18dc61782130cad 0x195e1a1834103b6)))) (q (q (q (w 0xb9c17280411611 0x21d4000869a9613 0x1db415a87ae8003 0x25e1b88096a0b7) (w 0x129282cd05913a9 0x62c36944a58766 0x1b4e45889de8317 0x1c6a4d8c2331361)) (q (w 0x17ec326505d87f6 0x23241bf8e9ea0bf 0x3a7a40ec81d0ec6 0x3c442395061995e) (w 0x1fa43c887a701f2 0xfac38688789e23 0x207425684bf09a2 0x1eac80e8c72a0c7))) (q (q (w 0x3c442c487950fda 0x315425684c30916 0xf6402d83d3071e 0x134440e88c907ce) (w 0x231c6ce4f11a0c6 0xf9c62a8f1102f6 0xf9e261881d1192 0x1fba40ecd030ec9)) (q (w 0x375448347ef89a6 0xbdc78682f29a07 0x3c4626987529e1b 0x407607c8e130f11) (w 0x57246fc8df18d5 0x418e1fd8af595ea 0x3b42832c5dd1469 0x3826704816302fe)))))) (q (q (q (q (q (w 0x277a768c44b2025 0x1a0c35b8dfd15aa 0x17c256ac6850cc2 0x1c8435b89df1392) (w 0x419e01987549393 0x41a63ba82a70fad 0x1e1a78ccf190f6d 0x3ea2835cc731792)) (q (w 0x13445bd86490afa 0x2c441f34b7b8646 0x1db25bdc4d116f6 0x7427d4c7af0896) (w 0x60c3a741d18c0a 0x41be16581d0a0db 0x15827f5c2771fd5 0x1382690c5a11a42))) (q (q (w 0xd0c1a084e3012e 0x208c33d86c10dfa 0x3072838c3010d06 0x24861fd8beb1242) (w 0x1d9260ece0319d5 0x25f421c4ceb9bda 0x28626f6c6e311a2 0x2c82839cd33077e)) (q (w 0x2c86718890320ca 0x3a6a83ac4f70071 0x3b3c3d244c5898a 0x3f141ad4e9b8f72) (w 0x16c6004bab9756 0x41de1ba841c9f8b 0x369a56fcadf05d1 0x18046684da794ce)))) (q (q (q (w 0x41e6439826099a3 0x3bba590cab71641 0x17ec74b89031416 0x374c3a74e978bba) (w 0x265a83dc7590306 0x17c2806c3fb201a 0x350c1ad507d8ba2 0x36941144c3f987e)) (q (w 0x369601987589a87 0xffc6c184b31099 0x11d26c1c3571b1a 0xe3c83fc3fb021a) (w 0x1dec2c58778a103 0x39e21080e6a107 0x1d6c3b38ebb0ed1 0x12f460584ec9d77))) (q (q (w 0x1e046f187ae897b 0x20944154de38fe2 0x10fc7b2508596e6 0x2d960038b64a10f) (w 0x1e0c3d88f691479 0x9563018254a113 0xa5a073c42701cd 0x2a3a12ac29d04aa)) (q (w 0x22c5124a8f89aa 0x180c51f8e55011e 0xe7c6114a3f8496 0x22c0438d3a9847) (w 0x42360198d54a117 0x40da847ca9d0f09 0x148281bc35d00b6 0x1b24317438d871a))))) (q (q (q (q (w 0x266a317c6eb0dc6 0x321c36084350e3e 0x424e0628b64a123 0x36f27d1cfa30ac1) (w 0xf8c2764dbd9cc2 0x166c5b043e389de 0x227c5b94b618b2a 0x42560f882ea9cc3)) (q (w 0xf9484bc5710b45 0x426e0fe8934a133 0x354284ec2411ca9 0x3b6472c509f8332) (w 0x3a140134ed98432 0x3c32850c1b503ea 0x42844b08197033a 0x2c7c5d18317044e))) (q (q (w 0x2586019896703ea 0x4286609900b0375 0xc5c851cf0d044d 0x23d40ce819703ea) (w 0x138c3fb50a588ce 0x168c23983dd0a96 0x18dc5d2856901f2 0x208c48f87430dfa)) (q (w 0x119c31689570d06 0x429c6398ba4a14f 0xd2402d82fb0ea6 0x42847b881eb1ad6) (w 0x5ec0cb819d214a 0x18b4233896111ea 0x3fee2278ffaa14b 0xa843ae87670e9e)))) (q (q (q (w 0x14940d383190692 0x5ec852846712c2 0x252471950a58c5a 0x18b42338961214a) (w 0x304c1608026a14b 0xcc8528d6f0a62 0xb06316846712c2 0xd3c50d8b1f014d)) (q (w 0x18b44b082c1014f 0x7a402642c188ce 0x396410c820512da 0x2c7e4ce877092c3) (w 0x86461b816d0c99 0x3cc4019896113b2 0xb041a7862d0692 0x1f240c0879ea14b))) (q (q (w 0x153433282e8a14f 0x6045b187070f52 0x155c6db418189c6 0x15364358b870d06) (w 0x384c0c087a50fee 0xf748528751214e 0x8744ab805b0b46 0xbec233832b13b2)) (q (w 0xb041a4834f02f6 0x119c2a64b638c5a 0x1547a18c448a9b 0x89c6c8850b040a) (w 0x1fec2a6805b0452 0x1e3c3dc87fd1362 0x255c17d87a50fee 0x153670984670c5a))))))) (q (q (q (q (q (q (w 0x1e4c113805b0301 0x1d0c174855103e2 0x1bf437f8665115a 0x384c2a684e30e0e) (w 0x119c316895705f6 0x407405b8b488303 0x6043d987c90f3e 0x606233862d12ae)) (q (w 0x1dc421f80a51631 0x1e7c3cb88131c2a 0xcc3d987c90f12 0x21ac2ab87a88f2f) (w 0x29940f8822700b6 0x1e5c709854d05d2 0x1a2433288ad0e06 0x18dc3a587410e92))) (q (q (w 0x25942d18e110ad2 0x5ec17d818107ba 0x255c13c8533069e 0x3dc45b181bb064e) (w 0xcc1608f3112c2 0x606233862d0692 0x65c47b902b1c65 0xd3c01984670302)) (q (w 0x60631683491e62 0x9c10280051af9 0x6046b785311db2 0xcc31683491e62) (w 0x119c64441818582 0x1ddc0868f728a9b 0x1e5e3d287c90f72 0x1e5c3d6806f1c15)))) (q (q (q (w 0x15341db8c171102 0x119c0de8d910442 0x187416b82c10542 0xd340bd81f709f2) (w 0x86c2d183dd1db2 0x29dc01985311cb2 0x3f44114454d8302 0x396410d85a30a9a)) (q (w 0xcc2988a770c32 0x7fc6de41818302 0x35a45018b508a9b 0x406c44a4797899e) (w 0x1eb61c78a648f53 0x3c723fdc44f0b31 0xa124b0c535038e 0xb4473e49b18556))) (q (q (w 0x29743124b518c96 0x297632581ff19a6 0x7cc2b6869f0e2d 0x144628883d883e7) (w 0x3aa13dc44b04f5 0x68c1f1469f94aa 0x260c278471789a2 0x316c544498389a2)) (q (w 0x2bce0da8af296c7 0x159a690c5731a41 0x23a26b4c227079e 0x1541db4d7d84d6) (w 0x14c43894db787b6 0x36f67c28f4c8e27 0x172709c19d17b5 0x18145c14e338032))))) (q (q (q (q (w 0x73400e4e7d839a 0x36441ec4ed98396 0x2d8c3864d918452 0x285c520856696c7) (w 0x36466c885a49483 0x146a78ec2fb16c5 0x17f450c85310796 0x3d0e1b18c7c8797)) (q (w 0x1bf421d897909c9 0x25e6342882311ba 0x7ca7b9ce650375 0x11cc10680450756) (w 0x2ddc36088ad1092 0x21260d18f9e83e7 0x5727cfc1030f15 0x15a42d14ecb9d96))) (q (q (w 0x2bcc2d24a2d945a 0x3cc46c789669fa3 0x194c5b94d8f8066 0x73414446538606) (w 0x2d2c5148464a037 0xc746ea44658ade 0x334666887649697 0x3756246848f0d21)) (q (w 0x17d246bc8d70ec9 0x13f475382dd12c2 0x2fa65f485809d4f 0x59c03288731209) (w 0x7ac4d785a4a03b 0x16d413b85e305ba 0xd247238a770066 0x40ae18d8cc705e2)))) (q (q (q (w 0x1a144198a0f0ecd 0x40ac2c085cf0542 0xd247238a771bce 0xc6c1a6817b02b6) (w 0xcc60b805b01e2 0x161c3bd415b8ea6 0x379c815815b0efa 0x30043aa415b8636)) (q (w 0xd340bd82310ede 0xcc18d83490542 0x16c0ad89050ea6 0x6ec2f285b482b7) (w 0x5ae0b581e505e2 0x5ac114901d02b5 0xd247238cc703fa 0x391c447831b069a))) (q (q (w 0x16920adc31b0692 0x5ae0f581e51d4a 0x6ec4bd8d3d1fd5 0x223c1a684d902d6) (w 0xf6a0b5c31b0692 0x69a2dac2290a32 0x343c0a385b502ce 0x3a9c4bd827713ee)) (q (w 0xd340b5864d0c0e 0x3fc40ff8be9111e 0x56c1a480331a5a 0x9dc4fb41478636) (w 0x7ac30381bb1a5e 0x2fa40a38e9f1236 0xcc6968ff103fe 0x51e18d815b0692)))))) (q (q (q (q (q (w 0x56c0a381f518ad 0x17f428e41478066 0x1df405687be82b7 0x12b42688cac82d7) (w 0x1dd422587f08a3b 0x16d621d843d07f6 0x37123b7cdb109c1 0x40fa482c777015a)) (q (w 0x5ae3fc816b10b6 0x23604685b913cd 0x1d922dcc8d10ce1 0x12b473f49e796a6) (w 0x13441f587a893ef 0xf5e1f583d68f53 0x3b7256acad502b9 0x2d4e2a2837f07d2))) (q (q (w 0x26ca5f4c5e51e81 0x27e24e4c9c90916 0x222c3b240218042 0xd340538f309117) (w 0xeee1dd86ec814f 0x417c3b249f98b06 0x343e1e78912995b 0x1f725eccbd90ec9)) (q (w 0x12fc28e49fd93fa 0x34b62fd8f268a3b 0x34f648f87431fe5 0x33226d8c3b50365) (w 0x1dca6e2c1bb16b6 0x41b43a94ea59662 0x11e05080469d4f 0x1cec6358fcb141d)))) (q (q (q (w 0x1d9412588310dd6 0x43418182e68143 0x17e42f38f8698d7 0x8cc1518b088bf3) (w 0xb1c5cb4f2783b6 0x3d0682a81bb172f 0xbaa556c4f71559 0x180c3b24917922e)) (q (w 0x17ee2fd87648c07 0x1d92120c2410ec9 0x17843b24247848e 0x179e2f387648bc3) (w 0x1d922f2c5e50ec9 0x170c3b245c58b8a 0x171e2e387648b87 0x1d922e5c5cb0ec9))) (q (q (w 0x21cc3b244f789ee 0x13f62d384fc90e7 0x1d922ddc5bb0ec9 0x16fc3b245bd8b7a) (w 0x94e2d382528b7f 0x1d922eec5dd0ec9 0xffc3b245e38bc6 0x100e201876487ff)) (q (w 0x102a203c5a7080d 0x169c206440b8b4e 0x10162028764881b 0x1d922e0c5c10ec9) (w 0x169c30346018c02 0x92e12587648c0f 0x1d922f9c5a70be5 0x93c3b245df8bbe))))) (q (q (q (q (w 0x9361268764849f 0x2782343c6870ec9 0x169c27d49e18b4e 0x28362d38a0c89f7) (w 0x1d9247fc8ff0ec9 0x2b043b24a1f943e 0x2b4e56987649583 0x1d924eec5a713b9)) (q (w 0x1cfc3b248399072 0x2b4656887648e7f 0x1d925a7c5a7169d 0x2e143b24a6394c6) (w 0x2f465e88764970b 0x1d9255dc5a71575 0x169c5fc4c399872 0x2dd65ba876497f3))) (q (q (w 0x1d92608c5a71821 0x2a2c3b240298052 0x28c651887649517 0x1d92646c5a71919) (w 0x31b43b24c6198c2 0x27ee4fd876498db 0x1d926ecc5a71bb1 0x2cf43b2466f8cde)) (q (w 0x332e2d38cca967b 0x17d2273c5a709cd 0x169c60a45f58b4e 0x38a67148764982b) (w 0x1d925cfcb9f0ec9 0x387c3b241fb83f6 0x38c671887649c3f 0x1d92481c9030ec9)))) (q (q (q (w 0x2ba43b24e559caa 0x2ac6558876495d3 0x1d92255c5a70955 0x169c4b14e4d9c9a) (w 0x3c7e78f876492c7 0x1d92440c8810ec9 0x10643b24e999d32 0x3d2e7a587648833)) (q (w 0x27ba6b0c5a71ac1 0x3e1c3b249ef8b4e 0x383e2d38e0e9f0f 0x1d922a0c5410ec9) (w 0x169c6cf4f6f9ede 0x3f2e7e787649b3f 0xe1a5f2c5a717c9 0x169c0e443878b4e))) (q (q (w 0xe062d383808393 0x1d9201cc0390ec9 0x33143b24bf197e2 0x2bae5758764998b) (w 0x1d92555caab0ec9 0x365c3b2457f8afe 0x2bbe57787649b2f 0x4002606c5a71819)) (q (w 0x169c7f84fcf8b4e 0x3bee77d87649fe3 0x1d926accd590ec9 0x249c3b248019002) (w 0x37c66f88764924f 0x40d223fc47f0ec9 0x39ac3b24ff38b4e 0x344e68987649cd7)))))))) (q (q (q (q (q (q (q (w 0x1d92682cd050ec9 0x169c215447788ee 0xcd619a87648857 0x1d92370c6e10ec9) (w 0x169c4d64a25944a 0x16de2db8764935b 0x315a5fbcbf70ec9 0x105c3b24c578b4e)) (q (w 0x2ade55b8764882f 0x1d92800d0430ec9 0x34fc3b24c039806 0x91612287649a7f) (w 0x1d9240cc5a71031 0x21b43b2501da0ca 0x1316262876490db 0x1d9274bce970ec9))) (q (q (w 0x41d43b2502ba13a 0x30fe61f8764a06b 0x424a5b2c5a716c9 0x2c843b2503f8b4e) (w 0x410e83c87649643 0x1d9251fca3f0ec9 0x169c5204d839b06 0x3fbe7f787649483)) (q (w 0x1d922d3c5a71209 0x2fa43b24905980a 0x3016696876497d3 0x1d922fcc5f90ec9) (w 0x3c243ac4765955a 0x34b626884ec955b 0x5cc784c11302ad 0xd2282fc4d902f6)))) (q (q (q (w 0x1ff276bc4e91dae 0x6d44b44f9d9f3a 0x419659d87fe92d3 0xba23f0c2a90fc1) (w 0x40c24c830b0aa2 0x386e70d87088aa3 0x41b602f8201044d 0x2a08ac115121d)) (q (w 0x359c38350759ef6 0x23446fe4d6789c2 0x9c417a50798d82 0x54a138c1b9040a) (w 0x54e32486470af6 0x424e3f384450fe1 0x138a425c84b09c5 0x1e642498f3d00ea))) (q (q (w 0x42763e987fd0fc6 0x42963de85870f7d 0x237e51e83fb11bd 0xd641cc84b5169d) (w 0x66c0cc884e8733 0x1af42528632896b 0x51c3e144a58ba2 0xd64218838a969f)) (q (w 0x31260bd8c488717 0xd02853c4f708ed 0x1d0c31950a985f6 0x12f460d50ab8d86) (w 0x1eea25ec4d10342 0x42942c4854d09ee 0x13dc2a64c1b8f7e 0x1f248108d14a15b))))) (q (q (q (q (w 0x180466f50af8fa6 0x2b444d78eeaa163 0x207c6ca50b38afa 0x15f4475853b0b3e) (w 0x168430d8d948b3f 0x167c2be8a470c37 0x55a85accdf0b3f 0x277a85bc17b0e7a)) (q (w 0x135463b80f11fea 0x109485b8db30ea6 0x30dc4758a4713ba 0x86419982fb1c1e) (w 0x42d42be85a11672 0x2776859859f1bb2 0xfac2e78f9711a5 0x40847378a47216e))) (q (q (w 0x9fc4ee87d30f8a 0xccc19182fb1c1e 0x42cc2cf8dd91dd6 0x27761998dd88b3f) (w 0xfac0bd88fb02ad 0x332a4eec9dd1dd6 0x3aaa59cc1b90646 0x12fc1ad4c778afa)) (q (w 0x15f45698e6c897f 0xccc19681571997 0x1162199c9dd18ee 0x114e0bd8453123a) (w 0xccc2748e6702ad 0x1164268845288b3 0x68c7c544538666 0x6e43248d5d05ba)))) (q (q (q (w 0x23ec274857d036a 0x3bf43cf4459865a 0x1e243e387c91f66 0x167c13f8458923b) (w 0x149430949dd9cce 0x7de0fb8e3e98ef 0x6d46aec1f5004d 0x20164028bc49c7f)) (q (w 0x3652736c3231991 0x320c30d85a3175a 0x23c4724461b8afa 0x320e7cf87d6975b) (w 0x1f22699c57d1a65 0x190c2458d2f09c6 0x20cc381860f0b9e 0x1f141a086c50d8e))) (q (q (w 0x168429287d32042 0x3dde7bb87e69cdf 0x1ad438189df09c6 0x3a1a7c5c6c10d8e) (w 0x1f5c3c584e30206 0x3a1e7c583411c92 0xaa47c5c1030fe1 0x19944ef8c831d72)) (q (w 0x3a1c47884e30e0e 0x39bc2458d2f04fe 0x376417d8eeb07ba 0x167c7338d331672) (w 0x15f422989dd0c36 0x20d41a04d2f84fe 0xfac77548358c1e 0x1f5c67987e69d0f)))))) (q (q (q (q (q (w 0x277c23d86b90fe2 0x11ec47b8fa088f7 0x34bc52385cf1d0e 0x16841ee85251cde) (w 0x2ce417d82191dd6 0x9fc30d8d331bb2 0x399c229859f0afa 0xaa441a447b93ba)) (q (w 0x20d67c587988c37 0x2ce655b8e8b1b29 0x138c47b85e315d5 0x1fc47ce8aeb935e) (w 0x2baa679c3dd0f32 0x33cc30d87d715ce 0x277473384530b3e 0x168c1ee85a10a4a))) (q (q (w 0x15f48588eab0432 0x186c3ec4aeb88f6 0x16842928aeb0ffa 0x2ce44ee84530afa) (w 0x2b6430d4aeb88f6 0x114c2be8e6d0fa6 0x39b43e24ad995d6 0x2ce457589dd15b2)) (q (w 0xf744504ad988f6 0x2ce481085a30682 0xc8c2be87c50f92 0xb9c7958c829143) (w 0x1c0467986651066 0x122c45084e30e0e 0x8c41ee845313ba 0x168429284230b8e)))) (q (q (q (w 0x168c1de84c91106 0x190c5d090b11cce 0x2b642e7859f0afa 0x3a6a575c27f08f6) (w 0x2bac4788f7711ee 0x132421185c70462 0x220c85885a3077a 0x122c733859f1142)) (q (w 0x173c5d0857d0c86 0x114c4ee847b15b2 0x332c23d8b3904fe 0x27b41f343bd88f6) (w 0x191421788c907de 0x15f41de82fb0c92 0x1924322842f1f12 0x167c73383bd05f6))) (q (q (w 0x15ac31b43bd8afa 0xa0c71d8280885f 0x1364162907488a7 0x1fd40c68fc90f22) (w 0x6363ed817b0e7a 0x115c5b789af1251 0x201c3bc8d9508f7 0x1de2264c2a9054e)) (q (w 0x1fd47e4818f0fa2 0xcf40bd818d0e7a 0x63e2bd8f48831b 0x3f0c0dd83310f21) (w 0x13543238a470fd2 0x3564745843f196e 0x189429e84f90842 0x63c0558bd50bd2))))) (q (q (q (q (w 0x15ae2ff90290f4e 0x63c2b58a0b0fe9 0xcf415a880702fa 0x13243dd82a1031a) (w 0x6ec2be85a082fb 0x15ac16482bf0c42 0x282c3fa8b6f0ef2 0x42a468044c9831e)) (q (w 0x23bc38387e90d92 0xcc45ff456b89ca 0x1f2c3d38fdf0f22 0x6ec30b8b7d2052) (w 0x15ac1ee86a50b4a 0x13243dd83bd015a 0x10843fa817d1ab2 0x2f5450587790bd2))) (q (q (w 0x63c745895516de 0x365421f818d09f2 0x5f640584e90fb6 0x21ba0c6c58b0f75) (w 0x5ec580418fa09e 0x13a41998347065e 0x249a199c86f13aa 0xdf464a44c98a6e)) (q (w 0x15ee68b800a8ad7 0xd32310c6e92071 0x130c63a832f02f6 0x24820c4c1891143) (w 0x40c056897301b2 0xcc3aa81470eae 0x12b43ad81890916 0x18fc29b8a5281b3)))) (q (q (q (w 0xa84155834b0f32 0x10fc2e786688207 0x2f1c5f58ec10f32 0x1ab435486e90e42) (w 0x8cc1f381031bfa 0x23240a380ad0f12 0xcc3aa817b01b2 0x2284256875b0312)) (q (w 0x24c43ae40d98e9e 0x23e206cc8a101b2 0x5ec1a5832d0652 0x24b2081c15701b2) (w 0x55c08182d3059a 0x2312081c0d902f6 0x3640bd84bf08b6 0x2faa06cc1030976))) (q (q (w 0x101a081c3fb1246 0xca47a741898842 0x174438d44078bd6 0x37f431086ac88b7) (w 0x12fe7c281ba8977 0x1f24310c0ad1bf9 0xb8c2d9463f8f72 0x154c364871f0682)) (q (w 0x10c45787070dfa 0x11141fd8ee714d6 0x1c6e0ff84fc8cd3 0x192c28d8a5d09f9) (w 0x23260938c8c9143 0x1e52396c2ff0e59 0x18d247cc7cf1e7a 0x10fc3aa8beb0466))))))) (q (q (q (q (q (q (w 0x1940e7822a9243 0x1b4e3698e749247 0x249e230907306b5 0x3bfa496cef50eb9) (w 0x18fa4aac6e70916 0x2f84559463f8d5e 0x13842d349739e26 0x1f624eec6e90e06)) (q (w 0x41a415383fb161a 0x29761fd8b0c948f 0x146a56ccb8f1cbd 0x3af43fe4aeb89fa) (w 0x2ce626c8b109603 0x48c63882211a89 0x73c464800b138e 0x271e59c84d9038e))) (q (q (w 0x8a259cc2a90681 0x271e4e38b8f80d6 0x1dcc3f283fb08b5 0x1bac3648b390fae) (w 0x2f86644835d0b6a 0x1e0c2258ded141d 0x1b143a188330d7a 0x122c1a086c10d86)) (q (w 0x2945f087591202 0x5e442782fb02f6 0x48c6668d45058a 0x15ec464875500d6) (w 0x181446485fd09b2 0x23260ff88f682f3 0x23240bc85fd0ecd 0x39f44854179a052)))) (q (q (q (w 0x391449a88fd132a 0x2aba464c06b039a 0x23ca38dcec50e36 0x24440938ca5032e) (w 0xc546258228824f 0x2c091806b1a8a 0x23240bc81271a2e 0x2832093c9c709b2)) (q (w 0x1f920bcc3570a6e 0x401a464c21f140a 0x1d0432948fd8932 0x3c8459c46538d92) (w 0x24464688ca09203 0x16624e3ce450039 0x28361548a05888a 0x1032421c0611085))) (q (q (w 0x184a1c0c8ff0702 0x1fea471c43911c6 0x1bba3fdc7af20b6 0x1d5c78b86ef821a) (w 0x3a9c3ac4be18eb6 0x1bbe377882a97ff 0x32a625c58b0ec1 0x320e792808b1c8a)) (q (w 0x21bc26a84af07c5 0x32560bd8033211a 0x542665c03310dd 0x332a024c04900a6) (w 0x21ba0a8c17b09da 0x311c66e815109a2 0x8a20a8c033192a 0x254c01a80ef051a))))) (q (q (q (q (w 0x109c1ab8c47000a 0x3b7c031808b0812 0x51461d428d9906 0x40ac13e84f90292) (w 0x151464881bb0482 0x25740d489531a3a 0x51630183570066 0x52614884f91ca9)) (q (w 0xa3406f86270289 0x10942138c4707aa 0x22c20686030812 0x320c2688edf00c6) (w 0x24d40a4822a81bf 0x18c06f839f00aa 0x22c20686031906 0x2941c78be081bf))) (q (q (w 0x1d4c76f815107e6 0x22c64180df0702 0x37e64180df188a 0x37c26a839d1889) (w 0x16c41d40df9906 0xd741f9837b087a 0x21ba0a2c479073a 0xcc0a2908d095e)) (q (w 0x35546dd815c828b 0x51424380f1023e 0x13541ae803307e6 0x37c3a980a5073a) (w 0x5160c387de823f 0x1244638a8b0efd 0xcc0bd8d550ec6 0x5266dd8f168093)))) (q (q (q (w 0x13444fa83810092 0x103466e8c4707e6 0x126204842706b2 0x21bc1ae83f30291) (w 0xf4484d41498066 0xda4024814911fe 0x47c204840d06ae 0x32c1ae8753014a)) (q (w 0x2c06f808b005a 0x12604580df005a 0x22c0248d1b01a5 0x37e147881a8093) (w 0x17601d810500b9 0x47e464821f0f89 0x1fa20a4ca4d0871 0x1f8a0a8c7ed0b12))) (q (q (w 0x17ec590428d905a 0xe0641f84388523 0x10963db86ef0f65 0x10843f78d1b019d) (w 0x22c02481370846 0x13bc5018c46884f 0x33c0cc889109e2 0x12426c89990116)) (q (w 0x180c6d94427884e 0x13ac2118cdd0816 0x12421384d90116 0x246458183d488f3) (w 0x10842058e291d66 0x3240458479188e 0x1032064c049084e 0x136440588ff1b1a)))))) (q (q (q (q (q (w 0x11e6302891a8817 0x13b40b481650816 0x4dc1f584210846 0x136404584270192) (w 0x265402440c98092 0x31d4496814882cb 0x23fa0a4c3f307ba 0x2940a48afb081a)) (q (w 0xcc06484d90116 0x1d7402481650186 0x1a9c27140c38192 0xd641ca84088193) (w 0x33c0338d188293 0x19e024808b0186 0x1fe40b2c5870fed 0x102e045891882d3))) (q (q (w 0x124033839f13d5 0x1540308226884f 0x13644f340558746 0x1240a4805480c3) (w 0x30420584270116 0xdec02ac04900ce 0x19e024808b1136 0xf6a060c84307b5)) (q (w 0x1240b7805509b2 0x19c094895f00ce 0x3dea033c0490116 0x18402441298322) (w 0x10241ab8369081a 0x19e016808b00ce 0x19c26c808b0181 0x1682024c04900aa)))) (q (q (q (w 0x2b44d840558c32 0x31c067890e80cf 0x8a41028e110012 0x22e26c806b11ee) (w 0x13a46b7871303a5 0x371c11340c18066 0xc6c05341499bbe 0x173c2e340a7869a)) (q (w 0x208c770822882df 0xbd417d8b390d82 0x2b3470e8231037a 0x102668b8bf08637) (w 0x2344360834105f6 0xcd427c431b8636 0x5fc05b8ca2866b 0x162c030817c8817))) (q (q (w 0x236c3dc40618fee 0x1ddc57281bd0156 0x2dbc08682a10ad6 0x14c45d08333180e) (w 0x1fe46ca87a51c96 0x20741e1858700c2 0x1f9c2ee85fb1c62 0x372030c7c90fee)) (q (w 0xcce1d680db20ee 0xf0e2b385170455 0x1c9c206c2e31599 0x3142213c2a71c46) (w 0x192c29a8c6f1bae 0x3b5c7918a7689e3 0x14d678e8b388a2f 0xbec59788670c35))))) (q (q (q (q (w 0x16845b18c5b0a4a 0x304c6f346058ade 0x159c07890948d4f 0x20761cd8b9b0e4f) (w 0x6ea416c5df06b5 0x387c670883b98de 0x13dc30090ad03fe 0x15ce2b98ea2907f)) (q (w 0x210e2b98c4d0375 0x219e268851d09d5 0xcea448cc3914c5 0x13647bd48c99156) (w 0x24661808da2921f 0x30c0ae80f11a75 0x396c0b040c3814a 0x51c3ec49538d12))) (q (q (w 0x934005495d8ffe 0x134431d84ea92bf 0x26c601c81328c77 0x8a24f5c31d1c71) (w 0x2bfc0ae4a4d838e 0x2b960e6890c9517 0x2c2c1cd8275151d 0x121c241813084eb)) (q (w 0xcbc60a81ba8907 0x2bee53b8349064e 0x89c3ba82a11f89 0x2bec0fc8f850656) (w 0x4347d085890fd2 0xb841198ad5151a 0x1d946d48d688657 0x411257dce4d09ee)))) (q (q (q (w 0x352472d4aff836a 0xc9c6828b87188e 0x6ec0f88df11cd6 0xbec3258033004e) (w 0x2e42581ca770692 0x2c861708fa1148a 0xd6a522ca4502b9 0x14ec62384038806)) (q (w 0x9cc6dc8d050c4e 0x2752139c64b0bc2 0x2f862688ba189b2 0x1344114889b10dd) (w 0x7b407780ed00fe 0x192c68686870c52 0x2f8416c817b036a 0x117426c905880ff))) (q (q (w 0x2bca03fcbe100fe 0x3cd422b8a63066a 0xb64325901d0bba 0x71c7cd8cfc81df) (w 0x7b46b7880a83db 0x31644d240ef81de 0x36820f6c1b5036e 0x255c10f875d1682)) (q (w 0x2dc53d421f8eb2 0x1d743a983358eaa 0x87c04d815501e2 0xf0440f81ed066e) (w 0x2e9c1cb8a9b07ba 0x117c2e7800b16de 0x3cd40e181c5087e 0x271410086290c4a))))))))) (q (q (q (q (q (q (q (q (w 0x192c1138d6b0452 0xb6403f81b5036e 0x5560778e4d09b2 0x6dc6f388c92085) (w 0x162440b41ed836a 0x37044368da0843f 0x1d7432587531f5e 0x7b6726875b03da)) (q (w 0x173c31c84e10ffd 0x15a43a186fd087e 0x1a0c41186871a52 0x255c835890d1226) (w 0x1d4c0ce82fb0672 0x7b40198b710692 0x1d6c0da81b70c96 0x3bc72682d900fe))) (q (q (w 0xf3c031806900b6 0x13640aa83cd0d4a 0x1d4c5c38dc083db 0x191432182fb165e) (w 0x243477d81f10ab6 0x3dbc22b845f0446 0x1a940f6901d0bba 0x192c0aa805b079a)) (q (w 0x393426c82d900fe 0x88a077c4d101de 0x3bbc32181558ab6 0x17742a08ab11ede) (w 0x3ab416a80330c96 0xb660868a4483db 0xcde11181f11b82 0x7c411383cf0ac5)))) (q (q (q (w 0x35ec2c28dc105b2 0x1d4c60b83370d0e 0x6d40db83390326 0x3ab416a807f0eb6) (w 0x39346ef82fb1a1a 0xcc07784d103da 0xc640b681a683db 0x34346ef81ed138a)) (q (w 0x69a0b6c4d101de 0x34346ef831909b2 0x202a0f6c0ef09a2 0x3ab40db8abd1a3e) (w 0x3cd20b6c16d03da 0x1a920f6c5411dd2 0x118c2148b230792 0x40746bd85210ad6))) (q (q (w 0x7b40f281eb0c96 0x3bea0f6c0ef09a2 0x13e219bc64b1872 0x192c80e833703da) (w 0x28a42ad8cd483db 0x192c80e833703da 0xf047b782228783 0x30fc19b8a290ab6)) (q (w 0x13446bd81ed17ae 0xf06325901d01de 0x10a636083410eb1 0x370460b882b0ea5) (w 0xbec214882309b2 0x3354685855b0c8a 0xe2479a82a10592 0x2f5c61f83c108c6))))) (q (q (q (q (w 0x17746bd833703da 0x1fc3ad864b203a 0x7b60b684d101de 0x1d5426c885d0ea5) (w 0x342c19bc8231b82 0x35ec61f807f0eb6 0x16821e0c0ef09a2 0x7ac01483c102aa)) (q (w 0x22420aac61f03ca 0x136460b43c18c96 0x14841ae86e30876 0x3bc325815509f2) (w 0xf040f281eb087e 0x161c40b41558c3e 0x5a427088131e66 0x10fc0aa86fd12d2))) (q (q (w 0x1d6c03f84d103da 0x99455f88168853 0x37406d86a506ea 0xd14247848d07ba) (w 0x138427280ad1666 0x9963ff87830fca 0x1f645b98d0b0f91 0x1fc3ad82651026)) (q (w 0x5b40f684d101de 0x204c3e142658542 0x10a413287b908bb 0x55436086710dfa) (w 0x10fc0f6807f0eb6 0x33f4405415589a2 0xcdc68789c484cb 0x32d41be8265187e)))) (q (q (q (w 0x18c423185690706 0xe0e6bd85cf0bbe 0x7a427c890d066d 0xf0431285390a7a) (w 0x1bf437f87430706 0x10fc32584911026 0x1fc07784d102aa 0x3b4c3fc41e98eb6)) (q (w 0x1fd40da864b0b12 0x118c1be8cfc866f 0xe0e29c86250bbe 0x55432581e9066e) (w 0x7a607784d103da 0x13440aa864b0705 0x3b4c40b433781de 0x20240da864b0b12))) (q (q (w 0x7b40aa81e9066e 0x7a60f6876882ab 0x192c12680cb1c01 0x55472280ef0592) (w 0xcdc0e18298866f 0x13640aa82c90c96 0x2024726881082ab 0xcde40b85890b0e)) (q (w 0x2e541a289a90ee1 0xe0e40987070d92 0xe0c3ed8e4d0fb9 0x16243a186310b2a) (w 0x124440985870dfe 0x1fdc72687f48707 0xe0c214c5870b12 0x2d844534383866e)))))) (q (q (q (q (q (w 0x111c3b9853d8606 0xe0c21484911efa 0x2edc3e74383866e 0xe0c49e87f90fbe) (w 0x224c3184337866e 0x10a624888130707 0x173c19b89af0d49 0xcde3258a350bbe)) (q (w 0x161c40490ad1021 0x2aa22a0c8170b12 0xff432c456b89ee 0x2b41538b0d0506) (w 0x15ac7d7430d861a 0xaec1ae8265061a 0x1bf435786e31836 0x204c59f82150e0e))) (q (q (w 0x173c0ea84470852 0x756170864b146a 0x1df42c490ad0ef1 0x7543be85870ef6) (w 0x8563a1863083ab 0x2e347fc85690705 0x12440ea86a507ba 0xcdc3258a350b9e)) (q (w 0x5b40f6815518ce 0x7a403f80ef09a2 0x1fe268875d0eb6 0x1ffc06f85990fc9) (w 0x1482077c2a9102e 0x10ec02d835d1ad6 0x1bf434486e31792 0x2dc0e3864b0e0e)))) (q (q (q (w 0x204c07787e482ab 0x429426c875302aa 0x2a8a077c07f088a 0x27120aac48f091a) (w 0x5520b6cd07079e 0x184c06d837304d2 0x419480184e109ca 0x75630480d50ffe)) (q (w 0xdc422085d7075d 0x1d0c37e84e31026 0x7a624886831046 0x2da20f6c1171af1) (w 0x2f3c2bc426589b2 0x220c74b84f90712 0x2adc23b8f351206 0x17947c3430d8bba))) (q (q (w 0x2bfc65843378bf2 0xebe4cf8cc48707 0x10a62e7804919d5 0x3ebc2b983cf1fd9) (w 0x89a2b5c1b50372 0x15e60fc8573079e 0x27122cac4a31ee9 0x17e65e485d780b6)) (q (w 0x18e60af86810c6d 0x205c3d589771e16 0x50c6178db08c87 0x1d0c33d8f0b0c86) (w 0x205c52581db0d06 0x208c36089ab0f2a 0x84c19e87ab02be 0x208c36089ab0c86))))) (q (q (q (q (w 0x175c3d5833d02be 0x1e542a488170932 0x180481a42138fda 0x190e1d688bc8baf) (w 0x19166c6903701a1 0xa9c0548183190d 0x3d1c45989188307 0x5e632581788d03)) (q (w 0x4e2343d0790e15 0x386a3bdc4e10e06 0xa9c343481f87f6 0x2ce44128bc89123) (w 0x32ac64d83e29127 0x1c842f8419f833e 0x22f669e868287c7 0x32f411883f31115))) (q (q (w 0xbec21f87cf05ce 0x17747188291160e 0x122c42d8491102e 0x237434186b70fda) (w 0x26cc32c42918d0a 0x222c12d81d707e6 0x81c1188341068a 0x6ec70e8ecf0fbe)) (q (w 0x240c77b82a105ae 0x19842fd80b7203a 0x2a7441186c10d0a 0x15b40d881e883af) (w 0x1b542a587150e56 0x205c53283a704ce 0x24f4221844103ae 0xa442708b49087e)))) (q (q (q (w 0x208c48f87430dfa 0x1fe43f68a9d0d06 0x5520d8c609016e 0x1844270881304ba) (w 0x208c1b688330dfa 0x29f453d8ecf0d0a 0x7a605b81d7953a 0x1efc3ef9049030e)) (q (w 0x209c3ef4187902a 0x205c71882fb065e 0x1bf427088130916 0x57451d88230f2a) (w 0xa0a12dc1850152 0x3c3c10942678462 0x56467642138f56 0x152e2fe8b048523))) (q (q (w 0x29d22b6c4d52061 0x1344451465989a2 0x105e2fd84168e2b 0x3b5a2fdc1592119) (w 0x17f428b472b8bfa 0x222e0db8abc8a2f 0x369a451c4d11ce5 0x384c25f48c989b2)) (q (w 0x24f67088ea89207 0x40aa4bbd04d09f1 0xa4459349a58c06 0x62e26a818a8523) (w 0x20724d4cc991c11 0x41ec6aa481d89aa 0x276c1bd49ab90de 0x18c3288c450a32))))))) (q (q (q (q (q (q (w 0x35fc26a839d000a 0x2dc6dd8a9c86f7 0x411c5a187ae873b 0x24cc05b90a48a33) (w 0x28a62c3879293b7 0x269a51ac4d5090d 0xf74355496992d2 0x2a322c6451792)) (q (w 0x1aae1bd84d51f82 0x2602525c2ab0665 0x8d61418985046a 0x2b0415f8aa7188d) (w 0x24d427d4981970a 0x24d6100902d00c6 0x2fda4c2c1cd1ab5 0x418a531c9d900b6))) (q (q (w 0x1e6c3f9895701f2 0x161c395881694eb 0x27c254dc8111f7e 0x25f430849f189a2) (w 0x5e42f6497d8552 0x17f45b782d10c4e 0x17b663e8a9882f3 0x2f2a3cbc1990f2d)) (q (w 0x264a54cc1db0412 0x1b041a082e70542 0x57c34188230d6e 0x2a8e2568b2c9327) (w 0x106172804105cd 0xbaa553ce830685 0x1a0c37786b70aae 0x10e46c384e09553)))) (q (q (q (w 0x1b0436386e30e06 0x10ec0098eca9563 0x198c37480dd00e2 0x2a456686ad0cea) (w 0x1c400781108027 0x1072038c03b01ba 0x13941ba800f091e 0x1c0c06e80db09c2)) (q (w 0x239401d86ad0cea 0x2a40c28c010506 0x3c08583328223 0x57443f84e109ca) (w 0x19d4331870301ba 0x29aa007c0a9030a 0x8ec085848f0b56 0x19b4350864f06a6))) (q (q (w 0x1cc20f80990cd6 0x37406d83790022 0x1ea039c25d030a 0x5c2478373046a) (w 0x21fc27084e50216 0x19dc411870702ba 0xa1412e80730ce2 0x1ce435689870c26)) (q (w 0x6140548111001e 0x7ac16e4073889e 0x1ee1a78a1b0b4a 0x2a0c2c4cf09dd) (w 0xb1448784d91b0a 0x3540bd893100d6 0x35426d89d5171e 0x5dc68d800a83d7))))) (q (q (q (q (w 0x8ee03582c5046b 0x5ec12ec4d9121e 0x136c62489d485bb 0x1ac7e642dd85ba) (w 0x24c45ed82cd0376 0x41040bd82dd1e7e 0xb7616e8f3f1262 0x1f4400580bd20bd)) (q (w 0x21bc0bd890f083b 0xb740f58ea502ae 0x5143d5441f89b6 0x113e162857a828b) (w 0x133e17488b1200d 0x192624586492075 0x572054c0a911c9 0xaac054466b9046))) (q (q (w 0x21fe6be8c8e8153 0x22c643b89c105d5 0x2c6a498c2330151 0x221459c49c187ba) (w 0x381c175488593be 0x275635686bb10ee 0x245e0f889171941 0x88c15081bd0501)) (q (w 0xbac17d81f10692 0x8cc35686bb13be 0x3d6c28287708503 0x2cb43ea45058fa6) (w 0x1ca50dc48b0922 0x2cbc0a94abd9476 0x4343e24abf8662 0x17842e34ac18fae)))) (q (q (q (w 0x9ac2e34b05848e 0x35e43ad426b84ee 0x16c5d780f1021a 0xbec111822903e2) (w 0xd3c0f283190eae 0xc646f341e5963a 0x2c9e21f86109647 0x6ea599c2dd0eb9)) (q (w 0x85259fc3bd1806 0x217403786830b26 0x10bc1a94215816e 0xae435886b30612) (w 0xae412f8c2c8573 0x13840ec84410886 0x1bf46fe82871dce 0x1a1441187430cc2))) (q (q (w 0x409215cc2330d06 0xf7426e83d906ba 0x13941b68f8c8613 0xec05b9025197a) (w 0x1c0c3748ecf1982 0x10be1198acd0d5a 0x404421d836d09c9 0xd2226ec49f1c6a)) (q (w 0x81410c821b00aa 0x1abc133880080ab 0x138468a87070b9e 0x293c280899c84cf) (w 0xa0a2c9c3dd037a 0xd7413d46b18d5e 0x191c17d8b388d67 0x1c1c2e786c91687)))))) (q (q (q (q (q (w 0xa1a41ec4e5107a 0x2ac53a4b718466 0x4e253ac7b10f06 0xc0c4d986f3014a) (w 0x2e16325810d132e 0xbec19083170521 0x13643d281f512c6 0x2174706907c970f)) (q (w 0x25ec5dc8626971b 0x141c1c94ba78c96 0x35d45004bb7873a 0x24b2500c64b03fe) (w 0x3c45d3492d89a2 0x2f2e5f587f09773 0x2c1c11885cf1d81 0x122c5808799112e))) (q (q (w 0x1b9c7e1828d01e2 0x2ac3448a3d0e42 0x378c3d786eb0dca 0xcc3fe87f109b2) (w 0xfec4aa4bcf925a 0x1a2433b81dc92ab 0x1c1c0848be18d92 0x3f4a5fbd01514f6)) (q (w 0x15bc21d84fd06ba 0xf7476885a30dc6 0x1e8c3e387ed17ee 0x369415a859912aa) (w 0x301e1ee85a29803 0x1fb46588bf70ade 0x16644aa87a30f8e 0xcc6008759056a)))) (q (q (q (w 0x1b8c1ee8d709803 0x24b45f588ef1faa 0xc0c5f74c2d856a 0x30b43e387f31873) (w 0x30ee49682b50b32 0xcc4968c010eb2 0x2cb47b94c0189b2 0x148a622c48b187f)) (q (w 0xd7462284fd1a4a 0x122c5878b89086e 0x1e8432584ff0cd2 0xfec79e87850066) (w 0x15bc1e244378f46 0x13ec0f783c5911a 0x30e43d84437886e 0x1fec15a87ab086e))) (q (q (w 0x2ac0198e170f42 0x13644968bcf1802 0x168c1e689c4886f 0x1bac2da46698ade) (w 0x7347e9895306ba 0x32c22dac66909fa 0x1fb42da84fb1eba 0xad42cc89550f46)) (q (w 0x10dc5e78da5125a 0x17dc0388a3c8b6b 0x35c39d86890cee 0x30b43d187f316b2) (w 0x300649682b50b32 0x30043eb8ef10fc9 0x2f3c49680330b6a 0x24fa2dac43705c2))))) (q (q (q (q (w 0xb843258d251706 0x40ec39a493f9c8a 0xad449f86691312 0x2ac3d087fb0f56) (w 0x24b401985b5014a 0x10de26c8437179e 0x10e40858be10dd5 0xfec05588df056a)) (q (w 0x1f9c26c87a50fb2 0x24b40198bcf086e 0x213c088443789aa 0x1f4c44b81470462) (w 0x2c0454e882b01e2 0x3bf437386890f32 0x378c3d780ad0dd6 0x24b43f887c109b2))) (q (q (w 0xf747684111886e 0x16d66fe8bf711a2 0xf2480f86e31da1 0x13f46588c8106ba) (w 0x1fb42da87c70cd2 0x192c4aa87a30f6e 0xb8460045b58b32 0x24b410885b51876)) (q (w 0x2d3c3d945b5982e 0x237c373810d0922 0xaac427879d0f6e 0x1cc2124669982e) (w 0x3f0c46f846b021a 0x10ba212c3fb0dce 0x1c0c4ee9015075a 0x1edc3e38dfd0d5a)))) (q (q (q (w 0x2a145f54425884a 0x1e743d1879f085f 0x3f0c039446b884a 0x1fee3d087d70f6a) (w 0x3f0c7ea80730f85 0x2a740388bc8912f 0x1a2433b84a3127f 0x2d642e8873b0e6a)) (q (w 0x225e44b87b70fe6 0x1e743d1898920b9 0xb843fd8147112e 0x305c2da866908d6) (w 0x13640888437125a 0x1a240ee895c8223 0x1bac3e486c10ce2 0x116c086810b1bda))) (q (q (w 0x417460b82ab0b4e 0x1ff43dc83fb11be 0x4443f384d90f4a 0x2d8a088c437125a) (w 0x44221bce0f114a 0x257431f411189aa 0x1f9c6e18fd50dd6 0x4465d0811088d7)) (q (w 0x204a2d3c3251989 0xac406d45b59cc2 0x19b4173809905fe 0x1a841a986d70472) (w 0x37541fa83fd075a 0xdb421c82ad09c2 0x19cc46e86c10dfa 0x208c36d8a7b0d6e)))))))) (q (q (q (q (q (q (q (w 0xa3408686830d0a 0xcc3f1827f0fa6 0x1ebc3f880ab1476 0xbec2148b408133) (w 0x331440d8ebd144a 0x26472285a71156 0x1ebc0558a3b0f32 0x1d8a04cc4d90fe2)) (q (w 0x2fda146c4f7078a 0xad43a9882b1382 0x21fc024826a855b 0x192c68e8d2b05be) (w 0x166414682b18066 0x38ba146c2b5125a 0x405417d87070d92 0x168c1ee83e91512))) (q (q (w 0x2ac08042df8ade 0x1d8c16f81ef1c16 0x32c2173c2b50b32 0xa3417387ed05be) (w 0xa3615a892d0b32 0x20e441983c914b5 0x3fec40985250e02 0x3f484442e7856a)) (q (w 0x1d4c05582e71ed2 0x14047eb40fd925a 0x1f547fd88130853 0x26d43d845a78f96) (w 0x169c080863fa076 0x18fc70b45a7856a 0x3f4158463f8156 0xad42cc87630b4e)))) (q (q (q (w 0x2646d2828d0c7e 0xcca07ec92d0222 0x4242fb843b0032 0x2a2c58d86e30ce6) (w 0xf7436086c5184e 0x1fb45fb8b730606 0x3f43d187c70fe6 0xad42cc828d0c7e)) (q (w 0x44449680991b4a 0x28615a80a081fb 0xcc07e87590ea6 0x136449681110132) (w 0x31dc41c409989aa 0x2384342835d1066 0x3f6055810d1056 0x3f4146c4d90f49))) (q (q (w 0xcc3ec87fd056a 0x376c47043338fce 0x1e94055810d1056 0xac22d3c7f509b2) (w 0x24b43e485a70666 0x1f643fe82b50222 0xac604c87e70066 0x44415880a10519)) (q (w 0xcc04c87d90ffa 0x2660198c7509aa 0x201a050c4f71901 0xd740de850919a2) (w 0xa360868a7d11b6 0x1fc414684d90f5d 0x236c0de8ea8851b 0x1ebc40a810d077a))))) (q (q (q (q (w 0xa3440784d90b0e 0x1f4c05685b51036 0x44449687f10f82 0x1ca146c0990422) (w 0x1ecc48e879f027a 0x1eac54681868563 0xb7c08087b08667 0xcf415885b50666)) (q (w 0x19cc00f8a4a8203 0x309c08482850576 0x2a7446886e30d8a 0x2c6c7688b730606) (w 0x2fdc16f83dd0fe6 0x1e8c3db87c70fda 0x16640888c170202 0x264108892d051a))) (q (q (w 0xab4199410189b2 0xa342cc833d0562 0x305c0888211125a 0x292c61342ad8132) (w 0x1b1400f82e30ce6 0x109c14282830576 0x2a7446886e30212 0x2fdc1ee8b1b1da2)) (q (w 0x1e8c3db87c7108e 0x8444968c17055a 0x406080828d0132 0x99c37e83f3140d) (w 0x1364080428d89c2 0x165c280852e8203 0x123c36a85d90e22 0x10e4270881307ea)))) (q (q (q (w 0x20cc46e86fd06da 0x1a1441186db14f6 0x1ecc3ce882b021a 0xab615582b70f6e) (w 0x1a1436d872f0f75 0x1e74415810d01fa 0x3f615687b70f66 0x35aa15bc10d03ad)) (q (w 0x1c3467b894d079a 0x14244ce42e38ade 0xadc3a9452f8a02 0x3f415682b18562) (w 0x13840088a4a8b2f 0x1abc37e80dd050a 0x1bac37181090cee 0x4615d8a7d1702))) (q (q (w 0x1fa2050c64b0141 0x441ae80a10a5e 0x3f42cb87a30f8e 0x2864968c17055a) (w 0x283c134837502a9 0x36c06e84e11026 0x1b8c33b86fd0e62 0x2b415d8a4f0dd6)) (q (w 0x1d9c26c80a081fb 0x6ea050c0990222 0x122c580857d1a7e 0xf74270892b0b46) (w 0x29f453d86fd06ba 0x205440388230f32 0x162c4158a3b021a 0x1f4c40787af0b0e)))))) (q (q (q (q (q (w 0x55632587f10f82 0x29ec41983dd14b1 0x4294415810d0d0a 0x9a63db87b30f3a) (w 0x2592158c2ad0562 0x363c2858229079a 0xd74640892b167e 0x1f1c4238cb10022)) (q (w 0x122c15887a30fae 0x5541568269051a 0x444496864b182e 0x136405081010132) (w 0x3c3638ef28143 0x8443f887c10f5e 0x204c21487ba8203 0xb7c3e182e71ff6))) (q (q (w 0x5562cc87b70f7e 0x19cc381881303a9 0x75636286c71066 0xb84134cabd0ea5) (w 0x261c1f9816e855b 0x20c4375873b161a 0x1fcc06b80130462 0xab43d187ed05be)) (q (w 0x305c080859902aa 0xb84088892d0c96 0x136404c82110142 0xc41c68f008027) (w 0x131403481cf06ce 0xc632583252002 0x3fec6a585251d7d 0x1eec01887c303aa)))) (q (q (q (w 0x429451d858b0f0e 0x24b43db879d0f7a 0x33460b81110422 0x26405080130ece) (w 0x2c6c018908e8203 0x5be0c3875282ab 0x3bfc1ee846902aa 0x122c2cc833d107a)) (q (w 0x1cc3d841558926 0x202c58d8a9c80e7 0x5541ee846903de 0x124c039883d1dfe) (w 0xa3424582e10922 0x2cc00c8dea82ab 0x2c6c1b68b99093a 0xc41ee82bb0f1a))) (q (q (w 0xc6245883d161e 0x3c453d89c11539 0x32c401889570636 0xa340aa87a3108e) (w 0x305c06687670202 0x8440508111125a 0x4e26c80130132 0x17e2018cb4f0f69)) (q (w 0x1ebc40987070d12 0x1f8c0a384d91036 0x2643aa40b38f82 0xb8449682688203) (w 0x40426c82ab015a 0x28404c892d0166 0xb0401840b38026 0x2052018c7b5214a))))) (q (q (q (q (w 0x51c2c3881b0582 0x1ca080c7e3101e 0x124c3ac814709b2 0x404155828d0922) (w 0x24b40598031015a 0x28417080990222 0x2c8c0d340318026 0x22aa039c4d91456)) (q (w 0x255c6098aab1a2e 0x211c658828d1ee2 0xaac056814700e6 0xc43f887b70fae) (w 0x44449680a10026 0x20942fc40138132 0x4c3ae40319de6 0x1c409f84e08027))) (q (q (w 0x1a2433b86fd01b6 0x24bc00886eb0dc6 0x4615582bb14fa 0x1d740f584d50025) (w 0x2fac5ac87f28027 0x4a038c6eb0e76 0xc043bd401389a2 0x2fb2039c64b0926)) (q (w 0xfec2e88043162e 0x1bf438f86e30922 0x4c3a740999026 0x23744be84388027) (w 0x1a14050c8330cc2 0x204c2a786fe8167 0xbec54540db8922 0x1a2473c81608203)))) (q (q (q (w 0x43408041119106 0x1fd43e484f700c2 0x44438384e10fce 0x122c77784770542) (w 0x24b432585dd156e 0x177c4d740618026 0x44650c8e4b0203 0x260209fcfb91b35)) (q (w 0xc8c7a741558c96 0x756009864b0bba 0x2cb475781cd0a85 0x2de47778f4f0712) (w 0x192c0dd8bfd0bd6 0x3bc43ea41eb8026 0x4fc43f42118f8e 0x1da44a2875a827f))) (q (q (w 0x7ac49680ab0422 0x7ae00981bb057e 0x14c45d28fc31961 0x3d3c6bd8a150662) (w 0x17ac30a8b791dde 0x4c15f892d0c96 0xa364a28fbe84d3 0x9a4108813f1962)) (q (w 0x24b40dd82bf03d6 0x4c0ac8e450156 0x7ae1648d9e827f 0x3cec3e442698c96) (w 0x24b409f8dc30fce 0x134400982690156 0x32c47b28e0a827f 0x24b468e84fb19c6))))))) (q (q (q (q (q (w 0xa3469a42698156 0x35846938cb11c16 0x4c1348d1d09f6 0x9a609f81b90156) (w 0x20bc50c859b0fd9 0xf345f58dc309ca 0x8a4375870700b6 0x4c49681cd12a6)) (q (w 0x2ac146cda50542 0x37044028210855b 0x1faa158c4fb1c16 0xb0665887e91a4e) (w 0xb02158c2b10f91 0xab427d82b11eca 0x2ac009892d04d2 0x171a09fc4d1027e))) (q (q (w 0x14841f9824d0c3a 0x18c1e88a790016 0x34740e6822900b6 0x4c722892d0c96) (w 0x382c2bc8dc084d3 0x20242bc821e855b 0x13842458ab71f7e 0x87e009892d1026)) (q (w 0x1fd42bc85890ff1 0x211410f42c99a6a 0x1faa10fc0ab1056 0x87c65887e90af2) (w 0x5540dd82ad0592 0x2ac134801300fe 0x77209fc13f09a2 0x19dc1538a3d0216)))) (q (q (q (w 0x1ecc3e286c90d12 0x2ac5f58f650dd6 0x198c36081dc843f 0x1ab446881090cea) (w 0xa9c1198dfd11ca 0x87c3eb87b70f8e 0x10845ea421f8156 0x2bbc7258d7b04d6)) (q (w 0x1d942f0864b0f9a 0x7c479b42698026 0x294c118850b05d6 0x9ac58285c30b8e) (w 0x1adc46e843907e6 0x43441586830d0a 0x192c055892d04d2 0x2862134c0130bc2))) (q (q (w 0x211c1538bf707ba 0x1f5c3db87c70fce 0x87c3b280ab04d2 0x9a6009892d027e) (w 0x254c135c1bd0509 0x3c38386ad05bf 0x370450d82a709c2 0x1ecc3e48e0b0f8a)) (q (w 0xa9c141400f8156 0xfcc2e382310eaa 0x192c33088dd0872 0xb9e00985e1125a) (w 0x3e055882b001d 0x41a421385b903b9 0x28f401d87b70f8e 0x1a1400780ab02c2))))) (q (q (w 0x9a43ac82e70d8a 0x24b409f821f0156 0x2bec3e6400f89a2 0x18440988108077) (w 0x6c42c387dd0fee 0x237437e843907fa 0x20ac08686851046 0x4c4968847214a)) (w 0xc3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282367483769065531884527656),(1,220453289410566),(7,4523517141506753275872810979549209),(8,20106541052834212811893061886910078998),(9,16644825240),(14,8486502173637977514081),(16,37389040611228483354066910388191133833),(18,100616723685511),(19,126456052400296),(20,9187577556224219463794),(24,71031291277407797182201887),(25,1581239),(27,1085489570215706822),(28,1108009763550158962),(29,75264487748620168662499386),(32,1414163272303001611),(33,284758249333429941684174258208),(35,544758000112580153331349168281),(36,1728663),(38,1360011),(42,616568799625865172207466274954),(43,8744666513181148037259),(46,265729422257152006),(48,12053469915405749430855626853618734247922232397906338801508374),(51,1396182408629633049),(55,309514329630138465305336471574),(56,8762624936448243253829228864675862),(57,303562280426482317781604067737259405975578),(58,874013476387037888069861900317),(61,74962293083605374415929496),(62,28110587807869520008265734),(63,1121518917392867442),(66,83569393803297),(69,8633913996093863223448),(70,1112523810350194843),(74,9298023790046486437952),(75,47189460052425859396275059923991371802),(76,309521584070616983103435636768),(80,127243907144467898371072022),(81,534854175943384603354314457224),(83,1085496166010282144),(84,36572035410388216220696601),(89,86744892187377821018415126),(93,9150621010532305518689),(96,75264524655602621283098758),(97,86446867058549563322531871),(99,1269899),(100,1400672816600842272),(102,100066162573463),(104,129207314809030),(107,4612122915974116999197),(108,1139532212229529633),(109,2535588437306138365268743164674080),(111,1135043460572610649),(112,1966314),(115,7859263322892843270280),(119,1544935115891048677540745551445579264532191691880444682272),(126,20106885871129542798800657654355329049),(128,1121531013564604530),(129,4243165518152599814166),(136,1121528813870055538),(138,999886538987978891),(143,1135012671697158205),(147,1040434329803808883),(148,999886538988003467),(151,120409074057355),(154,981886983952629915),(155,15101231313),(156,8681480432176133911903036615426074),(157,126458736631947),(159,552187150841461637611824341017),(160,34760196392146835175874586),(162,8855301933377975492641),(163,16980123835),(164,94909864187584743916134450),(166,66801121396443998319747208),(168,131956832157786),(169,9335137989766931775669),(170,9187482971283310157938),(171,123158188490785),(173,1121523866068074662),(178,128657893761120),(180,131957100642400),(181,39881383673095563170576202846341627936),(182,129207784693947),(183,337599988720117805064051561485206869966874),(184,87971601817753),(188,623997043955502846148334526579),(190,1139547610627752038),(192,616566985978876846675042738267),(193,37783174906860529969782809),(194,1013430877135962272),(195,337599988720117791765793691190697962758170),(196,119861331779699),(197,75264524637605818181222600),(198,126456051884086),(199,123157450309665),(207,123709957578905),(216,338961118836927784619329001382906045874194),(217,33853944816841031007174696),(228,8523413677836462268531),(232,1040432681274515591),(234,626465367952390969504199540850),(235,164715609056293214607258474154170909933590),(239,33853797224871843798065196),(240,139103321989277),(242,68009198647803644003737622),(244,20106885871129542798737606708272816154),(245,9187586536482553536627),(246,1013430323420323997),(247,128658296782878),(249,170159794802573447013674270624883251871770),(251,1417355),(253,8670816494190054449266),(257,1139543211104665800),(263,1139543212648120507),(264,5111707018196643172749319422083094),(265,41875550227427438218463334309669904416),(266,20771540473457102832123529650650742815),(271,4422040718792915483331486751645721),(274,130872492118500487259742230),(282,8191075032088393662602),(283,17531416866987303042629638),(285,122056529404042),(287,1107986125795041427),(288,100617462112370),(290,65893357084546304864125042),(291,99517816004722),(293,102816619585650),(294,100617327632498),(295,102816350888050),(297,819754100241612915),(298,56221839838157080735432850),(301,338961116605600279790607406148592083353625),(302,10738720925),(304,129205167079578),(306,16711999647),(307,2765610943807924611147963103076800465822023702),(309,1396207697464320022),(312,626468390156264043585104724106),(313,616566985572980912063637790834),(314,9298240006267967594631),(317,1540297597712261145),(320,15791282185049337159706),(324,1121499123901980838),(325,76473561115163589048770715),(326,314458129942346257275621724322679184678934),(327,1135030259722166361),(328,4543799551110257259754182165364767),(329,69520577260728968090386566),(335,571983612040409045366091284506),(342,1035950522325377082),(344,338959457301933075237403397711164185247766),(347,164715609056293214607369159134857245483030),(348,390664928745388787961686933964773688279062),(349,1540284403572727833),(352,1035952173740302426),(353,1121502422638067854),(354,10738720915),(356,1035951074564218976),(364,27505276271257128777539606),(366,12952805409),(367,130877657206841125934194710),(369,9335169526511544615135),(388,36888957269950662928503186135892549654),(390,76473745605124524848029810),(405,2776769487339801101414233572318051934885109782),(409,2765619111915398938826919131420198707934224472),(410,55009703857176676923596826),(411,9150643533480057020530),(419,123155906789409),(424,1751958534264283146),(425,220457719136328),(426,135805861191885),(431,31132939250394243316989962),(432,12027750053606685204486),(445,1794187),(448,29319698121950884639531030),(449,1035947773277872218),(450,1112517766459113673),(451,76473708689116182483411059),(453,8154420248466060157078),(456,12765628834200420605963),(457,284758249185828961997027688479),(460,9335110969269954388083),(462,3025581310300999901210),(464,282266651374322594358569009170),(471,6899906534668695027826),(475,8634076145473402552458),(476,999920627271442630),(477,1085497817425354950),(478,139104395567159),(480,9003029044096224927858),(481,8671010157221442306190),(482,1139543212648317151),(485,1121528813870399631),(491,1085491220154237070),(495,279806488991762427003938603018),(497,15385107038258567012407),(499,139103657795805),(502,9335174030110903509197),(503,132506252378321),(511,120410819158130),(513,950371684984184946),(514,120410684416114),(515,626472924587480426461934297240),(516,1040434880566239346),(517,2398342472750273388573),(518,93694001788653921636704283),(521,7018003432872599576236663391862794),(523,1121520566325100658),(524,1058472919582482546),(526,67706930168806900073840673),(527,794657),(530,167636614816232281719457502895606133320876244181655574),(533,1135043461982658675),(535,34759975017691210471366678),(537,73752592536779443454320793),(539,9335137998012799058035),(551,127004331729034),(553,93702598165047054264844328),(556,76473450403159657158123676),(557,4612231017209721708569),(558,871585956698595177194806755360),(562,9335169526511544508568),(565,304929225915744166334990841320878624677910),(567,240188176272891670371462545434),(571,1099002568859426930),(572,15503990967),(573,1139547611097407641),(574,5111724360241326109880550195560603),(575,1017936123883069554),(576,129207382008016),(577,549711876443371380334518304906),(589,11585253399457786454071),(594,63140865400600210088290008187105935388),(597,123709756645491),(600,9335052420825128337562),(601,121510733349021),(602,9150598470542459920441),(603,9298240006267967594643),(605,65890700316483449778528278),(606,136904298733725),(607,869293695404581017),(608,9187491980683265704093),(610,1139527816330846322),(611,139101979648157),(612,9335174024612338540658),(614,623989487837070846992120512666),(615,34760011924690706729615386),(619,990912328639144095),(622,1010265470147132341388369461270),(623,12987070831177367224400),(627,616564265563687257995042103411),(628,139104932995265),(632,1085496718316527785),(635,129208120270962),(637,15436898419),(638,15705333875),(642,5030498141343689653481935330533408),(648,8892371097101677158542),(649,129204898488471),(651,1121528814138876097),(652,5030592236878368783466426475479070),(654,9335106470618532126928),(661,127006948868234),(663,544992184525840409),(666,792358098593123057195991621664),(670,2535588436701306498061954705743904),(672,1135039060043071602),(677,1121528813870399654),(678,1135039063265132731),(680,940939013525403961419945697309),(684,37781108803955435071840278),(690,128655545548966),(693,8671005665166217289792),(694,129207314751630),(697,132506923385005),(698,139103993176234),(700,132506923557037),(701,15503343754),(703,9335174026808475754610),(704,9335151511563211866284),(710,213862528663654),(712,37783396492999085485949016),(713,34729468851897359934554559173204582422),(714,309521584070576445756839034909),(716,36574175444400737622622240),(719,1139543211574140983),(730,309514329630174497402702463008),(731,68312389427989571186147442),(733,134705409581170),(734,135804921471090),(735,135804921208946),(736,135803847467122),(738,1108019663919792242),(739,1108019662846050418),(740,9335174030109896605854),(741,1099002567986659442),(742,1384583),(746,13909362977973501091862),(747,1058472916428152946),(749,8276139231400080858977336694308914),(750,139104933027954),(752,136905640812658),(753,139104664330354),(754,139104664068210),(755,134704470073458),(758,8892366593502050074822),(760,13651113095329869160503),(761,1135043461982355571),(762,626472622134709627167352127603),(764,10552596058882324037663),(765,100615783194655),(768,16577781874),(769,16577388658),(770,626470506329711046816535339040),(771,1117028512710443123),(778,1139547609419407541),(781,36574286156377732552253472),(784,11437499272096421175321),(791,849264650346164774728439889952),(794,1544764912113598486),(796,309517654212945806846964482062),(797,9335156013512968044752),(801,252567878638941451745858215942),(802,39050514605199955427965191240903024654),(804,71334888480496226650529822),(807,213856219643910),(808,1035949973643051142),(809,71952822241183772580715340377056829472),(810,76171219020334487643193511),(811,960756330244797690802749276192),(812,132506252042379),(813,222652312666118),(814,224851335921670),(815,224853617901608),(816,3449143),(817,3514655),(818,3547451),(819,37782916774058281973399612),(821,1860004240370647062),(823,846779546565165170),(825,3449113),(827,3547417),(828,136355147202680),(829,3416349),(830,3514653),(831,71032730812568866141749404),(832,29318849468124207614500886),(835,284745856257174233466464870422),(836,3547423),(837,216057524879400),(838,216059672625224),(839,217710819360870),(840,213310893555784),(841,14020088505352482938909),(844,3350823),(845,3910943954999190028298),(847,68009604453651418717520008),(850,136905372598441),(851,129205569806504),(853,129207382007942),(855,3547447),(856,1950089428668399638),(857,1540340482088296473),(858,3383611),(859,3416379),(862,14020088512500852293692),(863,136355079839911),(868,3547457),(869,3187043),(870,195168951697480),(871,3252579),(872,37480131907821365445066780),(873,2332717292293651395036583345496090),(879,3911088087781599674378),(880,8458373925023886146211069143785498),(881,3383639),(883,34760196396652087828807702),(884,3514711),(886,132506252296390),(887,27506087995559712257204246),(889,3514715),(891,1085496717980950733),(893,124829782166391139915751512),(897,3514721),(898,623996742093032377856596467912),(900,11585118278274758623261),(901,11806208973589243494429),(902,139104396075216),(903,1135039612953886907),(905,9298280541963685781675),(906,1139543211977146528),(907,123709823656089),(908,16175046861),(909,1108012514476613747),(910,126458535739597),(911,3383667),(912,3416435),(913,3449203),(915,94909347827387610566189106),(917,1121528813870129336),(918,4125806661722910743014262085153365794906062888),(922,36574286124867380446691360),(923,10551947467966671740957),(926,139104395993248),(927,1108009767442727026),(929,3416445),(930,1121528812326518956),(934,3039553),(946,1121525515335147634),(951,12987489698378708353056),(959,1917041),(971,1085491219952558233),(980,16175079584),(982,12766061198457352970266),(998,131957100331066),(1000,87971601784967),(1008,309521584070553915114050027549),(1015,1013430876934234265),(1024,9150684067525970772082),(1029,16108044518),(1030,1085493967993757830),(1033,12987070831177367224352),(1036,777502511240898437642916806682),(1038,777497377402035896648162828338),(1039,37783175028475312363421725),(1040,122059348320398),(1041,3383583),(1043,2398346975798534291481),(1044,9150666047626010296409),(1045,10551947470165694996502),(1046,1121531011081502834),(1049,3449209),(1050,9150566931048664883227),(1051,8264979067335235330075),(1053,127005674012842),(1054,42041297796421577053251128640680681504),(1055,1080993118688862322),(1056,8486484160886587252763),(1057,8892389100503392747690),(1058,2892063),(1059,131957100593242),(1060,8302034746649475555481),(1061,1418687215110324256),(1062,129207382008018),(1063,1116998272919207993),(1064,1117024664621293736),(1065,1013430325634900122),(1066,1053962173196869770),(1067,129205166981262),(1068,1004403884255551623),(1069,8855419025868775497821),(1070,10551947470167238508575),(1071,86441775180659589822996511),(1072,8855301932278463569979),(1073,122059749908495),(1074,792347518684199853932508037176),(1075,9335106470618532085968),(1076,16108011627),(1077,10551947470165694996494),(1078,4989782281966097206590283907850254),(1079,123158188507169),(1080,1585333595798110240),(1081,842271545871089778),(1082,34456378341592113233592338),(1083,11437526296992653131814),(1084,8634076145474074149062),(1085,623996742277549348292310483094),(1086,132506722140359),(1088,73752813929218680276041842),(1090,299616248522722925113529073690),(1091,8154325639884241059904),(1092,9335137998015416770772),(1093,128658095685801),(1094,1139543212648317130),(1095,106115288629401),(1096,284745856257169717222252421142),(1097,36572404390318331136303118),(1098,132506252411040),(1100,10738720922),(1101,10671505551),(1102,240188175866838093827227697166),(1103,2892097),(1104,616564265785057199026815279219),(1105,123709823844564),(1107,309520072249192106574746091552),(1108,120407060603014),(1109,102814874558598),(1110,3383643),(1111,29319845736440270149992480),(1112,6369444181292312450041462837887002),(1113,2580767),(1114,4503237210805494513561964932472890),(1115,37783211917454912755327005),(1116,8265136760946588352608),(1117,9298140883638609731611),(1118,86745039725303814443991066),(1119,3099395317540793450536),(1120,123709890978001),(1121,139103322218705),(1122,139103322177696),(1123,139103321718937),(1124,114359880827019),(1125,139102919434394),(1126,129208053121163),(1127,120407194820742),(1128,3383607),(1129,36574286084320138514333728),(1130,2629943),(1131,8458373909005213131386417303740447),(1132,2810167),(1134,3449175),(1135,36574249204324646089080857),(1136,3246942226541063651350),(1137,4464580488582973030422),(1139,819742004003135622),(1140,127005875388566),(1141,139103053766856),(1142,1117015865104736310),(1143,34760196392142437129330710),(1144,9150593972441799458873),(1145,999887088878043275),(1146,106115422748825),(1147,1392799),(1148,4868238865723254535751849076211744),(1149,139101174341792),(1150,12765709912188456771610),(1151,14899667058),(1152,36573585126059736060846112),(1153,106114952962201),(1154,1139540460714762354),(1155,65893393987040002270527634),(1156,29319845722916825407553568),(1157,102815814008966),(1158,15772115110),(1159,87971601817739),(1160,15237528551280588808230),(1161,129758144315579),(1162,10671571094),(1163,423410252229882007121058643994),(1164,11584848044704326213661),(1165,2015457),(1166,554663030919919810375934492727),(1167,3416411),(1168,65590940846900451891003414),(1169,127005002817671),(1170,9298280537558256320614),(1171,8892371098201793134792),(1172,139104395854029),(1173,1108018014988058793),(1174,14966521945),(1176,299616248301339463385859964953),(1177,131957100101662),(1178,129204898324595),(1179,1035947768780996691),(1180,1134992872366907451),(1181,8486340029205837258813),(1182,128655344107655),(1183,3189387694596430508562083157578873099199389718),(1184,130307631538349),(1185,1966183),(1186,309519770017737199617038344214),(1187,8265123215508995563547),(1188,12550660235),(1189,1532043),(1190,1117025214578606248),(1191,8633760840166997958711),(1192,8486340030308973068315),(1194,42039289823015535177171087803289960470),(1195,1135030266030686301),(1196,129206173802669),(1197,1135039063399211180),(1199,824257147361607794),(1200,132506655146153),(1201,6936818044912748806259),(1202,1085496167016906918),(1203,1135039612953886892),(1204,76171219020313594170777756),(1205,15089999637986056478759),(1206,76171477306278366437277864),(1207,846779546565034118),(1208,37783211921949166198521888),(1209,9187564043225642926248),(1210,3039543),(1211,1085493969268900022),(1212,86748618551282849632485398),(1213,102816753819802),(1215,8892384612299747049672),(1217,1013431426153185422),(1218,1121528813870047413),(1219,13872496542762679066649),(1220,9298275992726473170974),(1221,9799065734),(1222,1196175),(1223,37222278560237887510804367992631214216),(1224,55616786528941771532173446),(1225,30409457654975815814022800758880288782),(1226,100615985488010),(1227,12765561280206010277919),(1228,122059750563975),(1229,13651153631026661179442),(1231,103916399558813),(1232,1116976274834137143),(1233,37781330205425513064038426),(1234,8338910206652945940594),(1235,9298028310144627318940),(1236,708167595791415050850724470798),(1237,8892330548208999866399),(1238,6899902032168378056819),(1239,16174973137),(1240,609134811680707392449539031154),(1241,27808651527885493341773846),(1243,74961665682618988334882871),(1244,129207314727054),(1245,4543794599349214674518097890803848),(1246,1589837195895308344),(1247,1139543212648317098),(1249,16577544327),(1250,15772115086),(1251,1035949972367810657),(1252,567633027192194489313637731674605861683222),(1253,1139544862318485724),(1254,7084369466306188484638),(1255,16712130787),(1256,864791194214334487),(1257,9335052420824927125704),(1258,129359527103597574468550682),(1259,139100838338653),(1260,12684992654),(1261,1080992565644476439),(1262,8701708382996231959396763923046432),(1263,11585073225236054728730),(1264,134704335569011),(1265,12987070844371908952093),(1266,1085489569477017735),(1267,15503966322),(1268,716156463526002822),(1269,842272646657949843),(1270,1085497268072218825),(1271,9335169523210190692467),(1272,123709756735648),(1273,9113705002738891890841),(1274,132506252443864),(1275,1139534415481421978),(1276,76171219033846935658741932),(1277,76171477328791963172225138),(1278,131957100380224),(1279,1108018014988288201),(1280,9187537017229832315061),(1281,123709890977992),(1282,4464621025926280839200),(1284,13960298655),(1285,136904298930380),(1286,4464621025926280831008),(1288,123158187483167),(1289,129203757637771),(1291,13557612703),(1292,136905372786896),(1293,596758130190459652250454941754),(1294,517286689366230118061172669833153459150879),(1295,842273746773524594),(1296,623989790068521253647527706780),(1297,74961702850853658038632600),(1299,76170628670473784838586524),(1300,128653330358300),(1301,129205569806496),(1302,72845455040316057116434461),(1303,11409776786),(1304,1121520564580032626),(1305,15975443353523980730400),(1306,120960977551514),(1307,1135043461982658740),(1308,2535585955985303143781221217329166),(1309,3579078226246335963158),(1310,1288047087694594073),(1311,1017933375104016498),(1312,8670879535237914943603),(1313,27808651491856696322809878),(1314,18136064199188913963876374),(1315,6937138747480012538685078341345305),(1316,16926990841650492131688462),(1318,15503532174),(1320,869298093719527577),(1321,1121530463204991160),(1322,123709622419609),(1323,16174940265),(1325,113647919311233919278915609),(1326,12618090913706902216729),(1327,29319698112917294823981070),(1328,10551803340134145040406),(1329,188591260273698975654934914381121289798544973883506714),(1330,12765709902292852490266),(1331,122059750596747),(1332,240188176272918688670088126495),(1333,29319845736440270149648410),(1334,35063091961364546388115530),(1335,3911052058430999183366),(1336,1139539913509396685),(1337,139103993348301),(1338,5111721883150107839967557447475232),(1339,136902151184556),(1340,3246996269736592064526),(1342,3246942239185514520602),(1343,41875428520561096807855431742256545824),(1344,11437445235497895346198),(1345,869297543762387097),(1346,12654984380961251581974),(1347,139103321989273),(1349,19647258430245742634549270),(1350,8855419042361449373723),(1351,129207314808967),(1352,1445722007819452472),(1353,1085496717913841799),(1354,1013416031648391321),(1355,981871590655615111),(1356,34456489031063755081211922),(1357,9298280538112643235964),(1358,1288059732145463322),(1359,1067476821644869837),(1360,1121498024323219628),(1361,9335137998014946959541),(1362,549711573584510956456020017174),(1363,284745856294081232413839851546),(1364,47688224791941319975341748846529298454),(1365,846779545558401138),(1366,136352328237113),(1367,135255434215559),(1368,794824608684570260364052398102),(1369,1121530463808970968),(1370,1035949974046179403),(1371,1139547609687761010),(1372,1058472371370492104),(1373,1058469622188712051),(1375,1139543210299138205),(1376,8043645209524696244251),(1377,12765561280205473407007),(1378,3579082729849252003862),(1379,36574286156395326617550880),(1380,36272091640008665385730100),(1381,8191340772507713495179),(1382,1396146674501828639),(1383,544755279439118144216222564490),(1384,1139540462795399282),(1385,1139540463198052466),(1386,477879613958434222971333853206),(1387,1013431976244936864),(1388,42041886295828619415887038280378007704),(1389,8671010147324763775110),(1390,128653061840920),(1391,37783211921946417352228890),(1392,309512515282083774287235506190),(1393,8228076619823156764810),(1394,129208119943351),(1395,8043645193034236928064),(1396,8458373925023886146211620980228122),(1397,9076852054136756682867),(1398,981886983818403975),(1400,554644290319046350903282720827),(1401,128658498338985),(1402,27808651527870649867649046),(1403,1035949974046179467),(1404,74659803473379272569782472),(1405,1121525515335491698),(1406,940939013525403965817992208413),(1407,129208052793517),(1408,9298276029017134923869),(1409,338959457281650667749335256829744539500575),(1411,1139544860908806301),(1412,777458383419313630123598946344),(1413,9298240006267967594700),(1414,1540284404378034201),(1416,15503966391),(1417,33853944816845430664527916),(1418,981886983952621703),(1420,534850550051423518200377278598),(1421,86749319824808420141703193),(1422,106115557032093),(1423,56220658967271397736767526),(1424,4421956529798799172582221770121238),(1425,129205569806493),(1426,999919527356243995),(1427,1693472765024043064),(1428,1288114709270364191),(1429,12765709898993713274909),(1430,1139543212648267957),(1431,139103053611165),(1432,123155503390753),(1433,15033966625),(1434,833266548458487961),(1435,132506990485703),(1436,11806461178467179749408),(1437,9298275989428407902297),(1438,9335160511062328361074),(1441,792358098703735967643838373920),(1442,134702188298408),(1443,9150666051479267631272),(1444,29319845686869884500394006),(1445,842272646657925267),(1446,103366643654795),(1448,9187523506430144848025),(1449,614091105900306089425726292136),(1450,12987070831177165439005),(1451,132506654998729),(1453,139100906021032),(1454,842273747243294867),(1455,1589839395187032124),(1456,37783101264017565484982304),(1457,139104396075196),(1458,9076635854411171684467),(1459,5821668117791996939387748397580320),(1460,16711999710),(1461,132506923581645),(1462,136904701657289),(1463,136903761952921),(1464,11437499272096353927190),(1465,11806479192865622130720),(1466,8191345281052122964082),(1467,11806479192865622065184),(1468,1139547610493149365),(1469,1139534413333717165),(1470,1139547609687875765),(1471,9187487461139176210465),(1474,37055942372974816685754161670769606687),(1475,37222907399117639889729507575982874720),(1476,1139543211641249949),(1477,1139539913106366621),(1478,309521584070549408215887773727),(1479,1360031),(1480,86446239720617418101612566),(1481,842273747645841542),(1482,309514329630174497402702397472),(1483,122607828803737),(1485,8191340771957957787802),(1486,9076622342514657140886),(1487,1121511768487010418),(1488,123160268832801),(1489,106115422945453),(1490,128658296766492),(1491,9187482970184066965658),(1492,1292599620019126304),(1493,129207314882764),(1494,6490985159134950370192605347315744),(1495,18136064199188363872485390),(1496,61816607172050968150277726847409750098),(1497,8265123232005697019962),(1498,134705946779861),(1499,156547503143889362376896553364825867280410),(1500,9187482970184066965531),(1501,1121523865061097589),(1502,8191340768109532520602),(1503,12619041175976855355464),(1504,8670811988389457379462),(1505,1040453573673566409),(1506,1139547611097555148),(1507,12618117945200270843926),(1508,1288059732145463310),(1509,103372308143962051557654550),(1510,120409073868934),(1512,8191340768108660023410),(1513,136905372598473),(1514,136905372631244),(1515,1139543212648243404),(1516,842266599142613106),(1517,106114214789273),(1518,127008492830855),(1519,1747454385418018892),(1521,4243192539750364233750),(1522,9335169526510470668403),(1523,1121523315305160857),(1524,9335133493863415980146),(1525,1540294300586934294),(1526,1540294300586934342),(1527,309521584070535900715876286496),(1528,846779544820039794),(1529,34759975017676365386424334),(1530,27808651491859996669722653),(1532,9187491979034602586227),(1533,9335137990867651600585),(1535,105563720712225),(1537,1139531664957284466),(1538,1121515066619011186),(1539,16175169617),(1540,1053944578929967242),(1541,136904298930385),(1542,9187586566719794389107),(1543,1139543211977171160),(1544,5111783788616877406275515687633011),(1545,106115557187752),(1546,9298280536463375671411),(1547,100066162573335),(1548,8043600154838469697559),(1549,9298239979876734877750),(1550,8228090130621636223126),(1551,1112521614615453855),(1552,57128644878783260614418486),(1553,15839617163),(1554,1414228693312036906),(1556,1842004685268148230),(1557,11806479223652350337056),(1559,114859759342597481028821024),(1560,123709890822301),(1561,102816485294234),(1562,29319808829438021958082586),(1563,135805324288170),(1564,309521584070535900715809177632),(1566,129205234262170),(1567,9335137998015349620908),(1568,986375739837407374),(1569,135805324288142),(1571,119861331779730),(1573,1917031),(1574,12282314921),(1575,124807925784691),(1576,1108013067185963177),(1577,1112509519048122522),(1578,13960265887),(1579,9334894774494520754291),(1580,12953297049),(1581,139104396075209),(1582,7121285480151480795289),(1583,106115020071065),(1584,846779544618819698),(1585,1112516116586635318),(1586,1112517215025447111),(1588,896316391606640786),(1589,94905288935630121780789279),(1590,1098981675721973874),(1591,15503540393),(1592,103366643761299),(1593,10551947455322220896270),(1594,123158188458017),(1596,9297870667657008095262),(1597,9799065738),(1599,41377211416037469320923458104017076246),(1600,4990044759108075033841701747089430),(1602,8264825944946160115767),(1603,309519768837001462063827255318),(1604,1053962172860981386),(1605,130304208887976),(1606,842273196212314227),(1607,127005942538390),(1608,132506721820814),(1609,1135039063399309484),(1611,129207784661162),(1612,981886983817388059),(1614,129204025663563),(1615,8855446083757739163790),(1616,11437499272096421175334),(1618,100065759912075),(1619,132506050961550),(1620,1085493967590776966),(1621,1013431976445870237),(1622,16711925874),(1623,128108541304966),(1624,128658297274458),(1625,126458401448070),(1627,16711925943),(1628,129207784546474),(1629,128658297061440),(1630,1540279456575709215),(1631,16510623963),(1632,2066283061724913590286),(1633,1139543212648104124),(1635,12617998506),(1636,12617998509),(1639,102816283992218),(1641,102816753819818),(1642,12416532649),(1643,102816753746090),(1644,1042415336883305605417190965270),(1645,1085491219483164841),(1647,1139547061341700269),(1649,139103993348269),(1650,102815948292238),(1651,842272097640333454),(1652,1135026963334570077),(1655,9150287705671201398812),(1656,9150566928848098377817),(1658,8264979100320718872634),(1659,139104396075240),(1660,999886538786676871),(1661,9297978721614351261750),(1662,136904701427881),(1663,1139547609620979900),(1664,1139544860841803964),(1665,65893393987040002270527639),(1666,1004418178309595250),(1667,129207784521915),(1668,1135028616763613340),(1672,9298244508215709892774),(1673,614092012594616734109985579122),(1675,1892487),(1677,1237127),(1678,15503655095),(1679,136904701657257),(1680,1085496718316118186),(1681,15906332845),(1683,132506923581613),(1684,75264709168105197135134887),(1686,123709823844512),(1688,132506655137993),(1690,128658297323616),(1691,8892344075504718643412),(1692,83566574952471),(1693,129207314825370),(1695,1139531664151781490),(1696,9298140884736309698590),(1697,1117025214578221198),(1699,139104060145757),(1701,11806758473767282212896),(1702,129207314808974),(1703,1139543211977146568),(1704,1116994972370542650),(1705,1860102650486775839),(1706,105563720744993),(1707,136354475475033),(1710,1035930730847641768),(1711,1139516820946321576),(1713,100617394946215),(1714,8855446047466539458593),(1715,351604291002770912147912523802),(1716,129207784693930),(1718,8634076145473603879050),(1719,1135044011470176425),(1721,846779544618852486),(1722,134705946517685),(1723,9187582063122851659957),(1725,123159866613912),(1727,2015451),(1728,136905372827849),(1729,581898015011903361951812608114),(1732,128105185640590),(1733,34760196392146836987838493),(1734,129207314366606),(1735,76171477306278366571667608),(1736,1085489569947107470),(1737,139101174431925),(1738,139104932995288),(1739,9335110950026084720754),(1740,130305752514731),(1742,86871888822305),(1743,9076635854963142369395),(1744,138554573111420),(1746,1499200),(1749,8634112176468639711403),(1750,549708248927772505289469345818),(1751,87421510402183),(1754,129207382007889),(1755,8634076145473402790030),(1756,1121531562716274869),(1758,106114147655833),(1759,11585118260681968443421),(1760,131956831895610),(1761,103371422700243763445039126),(1762,139100771745960),(1764,8043492070650799120522),(1765,15772000422),(1766,1013430877135913114),(1767,8892271984371414827160),(1768,8486340029207381065789),(1769,1085491220153868441),(1770,1747449987975569480),(1772,9335169526508390031475),(1774,9150404784419448447030),(1776,65893947393870761792094364),(1778,1035951623917617313),(1779,15772123323),(1780,120410617757850),(1783,102816283992203),(1784,1121515067424546930),(1785,1121515066753458342),(1786,309521584070576447957808676896),(1787,120409073991835),(1788,1058472370967806152),(1789,129208119943337),(1790,11437499272096421175318),(1791,1139513522210095258),(1793,1004403333560213654),(1794,103366643785875),(1797,128658297012282),(1799,1139543209829310579),(1802,86445058993852977741291542),(1804,100065758928919),(1805,37782326473739374294351901),(1806,1396146674501730335),(1808,1445685719103430682),(1810,94911671576630870917136428),(1811,1121523315305357481),(1813,11342561415),(1814,1013416029702013070),(1817,39033870868490),(1819,74355800923858063028699251),(1822,74962477695182193261068430),(1823,126456388042925),(1824,20771641845889830796681256536807456778),(1825,1360007),(1826,1499271),(1827,12953542829),(1828,792349332072929274772731658272),(1829,1121530463808970936),(1831,9187564042676088766672),(1832,1826846),(1833,132506923409578),(1835,1896107256035295254),(1836,128108541165738),(1837,1359887),(1838,126458938482893),(1841,12953493683),(1842,1139543212648358057),(1843,139104395567261),(1844,127008761438374),(1845,1121523863517569138),(1848,15503646777),(1850,12765583798204147130397),(1851,13651113095330942828587),(1852,1392655),(1853,10552303272130255257631),(1855,1013430877135978650),(1856,136905372737737),(1858,1121528813870080173),(1860,15385102504420222361626),(1862,11806956639297712128032),(1863,32945147266580683985862662),(1864,14020088509750865256508),(1865,9187491980683266064544),(1866,213862125977699),(1868,73752813929218680074698866),(1869,554652149554246332428383944730),(1870,1013431976714698841),(1871,16175136993),(1872,139103321710745),(1873,129758144315565),(1875,86871619674145),(1876,128655344107686),(1878,1121528813333258409),(1880,33853944816841031007215656),(1882,129207313866835),(1883,10551803340134145040398),(1884,9150404801458388541468),(1885,13651725658005238079538),(1886,9298276025712023183453),(1889,1139534415279677597),(1890,15503540359),(1891,319503),(1892,12214067223),(1894,70427898814747242390536340),(1895,2066283061724913590298),(1898,119861331779739),(1900,999899733798363233),(1901,1135037413930401981),(1902,8892384607901230694598),(1903,86871620378763),(1905,16643792985),(1906,1585403414786572320),(1907,1585333595798208544),(1910,102816485367922),(1913,11806974655895244832800),(1916,9335174020214291865753),(1918,3579078226247946592285),(1919,5131994359914411224210022936608790),(1920,9335137985368885264541),(1921,136343804387383),(1922,1540340481685938264),(1923,100063678832697),(1924,8265006123571911745569),(1926,65893393987035604224016527),(1928,15101321246),(1929,1121528813870317752),(1930,981884780364947479),(1932,8043618185727237677083),(1933,9187564038827596390553),(1935,559616303415044578916955267186),(1937,1121528814138876077),(1939,6368961373794592717348336134709297),(1940,1917158),(1941,13872496536165609381943),(1942,9187564045425673183385),(1943,13651108582384392953911),(1944,1135039612953886909),(1945,9298212975316300472413),(1947,11409866898),(1948,9335052420824926757018),(1950,29319808829438023770046493),(1952,1004403333761540234),(1953,1085494518689120457),(1954,1139544860908806312),(1957,9335133493863080435826),(1958,869289297358069913),(1960,626472924587480423713155227800),(1961,8855301930079440609313),(1962,1950076232918024206),(1963,1139531664017686696),(1964,9150566947541339070491),(1965,9150422813660022513722),(1967,8302034753247350628509),(1968,1134990677303369817),(1969,8892393581561353830552),(1970,34759975017691208860557334),(1971,1117024664016519257),(1972,9298140900131283918875),(1973,623996740063539188497021026335),(1974,136355549888632),(1976,1135039612953878697),(1977,9335137998015349293228),(1979,8265123215508995792923),(1980,1080947480969617497),(1982,837753100084912186),(1983,702645111263797276),(1984,75264229494203688565768344),(1985,63145348291007673556275872826944610333),(1991,1562782060006227994),(1992,11585046203638290464813),(1993,16644243545),(1994,1117025213705937063),(1995,1117015865373171770),(1996,136355146301553),(1998,9150593986731289845789),(2000,981871590654828571),(2001,9298240006267967348906),(2002,8486484144393913065499),(2003,34760011924690155161772054),(2004,1116979579207753758),(2005,136354877866097),(2006,136355549855864),(2007,131956831944768),(2008,131956832206944),(2009,1008908579233275962),(2010,1035911485299933273),(2011,1966310),(2013,1925259),(2014,131956831666206),(2015,138554170458236),(2017,34760196392146835175874582),(2019,103371201222221288081719318),(2021,1017933924591100018),(2023,9335169526510873321587),(2024,1085496167016906921),(2026,37783396492986988106031126),(2028,8228072115124017766550),(2029,1017936124017287282),(2030,17833722122377505240506397),(2031,34758794281953104350142493),(2032,34758794281953104350142490),(2033,170979964272662),(2034,9187564038826791084185),(2035,1932107468168167494),(2036,1558308699096301594),(2037,139102986379445),(2038,129204697235598),(2039,1121530463204868210),(2040,6936818046562150465651),(2041,76472675504797274000932979),(2042,1418664121339207706),(2043,4543794599350173914218779511013524),(2044,106394770266968805148852256),(2045,309521583664748077784295014425),(2046,309521583664748076135027572765),(2047,1414190210337841178),(2048,1139513520599122034),(2050,27506087995559712257204238),(2051,1558308699163549722),(2052,1035952721482965170),(2053,106115490029721),(2054,36574249208860683188756511),(2055,129758144315435),(2057,124528251687765581851271193),(2059,1117024664621293710),(2060,72846451592388036992663606),(2061,1121523313359126711),(2063,103371201177208933120147526),(2064,9150449853955188408377),(2065,8633778846318163386395),(2066,34759864256161974921388054),(2067,34759864256161974921388057),(2070,15772434571),(2071,1139543212648259793),(2073,37480131907821365780611100),(2078,129758144512187),(2079,9076635854411373011059),(2081,8670811972445465002098),(2082,1058472368484491432),(2083,9150449851754554531870),(2085,96718677800160054364004384),(2088,1085494519024713895),(2089,34759974954640815620964378),(2090,1004403334365520010),(2091,1035927980457377815),(2094,4464634546622512422937),(2096,1085493969134608518),(2099,1581110),(2100,8043645190834743615543),(2102,15771885707),(2103,1121523313090437255),(2104,710606902395427608525661249562),(2111,12765664862996902928415),(2112,12766061192959391916063),(2113,128658296733720),(2114,309512515282083774287235506198),(2115,65588468875090589756153878),(2117,129207314342035),(2120,436943330768375441549372705586800878829600),(2121,1117015867520663641),(2123,132506923434189),(2124,16175161549),(2126,41210611604508805926315721856813498400),(2127,74961702688698230177996858),(2128,869297543963803801),(2129,8043627195683057156252),(2130,131957100298294),(2131,9003069580891253350514),(2133,1445724207648178236),(2135,5030592236878516465518603496013856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7765b683971059 0x18427b84191d32 0x6ec27f81110076 0x186009807f05b6) (w 0x3efa088caff1c15 0x1bf457f8d351026 0x24b41c1882b1046 0x2ac030830d0222)) (q (w 0x1fc00782db0376 0x4c496813f043e 0x2d74065400f89a2 0x2ac1468d1c80c3) (w 0x32c47e18d34827f 0x21c5a58bc1174a 0x8f414d8edf0196 0x3914496864b057e))) (q (q (w 0x358c14440cb8026 0x2ac00980cb1542 0x2fca065c13f02b2 0x13ec0fa82c11cf2) (w 0x3c496813f0196 0x291c77940cb89a2 0x208c46e86c11f8e 0x24b43aa85f90d0a)) (q (w 0x4fe0658e19001e 0x118c21682430125 0x2e9c646800b0312 0x2fac42340938026) (w 0x1a1445088dd0a62 0x3c44708a3d06ba 0x4fc27e8b6d0126 0x33470c8013125a)))) (q (q (q (w 0x3c325871b0196 0xf44113418982b2 0x8f60ff81bb19fa 0x8f427e8d1f0375) (w 0x62600780130312 0x122c2488b7d1f7d 0x4fc6588d350dce 0x38640078013125a)) (q (w 0xf743a2413f8196 0x32c469a880b11de 0x3c009813f02da 0x62427d80cb1c32) (w 0x16c5b38160827f 0xc844ec895714ea 0x7d462b896305f6 0x6e470c81590026))) (q (q (w 0x6e40da8b8705b6 0x1344065800f027e 0x23a403081ba8197 0x1fc12581551c8a) (w 0x3e0431240618026 0x3c45d3897b0842 0x10e43758689147a 0x192c2f08b9f07e6)) (q (w 0x4fe70c8013125a 0x1d620c4c1f50445 0xbcc07882fb104e 0x142c31285bb199e) (w 0x92e0fa864b0312 0xd743428e570a45 0x3c411888e1147a 0x9a63258aab05e6))))) (q (q (q (q (w 0x1d8c146cb611211 0xc84148875912ae 0x1504125826905f6 0x7d457d81d5214a) (w 0x4fc0dd82db1d0a 0x3c49680611c32 0x56400980cb00fe 0x1da4146821280c3)) (q (w 0x15e4164895705f6 0xebc0fd8d970ad6 0x55472284f90376 0x4c03f892d147e) (w 0x98476a8a0083ab 0x3bb45cf8a3109f2 0x7ec6ae81ba83f7 0x1fc007815903aa))) (q (q (w 0x134403080130196 0x4240828e32801f 0x394426a800e80c3 0x31d2065cbff001f) (w 0x3e065800f09a6 0x13dc20c81dd0051 0x1e747b287b28053 0xcbc1678f508197)) (q (w 0x4c3258b910376 0x2fac3758689028e 0xcc60b8753125a 0x118c2798b6c83ab) (w 0x18942e785e90b5a 0x75471382d50a72 0xfec5f586e50e42 0x305c009892d0c96)))) (q (q (q (w 0xb3c20341d58066 0x1d5a0eec0130c96 0x15dc32441fb9eca 0x7ec3d289330dce) (w 0x305c49681d5065a 0x51c00984e90066 0x1edc19587c683ab 0x51c0ea88470f46)) (q (w 0xcc60b801309d2 0x7ee10887c883ab 0x14dc29183670125 0xa1c31284f3037a) (w 0xbd41188b4517c6 0x192c1678755062a 0x1bac35780cd0026 0xcc60b892d17d6))) (q (q (w 0x28f407881fb0376 0x4c0ea8c151eca 0x24b45f586eb0d12 0x24e0078033182e) (w 0x3363d28d410dcd 0x16c0fd80f119c9 0x2fcc7b28a3d0126 0x2fac3758689019a)) (q (w 0x7540198c17125a 0x2baa049c75b001e 0x14c450c83c91e46 0x2a3412d41d58c96) (w 0x1d743b0813f0b0e 0x1d943aa85310ea6 0xcc009892d1cd6 0x324209fc093001e)))))) (q (q (q (q (q (w 0x84e2988a19079a 0x161c0d8424b8026 0xff457d90a50ec2 0x20ac34288dd0872) (w 0x24b4125803b021a 0x6c60198c170026 0x4c742802901c1 0x6c43a940298066)) (q (w 0x3c09f81bb0052 0xa6009809300fe 0x39ac3b28531108d 0x6c657d8846827f) (w 0xa409f81bb0496 0x3c009809300fe 0xa02014c4d509b2 0x7ec7d0875513ba))) (q (q (w 0xd24193831512ae 0x77400982cf125a 0x3c26c8033182e 0xb047b280cc8127) (w 0x9c0dd81f50562 0x4c49684e91d5a 0x3360198c1709f6 0x1d4c7b2832b0f6d)) (q (w 0x4c496816d1b82 0x202c0198c1709f6 0x3c04984d9019a 0xd22049c4d50052) (w 0x35ec1c4854304e6 0x1fc6f88e6b059e 0x6042d040cd8026 0x9c57f821b1f7e)))) (q (q (q (w 0x60627480330706 0x3c01480cd0376 0x776049801300fe 0x92e01990451015) (w 0x1fc06681bb03ba 0x24c014800f0026 0x13445d084d109aa 0x4e0198afe801f)) (q (w 0x17e2007c00f0e9d 0x9dc7f640298166 0x259a049cab31e26 0x2ce2988d951922) (w 0x3c9a066c8370fcd 0x96e6fe81dd867e 0x14c46ca8e8512cd 0x9ce0fc8d2084d3))) (q (q (w 0x38da13bc6c10a69 0xa36007864b166a 0x7fc42b83cf1085 0x1662148c579051a) (w 0x3e5c3e98e370542 0xa443b18ae50c96 0x7346d2893520aa 0x3e5c0fd4291801e)) (q (w 0xafe27e8e688563 0x1f52148c1cd0522 0x1ecc04c80b712aa 0x3e5c3e987c52042) (w 0x122c80c42c98f8e 0x15243db80430132 0x2dc01442cf888a 0x1a1446e8fc68053))))) (q (q (q (q (w 0xa605b85f90052 0x122c6108ff30f85 0xa43db80430132 0xb240ff8767088a) (w 0xa4426a84ff0a92 0x2dc4aa81fa8053 0x1f4c3e290210f66 0x1d52164c7c71f2e)) (q (w 0x377406d42d58522 0x23740508bca81b7 0x32341388c3285b7 0x57427080f10916) (w 0x9c618f86850e02 0xb9e46e82db1f8d 0x255c18dc9eb0015 0x323438084e104e2))) (q (q (w 0xc9e342815d01e2 0x3c402d832b99ce 0xb9c342815d1792 0x258477182d5016e) (w 0x192c01484fd155e 0xb5626a82910592 0xcb67b384451f31 0x38f407881c719cd)) (q (w 0x1a14193805b02ba 0xfec19682e714f2 0xb5442390a513b6 0xa427e8aaf0592) (w 0x135426c864b0522 0x15e482a8b348053 0xafc007893515b6 0x192c170903f039a)))) (q (q (q (w 0x25047514291801e 0xb1c11481bb079e 0x3c49a8adb20aa 0x7245a342d5839a) (w 0x40fc14882d509fa 0x726170800f0c96 0xfec0868dd515e9 0x23b48498443016e)) (q (w 0xb3e16787c08523 0x1b1482585350fe5 0x3d9417387f10fae 0x13c40dd433f816e) (w 0x1e1c24587c31712 0xfec79e80430132 0xcfc3db87c1059e 0x13fc2a4858d0522))) (q (q (w 0x163c01481c909aa 0x217466c868486eb 0x2dc1c6c23307f6 0x27fa1d7c8ed2126) (w 0x2afc3e143c98c96 0xfec79e80db0f0e 0x1fca1fec7b70f7a 0xaa48258865157e)) (q (w 0xb9c3f887d70d8a 0xb841fe80b71eca 0x1e1c73387c287fb 0x6ec1fd8f3d01b6) (w 0x39a206dc7b70f7a 0x1f5c1548c811f2a 0x36c05b8f650fe2 0x25841d783c907fa))))))) (q (q (q (q (q (q (w 0x1364325837509fa 0x36e01481c909aa 0x8cc1fd84f30725 0xdd64769093075e) (w 0x1f5c1feca0d0fd9 0x1d5405b8f650fe2 0x72426a854906ea 0x211a203c0db0052)) (q (w 0x101c19689db1eca 0x136401481c901b6 0x1c6c16a402989aa 0xb5206dc64b0f92) (w 0x192c06d82e1207e 0x36e0e682bf001e 0xc43e483751ec9 0x1ee405b87e70a92))) (q (q (w 0x251c2458af48393 0x1f9c5ad8abf02a6 0x22ac646831a857f 0x1ffc2e888b70f1e) (w 0x2dc3f383fb057e 0x16c44942bf8f72 0x7d4664822705f6 0xafe3dc82bf0376)) (q (w 0xafc3e483af1ec9 0x161c3fc89610792 0x72427e87f7155e 0x36c3dc88f1016e) (w 0xa43fe87e70fb2 0x1f32014c4d50c96 0x26146f98847210e 0xa2471b8adb014a)))) (q (q (q (w 0xb2c0e6906f191e 0x36e26a800f0c96 0x13c404983cd1431 0x29b2049c00f1e5a) (w 0x42c36586df09ea 0x12441d28af50d22 0x189c3ea81790b9e 0x3c32582d11df2)) (q (w 0x142c63f417989fe 0x35a4279864b037a 0x5e40dd81f91b96 0x1f1c3d983fb016e) (w 0x110c220854909aa 0x5e6007843f17ce 0x7264ac83cf13b1 0x8f65008963047a))) (q (q (w 0x5e621f817903fe 0xd4c36587291761 0x1b941f087211baa 0x123c24684910702) (w 0xfec02180b7197a 0x1f143e387b30f9e 0xc3c18884a68513 0xd4c45f83430df2)) (q (w 0xa8c15283ad0b36 0x13941fb836d0fda 0x2fac7e38ef309c2 0x1b0437e8cbd203e) (w 0x17e4342882311ba 0x5e41448755016e 0x182426a84d909fe 0x5e6049854901b6))))) (q (q (q (q (w 0x237465e843f0479 0xfec0ff85f90d0a 0x5e43f387c90f72 0x5e601480db09aa) (w 0x1f0c2e784910a79 0x192c1688ef90c4e 0x27646a3423d801e 0xe3c1e785cf14da)) (q (w 0x13cc28585630c46 0x7e43258ce30aee 0x28cc37a42899b96 0x1244181899716c2) (w 0x8f40dd82890f86 0x1edc3da87bf07f6 0x2f9c04980db09aa 0x13cc66c4093801e))) (q (q (w 0xfec42e83930d0a 0x1d6c11ec233016e 0x152426a843f0126 0xa2606d87548127) (w 0x1abc332825b16ed 0x18480f42bf8d92 0x198c374815d1792 0x1cb41a14061816e)) (q (w 0x96c15182a516ee 0x1ab435d87251bfa 0x8f43eb80610d8e 0x24c14480b70466) (w 0x182426a84d909fe 0x1ee2030c54901b6 0x5e403087e7047a 0xa406d84d50a92)))) (q (q (q (w 0x24e1e580b280c3 0x3be40788f3315e9 0x2bd2059c00f174e 0x258c79983212046) (w 0x2cc0dd81f518ae 0x216c57a40b387f6 0x26ea0bcc0f11156 0xd419080890106)) (q (w 0x2c0dd8e05199e 0x161c0bc8c8d174e 0x136404987cd0166 0x192c5578b6d09aa) (w 0x1d5405b84fd1a3e 0xa406d83fb00c2 0xcac3e640b3801e 0x139407883dd1432))) (q (q (w 0x16c34486fd02ba 0x29e437586e311ba 0xfec059843f17d6 0x347c3258aaf09aa) (w 0x1843aa80b709fa 0x407a059c02901b6 0x10fc193835d11ba 0x14c413481bb0a36)) (q (w 0x2cc3e388471d0a 0x192c55784d509b2 0x1d5405b84fd1a3e 0x2ce01480db00c2) (w 0x1fe41348457124d 0x2cc3e487f70b0e 0x3c03084fd16da 0xe3442340b38052)))))) (q (q (q (q (q (w 0x13f426c90a513b6 0x8cc31a901e82f3 0x10fc3aa835d016e 0x152c049851b037a) (w 0x13f405981790a62 0x192c01480db00c2 0x27aa014c4d509b2 0xb2c80d40618232)) (q (w 0x21bc0148e508127 0x70c146402989b2 0x3d0400740b38376 0x96e05b8b7081b7) (w 0xb445a88d770c4d 0x192c7f28b6f0376 0x111404c4269801e 0x349c81680da8513))) (q (q (w 0xf1206dc02909f6 0x1e7a146c02909f6 0xb2626c84d50592 0x37c3d780b71289) (w 0x29aa16ac8ed088a 0xc3e086833f19f6 0xc3c3d780990f61 0xc3e2a483fb05aa)) (q (w 0x1e8c849833f0f6d 0x136426a82c9061e 0x2eda146c28d01b6 0x20243e1830f8466) (w 0x1ed2188c10d07f6 0x2dc37a88ad0ca6 0xc442488945132e 0xfec2a480290c96)))) (q (q (q (w 0x2dac134828c8623 0xa3601484fb1a4e 0x1f243dc83fb061d 0x1f9c3d280cd0fea) (w 0x135426c8549051a 0x13ec0b680db0052 0xb1c6cf40db8052 0x35a2146c00f0c96)) (q (w 0x5b405941f983f2 0x2ce816800f20aa 0xc3e2228fab1ecd 0x1ebc82385990f55) (w 0x16243df431b8f42 0x3d9482b80b7064f 0x1662195c30f0636 0x1fc43f687b70552))) (q (q (w 0xb2419587d72126 0x7e405984d509b2 0xb2601484fb01b6 0x1a0a193c3270f75) (w 0xc9c42e80b71392 0xfec059810d0622 0xa427d80db03f2 0xa406d84d91f7a)) (q (w 0xcae05b8f648623 0xc4421f87551f7a 0x7e405984d91b82 0xb2401484fb01b6) (w 0xa406d84d502a2 0x5b401480db1f62 0x3f62059c02909f6 0x3d5c40440db9eae))))) (q (q (q (q (w 0x29424584911fb2 0x6ec0078f6514d6 0x12445c242c9821a 0x18a430a89250623) (w 0xb2421f8445100e 0x24dc3e581bb057a 0x192c3d387db0fd2 0x29406d42c9801e)) (q (w 0x29ac7b28fbf0916 0x6ec00784450512 0x2e1206dc10d07f6 0xcfe6588fbf1e66) (w 0x10fc55f8f3d0f25 0xcfc5bc85c90a76 0x6ec1fd80db101e 0x32ec0f78e0b1962))) (q (q (w 0x2cc01482c90b16 0x136426a828d0b1e 0x20240be8cde81b7 0x1fa449b87cb0622) (w 0x2cc01487a70fb6 0xa3606d84d909aa 0xcfc66f847b0b91 0xb0465d81ef07f6)) (q (w 0x36c146858b055a 0x2cc01484fb001e 0xa469a84d909aa 0x252c00540db8166) (w 0x3c7228c1d017e 0xf3469185a2851b 0xa34160c1f5044e 0x162c3de40db81b6)))) (q (q (q (w 0xa360f79057016e 0x11147df85c90cf1 0xa347b28945087e 0x135426c8cb103de) (w 0x36c05980291c16 0xb2605980291a6a 0x12440dd8bb915e9 0x19e478d85c91f7e)) (q (w 0x3c71f843f088a 0xa340f78d350592 0x135465883fb09b2 0xc4606d80290166) (w 0x3efc1388d890b49 0x124446e805b07ba 0x1b9c5f58a790702 0x7bc14683fb0622))) (q (q (w 0x32ec26a84d91962 0x36c1648e3f1a6a 0x2cc40580b30052 0xa626c886f0052) (w 0x1fcc3e1885d0fa9 0xc0c44287548167 0xa6268802881b7 0x23b421b8ce914d5)) (q (w 0xa401983fb0f72 0xb2667a8af484e3 0xfec13880b715aa 0x1f1a138cc990052) (w 0x9c43db8f1515aa 0x13c435384d51932 0xcc0078c590a2e 0x419c01443118052)))))))) (q (q (q (q (q (q (q (w 0x316464c82c8867f 0x3c19f80b7047a 0x158a11ec02907f6 0x37841e183d512b6) (w 0x31640dd83151e1a 0x51c0ff8e471bf6 0x2b52164c029001e 0x1edc3e38f151932)) (q (w 0x8f462c80290066 0x564014800f0592 0x8f626a83110a92 0x2f6c0c784bf068d) (w 0x8f40c7c00f02f6 0x8f626881590052 0xfec53582d51f2d 0x1fcc15c8a9c8593))) (q (q (w 0xb243db8f150f8e 0x1cac19482b992ae 0xcf406a82cd2016 0x32643ae81590066) (w 0xb26014800f18b2 0x6ec0ea8e0f0571 0xcf406a8c990592 0x3c62c875d0066)) (q (w 0x13f40ac89610052 0x7d44b140d5847a 0x35460990a12016 0xa4019800f12c2) (w 0x1f3206ac23d09fa 0x8f4014803302f2 0x3bf4852417981aa 0xa401987511dc6)))) (q (q (q (w 0x3c421f8ba683ab 0x419c05b8af50dce 0x1d6c01483fb03aa 0x756014814712ae) (w 0x2e8c18b81f51fe1 0x6ea15cc0290066 0xa40078f4d03aa 0xb260e38e6883ab)) (q (w 0x3540bc82b903aa 0x135411e875d09fa 0x13440ac8029031e 0x3c5459087c681ab) (w 0x6dc805827105f6 0xcc5b5826918b2 0x5646b481f10026 0x3c06a84fb0052))) (q (q (w 0x6ec169834882f3 0x9a417181790672 0x35427d801316d6 0x5e6007802918b2) (w 0x24f475480c112d9 0x6e48058329004e 0x7560078033036e 0x8644a682d70691)) (q (w 0xcc01381bb1916 0x7c416c423d801e 0x89c705828d1962 0x3f441a483cd05f6) (w 0x5e40ea823d05a6 0xa406a81590066 0x31641a384d5001e 0x5e600781590052))))) (q (q (q (q (w 0x8ac1e785671015 0xbac12d81f1037a 0x1a0c34286b70cc2 0x37041938a9d0466) (w 0x13ec01480331932 0xa462c817901aa 0x29fa0bcc4d5001e 0x1d7417d8767088a)) (q (w 0x3034169816d0692 0x192c62c89572142 0xae4014814709f6 0x15344054271801e) (w 0x5e413884fb028e 0xa406a8159031e 0xa0206ac4d109aa 0xfec7d08e750de6))) (q (q (w 0x1e7462c879f0f0a 0xcc26c87a50f46 0x135400780d50052 0x9c606a875282f3) (w 0x5e4007819711e9 0x35478882710052 0xaf412082988053 0xa4007864b039a)) (q (w 0x5e61658d1c81ab 0x1f4c77e843f1809 0x1f1c3d9891d0f12 0x9c6014800f0f92) (w 0x359c838805b1351 0x1e1c47683010926 0x111415b42819932 0xa6605b8eb90f32)))) (q (q (q (w 0x3bf41a180971691 0xa6420583010926 0x1a0c411867b0d82 0xa414080b7153a) (w 0x178472540979932 0xa06014800f05a2 0x1e343f882a90815 0x102c3c742998f6e)) (q (w 0xa6404b87b911e2 0x294c2858ea8812f 0x30142f087650782 0x9c404b82b985a2) (w 0x1d6400781b901aa 0x396c63940d58052 0x1f4c77387070d12 0x1e240bc87c9039a))) (q (q (w 0xb5600787c71766 0x6ec1e689410b45 0x3c68e82c70452 0x2b6c51442c7839a) (w 0x11142cc82a103a2 0x3c3ac87950f32 0x1142ab83de83a3 0x2d2422084431ece)) (q (w 0x29451d8a451486 0x7441808493053e 0xb1c16a8c990eb2 0x294335431181aa) (w 0xc04746829f0d82 0xa8456d43178f1e 0xa7c2cc8847018a 0xc043f687f12126)))))) (q (q (q (q (q (w 0xb1c18b81d10622 0x1d6464c80d505aa 0x5e60078179001e 0x7463d9891d0fa5) (w 0x5e43ac829f812e 0x28641ee8b48858f 0x1ecc5d9803b016e 0xb5664c80290f92)) (q (w 0x22fa188ca290f29 0x2d2422084430762 0x19ec2498efd0286 0xa943ae8a9d0d06) (w 0xc4420583010546 0x84c85281b113b6 0x6ec1038afb05aa 0x3540bc82c700fe))) (q (q (w 0x35664c80290eb2 0x216427c8fbb0015 0x192c15e823f134a 0x380a0bcc029001e) (w 0xab451d81bb014a 0x1f243e387891f2e 0x2e5c00741b1801e 0x7dc4af89fa840f)) (q (w 0x15e466f84f91c8a 0xa432582070376 0x1e442c48794840f 0xfd402286de847f) (w 0x290c5228371074e 0x124c5a48af51476 0x2947718072855b 0x21a40a88301055a)))) (q (q (q (w 0x81c7d88c99047e 0x257c78f40738362 0x6c62bc84f903ee 0x15a156c00f0052) (w 0x2b8c6118063073e 0x7e46e58d290b76 0xb2c014864b1016 0x1fc0dd82ad001e)) (q (w 0x5e403982cb1c8a 0x425a02bc00f0052 0xf042a184f9135e 0x117c22b8b6f0c4a) (w 0x1ce1688c050bc2 0x3c0db8271012e 0x4d406a80570c96 0xa7a04bc0290eb2))) (q (q (w 0x1d6409a80d500ae 0x2e941808b20853f 0x9c57f81f1051a 0xa7c03f81bb0222) (w 0x1d6406a8057012e 0x23a202bc1350052 0x18c005824d017e 0x7340148e450452)) (q (w 0x7dc0054097801e 0x72c00780bf01ab 0x35209ac80b1b96 0xa4325829b049a) (w 0x4d44058dcb0396 0x5e41038fb681ab 0x6c406a4135812e 0x5540dd8029001e))))) (q (q (q (q (w 0x4d41658e4500fe 0x25e014800f012e 0x2abc1e484030015 0x13dc19b902d16d6) (w 0x2d5a06ac0290c96 0x1bf209acabf07d2 0x204c0aac2671aa6 0x35409a87d50922)) (q (w 0x5e605b87d30052 0x6ec0e384f11d51 0x71e35782de8363 0x399c3ea88130e0e) (w 0x283419981790362 0x1f4c8108f97016e 0x25c3e487b30f8a 0x14820bcc02900ae))) (q (q (w 0xd8c1f4853320a2 0x34fc2f28abf08ee 0x235a0e5c0290c96 0x72c06f81f78606) (w 0x192c476885f0d06 0x16c6b342078052 0x206c580886d0606 0x99e08680290c96)) (q (w 0x1bfc34481f70165 0x2ce014864b0e0e 0x1f0c05b82a903ad 0x2cc0fbc81303af) (w 0xa410381cb04ce 0x204c3f24207821a 0x111441181cb0dfa 0x81c3da87e310ba)))) (q (q (q (w 0x91c59e8ebc840f 0xfcc005891f132e 0xcdc8168683155e 0xcb4222885f09ee) (w 0x91e014864b11da 0xcc42f290a71e95 0x117214fc0291a7e 0x61c13380b3141a)) (q (w 0x91e0868029048e 0x1f8c2488ba910b9 0x91c156c7e50f6a 0xa7a103c207053e) (w 0x2dc84287ff0396 0x81c3ec87b911e2 0x29341e8892a8397 0x235c34142078c96))) (q (q (w 0x23b406f885f0606 0x99a123c0290c96 0xa4059824703ee 0x6ea059c2ad021a) (w 0x6ea0fbc2071cce 0x7e627b81f90592 0x7e2123c029214a 0x28343ee41f98052)) (q (w 0xcb40c38587101e 0x2cc0fb824703f2 0x99e0e5810d0052 0x7dc3fc81f902c9) (w 0x23c405b90850ffe 0x72c13387d90f72 0x5e602b809702f2 0x13941b6801f00f9))))))) (q (q (q (q (q (q (w 0x1c0c21d8cbd050a 0x18bc24f810911a2 0x240454586c10d8e 0x72e15483032096) (w 0x72c3f9813503ed 0x1fc48498a0d0fda 0x1f9c3db8f150f8e 0x25c02b81790fae)) (q (w 0x32f42348ee6826b 0x7a40e386eb0e0e 0x1f4c8108f97016e 0x5e601487c90f66) (w 0x241427c855b004d 0x34fc19885e508ee 0x26ba0f4c029036e 0x222c7e88e990bc6))) (q (q (w 0xa466f81bb05c6 0x1624506880683ef 0xc3c0c383271f5e 0x15c05981e903ee) (w 0x5e408681350052 0x9dc3fc40b3812e 0x42142c488230ffe 0x1ff469a80b710ba)) (q (w 0x1f643dc88f10fea 0x4d404b81790166 0xdb420890328167 0x10ec65e84e51dce) (w 0x72c0e386eb0e0e 0x1f1c3f890930552 0x1f5c3f387b71e2a 0x25c02b813d0166)))) (q (q (q (w 0xa0410981b08167 0x25da01dc0290076 0x178413483c107ca 0xa400781b9180a) (w 0x4d408881ba826b 0xec6e0802900fe 0xa0410981ba8077 0xae2088c02900fe)) (q (w 0x4d600780290372 0x131c5978b6f0991 0x5e6014800f156e 0x61e40b85871021) (w 0xc1456482150fbd 0xdc422083a70606 0x1bc4098a6511ae 0x247c37e81870922))) (q (q (w 0x2dc42e86831046 0x1824014864b214a 0x5a4423806f821a 0x4d40dd81f902f2) (w 0x2cc01d807f0222 0x4d60148057012e 0x1fc3258073001d 0x40474c40738052)) (q (w 0x2bfc64584f90b46 0x2202080c029004e 0xc342ee857f09f2 0x2bfc03741698052) (w 0x4040b4875d0706 0xec09a80730376 0x15c04b80b300fe 0x146201dc86f0052))))) (q (q (q (q (w 0x1e943d083010926 0xee01d875280af 0x3aa47ed83290ca9 0xa4007900b01aa) (w 0x1794853406f8372 0x1ce0148be91806 0xa427b8fdb0691 0x3bf204bc00f059a)) (q (w 0x4294423875d065a 0x317c03780970622 0x1be01d8033001e 0x1e6c40d828f1df9) (w 0x8c437040978f86 0x1e647b586830616 0x192c476844510ba 0x1e1a059c0970052))) (q (q (w 0x22b43a18a9d0aa2 0x1bf437f86890cca 0x25c05988130e0e 0x2a7442289e28167) (w 0x1edc3c687f10fe6 0x326401987610166 0x116413981d10eba 0x3c62c82070376)) (q (w 0x2ce037803b0066 0xc441968efd108d 0xcc09ac2470203 0x1bc05981f90eba) (w 0x3c03789030076 0x156c7ed406f8076 0x402c0ea8027129a 0x6dc019800f0052)))) (q (q (q (w 0x3c1668d928167 0x3ec418784e082d3 0xc9c54e88230dfa 0x3264059816912ae) (w 0x1bc019800f18be 0x269a059c03b031e 0x316411e81f705a6 0x63c0378033001e)) (q (w 0xc9a0b4c0b30076 0x1d6c187823f1dfa 0xcc0b4818f00de 0x63c0378fb10076) (w 0x2cc48181690076 0x1be3a9803b001e 0xc42039c0731abd 0x10fc3aa875d1dfa))) (q (q (w 0xa46028765027e 0x2d9a059c033001e 0xd2454d8a9d05f6 0x2cc0fc82470eba) (w 0x63c0198c9912ae 0xa403f811100e6 0x3c01d806f05ae 0x2ce6de800e80e7)) (q (w 0x8f40c08b0304e1 0x1fc059803300e6 0x1bc01d818f0052 0x39ac22f85428223) (w 0x44412581bb180a 0x1bc03f80b300e6 0x1d4c007803b0052 0x2fc4c5403b89b2)))))) (q (q (q (q (q (w 0x7347228a1f0452 0x3d12037c029001e 0xc7c2f284f71a26 0x428a039c02908fe) (w 0x1cc0dd81f50646 0x22f439b4111840e 0x1e64407831301f2 0x23b422280df0f5e)) (q (w 0x3ae207cc9572126 0xd041f980971656 0x355417d8d050a32 0x3fda04bc0290eb2) (w 0x179c4d78b5708c2 0x241c681808118da 0x91477682071556 0x4fe00780290076))) (q (q (w 0x14641f98cbd0f6d 0x4fc17d8d05012e 0x1bf436486e3115a 0x35407c84e10e0e) (w 0x255c3ac8d5500de 0x25e01d80290222 0x81c04b82c10375 0x40460d40978076)) (q (w 0x20fc0db80730ea6 0x1ce014803b00de 0x4d206ac1a91321 0xa401d806f107e) (w 0x25c03980f98ea6 0xec18e840880e7 0x332204bc02900e6 0x81c04b81bb0642)))) (q (q (q (w 0xf5204bc0730076 0x1484428854710aa 0x2fc41b38069039e 0x192c0db831d169a) (w 0x2fc2080c029107e 0x6ec0fa83211d8a 0x40608080290223 0x3bc3eb83fd0f6d)) (q (w 0x21bc2e690010ece 0x1cc04b883f0202 0x136401d802900de 0x1c04e80d480df) (w 0x30141688049188e 0xa403f803b173e 0x3712039c00f00de 0x298a04bc02900fe))) (q (q (w 0x333c17980f105f6 0x18a47f782a10b76 0x7d40148d550c96 0x4cc04080d4813b) (w 0x16ec6678def1b92 0x1b246a582a114a6 0x27421f84e10e0e 0x1d646aa81890a16)) (q (w 0x1fc0dd81f51d8a 0x1cc04b89570052 0x25e01d806f001e 0x34c05180e7082d) (w 0x2f6204ec029001e 0xe6014864b0072 0x2744c7861f0781 0xe406981a9006a))))) (q (q (q (q (w 0xa403f81bb03ea 0x25c5b6803b001e 0x1cc0dd81f51d8a 0x1fc007803b0126) (w 0xd626c802900de 0x2e7c0308c471809 0xd40888029001e 0xa4037807f0076)) (q (w 0x23c4a58132806b 0x13e46ba82610b8e 0xa4325847f1dda 0x19bc0e484f88073) (w 0x9c0fa8029147e 0xe4013c1bb03ea 0x23c31e85c680df 0x410c43989130676))) (q (q (w 0x1a41e78f0d0016 0x192c27c81ff138a 0x252c0da80390052 0x18f44fd407380de) (w 0x1cfc2e289af0b46 0x1734005824f18c2 0x202c014894b0c96 0x252c039816d1362)) (q (w 0xa4325803900de 0x1ce26c80350076 0x1364037c06f0075 0xd4014807300fe) (w 0x3bb418e900880e7 0x9c049c02908fe 0x9e01d803500e6 0x271403488ab2085)))) (q (q (q (w 0x1734005409789f2 0x27601d80271296 0x1c127900113f5 0x1fc4a58097013a) (w 0x24c014864b004e 0x1d7401d803500e6 0x3c18a900a804f 0x3e201ac0270076)) (q (w 0xd40dd807f040e 0xec01380291c8e 0x3c54180b2806b 0x1cc01a875c80e7) (w 0x3aa01ac03b004e 0x2040f385c7146e 0x9844868dc9011e 0x2c43989fb09f2))) (q (q (w 0xe403f82d30b9a 0x192c01a894b00de 0x9c03981470052 0x3172014c00f0076) (w 0x391c014819717b6 0x1354007803b004e 0x9e5af8ee6801f 0x72a014caad0681)) (q (w 0x13440074035888a 0xe60e68228801f 0x23fa01dc3011109 0x3c4f3406f801e) (w 0x3c0ac89aa80e7 0x206c18189de80ff 0x2c42049c7e30f82 0xc0c4424097801e))))))))) (q (q (q (q (q (q (q (q (w 0x33c415a8bee813b 0xf4a051c7f10eea 0xe3c1ee88dd1e0a 0x21ac8028a5f0d0a) (w 0x2ce00783fb021a 0x3852069c00f0c99 0x3e5c6a880e79ba6 0x1b0436282db1046)) (q (w 0x1f4c3d98535016e 0x1e1a077c00f0f8a 0x3cf40dd848b1716 0x1ee447682cf0086) (w 0x1b3c27a83930466 0x163c27f8e650d1e 0x353a07cc3fb0a92 0xfac7e789ed17ae))) (q (q (w 0x25c2b780ef01f2 0x238c1ee8a5681f3 0x1f4c3e48f970702 0x39c3b84101816e) (w 0x10fc050821f0d0a 0x2dc08083eb10ce 0x1f4c3d9902107f6 0x3c07c80970f8a)) (q (w 0x8cc05b8aa881cf 0x1f8c3e0880f10be 0x4061fd810d0ffa 0x111411982a91d35) (w 0x36b41ec411191da 0xcac3aa4135801e 0x4340ac8111027f 0x5a6222832a8223)))) (q (q (q (w 0x40408887b50fb2 0x219c21f813e8203 0x3e4073810107d6 0x374c15840e7812e) (w 0x2dc45b87710f12 0x1f542e883fb20ba 0x39c3e287d30f66 0x217207cc00f012e)) (q (w 0x1f0404986bb0cc6 0xaa47674101821a 0x43406d87c30466 0x1ed45c687e481b7) (w 0x25c07c810101b6 0xee443c40db81ce 0x36c4f340e7801e 0x75c3ff40db801e))) (q (q (w 0x421206fc81b01be 0x374c3c140f9816e 0x36e06d875a8203 0x1d1c4198a570c19) (w 0xc0c2d185690c66 0x26ac06d413f8ba2 0x1d7206dc00f02b2 0x1d9c3b18e71140a)) (q (w 0x1f2206dc47901b6 0x3e5c3e990210b32 0xe4c74a829082db 0x8cc3fe83fb0656) (w 0x3f843aa41798f82 0x36c3ab810d155a 0x60650880db8eb6 0x17ec0c4c19f17fd))))) (q (q (q (q (w 0x3c06d818102b2 0x37f44ba8eba831f 0x5ec5ff8aad118e 0x2dc3ab87550466) (w 0x36c0ac818f0eaa 0x182c1f140db8302 0xcac42e8ecf0d06 0x1cc06d87588303)) (q (w 0x5b60b687ce81b7 0x1d520b2ca0d02c9 0x414720418f812e 0x321c5f789710212) (w 0x3c7a14105813a 0x40bc7fa80928363 0x12cc5de848101e2 0x8cc05b86810f32))) (q (q (w 0x25c3e987c10ffa 0x3c06d839b0362 0x2a943428b28836b 0x3e5c3d980b70142) (w 0x12020e3c00f0736 0x3b3a0e4d02f11d6 0x2ef411982a901e2 0x3c181811f0f86)) (q (w 0x37d448087c28397 0x3c5ee41d1888a 0x23ac0e581d083ab 0x6c40ea86ab0916) (w 0x36c04b81c70736 0x2dc64341b5836a 0x7240e5c7ff038f 0x6d43e487b911e2)))) (q (q (q (w 0x25c06d839b0362 0x16c1f98644836b 0x12cc08d856d0912 0x122c05b86810f32) (w 0x8cc0ea800b0d56 0xe6c3e987c10ffa 0x2820ebc00f06f6 0x16c2b640a1816e)) (q (w 0x12e43c38eb711d6 0x1ecc3df85910f86 0x1c1c38086890142 0x7a624584451dce) (w 0x7a40fbc1d50d55 0x22e43c741e98736 0x1aac05b8fdd190e 0x1ee4478823303aa))) (q (q (w 0x6d40eb81e90f92 0x6d606d839b012e 0x2c20285d71a75 0x6d430084f7155e) (w 0x6d63ac80db06f6 0x1e1c75c81c70f35 0x120c5da828a838f 0x12b446288a31b9a)) (q (w 0x75e007837b0736 0x3c50188c11785 0x7e61cd81f703d3 0x3dca0dac0db036a) (w 0x6d2103cb2d1712 0xe6c0fb42139422 0x5646aa81f7895e 0x6d606d81b50426)))))) (q (q (q (q (q (w 0x84e3e98ee70f91 0x10044d78b5706b5 0x856007811b1e72 0x85410fcec50015) (w 0xbec4eb423d840a 0x1cec59c82130c22 0x28411286c50e02 0xdec2cf8205016e)) (q (w 0x25ac26e42139f2e 0x1c0c1a280b71c3a 0x1ce431786c90d5e 0x2fbc30887350e76) (w 0x408410987d50ba2 0x25c3e48f970f66 0x84e3b380db036a 0xc046ec823d0f0d))) (q (q (w 0x8f65f2837b05f6 0x9163b380971e0d 0x246436c85ab177d 0xdcc1d686d10d1a) (w 0x1c0c3098ee710e2 0x174c35a86e31066 0x234c36086c50d8e 0x119c27f823d0682)) (q (w 0x21c211ec4450c5a 0x1c0402d8ee70612 0x8cc05b80a11982 0x3c222823d048f) (w 0x1b044f08b42847b 0x234425c82151e72 0x3a6c566878f01e2 0x5643dc82331fbe)))) (q (q (q (w 0x2f94122823d001e 0x1d9c06d80970426 0x91c3e1423d836a 0x91e00784451872) (w 0x91412381cb0f71 0x25c3b38213047a 0x56443781b501c2 0x84e5f282148397)) (q (w 0x72e03981cb0eb1 0x2dc22281551dcd 0x89439d8a5a82ab 0x330210ac7d30ee2) (w 0x854119902510c6 0x2954102884f1a72 0x303c3aa843f070e 0x36c1bd83eb17ca))) (q (q (w 0x3c04b81cb036a 0x3c4f381b501c2 0x1dc433b893e842b 0x2dc6e9873b0d0a) (w 0x47c18986110142 0x40843ea8bef0ba2 0x1d5421f84670fa6 0x8546988a0313ea)) (q (w 0x3c04b81cb01b6 0xa0c46a8340847b 0x29f2122c84f1a72 0xf4c0e3835d01ee) (w 0x47c1228a55072a 0x8f4119843f07d6 0x34c450189f50eaa 0x25c0e580db042a))))) (q (q (q (q (w 0x404c3c141c7801e 0xa0c64388d11036 0x71c6e9884f1a72 0x10fc3aa823d0466) (w 0xfac6988a0313ea 0x25c10a81cb01b6 0x6d43e680db801e 0x3c0c6438186838f)) (q (w 0x36c0c780b7038e 0x1d6403981b5042a 0x3554007818881b7 0x72c06d81590313) (w 0x63e00780ba81b7 0x6ec1fd8a1b115d 0x740348e2b1f2e 0xe6c3e3838f1a4e))) (q (q (w 0x1f243e984fb111a 0xe6c3e380ef001e 0x3be06d84fb111a 0xfec802805b1a85) (w 0x122c64c8d66838f 0x330c5968abf05f6 0x1a471589e50376 0x1fc43f39093003a)) (q (w 0xe3c2b78d27038e 0x3c27d888d0736 0x72e2498bf4838f 0xe6c3e081110f6d) (w 0x4460e384fb111a 0x2eb43f881cb0f31 0xbac35a86c10a6a 0x43482941cb9932)))) (q (q (q (w 0x22341c789bf03e2 0x18143f8421589f6 0x44411981cb042a 0xe3c1cd80ef038e) (w 0x13ec4df888d03e2 0x36c33c40ef81b6 0x3bc06d89c70223 0x6343de41c7801e)) (q (w 0x36c3ae81c7031b 0x5a465841c781de 0x71c07780db0222 0x3bc06d8d350eae) (w 0x72e00789c6838f 0x1adc3908e7705d5 0x183c22681de842b 0x1b0c39983450c22))) (q (q (w 0x12e432385cf042a 0xbec17e82ff1276 0x162c1548233110a 0x2dc2228efe83bf) (w 0x254479c84b907e6 0x1d842c581df01e2 0x5640e5818d0552 0x71c088858f01b6)) (q (w 0x34d400780ef0eae 0x2752077c0db01de 0x8cc086886b0cc6 0x3b1c48b8226838f) (w 0x43415481c700b6 0x22c20e3c23302a2 0xc9a0efc8d10d6a 0x3eb47d881cb038e))))))) (q (q (q (q (q (q (w 0x71e07780db0eae 0x1a410ac56d07e1 0x13ec538801d151e 0x28343b1423d801e) (w 0x3ec47d6823d064e 0x202c07780db038e 0x18ca077c0db01de 0x71e58485a91d62)) (q (w 0x2ee0078e450175 0x22b43a18a1d18d5 0xc0c36086c30d6a 0xdc41d38412847b) (w 0x204c2718e91007e 0x1bcc38187411586 0x2ec04986bb0d6a 0x1fc475e810d1472))) (q (q (w 0x1f4c40d830301b6 0xa5c3328c248127 0x194431b82210e96 0x2c355908b0916) (w 0xc0c5b982a11c8a 0x3c0f8839b06f6 0xba459286368177 0x1b0436186b50e86)) (q (w 0x2ca42434245801e 0x198c3a086370916 0x1f040ee86bb0d6a 0x9145b98b770176) (w 0x157c2b3856903e2 0x206c18180930736 0x152406d84fb0fa6 0x3e5c04c4093801e)))) (q (q (q (w 0x18bc75a843883bb 0x1ecc7cb80b7215e 0x7743e381cb2042 0x152406d87d50ba2) (w 0x1da2125c0ef0126 0x9b4567426781de 0x372c12a8297013e 0x3145b28ed906aa)) (q (w 0x28c150878d0916 0xa2461c85951bea 0x140038b15088a 0x3c1818549003a) (w 0x30ac159869a800f 0x8f44b8803d0412 0x124451c88a715be 0x27e18185d1021a))) (q (q (w 0x186c36085031221 0x1fa43db82a92096 0x1c04f83030ba2 0x152406d815904ce) (w 0x1e12580ef0126 0x9a051c2a9048d 0xba407884870916 0xc0c319874b0cca)) (q (w 0x7c405187c31bba 0x157c2b385690396 0x24c12580070736 0x3c07780db09f6) (w 0x7c43448e7a800f 0x174435e8adf0e96 0x42042b340938606 0x268c36081f1115a))))) (q (q (q (q (w 0x8844c940a396ee 0x3c2b383db00b6 0x1d040e385ac818b 0x1bc445686650e46) (w 0xe3c06241c78dea 0x26c14981c720fe 0x28c722800b017e 0xacc3bb88cd07f6)) (q (w 0x13ec15082af056a 0x255c24b83030ba2 0x33404e87b90126 0x1ff43ff80db0fce) (w 0x15242c780070f92 0x2c4a04dc00f01de 0x18cc3078fff0a52 0x1b1435a87431066))) (q (q (w 0x26c5b986c10d86 0x3340498497092a 0x17442c785490fce 0x3bc3ff83030ffa) (w 0x36c00387f50f92 0x2dcc05d88f08137 0x159c2b481f1048a 0xc0c04d839b0abe)) (q (w 0x13ec00387c90ffe 0x542003c0ef01b6 0x26e06d8fad013e 0x12dc13a837b0015) (w 0x13ec6e08da10136 0x1c2a480ef01b6 0x1e06d80071f62 0x41204dc0db0cf2)))) (q (q (q (w 0x17440e5818d0552 0x382c13383030136 0x1c69a80db000e 0x374c3bc400781b6) (w 0x27d204dc00f0f22 0x36c7e78bd707ce 0x26a04fc769000e 0xfcc4fb409b95ba)) (q (w 0x3c408684391962 0x2c6c51e80ab0dc6 0x27d421f83eb2026 0x295484180a387ce) (w 0xf9c1f589f51252 0x1d9c00380db1c16 0x75a04fc769013e 0x27c7db40bb9756))) (q (q (w 0x12bc355409f81b6 0x3168558340817f 0x3442548c6510f9 0xfac1cd8d7f0902) (w 0x434245809281a3 0x34421f877513ea 0x24e15a83eb027e 0x4f47ff810d0949)) (q (w 0x183c1bb81a51626 0x13b435a87431066 0x1b1424584150766 0x31421f86c10d86) (w 0x24c61c8b7312e2 0x15242c784db02b2 0x24e00783030ba2 0x3be0078e9d027d)))))) (q (q (q (q (q (w 0x2942188ecd0a89 0x3445c884cb1a12 0x15c4319874b0d12 0x3bc2d2843f0ad2) (w 0x1744316813f0b46 0x24c1f582a10606 0x36c003809f0eae 0x3c6e940d18ece)) (q (w 0x10fc24589f4820b 0x4140688c3912e2 0x17443ab83030126 0x24e04f80070ece) (w 0x3adc5d240d18222 0x2d4c1ec84af00b6 0x1a244b28af30d7e 0x122c2d286bd0e96))) (q (q (w 0x382c18183eb01de 0x1c06d809301a2 0x36c7db800f013e 0xdc458940078eb2) (w 0x180c76c829c8127 0x2a441a0409f801e 0x180c1208b9c81a3 0x21c42458db481df)) (q (w 0x397405d41119dce 0x8b411780008177 0x1b046358b7704b2 0x291434188230d6e) (w 0x43418190851056 0x2ddc03c8a988003 0x1b0463582e916e6 0xc0c34188230d6e)))) (q (q (q (w 0x1c141eb4079821a 0x3c1f58ca7001e 0x4fe35983d8827b 0x34ec6c6840518f5) (w 0x178c4e541c786f6 0x1c3462d89af165e 0x3e74838885e845b 0x1fc408687c10ffa)) (q (w 0xf9c5698d36845f 0x2cdc01b423d801e 0x8bc1cd81c915a2 0x2f5c1168799047a) (w 0x19e42b788ff2132 0xde007881b1f5a 0x8b664c86051e31 0x11142d183dd0669))) (q (q (w 0x1ee47108534845f 0x1bc2b7822d045e 0xaa415b422d800e 0x32c40c6828d088a) (w 0x1bc0ac822d1a6a 0x8b606d80070eae 0xfbc44483890405 0x80e2b78ad3047a)) (q (w 0x13bc57b83a31bc9 0xfac4fa8bfb1252 0x36c11683e70406 0x24ea101c00f000e) (w 0x5ba116c8610b12 0x5647d8830f141a 0x36c1938007006e 0x228a0b7c757021a))))) (q (q (q (q (w 0x191c26285cf164e 0x1a1417d822d1066 0xf9c05b8a9d1516 0xc9c08682a902de) (w 0xdc037820302a2 0x1da406d80070eae 0x80e0788ab082df 0x7248178b370bd9)) (q (w 0x726007839b0ade 0x9441f985cf1001 0x2dd469f8eff0c22 0x8942458ba50e76) (w 0xa3422281550816 0x5640e5818d0552 0x295404d4155801e 0xaa472e80a30816))) (q (q (w 0x1bc69a818d181e 0x72466f820502aa 0x36c3ab803706f6 0x27a04dc00702de) (w 0x166419382a10186 0x1c1c3448763141a 0x2ec7d88111088a 0xdc0ac809b1016)) (q (w 0x1c0b780db0eae 0x2ce42068a9c8137 0x1abc03787c30552 0x44438386c90d12) (w 0x47c44987c2813f 0xf5c05f88ff00b6 0x205c04f87ff1526 0x20247df85890736)))) (q (q (q (w 0x36c01b816f0136 0xde0078757000e 0x8241d381b30c6d 0x1d0c15282a303e6) (w 0x421416c8b491486 0x1f0442e80b70d06 0x1ff4580810d00de 0xc0c31680070fe2)) (q (w 0x15242c78757006e 0x29a41d58eb08137 0x1edc2488b95004e 0xc0c15982a9055e) (w 0x3c5401a4027888a 0x111401385b50f6e 0x1ee447880f8804f 0x26c03780270fce))) (q (q (w 0x1d5c01b80070a92 0x24040c640278b1e 0x32c469a84910396 0xc0c06d80270cf2) (w 0x28b2013c757006e 0x27d43c38d09156a 0x213c52a82a9020a 0xd600783eb0c5a)) (q (w 0xd601a8ec92109 0x16c3ba86e3027d 0x412c44981050d82 0x1d9c01a87b70532) (w 0xc0c00388ff2132 0xfac06d8757006e 0x2dda01ac00f004e 0x1b0463582e90742)))))))) (q (q (q (q (w 0xaa4157806d0d6e 0x2c34188230566 0x18c034886b15c2 0x32c409e810d00b6) (w 0x1c01380350cf2 0x1d5c01b83030c5a 0x10d4309402781b6 0x193c23a86910a5a)) (q (w 0x125c24a803d14de 0x1ad4574883305d2 0x2dcc36086c30d8a 0x21ac37982a1002a) (w 0x29403c81390536 0x1b43b1824d0002 0x180c7228fbb0016 0x434434830304fe))) (q (q (w 0xaa407c40019016 0x5447d68001064e 0x1d5c00380db004e 0x940054001806e) (w 0x198c0f88139010e 0x56078815d148a 0xa6c14e82411ac5 0x3bc59a40258c06)) (q (w 0x2940558781004a 0x15cc1bd8603002a 0x1372012c1c70736 0x15a410486370cbe) (w 0x1b0437e856316ee 0xa8c0f8874311ba 0x1a0c3428823054a 0x2dc54e8a8b148a)))) (w 0x71c07880250f82 0xc0c33c87fd0736 0x4b 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74961444461316533595144223),(1,220453289410566),(3,9150449853950691901471),(7,223),(8,20106541052834212811893061886910078998),(9,129208052883629),(10,40877472935146753865071217373486506006),(14,8486502173637977514081),(16,37389040611228483354066910388191133833),(18,2765620475039357735052277645680919572071579679),(20,96723216019022082289926176),(24,71031291277407797182201887),(25,1581239),(27,74960485203569018073776159),(28,15503646862),(29,299616248522718419313334919194),(32,1414163272303001611),(33,284758249333429941684174258208),(35,544758000112580153331349168281),(36,1728663),(38,1360011),(42,616568799625865172207466274954),(43,41210611604507597074152461537741357085),(46,265729422257152006),(48,102816485187731),(51,1396182408629633049),(55,1499250),(56,8762624936448243253829228864675862),(57,1892466),(58,874013476387037888069861900317),(61,74962293083605374415929496),(62,28110587807869520008265734),(63,132504036319263),(66,83569393803297),(69,8633913996093863223448),(70,1112523810350194843),(73,277331515939620290400600293420),(74,9298023790046486437952),(75,1892535),(76,309521584070616983103435636768),(78,309521584070432314625576140826),(80,127243907144467898371072031),(83,1085496166010282144),(84,36572035410388216220696601),(89,284755528844466888604372951054),(93,76473229096291562841129118),(96,75264524655602621283098758),(98,37783211994006760236449824),(99,1269899),(100,1400672816600842272),(101,3772978844210323613065005844660246),(102,8265123232001669980187),(104,36573843362462369485094944),(105,246),(106,37222278560234260733345524105107112070),(107,4612122915974116999197),(108,1139532212229529633),(109,1117019714067316767),(111,343045836467885702436322351259951177130010),(112,1966314),(115,1053963823471001798),(126,20106885871129542798800657654355329049),(128,76171218979797138496520216),(129,4243165518152599814166),(130,132506251927705),(136,12987566294208600612896),(138,999886538987978891),(143,1135012671697158205),(147,1040434329803808883),(148,999886538988003467),(151,120409074057355),(154,7674485095843945398298),(155,15101231313),(157,126458736631947),(158,76171477306278366437712014),(160,34760196392146835175874586),(162,8855301933377975492641),(163,16980123835),(164,94909864187584743916134450),(166,66801121396443998319747208),(168,131956832157786),(169,9335137989766931775669),(171,123158188490785),(173,1121523866068074662),(178,70730425133798510280761376),(180,299616249703454157419388862495),(181,39881383673095563170576202846341627936),(182,5030631860631401533583998761517088),(184,87971601817753),(188,2765597333843713011240884347076903868150579231),(190,1139547610627752038),(192,2454456315756127118519825099644954),(193,37783174906860529969782809),(194,1013430877135962272),(195,138554573144188),(196,123707944321057),(197,75264524637605818181222600),(198,128658296979510),(199,1117019163707097185),(207,123709957578905),(216,132506654949577),(218,9150643533478849101855),(227,129207314366578),(229,126456119107681),(232,5111617866868770056634002089410592),(234,15503802503),(235,76473229073770265968066718),(238,337597330142290641263390233007294090002464),(239,1022581393780725258655153668122),(240,139103321989277),(242,68009198647803644003737622),(244,1040455223813562570),(245,9187586536482553536627),(246,1013430323420323997),(247,128658296782878),(251,1058472921126363293),(252,129208120254683),(253,5111721883151140672952911658221590),(257,794824608684313550233731817494),(259,9335137998015349620893),(263,1139543212648120507),(264,5111707018196643172749319422083094),(265,626472622171589621556775641203),(266,72544220155519121053286542),(271,127005002711178),(282,8191075032088393662602),(283,17531416866987303042629638),(285,122056529404042),(287,131956831649820),(294,100617327632498),(295,102816350888050),(297,819754100241612915),(301,11437499272096353927199),(302,10738720925),(304,129205167079578),(306,16711999647),(309,1396207697464320022),(313,132506923622573),(317,1540297597712261145),(326,1053968768856997911),(349,1540284403572727833),(351,8782592878151522955068514848997398),(353,1121502422638067854),(354,10738720915),(366,12952805409),(371,1042420474522751468967538647062),(388,36888957269950662928503186135892549654),(397,5030631850959625915637973905571870),(403,131956831862838),(405,34759975017691210404069407),(424,1751958534264283146),(426,135805861191885),(431,31132939250394243316989962),(432,12027750053606685204486),(445,1794187),(450,1112517766459113673),(453,8154420248466060157078),(456,12765628834200420605963),(457,284758249185828961997027688479),(460,9335110969269954388083),(462,3025581310300999901210),(475,8634076145473402552458),(477,1085497817425354950),(478,139104395567159),(491,1085491220154237070),(502,9335174030110903509197),(510,594277109778700493725553319968),(511,120410819158130),(514,120410684416114),(526,67706930168806900073840673),(527,794657),(530,167636614816232281719457502895606133320876244181655574),(533,1135043461982658675),(535,34759975017691210471366678),(537,73752592536779443454320793),(551,127004331729034),(553,93702598165047054264844328),(557,4612231017209721708569),(562,9335169526511544508568),(565,304929225915744166334990841320878624677910),(567,240188176272891670371462545434),(574,5111724360241326109880550195560603),(576,129207382008016),(577,549711876443371380334518304906),(589,11585253399457786454071),(597,123709756645491),(600,9335052420825128337562),(601,121510733349021),(602,9150598470542459920441),(605,65890700316483449778528278),(606,136904298733725),(608,9187491980683265704093),(610,1139527816330846322),(614,623989487837070846992120512666),(615,34760011924690706729615386),(619,990912328639144095),(622,1010265470147132341388369461270),(623,12987070831177367224400),(627,616564265563687257995042103411),(628,139104932995265),(637,15436898419),(638,15705333875),(642,5030498141343689653481935330533408),(648,8892371097101677158542),(649,129204898488471),(652,5030592236878368783466426475479070),(654,9335106470618532126928),(661,127006948868234),(663,544992184525840409),(666,792358098593123057195991621664),(677,1121528813870399654),(678,1135039063265132731),(684,37781108803955435071840278),(690,128655545548966),(694,129207314751630),(698,139103993176234),(701,15503343754),(704,9335151511563211866284),(713,34729468851897359934554559173204582422),(714,309521584070576445756839034909),(719,1139543211574140983),(730,309514329630174497402702463008),(731,68312389427989571186147442),(734,135804921471090),(735,135804921208946),(736,135803847467122),(739,1108019662846050418),(740,9335174030109896605854),(741,1099002567986659442),(742,1384583),(746,13909362977973501091862),(749,8276139231400080858977336694308914),(755,134704470073458),(758,8892366593502050074822),(760,13651113095329869160503),(761,1135043461982355571),(762,626472622134709627167352127603),(764,10552596058882324037663),(769,16577388658),(771,1117028512710443123),(781,36574286156377732552253472),(784,11437499272096421175321),(796,309517654212945806846964482062),(797,9335156013512968044752),(801,252567878638941451745858215942),(802,39050514605199955427965191240903024654),(807,213856219643910),(808,1035949973643051142),(811,960756330244797690802749276192),(812,132506252042379),(813,222652312666118),(814,224851335921670),(815,224853617901608),(816,3449143),(817,3514655),(818,3547451),(819,37782916774058281973399612),(825,3449113),(828,136355147202680),(830,3514653),(831,71032730812568866141749404),(835,284745856257174233466464870422),(836,3547423),(837,216057524879400),(841,14020088505352482938909),(844,3350823),(845,3910943954999190028298),(847,68009604453651418717520008),(850,136905372598441),(853,129207382007942),(855,3547447),(856,1950089428668399638),(858,3383611),(859,3416379),(862,14020088512500852293692),(863,136355079839911),(868,3547457),(870,195168951697480),(873,2332717292293651395036583345496090),(879,3911088087781599674378),(881,3383639),(883,34760196396652087828807702),(884,3514711),(886,132506252296390),(887,27506087995559712257204246),(889,3514715),(891,1085496717980950733),(893,124829782166391139915751512),(897,3514721),(900,11585118278274758623261),(901,11806208973589243494429),(902,139104396075216),(903,1135039612953886907),(905,9298280541963685781675),(906,1139543211977146528),(907,123709823656089),(908,16175046861),(910,126458535739597),(911,3383667),(912,3416435),(915,94909347827387610566189106),(926,139104395993248),(929,3416445),(934,3039553),(951,12987489698378708353056),(959,1917041),(971,1085491219952558233),(980,16175079584),(982,12766061198457352970266),(998,131957100331066),(1000,87971601784967),(1008,309521584070553915114050027549),(1015,1013430876934234265),(1029,16108044518),(1030,1085493967993757830),(1033,12987070831177367224352),(1036,777502511240898437642916806682),(1038,777497377402035896648162828338),(1039,37783175028475312363421725),(1040,122059348320398),(1041,3383583),(1044,9150666047626010296409),(1049,3449209),(1050,9150566931048664883227),(1053,127005674012842),(1054,42041297796421577053251128640680681504),(1056,8486484160886587252763),(1058,2892063),(1059,131957100593242),(1060,8302034746649475555481),(1061,1418687215110324256),(1062,129207382008018),(1063,1116998272919207993),(1065,1013430325634900122),(1070,10551947470167238508575),(1075,9335106470618532085968),(1079,123158188507169),(1080,1585333595798110240),(1081,842271545871089778),(1082,34456378341592113233592338),(1083,11437526296992653131814),(1085,623996742277549348292310483094),(1090,299616248522722925113529073690),(1091,8154325639884241059904),(1094,1139543212648317130),(1095,106115288629401),(1096,284745856257169717222252421142),(1097,36572404390318331136303118),(1098,132506252411040),(1100,10738720922),(1101,10671505551),(1102,240188175866838093827227697166),(1103,2892097),(1108,120407060603014),(1109,102814874558598),(1110,3383643),(1113,2580767),(1114,4503237210805494513561964932472890),(1117,9298140883638609731611),(1120,123709890978001),(1121,139103322218705),(1124,114359880827019),(1125,139102919434394),(1127,120407194820742),(1128,3383607),(1129,36574286084320138514333728),(1132,2810167),(1134,3449175),(1135,36574249204324646089080857),(1136,3246942226541063651350),(1139,819742004003135622),(1141,139103053766856),(1142,1117015865104736310),(1143,34760196392142437129330710),(1144,9150593972441799458873),(1145,999887088878043275),(1147,1392799),(1148,4868238865723254535751849076211744),(1149,139101174341792),(1150,12765709912188456771610),(1151,14899667058),(1152,36573585126059736060846112),(1157,102815814008966),(1158,15772115110),(1159,87971601817739),(1162,10671571094),(1165,2015457),(1167,3416411),(1168,65590940846900451891003414),(1169,127005002817671),(1172,139104395854029),(1176,299616248301339463385859964953),(1177,131957100101662),(1180,1134992872366907451),(1185,1966183),(1186,309519770017737199617038344214),(1187,8265123215508995563547),(1188,12550660235),(1189,1532043),(1191,8633760840166997958711),(1195,1135030266030686301),(1200,132506655146153),(1202,1085496167016906918),(1204,76171219020313594170777756),(1207,846779546565034118),(1208,37783211921949166198521888),(1209,9187564043225642926248),(1212,86748618551282849632485398),(1213,102816753819802),(1215,8892384612299747049672),(1217,1013431426153185422),(1218,1121528813870047413),(1219,13872496542762679066649),(1220,9298275992726473170974),(1222,1196175),(1226,100615985488010),(1228,122059750563975),(1229,13651153631026661179442),(1231,103916399558813),(1232,1116976274834137143),(1237,8892330548208999866399),(1238,6899902032168378056819),(1239,16174973137),(1241,27808651527885493341773846),(1243,74961665682618988334882871),(1244,129207314727054),(1246,1589837195895308344),(1249,16577544327),(1250,15772115086),(1254,7084369466306188484638),(1255,16712130787),(1256,864791194214334487),(1257,9335052420824927125704),(1260,12684992654),(1262,8701708382996231959396763923046432),(1263,11585073225236054728730),(1265,12987070844371908952093),(1266,1085489569477017735),(1267,15503966322),(1268,716156463526002822),(1271,9335169523210190692467),(1272,123709756735648),(1273,9113705002738891890841),(1274,132506252443864),(1275,1139534415481421978),(1276,76171219033846935658741932),(1278,131957100380224),(1281,123709890977992),(1284,13960298655),(1285,136904298930380),(1286,4464621025926280831008),(1289,129203757637771),(1291,13557612703),(1296,623989790068521253647527706780),(1297,74961702850853658038632600),(1299,76170628670473784838586524),(1301,129205569806496),(1302,72845455040316057116434461),(1303,11409776786),(1306,120960977551514),(1312,8670879535237914943603),(1313,27808651491856696322809878),(1314,18136064199188913963876374),(1316,16926990841650492131688462),(1320,869298093719527577),(1322,123709622419609),(1326,12618090913706902216729),(1327,29319698112917294823981070),(1328,10551803340134145040406),(1331,122059750596747),(1333,29319845736440270149648410),(1337,139103993348301),(1339,136902151184556),(1340,3246996269736592064526),(1344,11437445235497895346198),(1346,12654984380961251581974),(1347,139103321989273),(1349,19647258430245742634549270),(1353,1085496717913841799),(1354,1013416031648391321),(1355,981871590655615111),(1358,1288059732145463322),(1359,1067476821644869837),(1361,9335137998014946959541),(1362,549711573584510956456020017174),(1363,284745856294081232413839851546),(1365,846779545558401138),(1367,135255434215559),(1369,1121530463808970968),(1372,1058472371370492104),(1373,1058469622188712051),(1375,1139543210299138205),(1376,8043645209524696244251),(1378,3579082729849252003862),(1379,36574286156395326617550880),(1381,8191340772507713495179),(1386,477879613958434222971333853206),(1387,1013431976244936864),(1388,42041886295828619415887038280378007704),(1395,8043645193034236928064),(1398,981886983818403975),(1400,554644290319046350903282720827),(1402,27808651527870649867649046),(1404,74659803473379272569782472),(1406,940939013525403965817992208413),(1411,1139544860908806301),(1412,777458383419313630123598946344),(1413,9298240006267967594700),(1414,1540284404378034201),(1417,33853944816845430664527916),(1420,534850550051423518200377278598),(1422,106115557032093),(1423,56220658967271397736767526),(1425,129205569806493),(1430,1139543212648267957),(1431,139103053611165),(1432,123155503390753),(1433,15033966625),(1435,132506990485703),(1436,11806461178467179749408),(1437,9298275989428407902297),(1444,29319845686869884500394006),(1449,614091105900306089425726292136),(1450,12987070831177165439005),(1451,132506654998729),(1457,139104396075196),(1460,16711999710),(1463,136903761952921),(1465,11806479192865622130720),(1467,11806479192865622065184),(1469,1139534413333717165),(1471,9187487461139176210465),(1479,1360031),(1480,86446239720617418101612566),(1481,842273747645841542),(1485,8191340771957957787802),(1490,128658296766492),(1493,129207314882764),(1495,18136064199188363872485390),(1497,8265123232005697019962),(1498,134705946779861),(1499,156547503143889362376896553364825867280410),(1501,1121523865061097589),(1502,8191340768109532520602),(1503,12619041175976855355464),(1504,8670811988389457379462),(1506,1139547611097555148),(1507,12618117945200270843926),(1508,1288059732145463310),(1510,120409073868934),(1512,8191340768108660023410),(1513,136905372598473),(1514,136905372631244),(1515,1139543212648243404),(1516,842266599142613106),(1517,106114214789273),(1519,1747454385418018892),(1521,4243192539750364233750),(1523,1121523315305160857),(1525,1540294300586934294),(1526,1540294300586934342),(1527,309521584070535900715876286496),(1532,9187491979034602586227),(1535,105563720712225),(1539,16175169617),(1540,1053944578929967242),(1541,136904298930385),(1544,5111783788616877406275515687633011),(1545,106115557187752),(1547,100066162573335),(1548,8043600154838469697559),(1551,1112521614615453855),(1556,1842004685268148230),(1559,114859759342597481028821024),(1560,123709890822301),(1561,102816485294234),(1562,29319808829438021958082586),(1563,135805324288170),(1564,309521584070535900715809177632),(1566,129205234262170),(1567,9335137998015349620908),(1568,986375739837407374),(1569,135805324288142),(1573,1917031),(1574,12282314921),(1575,124807925784691),(1576,1108013067185963177),(1577,1112509519048122522),(1578,13960265887),(1579,9334894774494520754291),(1580,12953297049),(1585,1112516116586635318),(1588,896316391606640786),(1589,94905288935630121780789279),(1590,1098981675721973874),(1591,15503540393),(1592,103366643761299),(1594,123158188458017),(1596,9297870667657008095262),(1597,9799065738),(1602,8264825944946160115767),(1603,309519768837001462063827255318),(1604,1053962172860981386),(1609,1135039063399309484),(1611,129207784661162),(1612,981886983817388059),(1614,129204025663563),(1615,8855446083757739163790),(1616,11437499272096421175334),(1618,100065759912075),(1619,132506050961550),(1620,1085493967590776966),(1621,1013431976445870237),(1622,16711925874),(1623,128108541304966),(1625,126458401448070),(1627,16711925943),(1628,129207784546474),(1629,128658297061440),(1631,16510623963),(1632,2066283061724913590286),(1635,12617998506),(1641,102816753819818),(1642,12416532649),(1643,102816753746090),(1645,1085491219483164841),(1650,102815948292238),(1652,1135026963334570077),(1655,9150287705671201398812),(1659,139104396075240),(1660,999886538786676871),(1663,1139547609620979900),(1664,1139544860841803964),(1667,129207784521915),(1668,1135028616763613340),(1672,9298244508215709892774),(1675,1892487),(1677,1237127),(1679,136904701657257),(1680,1085496718316118186),(1686,123709823844512),(1690,128658297323616),(1693,129207314825370),(1696,9298140884736309698590),(1697,1117025214578221198),(1702,129207314808974),(1704,1116994972370542650),(1706,105563720744993),(1707,136354475475033),(1714,8855446047466539458593),(1715,351604291002770912147912523802),(1718,8634076145473603879050),(1719,1135044011470176425),(1721,846779544618852486),(1727,2015451),(1728,136905372827849),(1729,581898015011903361951812608114),(1732,128105185640590),(1733,34760196392146836987838493),(1734,129207314366606),(1735,76171477306278366571667608),(1736,1085489569947107470),(1740,130305752514731),(1742,86871888822305),(1744,138554573111420),(1749,8634112176468639711403),(1751,87421510402183),(1755,8634076145473402790030),(1756,1121531562716274869),(1759,11585118260681968443421),(1761,103371422700243763445039126),(1764,8043492070650799120522),(1767,8892271984371414827160),(1768,8486340029207381065789),(1776,65893947393870761792094364),(1779,15772123323),(1780,120410617757850),(1786,309521584070576447957808676896),(1787,120409073991835),(1788,1058472370967806152),(1790,11437499272096421175318),(1791,1139513522210095258),(1794,103366643785875),(1805,37782326473739374294351901),(1810,94911671576630870917136428),(1814,1013416029702013070),(1823,126456388042925),(1825,1360007),(1826,1499271),(1827,12953542829),(1828,792349332072929274772731658272),(1829,1121530463808970936),(1831,9187564042676088766672),(1833,132506923409578),(1836,128108541165738),(1838,126458938482893),(1841,12953493683),(1842,1139543212648358057),(1850,12765583798204147130397),(1852,1392655),(1855,1013430877135978650),(1856,136905372737737),(1860,15385102504420222361626),(1863,32945147266580683985862662),(1865,9187491980683266064544),(1871,16175136993),(1872,139103321710745),(1875,86871619674145),(1876,128655344107686),(1883,10551803340134145040398),(1884,9150404801458388541468),(1889,1139534415279677597),(1890,15503540359),(1892,12214067223),(1901,1135037413930401981),(1902,8892384607901230694598),(1906,1585403414786572320),(1907,1585333595798208544),(1910,102816485367922),(1913,11806974655895244832800),(1919,5131994359914411224210022936608790),(1920,9335137985368885264541),(1921,136343804387383),(1924,8265006123571911745569),(1926,65893393987035604224016527),(1930,981884780364947479),(1932,8043618185727237677083),(1937,1121528814138876077),(1940,1917158),(1941,13872496536165609381943),(1943,13651108582384392953911),(1944,1135039612953886909),(1947,11409866898),(1950,29319808829438023770046493),(1961,8855301930079440609313),(1962,1950076232918024206),(1964,9150566947541339070491),(1965,9150422813660022513722),(1967,8302034753247350628509),(1968,1134990677303369817),(1969,8892393581561353830552),(1970,34759975017691208860557334),(1971,1117024664016519257),(1972,9298140900131283918875),(1974,136355549888632),(1976,1135039612953878697),(1979,8265123215508995792923),(1980,1080947480969617497),(1982,837753100084912186),(1983,702645111263797276),(1985,63145348291007673556275872826944610333),(1991,1562782060006227994),(1992,11585046203638290464813),(1993,16644243545),(1995,1117015865373171770),(1998,9150593986731289845789),(2000,981871590654828571),(2001,9298240006267967348906),(2002,8486484144393913065499),(2003,34760011924690155161772054),(2004,1116979579207753758),(2006,136355549855864),(2007,131956831944768),(2008,131956832206944),(2009,1008908579233275962),(2010,1035911485299933273),(2011,1966310),(2014,131956831666206),(2015,138554170458236),(2021,1017933924591100018),(2023,9335169526510873321587),(2026,37783396492986988106031126),(2033,170979964272662),(2035,1932107468168167494),(2036,1558308699096301594),(2037,139102986379445),(2044,106394770266968805148852256),(2045,309521583664748077784295014425),(2046,309521583664748076135027572765),(2048,1139513520599122034),(2051,1558308699163549722),(2053,106115490029721),(2054,36574249208860683188756511),(2055,129758144315435),(2059,1117024664621293710),(2064,9150449853955188408377),(2067,34759864256161974921388057),(2070,15772434571),(2078,129758144512187),(2081,8670811972445465002098),(2083,9150449851754554531870),(2085,96718677800160054364004384),(2094,4464634546622512422937),(2096,1085493969134608518),(2099,1581110),(2100,8043645190834743615543),(2102,15771885707),(2111,12765664862996902928415),(2120,436943330768375441549372705586800878829600),(2121,1117015867520663641),(2124,16175161549),(2126,41210611604508805926315721856813498400),(2127,74961702688698230177996858),(2130,131957100298294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34ea013c2031515 0xdec0528049002a 0xd602d8d8c802b 0x3c0ae80f11549) (w 0xc08482e8807b 0x8e443a86a30412 0x2c2401e80af016a 0x1b24344866516ee)) (q (w 0x23c447681110e0e 0xc0c15982a9055e 0xd2001c39b0a92 0x2a745e4806381e2) (w 0x208c38181110f72 0xc5b986c10d8e 0xdc000802500de 0xe06d80070eae))) (q (q (w 0xaa4222828d004d 0x34d40e5818d2096 0x36c0ac80250006 0x43ab80370606) (w 0x1bb2001c00f000e 0x36c1cd8a9320c2 0x632012c0030002 0x1a40058fcb1126)) (q (w 0x19e409e837b00b6 0x36c001802509f2 0xdc181862d000e 0x442001c0010eae) (w 0xc9c82586c70e06 0xdc3ab8fb111fe 0xc7d6880b000e 0x96007800101b6)))) (q (q (q (w 0x934254887b0b8d 0x5400586ab080a 0x561bd86031c8a 0x208c44980631539) (w 0x54193904b0d82 0xc4058fad004a 0xdc31683030002 0x1d6400380db0eae)) (q (w 0x162403f87628003 0x327431b40038ebe 0x3c080400788e6 0x406d8002802b) (w 0xe0078b688003 0x7aa012c00f196d 0x128c5a440278bfe 0xf6422803c806f))) (q (q (w 0x10fc4f881a31f25 0x305c62c878680c7 0x56401981611d6e 0x2594287864c80f3) (w 0x1bf427283dd0b4a 0x23b485280791046 0x1e600784db0066 0x1b741b583f3177d)) (q (w 0x30a43c38bbd1a76 0x57c75b80b501e2 0x1bf434486e302c2 0x1e41cd81110e0e) (w 0xcc47687c109fe 0x26f203cc00f09b6 0xd2443885250542 0x86c10c83dd0b42))))) (q (q (q (q (w 0x42941138d91040a 0x1f0a03fc00f0066 0x23c3c389d30b2a 0x15b41b388a90262) (w 0x1fc1cd89b91b1a 0x1f04476807900b6 0x136c1bd81590066 0x7c3214079801e)) (q (w 0x139427083f706da 0xd2203fca790876 0x1d9a047c1bd0aca 0x1bf412d808f0222) (w 0x1a1441182a10cc2 0x1e41198bc91982 0x122c2f98432811f 0x1e640dc843f1aae))) (q (q (w 0x139427184010962 0x3dc102821910e2 0xf744d7870301e2 0x36443568ad5044e) (w 0x2c0de876304b6 0x1d842c38d170452 0x2dc26d837b0066 0x122c5a4409b801e)) (q (w 0xd9c1ee80f10d56 0x26c4dc8d4d1b1a 0x1e405b808f00b6 0x23e4a7880e80f3) (w 0x161c3b183eb12c9 0x148c25589f3011e 0x214c3a8408f89fa 0x2dc54e8a6101e2)))) (q (q (q (w 0x23a04dc75d20ce 0x37f421d81bd06ba 0x1a1433088dd04b6 0x1d7483380b70136) (w 0x1e43ae806300f2 0x1e3c183868a80c7 0x3c408d869513be 0xfcc00f8de90382)) (q (w 0x1adc05b8a790876 0x96c0ec88dd0d06 0x33045e486850cc2 0x1c9c6f4408f8466) (w 0x16c42d783f309e6 0x182c047409b8736 0x98c1bd87fd0016 0x26c0f482331982))) (q (q (w 0x1adc39081d50d56 0x8cc27f8bc90d06 0x1adc6df408f8736 0x12cc34187ff0f1e) (w 0x1aac54e81e911d6 0x36342b6836701e2 0xe6c047805b1372 0x1e4833823300c6)) (q (w 0x16ac306406380e6 0x16940de8525050e 0x1bf443883dd12ca 0x1a1441188330cc2) (w 0x111405b8bc914f2 0x14942e88ac680f3 0xf742cf85a10faa 0x89c28882050436)))))) (q (q (q (q (q (w 0x111403c805b0452 0x1f3401987b306f6 0x6f458f4079801e 0x3a7c4b281a30a4a) (w 0x1e43e483eb0f52 0x1e601987b30f9a 0xe6c08884450079 0x2eac7af8482807b)) (q (w 0xf43e48abb03d2 0xdec0ac80790736 0x3c01987b3016e 0x18e03187d300e6) (w 0x1bf412d81d900fd 0x1a14411866111ba 0x8cc05b8bc91492 0x647f1828680f3))) (q (q (w 0xcbc5284017802e 0x305c3e1878713de 0xfec7b280991e7a 0x429447687b70a92) (w 0x136c0ac80330f82 0x1fb40b488148033 0x25e402e8a9c80ff 0x2dc03c805b002e)) (q (w 0x5e200bc00f0466 0x161c00b9093088a 0x136c019801900fe 0x1fcc2e887f0802f) (w 0x13fc00b40198b5e 0x5e039875700c6 0xf9447d832f008d 0x4d43e1819d135e)))) (q (q (q (w 0x16c24584910f0e 0x2cc60b8a6b1e7a 0x1edc78c80cb07f6 0x56401987b311da) (w 0xaac212404789b6 0x4342228c590eea 0xcc56a8f591932 0x5c02380b709b6)) (q (w 0xf746c8405d80c6 0x1b8c02d86fd09ca 0x3e5c1fd8beb14f2 0x11c05b805d0f8e) (w 0x5c26d80630066 0x17544c34017801e 0x1dd43f985d10556 0x5c4f340478fe2))) (q (q (w 0x8cc0c04017801e 0x211c3e68f6d021a 0x37f4357807080bb 0x67c3ba844b0556) (w 0x8cc3f985590f1a 0x3262038c00f016e 0x2a1c3ba893103c2 0x1e63f887e700e2)) (q (w 0x13d41d484150d99 0xe4c37789b306de 0x4341fd832b073a 0x1fe11980b700f2) (w 0x419c02e854909fe 0x2bd202ec063002e 0x1c5c0cf848b1932 0x130c323408f801e))))) (q (q (q (q (w 0x32642e787d5065e 0x1dc446f905d08b6 0x1f2405b83fb011e 0x419c02e87d30f8e) (w 0x1c202ec063002e 0x33408681a10e7a 0x2dc56a8f591932 0x174031801720ce)) (q (w 0x1dc464c88de80e3 0x1f243d481a30342 0x17403887d30f8e 0x3c4f3801700c6) (w 0x3d5200bc00f16d2 0x139408687071832 0x2eac4f8405d94be 0x386a031c17b1576))) (q (q (w 0x5ec1a740718932 0x2665998016811f 0x5c04c806301c1 0x26e007819e80c7) (w 0x97c10585550d35 0xbac83f803f03b2 0x247c0b18dfd13be 0x1b9434486af0cca)) (q (w 0x24845f58be30dd6 0x1d5411980b7087e 0x5ec655403f821a 0x40343b3409f801e) (w 0x5ec01f8d2d0916 0x18c3ad80330eaa 0x28e00b80990eae 0x3042055c4bd1931)))) (q (q (q (w 0x27c06c8d9d05ae 0x17f43ad803f1a5a 0x18c04c87570146 0x5c019817b02b2) (w 0x18e20f875c807f 0xfac5ab8a030309 0x434081409f82f6 0x13bc21f848b0eb6)) (q (w 0x2dc0bd83eb112a 0x27c00780330eaa 0x1d5c04c803f002e 0x1d5405b81e4802f) (w 0x1ca01fc17b0066 0x2667db8017802e 0xd7445687ad07b5 0x124426f8ac50dfa))) (q (q (w 0x360c1b4409f801e 0x28e2b689b906b6 0x2f52059c0171e51 0x34ec30384870846) (w 0xcc37b864d0736 0x5c27d80f10132 0xcbc5b140bf801e 0x1c1c33281488187)) (q (w 0xf7402e84e500b6 0xd2458e84470d4a 0x1dd4061804714ee 0x4c0198c9918b2) (w 0x43400b80b70466 0x11e0598099017e 0x31643ba852f0021 0x326442087f12126))))))) (q (q (q (q (q (q (w 0x11c05b8cad038e 0x5c05980f1021a 0x2dc56a4011801e 0x366472c40478022) (w 0x32b401e876680bb 0x1742f6403d801e 0xf741ae85a30b4a 0x3c6ab8ff911c2)) (q (w 0x31646748ee480bb 0x1bf405b803d00ba 0x11c6568a9d1046 0x26400b80b30022) (w 0x291201ec00f0066 0x33dc17d8e5903e2 0x4405b803d16c6 0x26405980170066))) (q (q (w 0x122c3224011a0ce 0x443ae403d87e6 0x463ab875d05ba 0x17441a48a770fa5) (w 0x22d431b863105f6 0x22344e185690faa 0x3c1cd864d0abe 0x75c54f8b0a808f)) (q (w 0x176007839b0abe 0x32fc02e8bf90c0d 0x440ac80330736 0x3b2202ec01709f6) (w 0xbec54a40998066 0x1a0c35b81bb13be 0x2f6c04d8b911932 0x3eb205fc0110346)))) (q (q (q (w 0x16243be40a98152 0x1fc03c810d0152 0x8cc00b801109b6 0x10541b786de80f3) (w 0xe7417583a9008a 0xfec35b86ef1366 0x5740a886830656 0x8cc05f80790156)) (q (w 0x4c3ab85490022 0xc9c04c805d002e 0x2022022c0170066 0x1d8c5d785891ba2) (w 0x7c40d08d3b01e2 0x27c460b85bd00b6 0x27cc58580a30ac6 0x2ec72e85851756))) (q (q (w 0x1d5c0ac80330736 0x11432680170026 0x403a02ec00f0022 0xbec5218a45071e) (w 0x1c5c54a848b1926 0x32640a881bb150e 0x1d5c0d18bdb0136 0x17404c80170026)) (q (w 0x142413d40798022 0x1fe2c4877d00ce 0xd840e086990db9 0x184c00f837903c6) (w 0x19c155827b01ba 0x237403f87791f6a 0x1a1441986730cc2 0x1d540a88fad10ba))))) (q (q (q (q (w 0x32b402e809900f2 0x1143ab80170066 0x12f403d401f801e 0x1161f580330342) (w 0x1a46cc8caf0dd9 0x3a7c6c88f631cb2 0x5c0ac80330f52 0x114007801107d6)) (q (w 0x441f590991092 0x2eaa00fc00f003e 0x3672022c9f11cba 0x53202ec1e1150e) (w 0x6ec166838b0042 0x28846ce843117b6 0x3c0bd8cab09da 0x4401f834c8043))) (q (q (w 0x115455c403f82f6 0x8401f8d9d144e 0x1140ac801300ba 0x5c008801f02f6) (w 0x1dd2008c0b3001e 0x443a9401780ce 0x7e007823a8023 0x1ac162906d0469)) (q (w 0x41b40054021801e 0x14447b403f858a 0x14644c844f008b 0x4400f80c711e5) (w 0x85c049405d801e 0x13842718693076a 0x19f438187410286 0x386c35d86b507f2)))) (q (q (q (w 0x1e446e88fa50e12 0x1e63f484910f96 0x1fc484985950f19 0x3cbc00c407b8f8e) (w 0x85450440198466 0x3c1cd839900d6 0x2c2c1df8a0880ff 0x1aaa049c39b0abe)) (q (w 0xe6c03581d5193e 0x1fc04984fb001e 0x10a049c01100ff 0x15243e38bb31eb6) (w 0x1dd415586208133 0x39d43b540a38fe2 0x22b405183fb161a 0x1c1c37e86af0dc6))) (q (q (w 0x162404c8d570ede 0x26602e8193032e 0xcc04c882902d5 0x26602e8193032e) (w 0x1d7c2c48f7911f1 0x2645b4815107f6 0x3c02e8193032e 0x3d8440f87748133)) (q (w 0x2a66748f7f088e 0x262055c0430f19 0x11aa049c0110126 0x355c3fe89b7015a) (w 0xcc19e8fb104ca 0x24c03f81970eee 0x1fe070805d0022 0x2a941ae81671371)))))) (q (q (q (q (q (w 0x3c1cd80ad0576 0x1cc7db40938e9e 0x1ac6c4407f80fe 0xef45b1832919ee) (w 0x2ce008807f0133 0x364417283dd1095 0xc2c47b806b03e2 0x2cec67782330946)) (q (w 0x65c03f80331eb6 0x2ee007805d0326 0x1f4c25185d10a09 0x328205fc7d50f12) (w 0x206c15586130a06 0x1c1c35787831012 0x2fb2061c7011066 0x1ec03c80190a0e))) (q (q (w 0x1bf406187250dc6 0x35fc67484e113ba 0x163c01980bb0c0e 0x2fc119854900fe) (w 0x440cb81930166 0x1b8c15d401980ba 0x278c7fe86fd0a02 0x1e243e987cb0556)) (q (w 0x364203dc7d50ee2 0x2b403582290b26 0xcc3c188091036 0x24a05dc00f032e) (w 0x24e27086fd0dc6 0x19c3f88835013d 0x6f41ee874f015a 0x24c03582291b22)))) (q (q (q (w 0xcc27087070d5e 0x355c05d819300f6 0x1fc00880b3032e 0x26ba033c00f00ba) (w 0x255c240884d07fe 0x64c03f80670916 0x64059805d0022 0x1dac57e87748033)) (q (w 0x1ee0cb8f7c80cf 0x285c654802f171d 0x8cc05480938736 0x64c0cb807f00f6) (w 0x1ee059805d0022 0x1bfc3a18013008d 0x1e240568b550422 0x11e27d87d50ee2))) (q (q (w 0x27e3c18a5d0fe5 0x19c0568a810575 0x1b8c456809f00f2 0x1bf435686bb0e92) (w 0x24c67484e113ba 0x163c03d80470466 0x64c0cb854900fe 0x32b4059805d0022)) (q (w 0x26e200cc00f0032 0x133409281670a56 0x35fc1cd837b06aa 0x362c0514047801e) (w 0x355c05589dd0d5a 0x13fc0cb8549017e 0x2640238ce913ce 0x4402e81930032))))) (q (q (q (q (w 0x645b4800f00fe 0xcc0454019801e 0x17400881970032 0x23da023c07f077a) (w 0x1fc00c83bd1b56 0x1512033c00f0022 0x1ac6c78969194e 0x1540694079801e)) (q (w 0x23dc03c80c1000a 0x65c0c98067171e 0x6403f805d0022 0x15600784ea800b) (w 0x13ba033c00f07b1 0x3c1ed4079801e 0x22e007817680f7 0x5d204cc00f02e5))) (q (q (w 0x3c24240a3801e 0x2ae0078a668153 0x2f42059c00f0df5 0x3c4f240bb801e) (w 0x30e0078b9a817f 0x2b2a063c00f1041 0x3c23e40cb801e 0x3660078a26819b)) (q (w 0x35b206dc00f1331 0x3c32840dd801e 0x3de0078ad681df 0x288a07cc00f0981) (w 0x3c00e4101801e 0x40e0078edc803b 0x36aa084c00f11e5 0x3c1db410d801e)))) (q (q (q (w 0x4c6007813a8237 0x32b209ac00f19f1 0x3c5a94139801e 0x4fe0078db68277) (w 0xf5a0a1c00f1d25 0x3c6c84149801e 0x4a60078128829b 0x120a08ac00f0229)) (q (w 0x3c6554155801e 0x57600789aa82b3 0x34a007c00f0611 0x23dc3898d8f1886) (w 0x1740cb804700d6 0x1403f80110032 0xdec0aa40058eba 0x66c01040198736))) (q (q (w 0x1f4c7c1881a8043 0x1760cd87a8808f 0x1fe1f58bd30315 0x661cd81e90031) (w 0x17c2028c19b00a1 0x2dfc04741559312 0x1d540318004811f 0x248c00540058066)) (q (w 0x14010880a80c7 0x8402880048043 0x17400240218022 0x1d4a002c0110042) (w 0x390a008c0050002 0x143ac4021805e 0x250c506880280a3 0x1f44042405d9f62)))))))) (q (q (q (q (q (q (q (w 0x1740bd8fb1007e 0x5c202ec01100a2 0x1747d640858322 0x294078891480bb) (w 0x59e6fe81df02c7 0x2cc20b4c60701a5 0x26201fc03f0fa2 0x21c205ec0bd1e12)) (q (w 0x1c0c3ae816b980e 0x15bc02885350d8e 0xfc3ac405d80ba 0x1402e817b007f) (w 0x221202ec7670022 0x1e6c49c868702c6 0x45c6c641638552 0x1743b4411780d6))) (q (q (w 0x26e401088ce82df 0x15240ee87c71b1a 0x140407e402180d6 0x45c3b887c71ff6) (w 0x3ecc06b8789010a 0x14415487cb0042 0x5a010c16f0022 0x255c3f480850a06)) (q (w 0x240479581110b6a 0x23444198703088a 0xc0c36086c50d8e 0x440b780212096) (w 0x1d7402882a900ba 0x1072010c41f002f 0x41b4598805d82f6 0x1400b80210fb2)))) (q (q (q (w 0x3a9a00bc7670022 0x1192010cd55020a 0x274206bcec3020a 0x260c03c40fd820a) (w 0xfac035814c8223 0x1ac088416f84fe 0x5bc7db411187d6 0x132a00bc0170022)) (q (w 0x1e407b87191756 0x44207bc3eb112a 0xd4560417182f6 0x1454e8bc901e2) (w 0x17602e8c74806b 0xd600280350f41 0x29435a849b1229 0xc0c5b98c870d82))) (q (q (w 0x56460580f882e7 0x16c01e40f9832a 0xe6c6c68d3b146a 0x56654e80f1007b) (w 0x1ea0baca731789 0x11b402d835d071e 0x1b8c4568161087a 0x58638386fd0d12)) (q (w 0x5de58986b51f21 0x1a0c07886b71031 0x1ec43ff8159007a 0x2dcc01a403d8fca) (w 0x18ac33186c10542 0x20742ce86bb0d6a 0x2eac1ab8bb51bf2 0xe6c2af80172132))))) (q (q (q (q (w 0x7c401e8bd51f6e 0x13ec0ba8005192e 0x5c84c87570466 0xfec5db40359f6e) (w 0x1ec440487f31ed2 0x25143eb403d8466 0x15a460341598fb2 0x96a0bcc63709c6)) (q (w 0x30a435c81bf0cc2 0x2dc1198a4505ca 0x18cc72c8bba8303 0x197c0c081f1041a) (w 0x1c1c3a5817909ba 0x1dd415f8b6f0dd6 0x42642a487e70fd2 0xa9415081830606))) (q (q (w 0x9fc05b8c870546 0x21744598c6a8303 0x8cc05b81590302 0x1c0c3a0817882b3) (w 0x7c417286bb0d6a 0xe3c2b4866682f3 0x1b7a0c0c5670ac2 0x204c27183a70886)) (q (w 0x43c379870308da 0x7c417284cf0d76 0x1e8c18183fb0302 0x5643d087a51a82) (w 0x13ec0ba8549081e 0xd401e8bd50466 0x13ec0ba8549000a 0x5c7db90990eae)))) (q (q (q (w 0xe3c1ee846e806b 0x2bb41b48ca918aa 0x4d44f4415981e2 0x4d60428159122a) (w 0x1dc47be80ad03f5 0x15740c041598f92 0x4d408f8d81018e 0xfec2488159010a)) (q (w 0x143e487d50f8e 0xd4049906d00d6 0x5c7db84fb02ea 0xa9c05686b0818f) (w 0x27e04f87830dd6 0x47c3cd88bb0da5 0x1fcc1fd809f010a 0x8cc00287e50ffe))) (q (q (w 0x255c0bc8226826b 0xc0c0b99069010a 0x1ac00287d70fce 0x24c06381350466) (w 0x3edc27d8175006a 0x111c3734159802e 0x1e2c042877313a2 0x195c1d3835082f3)) (q (w 0x1b043a0846d09c6 0x1ad408786f30e06 0x7c417284cf0d76 0x12440bc83030302) (w 0x43e1fd80710a92 0x1e3c0b980851909 0xfec038810f0fb2 0x31c119813502b2)))))) (q (q (q (q (q (w 0xd4049827f000a 0x3edc00b84fb02ea 0x21ba01ac0170272 0x1401a817b007e) (w 0xfe7408c30806b 0x2dc1fd8af51932 0x31e245879f0f8e 0x1e843eb80b71f4d)) (q (w 0x2dc3318b90821f 0x3e844ef87530d76 0x43c01e8303007e 0x5ec5e28549018e) (w 0x27d424583eb0286 0xd403f90991416 0xf600280171f6e 0xda406d8aed1b5d))) (q (q (w 0xf407c8c551a12 0x27d45e283eb00fe 0xd400b90991416 0x5e00b81391f6e) (w 0xd615380ad190d 0x1f1201ec0a50131 0xc6a01fc00502da 0x2663d787a5088a)) (q (w 0x1ac00581251b19 0xdec1cd81d50132 0x274400788ee818f 0x2b9c042884f0ee6) (w 0x1f643eb84450086 0x10e035827f0fc6 0x452087c3fd0fe1 0x29425d4135994a)))) (q (q (q (w 0x4d40058113122a 0x9fc042884f1aae 0x43c3f341439a2e 0xc042cd8aa6821f) (w 0x3d9c3cc8835213a 0x43c1fd8005088a 0x3cf4506879882b3 0x43c1fd815911f2)) (q (w 0x1e3c7bb803a821f 0x10c0a1810f0ffa 0x31c27f85490132 0x9fc00b81b5007e) (w 0x6d43a9403f800a 0x3bfa021c005002e 0x130c04d8fa9182e 0x1d3482540998f5e))) (q (q (w 0xfec04c87b102aa 0x1ebc13f81f70f46 0x3e8401d87848133 0x1e7c3d080990032) (w 0x5c0da87af139a 0x6613f803f000a 0x2f1a04cc19503d9 0x243c22740c7950a)) (q (w 0x2b4448410f832a 0xea0a1c7750f1a 0x2b448a876b01e2 0x1ba45e3403b814a) (w 0x37f434386ad0ed6 0x58c75081430076 0x2b43c0414382e6 0x1e64750868702ab))))) (q (q (q (q (w 0x43c0b981431036 0x3ae4038881a821f 0x1fc41fd80851d42 0x7e408789a10552) (w 0x643ab82330eb2 0x9fc01f8005002e 0x8045208a128033 0x2264227803f80a6)) (q (w 0x640bd80170086 0x14d444f816a8033 0x30e43d880438ade 0x9fc3d789cd088a) (w 0x14e43787a50f42 0x43e1de84c3187d 0x105422883b302ed 0x30e406289710d82))) (q (q (w 0x1ec44c4904b0606 0x1524082876d021e 0x43e11987af0b1e 0x1a7422981af1c49) (w 0x6c0a1c65b0d2e 0x3ec46886b510ee 0x1a1c44286c101fe 0x43c3c283010e16)) (q (w 0x8cc3d784ff0a92 0x1e7c3d080530042 0x6d413f87af139a 0x14e00c8005002e) (w 0x34c1038c1f165d 0x21408b809e81f7 0xaa411984451872 0x412c8488c38813f)))) (q (q (q (w 0x8cc07d809f0ffe 0x2c40a1409f8552 0xc0434380410172 0x1b043c788d10d6a) (w 0x13fc2a485350086 0x50a021c2a90466 0x37f4020801b00ee 0x1b0446886b51942)) (q (w 0x47c00dcb39110a 0x1524154809f0086 0x64002801709fe 0x14402987570466) (w 0x10432e85da8087 0x2e405886b50e3e 0x8cc1a086870d82 0x10c3b340778602))) (q (q (w 0x5ec487805c8087 0x14c002804302ae 0x174482e87c68087 0x4143ea87710132) (w 0x10c029801901ae 0x3544059405d8fa6 0x66424588c30f8e 0x1b0438a8b2d1546)) (q (w 0x399429a8bd70376 0x6400b83bd1f9e 0x1f143e9804300a6 0x1fbc6a8409f800a) (w 0x1f845f7848b087e 0x1e2404f811f0faa 0x1f4c3e2902100ba 0x10c029827f000a))))))) (q (q (q (q (q (q (w 0x1dcc7ea87d680bb 0x213c3f180fd0fca 0x1fcc05680c6813f 0x3c401e4015802a) (w 0x65400a809d190e 0x206c01a8780802b 0x213c04c809f002a 0x5613f80d7020a)) (q (w 0x112c596842f110d 0x9fc3b989d10376 0x37f201ac3bd0c5a 0x14d436088d10076) (w 0x1c540cc84b5006a 0x9fc7e78e6517ae 0x6a01ac01509b6 0xd408f87590552))) (q (q (w 0x8cc00b84ff0a92 0x14c021805d002a 0x1da00dc0050032 0x6ec38a8257096a) (w 0xef47e78e6517ae 0x13fc2a4827f0c5a 0x11c3cb8154806b 0x1b0c35a88ad0e86)) (q (w 0xc041a086870d82 0x1f8c00a8799006a 0x14c021805d0036 0xee00b80050032) (w 0x1e5c3f883fb00e1 0xd440d803b1342 0x5400d87e30f32 0x1400b805d0466)))) (q (q (q (w 0x5c402180530032 0x5600c80530086 0x1ca00cc41f0fb1 0xa1200ac017002a) (w 0xc00b401b91b2 0x49448a4015802a 0x2dbc5f38972802f 0xee0428134806b)) (q (w 0x5ec44d80bd18e9 0x3d4c0428144807b 0x1d842c387f91aca 0x9ac114404393fa) (w 0x1401e808b014a 0x65412e404782f6 0x17600a80e080a7 0x1ac1bd8c410af5))) (q (q (w 0x1de00a8c0880e3 0x20f43278bdf0c25 0x128420d80ff1066 0x234c36280b90916) (w 0x1c2c3438901110a 0x1b410987850602 0x1741bd8d170016 0x1ebc0288445208e)) (q (w 0x9fc3ab80050002 0x16941f48abe80db 0x34c4b0850f0376 0x1741de80151d52) (w 0x540f7801509fa 0x15c3c280050002 0x7bc437806d0f46 0x14000827f0f4a))))) (q (q (q (q (w 0x4fa02bc757002a 0x241bd811518d2 0x5413f88f7040a 0x26035805d077a) (w 0xaa411988d102cd 0x214004406d80d6 0x1b4360870b174a 0x5402886790552)) (q (w 0x3922004c0570eae 0x8141ee803b10e2 0x1b0437e88f7029a 0x9fc002806b00da) (w 0xaa400a805d077a 0x266028875700ae 0x20d41808f8f200d 0x1c43cc8f9d0fe2))) (q (q (w 0xec3cc4071810a 0x1e04056868700ee 0x2640358071109e 0xef413f80050012) (w 0x1d5c119805100ba 0x4a40ab400980ae 0x8a4015800b019e 0xf404580a3010e)) (q (w 0x1402b800902f6 0x5bc02e400984fe 0x89a004c0090022 0xef400a806b021a) (w 0x24008805d00e6 0x32841508e4a8013 0x56c0dd81bd0bd6 0x14c41de84fd1a3e)))) (q (q (q (w 0x54625817c8077 0x6c15d40578012 0x6e3e48771015a 0x409c3568fe70ee9) (w 0xb44680801b0076 0x392c21f837d0542 0x6ec2f58db91566 0x146c62881bd06ba)) (q (w 0xef400a84fd02b6 0x17400485310bfa 0x2b6200dc05700e6 0x14c41f68a0b006a) (w 0x1400d80570bfa 0x2402e83bd04fe 0x5600a8f288013 0x1da200dc15d0ea5))) (q (q (w 0x26bc72740358012 0x11e78180468077 0x3b9c3c180ad001d 0x1b404286fd10e2) (w 0x1ec40b1806b0552 0x1f2007c7ff1036 0x266c06283b30892 0x1d9c2e886bd1872)) (q (w 0x1c7c3a189df0082 0x1b0436180b90d6a 0xc0c1198b73190e 0xaa403889a08083) (w 0x9fc0078041208e 0x1400080150012 0x3e3ab823300a2 0x28c35480f11d11)))))) (q (q (q (q (q (w 0xc0c4378047007a 0x5ec3ab8019006a 0x52007c005001e 0x3e007801980e6) (w 0x44408f909f11a5 0x40843cf80530ba2 0x9fc3e287d50fa6 0x14000805d0012)) (q (w 0x14c0b14035801e 0x243f2881b0f62 0xd400780050002 0x10425a81108013) (w 0xd4004875300a2 0x3c002800104fe 0x2e3a004c01900ba 0xfac03385a50d7e))) (q (q (w 0x6602e800f00d6 0x17400c80210f41 0x2400780050002 0x1d54004c0150006) (w 0x240378754801f 0x1ac01c800e802b 0x3c0128fb70022 0x86012800e8033)) (q (w 0xdec4ca80170015 0x7c0988108802f 0x3741b4403582f6 0x8400840398236) (w 0x3c2b78d428023 0x8600c801100d6 0xf6722818f1a69 0x2324115829501a5)))) (q (q (q (w 0x52449483a30cb2 0x391400b803d07d6 0x1ac00780190042 0x24c00c40178022) (w 0x1f1c0ee87d48043 0x1e62020c7d30f92 0x359c27187f100ea 0x2bc43f34047803a)) (q (w 0x28b2029c7fd0ffe 0x206c3f8879907ba 0x144029801d008e 0x44c1c7811f12ae) (w 0x64002800b01de 0x245401f80f100d6 0x4401080410a26 0x391400780170a92))) (q (q (w 0xd5c066401d801e 0x31541cb8cb306d2 0x741f58e450292 0x6428989150042) (w 0x5c008806b001e 0x7409e803c803b 0x1ac0078019002e 0x1bc00780250022)) (q (w 0x3e0078097001e 0x152c0dd8f2309f9 0x3c01a87528023 0x1d4a00bc0050002) (w 0x5c0e6804d003e 0x1d540bd80050002 0x21ba000c009001e 0x3c00280350312))))) (q (q (q (q (w 0x7344c28010800b 0x640008027000a 0x600a80090eaa 0x2a002c18f0eb9) (w 0xb8400040099c8a 0x460a38000801f 0x31ea00ac5bf01a5 0x252c1cd82270176)) (q (w 0x341c27d800103fe 0x200bc0010736 0x3bb400040198486 0x7e18f8000803b) (w 0x2010c31d0001 0x21cc000402783fe 0xf60968000806b 0x201fc1210001))) (q (q (w 0xbc400040418256 0x13608e8000808f 0x2028c1230001 0x46400040538632) (w 0x176179800080af 0x2036c2f70001 0xc94000407185ea 0x1de17c800080eb)) (q (w 0x203ec1f50001 0x93c000408583fa 0x22e1248000810f 0x2049c2ed0001) (w 0xbbc00040998646 0x27e4a58000813b 0x2051cbd90001 0x31c400040a5921a)))) (q (q (q (w 0x2c60658000815b 0x2059cc130001 0x344400040b9998e 0x2f663680008177) (w 0x2062cce50001 0x334c00040c792f6 0x3366b980008197 0x2067cde10001)) (q (w 0x381400040d79bfe 0x3be66b800081bb 0x207dcdf70001 0x22ac00040fd979a) (w 0x4164cf800081ff 0x2084c96f0001 0x2aac000410d9782 0x44633f8000821f))) (q (q (w 0x2089cc3d0001 0x135c000411584c2 0x4664a48000822f 0x208eca2b0001) (w 0x379c000411fa07a 0x48e38780008243 0x2092c20f0001 0x3bcc0004129938a)) (q (w 0x4b672380008257 0x2097c12f0001 0x26b400041318586 0x4fe2db8000826b) (w 0x20a1cc570001 0x3c34000414596f6 0x5265838000828f 0x8da0a6d0430001))))))))) (q (q (q (q (q (q (q (w 0x1534000400f801e 0x55e619800082ab 0x20acd0010001 0x38fc000415b9216) (w 0x49e093800082bb 0x2053c0a70001 0x18400041639726 0x59e2fc800080c3)) (q (w 0x20b5cb230001 0x5c40540018062 0xd4202813e8063 0x23c437416d82b6) (w 0x2fc38e835a811f 0x2c0b7c069135e 0xc409f840507fe 0x9c27c8169010a))) (q (q (w 0xffc2f385ca82e3 0x5ce2e6816f0376 0x5c40bac03d0016 0x214018815d02d2) (w 0x43a0b8c02709f2 0x24c0b480350b9a 0x24e0428171008e 0x3964087c3c70b49)) (q (w 0x1dc04882271bd2 0xc404980fb026a 0x5c600f81ba8123 0x57403b812f02e9) (w 0x1704069412f89f2 0x714005804f0162 0x21c0dd8223044e 0x5c048812f003a)))) (q (q (q (w 0x13e018815d0126 0x21e0bd811d10dd 0x232c2e48c5317a9 0x3a3a048c0d309d2) (w 0xd0c1a0863703b6 0x1c1c37f86c90e86 0x2d2427180f301ea 0x32ec5d28fbf0946)) (q (w 0x3a460b81ef1a6a 0xbec01082790352 0x128c064402184ae 0x6345d28fbf050e) (w 0x3ac60b81ab029e 0x1c4118826f1a6a 0xac00680230042 0x8a409881bd03a6))) (q (q (w 0xf740618619078e 0x35bc2d185a10376 0x160c02c80d302ba 0xec1ab835918a6) (w 0x34c00b815d0122 0x36018804f06f6 0x34d45d280371f7d 0x6a40768c1703de)) (q (w 0xf7430b86190046 0x168468d8e430262 0x160c2e680690b46 0x2c0b7835919fe) (w 0x34c00b815d013a 0x3c41bd804f0062 0x3ec006803d007e 0x36027808f001a))))) (q (q (q (q (w 0x94002ce450009 0xbc08d400d801a 0x202a010c0691c86 0x1a41134023804e) (w 0x4a2015c0a30016 0xbe078815f00b6 0x49411383c70e19 0x43c0944037804e)) (q (w 0xfe15480008077 0xee2b38e590075 0x227202cc02709f6 0x16c6748f1507ba) (w 0x4a472c816b0b4a 0xfc3eb408f804e 0x3c401b87b7011e 0xfe013809f0056))) (q (q (w 0x33a41ee80b71139 0x39640b585a500b6 0x1f92047c0270252 0x208c37e881301be) (w 0xdc047844502ce 0xfc04f802b01e2 0x3edc013876700b2 0x39e40af408f801a)) (q (w 0x124477387070d12 0x3c401f808f0f86 0xdc04f80590056 0x9c3b3800d1f6e) (w 0x273c01d403f8ea6 0x3edc013803f01a6 0x255c2b486388077 0x5ac2d0805b05f6)))) (q (q (q (w 0x9c09481211cb2 0x23c400087d8807f 0x16401580f1007e 0x1ffc3dc8027013e) (w 0xdbc1af4001806e 0x41c0858497092a 0x3fa42368dc3087a 0x1a0c342891f11ba)) (q (w 0xe3c05b816707f6 0x34c09c89cf0ace 0x1fd43f387ff0002 0x9c01d87b90f4a) (w 0x21c0068fb7006e 0x2fc78040019e52 0x1d40ac84c500d2 0x940028000801b))) (q (q (w 0x154c2d940018002 0x30bc1c8846d001e 0x1c7c3a180af016a 0x1bfc0b086c9115a) (w 0x3e1fd87070dfa 0xee0dd809901b9 0x41b40a680650251 0xd42e681ba807f)) (q (w 0x314024813f003a 0x13e4035837b122a 0x40b48041007e 0x166154812a806b) (w 0x5a401f8051145d 0xe201fc0270002 0x27c043c06b0042 0xd60008035007e)))))) (q (q (q (q (q (w 0x454032805f02c5 0x1401a403f8252 0x2e3c06081ac800b 0x2c0a58c411016) (w 0xdec0028227019a 0x2a403580171132 0x402089150092 0x402089151a36)) (q (w 0x32240168038800b 0x1ac04f89150252 0xd60028001005b 0x8401cc06b0251) (w 0x114028800b000a 0x19a000c001006a 0x1609b835b06ca 0x8625483ff1cfd))) (q (q (w 0x5b472e80690009 0xdec00b802b09f2 0x160b480010042 0x2ea010ce591d3d) (w 0x40c0348221195e 0x6ea01ac3eb027a 0x7406b405f82ae 0x3a7c29f897e803b)) (q (w 0x9c002801d0376 0x5a4000802300fa 0x9c03e8023006a 0xaa002c0050002) (w 0x5a4002801d813e 0x8e4c68226800b 0xae19380591f5d 0x184a02cc1e70445)))) (q (q (q (w 0x1a7c3b9884f0896 0xa43ed852700b2 0x4cc6e48cd50102 0x7c03a80990376) (w 0x5c04f800505f6 0x9c2ba80110ece 0x1b0434288330002 0x130c0a440299046)) (q (w 0x2b402e8133011a 0x149c7d480d080cb 0x1e9c4e687a10d3e 0xbc66a80590102) (w 0xa40dd80231b92 0xbec00f80750132 0x15d448d876300ca 0x27c00280010022))) (q (q (w 0x8e0138767002e 0x8fa014c02f0009 0xac00380530932 0xbec01381511b42) (w 0x208c48f87430d82 0x1407880290d06 0x1e0118767002e 0x5a4003801500b9)) (q (w 0x3ef40118155004e 0x1e00080270042 0x5cc0ad40159016 0x8e023807d007a) (w 0xda405e863b166d 0x69454b813314aa 0x4439e800d1252 0x40c01a800107d6))))) (q (q (q (q (w 0x27400a83eb0046 0x5a4002800100fa 0x1600384f9013e 0x400280210029) (w 0x4c077834e800b 0x5ec0008189004e 0x3945ff4007800a 0x5ec053880a801b)) (q (w 0x140c48005000e 0x223c6ce40058002 0x4e63c87a0800f 0x4002807f0061) (w 0xf1c3208054802b 0xa609481130047 0xa4094802300c9 0x554069839f1416))) (q (q (w 0x9c2b38cb9023e 0x202c27d8001000a 0x9c0104023802a 0x2be41c285a48043) (w 0x27d430b85a48053 0x246c014c3eb0052 0x8c0008005002a 0x4e401180010042)) (q (w 0xe40434005800a 0x560278005013e 0x139a010c0390009 0xdfc066833b018e) (w 0x23045018c5501b6 0x124062811713ee 0xb448a81391c5a 0x407c806b1132)))) (q (q (q (w 0x202a011c015000a 0x10400080d30052 0x8c00a8021000a 0x70c66a8296800b) (w 0x1d400f8dc90376 0x2c6200ac02700ba 0x15404080cb1a12 0x29546e481330376)) (q (w 0x3da010c3eb0136 0x31340108105034a 0x17410e801502aa 0x32e48168163021a) (w 0x5c03784fb023e 0x140008e450066 0x5e4058015804e 0x7c01d840119b5))) (q (q (w 0x3b6c2d1402393ee 0x1dc72e815b0046 0x39141bd810902c6 0x8e00083eb000a) (w 0x40c0028e451019 0x1692014c00107d6 0x8c014402b8276 0x9601280048047)) (q (w 0xb600a8023002d 0xb401e8e4502b5 0x5400b8029000a 0x5140b8805c8053) (w 0x2c01e802a805f 0x391409e83eb0096 0x31340168015005e 0x1400080170052))))))) (q (q (q (q (q (q (w 0x40458a2e8003 0x9401680050052 0x14402280088003 0xfc0118fb68013) (w 0x40048001000a 0x4543bf4001800a 0x405c28f40058ec6 0x73c1b3806900ce)) (q (w 0x5601380e08013 0x31bc0ab812d0375 0xea00bc0150002 0x4d40ab800118de) (w 0xb9c3424023802a 0x34c28a80a4804b 0x8e000802302aa 0x1d4c852889313f9))) (q (q (w 0x89c17d802980b6 0x5c00a876700da 0x50c02f40238046 0x44c0828d548057) (w 0xb40c48042805b 0x32016c023002e 0x16412980830112 0x5ec01681b719aa)) (q (w 0x5400280170046 0x1400a801c800b 0x3663780b2800b 0x6ec0598e6300e1) (w 0x1400080111ee2 0x147a00ac02700fa 0xd9c0348aaf1886 0x1bf44f14017839e)))) (q (q (q (w 0x208c3f2878b0fb2 0x186a00ecbc91126 0x1d9c00e87a11312 0x1494287822900b6) (w 0x7617d80d31e62 0x1f6404a84451be9 0x18400e40238fca 0x9c27e89610376)) (q (w 0x128c6fa401d80fa 0x1f0c3c388ed0f72 0x18400e802d8f82 0x9c27e89610376) (w 0x2a2a00ec2fb00fa 0x8c0e882a9128e 0x3b6a011c0b712ae 0x3a7c2d1850d0776))) (q (q (w 0x74017c91b07d6 0x5c0ad801500e2 0x44b081bb01ae 0x1f4002802709fa) (w 0x6ec00b815b0032 0x1f4002800112c2 0x6a00ac02709fa 0x5400cc17b014e)) (q (w 0x6ea00ac005004e 0x1463781571a42 0xb200ec0150002 0x12644b840238046) (w 0x1e8c3d889890f0a 0x3cc2016c7a1208e 0xac03680d3186e 0x1244007402b98de))))) (q (q (q (q (w 0x3e47687b91026 0x54000802b0009 0x160008073003a 0x27f405081651ecd) (w 0x568528a9d0d0a 0x1d5405b80251539 0x17bc09b8867087e 0x563a980150b02)) (q (w 0xf404e807d01e2 0x9c27e800902b6 0x760008011000a 0x61c423891f11f9) (w 0x24cc8528a9d0d06 0xf400e80258ea2 0x3db4004815b00ae 0x3c401384fd0002))) (q (q (w 0x17d4012401d800a 0x56c01e8057003a 0x1f407880010012 0x9c27e8005013a) (w 0x1f4003834a803b 0x24cc0bf89fd02f6 0x240ad80570ea2 0x9c27e809d0002)) (q (w 0x56a003c005003a 0x14000803d002e 0x3faa004c02709fa 0x3541fd84710916) (w 0xb9c48f8d572126 0x2a7405b86830d0a 0x318c0a087b8803b 0x7600e87b70f0e)))) (q (q (q (w 0xe8c28e81b102a5 0x30d2015cfcf07d6 0x1e143d283fb088a 0xac00e87af0f46) (w 0x214078801101a6 0x1f44b081bb013a 0x20402b800911ce 0x9c27e801702b6)) (q (w 0x760028001000e 0x168c0d3850d13f1 0x34c8058dcf0246 0x424a015c001014e) (w 0x1a14173891f200e 0xc654e80b70d06 0x1f0c3db800f0f69 0x3e4ab80310f7a))) (q (q (w 0xc6073850d0b49 0x10ac0d280e304f9 0x34c01889f500f2 0x4c28c403187d6) (w 0xac0188957001e 0x56c02b8081003a 0x44b080170376 0x11c04e807d01e2)) (q (w 0x1c01384fd000a 0x9c00380190012 0x1ea003c00100e6 0x51c0678f37189e) (w 0x20ea004c111015a 0x3fc0048143003e 0x140008ec501fa 0x1454111400f800e)))))) (q (q (q (q (w 0x2400780d31f46 0x476280fd01fe 0x12007c007000a 0x89a009c00701f6) (w 0xbec3b380110052 0x15c026821e802f 0x5e00b80248033 0x440a180150be9)) (q (w 0x4c00c80170ece 0x140788007001e 0x400c80250002 0x3c003800501e2) (w 0x64000400f8026 0x69406c81008023 0xfac13980ab0042 0x3b1407e8e5318de))) (q (q (w 0x4e00280070002 0x2cc00980230059 0xdc008800905f6 0x14762876701fa) (w 0x4003800f18de 0x50c0b880b88023 0x8a009c00118de 0xbec059802d005e)) (q (w 0x3ec0088c6f0172 0x3fc00787670026 0x1400080071d8a 0x240068d54801f) (w 0x476280fd01fe 0x14007800701c2 0x6c08e80a6800b 0x1cc007817b000a)))) (q (q (w 0x1600080970002 0xe00280030001 0x1f4002c12700e5 0x1b2003c0030002) (w 0x1c093806b13b2 0x2a004c0010006 0x248c00480a30232 0x1e0018001000e)) (q (w 0x114000807d00c5 0x1c002800300a2 0x30002 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h87 h88 h95 h103 h107 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2456980 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4153,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u87 Z1065 87),Z2097,(R u127 Z3055 127)⟩,⟨(R u65 Z437 65),(R (R Z1363 u31 31) u59 59),Z2320,Z3460⟩,⟨Z627,Z1503,(R u55 Z2600 55),Z3760⟩,⟨Z781,(R u98 Z1829 98),(R Z2802 u114 114),Z3938⟩⟩,⟨⟨(R u65 Z116 65),(R u87 Z1167 87),(R u98 Z2145 98),Z3117⟩,⟨Z498,Z1394,Z2344,Z3553⟩,⟨Z654,Z1534,(R Z2645 u119 119),Z3835⟩,⟨Z819,Z1898,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3966⟩⟩,⟨⟨(R u1 Z211 1),Z1265,(R u43 Z2224 43),Z3223⟩,⟨Z543,Z1425,Z2370,Z3614⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),Z2693,Z3873⟩,⟨(R (R Z940 u17 17) u23 23),(R u98 Z1944 98),Z2954,Z4048⟩⟩,⟨⟨(R u103 Z341 103),(R u18 Z1302 18),(R Z2270 u107 107),Z3333⟩,⟨Z598,Z1447,(R (R Z2458 u47 47) u64 64),Z3670⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1769 u33 33) u39 39),(R (R Z2748 u119 119) u125 125),(R (R Z3913 u8 8) u72 72)⟩,⟨(R u18 Z985 18),Z2028,Z2995,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1077 18),(R (R Z2112 u97 97) u107 107),Z3071⟩,⟨(R u65 Z446 65),Z1370,(R Z2328 u125 125),Z3467⟩,⟨Z632,Z1509,(R u55 Z2613 55),Z3765⟩,⟨Z789,(R u98 Z1839 98),(R u63 (R u55 Z2811 55) 63),Z3945⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R u98 Z2154 98),(R Z3122 u128 128)⟩,⟨Z518,Z1401,Z2356,Z3574⟩,⟨Z659,Z1539,Z2655,Z3847⟩,⟨(R Z827 u72 72),(R u34 Z1910 34),Z2921,Z3976⟩⟩,⟨⟨(R u65 Z227 65),Z1273,(R u43 Z2231 43),(R (R Z3227 u125 125) u128 128)⟩,⟨Z555,Z1429,Z2377,Z3619⟩,⟨Z711,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2700,Z3878⟩,⟨Z952,(R u103 Z1989 103),Z2962,Z4056⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R u18 Z1308 18),Z2283,Z3385⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),Z2479,Z3722⟩,⟨Z755,(R (R Z1796 u97 97) u107 107),Z2753,(R (R Z3917 u8 8) u72 72)⟩,⟨(R u82 Z1000 82),(R u103 Z2043 103),Z3003,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4161,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1088 18),(R u34 Z2122 34),(R (R Z3094 u59 59) u64 64)⟩,⟨(R u65 Z452 65),Z1381,Z2332,Z3493⟩,⟨Z643,Z1515,Z2630,Z3799⟩,⟨Z804,Z1872,(R u55 Z2860 55),Z3955⟩⟩,⟨⟨Z139,Z1235,(R u98 Z2161 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u43 Z528 43),Z1411,Z2361,Z3582⟩,⟨Z665,Z1545,Z2678,Z3858⟩,⟨(R u18 Z894 18),(R u34 Z1918 34),(R (R Z2935 u59 59) u61 61),Z3980⟩⟩,⟨⟨(R u65 Z237 65),(R Z1282 u81 81),Z2243,Z3318⟩,⟨(R Z563 u107 107),Z1436,(R u127 (R u103 Z2416 103) 127),Z3635⟩,⟨Z719,(R u34 Z1719 34),Z2710,(R (R Z3896 u8 8) u72 72)⟩,⟨Z963,(R u103 Z2002 103),Z2966,Z4062⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3432⟩,⟨Z618,Z1490,(R Z2486 u128 128),Z3737⟩,⟨(R Z771 u95 95),(R u34 Z1810 34),Z2782,Z3924⟩,⟨Z1023,(R Z2063 u72 72),(R Z3012 u114 114),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R u34 Z2132 34),Z3106⟩,⟨(R Z484 u2 2),(R Z1389 u95 95),Z2339,Z3506⟩,⟨Z650,Z1529,Z2640,Z3818⟩,⟨Z810,Z1886,(R u55 Z2866 55),Z3959⟩⟩,⟨⟨(R u1 Z195 1),(R Z1259 u17 17),(R (R (R u43 Z2193 43) u47 47) u59 59),(R Z3203 u64 64)⟩,⟨(R u43 Z532 43),Z1420,Z2365,Z3593⟩,⟨Z669,Z1551,Z2682,Z3863⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z2942,Z4041⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u18 Z1290 18),Z2266,Z3324⟩,⟨Z584,Z1440,(R u127 (R u103 Z2428 103) 127),Z3644⟩,⟨Z724,(R u98 Z1739 98),Z2732,(R (R Z3903 u8 8) u72 72)⟩,⟨(R u18 Z972 18),(R (R u103 Z2009 103) u119 119),(R Z2990 u50 50),Z4070⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1331 82),Z2309,Z3445⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3746⟩,⟨(R Z776 u95 95),(R u34 Z1815 34),Z2789,Z3934⟩,⟨(R u87 Z1053 87),Z2070,(R Z3017 u114 114),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4154,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1069,Z2100,(R u127 Z3057 127)⟩,⟨(R u65 Z440 65),(R (R Z1364 u31 31) u59 59),(R Z2323 u125 125),Z3462⟩,⟨Z628,Z1504,(R u55 Z2601 55),Z3762⟩,⟨Z783,(R u98 Z1836 98),(R Z2804 u114 114),Z3939⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u98 Z2148 98),(R Z3118 u128 128)⟩,⟨(R Z510 u66 66),Z1395,Z2345,Z3559⟩,⟨Z656,Z1535,(R Z2646 u119 119),Z3837⟩,⟨Z822,(R Z1903 u97 97),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3971⟩⟩,⟨⟨(R u1 Z212 1),Z1267,(R u43 Z2228 43),(R (R Z3224 u125 125) u128 128)⟩,⟨Z544,Z1426,Z2371,Z3615⟩,⟨Z695,(R (R Z1630 u31 31) u64 64),(R Z2696 u114 114),Z3874⟩,⟨(R u87 Z948 87),(R u98 Z1948 98),(R Z2959 u125 125),Z4049⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R u18 Z1303 18),(R Z2271 u107 107),Z3337⟩,⟨Z610,Z1453,(R (R Z2459 u47 47) u64 64),Z3716⟩,⟨(R (R Z750 u31 31) u47 47),(R u103 Z1778 103),(R (R Z2750 u119 119) u125 125),(R (R Z3914 u8 8) u72 72)⟩,⟨(R u18 Z986 18),(R u103 Z2039 103),Z2997,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4158,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1081 18),(R (R Z2114 u97 97) u107 107),Z3087⟩,⟨(R u65 Z447 65),Z1371,Z2329,Z3488⟩,⟨Z633,Z1510,Z2624,Z3769⟩,⟨Z790,(R u98 Z1840 98),(R u63 (R u55 Z2817 55) 63),Z3946⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2157 98),(R Z3123 u128 128)⟩,⟨(R u43 Z519 43),Z1404,Z2357,Z3575⟩,⟨Z660,Z1540,Z2656,Z3848⟩,⟨(R Z828 u72 72),(R u34 Z1911 34),Z2922,Z3977⟩⟩,⟨⟨(R u65 Z231 65),Z1274,(R u43 Z2233 43),(R u127 Z3258 127)⟩,⟨(R Z560 u107 107),Z1430,Z2380,Z3620⟩,⟨Z713,(R (R Z1655 u95 95) u128 128),(R u55 Z2703 55),Z3879⟩,⟨(R u87 Z960 87),(R u103 Z1991 103),(R Z2963 u125 125),Z4059⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),(R u82 Z1316 82),Z2285,Z3412⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),(R Z2482 u128 128),Z3724⟩,⟨Z757,Z1799,Z2773,Z3918⟩,⟨(R u82 Z1011 82),(R u103 Z2045 103),Z3004,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4162,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1089 18),(R u34 Z2125 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z455,Z1382,Z2333,Z3496⟩,⟨Z645,Z1516,Z2634,Z3813⟩,⟨Z806,(R (R Z1875 u33 33) u39 39),(R u55 Z2862 55),Z3956⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),Z1248,Z2166,(R (R Z3199 u61 61) u64 64)⟩,⟨Z529,Z1412,Z2362,Z3585⟩,⟨Z666,Z1546,Z2679,Z3859⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),Z4034⟩⟩,⟨⟨(R u65 Z238 65),(R Z1285 u81 81),Z2261,Z3319⟩,⟨(R Z564 u107 107),Z1437,(R u127 Z2418 127),Z3637⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u55 Z2712 55),(R (R Z3897 u8 8) u72 72)⟩,⟨(R Z967 u81 81),(R (R u103 Z2005 103) u119 119),Z2968,Z4063⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3434⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),Z2488,Z3739⟩,⟨(R Z773 u95 95),(R u34 Z1811 34),Z2783,Z3925⟩,⟨(R (R Z1046 u17 17) u23 23),Z2064,(R Z3013 u114 114),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R u34 Z2134 34),Z3111⟩,⟨Z486,(R Z1390 u95 95),Z2341,Z3521⟩,⟨Z651,Z1530,(R Z2641 u119 119),Z3821⟩,⟨Z813,(R u103 Z1892 103),(R u55 Z2869 55),Z3960⟩⟩,⟨⟨(R u1 Z205 1),(R Z1260 u17 17),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3220⟩,⟨Z533,Z1421,Z2367,Z3595⟩,⟨Z670,Z1552,Z2690,Z3864⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),Z2947,Z4044⟩⟩,⟨⟨Z300,(R u18 Z1293 18),Z2267,Z3325⟩,⟨Z588,Z1441,Z2435,Z3649⟩,⟨(R Z746 u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2733,(R (R Z3908 u8 8) u72 72)⟩,⟨(R u18 Z981 18),(R (R u103 Z2010 103) u119 119),(R Z2991 u50 50),Z4073⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1332 82),Z2311,Z3452⟩,⟨Z624,Z1500,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨Z777,(R u98 Z1826 98),Z2793,Z3935⟩,⟨Z1058,(R u43 Z2076 43),(R u127 Z3045 127),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4155,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1074 u81 81),Z2109,(R u127 Z3062 127)⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),(R Z2325 u125 125),Z3463⟩,⟨Z630,Z1507,Z2604,Z3763⟩,⟨Z784,(R u98 Z1837 98),(R Z2805 u114 114),Z3940⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R u87 Z1178 87) u88 88) u119 119),(R u98 Z2151 98),(R Z3119 u128 128)⟩,⟨Z512,Z1399,Z2351,Z3560⟩,⟨Z657,Z1536,Z2647,Z3840⟩,⟨(R Z824 u72 72),Z1905,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3972⟩⟩,⟨⟨(R u1 Z213 1),Z1268,(R u43 Z2229 43),(R (R Z3225 u125 125) u128 128)⟩,⟨Z546,Z1427,Z2374,Z3616⟩,⟨Z700,(R (R Z1631 u31 31) u64 64),(R Z2697 u114 114),Z3875⟩,⟨(R u87 Z949 87),(R u103 Z1986 103),(R Z2960 u125 125),Z4050⟩⟩,⟨⟨(R u87 Z343 87),(R u18 Z1305 18),(R Z2273 u107 107),Z3339⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3718⟩,⟨Z751,(R u103 Z1779 103),(R Z2751 u125 125),(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z998 82),(R u103 Z2040 103),Z2998,Z4078⟩⟩⟩,⟨⟨⟨⟨Z88,Z4159,Z88,Z88⟩,(R u18 Z1083 18),(R (R Z2116 u97 97) u107 107),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u65 Z449 65),Z1375,Z2330,Z3489⟩,⟨Z634,Z1513,Z2628,Z3774⟩,⟨Z793,(R u98 Z1841 98),(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3951⟩⟩,⟨⟨(R u65 Z129 65),Z1197,(R u98 Z2158 98),Z3177⟩,⟨(R u43 Z522 43),Z1406,Z2358,Z3578⟩,⟨Z663,Z1541,Z2664,Z3849⟩,⟨(R Z829 u72 72),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3978⟩⟩,⟨⟨(R u65 Z232 65),Z1277,Z2240,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R Z561 u107 107),Z1432,Z2381,Z3632⟩,⟨Z716,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u55 Z2704 55),Z3881⟩,⟨(R u87 Z961 87),(R u103 Z1993 103),(R Z2964 u125 125),Z4060⟩⟩,⟨⟨Z406,(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3417⟩,⟨Z616,Z1478,(R Z2484 u128 128),Z3733⟩,⟨Z759,(R u34 Z1800 34),(R Z2776 u50 50),Z3919⟩,⟨(R u82 Z1012 82),Z2051,Z3007,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4163,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),(R u34 Z2128 34),Z3101⟩,⟨Z459,Z1387,Z2335,Z3500⟩,⟨Z646,Z1527,Z2635,Z3816⟩,⟨Z807,(R u103 Z1880 103),(R u55 Z2863 55),Z3957⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1251,(R u43 Z2174 43),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u43 Z530 43),Z1413,Z2363,Z3589⟩,⟨Z667,Z1547,Z2680,Z3860⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),Z2940,Z4035⟩⟩,⟨⟨(R u65 Z239 65),(R Z1286 u81 81),Z2262,Z3321⟩,⟨Z565,Z1438,(R u127 (R u103 Z2422 103) 127),Z3639⟩,⟨Z722,(R u98 Z1735 98),(R u55 Z2713 55),(R (R Z3901 u8 8) u72 72)⟩,⟨Z970,(R (R u103 Z2007 103) u119 119),Z2978,Z4064⟩⟩,⟨⟨(R u1 Z415 1),(R u82 Z1328 82),(R (R Z2302 u47 47) u61 61),Z3437⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3741⟩,⟨(R Z774 u95 95),(R u34 Z1812 34),Z2787,Z3930⟩,⟨(R u87 Z1051 87),(R u43 Z2065 43),(R Z3015 u114 114),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1120 82),(R u34 Z2135 34),Z3112⟩,⟨Z488,(R Z1392 u95 95),Z2342,Z3524⟩,⟨Z652,Z1532,(R Z2642 u119 119),Z3823⟩,⟨Z815,(R u103 Z1893 103),Z2897,Z3964⟩⟩,⟨⟨(R u1 Z206 1),Z1262,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3221⟩,⟨Z539,Z1423,Z2368,Z3596⟩,⟨Z671,Z1606,Z2691,Z3866⟩,⟨Z917,(R u98 Z1942 98),Z2952,Z4045⟩⟩,⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),(R u18 Z1297 18),Z2268,Z3327⟩,⟨Z590,Z1444,Z2446,Z3651⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,Z2736,(R (R Z3909 u8 8) u72 72)⟩,⟨(R u18 Z982 18),Z2011,Z2992,Z4074⟩⟩,⟨⟨(R u1 Z424 1),Z1337,Z2313,Z3456⟩,⟨Z625,Z1501,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩,⟨Z778,(R u98 Z1827 98),Z2794,Z3936⟩,⟨(R u87 Z1063 87),(R u43 Z2077 43),(R u127 Z3049 127),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R (R Z2111 u97 97) u107 107),(R Z3068 u107 107)⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),(R Z2326 u125 125),Z3465⟩,⟨Z631,Z1508,(R u55 Z2606 55),Z3764⟩,⟨Z787,(R u98 Z1838 98),(R u63 (R u55 Z2808 55) 63),Z3944⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R u98 Z2152 98),(R Z3120 u128 128)⟩,⟨Z513,Z1400,Z2354,Z3572⟩,⟨Z658,Z1538,Z2652,Z3841⟩,⟨(R Z825 u72 72),(R u34 Z1906 34),Z2912,Z3975⟩⟩,⟨⟨(R u65 Z225 65),Z1271,(R u43 Z2230 43),(R (R Z3226 u125 125) u128 128)⟩,⟨Z550,Z1428,Z2375,Z3618⟩,⟨Z701,Z1644,(R Z2699 u114 114),Z3876⟩,⟨(R u87 Z950 87),(R u103 Z1988 103),(R Z2961 u125 125),Z4055⟩⟩,⟨⟨(R u103 Z344 103),(R u18 Z1306 18),Z2276,Z3341⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),Z2474,Z3719⟩,⟨Z752,(R u103 Z1791 103),(R (R Z2752 u119 119) u125 125),(R (R Z3916 u8 8) u72 72)⟩,⟨(R u82 Z999 82),(R u103 Z2042 103),Z3001,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4160,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1087 18),Z2117,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u65 Z450 65),Z1376,Z2331,Z3491⟩,⟨Z638,Z1514,Z2629,Z3794⟩,⟨Z796,Z1852,Z2859,Z3952⟩⟩,⟨⟨(R u65 Z130 65),Z1200,(R u98 Z2160 98),Z3196⟩,⟨(R u43 Z525 43),Z1407,Z2359,Z3579⟩,⟨Z664,Z1542,(R Z2670 u50 50),Z3854⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3979⟩⟩,⟨⟨(R u65 Z233 65),Z1280,Z2242,Z3317⟩,⟨(R Z562 u107 107),Z1433,(R u127 Z2411 127),Z3633⟩,⟨Z718,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2706,(R (R Z3895 u8 8) u72 72)⟩,⟨(R u87 Z962 87),(R u103 Z1999 103),Z2965,Z4061⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1322 82),(R Z2298 u47 47),Z3424⟩,⟨Z617,Z1481,(R Z2485 u128 128),Z3735⟩,⟨Z761,(R u34 Z1801 34),Z2781,Z3923⟩,⟨(R Z1021 u88 88),Z2054,Z3010,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4164,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1095 18),(R u34 Z2131 34),Z3105⟩,⟨(R Z483 u2 2),(R Z1388 u95 95),Z2337,Z3505⟩,⟨Z648,Z1528,Z2636,Z3817⟩,⟨Z809,(R u103 Z1881 103),(R u55 Z2865 55),Z3958⟩⟩,⟨⟨Z194,(R Z1256 u17 17),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u43 Z531 43),Z1414,Z2364,Z3591⟩,⟨Z668,Z1548,Z2681,Z3861⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2941,Z4040⟩⟩,⟨⟨Z244,Z1288,Z2265,Z3323⟩,⟨Z581,Z1439,(R u127 Z2424 127),Z3641⟩,⟨Z723,(R u98 Z1736 98),(R u55 Z2716 55),(R (R Z3902 u8 8) u72 72)⟩,⟨(R u18 Z971 18),(R (R u103 Z2008 103) u119 119),(R Z2989 u50 50),Z4069⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1329 82),Z2303,Z3439⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2525,Z3745⟩,⟨(R Z775 u95 95),(R u34 Z1813 34),Z2788,Z3931⟩,⟨(R u87 Z1052 87),(R u43 Z2067 43),(R Z3016 u114 114),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1121 82),(R u34 Z2137 34),Z3113⟩,⟨Z497,(R Z1393 u95 95),Z2343,Z3525⟩,⟨Z653,Z1533,(R Z2643 u119 119),Z3833⟩,⟨Z816,(R u103 Z1894 103),(R (R Z2906 u119 119) u128 128),Z3965⟩⟩,⟨⟨(R u1 Z207 1),Z1264,Z2223,Z3222⟩,⟨Z541,Z1424,Z2369,Z3613⟩,⟨Z678,Z1617,Z2692,Z3868⟩,⟨Z937,(R u98 Z1943 98),Z2953,Z4046⟩⟩,⟨⟨(R u87 Z340 87),(R u18 Z1299 18),Z2269,Z3328⟩,⟨Z597,Z1446,(R (R Z2456 u47 47) u64 64),Z3661⟩,⟨(R (R Z748 u31 31) u47 47),(R u43 Z1766 43),(R (R Z2747 u119 119) u125 125),(R (R Z3912 u8 8) u72 72)⟩,⟨(R u18 Z983 18),Z2025,Z2994,Z4075⟩⟩,⟨⟨(R u65 Z434 65),Z1341,Z2315,Z3458⟩,⟨Z626,Z1502,Z2594,Z3759⟩,⟨Z780,(R u98 Z1828 98),Z2799,Z3937⟩,⟨(R u87 Z1064 87),Z2096,(R u127 Z3051 127),Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
